import Fl4ProofsA64.P1.S1aActRecvC
import Fl4ProofsA64.P1.S1aActXferX

/-!
P1 (aarch64, A64-P1 Wave-29 slot 2): **the receive entry with a waiting sender** (`recv.entCS`), from the start state.

* **`RecvPre.sw`**: at every `RecvPre` state the walk bundle `SW` holds (`take_reply.sw`, then `maybe_return_sched_context.dmd`), so
  `SysPlace`, `SysL`, `SymL` and the caps are those `receive_from_sender` needs.
* **`endpoint.receive_from_sender.rvC`**: `receive_from_sender` keeps [J] `RunVcpuInv`, the transfer premise speaking only of this call.
* **`syscall.handle_recv.sndr`**: on the receive arms `RecvA` (a waiting sender allowed) `handle_recv` keeps `SchedAct` and
  `RunVcpuInv`: `receive_from_sender.schedActX` (the `[S]` `hRFS` of `recv.entA`, discharged) and `rvC` over `xferCallX`.
* **`syscall.syscall.recv.entCS`**: `recv.entCN` without "no waiting sender".

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start. No `[S]`. The arm `RecvA` still excludes a fault: the cap-fault exit
(`recv.entA`'s `hCF`) needs a per-call `handle_fault`, which the chain does not have.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

variable (st) in
/-- `RecvN` without "the endpoint has no waiting sender": the receive arms (module docstring). -/
def RecvA (s : S) : Prop :=
  (∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ c, r = .Ok c ∧ RecvArm c ⦄) ∧
  (∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ q g, r = .Ok (.Reply q g) ⦄) ∧
  (∀ p, obj.Ntfn.bound_tcb st p s ⦃ bd => bd = 0#u64 ∨ bd = L.curW s ⦄)

/-- **`receive_from_sender` keeps [J] `RunVcpuInv`** (`RVK`), from one transfer call (`schedActC`'s shape). -/
theorem endpoint.receive_from_sender.rvC {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {U : Set U64} (s : S) (a : A) (thread e reply : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hXfer : ∀ (X : Set U64) (s1 : S) (a1 : A) (badge : U64) (grant : Bool),
      endpoint.ep_dequeue st s e (L.epQ s e).head = ok s1 → SchedQueuesInvX st T Cs Ω H X s1 Q R →
      BoundInv st T Ac s1 → XInv st T Cs Ω Sg Rp Scs Nt Z s1 → SCsOK st T Ω Sg Scs Z Ac s1 → SgOK st Ω Sg s1 →
      UserOK st T Cs Ω H U s1 →
      ipc.do_ipc_transfer st ar s1 a1 (L.epQ s e).head e badge grant thread
        ⦃ s2 => XferPost st T Cs Ω H Sg Rp Scs Nt Z Ac X Q R s1 s2 ⦄)
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s) (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s)
    (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s thread)
    (hH : H e = some .ep) (hst : L.epState s e ≠ 0#u64 ∧ L.epState s e ≠ 2#u64)
    (hr : reply ≠ 0#u64 → reply ∈ Rp ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hRV : RunVcpuInv st T s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      RVK st T s s' ⦄ := by
  have hst1 : L.epState s e = 1#u64 := by
    rcases ep_state3 h hH with e0 | e0 | e0
    · exact absurd e0 hst.1
    · exact e0
    · exact absurd e0 hst.2
  obtain ⟨hdT, -, hds, -⟩ := ep_head h hH (Or.inl rfl) hst1
  have hds := hds rfl
  -- neither thread runs a VCPU
  have hz : L.mem s (runVcpuA (L.epQ s e).head) = 0#u64 :=
    hRV.blocked hdT (by rw [hds]; exact Or.inl rfl)
  have hz0 : L.mem s (runVcpuA thread) = 0#u64 := hRV.zero hc.mem hvm
  have fld : ∀ {x y : S}, RVK st T s x → (∀ z ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      K.val = 3328 ∨ K.val = 3672 → L.mem y (core.num.U64.wrapping_add z K) = L.mem x (core.num.U64.wrapping_add z K)) →
      RVK st T s y := fun hp f => hp.rvSt fun z hz =>
    ⟨by rw [stA_eq]; exact f z hz _ (by simp) (by simp) (Or.inl (by simp)),
      f z hz 3672#u64 (by simp) (by simp) (Or.inr (by simp))⟩
  refine endpoint.receive_from_sender.ipcPXC hA (L.epQ s e).head (RVK st T s)
    (fun s2 e2 hd Q R h2 hdT2 _ _ hds2 hbe hp => fun _ hq => WP.spec_and hq
      (WP.spec_mono (by
          have y := endpoint.ep_dequeue.inv s2 hd Q R h2 hdT2 (by simp) (Or.inl hds2)
          rwa [hbe] at y) (by
        intro s3 x
        obtain ⟨-, f, -⟩ := x
        exact fld hp fun z hz K a b c => f z hz K a b (by omega) (by omega))))
    (fun X s2 t Q R h2 hB2 hX2 hS2 hSg2 ht _ hp => fun _ hq => WP.spec_and hq
      (WP.spec_mono (endpoint.unblock_sporadic.all s2 t h2 hB2 hX2 hS2 hSg2 ht) (by
        intro s3 x
        obtain ⟨-, -, -, -, -, -, -, -, f, -⟩ := x
        exact fld hp fun z hz K a b _ => f z hz K a b)))
    (fun X s2 a2 hd th rp cd Q R h2 hB2 hX2 hS2 hSg2 hdT2 hds2 hc2 hne hr0 hrp hrt hrv hXc hx hq2 hr2 ha hi hcold hcA hp =>
      fun _ hq => WP.spec_and hq (WP.spec_mono (ipc.reply_push.rvi hA s2 a2 hd th rp cd Q R h2 hXc hx hB2 hX2 hS2 hSg2 hdT2
        hq2 hr2 ha hi hcold hrp hr0 hrt hc2.mem hne hc2.nq hc2.nr hc2.na hc2.ni hcA hrv
        (hp.1.blocked hdT2 (by rw [hds2]; exact Or.inl rfl)) hp.1) (by
          intro r x
          obtain ⟨s3, a3⟩ := r
          simp only [WP.uncurry'_pair] at x ⊢
          exact hp.step x.1 x.2)))
    (fun X s2 t v Q R h2 ht et hp => fun _ hq => WP.spec_and hq (by
      -- `t` is the head sender, which runs no VCPU (the hook has no object facts at `s2`: walk the two writes)
      have hz2 : L.mem s2 (runVcpuA t) = 0#u64 := by rw [hp.2 _ ht, et]; exact hz
      have r1 := Rv0.wr_st (v := v) ⟨hp.1, hz2⟩ h2.tcbs ht
      unfold sched.set_thread_state
      refine WP.spec_bind (obj.Tcb.set_state.spec s2 t v) fun s3 e3 => ?_
      subst e3
      have hN : NodePlaced st T (L.wr s2 (stA t) v) (L.cpu (L.wr s2 (stA t) v)) := by
        rw [LawfulStore.cpu_wr]; exact (h2.nodes _ h2.cur).ksb (L.ksb_wr _ _ _)
      refine WP.spec_mono (sched.schedule_tcb.rvst _ t h2.tcbs hN) fun s4 f => ?_
      refine ⟨r1.1.rvSt f, fun y hy => (f y hy).2.trans (Eq.trans ?_ (hp.2 y hy))⟩
      rw [stA_eq]
      exact L.mem_wr_ne (field_aligned (h2.tcbs t ht) (by simp) (by simp))
        (field_aligned (K := 3672#u64) (h2.tcbs y hy) (by simp) (by simp))
        (fun e => field_ne (K1 := 3328#u64) (K2 := 3672#u64) (h2.tcbs t ht) (h2.tcbs y hy) (by simp) (by simp)
          (fun _ => by simp) (UScalar.eq_of_val_eq e))))
    (fun s2 t Q R h2 hB2 hSg2 ht _ _ _ hp => fun _ hq => WP.spec_and hq
      (WP.spec_mono (WP.spec_and
        (sched.possible_switch_to.fld (K := 3328#u64) s2 t h2 hB2 hSg2 ht (by simp) (by simp) (by simp) (by simp))
        (sched.possible_switch_to.fld (K := 3672#u64) s2 t h2 hB2 hSg2 ht (by simp) (by simp) (by simp) (by simp)))
        fun s3 x => hp.rvSt fun y hy => ⟨by rw [stA_eq]; exact x.1 y hy, x.2 y hy⟩))
    s a thread e reply Q R
    (fun X s1 a1 badge grant eq1 h1 hB1 hX1 hS1 hSg1 hU1 hp =>
      WP.spec_mono (hXfer X s1 a1 badge grant eq1 h1 hB1 hX1 hS1 hSg1 hU1) fun s2 x => ⟨x, by
        obtain ⟨-, -, -, -, -, -, -, -, f, -⟩ := x
        exact fld hp fun z hz K a b c => f z hz K (by omega) a b (by omega)⟩)
    h hB hX hS hSg hU hc hH hst hr hRV hvm rfl (RVK.refl s hRV)

end

end Fl4ProofsA64.P1

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **The walk bundle at every `RecvPre` state.** -/
theorem RecvPre.sw {s s2 : S} {a : A} {t : U64} {rc : capability.Cap} (D : CD Ub s) (hc : CanBlock st H.tcbs Ac s t)
    (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) (hcR : ∀ p g, rc = .Reply p g → p ∈ H.replies)
    (hp : RecvPre st ar s a t rc s2) : SW st H Cs OS Vc ia ie Ac s s2 := by
  have W : SW st H Cs OS Vc ia ie Ac s s := SW.start D.ch.sys D.ch.sym D.ch.blk
  have h0 := W.1.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id W.1.blk
  have ht := hc.mem
  obtain ⟨r, s1, a1, e1, h2⟩ := hp
  have P1 := spec_of_eq (WP.spec_and (endpoint.take_reply.inv ar s a t rc Q R q hB hX hS hSg hc hcR)
    (WP.spec_and (take_reply.sw a t rc D.I D.ch.hc0 D.ch.hks W hcR)
      (endpoint.take_reply.stt ar s a t rc Q R q hB hX hSg hc hcR))) e1
  simp only [WP.uncurry'_pair] at P1
  obtain ⟨⟨h1, hB1, hX1, hS1, hSg1, hc1, hi1, -⟩, ⟨W1, -⟩, st1⟩ := P1
  rcases h2 with rfl | ⟨i, e2⟩
  · exact W1
  have b1 : BK s1 := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  have hrun1 : L.mem s1 (stA t) ≠ sched.TS_INACTIVE := by rw [st1]; exact hrun
  have M := spec_of_eq (WP.spec_and (maybe_return_sched_context.dmd 0#u64 i t b1 h0 W1.1.sym W1.1.sys.vr ht
      (LiveQ.tcb ht (Or.inl hrun1)) ⟨hc1.nq, hc1.nr, hc1.na⟩ (by rw [hi1]; exact hc.ni))
    (notification.maybe_return_sched_context.inv s1 i t Q R h1 hB1 hX1 hS1 hSg1 ht ⟨hc1.nq, hc1.nr, hc1.na⟩
      (by rw [hi1]; exact hc.ni))) e2
  obtain ⟨⟨d2, b2⟩, -⟩ := M
  exact W1.dmd0 D.I D.ch.hc0 D.ch.hks d2 b2

set_option maxHeartbeats 16000000 in
/-- **The two facts of `receive_from_sender` at the `RecvPre` states** (it keeps `SchedAct`, and [J] `RunVcpuInv`), for an endpoint named by a slot
of `OS` (moved out of `handle_recv.sndr`). -/
theorem RecvPre.rfs (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {rc : capability.Cap} {e : U64} (hcap : ∀ p g, rc = .Reply p g → p ∈ H.replies) (hH : H e = some .ep)
    (hn : ∃ y ∈ OS, NamesA (capA st s y) e .ep) :
    ∀ (s2 : S) (a2 : A) (r : U64), (BK s2) → CanBlock st H.tcbs Ac s2 (L.curW s) →
      (r ≠ 0#u64 → r ∈ H.replies ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = L.curW s)) → L.ksb s2 = L.ksb s →
      L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a (L.curW s) rc s2 →
      (SchedAct st s2 → endpoint.receive_from_sender st ar s2 a2 (L.curW s) e r ⦃ s' _ => (BK s') ∧ SchedAct st s' ⦄) ∧
      (RunVcpuInv st H.tcbs s2 → endpoint.receive_from_sender st ar s2 a2 (L.curW s) e r ⦃ s' _ => (BK s') ∧
        RVK st H.tcbs s2 s' ⦄) := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id D.ch.blk
  intro s2 a2 r hok hc2 hr2 kb h0 h2 hp
  have W := RecvPre.sw (ia := ia) (ie := ie) (Vc := Vc) (OS := OS) D hc hrun hcap hp
  have P2 : SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot :=
    SysPlace.ofXfer Pz W.1.sys.sys.stz.1.1.mdbS W.1.xs W.1.ksb
  have hn2 : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s2 x) e k := fun k hk => by
    rw [hH] at hk; cases hk
    obtain ⟨y, hy, hny⟩ := hn
    exact ⟨y, hy, by rw [W.2.1.capA hy]; exact hny⟩
  have hvm2 : L.mem s2 (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [RecvPre.stt Q R q hB hX hS hSg hc hcap hp]; exact hvm
  refine ⟨fun hs2 => ?_, fun hRV2 => ?_⟩
  · exact endpoint.receive_from_sender.schedActX hA s2 a2 (L.curW s) e r P2 D.I.del.sca D.I.ts W.1.sys W.1.sym hn2 hok
      (hU.ksb kb) hc2 hH ⟨h0, h2⟩ hr2 (RecvPre.rvi Q R q hB hX hS hSg hc hcap hRV hp) hvm2 hs2
  · obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := id hok
    have hst1 : L.epState s2 e = 1#u64 := by
      rcases ep_state3 q2 hH with e0 | e0 | e0
      · exact absurd e0 h0
      · exact e0
      · exact absurd e0 h2
    refine endpoint.receive_from_sender.rvC hA s2 a2 (L.curW s) e r Q2 R2
      (fun X s1 a1 badge grant eq1 h1 hB1 hX1 hS1 hSg1 _ => ?_) q2 hB2 hX2 hS2 hSg2 (hU.ksb kb) hc2 hH ⟨h0, h2⟩ hr2
      hRV2 hvm2
    obtain ⟨B1, Y1, -, P1, -⟩ :=
      spec_of_eq (endpoint.ep_dequeue.sysLS P2 hok D.I.del.sca W.1.sys W.1.sym hH hst1 hn2) eq1
    exact ipc.do_ipc_transfer.xferCallX hA a1 P1 D.I.del.sca D.I.ts B1 Y1 ⟨⟨Q2, R2, h1⟩, hB1, hX1, hS1, hSg1⟩
      (ep_head q2 hH (Or.inl rfl) hst1).1 hc2.mem h1

/-- **`handle_recv` keeps `SchedAct` and [J] `RunVcpuInv` on the receive arms, a waiting sender included.** -/
theorem syscall.handle_recv.sndr (hA : P0.ArchTotal ar) {s : S} (a : A) (blk rep : Bool) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hs : SchedAct st s) (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRS : RecvA st s) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have hcO : L.curW s ∈ OS := by
    have := D.I.ts _ hc.mem 0#u64 (by simp)
    rwa [slotIdx0] at this
  have hos := cspace.lookup_cap.os (s := s) Pz.ty hcO
  have hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c →  -- audit:sat-ok proved here
      CapTyped H H.replies H.ntfns c ⦄ := fun cptr => WP.spec_mono (hos cptr) fun r hr c e => by
    obtain ⟨x, -, -, ht⟩ := hr c e
    exact ht
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id D.ch.blk
  have hNt : ∀ n ∈ H.ntfns, H n = some .ntfn := fun n hn => hn
  have r0 : Rv0 st H.tcbs (L.curW s) s := ⟨hRV, hRV.zero hc.mem hvm⟩
  refine syscall.handle_recv.armP s a blk rep hlk hRS.1 hRS.2.1 hRS.2.2 _
    (fun p => ∃ y ∈ OS, NamesA (capA st s y) p .ep)
    (fun cptr => WP.spec_mono (hos cptr) fun r hr p b x rcv z w e => by
      obtain ⟨y, hy, ey, -⟩ := hr _ e
      exact ⟨y, hy, by rw [ey]; exact names_ep⟩)
    (fun c rc e hptr hH hn hcap => ?_)
    (fun n hn hH => WP.spec_mono (WP.spec_and
      (notification.receive_signal.schedAct hA s a _ n blk Q R q hB hX hS hSg hc hn hH r0.2 hs)
      (notification.receive_signal.rvi hA s a _ n blk Q R q hB hX hS hSg hc hn hH r0)) fun r x => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at x ⊢
        exact ⟨x.1.2, x.2.1⟩)
  have rfs := RecvPre.rfs hA a D Pz hU hc hrun hRV hvm hcap hH hn
  refine WP.spec_mono (WP.spec_and
    (endpoint.receive_ipc.schedAct hA s a _ c blk rc e Q R q hB hX hS hSg hc hptr hH hcap hNt hRV hvm hs
      (fun s2 a2 r hok hc2 hr2 kb _ h0 h2 hp hs2 => (rfs s2 a2 r hok hc2 hr2 kb h0 h2 hp).1 hs2))
    (endpoint.receive_ipc.rvi hA s a _ c blk rc e Q R q hB hX hS hSg hc hptr hH hcap hNt r0
      (fun s2 a2 r hok hc2 hr2 kb h0 h2 hp hp0 => WP.spec_mono ((rfs s2 a2 r hok hc2 hr2 kb h0 h2 hp).2 hp0.1)
        fun r' x => by
          obtain ⟨s', a'⟩ := r'
          simp only [WP.uncurry'_pair] at x ⊢
          exact ⟨x.1, x.2.1, (x.2.2 _ hc.mem).trans hp0.2⟩))) fun r x => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at x ⊢
    exact ⟨x.1.2, x.2.1⟩

set_option maxHeartbeats 16000000 in
/-- **The `Recv` / `NBRecv` / `Wait` / `NBWait` entry on the receive arms, a waiting sender included** (module docstring). -/
theorem syscall.syscall.recv.entCS (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RecvA st s2 ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.recv.entPA hA a hnum D Pz hU hC ni nvm hRV (Arm := fun s2 _ => RecvA st s2)
    (fun {_ _ a2} D2 Pz2 hU2 hs2 hc hrun hRV2 hvm hRS =>
      syscall.handle_recv.sndr hA a2 blk rep D2 Pz2 hU2 hs2 hc hrun hRV2 hvm hRS) hpre

end Fl4ProofsA64.P1.W7.R.ST
