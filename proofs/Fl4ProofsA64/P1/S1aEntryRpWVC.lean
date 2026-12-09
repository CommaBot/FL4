/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (ii-b)): **the receive / fault walks with `VKeep` and `IrqN`** (prefix `rpwvc_`).

* **`RpWI`**: `RpWV` and `IrqN` at the end (the residual obligation of `DelIn.ofRpWV`, carried by the walk).
* **`IrqN.ofK`**, **`VKeep.dmdS`** (a `DMD` step keeps the VCPU frame), **`DelIn.ofCarry`** (`DelIn` after a step from its carry
  `XC` / `XV`, `VKeep` and `IrqN`).
* **`receive_from_sender.rpwv`**: `receive_from_sender.rpw` over S1aEntryRpWVA's `do_ipc_transfer.xjV`; the dequeue, `unblock_sporadic`
  and the sender's tail are `DMD` steps (`VKeep.dmdS`, `IrqN.ofK`).

Named premises: none new. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVA
import Fl4ProofsA64.P1.S1aCRecv

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop} {S0 : S} {Xq : Set U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **The Reply walk's bundle with the VCPU frame and `IrqN` at its end**. -/
def RpWI (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s0 s : S) : Prop :=
  RpWV st H Cs OS Vc ia ie Ac s0 s ∧ IrqN st (L.ksb s) s

/-- A step keeping every `OS` word keeps `IrqN` (`IrqN.oka`), the state block fixed. -/
theorem IrqN.ofK (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) {a b : S} (ha : L.ksb a = L.ksb S0)
    (hb : L.ksb b = L.ksb a) (h : IrqN st (L.ksb a) a) (k : OSKeep st OS a b) : IrqN st (L.ksb b) b := by
  have hIO : IrqOK OS (OSN OS (L.ksb S0)) (L.ksb a) := by rw [ha]; exact I.del.irq
  rw [hb]; exact IrqN.oka hIO h (OKA.of_osk k)

/-- **A `DMD p` step keeps the VCPU frame** (`SW.dmd`'s `VKeep.of_kwd8` call). -/
theorem VKeep.dmdS {p : U64} {a b : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty S0) (vk : VKeep st H.tcbs Vc S0 a)
    (hb : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq a)
    (d : DMD st H Cs p a b) : VKeep st H.tcbs Vc a b :=
  VKeep.of_kwd8 I.del.os I.del.vc I.del.sca hb.1.choose_spec.choose_spec hb.2.2.1.1 hb.2.2.2.2.sub
    (fun _ he => he) (I.vty.keep vk) d.w

/-- **`DelIn` after a step, from its carry** (`DelIn.ofRpWV` over the carry `XC` / `XV` and `VKeep`). -/
theorem DelIn.ofCarry {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (xc : XC st OS Vc s0 s)
    (xv : XV st H OS Vc s0 s) (vk : VKeep st H.tcbs Vc s0 s) (hirq : IrqN st (L.ksb s) s) :
    DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := vk.ksb
  have vs : VsKeep st (L.ksb s0) Pt s0 s := xv.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keep vk
      ty := I.tyk s0 s I.ty vs
      irq := hirq
      vcc := xc.2.1.1 I.vcc
      fu := xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk

set_option maxHeartbeats 8000000 in
/-- **`receive_from_sender` with `VKeep` and `IrqN`**: `receive_from_sender.rpw` over `ipc.do_ipc_transfer.xjV`, the tail
`DMD` steps by `VKeep.dmdS` / `IrqN.ofK`. -/
theorem receive_from_sender.rpwv (hA : P0.ArchTotal ar)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A) (thread e reply : U64)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (W : SW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0)) (hirq : IrqN st (L.ksb s0) s0)
    (hc : CanBlock st H.tcbs Ac s thread) (hrun : L.mem s (stA thread) ≠ sched.TS_INACTIVE)
    (hH : H e = some .ep) (hst1 : L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hr : reply ≠ 0#u64 → reply ∈ H.replies ∧ (L.mem s (rTcbA reply) = 0#u64 ∨ L.mem s (rTcbA reply) = thread))
    (hrc : reply ≠ 0#u64 → ∃ x ∈ OS, ∃ g, capA st s x = .Reply reply g)
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA thread) ≠ sched.TS_RUNNING_VM) :
    endpoint.receive_from_sender st ar s a thread e reply ⦃ s' _ => RpWI st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have hSA := I.del.sca
  have hTS := I.ts
  have hvr := I.del.vr
  have R := W.1
  have h := R.blk
  have h0 := R.sys.ly.h0
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt := by rw [R.ksb]; exact hvr
  obtain ⟨⟨Q, Rq, q⟩, hB, hX, hS, hSg⟩ := id h
  have hT := q.tcbs
  have ht := hc.mem
  obtain ⟨hdT, hbe, hds, -⟩ := ep_head q hH (Or.inl rfl) hst1
  have hds := hds rfl
  set hd := (L.epQ s e).head with hhd
  have hdt : hd ≠ thread := fun e' => hc.nb (by rw [← e', hds]; exact Or.inl rfl)
  have hdi : L.idleW s ≠ hd := fun e' => hB.idleNB (by rw [e', hds]; exact Or.inl (Or.inl rfl))
  have hr' : reply ≠ 0#u64 → reply ∈ H.replies ∧ L.mem s (rTcbA reply) = 0#u64 := fun h0' => by
    obtain ⟨h1, h2⟩ := hr h0'
    exact ⟨h1, h2.resolve_right fun e' => hX.noref (hT _ ht) hc.nrp (fun e2 => hc.nb (Or.inr (Or.inl e2))) _ h1 e'⟩
  unfold endpoint.receive_from_sender
  step with endpoint.get_queue.spec as ⟨qq, eq⟩
  subst eq
  refine WP.spec_bind (endpoint.ep_dequeue.sysLS P h hSA R.sys R.sym hH hst1 hp) ?_
  rintro s1 ⟨B1, Y1, b1, P1, d1, f1, ea1, -, ei1, o1⟩
  obtain ⟨k1, t1, v1⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA hvr' hks' R.sys.ly.ksw P.core0 q hSg.sub
    (fun _ he => he) d1.w
  have ek1 : L.ksb s1 = L.ksb s := d1.w.1
  have vk0 : VKeep st H.tcbs Vc s0 s := W.2.2
  have ir0 : IrqN st (L.ksb s) s := IrqN.ofK I rfl R.ksb hirq W.2.1
  have vk1 : VKeep st H.tcbs Vc s0 s1 := vk0.trans (VKeep.dmdS I vk0 h d1)
  have ir1 : IrqN st (L.ksb s1) s1 := IrqN.ofK I R.ksb ek1 ir0 k1
  have I1 := DelIn.ofCarry I (R.xc.trans (XC.keep k1 t1)) (R.xv.trans (XV.keep v1 k1)) vk1 ir1
  step with obj.Tcb.block_badge.any as ⟨badge, _⟩
  step with obj.Tcb.block_flags.any as ⟨flags, _⟩
  simp only [lift, Aeneas.Std.bind_ok]
  refine WP.spec_bind (ipc.do_ipc_transfer.xjV hA a P1 hSA hTS (by rw [ek1]; exact hks') (by rw [ek1]; exact hvr') B1 Y1 b1 hdT ht I1 ir1) ?_
  rintro s2 ⟨J, c2, x2, S2, sd2⟩
  have ek2 : L.ksb s2 = L.ksb s := J.lv.ksb.trans ek1
  have vk2 : VKeep st H.tcbs Vc s0 s2 := vk1.trans sd2.1
  have ir2 : IrqN st (L.ksb s2) s2 := sd2.2.2 ir1
  obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := id J.blk
  refine WP.spec_bind (WP.spec_and (WP.spec_and (endpoint.unblock_sporadic.snd (E := fun _ => False) hd J.blk J.sys.vr
    J.sym hdT) (endpoint.unblock_sporadic.all s2 hd q2 hB2 hX2 hS2 hSg2 hdT))
    (endpoint.unblock_sporadic.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s2 hd q2 hX2 hS2 hdT)) ?_
  rintro s3 ⟨⟨⟨T3, b3⟩, ⟨-, -, -, -, -, ea3, -, ei3, f3, r3⟩⟩, fk3⟩
  -- the step to `s3` (no liveness word written) and the bundle there
  have d3 : DMD st H Cs 0#u64 s2 s3 := SndT.dmd J.blk h0 J.sym T3 (fun _ hq => (hq : False).elim)
    (EpM.ofFootDX J.blk (Foot.d fk3))
  obtain ⟨B3, Y3⟩ := SysL.dfMDO P.heap P.os J.blk hSA (fun k hk => by rw [h0] at hk; cases hk) J.sys d3
  obtain ⟨k3, t3, v3⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA (by rw [ek2]; exact hvr') (by rw [ek2]; exact hks')
    J.sys.ly.ksw P.core0 q2 hSg2.sub (fun _ he => he) d3.w
  have ek3 : L.ksb s3 = L.ksb s := d3.w.1.trans ek2
  have vk3 : VKeep st H.tcbs Vc s0 s3 := vk2.trans (VKeep.dmdS I vk2 J.blk d3)
  have ir3 : IrqN st (L.ksb s3) s3 := IrqN.ofK I vk2.ksb d3.w.1 ir2 k3
  have k03 : ∀ z ∈ OS, capA st s1 z = capA st s0 z := fun z hz => ((W.2.1.trans' k1).capA hz)
  -- the close from `s3`
  have fin : ∀ {s' : S} {p : U64}, DMD st H Cs p s3 s' → (BK s') →
      (∀ k, H p = some k → ∃ x ∈ OS, NamesA (capA st s3 x) p k) → RpWI st H Cs OS Vc ia ie Ac s0 s' := by
    intro s' p d b' hp3
    obtain ⟨⟨Q3, R3, q3⟩, -⟩ := id b3
    obtain ⟨S', Y'⟩ := SysL.dfMDO P.heap P.os b3 hSA hp3 B3 d
    obtain ⟨k', t', v'⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA (by rw [ek3]; exact hvr') (by rw [ek3]; exact hks')
      B3.ly.ksw P.core0 q3 b3.2.2.2.2.sub (fun _ he => he) d.w
    exact ⟨⟨⟨S', Y', b', R.xc.trans ((XC.keep k1 t1).trans (c2.trans ((XC.keep k3 t3).trans (XC.keep k' t')))),
      R.xv.trans ((XV.keep v1 k1).trans (x2.trans ((XV.keep v3 k3).trans (XV.keep v' k')))),
      XferSlots.before k03 (S2.keep fun z hz => (k3.trans' k').capA hz)⟩,
      vk3.trans (VKeep.dmdS I vk3 b3 d)⟩, IrqN.ofK I vk3.ksb d.w.1 ir3 k'⟩
  -- facts at `s3`
  have F : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
      K.val ≠ 3392 → L.mem s3 (wa y K) = L.mem s (wa y K) :=
    fun y hy K h0' hK hK8 h1 h2' h9 => (f3 y hy K hK hK8).trans ((J.fr y hy K h0' hK hK8 h9).trans
      (f1 y hy K hK hK8 h1 h2'))
  have st3 : ∀ y ∈ H.tcbs, L.mem s3 (stA y) = L.mem s (stA y) := fun y hy => by
    rw [stA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have iq3 : ∀ y ∈ H.tcbs, L.mem s3 (inqA y) = L.mem s (inqA y) := fun y hy => by
    rw [inqA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ea : L.actionW s3 = L.actionW s := ea3.trans (J.act.trans ea1)
  have ei : L.idleW s3 = L.idleW s := ei3.trans (J.lv.idle.trans ei1)
  have hds3 : L.mem s3 (stA hd) = sched.TS_BLOCKED_ON_SEND := (st3 hd hdT).trans hds
  have rv3 : L.mem s3 (runVcpuA thread) = 0#u64 :=
    (F thread ht 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans (hRV.zero ht hvm)
  obtain ⟨⟨Q3, R3, q3⟩, hB3, hX3, hS3, hSg3⟩ := id b3
  obtain ⟨dq, dr, da⟩ := blocked_out q3 hdT (by rw [hds3]; exact blocked_not_runnable (Or.inl rfl))
  have hXc : ExcT {y | y ∈ (∅ : Set U64) ∨ y = hd} hd := fun y hy => by simpa using hy
  have hx3 : hd ∈ {y | y ∈ (∅ : Set U64) ∨ y = hd} := Or.inr rfl
  have rt3 : ∀ r ∈ H.replies, L.mem s3 (rTcbA r) = L.mem s (rTcbA r) := fun r hr0 =>
    (r3 r hr0).trans ((J.lv.r r hr0 _ (by unfold LvRO; simp [layout.reply.TCB]) id).trans
      (o1 _ (hSg.sub _ (hX.1.tcbW hr0))))
  have sc3 : L.mem s3 (scA hd) = L.mem s (scA hd) := by
    rw [scA_eq]; exact F hd hdT _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hdA : L.mem s3 (scA hd) ≠ 0#u64 → L.mem s3 (scA hd) ∈ Ac := fun h0' => by
    rw [sc3] at h0' ⊢
    exact hB.sact hd hdT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hds]; exact Or.inl rfl)))))))
      h0'
  have hz3 : DbgTz st H.tcbs Cs s3 := XInv.dbg hX3
  have lhd : LiveQ st H Cs s3 hd := LiveQ.tcb hdT (Or.inl (by rw [hds3]; simp [sched.TS_BLOCKED_ON_SEND,
    sched.TS_INACTIVE]))
  have lth : LiveQ st H Cs s3 thread := LiveQ.tcb ht (Or.inl (by rw [st3 thread ht]; exact hrun))
  have n00 : ∀ k, H 0#u64 = some k → ∃ x ∈ OS, NamesA (capA st s3 x) 0#u64 k := fun k hk => by
    rw [h0] at hk; cases hk
  -- the tails
  have E1 : ∀ cd : Bool, reply ≠ 0#u64 → ipc.reply_push st ar s3 a hd thread reply cd ⦃ s' _ =>
      RpWI st H Cs OS Vc ia ie Ac s0 s' ⦄ := fun cd hne => by
    obtain ⟨hrR, hrz⟩ := hr' hne
    obtain ⟨x, hx, g, hxc⟩ := hrc hne
    have hcap3 : capA st s3 x = .Reply reply g := by
      have e1 : capA st s1 x = .Reply reply g := (k1.capA hx).trans hxc
      have e2 : capA st s2 x = .Reply reply g := (S2.keepCap hx (by rw [e1]; exact fun h => by cases h)
        (fun p b i ee => by rw [e1]; exact fun h => by cases h)).trans e1
      exact (k3.capA hx).trans e2
    refine WP.spec_mono (WP.spec_and (ipc.reply_push.snd hA a hd thread reply cd b3 B3.vr Y3 hXc (Or.inl hx3) hdT dq dr
      da (by rw [ei]; exact hdi) (by rw [hds3]; exact send_ne) hrR hne (by rw [rt3 _ hrR]; exact hrz) ht (Ne.symm hdt)
      (by rw [iq3 _ ht]; exact hc.nq) (by rw [iq3 _ ht]; exact hc.nr) (by rw [ea]; exact hc.na)
      (by rw [ei]; exact hc.ni) hdA rv3)
      (ipc.reply_push.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) hA s3 a hd thread reply cd q3 hXc
        (Or.inl hx3) hB3 hX3 hS3 hSg3 hdT dq dr da (by rw [ei]; exact hdi) (by rw [hds3]; exact send_ne) hrR hne
        (by rw [rt3 _ hrR]; exact hrz) ht hdA rv3)) ?_
    rintro ⟨s', a'⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨⟨T', b', -, -⟩, fk⟩ := hh
    refine fin (p := reply) (SndT.dmd b3 h0 Y3 T' (fun z hz => ?_) (EpM.ofFootDX b3 fk)) b' (fun k hk => ?_)
    · rcases hz with e' | e' | e' | e' | hz
      · exact Or.inl e'
      · rw [e']; exact Or.inr (Or.inr lhd)
      · rw [e']; exact Or.inr (Or.inr lth)
      · rw [e']
        by_cases h0' : L.mem s3 (scA hd) = 0#u64
        · exact Or.inr (Or.inl h0')
        · obtain ⟨hn, hntc, -⟩ := hX3.2.2.bound hd hdT h0'
          exact Or.inr (Or.inr (LiveQ.sc hn (Or.inl (by rw [hntc]; exact ne0_of_heap h0 hdT))))
      · exact (DbgIT.live hz3 hz).elim (fun e0 => Or.inr (Or.inl e0)) (fun l => Or.inr (Or.inr l))
    · have e : H reply = some .reply := hrR
      rw [e] at hk; cases hk
      exact ⟨x, hx, by rw [hcap3]; exact names_reply⟩
  have E1' : ∀ ftype : U64, reply ≠ 0#u64 → (do
      let i3 ← obj.Tcb.sc st hd s3
      let can_donate ← if (i3 != 0#u64) = true then ok (ftype != fl4_abi.consts.fault.Timeout) else ok false
      ipc.reply_push st ar s3 a hd thread reply can_donate) ⦃ s' _ => RpWI st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    intro ftype hne
    step with obj.Tcb.sc.spec as ⟨i3, _⟩
    split <;> (try simp only [Aeneas.Std.bind_ok]) <;> exact E1 _ hne
  have E2 : (do
      let s4 ← sched.set_thread_state st s3 hd sched.TS_INACTIVE
      ok (s4, a)) ⦃ s' _ => RpWI st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.snd hd _ b3 B3.vr Y3 hdT
      (by rw [hds3]; exact send_ne.1))
      (sts_all s3 hd _ Q3 R3 q3 hB3 hX3 hS3 hSg3 hdT not_blocked_inactive inactive_ne
      (Or.inl hx3) (hX3.noref (q3.tcbs _ hdT) (by rw [hds3]; exact send_ne.1) (by rw [hds3]; exact send_ne.2))
      ⟨fun c hc' p hp hm => absurd hm (q3.notQ hdT dq hc' hp),
        fun c hc' hm => absurd hm (q3.notR hdT dr hc'), fun e' => absurd e' da⟩))
      (sched.set_thread_state.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 hd _ q3 hdT))
      fun s4 hh => ?_
    obtain ⟨⟨⟨T4, -⟩, h4, hB4, hX4, hS4, hSg4, -, -⟩, fk4⟩ := hh
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact fin (p := 0#u64) (SndT.dmd b3 h0 Y3 T4 (fun z hz => by rw [hz]; exact Or.inr (Or.inr lhd))
      (EpM.ofFootDX b3 (Foot.d fk4))) ⟨⟨Q3, R3, h4.congrX empty_congr'⟩, hB4, hX4, hS4, hSg4⟩ n00
  have E3 : (do
      let s4 ← sched.set_thread_state st s3 hd sched.TS_RUNNING
      let s5 ← sched.possible_switch_to st s4 hd
      ok (s5, a)) ⦃ s' _ => RpWI st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.snd hd _ b3 B3.vr Y3 hdT
      (by rw [hds3]; exact send_ne.1))
      (sts_all s3 hd _ Q3 R3 q3 hB3 hX3 hS3 hSg3 hdT not_blocked_running running_ne
      (Or.inl hx3) (hX3.noref (q3.tcbs _ hdT) (by rw [hds3]; exact send_ne.1) (by rw [hds3]; exact send_ne.2))
      ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩))
      (sched.set_thread_state.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 hd _ q3 hdT))
      fun s4 hh => ?_
    obtain ⟨⟨⟨T4, e4⟩, h4, hB4, hX4, hS4, hSg4, -, k4⟩, fk4⟩ := hh
    have h4' := h4.congrX empty_congr'
    have b4 : BK s4 := ⟨⟨Q3, R3, h4'⟩, hB4, hX4, hS4, hSg4⟩
    refine WP.spec_bind (WP.spec_and (sched.possible_switch_to.snd (E := fun q => q = hd) hd b4 T4.vr T4.sym hdT
      (by rw [e4]; exact runnable_running) (fun h0' => by rw [k4.scf hdT] at h0' ⊢; exact hdA h0'))
      (sched.possible_switch_to.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 hd h4' hdT))
      fun s5 hh => ?_
    obtain ⟨⟨T5, b5⟩, fk5⟩ := hh
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact fin (p := 0#u64) (SndT.dmd b3 h0 Y3 (T4.trans T5) (fun z hz => by rw [hz]; exact Or.inr (Or.inr lhd))
      (EpM.ofFootDX b3 ((Foot.d fk4).trans (Foot.d fk5)))) b5 n00
  step with obj.Tcb.fault_type.any as ⟨ftype⟩
  repeat' split
  all_goals first
    | exact E2
    | exact E3
    | (rename_i hh; exact E1' ftype (by simpa using hh))


end Fl4ProofsA64.P1.W7.R.ST
