import Fl4ProofsA64.P1.S1aActRecvB
import Fl4ProofsA64.P1.S1aActRecvD
import Fl4ProofsA64.P1.S1aActEntDGen
import Fl4ProofsA64.P1.S1aActFaultX

/-!
P1 (aarch64, Wave 31 slot 3): **`handle_recv` on every arm**, and why `RecvN` / `RecvA` cover no run.

* **`RecvA.not` / `RecvN.not`**: the two arm conditions ask every `cptr` of the same state to look up both a receive cap (`RecvArm`) and a Reply cap, so they
  are false at every state.
* **`syscall.handle_recv.armF`**: the dispatch walk with no condition on the looked-up caps: the exits are `receive_ipc`, `receive_signal`, `cap_fault_recv`
  and the unchanged state.
* **`syscall.handle_recv.allArms`**: from a chain state `handle_recv` keeps `SchedAct` and [J] `RunVcpuInv`, whatever the cap and reply pointers look up
  (cap fault, waiting sender, bound notification of another thread included): `armF` with `cap_fault_recv.schedActX`, `receive_signal` and
  `RecvPre.rfs`.
* **`syscall.syscall.recv.entDF`**: the `Recv` / `NBRecv` / `Wait` / `NBWait` entry with the exit chain. Its per-run premise is the prefix's returns, the clear
  trap flag and `BudgetSuff`; **no arm condition**, so it is not vacuous for the reason `RecvN` / `RecvA` are: the premise asks nothing of the receive.

**Premises**: [P] `P0.ArchTotal`; [J] `RunVcpuInv` and `stA cur ≠ TS_RUNNING_VM` at the start; per run `BudgetSuff`; `UserOK`, `CurRun`, `SysPlace` of the entry
state. No `[S]`.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Rp Nt : Set U64}

/-- **`RecvA` holds at no state** (module docstring). -/
theorem RecvA.not (s : S) : ¬ RecvA st s := by
  intro h
  have x : cspace.lookup_cap st s (L.curW s) 0#u64 ⦃ _ => False ⦄ := by
    refine WP.spec_mono (WP.spec_and (h.1 0#u64) (h.2.1 0#u64)) fun r hr => ?_
    obtain ⟨⟨c, e, hc⟩, q, g, e'⟩ := hr
    rw [e] at e'
    cases e'
    rcases hc with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e
  revert x
  cases cspace.lookup_cap st s (L.curW s) 0#u64 <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- **`RecvN` holds at no state** (module docstring). -/
theorem RecvN.not {A : Type _} {ar : machine.Arch A} (s : S) (a : A) : ¬ W7.R.ST.RecvN st H ar s a :=
  fun h => RecvA.not (st := st) s ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`handle_recv` on every arm**, for any post (module docstring). `E` carries a fact of the looked-up endpoint to `RI`. -/
theorem syscall.handle_recv.armF {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (blk rep : Bool)
    (hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H Rp Nt c ⦄)  -- audit:sat-ok conditional on the looked-up cap: `lookup_cap.os` proves it
    (Post : S → Prop) (h0 : Post s) (E : U64 → Prop)
    (hE : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ p b x rcv z w, r = .Ok (.Endpoint p b x rcv z w) → E p ⦄)  -- audit:sat-ok conditional on an endpoint result
    (CF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => Post s' ⦄)
    (RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep → E e →
      (∀ p g, rc = .Reply p g → p ∈ Rp) → endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => Post s' ⦄)
    (RS : ∀ n, n ∈ Nt → H n = some .ntfn → notification.receive_signal st ar s a (L.curW s) n blk ⦃ s' _ => Post s' ⦄) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => Post s' ⦄ := by
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => Post s' ⦄ := (WP.spec_ok _).2 h0
  unfold syscall.handle_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  refine WP.spec_bind (WP.spec_and (hlk cptr) (hE cptr)) fun r hh => ?_
  obtain ⟨hr, hEr⟩ := hh
  split
  · rename_i c
    have hct := hr c rfl
    split
    all_goals first | exact CF _ _ | skip
    · rename_i p b x rcv z w
      have hpH := hct.1 p b x rcv z w rfl
      split
      · split
        · step with obj.Tcb.reg.spec as ⟨rptr⟩
          refine WP.spec_bind (hlk rptr) fun r1 hr1 => ?_
          split
          · rename_i c1
            have hct1 := hr1 c1 rfl
            split
            all_goals first | exact CF _ _ | skip
            exact RI (capability.Cap.Endpoint p b x _ z w) _ p rfl hpH (hEr p b x _ z w rfl) (fun q g e => hct1.2.2 q g e)
          · split
            all_goals first | exact CF _ _ | exact ok0
        · exact RI (capability.Cap.Endpoint p b x _ z w) _ p rfl hpH (hEr p b x _ z w rfl) (fun q g e => by cases e)
      · exact CF _ _
    · rename_i p b x rcv
      obtain ⟨hpN, hpH⟩ := hct.2.1 p b x rcv rfl
      refine WP.spec_bind (obj.Ntfn.bound_tcb.val s p) fun bd _ => ?_
      split
      · split
        · split
          · exact CF _ _
          · exact RS p hpN hpH
        · exact RS p hpN hpH
      · exact CF _ _
  · split
    all_goals first | exact CF _ _ | exact ok0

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

set_option maxHeartbeats 16000000 in
/-- **`handle_recv` keeps `SchedAct` and [J] `RunVcpuInv` on every arm** (module docstring). -/
theorem syscall.handle_recv.allArms (hA : P0.ArchTotal ar) {s : S} (a : A) (blk rep : Bool) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hs : SchedAct st s) (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) :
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
  refine syscall.handle_recv.armF s a blk rep hlk _ ⟨hs, hRV⟩
    (fun p => ∃ y ∈ OS, NamesA (capA st s y) p .ep)
    (fun cptr => WP.spec_mono (hos cptr) fun r hr p b x rcv z w e => by
      obtain ⟨y, hy, ey, -⟩ := hr _ e
      exact ⟨y, hy, by rw [ey]; exact names_ep⟩)
    (fun cptr lf => syscall.cap_fault_recv.schedActX hA a cptr lf D Pz hc hRV hvm hs)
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
/-- **The `Recv` / `NBRecv` / `Wait` / `NBWait` entry with the exit chain, no arm condition** (module docstring). -/
theorem syscall.syscall.recv.entDF (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (fun _ _ => True)) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
  syscall.syscall.recv.entDP hA a hnum D Pz hU hC ni nvm hRV (Arm := fun _ _ => True)
    (fun {_ _ a2} D2 Pz2 hU2 hs2 hc hrun hRV2 hvm _ =>
      syscall.handle_recv.allArms hA a2 blk rep D2 Pz2 hU2 hs2 hc hrun hRV2 hvm) hpre

end Fl4ProofsA64.P1.W7.R.ST
