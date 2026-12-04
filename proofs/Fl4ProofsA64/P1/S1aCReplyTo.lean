/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 5): **the Reply's timeout fault after its transfer**.

* **`XferSlots2`**: two transfers' slot facts in a row (Architect ruling 03:42Z, item 3).
* **`faults.handle_timeout.rpw`**: from S1aCReplyW's bundle `RpW s0 s` (one transfer since `s0`), the timeout fault
  IPC to the thread's timeout-handler endpoint: `set_fault` (S1aCReplyT's `FldW`, `DMD.ofFld`, `RpW.dmdK`), then
  MdbSendQ's `send_ipc.recvS` / `blockS` at the placement after the first transfer (`SysPlace.ofXfer`); the endpoint is
  typed by the handler slot's `SlotTy` there and named by that slot (`TcbSlotsOS`).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5).
-/
import Fl4ProofsA64.P1.S1aCReplyW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **Two transfers' slot facts in a row**, each with its memory carry (for R2's image, applied twice). -/
def XferSlots2 (H : Heap) (OS Vc : Set U64) (s r : S) : Prop :=
  ∃ q, XferSlots st OS s q ∧ XV st H OS Vc s q ∧ XferSlots st OS q r ∧ XV st H OS Vc q r

variable (st) in
/-- The Reply walk's end post from `s0`. -/
def RpPost (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s0 s : S) : Prop :=
  SysL st H Cs OS ia ie s ∧ SymL st H Cs s ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s ∧ XC st OS Vc s0 s ∧
    XV st H OS Vc s0 s ∧ XferSlots2 st H OS Vc s0 s

theorem RpW.post {s0 s : S} (R : RpW st H Cs OS Vc ia ie Ac s0 s) : RpPost st H Cs OS Vc ia ie Ac s0 s :=
  ⟨R.sys, R.sym, R.blk, R.xc, R.xv, s, R.xs, R.xv, XferSlots.refl s, XV.refl s⟩

set_option maxHeartbeats 8000000 in
/-- **The timeout fault IPC after the Reply's transfer** (module docstring). -/
theorem faults.handle_timeout.rpw (hA : P0.ArchTotal ar) {Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (R : RpW st H Cs OS Vc ia ie Ac s0 s)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s0))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt)
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) :
    faults.handle_timeout st ar s a i f ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have ht := hc.mem
  have h0 := R.sys.ly.h0
  have q0 := R.blk.1.choose_spec.choose_spec
  have hT := q0.tcbs
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hx : slotIdx i layout.tcb.SLOT_TIMEOUT_HANDLER ∈ OS :=
    hTS i ht _ (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])
  have hs : obj.Tcb.slot i layout.tcb.SLOT_TIMEOUT_HANDLER = ok (slotIdx i layout.tcb.SLOT_TIMEOUT_HANDLER) := by
    simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
  have hty := (P.ty _ hx).capTy
  unfold faults.handle_timeout
  rw [hs, bind_ok, capA_eq, bind_ok]
  unfold faults.send_fault_ipc
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => RpPost st H Cs OS Vc ia ie Ac s0 r.2.1) ?_ ?_
  swap
  · rintro ⟨x, s2, a2⟩ h2
    exact (WP.spec_ok _).2 h2
  split
  all_goals first | exact (WP.spec_ok _).2 R.post | skip
  rename_i p b x y g gr hcx
  have hpH : H p = some .ep := by
    have := hty.1.1.1 p b x y g gr
    rw [hcx] at this; exact this rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and
    (faults.set_fault.blk (U := ∅) s i f R.blk ht (fun b hb => absurd hb (Set.notMem_empty b)) hc)
    (faults.set_fault.rv s i f hT ht)) (faults.set_fault.fw s i f hT ht))) ?_
  rintro s1 ⟨-, ⟨⟨b1, -, hc1⟩, rv1⟩, w1⟩
  obtain ⟨R1, k1⟩ := R.dmdK (p := 0#u64) Pz.heap Pz.os hSA Pz.core0 hvr hks
    (fun k hk => by rw [h0] at hk; cases hk) (DMD.ofFld 0#u64 R.blk h0 R.sym R.sys.vr w1) b1
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot :=
    SysPlace.ofXfer Pz R1.sys.sys.stz.1.1.mdbS R1.xs R1.ksb
  have hp : ∀ k, H p = some k → ∃ z ∈ OS, NamesA (capA st s1 z) p k := fun k hk => by
    rw [hpH] at hk; cases hk
    exact ⟨_, hx, by rw [k1.capA hx, hcx]; exact names_ep⟩
  have hr1 : L.mem s1 (stA i) ≠ sched.TS_INACTIVE := by rw [(rv1 i ht).1]; exact hrun
  have hRV1 : RunVcpuInv st H.tcbs s1 := hRV.rvSt rv1
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [R1.ksb]; exact hks
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s1) Pt := by rw [R1.ksb]; exact hvr
  by_cases hst1 : L.epState s1 p = 2#u64
  · refine WP.spec_bind (endpoint.send_ipc.recvS (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) hA a true false b g
      gr false i p P1 b1 hSA hTS R1.sys R1.sym hpH hst1 hp hc1 hr1 (fun e => by cases e) hRV1) fun r hh => ?_
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hh
    have carry := hh.2.2.2 hks1 hvr1
    exact (WP.spec_ok _).2 ⟨hh.1, hh.2.1, hh.2.2.1, R1.xc.trans carry.1, R1.xv.trans carry.2.1, s1, R1.xs,
      R1.xv, carry.2.2, carry.2.1⟩
  · obtain ⟨⟨Q2, R2, q2⟩, -⟩ := id b1
    have hst0 : L.epState s1 p = 0#u64 ∨ L.epState s1 p = 1#u64 := by
      rcases ep_state3 q2 hpH with e0 | e0 | e0
      · exact Or.inl e0
      · exact Or.inr e0
      · exact absurd e0 hst1
    refine WP.spec_bind (endpoint.send_ipc.blockS (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) a true false b g gr
      false i p P1 b1 hSA R1.sys R1.sym hpH hst0 hp (fun _ => hc1) hr1) fun r hh => ?_
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hh
    have carry := hh.2.2.2 hks1 hvr1
    exact (WP.spec_ok _).2 ⟨hh.1, hh.2.1, hh.2.2.1, R1.xc.trans carry.1, R1.xv.trans carry.2.1, s1, R1.xs,
      R1.xv, Or.inl fun z hz => carry.2.2.capA hz, carry.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
