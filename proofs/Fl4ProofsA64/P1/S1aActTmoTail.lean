import Fl4ProofsA64.P1.S1aActFaultX
import Fl4ProofsA64.P1.S1aActSendCur

/-!
P1 (aarch64, Wave 31 slot 1): **the timeout-fault tail keeps `SchedAct` and [J] `RunVcpuInv`**
and the current
thread** (`faults.handle_timeout.schedRvXWC`; `.schedRvXW` without the last), with the premise shape of `handle_fault.schedRvXW` (S1aActFaultX); a chain state itself
is the case `s0 = s` (`RpW.start`). Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No [S] / [W].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt Ac : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 8000000 in
/-- **`handle_timeout` keeps `SchedAct`, `RunVcpuInv` and the current thread** (module docstring). -/
theorem faults.handle_timeout.schedRvXWC (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = i) :
    faults.handle_timeout st ar s a i f ⦃ s' _ =>
      SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ⦄ := by
  have R := RV
  have hSA := I.del.sca
  have hTS := I.ts
  have ht := hc.mem
  have q0 := R.blk.1.choose_spec.choose_spec
  have hT := q0.tcbs
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hx : slotIdx i layout.tcb.SLOT_TIMEOUT_HANDLER ∈ OS :=
    hTS i ht _ (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER])
  have hsl : obj.Tcb.slot i layout.tcb.SLOT_TIMEOUT_HANDLER = ok (slotIdx i layout.tcb.SLOT_TIMEOUT_HANDLER) := by
    simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
  have hty := (P.ty _ hx).capTy
  unfold faults.handle_timeout
  rw [hsl, bind_ok, capA_eq, bind_ok]
  unfold faults.send_fault_ipc
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A =>
    SchedAct st r.2.1 ∧ RunVcpuInv st H.tcbs r.2.1 ∧ L.curW r.2.1 = L.curW s) ?_ ?_
  swap
  · rintro ⟨x, s2, a2⟩ h2
    exact (WP.spec_ok _).2 h2
  split
  all_goals first | exact (WP.spec_ok _).2 ⟨hs, hRV, rfl⟩ | skip
  rename_i p b x y g gr hcx
  have hpH : H p = some .ep := by
    have := hty.1.1.1 p b x y g gr
    rw [hcx] at this; exact this rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (WP.spec_and
    (faults.set_fault.blk (U := ∅) s i f R.blk ht (fun b hb => absurd hb (Set.notMem_empty b)) hc)
    (faults.set_fault.rv s i f hT ht)) (faults.set_fault.fw s i f hT ht))
    (faults.set_fault.schedAct s i f hT ht q0.curT (q0.nodes _ q0.cur) hs))) ?_
  rintro s1 ⟨-, ⟨⟨⟨b1, hU1, hc1⟩, rv1⟩, w1⟩, hs1, ea1, ec1, -⟩
  have h0 := R.sys.ly.h0
  have d0 := DMD.ofFld 0#u64 R.blk h0 R.sym R.sys.vr w1
  obtain ⟨R1, k1⟩ := R.dmdK (p := 0#u64) Pz.heap Pz.os hSA Pz.core0 I.del.vr hks
    (fun k hk => by rw [h0] at hk; cases hk) d0 b1
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot :=
    SysPlace.ofXfer Pz R1.sys.sys.stz.1.1.mdbS R1.xs R1.ksb
  have hp : ∀ k, H p = some k → ∃ z ∈ OS, NamesA (capA st s1 z) p k := fun k hk => by
    rw [hpH] at hk; cases hk
    exact ⟨_, hx, by rw [k1.capA hx, hcx]; exact names_ep⟩
  have hRV1 : RunVcpuInv st H.tcbs s1 := hRV.rvSt rv1
  refine WP.spec_bind (WP.spec_and (WP.spec_and (endpoint.send_ipc.schedActX hA s1 a true false b g gr false i p P1 hSA hTS R1.sys
    R1.sym hp b1 hU1 hc1 (fun e => by cases e) hpH hRV1 hs1
    (fun h0' => by rw [ec1]; exact hcur (by rw [← ea1]; exact h0')))
    (endpoint.send_ipc.rvX hA s1 a true false b g gr false i p P1 hSA hTS R1.sys R1.sym hp b1 hU1 hc1
      (fun e => by cases e) hpH hRV1 (by rw [(rv1 i ht).1]; exact hvm)))
    (endpoint.send_ipc.curX hA s1 a true false b g gr i p P1 hSA hTS R1.sys R1.sym hp b1 hU1 hc1 hpH hRV1 hs1
      (fun h0' => by rw [ec1]; exact hcur (by rw [← ea1]; exact h0')))) ?_
  rintro ⟨s2, a1⟩ h2
  simp only [WP.uncurry'_pair] at h2
  exact (WP.spec_ok _).2 ⟨h2.1.1, h2.1.2, h2.2.trans ec1⟩

/-- `schedRvXWC` without the current thread. -/
theorem faults.handle_timeout.schedRvXW (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = i) :
    faults.handle_timeout st ar s a i f ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  WP.spec_mono (faults.handle_timeout.schedRvXWC hA a i f Pz RV I hks hc hRV hvm hs hcur) fun _ h => ⟨h.1, h.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
