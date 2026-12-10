import Fl4ProofsA64.P1.S1aActFault2
import Fl4ProofsA64.P1.S1aActXferX
import Fl4ProofsA64.P1.S1aEntryRpWVD

/-!
P1 (aarch64, A64-P1 Wave-30 slot 3): **`handle_fault` keeps `SchedAct` per call, from chain-state facts.**

`faults.handle_fault.schedAct'` (S1aActFault2) asks for `XG` / `XferOKA` at the fault state, which the S1a chain does not carry. This file
re-walks `faults.handle_fault.rpwv`'s skeleton (S1aEntryRpWVD: `set_fault` as a `DMD.ofFld` step, then `SysPlace` / `SysL` / `SymL` at the
state after it) and calls `endpoint.send_ipc.schedActX` (S1aActXferX), whose transfer facts come from those start-state facts.

* **`faults.handle_fault.schedRvX`**: `handle_fault` keeps `SchedAct`; hypotheses are `handle_fault.rpwv`'s plus `SchedAct s` and the
  resume-action fact `hcur`.

Named premises: [J] `RunVcpuInv` (the chain's), no `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 8000000 in
/-- **`handle_fault` keeps `SchedAct`, from chain-state facts** (module docstring). -/
theorem faults.handle_fault.schedRvXW (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpW st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = i) :
    faults.handle_fault st ar s a i f ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  have R := RV
  have hSA := I.del.sca
  have hTS := I.ts
  have ht := hc.mem
  have q0 := R.blk.1.choose_spec.choose_spec
  have hT := q0.tcbs
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hx : slotIdx i layout.tcb.SLOT_FAULT_HANDLER ∈ OS :=
    hTS i ht _ (by simp [layout.tcb.SLOT_FAULT_HANDLER])
  have hsl : obj.Tcb.slot i layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx i layout.tcb.SLOT_FAULT_HANDLER) := by
    simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
  have hty := (P.ty _ hx).capTy
  unfold faults.handle_fault
  rw [hsl, bind_ok, capA_eq, bind_ok]
  step with obj.Tcb.sc.spec as ⟨sci, esci⟩
  unfold faults.send_fault_ipc
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => (SchedAct st r.2.1 ∧ RunVcpuInv st H.tcbs r.2.1) ∧ (r.1 = false → r.2.1 = s)) ?_ ?_
  swap
  · rintro ⟨x, s2, a2⟩ ⟨h2, e2⟩
    simp only [uncurry_apply_pair]
    split
    · exact (WP.spec_ok _).2 h2
    rename_i hb
    have e2' : s2 = s := e2 (by simpa using hb)
    subst e2'
    obtain ⟨⟨Q3, R3, q3⟩, -, hX3, -, hSg3⟩ := id R.blk
    exact WP.spec_bind (WP.spec_and (sched.set_thread_state.schedAct s2 i sched.TS_INACTIVE q0 ht h2.1)
      (sched.set_thread_state.rvi _ i _ Q3 R3 q3 ht hX3.1 hSg3.sub hRV (Or.inr (hRV.zero ht hvm)))) fun s3 h3 =>
      (WP.spec_ok _).2 ⟨h3.1, h3.2.2⟩
  split
  all_goals first | exact (WP.spec_ok _).2 ⟨⟨hs, hRV⟩, fun _ => rfl⟩ | skip
  rename_i p b x y g gr hcx
  have hpH : H p = some .ep := by
    have := hty.1.1.1 p b x y g gr
    rw [hcx] at this; exact this rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (WP.spec_and (WP.spec_and
    (faults.set_fault.blk (U := ∅) s i f R.blk ht (fun b hb => absurd hb (Set.notMem_empty b)) hc)
    (faults.set_fault.rv s i f hT ht)) (faults.set_fault.fw s i f hT ht)) (faults.set_fault.sc s i f hT ht))
    (faults.set_fault.schedAct s i f hT ht q0.curT (q0.nodes _ q0.cur) hs))) ?_
  rintro s1 ⟨-, ⟨⟨⟨⟨b1, hU1, hc1⟩, rv1⟩, w1⟩, sc1⟩, hs1, ea1, ec1, -⟩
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
  have hdon : (sci != 0#u64) = true → L.mem s1 (scA i) ≠ 0#u64 := fun e => by
    rw [sc1, ← esci]; simpa using e
  refine WP.spec_bind (WP.spec_and (endpoint.send_ipc.schedActX hA s1 a true false b g gr (sci != 0#u64) i p P1 hSA hTS R1.sys
    R1.sym hp b1 hU1 hc1 hdon hpH hRV1 hs1 (fun h0' => by rw [ec1]; exact hcur (by rw [← ea1]; exact h0')))
    (endpoint.send_ipc.rvX hA s1 a true false b g gr (sci != 0#u64) i p P1 hSA hTS R1.sys R1.sym hp b1 hU1 hc1 hdon hpH hRV1
      (by rw [(rv1 i ht).1]; exact hvm))) ?_
  rintro ⟨s2, a1⟩ h2
  exact (WP.spec_ok _).2 ⟨by simpa using h2, fun e => by cases e⟩

/-- **`handle_fault.schedRvXW` over `RpWV`** (the `RpW` half is all it uses). -/
theorem faults.handle_fault.schedRvX (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (RV : RpWV st H Cs OS Vc ia ie Ac s0 s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (hc : CanBlock st H.tcbs Ac s i) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA i) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s)
    (hcur : L.actionW s = 0#u64 → L.curW s = i) :
    faults.handle_fault st ar s a i f ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  faults.handle_fault.schedRvXW hA a i f Pz RV.1 I hks hc hRV hvm hs hcur


/-- **`cap_fault_recv` keeps `SchedAct` from a chain state** (`handle_fault.schedActX` on the current thread): the first component of
`RecvS` (`recv.entA`'s `[S] hCF`). -/
theorem syscall.cap_fault_recv.schedActX (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (cptr : U64) (lf : error.LookupFault) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hc : CanBlock st H.tcbs Ac s (L.curW s))
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hs : SchedAct st s) :
    syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => SchedAct st s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  unfold syscall.cap_fault_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  exact faults.handle_fault.schedRvX hA a _ _ Pz (RpWV.start D.ch.sys D.ch.sym D.ch.blk) D.I D.ch.hks hc hRV hvm hs
    (fun _ => rfl)

end Fl4ProofsA64.P1.W7.R.ST
