/-
P3 (aarch64, A64 P7, line `rich`, E0 part 2): **the abstract side of `w1r`**: the spec heap with the root CNode's new caps,
the spec state, the P1 heap, the typed heap, the slots and the ghosts (module docstring of `P3/A64WitRichLayA` for the world).

* `rcapOf nc i`: root CNode slot `i`'s cap at `w1r` (`w1`'s `capOf`, the five `w1v` caps, `Vcpu vb` / `Vcpu vr`, the device
  Untyped); `richCsA`, `richOrigA` (every non-`Null` root slot is original), `richG` (every written root slot a singleton
  chain, `w1`'s three insert pairs kept; the `w1v` caps were not in `w1G`), `w1Par` is unchanged (the new caps have no parent);
* `richKA` / `richSA` / `richSUA` / `richWSA`: the spec heap and states (`richWSA` is the post-`schedule` state, as `witSAc`);
* `richH` (P1 heap: the new objects are `tcb` / `other 12` / `other 13` / `other 21`), `richThA`, `richOS`, `richZA` / `richWZA`;
* `richMA`: `tv` on core 0.

Definitions and lookup lemmas only; no record field. Hypotheses: none beyond the layout. New module.
-/
import Fl4ProofsA64.P3.A64WitRichLayA
import Fl4ProofsA64.P3.A64WitJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## The root CNode's caps -/

/-- **Root CNode slot `i`'s cap at `w1r`.** -/
def rcapOf (nc i : Nat) : capability.Cap :=
  if 53 + nc ≤ i ∧ i < 58 + nc then newC (i - (53 + nc))
  else if 58 + nc ≤ i ∧ i < 60 + nc then vcC (i - (58 + nc))
  else if i = 62 + nc then tvC
  else if i = 63 + nc then devC else capOf nc i

/-- The spec root CNode's contents. -/
def richCsA (nc : Nat) : Fl4SpecA64.CnodeContents := fun idx =>
  if idx.length = 13 then some (absCapA (rcapOf nc (blvA idx))) else none

/-- Every non-`Null` root slot is an original cap. -/
def richOrigA (nc : Nat) (x : Fl4SpecA64.CslotPtr) : Bool :=
  if x.1 = specPtr (bwv RRb) ∧ x.2.length = 13 then decide (rcapOf nc (blvA x.2) ≠ .Null) else false

/-- The written root slots other than 2 / 3 / 10 (the insert sources), as indices. -/
def richSingle (nc : Nat) : List Nat :=
  (List.range (64 + nc)).filter fun i => decide (rcapOf nc i ≠ .Null ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 10)

/-- **The CDT ghost at `w1r`.** -/
def richG (nc : Nat) : List (List U64) :=
  [[rs 2, ts 0#u64], [rs 3, ts 1#u64], [rs 10, ts 2#u64]] ++ (richSingle nc).map fun i => [rs i]

theorem richSingle_mem {nc i : Nat} :
    i ∈ richSingle nc ↔ i < 64 + nc ∧ rcapOf nc i ≠ .Null ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 10 := by
  simp [richSingle]

/-! ## The spec heap and states -/

open Classical in
/-- **The spec heap at `w1r`.** -/
def richKA (kb ib : U64) (nc : Nat) (now mt sl : U64) : Fl4SpecA64.KHeap := fun p =>
  if p = specPtr (bwv TVn) then some (.tcb tcbVmA)
  else if p = specPtr (bwv VRn) then some (.archObj (.vcpu vcpuRA))
  else if p = specPtr (bwv VBn) then some (.archObj (.vcpu vcpuBA))
  else if p = specPtr (bwv RTb) then some (.tcb rootTcbBA)
  else if p = specPtr (bwv RRb) then some (.cnode 13 (richCsA nc))
  else if p = specPtr (bwv FRn) then some (.archObj (.dataPage false .armLargePage))
  else w1vKA kb ib nc now mt sl p

/-- **The abstract state at `w1r`** (pre-`schedule`; heap and CSpace; as `w1vSA`). -/
def richSA (kb ib : U64) (nc : Nat) (now mt sl : U64) : Fl4SpecA64.State Unit :=
  { w1vSA kb ib nc now mt sl with kheap := richKA kb ib nc now mt sl, isOriginalCap := richOrigA nc }

/-- With the user words `uw` (as `w1SUA`). -/
def richSUA (kb ib : U64) (nc : Nat) (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  { richSA kb ib nc now mt sl with machineState.underlyingMemory := userBytesA uw }

/-- The root TCB after `schedule` with the message `c0`, bound to `vb`. -/
def witTcbRA (c0 : WitMsg) : Fl4SpecA64.Tcb :=
  { rootTcbBA with
    tcbArch := { rootTcbBA.tcbArch with
      tcbContext := { rootTcbBA.tcbArch.tcbContext with userRegs := witRegs c0 } } }

/-- **The post-`schedule` abstract state** (the root TCB current, as `witSAc`). -/
def richWSA (c0 : WitMsg) (kb ib : U64) (nc : Nat) (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  { richSUA kb ib nc now mt sl uw with
    kheap := Function.update (richKA kb ib nc now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbRA c0)))
    curThread := specPtr (bwv RTb)
    curSc := specPtr (bwv SCb)
    schedulerAction := .resumeCurThread }

/-- **The post-`schedule` store**: `witM`'s nine words over `w1r`'s memory. -/
def richWS (c0 : WitMsg) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : BS :=
  BS.of (witM c0 (richFM nc (w1M KB IB nc r now mt sl uw))) KB 0#u64

/-- **The multi-core state**: `w1`'s with `tv` on core 0. -/
def richMA (ib : U64) (nc : Nat) : Fl4SpecA64.McState :=
  { w1MA ib nc with
    tcbAffinity := fun p => if p = specPtr (bwv TVn) then some 0 else (w1MA ib nc).tcbAffinity p }

/-! ## The P1 heap, the typed heap, the slots, the ghosts -/

/-- **The P1 heap at `w1r`**: `w1`'s and the `w1v` / new objects. -/
def richH (kb ib : U64) (nc : Nat) : Heap := fun q =>
  if q.val = TVn then some .tcb
  else if q.val = VRn ∨ q.val = VBn then some (.other 12)
  else if q.val = FRn then some (.other 21)
  else if q.val = S2n ∨ q.val = HWn then some (.other 13)
  else if q.val = T2n ∨ q.val = UPn then some (.other 12)
  else w1H kb ib nc q

/-- **The typed heap at `w1r`.** -/
def richThA (kb ib : U64) (nc : Nat) : TypedHeapA := fun p =>
  if p = bwv TVn then some .tcb
  else if p = bwv VRn ∨ p = bwv VBn then some (.other 4096)
  else w1vThA kb ib nc p

/-- **The slots at `w1r`**: `w1`'s and `tv`'s seven TCB slots. -/
def richOS (kb ib : U64) (nc : Nat) : Set U64 :=
  w1OS kb ib nc ∪ {x | ∃ i : U64, i.val < 7 ∧ x = slotIdx (bwv TVn) i}

/-- The VCPUs. -/
def richV : Set U64 := {bwv VBn, bwv VRn}

/-- **The ghosts at `w1r`** (pre-`schedule`). -/
def richZA (kb ib : U64) (nc : Nat) : XSetsA :=
  { w1vZA kb ib nc with
    th := richThA kb ib nc
    G := ⟨richG nc, w1Par⟩
    T := (richH kb ib nc).tcbs
    C := (richH kb ib nc).scs
    V := richV }

/-- **The ghosts after `schedule`** (core 0's current thread and SC, as `witZA`). -/
def richWZA (kb ib : U64) (nc : Nat) : XSetsA :=
  { richZA kb ib nc with
    curOf := Function.update (richZA kb ib nc).curOf 0 (specPtr (bwv RTb))
    curScOf := Function.update (richZA kb ib nc).curScOf 0 (specPtr (bwv SCb)) }

section lk
variable {kb ib now mt sl : U64} {nc : Nat}

theorem vRT' : (bwv RTb).val = RTb := bwv_val (by norm_num)

theorem sp_tv_ne_vr : specPtr (bwv TVn) ≠ specPtr (bwv VRn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vTV, vVR] at this; omega
theorem sp_tv_ne_vb : specPtr (bwv TVn) ≠ specPtr (bwv VBn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vTV, vVB] at this; omega
theorem sp_vr_ne_vb : specPtr (bwv VRn) ≠ specPtr (bwv VBn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVR, vVB] at this; omega
theorem sp_tv_ne_rt : specPtr (bwv TVn) ≠ specPtr (bwv RTb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vTV, vRT'] at this; omega
theorem sp_vr_ne_rt : specPtr (bwv VRn) ≠ specPtr (bwv RTb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVR, vRT'] at this; omega
theorem sp_vb_ne_rt : specPtr (bwv VBn) ≠ specPtr (bwv RTb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVB, vRT'] at this; omega
theorem sp_tv_ne_rr : specPtr (bwv TVn) ≠ specPtr (bwv RRb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vTV, vRR] at this; omega
theorem sp_vr_ne_rr : specPtr (bwv VRn) ≠ specPtr (bwv RRb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVR, vRR] at this; omega
theorem sp_vb_ne_rr : specPtr (bwv VBn) ≠ specPtr (bwv RRb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVB, vRR] at this; omega
theorem sp_rt_ne_rr : specPtr (bwv RTb) ≠ specPtr (bwv RRb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vRT', vRR] at this; omega

theorem sp_tv_ne_fr : specPtr (bwv TVn) ≠ specPtr (bwv FRn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vTV, vFR] at this; omega
theorem sp_vr_ne_fr : specPtr (bwv VRn) ≠ specPtr (bwv FRn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVR, vFR] at this; omega
theorem sp_vb_ne_fr : specPtr (bwv VBn) ≠ specPtr (bwv FRn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vVB, vFR] at this; omega
theorem sp_rt_ne_fr : specPtr (bwv RTb) ≠ specPtr (bwv FRn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vRT', vFR] at this; omega
theorem sp_rr_ne_fr : specPtr (bwv RRb) ≠ specPtr (bwv FRn) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h); rw [vRR, vFR] at this; omega

theorem richK_tv : richKA kb ib nc now mt sl (specPtr (bwv TVn)) = some (.tcb tcbVmA) := by
  unfold richKA; rw [if_pos rfl]
theorem richK_vr : richKA kb ib nc now mt sl (specPtr (bwv VRn)) = some (.archObj (.vcpu vcpuRA)) := by
  unfold richKA; rw [if_neg sp_tv_ne_vr.symm, if_pos rfl]
theorem richK_vb : richKA kb ib nc now mt sl (specPtr (bwv VBn)) = some (.archObj (.vcpu vcpuBA)) := by
  unfold richKA; rw [if_neg sp_tv_ne_vb.symm, if_neg sp_vr_ne_vb.symm, if_pos rfl]
theorem richK_rt : richKA kb ib nc now mt sl (specPtr (bwv RTb)) = some (.tcb rootTcbBA) := by
  unfold richKA
  rw [if_neg sp_tv_ne_rt.symm, if_neg sp_vr_ne_rt.symm, if_neg sp_vb_ne_rt.symm, if_pos rfl]
theorem richK_rr : richKA kb ib nc now mt sl (specPtr (bwv RRb)) = some (.cnode 13 (richCsA nc)) := by
  unfold richKA
  rw [if_neg sp_tv_ne_rr.symm, if_neg sp_vr_ne_rr.symm, if_neg sp_vb_ne_rr.symm, if_neg sp_rt_ne_rr.symm, if_pos rfl]

/-- A spec object off the five replaced / new addresses is `w1v`'s. -/
theorem richK_old {p : Fl4SpecA64.ObjRef} (h1 : p ≠ specPtr (bwv TVn)) (h2 : p ≠ specPtr (bwv VRn))
    (h3 : p ≠ specPtr (bwv VBn)) (h4 : p ≠ specPtr (bwv RTb)) (h5 : p ≠ specPtr (bwv RRb))
    (h6 : p ≠ specPtr (bwv FRn)) :
    richKA kb ib nc now mt sl p = w1vKA kb ib nc now mt sl p := by
  unfold richKA; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

theorem richK_fr : richKA kb ib nc now mt sl (specPtr (bwv FRn)) = some (.archObj (.dataPage false .armLargePage)) := by
  unfold richKA
  rw [if_neg sp_tv_ne_fr.symm, if_neg sp_vr_ne_fr.symm, if_neg sp_vb_ne_fr.symm, if_neg sp_rt_ne_fr.symm,
    if_neg sp_rr_ne_fr.symm, if_pos rfl]

theorem richTh_tv : richThA kb ib nc (bwv TVn) = some .tcb := by unfold richThA; rw [if_pos rfl]
theorem richTh_vr : richThA kb ib nc (bwv VRn) = some (.other 4096) := by
  unfold richThA
  rw [if_neg (fun h => by have := congrArg UScalar.val h; rw [vVR, vTV] at this; omega), if_pos (Or.inl rfl)]
theorem richTh_vb : richThA kb ib nc (bwv VBn) = some (.other 4096) := by
  unfold richThA
  rw [if_neg (fun h => by have := congrArg UScalar.val h; rw [vVB, vTV] at this; omega), if_pos (Or.inr rfl)]

end lk

end

end Fl4ProofsA64.P3.Wit
