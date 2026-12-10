/-
P4 (DESIGN.md §9), confidentiality **C3f witness: the fault transfer with an IPC buffer.**

On the states of `ConfWitBuf` (`bS`), the sender (thread `1`) now has the fault `unknownSyscallException 0` (`fS`): its fault message has 13 words,
so `set_mrs` writes four registers and the buffer words `5 .. 13` of the receiver's frame (`8192`). Both states `PasRefined`, `FaultPre` holds in both
(`FaultPre` is satisfiable), `doIpcTransfer 1 (some 2) 0 true 5` has the one outcome `fStep` (it exists), both outcomes `PasRefined`, `ReadsEquiv`, and different.
No premises.
-/
import Fl4ProofsA64.P4.ConfFaultTransfer
import Fl4ProofsA64.P4.ConfWitBuf

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

/-- Two states differing in the hidden notification `0` only, from a family `S` with `S o' = updK (S o) 0 (notification o')`. -/
theorem pair_gen (S : Notification → State Unit) (h : ∀ o o', S o' = updK (S o) 0 (.notification o'))
    (h0 : ∀ o, (S o).kheap 0 = some (.notification o)) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv (wAag gF ExL.lo) (S o) (S o') ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (S o) (S o') ∧ S o ≠ S o' := by
  have e : S o = updK (S o) 0 (.notification o) := by
    have := h o o
    exact this
  refine ⟨?_, ?_, fun hh => hne ?_⟩
  · rw [e, h o o']
    exact (ReadsEquiv.refl (wAag gF ExL.lo) (S o)).write_unobs (NonArch.notification o) (NonArch.notification o') gF_hidden
  · rw [e, h o o']
    have h2 : AffectsEquiv (wAag gF ExL.lo) ExL.lo (S o) (S o) := fun _ => StatesEquivForLabels.refl _ _ _
    exact h2.write_unobs (NonArch.notification o) (NonArch.notification o') fun hc => gF_hidden hc.2
  · have := congrArg (fun σ : State Unit => σ.kheap 0) hh
    simp only [h0] at this
    exact (Option.some.inj this |> KernelObject.notification.inj)

def fFault : Fault := .unknownSyscallException 0
def tF : Tcb := { tW frS with tcbFault := some fFault }

def fK (n0 : Notification) : ObjRef → Option KernelObject := fun x =>
  if x = 0 then some (.notification n0) else if x = 1 then some (.tcb tF) else if x = 5 then some (.tcb (tW frR))
  else if x = 4096 then some (.archObj (.dataPage false .armSmallPage))
  else if x = 8192 then some (.archObj (.dataPage false .armSmallPage)) else none

def fS (n0 : Notification) : State Unit :=
  { exS with kheap := fK n0, cdt := (fun _ => none), interruptIrqNode := (fun _ => 100) }

theorem fS_kheap (n0 : Notification) (x : ObjRef) : (fS n0).kheap x = fK n0 x := rfl

theorem tF_wit : WitTcb tF :=
  let w := wTcb frS_wit
  ⟨w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.sc, w.vcpu, w.run, w.dom, w.st, w.rr, w.bn, w.buf⟩

theorem fS_witSt {n0 : Notification} (h : n0.ntfnSc = none) : WitSt (fS n0) where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko hk => by
    rw [fS_kheap] at hk
    unfold fK at hk
    split_ifs at hk with h0 h1 h5 h4 h8
    · cases hk; exact Or.inl ⟨_, rfl, h⟩
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h1]; decide, tF_wit⟩)
    · cases hk; exact Or.inr (Or.inl ⟨_, rfl, by rw [h5]; decide, wTcb frR_wit⟩)
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by rw [h4]; decide⟩)))))
    · cases hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, by rw [h8]; decide⟩)))))

theorem fS_n0 (o o' : Notification) : fS o' = updK (fS o) 0 (.notification o') := by
  have hk : fK o' = Function.update (fK o) 0 (some (.notification o')) := by
    funext x
    simp only [fK, Function.update_apply]
    split_ifs <;> simp_all
  have e : fS o' = { fS o with kheap := fK o' } := rfl
  rw [e, hk]
  rfl

theorem frame8192 : ∀ k, k < 128 → (bufAddr 8192 k).toNat % 8 = 0 ∧
    ((bufAddr 8192 k) &&& ~~~(mask (pageBitsForSize .armSmallPage))) = 8192 := by decide

theorem fS_hal (n0 : Notification) : ∀ p, ipcBufOfA true (tW frR) = some p → ∀ q ∈ mrPairs (faultMsgOf tF fFault).2,
    (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) (fS n0) := by
  intro p hp q hq
  rw [ipcBuf_R] at hp
  obtain rfl := (Option.some.inj hp).symm
  have hq1 : q.1 < 128 := by
    have := (List.of_mem_zip (by unfold mrPairs at hq; exact hq)).1
    rw [List.mem_range'_1] at this
    omega
  obtain ⟨h1, h2⟩ := frame8192 q.1 hq1
  refine ⟨h1, ⟨.armSmallPage, ?_⟩⟩
  rw [h2, fS_kheap]; simp [fK]

theorem fS_pre (n0 : Notification) : FaultPre 1 5 (fS n0) :=
  ⟨tF, tW frR, fFault, (by rw [fS_kheap]; simp [fK]), (by rw [fS_kheap]; simp [fK]), rfl, (fun b h => nomatch h), fS_hal n0⟩

theorem WitSt.of_fStep {σ : State Unit} (S : WitSt σ) {rcv : ObjRef} {xr : Tcb} {p : ObjRef} {ms : List Word} {label badge : Data}
    (hr : σ.kheap rcv = some (.tcb xr)) : WitSt (fStep (some p) σ rcv xr ms label badge) := by
  have hw := S.tcb rcv xr hr
  have hc : WitTcb (withRegs xr (mrRegs xr.tcbArch.tcbContext.userRegs ms)) :=
    ⟨hw.2.c1, hw.2.c2, hw.2.c3, hw.2.c4, hw.2.c5, hw.2.c6, hw.2.c7, hw.2.sc, hw.2.vcpu, hw.2.run, hw.2.dom, hw.2.st, hw.2.rr, hw.2.bn, hw.2.buf⟩
  have S1 := S.upd rcv (Or.inr (Or.inl ⟨_, rfl, hw.1, hc⟩))
  unfold fStep mrState fTcb
  exact (wSetUm S1 _).upd rcv (Or.inr (Or.inl ⟨_, rfl, hw.1, wtSetReg (wtSetReg hc _ _) _ _⟩))

/-- **The fault-transfer witness.** -/
theorem fault_witness :
    PasRefined (wAag gF ExL.lo) (fS bNi) ∧ PasRefined (wAag gF ExL.lo) (fS bNa) ∧ FaultPre 1 5 (fS bNi) ∧ FaultPre 1 5 (fS bNa) ∧
    ReadsEquiv (wAag gF ExL.lo) (fS bNi) (fS bNa) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (fS bNi) (fS bNa) ∧ fS bNi ≠ fS bNa ∧
    ∃ z z', doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (fS bNi) = ({((), z)}, False) ∧
      doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (fS bNa) = ({((), z')}, False) ∧
      PasRefined (wAag gF ExL.lo) z ∧ PasRefined (wAag gF ExL.lo) z' ∧ ReadsEquiv (wAag gF ExL.lo) z z' ∧
      AffectsEquiv (wAag gF ExL.lo) ExL.lo z z' ∧ z ≠ z' := by
  have hI : bNi ≠ bNa := fun h => by have := congrArg Notification.ntfnObj h; simp [bNi, bNa] at this
  obtain ⟨hR, hA, hne⟩ := pair_gen fS fS_n0 (fun o => by rw [fS_kheap]; simp [fK]) bNi bNa hI
  have hk1 : ∀ n0, (fS n0).kheap 1 = some (.tcb tF) := fun n0 => by rw [fS_kheap]; simp [fK]
  have hk5 : ∀ n0, (fS n0).kheap 5 = some (.tcb (tW frR)) := fun n0 => by rw [fS_kheap]; simp [fK]
  have out : ∀ n0, doIpcTransfer (Z := Unit) 1 (some 2) 0 true 5 (fS n0) =
      ({((), fStep (some 8192) (fS n0) 5 (tW frR) (faultMsgOf tF fFault).2 (faultMsgOf tF fFault).1 0)}, False) := fun n0 => by
    have := doIpcTransfer_fault_eq (some 2) 0 true (hk1 n0) (hk5 n0) (rfl : tF.tcbFault = some fFault) (fun b h => nomatch h)
      (fS_hal n0)
    rw [this, ipcBuf_R]
  -- the transfer theorem applied to the two runs gives the outcomes' equivalence
  have hrr := doIpcTransfer_reads_respects (wAag gF ExL.lo) ExL.lo 1 5 (some 2) 0 true (lo_owned (by decide)) (lo_owned (by decide))
    (fS bNi) (fS bNa) hR hA (Or.inr (Or.inr (Or.inr (fS_pre bNi)))) (Or.inr (Or.inr (Or.inr (fS_pre bNa)))) ((), _)
    (by rw [out bNi]; exact Set.mem_singleton _) ((), _) (by rw [out bNa]; exact Set.mem_singleton _)
  refine ⟨wit_refined (fS_witSt rfl), wit_refined (fS_witSt rfl), fS_pre _, fS_pre _, hR, hA, hne, _, _, out bNi, out bNa,
    wit_refined (WitSt.of_fStep (fS_witSt rfl) (hk5 _)), wit_refined (WitSt.of_fStep (fS_witSt rfl) (hk5 _)),
    hrr.2.1, hrr.2.2, ?_⟩
  intro h
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [fStep, mrState, mrMem, setUm, updK, fS_kheap, fK] at this
  exact hI (by simpa using this)

end

end Fl4ProofsA64.P4
