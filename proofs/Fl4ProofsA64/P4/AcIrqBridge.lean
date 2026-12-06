/-
P4 (DESIGN.md §9), S1, AArch64: **the interrupt entry's integrity at the Rust level.** `sigSet σ`: the notifications the
entry can signal (named by an in-range IRQ node's cap, or bound to a thread). `sigSet_queueBlocked` discharges the
[J-pending] `NtfnQueueBlockedA` from `JStage3EntryA` with no new premise: the IRQ path through `AcInvQcapA.ntfnCap`
(the IRQ node is a well-formed 0-radix CNode by `StateRelA.cnode`), the timer path through the bound-notification word
(`FinCovA.tcb`, `TcbRel`, `NtfnStateRel`). `kernelEntryIrq_integrityA` composes `interrupt_integrityA` with
`kernelEntryIrq_recGA`.
-/
import Fl4ProofsA64.P4.AcIrqTop
import Fl4ProofsA64.P4.AcInvQBridgeA
import Fl4ProofsA64.P3.Stage3KEntryIrqTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4AcBase
  Fl4Spec Fl4SpecA64
open Classical

noncomputable section

/-- The notifications the interrupt entry can signal. -/
def sigSet (σ : State Unit) : Set ObjRef :=
  {n | (∃ irq : Irq, ¬ irq > maxIRQ ∧ ∃ b r, capsOfState σ (σ.interruptIrqNode irq, []) = some (.notificationCap n b r)) ∨
    ∃ t tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n}

theorem sigSet_nodesIn (σ : State Unit) : NodesIn (sigSet σ) σ := by
  intro irq hi cap hc hn
  cases cap <;> simp [isNtfnCap] at hn
  exact Or.inl ⟨irq, hi, _, _, hc⟩

theorem sigSet_bound (σ : State Unit) : ∀ t tc n, σ.kheap t = some (.tcb tc) → tc.tcbBoundNotification = some n →
    n ∈ sigSet σ := fun t tc _ h hb => Or.inr ⟨t, tc, h, hb⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem sigSet_queueBlocked (hMax : kernelConfig.maxIRQ = 5375)
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    NtfnQueueBlockedA (sigSet σ) σ := by
  intro p y q hp hy hq t ht
  rcases hp with ⟨irq, hi, b, r, hc⟩ | ⟨q0, x, hk, hb⟩
  · have hlt : irq.toNat < 5376 := by
      have : ¬ (BitVec.ofNat 13 5375 : Irq) < irq := by
        have e : (maxIRQ : Irq) = BitVec.ofNat 13 5375 := by
          unfold maxIRQ; rw [hMax]; try rfl
        rw [← e]; exact hi
      have h2 : irq.toNat ≤ (BitVec.ofNat 13 5375).toNat := BitVec.le_def.1 (BitVec.not_lt.1 this)
      have h3 : (BitVec.ofNat 13 5375).toNat = 5375 := by decide
      omega
    let i : U64 := ⟨BitVec.ofNat 64 irq.toNat⟩
    have hiv : i.val = irq.toNat := by
      show (BitVec.ofNat 64 irq.toNat).toNat = irq.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hirq : (BitVec.ofNat 13 i.val : Irq) = irq := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hiv]
      exact Nat.mod_eq_of_lt irq.isLt
    have hth := X.j.1.place.irq i (by omega)
    have hnode := X.j.1.irq.node i (by omega)
    obtain ⟨cs, hkc, hw, -⟩ := X.j.1.st.cnode _ 0 hth
    rw [hirq] at hnode
    have hh : HolderOkA σ (σ.interruptIrqNode irq) := Or.inr ⟨0, cs, by rw [hnode]; exact hkc, hw⟩
    obtain ⟨y', hy', hbl, -⟩ := (AcInvQcapA.ofEntry X).ntfnCap (σ.interruptIrqNode irq, []) p b r hh hc
    rw [hy] at hy'
    cases hy'
    exact hbl q hq t ht
  · obtain ⟨hT, he⟩ := specTcb_mem X hk
    obtain ⟨x', hk2, hrel⟩ := X.ep.tcb _ hT
    have hxx : x' = x := by
      rw [he] at hk2
      exact KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk))
    subst hxx
    have hb2 := hrel.bound
    rw [hb] at hb2
    have hw : L.mem s (Endp.tBoundA (fl4Ptr q0)) ≠ 0#u64 := fun h0 => by
      rw [h0] at hb2; simp [Notif.optRef] at hb2
    have hpn : p = specPtr (L.mem s (Endp.tBoundA (fl4Ptr q0))) := by
      simpa [Notif.optRef, hw] using hb2
    obtain ⟨-, -, hx, -, -⟩ := X.sys.ent.bxi
    have hTH : fl4Ptr q0 ∈ H.tcbs := X.tcbs ▸ hT
    have hN : L.mem s (Endp.tBoundA (fl4Ptr q0)) ∈ N := X.ipcHeapCov.ntfn _ (hx.2.2.toScExtra0.bnd _ hTH hw)
    obtain ⟨y', hy', hrel2⟩ := X.ntfn.ntfn _ hN
    rw [← hpn, hy] at hy'
    cases hy'
    have hob := hrel2.obj
    rw [hq] at hob
    obtain ⟨-, xs, -, rfl, hqr, hbl⟩ := hob
    obtain ⟨w, hwm, rfl⟩ := List.mem_map.1 ht
    obtain ⟨xt, hkt, hrelt⟩ := X.ntfn.tcb w (hqr.mem w hwm)
    refine ⟨xt, hkt, ?_⟩
    have h6 : Notif.tsCode xt.tcbState = 6 := by rw [← hrelt.st]; exact (hbl w hwm).1
    obtain ⟨m', hst⟩ := Notif.tsCode_six' h6
    have hb' := hrelt.blk m' hst
    rw [(hbl w hwm).2] at hb'
    rw [hst, ← hb', hpn]

end

end

end Fl4ProofsA64.P4
