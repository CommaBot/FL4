/-
P3 (aarch64, delete hooks W3, contract §45 step 2, executor 18): **the concrete J5 slot across a step that keeps the
`OS` slot words and the IRQ state words** (the scheduler / TCB writes of the finaliser). `J5A.keepA` is the part of
`JStage3TA.j5_vsWriteA` (`P3/DelVsKeepA`) after its write-set argument, for any such step. No named premise; new
module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.DelVsKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **J5 at the new state** from the kept `OS` slots and IRQ state words, at any ghost queues and spec state with the
same MDB ghost and typed heap. -/
theorem JStage3BA.j5_keepA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (osk : OSKeep st OS s s') (hk : L.ksb s' = L.ksb s)
    (irqW : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i))
    (σ' : Fl4SpecA64.State Unit) : J5A st Z H OS s' σ' m := by
  obtain ⟨⟨mdb, irq, act⟩, sub, nul⟩ := J.j5
  have tr := J.j.1.cdt.tree
  have osk' : OSKeep st {a | IsSlotA Z.th a} s s' := fun y hy => osk y (sub y hy)
  exact ⟨⟨MdbInvA.keepO tr.lk tr.tree mdb osk', irq.keepO tr.lk osk', act.keepO tr.lk osk' hk irqW⟩, sub,
    fun y hy hn => (osk.capA hy).trans (nul y hy hn)⟩

/-- `JStage3BA.j5_keepA` at `JStage3TA`. -/
theorem JStage3TA.j5_keepA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (osk : OSKeep st OS s s') (hk : L.ksb s' = L.ksb s)
    (irqW : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i))
    (σ' : Fl4SpecA64.State Unit) : J5A st Z H OS s' σ' m :=
  J.toBA.j5_keepA osk hk irqW σ'

end

end Fl4ProofsA64.P3
