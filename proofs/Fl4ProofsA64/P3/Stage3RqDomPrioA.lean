/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **ready-queue domain and priority from the record**: every ready-queue member
sits in the queue of its own domain and priority. `SchedRestA.rqDom` / `rq` / `prio` and `SchedCoreA.inQ` at the
current core. The statement is `RqDomPrio σ` of `par/a64-p3-g1`'s `Stage3DelReplyRemoveA` unfolded (that branch is not
merged here), the side hypothesis of its `replyRemove_schedValid`.

* **`rqDomPrio_of_schedA`** (from `SchedSRA`), **`JStage3A.rqDomPrioA`**.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {Z : XSetsA} {m : McState}
  {κ : U64 → U64} {s : S} {σ : State Unit}

/-- **`RqDomPrio` (unfolded) from the scheduler relation** (module docstring). -/
theorem rqDomPrio_of_schedA (H : SchedSRA st Z m κ s σ) :
    ∀ f d p x, σ.kheap f = some (.tcb x) → f ∈ σ.readyQueues d p → d = x.tcbDomain ∧ p = x.tcbPriority := by
  intro f d p x hx hm
  by_cases hd : d = 0
  swap
  · rw [H.rest.rqDom d p hd] at hm
    simp at hm
  subst hd
  have hp8 : p.toNat < 256 := p.isLt
  obtain ⟨pw, hpw⟩ : ∃ pw : U64, pw.val = p.toNat :=
    ⟨⟨BitVec.ofNat 64 p.toNat⟩, by
      show (BitVec.ofNat 64 p.toNat).toNat = p.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hlt : pw.val < 256 := by omega
  have e8 : BitVec.ofNat 8 pw.val = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hpw]
    exact Nat.mod_eq_of_lt hp8
  have hq := H.rest.rq pw hlt
  rw [e8] at hq
  rw [hq] at hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
  have htT : t ∈ Z.T := ((H.core.ready (L.cpu s) H.sch.cpuCs).1.rel pw hlt).mem t ht
  have hinq : L.mem s (prioA t) = pw := (H.core.inQ (L.cpu s) H.sch.cpuCs pw hlt t ht).2
  obtain ⟨y, hy, hd0, -, hpr⟩ := H.rest.prio t htT
  rw [hy] at hx
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hx)
  refine ⟨hd0.symm, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [← hpw, ← hinq]
  exact hpr

variable {AR : A → HwRootA → Prop} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {n : Nat} {J5 J7 : JSlotA S} {a : A}

/-- **`RqDomPrio` (unfolded) at the record.** -/
theorem JStage3A.rqDomPrioA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ f d p x, σ.kheap f = some (.tcb x) → f ∈ σ.readyQueues d p → d = x.tcbDomain ∧ p = x.tcbPriority :=
  rqDomPrio_of_schedA J.sr

end

end

end Fl4ProofsA64.P3
