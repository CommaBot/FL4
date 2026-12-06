/-
P3 (aarch64, A64-P3 Untyped): **keeping the record-edit-#6 fields**.

* `utVc_wordA`: a word of a record VCPU is aligned, lies in no node word and in none of the state block's first
  223488 bytes (J7's `apart`, `HeapKsOff`).
* `utT_wordA`: a word of a record TCB is aligned and off the state block.
* `utRec6_keepA`: `utWin`, `vcBack`, `runBack`, `vcSnap`, `userFr` across a step keeping the `OS` caps, the spec heap,
  every VCPU word and the TCBs' two VCPU words (the preemption point's writes).

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3J7A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState}

theorem utVc_wordA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {v o : U64} (hv : v ∈ Z.V) (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
    H v = some (.other 12) ∧ (wa v o).val = v.val + o.val ∧ Aligned (wa v o) ∧
      ((wa v o).val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ (wa v o).val) ∧
      ∀ k : U64, k.val < 223488 → wa (L.ksb s) k ≠ wa v o := by
  obtain ⟨Pt, Ub, -, -, armc, -, -, -, -, -, apart, -⟩ := J.j7
  have hH12 : H v = some (.other 12) := armc.vh v hv
  have hf := J.sys.ent.heap.fits v _ hH12
  have hal := J.sys.ent.heap.align v _ hH12
  simp only [show (HKind.other 12).bits = 12 from rfl, Nat.reducePow] at hf hal
  have ev : (wa v o).val = v.val + o.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hH12, ev, by show _ % 8 = 0; rw [ev]; omega, ?_, fun k hk => apart _ ⟨v, hv, o, ho, h8, rfl⟩ k hk⟩
  rw [ev]
  have := J.ko.2 v 12 hH12
  simp only [Nat.reducePow] at this
  omega

theorem utT_wordA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) (h8 : K.val % 8 = 0) :
    Aligned (wa t K) ∧ ((wa t K).val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ (wa t K).val) := by
  have htH : H t = some .tcb := by
    have h : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact h
  have hf := J.sys.ent.heap.fits t _ htH
  have hal := J.sys.ent.heap.align t _ htH
  simp only [show HKind.tcb.bits = 12 from rfl, Nat.reducePow] at hf hal
  have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by show _ % 8 = 0; rw [ev]; omega, ?_⟩
  rw [ev]
  have := J.ko.1 t _ htH (fun _ e => by cases e)
  simp only [show HKind.tcb.bits = 12 from rfl, Nat.reducePow] at this
  omega

theorem utRec6_keepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (capE : ∀ u ∈ OS, capA st s' u = capA st s u) (kh : σ'.kheap = σ.kheap)
    (vm : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o))
    (tm : ∀ t ∈ Z.T, ∀ K : U64, K = 3664#u64 ∨ K = 3672#u64 → L.mem s' (wa t K) = L.mem s (wa t K)) :
    UtWinCapA st OS s' ∧
      (∀ v ∈ Z.V, L.mem s' v ≠ 0#u64 → L.mem s' (wa (L.mem s' v) 3664#u64) = v) ∧
      (∀ t ∈ Z.T, L.mem s' (runVcpuA t) ≠ 0#u64 → L.mem s' (wa (L.mem s' (runVcpuA t)) 24#u64) = t) ∧
      VcpuStateSnapA Z.V (L.mem s') σ' ∧ UserFrSpecA st H OS s' σ' := by
  have v0 : ∀ v ∈ Z.V, L.mem s' v = L.mem s v := fun v hv => by
    have := vm v hv 0#u64 (by simp) (by simp)
    rwa [wa_zeroVcA] at this
  have tw : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht => tm t ht _ (Or.inl rfl)
  have tr : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht => tm t ht _ (Or.inr rfl)
  refine ⟨J.utWin.keepA capE,
    vcBack_keepA J.vcRun.vtcb v0 tw J.vcBack,
    runBack_keepA J.vcRun.run tr (fun v hv => vm v hv _ (by simp) (by simp)) J.runBack,
    J.vcSnap.keepA vm (fun v _ x h => by rw [← kh]; exact h),
    J.userFr.keepA capE (fun _ _ e => e) (fun p dev pg h => by rw [kh]; exact h)⟩

end

end Fl4ProofsA64.P3
