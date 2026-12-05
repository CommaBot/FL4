/-
P3 (aarch64, A64-P3 Untyped, M3): **`utRetype_resetA` without a preempting reset** ([S], lead's ruling for Stage 4): a retype
that resets its RAM untyped first, where the reset never runs the chunk loop: the free index is zero (nothing to clear) or
the block is below the chunk size.

* **`utRetype_resetNpA`**: from `utRetype_resetA` with the preemption point's premises removed; the preempted outcome is
  impossible (`utReset_noErrA`) and the chunked case is excluded by the [S] premise.

Named premises: `utRetype_resetA`'s other than `hpp` / `hT` / `hT0` / `Rpre`; [S] `hS : sb < 16 ∨ fi = 0` (no preempting
chunk loop; the preempted reset is post-Stage-4 backlog).
-/
import Fl4ProofsA64.P3.UtRtResetA
import Fl4ProofsA64.P3.UtResetNoErrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {m : McState}

variable {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64}

set_option maxHeartbeats 1000000 in
/-- **A retype that resets its RAM untyped first, without a chunk loop** (module docstring). -/
theorem utRetype_resetNpA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {s : S} {a : A}
    {σ : State Unit}
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (Y : UtRstReadyA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex (cslotAddrA cte)
      p sb fi s a σ)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (hS : sb.val < 16 ∨ fi = 0#u64)
    (base nt us dest off win : U64)
    (K : core.result.Result Unit error.Exc × S × A → Prop)
    -- an unused untyped: the creation from the same state
    (hnoop : fi = 0#u64 → untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s, a) →
      (.ok (), σ) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      untyped.retype st ar s a (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄)
    -- used, below a chunk
    (hsmall : fi ≠ 0#u64 → sb.val < 16 → ∀ (s3 : S) (σ3 : State Unit),
      untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a) →
      (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a σ3 (dropMA (utDA p sb.val) m) →
      SymL st (dropHA (utDA p sb.val) H) Z.Cs s3 → capA st s3 (cslotAddrA cte) = .Untyped p sb 0#u64 false →
      UtKeepCurA σ σ3 →
      untyped.retype st ar s3 a (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄) :
    untyped.retype st ar s a (cslotAddrA cte) true base nt us dest off win false ⦃ r => K r ⦄ := by
  have hcx : capA st s (cslotAddrA cte) = .Untyped p sb fi false := okinj ((capA_eq s _).symm.trans Y.cap)
  have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
  obtain ⟨ac, hg, hr⟩ := Y.rec_.j.1.st.getAbsA hab
  have eac : ac = .untypedCap false (specPtr p) sb.val fi.val := by
    have h := hr.2
    rw [show capAtA (L.mem s) (cslotAddrA cte) = capA st s (cslotAddrA cte) from rfl, hcx] at h
    exact (show absCapA (.Untyped p sb fi false) = ac from h).symm
  rw [eac] at hg
  have hS' : sb.val < resetChunkBits ∨ fi.val = 0 := by
    rcases hS with h | h
    · exact Or.inl (by rw [hchunk]; exact h)
    · exact Or.inr (by rw [h]; rfl)
  have hnS : ¬ (fi ≠ 0#u64 ∧ 16 ≤ sb.val) := fun h => by
    rcases hS with h' | h'
    · have := h.2; omega
    · exact h.1 h'
  exact utRetype_resetA ar cte hq hth Y hn hPost hchunk (fun _ _ _ _ => False) (fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) trivial (fun h => (hnS h).elim) base nt us dest off win K hnoop hsmall
    (fun h0 hb => (hnS ⟨h0, hb⟩).elim)
    (fun s3 a3 σ3 o hm _ => (utReset_noErrA hg hS' hm).elim)

end

end

end Fl4ProofsA64.P3
