/-
P3 (aarch64, A64-P3 Untyped, J8): **`utRetype_resetA` with the preemption point discharged** (`utPp_hookA`).

* **`utRetype_resetPpA`**: a retype that resets its RAM untyped first; no preemption-point premise.

Named premises: `utRetype_resetA`'s other than `hpp`, and `utPp_hookA`'s ([J] `hvp`; [P] `P`, `hC`, `hNow`, `hAr`,
`hirq`, `hmb`, `hnd`); [J] `hT0`: the preemption point's facts (`UtPpTimeA`) after `delete_objects`.

New theorems only.
-/
import Fl4ProofsA64.P3.UtRtResetA
import Fl4ProofsA64.P3.UtPpHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {m : McState}

variable {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64}

set_option maxHeartbeats 1000000 in
/-- **A retype that resets its RAM untyped first**, preemption point included (module docstring). -/
theorem utRetype_resetPpA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {s : S} {a : A} {σ : State Unit}
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (Y : UtRstReadyA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex (cslotAddrA cte)
      p sb fi s a σ)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (hnd : numDomains = 1) {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock)
    (hvp : ∀ (s : S) (a : A) (σ : State Unit),
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ (dropMA (utDA p sb.val) m) →
      ∀ b, VsR (L.ksb s) (dropSetA (utDA p sb.val) Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    (hC : ∀ σ : State Unit, ValidMachineTimeA σ → CounterStepA σ)
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A), AR a Z.hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit), AR a Z.hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ Clock r.2 ms ∧ AR r.2 Z.hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hT0 : UtPpTimeA Clock a (utDelStA (specPtr p) sb.val σ))
    -- TEMPORARY (record edit #3): `vcRun` across the drop has no source yet.
    (hvcTEMP : VcRunA st (dropZA (utDA p sb.val) Z).T (dropZA (utDA p sb.val) Z).V s)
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
      untyped.retype st ar s3 a (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄)
    -- used, a chunk or more
    (hbig : fi ≠ 0#u64 → 16 ≤ sb.val → ∀ (s3 : S) (a3 : A) (σ3 : State Unit) (Rq' Nt' : Set U64),
      untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a3) →
      (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
        (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
        (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb
        (cslotAddrA cte) Rq' Nt' (Array.repeat 3#usize 0#u64) s3 a3 σ3 0#u64 → UtPpTimeA Clock a3 σ3 →
      untyped.retype st ar s3 a3 (cslotAddrA cte) false base nt us dest off win false ⦃ r => K r ⦄)
    -- preempted
    (hpre : ∀ (s3 : S) (a3 : A) (σ3 : State Unit),
      (.error (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a3 σ3 (dropMA (utDA p sb.val) m) → K (.Err .Preempted, s3, a3)) :
    untyped.retype st ar s a (cslotAddrA cte) true base nt us dest off win false ⦃ r => K r ⦄ := by
  refine utRetype_resetA ar cte hq hth Y hn hvcTEMP hPost hchunk
    (fun _ s a σ => JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
      (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
      (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
      (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ
      (dropMA (utDA p sb.val) m)) (UtPpTimeA Clock) (fun a σ σ' T H h => T.cnStep H h) hT0 ?_ base nt us dest off win K
    hnoop hsmall hbig (fun s3 a3 σ3 _ hm hR => hpre s3 a3 σ3 hm hR)
  intro Rq' Nt' o _ s a σ h
  refine WP.spec_mono (utPp_hookA (AR := AR) (Z := dropZA (utDA p sb.val) Z) ar hnd P hvp hC hNow hAr hirq hmb
    s a σ h) ?_
  rintro r ⟨k, σ', g⟩
  refine ⟨k, σ', ?_⟩
  rcases g with g | ⟨g1, g2, g3⟩
  · exact Or.inl g
  · exact Or.inr ⟨g1, g2, g3.1.rec_⟩

end

end

end Fl4ProofsA64.P3
