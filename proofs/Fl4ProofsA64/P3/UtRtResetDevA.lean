/-
P3 (aarch64, Stage 6 `dev`, D3): **a device retype that resets its untyped first** (`P3/UtRtResetA`'s `utRetype_resetA` at
`dev = true`).

A device reset never enters the chunk loop and clears nothing (`reset_untyped` rewrites the cap with free index `0`);
`Z`, `H`, `OS` are fixed, so there is no drop chain, no `UtPreScopeA` twin and no preemption.

* `archPostResetUntyped_devA`: the spec's `arch_post_reset_untyped` of a device untyped is `return ()`
  (`hPost` of `utReset_devA` is a theorem, not a premise).
* **`utRetype_resetDevA`**: FL4's `retype` with `reset` at a device untyped is `reset_untyped` followed by `retype`
  without it. Unused (`fi = 0`): nothing changes. Used: `utReset_devA`'s state, the record on the same `Z H OS`
  with `Bf`, `m` after `utBfOffA`/`dropBfA`/`dropMA` (the reset's own view change), the new cap, `UtKeepCurA`. Each `Ok` case
  goes on with the creation from the reset state, which the caller proves (continuation form, as `utRetype_resetA`).

Named premises: those of `utReset_devA` ([J] `symL` and `UtRstReadyG`, [S] `othT`, `othC`, [P] `hn`). New module.
-/
import Fl4ProofsA64.P3.UtRtResetA
import Fl4ProofsA64.P3.UtResetDevA
import Fl4ProofsA64.P3.UtRstReadyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
  Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- **The spec's `arch_post_reset_untyped` of a device untyped is a no-op.** -/
theorem archPostResetUntyped_devA (sz : Nat) :
    ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) true sz σ').1 := by
  intro σ'
  unfold archPostResetUntyped Fl4Spec.NonDet.when
  rw [if_neg (by simp)]
  exact rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {m : McState} {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize}
  {p sb fi : U64}

set_option maxHeartbeats 2000000 in
/-- **A retype that resets its device untyped first** (module docstring). -/
theorem utRetype_resetDevA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {s : S} {a : A}
    {σ : State Unit}
    (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (Y : UtRstReadyG (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex
      (cslotAddrA cte) p sb fi true s a σ)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (base nt us dest off win : U64)
    (K : core.result.Result Unit error.Exc × S × A → Prop)
    -- an unused untyped: the creation from the same state
    (hnoop : fi = 0#u64 → untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s, a) →
      (.ok (), σ) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      untyped.retype st ar s a (cslotAddrA cte) false base nt us dest off win true ⦃ r => K r ⦄)
    -- a used one: the free index is rewritten to `0`
    (hdev : fi ≠ 0#u64 → ∀ (s3 : S) (σ3 : State Unit),
      untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a) →
      (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 →
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3
        (dropMA (utDA p sb.val) m) →
      SymL st H Z.Cs s3 → capA st s3 (cslotAddrA cte) = .Untyped p sb 0#u64 true → UtKeepCurA σ σ3 →
      untyped.retype st ar s3 a (cslotAddrA cte) false base nt us dest off win true ⦃ r => K r ⦄) :
    untyped.retype st ar s a (cslotAddrA cte) true base nt us dest off win true ⦃ r => K r ⦄ := by
  have J := Y.rec_
  have hcx : capA st s (cslotAddrA cte) = .Untyped p sb fi true := okinj ((capA_eq s _).symm.trans Y.cap)
  rw [utRetype_splitA]
  by_cases h0 : fi = 0#u64
  · have hc0 : capA st s (cslotAddrA cte) = .Untyped p sb 0#u64 true := by rw [hcx, h0]
    have e : untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s, a) :=
      ut_reset_noopA (st := st) (ar := ar) hc0
    rw [e, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine hnoop h0 e ?_
    have hab : AbsSlotA Z.th cte := ⟨qc, hq, Or.inl hth⟩
    obtain ⟨ac, hg, hr⟩ := J.j.1.st.getAbsA hab
    have eac : ac = .untypedCap true (specPtr p) sb.val fi.val := by
      have h := hr.2
      rw [show capAtA (L.mem s) (cslotAddrA cte) = capA st s (cslotAddrA cte) from rfl, hcx] at h
      exact (show absCapA (.Untyped p sb fi true) = ac from h).symm
    rw [eac] at hg
    refine ut_reset_noop_memA (cap := .untypedCap true (specPtr p) sb.val fi.val) hg ?_
    show fi.val = 0
    rw [h0]; rfl
  · obtain ⟨s3, σ3, e, hm, J3, Y3, hc3, kp⟩ := utReset_devA ar J Y.dec Y.place Y.cap Y.noch Y.symL Y.othT Y.othC hn
      cte hq hth rfl (archPostResetUntyped_devA sb.val) h0
    rw [e, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact hdev h0 s3 σ3 e hm J3 Y3 hc3 kp

end

end

end Fl4ProofsA64.P3
