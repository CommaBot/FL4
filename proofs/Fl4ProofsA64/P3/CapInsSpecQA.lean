/-
P3 (AArch64, E0.5c): **the spec side of one `cap_insert`**, as the facts `JStage3A.of_capDerivA` asks of the spec
step, stated once (the CNode Copy arm proves them inline; the n-fold `DeriveSubframe` loop needs them per step).

* `capInsert_specQA`: for a `cap_insert a ss sd` at a spec state whose slot `ss` holds `asc` and whose `sd` is a
  slot of a live object: the well-formed-CNode keep (`WfKeepA`), the machine state, the CDT / original-flag
  provenance (`hcdt` / `horig` shapes of `of_capDerivA`), the original bit is set only at `sd`, and every cap after
  is a cap before, the new cap at `sd`, or `maxFreeIndexUpdate asc` at `ss`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CnInsA
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
import Fl4ProofsA64.P3.IpcXferLoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4SpecA64 Classical

noncomputable section

/-- **The spec side of one `cap_insert`** (module docstring). -/
theorem capInsert_specQA {σ σ2 : Fl4SpecA64.State Unit} {a asc : Fl4SpecA64.Cap} {ss sd : Fl4SpecA64.CslotPtr}
    (hgs : (getCap (Z := Unit) ss σ).1 = {(asc, σ)}) (hgd : ∀ x ∈ (getCap (Z := Unit) sd σ).1, x.2 = σ)
    (hm : ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) a ss sd σ).1) (HS : SpecSlotA σ σ2)
    (hks : σ.kheap ss.1 ≠ none) (hkd : σ.kheap sd.1 ≠ none) :
    WfKeepA σ σ2 ∧ σ2.machineState = σ.machineState ∧
    (∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0)) ∧
    (∀ p, σ2.isOriginalCap p = true → σ.kheap p.1 ≠ none ∨ σ.isOriginalCap p = true) ∧
    (∀ p, σ2.isOriginalCap p = true → σ.isOriginalCap p = true ∨ p = sd) ∧
    (∀ sl c, specCapAtA σ2 sl = some c →
      specCapAtA σ sl = some c ∨ (sl = sd ∧ c = a) ∨ (sl = ss ∧ c = maxFreeIndexUpdate asc)) := by
  obtain ⟨σa, σb, v, h1, h2, ecdt, eorig, ekh⟩ := capInsert_outA hgs hgd hm
  obtain ⟨c2, o2, -⟩ := setCap_keepsA h2
  have A1 : σa.cdt = σ.cdt ∧ σa.isOriginalCap = σ.isOriginalCap ∧ WfKeepA σ σa ∧
      ∀ p o', σa.kheap p = some o' → ∃ o, σ.kheap p = some o ∧
        (∀ b c, Fl4SpecA64.capOf o' b = some c → ((p, b) = ss ∧ c = maxFreeIndexUpdate asc) ∨
          Fl4SpecA64.capOf o b = some c) ∧
        ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) := by
    rcases h1 with rfl | h1
    · exact ⟨rfl, rfl, WfKeepA.of_kheap rfl, fun p o h => ⟨o, h, fun _ _ h => Or.inr h, fun _ => Iff.rfl⟩⟩
    · obtain ⟨c1, o1, -⟩ := setCap_keepsA h1
      exact ⟨c1, o1, setCap_wfA _ _ _ _ h1, setCap_objsA h1⟩
  have W : WfKeepA σ σ2 := (A1.2.2.1.trans (setCap_wfA _ _ _ _ h2)).trans (WfKeepA.of_kheap ekh)
  have ec : σ2.cdt = Function.update σ.cdt sd (if v then some ss else σ.cdt ss) := by
    rw [ecdt, c2, A1.1]
  have eo : σ2.isOriginalCap = Function.update σ.isOriginalCap sd
      (decide (Fl4SpecA64.isCapRevocable a asc)) := by
    rw [eorig, o2, A1.2.1]
  have kk : ∀ r : Fl4SpecA64.CslotPtr, (r = ss ∨ r = sd) → σ.kheap r.1 ≠ none := by
    intro r hr
    rcases hr with e | e <;> rw [e]
    · exact hks
    · exact hkd
  refine ⟨W, capInsert_msA _ _ _ _ _ hm, ?_, ?_, ?_, ?_⟩
  · intro p q h sl hsl
    rw [ec] at h
    by_cases ep : p = sd
    · rw [ep, Function.update_self] at h
      rcases hsl with e | e
      · exact Or.inl (kk _ (Or.inr (e.trans ep)))
      · split at h
        · cases h; exact Or.inl (kk _ (Or.inl e))
        · exact Or.inr ⟨ss, q, h, Or.inr e⟩
    · rw [Function.update_of_ne ep] at h
      exact Or.inr ⟨p, q, h, hsl⟩
  · intro p h
    by_cases ep : p = sd
    · exact Or.inl (kk _ (Or.inr ep))
    · rw [eo, Function.update_of_ne ep] at h; exact Or.inr h
  · intro p h
    by_cases ep : p = sd
    · exact Or.inr ep
    · rw [eo, Function.update_of_ne ep] at h; exact Or.inl h
  · refine specCapAtA_orA (Q := fun sl c => (sl = sd ∧ c = a) ∨ (sl = ss ∧ c = maxFreeIndexUpdate asc)) HS
      (fun p o h => ?_)
    rw [ekh] at h
    obtain ⟨ob, kb, cb, wb⟩ := setCap_objsA h2 p o h
    obtain ⟨oa, ka, ca, wa'⟩ := A1.2.2.2 p ob kb
    refine ⟨oa, ka, fun b c hb => ?_, fun n => (wb n).trans (wa' n)⟩
    rcases cb b c hb with h | h
    · exact Or.inl (Or.inl h)
    · rcases ca b c h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- A spec step's objects are the same set: a slot's object stays, only CNode / TCB contents change. -/
theorem SpecSlotA.kheap_ne {σ σ' : Fl4SpecA64.State Unit} (h : SpecSlotA σ σ') {p : Fl4SpecA64.ObjRef}
    (hp : σ'.kheap p ≠ none) : σ.kheap p ≠ none := by
  rcases h.kh p with e | ⟨r, cs, cs', e, e'⟩ | ⟨x, x', e, e', -⟩
  · rw [← e]; exact hp
  · rw [e]; simp
  · rw [e]; simp

/-- **The spec side of a run of `cap_insert`s into the slots `Dm` of caps satisfying `Pc`** (module docstring of
`FrSubframeJ5A`): transitive, so a `mapMx` of insertions composes it. -/
structure SubQA (Dm : Fl4SpecA64.CslotPtr → Prop) (Pc : Fl4SpecA64.Cap → Prop)
    (σ σ' : Fl4SpecA64.State Unit) : Prop where
  hs : SpecSlotA σ σ'
  wf : WfKeepA σ σ'
  ms : σ'.machineState = σ.machineState
  cdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
    σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0)
  orig : ∀ p, σ'.isOriginalCap p = true → σ.kheap p.1 ≠ none ∨ σ.isOriginalCap p = true
  origD : ∀ p, σ'.isOriginalCap p = true → σ.isOriginalCap p = true ∨ Dm p
  cap : ∀ sl c, specCapAtA σ' sl = some c → specCapAtA σ sl = some c ∨ (Dm sl ∧ Pc c)

theorem SubQA.refl {Dm Pc} (σ : Fl4SpecA64.State Unit) : SubQA Dm Pc σ σ :=
  ⟨SpecSlotA.refl σ, WfKeepA.refl σ, rfl, fun x y h sl hsl => Or.inr ⟨x, y, h, hsl⟩,
    fun p h => Or.inr h, fun p h => Or.inl h, fun sl c h => Or.inl h⟩

theorem SubQA.trans {Dm Pc} {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : SubQA Dm Pc σ1 σ2)
    (h2 : SubQA Dm Pc σ2 σ3) : SubQA Dm Pc σ1 σ3 where
  hs := h1.hs.trans h2.hs
  wf := h1.wf.trans h2.wf
  ms := h2.ms.trans h1.ms
  cdt x y h sl hsl := by
    rcases h2.cdt x y h sl hsl with k | ⟨x0, y0, e, hs0⟩
    · exact Or.inl (h1.hs.kheap_ne k)
    · exact h1.cdt x0 y0 e sl hs0
  orig p h := by
    rcases h2.orig p h with k | o
    · exact Or.inl (h1.hs.kheap_ne k)
    · exact h1.orig p o
  origD p h := by
    rcases h2.origD p h with o | d
    · rcases h1.origD p o with o | d
      · exact Or.inl o
      · exact Or.inr d
    · exact Or.inr d
  cap sl c h := by
    rcases h2.cap sl c h with e | d
    · exact h1.cap sl c e
    · exact Or.inr d

/-- **One `cap_insert` of a cap `a` satisfying `Pc` into a slot of `Dm` is a `SubQA` step**, the source cap
`maxFreeIndexUpdate`-fixed (a frame) and read back at `ss`. -/
theorem SubQA.ofInsert {Dm Pc} {σ σ2 : Fl4SpecA64.State Unit} {a asc : Fl4SpecA64.Cap}
    {ss sd : Fl4SpecA64.CslotPtr}
    (hgs : (getCap (Z := Unit) ss σ).1 = {(asc, σ)}) (hgd : ∀ x ∈ (getCap (Z := Unit) sd σ).1, x.2 = σ)
    (hm : ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) a ss sd σ).1) (HS : SpecSlotA σ σ2)
    (hks : σ.kheap ss.1 ≠ none) (hkd : σ.kheap sd.1 ≠ none)
    (hmf : maxFreeIndexUpdate asc = asc) (hsa : specCapAtA σ ss = some asc)
    (hD : Dm sd) (hP : Pc a) : SubQA Dm Pc σ σ2 := by
  obtain ⟨W, ms, hc, ho, hod, hcap⟩ := capInsert_specQA hgs hgd hm HS hks hkd
  refine ⟨HS, W, ms, hc, ho, fun p h => by
      rcases hod p h with e | e
      · exact Or.inl e
      · rw [e]; exact Or.inr hD, fun sl c h => ?_⟩
  rcases hcap sl c h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl e
  · exact Or.inr ⟨e1 ▸ hD, e2 ▸ hP⟩
  · rw [hmf] at e2; rw [e1, e2]; exact Or.inl hsa

end

end Fl4ProofsA64.P3
