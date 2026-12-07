/-
P4 (DESIGN.md §9), S1b ①, AArch64: **the yield hook `YieldPre` is a theorem** (and `Links` is carried across the perform
state). `YieldPre aag sc σ` (the completion of a pending yield inside `schedContextYieldTo`, `AcScYield`) holds at every state
with `PasRefined` and `Links` for a context the subject owns: `yieldPre_of_links` = `completeYieldTo_fin` (authority
`(sc, schedBind, subject)` by reflexivity, `(sc, schedBind, yielder)` by delta 5's `scYieldFrom` edge, the yield link by
`Links.yl`) + `curThread` kept (`ctInst`). `Links.carry`: a `Carry` (time accounting, idle-state changes of the entry's
perform chain) keeps `Links` (the link fields are `ChargeEq`-kept, no cap is added).
No new premise: the former hook `hYield` (refutable as an unguarded `∀ σp sc'`) is gone.
-/
import Fl4ProofsA64.P4.AcFinYield
import Fl4ProofsA64.P4.AcFinLinks
import Fl4ProofsA64.P4.AcScYield
import Fl4ProofsA64.P4.AcIpcCarry
import Fl4ProofsA64.P4.AcCurKeepS3b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem Carry.avail_back {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) {c : Cap} (h : Avail σp c) : Avail σ c := by
  obtain ⟨sl, hh, hc⟩ := h
  rw [C.caps] at hc
  exact ⟨sl, C.holder hh, hc⟩

/-- **`Links` across a `Carry`**. -/
theorem Links.carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) (h : Links σ) : Links σp where
  scNtfn sc y k n h1 hne h2 := by
    obtain ⟨s, h0, ce⟩ := C.scB sc y k h1
    obtain ⟨z, hz, hs⟩ := h.scNtfn sc s k n h0 hne (ce.2.2.2.1.symm.trans h2)
    exact ⟨z, (C.ntfn n z).2 hz, hs⟩
  ntfnSc p nm z sc y k h1 h2 h3 := by
    obtain ⟨b, r, av⟩ := nm
    obtain ⟨s, h0, ce⟩ := C.scB sc y k h3
    exact ce.2.2.2.1.trans (h.ntfnSc p ⟨b, r, C.avail_back av⟩ z sc s k ((C.ntfn p z).1 h1) h2 h0)
  noIdleSc sc n av := h.noIdleSc sc n (C.avail_back av)
  yl :=
    { yFwd := fun sc y k t' h1 h2 => by
        obtain ⟨s, h0, ce⟩ := C.scB sc y k h1
        obtain ⟨x, hx, hs⟩ := h.yl.yFwd sc s k t' h0 (ce.2.2.2.2.2.1.symm.trans h2)
        obtain ⟨st, hx', -⟩ := C.tcbF t' x hx
        exact ⟨_, hx', hs⟩
      yBwd := fun t' x' sc h1 h2 => by
        obtain ⟨x, h0, st, rfl, -⟩ := C.tcbB t' x' h1
        obtain ⟨y, k, hy, hs⟩ := h.yl.yBwd t' x sc h0 h2
        obtain ⟨s', hs', ce⟩ := C.scF sc y k hy
        exact ⟨s', k, hs', ce.2.2.2.2.2.1.trans hs⟩ }

/-- **`YieldPre`** at a refined state with `Links`, for a context the subject owns. -/
theorem yieldPre_of_links (hm : aag.mayEditReadyQueues) {σ : State Unit} {sc : ObjRef} (hp : PasRefined aag σ)
    (hL : Links σ) (hs : aag.objAbs sc = aag.subject) : YieldPre aag sc σ := by
  intro s0 n0 hk0 y hy
  rcases when_cases hy with ⟨hn, e⟩ | ⟨hc, hy'⟩
  · rw [e]; exact ⟨Integrity.refl _ _, hp, rfl⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hc
    obtain ⟨⟨u1, σ1⟩, h1, h2⟩ := bind_mem hy'
    obtain ⟨⟨o', σ2⟩, h3, h4⟩ := bind_mem h2
    obtain ⟨_, e4⟩ := assert_memS h4
    have hbs : (aag.objAbs sc, Auth.schedBind, aag.subject) ∈ aag.policy := by rw [hs]; exact hp.wf.2.1 _
    have hbt : (aag.objAbs sc, Auth.schedBind, aag.objAbs t) ∈ aag.policy :=
      hp.objs _ _ _ (.scYieldFrom sc t ⟨s0, n0, hk0, ht⟩)
    have hY : ∀ tc, σ.kheap t = some (.tcb tc) → tc.tcbYieldTo = some sc := fun tc htc => by
      obtain ⟨x, hx, hxy⟩ := hL.yl.yFwd sc s0 n0 t hk0 ht
      rw [hx] at htc; cases htc; exact hxy
    have h1' : (u1, σ1) ∈ ((completeYieldTo t : SMonad Unit Unit) σ).1 := by
      have : the s0.scYieldFrom = t := by rw [ht]; rfl
      rw [this] at h1; exact h1
    obtain ⟨⟨hi, hr⟩, -, hc1, -⟩ := completeYieldToWith_fin maxTicksToUs ticksToUs hm hp (Or.inl ⟨hbs, hbt⟩) (Or.inl hs) hY
      (by rw [completeYieldToWith_eq_l4v]; exact h1')
    have e3 := getScObjRef_memC h3
    obtain ⟨s', n', -, e3⟩ := e3
    have es : σ2 = σ1 := (Prod.mk.inj e3).2
    have ey : y = ((), σ2) := by rw [e4]
    rw [ey, es]
    exact ⟨hi, hr, hc1⟩

end

end Fl4ProofsA64.P4
