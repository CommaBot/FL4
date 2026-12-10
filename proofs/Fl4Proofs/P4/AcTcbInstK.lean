/-
P4 (DESIGN.md §9), S2c, AArch64: **S2f's invariant `FinK` across `capInsert`** (needed by the TCB-slot installs, which
delete and insert several slots one after the other: each delete needs `FinK` of the state the previous insert left).

`FinK` is keyed by the *objects* its caps name (`NamedEp σ p`, `NamedNtfn σ p`, `NamedReply σ r`, frame `p`/size), so an
inserted cap that names an object some cap of `σ` already names (the `sameObjectAs` check of `install_tcb_cap`:
`KeyIn σ newCap`) keeps it:
* `FinK.keep2`: `FinK` follows from `ObjKeep` and `KeysKeep` (every key named after is named before, frames bounded);
* `FinK.ofCapInsert`: `capInsert newCap src dest` keeps `FinK` when `KeyIn σ newCap`.
No premises beyond `KeyIn`.
-/
import Fl4Proofs.P4.AcFinArms
import Fl4Proofs.P4.AcFinInvSched
import Fl4Proofs.P4.AcFinInvQ

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

/-- Every queue object a cap of `σ'` names is named by a cap of `σ`, and no frame cap of `σ'` wraps. -/
structure KeysKeep (σ σ' : State Unit) : Prop where
  ep : ∀ q, NamedEp σ' q → NamedEp σ q
  ntfn : ∀ q, NamedNtfn σ' q → NamedNtfn σ q
  reply : ∀ q, NamedReply σ' q → NamedReply σ q
  frame : FrameNoWrapA σ'
  va : ∀ c, Avail σ' c → VaBound c

/-- **`FinK` from `ObjKeep` and `KeysKeep`** (the cap-by-cap `FinK.keep` replaced by a key-by-key one). -/
theorem FinK.keep2 {σ σ' : State Unit} (h : FinK σ) (o : ObjKeep σ σ') (k : KeysKeep σ σ') : FinK σ' := by
  refine FinK.mk' k.frame (o.ra h.ptOk) k.va (fun q hn => ?_) (fun q hn => ?_) fun q hn => ?_
  · obtain ⟨y, hy, hq⟩ := h.ofEp (k.ep q hn)
    refine ⟨y, (o.ep q y).2 hy, fun u hu => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq u hu
    obtain ⟨x', hx', es, -⟩ := o.tcb u x hx
    exact ⟨x', hx', es ▸ hs⟩
  · obtain ⟨y, hy, h1, h2⟩ := h.ofNtfn (k.ntfn q hn)
    refine ⟨y, (o.ntfn q y).2 hy, fun qs hqs u hu => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, hs⟩ := h1 qs hqs u hu
      obtain ⟨x', hx', es, -⟩ := o.tcb u x hx
      exact ⟨x', hx', es.trans hs⟩
    · obtain ⟨x, hx, hs⟩ := h2 t ht
      obtain ⟨x', hx', -, eb⟩ := o.tcb t x hx
      exact ⟨x', hx', eb.trans hs⟩
  · obtain ⟨z, hz, hq⟩ := h.ofReply (k.reply q hn)
    refine ⟨z, (o.reply q z).2 hz, fun t ht => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq t ht
    obtain ⟨x', hx', es, -⟩ := o.tcb t x hx
    exact ⟨x', hx', es ▸ hs⟩

/-- A frame cap's range does not wrap (`FrameNoWrapA`'s bound, for a cap about to be inserted). -/
def FrameWrap (c : Cap) : Prop :=
  ∀ dev p R mt sz md, c = .archObjectCap (.pageCap dev p R mt sz md) → p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

/-- A cap about to be held: a frame cap's range does not wrap, and a mapped cap carries a user-half address. -/
def FrameBound (c : Cap) : Prop := FrameWrap c ∧ VaBound c

/-- The cap `c` names no queue object / frame that no cap of `σ` names (`sameObjectAs` against a live cap). -/
structure KeyIn (σ : State Unit) (c : Cap) : Prop where
  ep : ∀ p b r, c = .endpointCap p b r → NamedEp σ p
  ntfn : ∀ p b r, c = .notificationCap p b r → NamedNtfn σ p
  reply : ∀ r rr, c = .replyCap r rr → NamedReply σ r
  frame : FrameBound c

theorem KeyIn.notNamesQ {σ : State Unit} {c : Cap} (h : ¬ NamesQ c) : KeyIn σ c where
  ep p b r e := absurd (by rw [e]; exact Or.inl ⟨p, b, r, rfl⟩ : NamesQ c) h
  ntfn p b r e := absurd (by rw [e]; exact Or.inr (Or.inl ⟨p, b, r, rfl⟩) : NamesQ c) h
  reply r rr e := absurd (by rw [e]; exact Or.inr (Or.inr (Or.inl ⟨r, rr, rfl⟩)) : NamesQ c) h
  frame := ⟨fun dev p R mt sz md e => absurd (by rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dev, p, R, mt, sz, md, rfl⟩))) : NamesQ c) h,
    fun ac a v e m => absurd (Or.inr (Or.inr (Or.inr (Or.inr ⟨ac, a, v, e, m⟩))) : NamesQ c) h⟩

theorem keyIn_ep {σ : State Unit} {p : ObjRef} {b r} {live : Cap} (hav : Avail σ live)
    (hs : sameObjectAs (.endpointCap p b r) live) : NamedEp σ p := by
  simp only [sameObjectAs, sameRegionAs] at hs
  cases live <;> simp [isEpCap, objRefOf] at hs
  rename_i p' b' r'
  subst hs
  exact ⟨b', r', hav⟩

theorem keyIn_ntfn {σ : State Unit} {p : ObjRef} {b r} {live : Cap} (hav : Avail σ live)
    (hs : sameObjectAs (.notificationCap p b r) live) : NamedNtfn σ p := by
  simp only [sameObjectAs, sameRegionAs] at hs
  cases live <;> simp [isNtfnCap, objRefOf] at hs
  rename_i p' b' r'
  subst hs
  exact ⟨b', r', hav⟩

theorem keyIn_reply {σ : State Unit} {p : ObjRef} {rr} {live : Cap} (hav : Avail σ live)
    (hs : sameObjectAs (.replyCap p rr) live) : NamedReply σ p := by
  simp only [sameObjectAs, sameRegionAs] at hs
  obtain ⟨cr', rfl⟩ := hs
  exact ⟨cr', hav⟩

/-- The `sameObjectAs` check against a live cap of the state gives `KeyIn`. -/
theorem KeyIn.of_same {σ : State Unit} {newCap live : Cap} (hav : Avail σ live) (hs : sameObjectAs newCap live)
    (hfb : FrameBound newCap) : KeyIn σ newCap :=
  ⟨fun p b r e => by subst e; exact keyIn_ep hav hs, fun p b r e => by subst e; exact keyIn_ntfn hav hs,
    fun r rr e => by subst e; exact keyIn_reply hav hs, hfb⟩

theorem not_namesQ_maxFree {c : Cap} (h : isUntypedCap c) : ¬ NamesQ (maxFreeIndexUpdate c) := by
  cases c <;> simp [isUntypedCap, maxFreeIndexUpdate, freeIndexUpdate, NamesQ] at h ⊢

/-- **`capInsert` keeps `FinK`** when the inserted cap names an object some cap already names. -/
theorem FinK.ofCapInsert {σ : State Unit} (h : FinK σ) {newCap : Cap} {src dest : CslotPtr} (hk : KeyIn σ newCap)
    {x : Unit × State Unit} (hx : x ∈ ((Fl4Spec.capInsert newCap src dest : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold Fl4Spec.capInsert at hx
  obtain ⟨⟨srcCap, s1⟩, hy1, h1⟩ := bind_mem hx
  obtain ⟨hsrc, e1⟩ := getCap_memC hy1
  simp only at hsrc e1
  have e1' := e1.symm
  subst e1'
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨oldCap, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨-, e3⟩ := getCap_memC hy3
  simp only at e3
  have e3' := e3.symm
  subst e3'
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨⟨u6, s6⟩, hy6, h6⟩ := bind_mem h5
  -- the untyped-as-full write keeps the objects and adds only a non-queue cap
  have K5 : ObjKeep σ s5 ∧ ∀ c, Avail s5 c → Avail σ c ∨ ¬ NamesQ c := by
    unfold setUntypedCapAsFull at hy5
    by_cases hc : isUntypedCap srcCap ∧ isUntypedCap newCap ∧ objRefOf srcCap = objRefOf newCap ∧
        capBitsUntyped srcCap = capBitsUntyped newCap
    · rw [if_pos hc] at hy5
      obtain ⟨o, a⟩ := setCap_keep hy5
      refine ⟨o, fun c hav => ?_⟩
      rcases a c hav with rfl | h'
      · exact Or.inr (not_namesQ_maxFree hc.1)
      · exact Or.inl h'
    · rw [if_neg hc] at hy5
      have e : (u5, s5) = ((), σ) := hy5
      have e' : s5 = σ := (Prod.mk.inj e).2
      subst e'
      exact ⟨ObjKeep.of_kheap rfl rfl, fun c hav => Or.inl hav⟩
  obtain ⟨o6, a6⟩ := setCap_keep hy6
  have K6 : FinK s6 := by
    refine h.keep2 (K5.1.trans o6) ⟨fun q ⟨b, r, hav⟩ => ?_, fun q ⟨b, r, hav⟩ => ?_, fun q ⟨rr, hav⟩ => ?_, ?_, ?_⟩
    · rcases a6 _ hav with e | h6'
      · exact hk.ep q b r e.symm
      · rcases K5.2 _ h6' with h5' | hn
        · exact ⟨b, r, h5'⟩
        · exact absurd (Or.inl ⟨q, b, r, rfl⟩) hn
    · rcases a6 _ hav with e | h6'
      · exact hk.ntfn q b r e.symm
      · rcases K5.2 _ h6' with h5' | hn
        · exact ⟨b, r, h5'⟩
        · exact absurd (Or.inr (Or.inl ⟨q, b, r, rfl⟩)) hn
    · rcases a6 _ hav with e | h6'
      · exact hk.reply q rr e.symm
      · rcases K5.2 _ h6' with h5' | hn
        · exact ⟨rr, h5'⟩
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨q, rr, rfl⟩))) hn
    · intro sl dev p R mt sz md hh hc
      rcases a6 (.archObjectCap (.pageCap dev p R mt sz md)) ⟨sl, hh, hc⟩ with e | h6'
      · exact hk.frame.1 dev p R mt sz md e.symm
      · rcases K5.2 _ h6' with ⟨sl0, h0, c0⟩ | hn
        · exact h.frame sl0 dev p R mt sz md h0 c0
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨dev, p, R, mt, sz, md, rfl⟩)))) hn
    · intro c hav
      rcases a6 c hav with e | h6'
      · exact e ▸ hk.frame.2
      · rcases K5.2 _ h6' with h5' | hn
        · exact h.capVa c h5'
        · exact fun ac a v e m => absurd (Or.inr (Or.inr (Or.inr (Or.inr ⟨ac, a, v, e, m⟩)))) hn
  suffices hs : HeapSame s6 x.2 from K6.of_kheap hs.1 hs.2
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 := (show y7 = (s6.isOriginalCap, s6) from hy7)
  subst e7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have e8 := pure_mem hy8
  subst e8
  obtain ⟨y9, hy9, h9⟩ := bind_mem h8
  have e9 := (show y9 = (s6.cdt src, s6) from hy9)
  subst e9
  obtain ⟨y10, hy10, h10⟩ := bind_mem h9
  have e10 := (show y10 = (s6.cdt dest, s6) from hy10)
  subst e10
  obtain ⟨⟨u11, s11⟩, hy11, h11⟩ := bind_mem h10
  have e11 := updateCdt_mem hy11
  cases e11
  obtain ⟨⟨u12, s12⟩, hy12, h12⟩ := bind_mem h11
  obtain ⟨e, e12⟩ := doExtendedOp_mem hy12
  cases e12
  have e13 := setOriginal_mem h12
  rw [e13]; exact ⟨rfl, rfl⟩

end

end Fl4Proofs.P4
