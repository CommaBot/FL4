/-
P3 (AArch64, delete hooks; entry record edit F1-F6, `SIdleA` / `SActA`): **the new record fields across the loop's
slot steps**. The swap, the emptying and the zombie write only move caps between slots or write a null / zombie cap,
so no idle-thread or idle-SC cap appears (`SIdleA.slotA`). `SActA`'s keep is `P3/DelSactSlotA`. No named premise; new module.
-/
import Fl4ProofsA64.P3.Stage3CapFrameA
import Fl4ProofsA64.P3.Stage3FBootA
import Fl4ProofsA64.P3.CnodeDelStepA
import Fl4ProofsA64.P3.DelStepSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64 Fl4Spec

/-- The caps of the new state's objects are old caps of the same slot or satisfy `P`; CNode well-formedness is
kept. -/
def CapProvA (P : Cap → Prop) (σ σ' : State Unit) : Prop :=
  WfKeepA σ σ' ∧ ∀ q o', σ'.kheap q = some o' → ∀ b a, capOf o' b = some a →
    P a ∨ ∃ o, σ.kheap q = some o ∧ capOf o b = some a

theorem CapProvA.of_kheap {P : Cap → Prop} {σ σ' : State Unit} (h : σ'.kheap = σ.kheap) : CapProvA P σ σ' :=
  ⟨WfKeepA.of_kheap h, fun q o' hq b a hc => Or.inr ⟨o', by rw [← h]; exact hq, hc⟩⟩

theorem CapProvA.trans {P : Cap → Prop} {σ1 σ2 σ3 : State Unit} (h1 : CapProvA P σ1 σ2) (h2 : CapProvA P σ2 σ3) :
    CapProvA P σ1 σ3 :=
  ⟨h1.1.trans h2.1, fun q o3 hq b a hc => by
    rcases h2.2 q o3 hq b a hc with hp | ⟨o2, hq2, hc2⟩
    · exact Or.inl hp
    · exact h1.2 q o2 hq2 b a hc2⟩

theorem setCap_provA' {P : Cap → Prop} {c : Cap} (hc : P c) (cte : CslotPtr) {σ : State Unit} {r : Unit × State Unit}
    (hr : r ∈ (setCap (Z := Unit) c cte σ).1) : CapProvA P σ r.2 := by
  obtain ⟨o, o', hk, hσ, hcap, hw⟩ := setCap_memA (p := cte.1) (cref := cte.2) hr
  have k2 : r.2.kheap = Function.update σ.kheap cte.1 (some o') := by rw [hσ]
  refine ⟨fun q n => ?_, fun q x hq b a ha => ?_⟩
  · by_cases e : q = cte.1
    · subst e
      rw [k2, Function.update_self, hk]
      constructor
      · rintro ⟨cs, e1, w⟩
        obtain ⟨cs0, e0, w0⟩ := (hw n).1 ⟨cs, Option.some.inj e1, w⟩
        exact ⟨cs0, by rw [e0], w0⟩
      · rintro ⟨cs, e1, w⟩
        obtain ⟨cs0, e0, w0⟩ := (hw n).2 ⟨cs, Option.some.inj e1, w⟩
        exact ⟨cs0, by rw [e0], w0⟩
    · rw [k2, Function.update_of_ne e]
  · by_cases e : q = cte.1
    · subst e
      rw [k2, Function.update_self] at hq
      cases hq
      rcases hcap b a ha with ⟨-, ea⟩ | h
      · exact Or.inl (ea ▸ hc)
      · exact Or.inr ⟨o, hk, h⟩
    · rw [k2, Function.update_of_ne e] at hq
      exact Or.inr ⟨x, hq, ha⟩

/-- **F3–F6 across a slot-only spec step** with cap provenance. -/
theorem SIdleA.provA {σ σ' : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (HS : SpecSlotA σ σ')
    (C : CapProvA (NoIdleCapV m n) σ σ') : SIdleA σ' m n := by
  refine h.slotA HS fun sl a hs => ?_
  obtain ⟨o', k1, hc⟩ := specCapAtA_of_capOf hs
  rcases C.2 sl.1 o' k1 sl.2 a hc with hp | ⟨o, k0, h0⟩
  · exact Or.inr hp
  left
  rcases HS.kh sl.1 with e' | ⟨r, cs, cs', e1, e2⟩ | ⟨y, y', e1, e2, -⟩
  · unfold specCapAtA at hs ⊢; rwa [← e']
  · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
    unfold specCapAtA at hs ⊢
    rw [k1] at hs; rw [k0]
    simp only at hs ⊢
    split at hs
    case isFalse => cases hs
    case isTrue hwf =>
      obtain ⟨cs2, e3, w3⟩ := (C.1 sl.1 r).1 ⟨cs', k1, hwf⟩
      rw [k0] at e3; cases e3
      rw [if_pos w3]
      exact h0
  · rw [k0] at e1; rw [k1] at e2; cases e1; cases e2
    unfold specCapAtA
    rw [k0]
    exact h0

/-- A cap read from a slot is not an idle cap. -/
theorem SIdleA.readA {σ σ' : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) {sl : CslotPtr} {c : Cap}
    (hr : (c, σ') ∈ (getCap (Z := Unit) sl σ).1) : NoIdleCapV m n c := by
  have e := getCap_specAtA hr
  exact ⟨fun i hi ec => (h.f6 sl).1 i hi (ec ▸ e), fun b ec => (h.f6 sl).2 b (ec ▸ e)⟩

theorem SIdleA.swapForDeleteA {σ σ' : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (HS : SpecSlotA σ σ')
    {s1 s2 : CslotPtr} (hr : ((), σ') ∈ (capSwapForDelete (Z := Unit) s1 s2 σ).1) : SIdleA σ' m n := by
  refine h.provA HS ?_
  unfold capSwapForDelete NonDet.when at hr
  split_ifs at hr with hne
  swap
  · exact CapProvA.of_kheap (by rw [show σ' = σ from congrArg Prod.snd (show ((), σ') = ((), σ) from hr)])
  obtain ⟨x1, hx1, hr⟩ := mem_bindA.1 hr
  have e1 : x1.2 = σ := getCap_stateA s1 σ x1 hx1
  obtain ⟨x2, hx2, hr⟩ := mem_bindA.1 hr
  have e2 : x2.2 = σ := (getCap_stateA s2 x1.2 x2 hx2).trans e1
  have n1 : NoIdleCapV m n x1.1 := h.readA hx1
  have n2 : NoIdleCapV m n x2.1 := by
    rw [e1] at hx2
    exact h.readA hx2
  rw [e2] at hr
  unfold capSwap at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have pa := setCap_provA' (P := NoIdleCapV m n) n2 _ ha
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have pb := setCap_provA' (P := NoIdleCapV m n) n1 _ hb
  refine (pa.trans pb).trans (CapProvA.of_kheap ?_)
  have key : NdK (do
      let slot1P ← NonDet.gets fun s : State Unit => s.cdt s1
      let slot2P ← NonDet.gets fun s : State Unit => s.cdt s2
      let cdt ← NonDet.gets fun s : State Unit => s.cdt
      let cdt' ← pure (fun k => if cdt k = some s1 then some s2
        else if cdt k = some s2 then some s1 else cdt k)
      setCdt (Function.update (Function.update cdt' s1 (cdt' s2)) s2 (cdt' s1))
      doExtendedOp (capSwapExt s1 s2 slot1P slot2P)
      let isOriginal ← NonDet.gets fun s : State Unit => s.isOriginalCap
      setOriginal s1 (isOriginal s2)
      setOriginal s2 (isOriginal s1)) := by
    repeat' first
      | exact ndk_pure _ | exact ndk_pure' _ | exact ndk_gets _ | exact ndk_setCdt _
      | exact ndk_doExtendedOp _ | exact ndk_setOriginal _ _
      | (refine NdK.bind ?_ (fun _ => ?_))
  exact (key _ _ hr).1

theorem SIdleA.emptySlotA {σ σ' : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (HS : SpecSlotA σ σ')
    {sl : CslotPtr} (hr : ((), σ') ∈ (emptySlot (Z := Unit) sl .nullCap σ).1) : SIdleA σ' m n := by
  refine h.provA HS ?_
  unfold emptySlot at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  have ex : x.2 = σ := getCap_stateA sl σ x hx
  rw [ex] at hr
  by_cases hc : x.1 = .nullCap
  · rw [if_pos hc] at hr
    exact CapProvA.of_kheap (by rw [show σ' = σ from congrArg Prod.snd (show ((), σ') = ((), σ) from hr)])
  rw [if_neg hc] at hr
  have step : ∀ {α β : Type} {f : NonDet (State Unit) α} {g : α → NonDet (State Unit) β} {s : State Unit}
      {y : β × State Unit}, NdK f → y ∈ ((f >>= g) s).1 → ∃ z : α × State Unit, z.2.kheap = s.kheap ∧
        y ∈ (g z.1 z.2).1 := fun hf hy => by
    obtain ⟨z, hz, hy⟩ := mem_bindA.1 hy
    exact ⟨z, (hf _ z hz).1, hy⟩
  obtain ⟨z1, k1, hr⟩ := step (ndk_gets _) hr
  obtain ⟨z2, k2, hr⟩ := step (ndk_gets _) hr
  obtain ⟨z3, k3, hr⟩ := step (ndk_pure' _) hr
  obtain ⟨z4, k4, hr⟩ := step (ndk_setCdt _) hr
  obtain ⟨z5, k5, hr⟩ := step (ndk_doExtendedOp _) hr
  obtain ⟨z6, k6, hr⟩ := step (ndk_setOriginal _ _) hr
  obtain ⟨z7, hz7, hr⟩ := mem_bindA.1 hr
  have p7 := setCap_provA' (P := NoIdleCapV m n) NoIdleCapV.null _ hz7
  have k8 := (ndk_postCapDeletion _ _ _ hr).1
  have k0 : z6.2.kheap = σ.kheap := k6.trans (k5.trans (k4.trans (k3.trans (k2.trans k1))))
  exact (CapProvA.of_kheap k0).trans (p7.trans (CapProvA.of_kheap k8))

theorem SIdleA.setCapZombieA {σ σ' : State Unit} {m : McState} {n : Nat} (h : SIdleA σ m n) (HS : SpecSlotA σ σ')
    {sl : CslotPtr} {c : Cap} (hc : NoIdleCapV m n c) (hr : ((), σ') ∈ (setCap (Z := Unit) c sl σ).1) :
    SIdleA σ' m n :=
  h.provA HS (setCap_provA' hc sl hr)

end Fl4ProofsA64.P3
