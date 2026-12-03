/-
P3 (aarch64, A64-P3 Untyped W2; lead 04:45Z item 1): **the J5 and J7 slot contents after the dead-object drop.**
FL4's memory and the CDT ghost are unchanged; the record moves to the filtered sets and `dropHA D H`.

* **`utDrop_J5A`**: the concrete J5. `MdbInvA`, `IrqRunA` and `HandlersActiveA` read only memory and the chains, so
  they are unchanged; the slot facts need the removed set to cut no object (`own`, `slotOff`).
* **`utDrop_J7A`**: the concrete J7 at `J7R2A`, the `S1aR2` / `S1aKtUt` part by A64 P1's `S1aR2.restrict` at the
  kept pages `s1aKeptPt H' Pt`.

`utDrop_J7A`'s hypotheses beyond the closure facts, **not produced here**: `arm` (P1's `S1aArmCol` column at the
dropped heap) and `omega` (the page-table and ASID-table words stay in `Ω`). No named premise.
-/
import Fl4ProofsA64.P3.UtDropA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P1.S1aR2Restrict
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

variable {D : Set Fl4SpecA64.ObjRef} {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}

theorem utDrop_J5A {Z : XSetsA} {H : Heap} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (h : J5A st Z H OS s σ m)
    (slotOff : ∀ y, IsSlotA (dropThA D Z.th) y → specPtr y ∉ D)
    (own : ∀ y ∈ OS, specPtr y ∉ D → IsSlotA Z.th y → IsSlotA (dropThA D Z.th) y)
    (σ' : Fl4SpecA64.State Unit) (m' : Fl4SpecA64.McState) :
    J5A st (dropZA D Z) (dropHA D H) (dropSetA D OS) s σ' m' := by
  obtain ⟨mdb, sub, nul⟩ := h
  refine ⟨mdb, fun y hy => ⟨sub y ?_, slotOff y hy⟩, fun y hy hn => nul y hy.1 fun hs => hn (own y hy.1 hy.2 hs)⟩
  obtain ⟨p, hp⟩ := hy
  refine ⟨p, ?_⟩
  rcases hp with ⟨r, hr, rest⟩ | ⟨ht, rest⟩
  · exact Or.inl ⟨r, (dropThA_someA.1 hr).2, rest⟩
  · exact Or.inr ⟨(dropThA_someA.1 ht).2, rest⟩

/-- The `S1aCapCol` column over the retained slots: every non-null slot is retained. -/
theorem utDrop_capColA {H H' : Heap} {OS O' Ub : Set U64} {s : S} (h : S1aCapCol st H OS Ub s)
    (sub : O' ⊆ OS) (nonnull : ∀ y ∈ OS, capA st s y ≠ .Null → y ∈ O') (frames : FrameOK st H' O' s) :
    S1aCapCol st H' O' Ub s := by
  have words : ∀ w ∈ FrameWords st O' s, w ∈ FrameWords st OS s := by
    rintro w ⟨al, y, hy, rest⟩
    exact ⟨al, y, sub hy, rest⟩
  refine ⟨fun b hb => ?_, ?_, frames⟩
  · obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, rest⟩ := h.uf b hb
    exact ⟨y, nonnull y hy (by rw [hc]; exact fun e => by cases e), ptr, size, rights, x1, x2, x3, x4, bits, hc, rest⟩
  · have u : UserOffUt st OS (FrameWords st O' s) s := UserOffUt.mono words h.uo
    refine ⟨fun x hx p b i hc => u.1 x (sub hx) p b i hc, fun x hx p b i hc hn => ?_⟩
    refine u.2 x (sub hx) p b i hc fun ⟨hz, hsra⟩ => hn ⟨?_, hsra⟩
    refine nonnull _ hz fun e => ?_
    rw [e, sraA_null] at hsra
    cases hsra

theorem utDrop_J7A {Z : XSetsA} {H H' : Heap} {OS O' : Set U64} {s : S} {σ σ' : Fl4SpecA64.State Unit}
    {m m' : Fl4SpecA64.McState} {nA : U64} (h : J7A st (J7R2A st ar nA) Z H OS s σ m)
    (hH' : H' = dropHA D H)
    (restr : ∀ Kt, S1aKtUt st OS Kt s → S1aRestrict st H H' OS O' Kt s)
    (kinds : KindA st OS s) (frames : FrameOK st H' O' s)
    (arm : ∀ Ub, S1aArmCol st H Z.Cs OS Z.V Ub s → S1aArmCol st H' Z.Cs O' (dropSetA D Z.V) Ub s)
    (omega : ∀ Pt b, VsR (L.ksb s) (s1aKeptPt H' Pt) b → b ∈ H.omega → b ∈ H'.omega)
    (vcpu : ∀ x ∈ O', ∀ v, capA st s x = .Vcpu v → specPtr v ∉ D)
    (pages : ∀ p, SchedPageA st (dropZA D Z) O' s p → PtHG H' {p}) :
    J7A st (J7R2A st ar nA) (dropZA D Z) H' O' s σ' m' := by
  obtain ⟨Pt, Ub, vr, pool, armc, capc, vc, fr, hi, sched, apart, frub, alub, vcub, Pp, Tb, Hr, Te, Kt, Lv, Re, bits, r2, kt, ktab, hkl⟩ := h
  obtain ⟨KLv, ktab2, hik⟩ := hkl
  have E := restr Kt kt
  have sub : O' ⊆ OS := E.slots
  have kept : ∀ p, p ∈ s1aKeptPt H' Pt → p ∈ Pt := fun p hp => hp.1
  have vsr : ∀ b, VsR (L.ksb s) (s1aKeptPt H' Pt) b → VsR (L.ksb s) Pt b := by
    intro b hb
    rcases hb with ⟨p, hp, rest⟩ | a
    · exact Or.inl ⟨p, kept p hp, rest⟩
    · exact Or.inr a
  have frameSub : ∀ b, b ∈ H'.frame → b ∈ H.frame := by
    rintro b ⟨al, p, k, hp, rest⟩
    exact ⟨al, p, k, E.sub p k hp, rest⟩
  have vr' : VrOK H'.omega H'.frame H'.scs H'.scBits O' (dropSetA D Z.V) Ub (L.ksb s) (s1aKeptPt H' Pt) := by
    refine
      { al := fun b hb => vr.al b (vsr b hb)
        om := fun b hb => omega Pt b hb (vr.om b (vsr b hb))
        sg := fun b hb m => vr.sg b (vsr b hb) (frameSub b m)
        sc := fun b hb c hc => ?_
        os := fun b hb ⟨y, hy, r⟩ => vr.os b (vsr b hb) ⟨y, sub hy, r⟩
        vc := fun b hb hv => ?_
        ub := fun b hb => vr.ub b (vsr b hb)
        ks := fun b hb => vr.ks b (vsr b hb) }
    · subst hH'
      rw [dropHA_scsA] at hc
      rw [dropHA_scBitsA H hc.2]
      exact vr.sc b (vsr b hb) c hc.1
    · obtain ⟨v, hv, rest⟩ := hv
      exact vr.vc b (vsr b hb) ⟨v, hv.1, rest⟩
  have pool' : PoolNamed st O' s := fun i => WP.spec_mono (pool i) fun p hp nz => by
    obtain ⟨y, hy, b, hc⟩ := hp nz
    exact ⟨y, E.nonnull y hy (by rw [hc]; exact fun e => by cases e), b, hc⟩
  have vc' : VcCap st (dropSetA D Z.V) O' s := fun y hy v hc => ⟨vc y (sub hy) v hc, vcpu y hy v hc⟩
  have fr' : DevFrAl st O' s := fun y hy => fr y (sub hy)
  have hi' : HiCap511 st O' s := fun y hy => hi y (sub hy)
  have sched' : ∀ p, SchedPageA st (dropZA D Z) O' s p → p ∈ s1aKeptPt H' Pt := by
    intro p hp
    refine ⟨sched p ?_, pages p hp⟩
    unfold SchedPageA at hp ⊢
    rcases hp with a | a | a | a | ⟨r, a, e⟩ | a | ⟨y, a, e⟩ | ⟨u, hu, a⟩
    · exact Or.inl a.1
    · exact Or.inr (Or.inl a.1)
    · exact Or.inr (Or.inr (Or.inl a.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, a.1, e⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a.1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, a.1, e⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, sub hu, a⟩))))))
  have apart' : ∀ b, VcW (dropSetA D Z.V) b → ∀ o : U64, o.val < 223488 →
      core.num.U64.wrapping_add (L.ksb s) o ≠ b := by
    rintro b ⟨v, hv, rest⟩
    exact apart b ⟨v, hv.1, rest⟩
  have r2' := r2.restrict E kinds frames
  have kt' : S1aKtUt st O' Kt s := fun k hk x hx => kt k hk x (sub hx)
  exact ⟨s1aKeptPt H' Pt, Ub, vr', pool', arm Ub armc, utDrop_capColA capc sub E.nonnull frames, vc', fr', hi',
    sched', apart', CapInv.sub frub sub, alub, fun b ⟨v, hv, rest⟩ => vcub b ⟨v, hv.1, rest⟩,
    Pp, _, _, _, Kt, Lv, Re, bits, r2', kt', ktab, KLv, ktab2, hik.kt, fun y hy => hik.hdr y (sub hy)⟩

end

end Fl4ProofsA64.P3

/-! ## The VSpace core records (lead 04:45Z item 1) -/

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

variable {D : Set Fl4SpecA64.ObjRef} {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem utIsSlot_dropA {th : TypedHeapA} {y : U64} (h : IsSlotA (dropThA D th) y) : IsSlotA th y := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  rcases hp with ⟨r, hr, rest⟩ | ⟨ht, rest⟩
  · exact Or.inl ⟨r, (dropThA_someA.1 hr).2, rest⟩
  · exact Or.inr ⟨(dropThA_someA.1 ht).2, rest⟩

/-- `JAtZA.pml`. `named`: the root a retained slot's cap names is retained. -/
theorem utDrop_pmlA {Z : XSetsA} {s : S}
    (h : ∀ y, IsSlotA Z.th y → ∀ p mp asid, capAtA (L.mem s) y = .Pml4 p mp asid → p ∈ Z.S1 ∧ Z.Lv p = 0)
    (named : ∀ y, IsSlotA (dropThA D Z.th) y → ∀ p mp asid, capAtA (L.mem s) y = .Pml4 p mp asid → specPtr p ∉ D) :
    ∀ y, IsSlotA (dropZA D Z).th y → ∀ p mp asid, capAtA (L.mem s) y = .Pml4 p mp asid →
      p ∈ (dropZA D Z).S1 ∧ (dropZA D Z).Lv p = 0 := fun y hy p mp asid hc => by
  obtain ⟨a, b⟩ := h y (utIsSlot_dropA hy) p mp asid hc
  exact ⟨⟨a, named y hy p mp asid hc⟩, b⟩

theorem utDrop_stage2CoreA {Z : XSetsA} {s : S} {σ : Fl4SpecA64.State Unit} (h : Stage2CoreA (L := L) Z s σ)
    (named : ∀ y, IsSlotA (dropThA D Z.th) y → ∀ p l mp asid va, capAtA (L.mem s) y = .Ept p l mp asid va →
      specPtr p ∉ D) : Stage2CoreA (L := L) (dropZA D Z) s (Fl4SpecA64.detype D σ) where
  obj := fun r hr => by
    rw [detype_keptA σ hr.2]
    exact h.obj r hr.1
  back := fun p es hp => by
    obtain ⟨hk, hp⟩ := detype_someA.1 hp
    obtain ⟨r, hr, e⟩ := h.back p es hp
    exact ⟨r, ⟨hr, e ▸ hk⟩, e⟩
  cap := fun y hy p l mp asid va hc =>
    ⟨h.cap y (utIsSlot_dropA hy) p l mp asid va hc, named y hy p l mp asid va hc⟩

theorem utDrop_highCoreA {Z : XSetsA} {s : S} {σ : Fl4SpecA64.State Unit} (h : HighVSpaceCoreA (L := L) Z s σ)
    (named : ∀ y, IsSlotA (dropThA D Z.th) y → ∀ p mp asid, capAtA (L.mem s) y = .HighVSpace p mp asid →
      specPtr p ∉ D) : HighVSpaceCoreA (L := L) (dropZA D Z) s (Fl4SpecA64.detype D σ) where
  obj := fun r hr => by
    rw [detype_keptA σ hr.2]
    exact h.obj r hr.1
  back := fun p l1 hp => by
    obtain ⟨hk, hp⟩ := detype_someA.1 hp
    obtain ⟨r, hr, e⟩ := h.back p l1 hp
    exact ⟨r, ⟨hr, e ▸ hk⟩, e⟩
  cap := fun y hy p mp asid hc => ⟨h.cap y (utIsSlot_dropA hy) p mp asid hc, named y hy p mp asid hc⟩

end Fl4ProofsA64.P3
