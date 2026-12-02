/-
P1 (aarch64): finalising the `PageDirectory` / `Pdpt` alias capabilities and assembling the VSpace
finalisation obligation (A64-S1A gen 41).

R2 does not read these two kinds. Their finalisation runs `unmap_page_table`, which only clears
descriptors: R2 survives it whatever table it is asked for. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FinRoot
import Fl4ProofsA64.P1.S1aR2FinFrame

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub T Ω Sg Scs : Set U64} {Z : U64 → Nat} {Lv Re bits : U64 → Nat}
  {n x : U64} {s q : S}

/-- A write that only keeps or clears VSpace words, away from the ASID table and the HighVSpace
headers, keeps R2. -/
theorem S1aR2.clearing (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (table : TabKeep st s q) (mem : VsZ st (L.ksb s) Pt s q) (headers : HrW st Hr s q)
    (caps : ∀ y ∈ OS, capA st q y = capA st s y) :
    S1aR2 st H OS Pt Pp Tb (HvRt st OS q) Te Kt Lv Re bits n q := by
  have tab := table.toDel
  have poolWord (p : U64) (hp : p ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa p o) = L.mem s (wa p o) ∨ L.mem q (wa p o) = 0#u64 :=
    mem _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have highSame : HvRt st OS q = Hr := by
    rw [h.highRoots]
    ext p
    constructor <;> rintro ⟨y, hy, m, a, eq⟩
    · exact ⟨y, hy, m, a, (caps y hy).symm.trans eq⟩
    · exact ⟨y, hy, m, a, (caps y hy).trans eq⟩
  have rootBack : ∀ a raw, ActiveAsidRoot st Pp q a raw → ActiveAsidRoot st Pp s a raw :=
    fun _ _ e => e.back tab poolWord
  have back : ∀ tag a sh va t, S1aPath st Pp n q tag a sh va t → S1aPath st Pp n s tag a sh va t := by
    intro _ _ _ _ _ path
    refine path.back rootBack (fun a raw entry kind => ?_)
      (fun _ _ _ _ _ old _ bd al => mem _ (Or.inl (h.pathWord old bd al)))
    obtain ⟨y, hy, backed⟩ := h.core.root.backed a raw entry
    rw [kind] at backed
    rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, backed⟩
    · cases bad
    · cases bad
    exact headers _ (by rw [h.highRoots]; exact ⟨y, hy, true, a, backed⟩)
  refine h.zeroedOn heap kinds tab mem headers (Set.Subset.refl _) caps
    (VsLk.activeZero h.core place tab mem caps (h.eptRoots.unmZ h.core heap h.pageTables))
    (h.core.root.activeZero place.pools tab mem caps) (h.core.stage1.activeZero place.pools place.tables tab mem)
    (by rw [highSame]; exact h.core.stage2.activeZero place.pools place.granules place.stage2 tab mem headers)
    (h.poolCaps.zero table poolWord (fun y hy _ _ => by rw [caps y hy]))
    (h.paths.shrink back
      (fun tag a sh va t path _ bd al => mem _ (Or.inl (h.pathWord (back tag a sh va t path) bd al)))
      (fun _ _ _ _ _ _ _ y hy _ eq => ⟨y, hy, (caps y hy).trans eq⟩)
      (fun _ _ _ _ _ _ _ _ y hy _ _ _ _ _ => ⟨y, hy, caps y hy⟩))

/-- Finalising a `PageDirectory` or `Pdpt` capability: `(Null, Null)`, and R2 over the other slots. -/
theorem S1aFin.alias (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hO : OSOK T Ω Sg OS)
    (vr : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s) Pt) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (high : HvRt st OS s ⊆ Hr)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (M : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa s) (kinds : KindA st OS s) (hx : x ∈ OS)
    {ptr asid va : U64} {m f : Bool} {c : capability.Cap} (cap : capA st s x = c)
    (alias_ : c = .PageDirectory ptr m asid va ∨ c = .Pdpt ptr m asid va) (a : A) :
    objects.finalise_cap st ar s a c f false ⦃ r => r.1.1 = .Null ∧
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa r.2.1 x ⦄ := by
  have R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits hPl.ipa s := M
  have here : S1aR2Place Pt Pp Tb (HvRt st OS s) Te Lv bits (L.ksb s) := place.monoHigh high
  have aligned b (hb : VsR (L.ksb s) Pt b) : Aligned b := vr.al b hb
  have unread : ¬ S1aR2Reads (capA st s x) := by
    rw [cap]
    rcases alias_ with rfl | rfl <;> exact id
  have untouched : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa s x := M.drop unread
  have walk : vspace.unmap_page_table st ar s a asid va ptr ⦃ r =>
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa r.1 x ⦄ := by
    refine WP.spec_mono (vspace.unmap_page_table.activeWrites hA hPl a R.core here aligned asid va ptr)
      fun r ⟨words, headers, write⟩ => ?_
    have writes := Wr0.w (fun b hb => vr.al b (Or.inl hb)) write
    have table : TabKeep st s r.1 := ⟨writes.1, fun i => by
      rw [writes.1]
      exact writes.mem_eq (vr.al _ (Or.inr (asW_at _ i))) (fun p => ptKs _ p (asW_at _ i))⟩
    have caps : ∀ y ∈ OS, capA st r.1 y = capA st s y := fun y hy => by
      have keep := capk_vsr vr hO (writes.mono fun _ hw => Or.inl hw) y hy
      rw [capA_eq, capA_eq] at keep
      exact okinj keep
    refine (R.clearing heap kinds here table words headers caps).toDelM.drop ?_
    rw [caps x hx]
    exact unread
  rcases alias_ with rfl | rfl
  all_goals
    rw [fin_cap_eq_obj (by simp)]
    unfold objects.finalise_cap_object
    dsimp only
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, untouched⟩
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, untouched⟩
    simp only [↓reduceIte]
  · refine WP.spec_bind (Pₘ := fun r : S × A => S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa r.1 x) ?_
      fun r pending => (WP.spec_ok _).2 ⟨rfl, pending⟩
    unfold vspace.unmap_page_directory
    exact walk
  · refine WP.spec_bind (Pₘ := fun r : S × A => S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits hPl.ipa r.1 x) ?_
      fun r pending => (WP.spec_ok _).2 ⟨rfl, pending⟩
    unfold vspace.unmap_pdpt
    exact walk

/-- The VSpace finalisation obligation of `LoopMP.r2M`, from the context of the loop's start. -/
theorem S1aFinVs.of {C M0 : S → Prop} {X : S → U64 → capability.Cap → Prop} {kb : U64}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits kb) (ptKs : ∀ b, PtW Pt b → ¬ AsW kb b)
    (base : ∀ s, C s → L.ksb s = kb) (high : ∀ s, M0 s → HvRt st OS s ⊆ Hr) (mdb : ∀ s, M0 s → MdbS st OS s) :
    S1aFinVs st ar OS C M0 X H Pt Pp Tb Te Kt Lv Re bits hPl.ipa := by
  intro s a x c f hC m0 M hx hc _ final vs
  have ksb := base s hC
  subst ksb
  have here := high s m0
  have mdbs := mdb s m0
  have kinds : KindA st OS s := by
    obtain ⟨_, _, _, hK, _, _⟩ := mdbs
    exact hK
  have cap : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  cases c with
  | PageTable ptr mapped asid va => exact S1aFin.pageTable hA hPl hO vr heap place here ptKs M mdbs hx cap final a
  | PageDirectory ptr mapped asid va =>
    exact S1aFin.alias hA hPl hO vr heap place here ptKs M kinds hx cap (Or.inl rfl) a
  | Pdpt ptr mapped asid va => exact S1aFin.alias hA hPl hO vr heap place here ptKs M kinds hx cap (Or.inr rfl) a
  | Pml4 ptr mapped asid =>
    exact S1aFin.root hA hO vr heap place here ptKs M mdbs hx cap (Or.inl ⟨_, _, rfl⟩) final a
  | HighVSpace ptr mapped asid =>
    exact S1aFin.root hA hO vr heap place here ptKs M mdbs hx cap (Or.inr (Or.inl ⟨_, _, rfl⟩)) final a
  | Ept ptr level mapped asid va =>
    by_cases zero : level = 0#u64
    · subst zero
      exact S1aFin.root hA hO vr heap place here ptKs M mdbs hx cap (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) final a
    · exact S1aFin.eptInner hO heap M mdbs hx cap zero final a
  | Frame ptr size rights dev mapped ept asid va =>
    exact S1aFin.frame hA hPl vr hO heap place here M kinds hx ptKs ⟨ptr, size, rights, dev, mapped, ept, asid, va⟩ cap f a
  | AsidPool ptr base' => exact S1aFin.pool hA hO vr heap place here M mdbs hx cap final a
  | _ => exact vs.elim

end Fl4ProofsA64.P1.W7.R.ST
