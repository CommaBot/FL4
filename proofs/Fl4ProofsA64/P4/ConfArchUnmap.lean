/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2b-1: the page unmap** (l4v `unmap_page_reads_respects`).
The subject's ASID gives the same top-level table in both runs and every table the walk visits is the subject's, hence equal.
Premises (`UnmapOk`, mapped caps only): the ASID is the subject's, `PasRefined`, `RootAlignedA`; the slot readable. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcVsSpec3
import Fl4ProofsA64.P4.AcVsUnmapOps
import Fl4ProofsA64.P4.ConfInvCdtList

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

theorem asidPoolsOf_eq (σ : State DetExt) (p : ObjRef) : asidPoolsOf σ p = asidPoolOf σ p := by
  cases h : σ.kheap p with
  | none => simp [asidPoolsOf, asidPoolOf, optMap, aobjsOf, aobjOf, h]
  | some ko =>
    cases ko with
    | archObj ao => cases ao <;> simp [asidPoolsOf, asidPoolOf, optMap, aobjsOf, aobjOf, Fl4SpecA64.asidPoolOf, h]
    | _ => simp [asidPoolsOf, asidPoolOf, optMap, aobjsOf, aobjOf, h]

theorem vspaceForAsid_congr {s t : State DetExt} {asid : Asid} (h : asid ≠ 0 → EquivAsid asid s t) :
    vspaceForAsid asid s = vspaceForAsid asid t := by
  unfold vspaceForAsid
  rw [lookup_bind_eq, lookup_bind_eq]
  by_cases ha : asid = 0
  · subst ha; rfl
  obtain ⟨h1, h2⟩ := h ha
  have e : ∀ σ : State DetExt, entryForAsid asid σ =
      (σ.archState.armAsidTable (asidHighBitsOf asid)).bind (fun p => (asidPoolsOf σ p).bind (fun pool => pool (asidLowBitsOf asid))) :=
    fun _ => rfl
  have key : entryForAsid asid s = entryForAsid asid t := by
    rw [e s, e t, ← h1]
    cases hp : s.archState.armAsidTable (asidHighBitsOf asid) with
    | none => rfl
    | some p =>
      obtain ⟨h3, h4⟩ := h2 p hp
      simp only [Option.bind_some, asidPoolsOf_eq]
      cases hs : asidPoolOf s p with
      | none =>
        cases ht : asidPoolOf t p with
        | none => rfl
        | some f => obtain ⟨g, hg⟩ := h3.2 ⟨f, ht⟩; rw [hs] at hg; cases hg
      | some f =>
        obtain ⟨g, hg⟩ := h3.1 ⟨f, hs⟩
        rw [hg]
        exact h4 f g hs hg
  show Option.bind _ (fun _ => Option.bind (entryForAsid asid s) _) = Option.bind _ (fun _ => Option.bind (entryForAsid asid t) _)
  rw [key]
  have o : (Lookup.oassert (0 < asid) s : Option Unit) = Lookup.oassert (0 < asid) t := by unfold Lookup.oassert; split <;> rfl
  rw [o]
  rfl

/-- A walk that starts in a table of the set `P`, closed under table entries, on states that agree on `P`, gives the same result. -/
theorem ptWalkN_congr {s t : State DetExt} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, s.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach s q sh → pageBits < sh →
      P q → P (pptrFromPte e)) (hk : ∀ q, P q → s.kheap q = t.kheap q) (bot : VmLevel) (vptr : VSpaceRef) :
    ∀ (n : Nat) (level : VmLevel) (ptPtr : ObjRef), level.val ≤ 3 → isAligned ptPtr (ptBits (levelType level)) →
      VsReach s ptPtr (ptBitsLeft level) → P ptPtr →
      ptWalkN n level bot ptPtr vptr (ptesOf s) = ptWalkN n level bot ptPtr vptr (ptesOf t)
  | 0, level, ptPtr, _, _, _, _ => by unfold ptWalkN; rfl
  | n + 1, level, ptPtr, hl, hal, hr, hq => by
    unfold ptWalkN
    by_cases hb : bot < level
    · rw [if_pos hb, lookup_bind_eq, lookup_bind_eq]
      have e : ptesOf s (levelType level) (ptSlotOffset level ptPtr vptr) =
          ptesOf t (levelType level) (ptSlotOffset level ptPtr vptr) :=
        ptesOf_congr (hk _ (by rw [tableBase_ptSlotOffset vptr hal]; exact hq))
      have e' : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf t) =
          oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf s) := e.symm
      rw [e']
      cases hpte : ptesOf s (levelType level) (ptSlotOffset level ptPtr vptr) with
      | none =>
        have h2 : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf s) = none := hpte
        rw [h2]; rfl
      | some pte =>
        have h2 : oapply2 (levelType level) (ptSlotOffset level ptPtr vptr) (ptesOf s) = some pte := hpte
        rw [h2]
        simp only [Option.bind_some]
        by_cases ht : pte.isPageTablePTE = true
        · rw [if_pos ht]
          have h0 : 0 < level.val := by
            have : level.val ≠ 0 := by
              intro e0
              have : level = 0 := Fin.ext e0
              subst this
              exact absurd hb (by simp [Fin.not_lt_zero])
            omega
          obtain ⟨hl', hal', hch, hPc⟩ := walk_step hl h0 hpte ht hal hr P hP hq
          exact ptWalkN_congr P hP hk bot vptr n (level - 1) _ hl' hal' hch hPc
        · rw [if_neg ht]; rfl
    · rw [if_neg hb]; rfl

def UnmapOk (aag : PASA L) (asid : Asid) (σ : State DetExt) : Prop := aag.asidAbs asid = aag.subject ∧ PasRefined aag σ ∧ RootAlignedA σ

theorem findVspaceForAsid_eval {σ : State DetExt} {asid : Asid} {y : Except LookupFailure ObjRef × State DetExt}
    (h : y ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) σ).1) :
    y = (match (vspaceForAsid asid σ).filter (fun r => match σ.kheap r with | some (.archObj (.ext _)) => false | _ => true) with
      | some r => Except.ok r | none => Except.error .invalidRoot, σ) := by
  unfold findVspaceForAsid at h
  obtain ⟨vo, s1, h1, h2⟩ := bindE_liftE_mem h
  have e1 : (vo, s1) = (vspaceForAsid asid σ, σ) := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨vo2, s2, h3, h4⟩ := bindE_liftE_mem h2
  have e2 : (vo2, s2) = ((vspaceForAsid asid s1).filter (fun r => match s1.kheap r with | some (.archObj (.ext _)) => false | _ => true), s1) := h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  revert h4
  generalize (vspaceForAsid asid s2).filter (fun r => match s2.kheap r with | some (.archObj (.ext _)) => false | _ => true) = o
  cases o <;> exact fun h4 => h4

/-- Two runs of a guard with the same condition either both go on, or both stop with the state unchanged. -/
theorem unlessE_pair {β : Type} {s t : State DetExt} {c : Prop} [Decidable c] {e : LookupFailure}
    {f g : Unit → LFMonad DetExt β} {y z : Except LookupFailure β × State DetExt}
    (h : y ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= f : LFMonad DetExt β) s).1)
    (k : z ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= g : LFMonad DetExt β) t).1) :
    (y ∈ (f () s).1 ∧ z ∈ (g () t).1) ∨ (y.2 = s ∧ z.2 = t) := by
  rcases unlessE_bind_mem h with ⟨c1, h1⟩ | ⟨c1, h1⟩ <;> rcases unlessE_bind_mem k with ⟨c2, k1⟩ | ⟨c2, k1⟩
  · exact Or.inl ⟨h1, k1⟩
  · exact absurd c1 c2
  · exact absurd c2 c1
  · exact Or.inr ⟨by rw [h1], by rw [k1]⟩

/-- The part of `unmapPage` after the walk: both runs have the same slot in a table of the subject. -/
theorem unmapTail_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (pgsz : VMPageSize) (asid : Asid) (vptr : VSpaceRef) (pptr : ObjRef) (lev : VmLevel) (slot : ObjRef)
    (hown : aag.objAbs (tableBase (levelType lev) slot) = aag.subject) :
    let m : LFMonad DetExt Unit := do
      NonDetE.unlessE (ptBitsLeft lev = pageBitsForSize pgsz) <| NonDetE.throwError .invalidRoot
      let pte ← NonDetE.liftE (getPte (levelType lev) slot)
      NonDetE.unlessE (pte.isPagePTE = true ∧ pptrFromPte pte = pptr) <| NonDetE.throwError .invalidRoot
      NonDetE.liftE (storePte (levelType lev) slot .invalidPTE)
      NonDetE.liftE (doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot)))
      NonDetE.liftE (invalidateTlbByAsidVa asid vptr)
    ∀ y ∈ (m s).1, ∀ z ∈ (m t).1, ReadsEquiv aag y.2 z.2 ∧ AffectsEquiv aag l y.2 z.2 := by
  intro m y h z k
  rcases unlessE_pair h k with ⟨h5, g5⟩ | ⟨e1, e2⟩
  swap
  · rw [e1, e2]; exact ⟨hI, hA⟩
  obtain ⟨pte, s3, h6, h7⟩ := bindE_liftE_mem h5
  obtain ⟨pte', t3, g6, g7⟩ := bindE_liftE_mem g5
  obtain ⟨p1, es3⟩ := getPte_mem h6
  obtain ⟨p2, et3⟩ := getPte_mem g6
  simp only at es3 et3 p1 p2
  subst s3 t3
  have hk := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown))
  obtain rfl : pte = pte' := Option.some.inj (p1.symm.trans ((ptesOf_congr hk).trans p2))
  rcases unlessE_pair h7 g7 with ⟨h8, g8⟩ | ⟨e1, e2⟩
  swap
  · rw [e1, e2]; exact ⟨hI, hA⟩
  obtain ⟨_, s4, h9, h10⟩ := bindE_liftE_mem h8
  obtain ⟨_, t4, g9, g10⟩ := bindE_liftE_mem g8
  obtain ⟨a1, b1⟩ := storePte_rr' aag l hI hA _ _ _ (canRead_of_owned hown) h9 g9
  obtain ⟨_, s5, h11, h12⟩ := bindE_liftE_mem h10
  obtain ⟨_, t5, g11, g12⟩ := bindE_liftE_mem g10
  obtain ⟨a2, b2⟩ := cleanByVA_PoU_rr aag l a1 b1 _ _ h11 g11
  obtain ⟨_, s6, h13, h14⟩ := liftE_mem h12
  obtain ⟨_, t6, g13, g14⟩ := liftE_mem g12
  rw [(Prod.mk.inj h14).2, (Prod.mk.inj g14).2]
  exact invalidateTlbByAsidVa_rr aag l a2 b2 _ _ h13 g13

/-- **`unmapPage`** respects `ReadsEquiv` for the subject's ASID. -/
theorem unmapPage_rr (aag : PASA L) (l : L) (pgsz : VMPageSize) (asid : Asid) (vptr : VSpaceRef) (pptr : ObjRef) :
    ReadsRespects aag l (UnmapOk aag asid) (unmapPage pgsz asid vptr pptr : SMonad DetExt Unit) := by
  intro s t hI hA ⟨hasid, hp, hroot⟩ _ x hx y hy
  refine ⟨rfl, ?_⟩
  unfold unmapPage NonDetE.catch at hx hy
  obtain ⟨⟨r, s'⟩, hr, hx2⟩ := bind_mem hx
  obtain ⟨⟨q, t'⟩, hq, hy2⟩ := bind_mem hy
  have ex : x.2 = s' := by cases r <;> exact congrArg Prod.snd hx2
  have ey : y.2 = t' := by cases q <;> exact congrArg Prod.snd hy2
  rw [ex, ey]
  have hk : ∀ o, aag.objAbs o = aag.subject → s.kheap o = t.kheap o := fun o ho =>
    kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned ho))
  have hv : vspaceForAsid asid s = vspaceForAsid asid t :=
    vspaceForAsid_congr (fun ha => (hI.states aag.subject SubjectReads.lrefl).asids asid ha hasid)
  have same : ∀ {a b : Except LookupFailure ObjRef} {s1 t1 : State DetExt},
      (a, s1) ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) s).1 →
      (b, t1) ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) t).1 → b = a ∧ s1 = s ∧ t1 = t := by
    intro a b s1 t1 h1 h2
    have f1 := findVspaceForAsid_eval h1
    have f2 := findVspaceForAsid_eval h2
    have hF : (vspaceForAsid asid t).filter (fun r => match t.kheap r with | some (.archObj (.ext _)) => false | _ => true) =
        (vspaceForAsid asid s).filter (fun r => match s.kheap r with | some (.archObj (.ext _)) => false | _ => true) := by
      rw [← hv]
      cases h : vspaceForAsid asid s with
      | none => rfl
      | some v => simp only [Option.filter, hk v (vspaceForAsid_owned hp h hasid)]
    rw [hF] at f2
    exact ⟨(Prod.mk.inj f2).1.trans (Prod.mk.inj f1).1.symm, (Prod.mk.inj f1).2, (Prod.mk.inj f2).2⟩
  rcases bindE_mem hr with ⟨top, s1, h1, h2⟩ | ⟨e, s1, h1, e1⟩ <;>
    rcases bindE_mem hq with ⟨top', t1, g1, g2⟩ | ⟨e', t1, g1, f1⟩
  rotate_left
  · cases (same h1 g1).1
  · cases (same h1 g1).1
  · obtain ⟨-, a, b⟩ := same h1 g1
    rw [(Prod.mk.inj e1).2, (Prod.mk.inj f1).2, a, b]; exact ⟨hI, hA⟩
  obtain ⟨et, a, b⟩ := same h1 g1
  cases et
  subst a b
  obtain ⟨hvs, hnx⟩ := (findVspaceForAsid_mem h1).2 top rfl
  obtain ⟨⟨lev, slot⟩, s2, h3, h4⟩ := bindE_liftE_mem h2
  obtain ⟨⟨lev', slot'⟩, t2, g3, g4⟩ := bindE_liftE_mem g2
  obtain ⟨hl, es⟩ := getsThe_memV h3
  obtain ⟨hl', et⟩ := getsThe_memV g3
  simp only at es et hl hl'
  subst s2 t2
  obtain ⟨hreach, pl, f, hkp, hpe, ht⟩ := vspaceForAsid_reach hvs
  have hal := hroot _ pl _ top ht hkp hpe hnx
  rw [rootShift_noext hnx] at hreach
  rw [← levelType_max] at hal
  have hw : ptLookupSlot top vptr (ptesOf s1) = ptLookupSlot top vptr (ptesOf t1) := by
    unfold ptLookupSlot ptLookupSlotFromLevel ptWalk
    rw [lookup_bind_eq, lookup_bind_eq, ptWalkN_congr (fun q => aag.objAbs q = aag.subject)
      (fun q sh ko e hk' hpe' ht' hr' hsh hq' => owned_child hp hr' hk' hpe' ht' hsh hq') hk 0 vptr _ _ top maxPtLevel_val hal hreach
      (vspaceForAsid_owned hp hvs hasid)]
    cases ptWalkN maxPtLevel.val maxPtLevel 0 top vptr (ptesOf t1) <;> rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hl.symm.trans (hw.trans hl')))
  exact unmapTail_rr aag l hI hA pgsz asid vptr pptr lev slot (lookupSlot_owned hp hroot hvs hnx hasid hl).1 _ h4 _ g4

/-- **`performPgInvUnmap`** respects `ReadsEquiv`: the slot is readable and a mapped capability's ASID is the subject's. -/
theorem performPgInvUnmap_rr (aag : PASA L) (l : L) (cap : ArchCap) (ctSlot : CslotPtr) :
    ReadsRespects aag l (fun σ : State DetExt => aag.canRead ctSlot.1 ∧ ∀ a v, cap.acapMapData = some (a, v) → UnmapOk aag a σ)
      (performPgInvUnmap cap ctSlot : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  unfold performPgInvUnmap at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨-, rfl⟩ := vsAssert_mem hy1
  obtain ⟨-, rfl⟩ := vsAssert_mem hz1
  have tail : ReadsRespects aag l (fun _ : State DetExt => True)
      (getCap ctSlot >>= fun c => setCap (.archObjectCap (updateMapData c.theArchCap none)) ctSlot : SMonad DetExt Unit) := by
    intro s' t' a b _ _ x hx y hy
    obtain ⟨⟨c, s3⟩, hy3, h3⟩ := bind_mem hx
    obtain ⟨⟨c', t3⟩, hz3, g3⟩ := bind_mem hy
    obtain ⟨rfl, rfl, rfl⟩ := getCap_pair a b hs.1 hy3 hz3
    exact ⟨rfl, setCap_rr aag l a b hs.1 h3 g3⟩
  rcases hm : cap.acapMapData with _ | ⟨asid, va⟩ <;> rw [hm] at h1 g1
  · exact (tail s t hI hA trivial trivial x h1 y g1).2
  · obtain ⟨y2, hy2, h2⟩ := bind_mem h1
    obtain ⟨z2, hz2, g2⟩ := bind_mem g1
    obtain ⟨-, a, b⟩ := unmapPage_rr aag l _ asid va _ s t hI hA (hs.2 _ _ hm) (ht.2 _ _ hm) y2 hy2 z2 hz2
    exact (tail _ _ a b trivial trivial x h2 y g2).2

end

end Fl4ProofsA64.P4
