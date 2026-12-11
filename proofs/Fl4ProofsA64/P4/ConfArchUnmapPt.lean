/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2b-2: the page-table unmap** (l4v `unmap_page_table_reads_respects`).
`ptLookupFromLevelN_rr`: from a table of a set closed under table entries, on states that agree on it, same result, nothing changed.
Premises of `unmapPageTable_rr` (`UnmapOk`): the ASID is the subject's, `PasRefined`, `RootAlignedA`. No [J]/[P]/[W].
`performPtInvUnmap` is not in this file yet.
-/
import Fl4ProofsA64.P4.ConfArchUnmap
import Fl4ProofsA64.P4.AcVsOps2

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- One level of the lookup, as a function of the entry read. -/
theorem ptLookupN_succ_mem {σ : State DetExt} {n : Nat} {level : VmLevel} {ptPtr : ObjRef} {vptr : VSpaceRef} {target : ObjRef}
    {y : Except LookupFailure (Word × VmLevel) × State DetExt}
    (h : y ∈ ((ptLookupFromLevelN (n + 1) level ptPtr vptr target : LFMonad DetExt (Word × VmLevel)) σ).1) :
    (¬ 0 < level ∧ y = (Except.error .invalidRoot, σ)) ∨
    (0 < level ∧ ∃ pte, ptesOf σ (levelType level) (ptSlotOffset level ptPtr vptr) = some pte ∧
      ((pte.isPageTablePTE ≠ true ∧ y = (Except.error .invalidRoot, σ)) ∨
       (pte.isPageTablePTE = true ∧ pptrFromPte pte = target ∧ y = (Except.ok (ptSlotOffset level ptPtr vptr, level), σ)) ∨
       (pte.isPageTablePTE = true ∧ pptrFromPte pte ≠ target ∧
          y ∈ ((ptLookupFromLevelN n (level - 1) (pptrFromPte pte) vptr target : LFMonad DetExt (Word × VmLevel)) σ).1))) := by
  unfold ptLookupFromLevelN at h
  rcases unlessE_bind_mem h with ⟨hc, h1⟩ | ⟨hc, h1⟩
  swap
  · exact Or.inl ⟨hc, h1⟩
  refine Or.inr ⟨hc, ?_⟩
  rcases bindE_mem h1 with ⟨sl, s1, h2, h3⟩ | ⟨e, s1, h2, h3⟩
  swap
  · have h2' : (Except.error e, s1) ∈ ((NonDetE.returnOk (ptSlotOffset level ptPtr vptr) : LFMonad DetExt ObjRef) σ).1 := h2
    exact absurd (Prod.mk.inj (returnOkE_mem h2')).1 (by intro x; cases x)
  have h2' : (Except.ok sl, s1) ∈ ((NonDetE.returnOk (ptSlotOffset level ptPtr vptr) : LFMonad DetExt ObjRef) σ).1 := h2
  have e2 := returnOkE_mem h2'
  obtain ⟨e2a, e2b⟩ := Prod.mk.inj e2
  cases e2a
  have e2b' := e2b.symm
  subst e2b'
  obtain ⟨pte, s2, h4, h5⟩ := bindE_liftE_mem h3
  obtain ⟨hg, hs2⟩ := getsThe_memV h4
  have hs2' := hs2.symm
  subst hs2'
  refine ⟨pte, hg, ?_⟩
  rcases unlessE_bind_mem h5 with ⟨hpt, h6⟩ | ⟨hpt, h6⟩
  swap
  · exact Or.inl ⟨hpt, h6⟩
  refine Or.inr ?_
  have h6' : y ∈ ((NonDetE.returnOk (pptrFromPte pte) >>= fun ptr =>
      if ptr = target then NonDetE.returnOk (ptSlotOffset level ptPtr vptr, level)
      else ptLookupFromLevelN n (level - 1) ptr vptr target : LFMonad DetExt (Word × VmLevel)) σ).1 := h6
  rcases bindE_mem h6' with ⟨ptr, s3, h7, h8⟩ | ⟨e, s3, h7, h8⟩
  swap
  · have h7' : (Except.error e, s3) ∈ ((NonDetE.returnOk (pptrFromPte pte) : LFMonad DetExt ObjRef) σ).1 := h7
    exact absurd (Prod.mk.inj (returnOkE_mem h7')).1 (by intro x; cases x)
  have h7' : (Except.ok ptr, s3) ∈ ((NonDetE.returnOk (pptrFromPte pte) : LFMonad DetExt ObjRef) σ).1 := h7
  have e7 := returnOkE_mem h7'
  obtain ⟨e7a, e7b⟩ := Prod.mk.inj e7
  have e7a' := Except.ok.inj e7a
  subst e7a'
  have e7b' := e7b.symm
  subst e7b'
  by_cases hpe : pptrFromPte pte = target
  · rw [if_pos hpe] at h8
    exact Or.inl ⟨hpt, hpe, returnOkE_mem h8⟩
  · rw [if_neg hpe] at h8
    exact Or.inr ⟨hpt, hpe, h8⟩

/-- **The lookup** from a table of a set closed under table entries, on states that agree on it: same result, nothing changed. -/
theorem ptLookupFromLevelN_rr {s t : State DetExt} (P : ObjRef → Prop)
    (hP : ∀ q sh ko e, s.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach s q sh → pageBits < sh →
      P q → P (pptrFromPte e)) (hk : ∀ q, P q → s.kheap q = t.kheap q) (vptr : VSpaceRef) (target : ObjRef) :
    ∀ (n : Nat) (level : VmLevel) (ptPtr : ObjRef) (y z : Except LookupFailure (Word × VmLevel) × State DetExt),
      y ∈ ((ptLookupFromLevelN n level ptPtr vptr target : LFMonad DetExt (Word × VmLevel)) s).1 →
      z ∈ ((ptLookupFromLevelN n level ptPtr vptr target : LFMonad DetExt (Word × VmLevel)) t).1 →
      level.val ≤ 3 → isAligned ptPtr (ptBits (levelType level)) → VsReach s ptPtr (ptBitsLeft level) → P ptPtr →
      y.1 = z.1 ∧ y.2 = s ∧ z.2 = t := by
  intro n
  induction n with
  | zero =>
    intro level ptPtr y z h k _ _ _ _
    have e : ∀ (σ : State DetExt) (w), w ∈ ((ptLookupFromLevelN 0 level ptPtr vptr target : LFMonad DetExt (Word × VmLevel)) σ).1 →
        w = (Except.error .invalidRoot, σ) := fun σ w hw => by
      unfold ptLookupFromLevelN at hw
      rcases unlessE_bind_mem hw with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact throwE_mem h1
      · exact h1
    rw [e s y h, e t z k]; exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro level ptPtr y z h k hl hal hr hq
    rcases ptLookupN_succ_mem h with ⟨c, h1⟩ | ⟨c, pte, g1, h1⟩ <;>
      rcases ptLookupN_succ_mem k with ⟨c', k1⟩ | ⟨c', pte', g2, k1⟩
    · rw [h1, k1]; exact ⟨rfl, rfl, rfl⟩
    · exact absurd c' c
    · exact absurd c c'
    have ep := ptesOf_congr (s := s) (t := t) (ptT := levelType level) (p := ptSlotOffset level ptPtr vptr)
      (hk _ (by rw [tableBase_ptSlotOffset vptr hal]; exact hq))
    obtain rfl : pte = pte' := Option.some.inj (g1.symm.trans (ep.trans g2))
    rcases h1 with ⟨a, h1⟩ | ⟨a, b, h1⟩ | ⟨a, b, h1⟩ <;> rcases k1 with ⟨a', k1⟩ | ⟨a', b', k1⟩ | ⟨a', b', k1⟩
    · rw [h1, k1]; exact ⟨rfl, rfl, rfl⟩
    · exact absurd a' a
    · exact absurd a' a
    · exact absurd a a'
    · rw [h1, k1]; exact ⟨rfl, rfl, rfl⟩
    · exact absurd b b'
    · exact absurd a a'
    · exact absurd b' b
    obtain ⟨hl', hal', hch, hPc⟩ := walk_step hl (lt_val_of_lt c) g1 a hal hr P hP hq
    exact ih (level - 1) _ y z h1 k1 hl' hal' hch hPc

/-- The two runs of `findVspaceForAsid` of the subject's ASID return the same and change nothing. -/
theorem findVspaceForAsid_pair (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {asid : Asid} (hasid : aag.asidAbs asid = aag.subject) (hp : PasRefined aag s)
    {a b : Except LookupFailure ObjRef} {s1 t1 : State DetExt}
    (h1 : (a, s1) ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) s).1)
    (h2 : (b, t1) ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) t).1) : b = a ∧ s1 = s ∧ t1 = t := by
  have hk : ∀ o, aag.objAbs o = aag.subject → s.kheap o = t.kheap o := fun o ho =>
    kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned ho))
  have hv : vspaceForAsid asid s = vspaceForAsid asid t :=
    vspaceForAsid_congr (fun ha => (hI.states aag.subject SubjectReads.lrefl).asids asid ha hasid)
  have f1 := findVspaceForAsid_eval h1
  have f2 := findVspaceForAsid_eval h2
  rw [← hv] at f2
  cases h : vspaceForAsid asid s with
  | none => rw [h] at f1 f2; exact ⟨(Prod.mk.inj f2).1.trans (Prod.mk.inj f1).1.symm, (Prod.mk.inj f1).2, (Prod.mk.inj f2).2⟩
  | some v =>
    rw [h] at f1 f2
    simp only [Option.filter, ← hk v (vspaceForAsid_owned hp h hasid)] at f1 f2
    exact ⟨(Prod.mk.inj f2).1.trans (Prod.mk.inj f1).1.symm, (Prod.mk.inj f1).2, (Prod.mk.inj f2).2⟩

/-- The three writes after the lookup, into a readable table. -/
theorem unmapPtTail_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (asid : Asid) (slot : ObjRef) (lev : VmLevel) (htb : aag.canRead (tableBase (levelType lev) slot))
    {y z : Except LookupFailure Unit × State DetExt}
    (h : y ∈ ((do
      NonDetE.liftE (storePte (levelType lev) slot .invalidPTE)
      NonDetE.liftE (doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot)))
      NonDetE.liftE (invalidateTlbByAsid asid) : LFMonad DetExt Unit) s).1)
    (k : z ∈ ((do
      NonDetE.liftE (storePte (levelType lev) slot .invalidPTE)
      NonDetE.liftE (doMachineOp (cleanByVA_PoU slot (addrFromPPtr slot)))
      NonDetE.liftE (invalidateTlbByAsid asid) : LFMonad DetExt Unit) t).1) :
    ReadsEquiv aag y.2 z.2 ∧ AffectsEquiv aag l y.2 z.2 := by
  obtain ⟨_, s4, h9, h10⟩ := bindE_liftE_mem h
  obtain ⟨_, t4, g9, g10⟩ := bindE_liftE_mem k
  obtain ⟨a1, b1⟩ := storePte_rr' aag l hI hA _ _ _ htb h9 g9
  obtain ⟨_, s5, h11, h12⟩ := bindE_liftE_mem h10
  obtain ⟨_, t5, g11, g12⟩ := bindE_liftE_mem g10
  obtain ⟨a2, b2⟩ := cleanByVA_PoU_rr aag l a1 b1 _ _ h11 g11
  obtain ⟨_, s6, h13, h14⟩ := liftE_mem h12
  obtain ⟨_, t6, g13, g14⟩ := liftE_mem g12
  rw [(Prod.mk.inj h14).2, (Prod.mk.inj g14).2]
  exact invalidateTlbByAsid_rr aag l a2 b2 _ h13 g13

/-- **`unmapPageTable`** respects `ReadsEquiv` for the subject's ASID. -/
theorem unmapPageTable_rr (aag : PASA L) (l : L) (asid : Asid) (vaddr : VSpaceRef) (pt : ObjRef) :
    ReadsRespects aag l (UnmapOk aag asid) (unmapPageTable asid vaddr pt : SMonad DetExt Unit) := by
  intro s t hI hA ⟨hasid, hp, hroot⟩ _ x hx y hy
  refine ⟨rfl, ?_⟩
  unfold unmapPageTable NonDetE.catch at hx hy
  obtain ⟨⟨r, s'⟩, hr, hx2⟩ := bind_mem hx
  obtain ⟨⟨q, t'⟩, hq, hy2⟩ := bind_mem hy
  have ex : x.2 = s' := by cases r <;> exact congrArg Prod.snd hx2
  have ey : y.2 = t' := by cases q <;> exact congrArg Prod.snd hy2
  rw [ex, ey]
  have hk : ∀ o, aag.objAbs o = aag.subject → s.kheap o = t.kheap o := fun o ho =>
    kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned ho))
  rcases bindE_mem hr with ⟨top, s1, h1, h2⟩ | ⟨e, s1, h1, e1⟩ <;>
    rcases bindE_mem hq with ⟨top', t1, g1, g2⟩ | ⟨e', t1, g1, f1⟩
  rotate_left
  · cases (findVspaceForAsid_pair aag l hI hA hasid hp h1 g1).1
  · cases (findVspaceForAsid_pair aag l hI hA hasid hp h1 g1).1
  · obtain ⟨-, a, b⟩ := findVspaceForAsid_pair aag l hI hA hasid hp h1 g1
    rw [(Prod.mk.inj e1).2, (Prod.mk.inj f1).2, a, b]; exact ⟨hI, hA⟩
  obtain ⟨et, a, b⟩ := findVspaceForAsid_pair aag l hI hA hasid hp h1 g1
  cases et
  subst a b
  obtain ⟨hvs, hnx⟩ := (findVspaceForAsid_mem h1).2 top rfl
  obtain ⟨hreach, pl, f, hkp, hpe, ht⟩ := vspaceForAsid_reach hvs
  have hal := hroot _ pl _ top ht hkp hpe hnx
  rw [rootShift_noext hnx] at hreach
  rw [← levelType_max] at hal
  have hP : ∀ q sh ko e, s1.kheap q = some ko → PteIn ko e → e.isPageTablePTE = true → VsReach s1 q sh → pageBits < sh →
      aag.objAbs q = aag.subject → aag.objAbs (pptrFromPte e) = aag.subject :=
    fun q sh ko e hk' hpe' ht' hr' hsh hq' => owned_child hp hr' hk' hpe' ht' hsh hq'
  have hown := vspaceForAsid_owned hp hvs hasid
  have same2 : ∀ (u v : Except LookupFailure (Word × VmLevel) × State DetExt),
      u ∈ ((ptLookupFromLevel maxPtLevel top vaddr pt : LFMonad DetExt (Word × VmLevel)) s1).1 →
      v ∈ ((ptLookupFromLevel maxPtLevel top vaddr pt : LFMonad DetExt (Word × VmLevel)) t1).1 → u.1 = v.1 ∧ u.2 = s1 ∧ v.2 = t1 :=
    fun u v hu hv' => ptLookupFromLevelN_rr _ hP hk vaddr pt _ _ top u v hu hv' maxPtLevel_val hal hreach hown
  rcases bindE_mem h2 with ⟨⟨slot, lev⟩, s2, h3, h4⟩ | ⟨e, s2, h3, e3⟩ <;>
    rcases bindE_mem g2 with ⟨⟨slot', lev'⟩, t2, g3, g4⟩ | ⟨e', t2, g3, f3⟩
  rotate_left
  · cases (same2 _ _ h3 g3).1
  · cases (same2 _ _ h3 g3).1
  · obtain ⟨-, a, b⟩ := same2 _ _ h3 g3
    simp only at a b
    rw [(Prod.mk.inj e3).2, (Prod.mk.inj f3).2, a, b]; exact ⟨hI, hA⟩
  obtain ⟨ee, a, b⟩ := same2 _ _ h3 g3
  simp only at ee a b
  cases ee
  subst s2 t2
  obtain ⟨-, hres⟩ := ptLookupFromLevelN_reach (σ := s1) _ hP _ _ _ _ _ _ h3 maxPtLevel_val hal hreach hown
  obtain ⟨q', hslot, -, hal2, -, hq'⟩ := hres slot lev rfl
  have htb : aag.canRead (tableBase (levelType lev) slot) := by
    rw [hslot, tableBase_ptSlotOffset vaddr hal2]; exact canRead_of_owned hq'
  exact unmapPtTail_rr aag l hI hA asid slot lev htb h4 g4

end

end Fl4ProofsA64.P4
