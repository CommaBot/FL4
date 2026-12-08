/-
P4 (DESIGN.md §9), S4a, x86: **the four unmap operations of the arch finaliser keep `Integrity` and `PasRefined`** (l4v `unmap_pdpt_pas_refined`,
`unmap_pd_…`, `unmap_page_table_pas_refined`, `unmap_page_pas_refined`): `unmapPdpt`, `unmapPd`, `unmapPageTable`, `unmapPage`.

Each walks the subject's VSpace (`AcVsWalk`), flushes through the machine, and clears one entry of a table the subject owns (`storeStep`).
Premises (state-wise, from `K` at the use site): `VsAligned σ`, `RootAlignedA σ`, the ASID's label is the subject (`hasid`), the unmapped
user address is below the kernel window (`UserPml4`), and `[H] VsMachP`.
-/
import Fl4Proofs.P4.AcVsWalk

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

/-- **What `K` reads is kept**: the endpoint / notification / Reply objects, each TCB's state and bound notification, the queue-naming caps and
the ASID roots' alignment (`ObjKeep`, `CapKeep`; `FinK.keep`). -/
def KS (σ σ' : State Z) : Prop := ObjKeep σ σ' ∧ CapKeep σ σ'

theorem ObjKeep.trans {σ σ' σ'' : State Z} (h1 : ObjKeep σ σ') (h2 : ObjKeep σ' σ'') : ObjKeep σ σ'' where
  ep p y := (h2.ep p y).trans (h1.ep p y)
  ntfn p y := (h2.ntfn p y).trans (h1.ntfn p y)
  reply p y := (h2.reply p y).trans (h1.reply p y)
  tcb t x hx := by
    obtain ⟨x1, hx1, a1, b1⟩ := h1.tcb t x hx
    obtain ⟨x2, hx2, a2, b2⟩ := h2.tcb t x1 hx1
    exact ⟨x2, hx2, a2.trans a1, b2.trans b1⟩
  ra h := h2.ra (h1.ra h)

theorem KS.refl (σ : State Z) : KS σ σ := ⟨ObjKeep.of_kheap rfl rfl, CapKeep.of_kheap rfl⟩

theorem KS.trans {σ σ' σ'' : State Z} (h1 : KS σ σ') (h2 : KS σ' σ'') : KS σ σ'' :=
  ⟨h1.1.trans h2.1, fun c hn hv => h1.2 c hn (h2.2 c hn hv)⟩

theorem KS.of_heapSame {σ σ' : State Z} (h : HeapSame σ σ') : KS σ σ' := ⟨ObjKeep.of_kheap h.1 h.2, CapKeep.of_kheap h.1⟩

/-- **A VSpace object replaced by a smaller one keeps `K`'s view.** -/
theorem KS.of_vsUpd {σ : State Z} {b : ObjRef} {ko ko' : KernelObject} (hold : σ.kheap b = some ko) (hsh : VsObjShrink ko ko') :
    KS σ (updHeap σ b ko') := by
  have hn : ∀ o, IsVsObj o → (∀ y, o ≠ .endpoint y) ∧ (∀ y, o ≠ .notification y) ∧ (∀ y, o ≠ .reply y) ∧
      (∀ y, o ≠ .tcb y) ∧ (∀ r cs, o ≠ .cnode r cs) := fun o ho => by
    cases o <;> simp_all [IsVsObj]
  have h1 := hn ko hsh.vs.1
  have h2 := hn ko' hsh.vs.2
  have hne : ∀ x, x ≠ b → (updHeap σ b ko').kheap x = σ.kheap x := fun x hx => by simp [updHeap, Function.update_of_ne hx]
  have hb : (updHeap σ b ko').kheap b = some ko' := by simp [updHeap]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p y
    by_cases hp : p = b
    · subst hp; rw [hb, hold]; exact ⟨fun h => absurd (Option.some.inj h) (h2.1 y), fun h => absurd (Option.some.inj h) (h1.1 y)⟩
    · rw [hne p hp]
  · intro p y
    by_cases hp : p = b
    · subst hp; rw [hb, hold]; exact ⟨fun h => absurd (Option.some.inj h) (h2.2.1 y), fun h => absurd (Option.some.inj h) (h1.2.1 y)⟩
    · rw [hne p hp]
  · intro p y
    by_cases hp : p = b
    · subst hp; rw [hb, hold]; exact ⟨fun h => absurd (Option.some.inj h) (h2.2.2.1 y), fun h => absurd (Option.some.inj h) (h1.2.2.1 y)⟩
    · rw [hne p hp]
  · intro t x hx
    have hp : t ≠ b := by rintro rfl; rw [hold] at hx; exact h1.2.2.2.1 x (Option.some.inj hx)
    exact ⟨x, by rw [hne t hp]; exact hx, rfl, rfl⟩
  · intro hra hi pl ko0 r htab hk hpe
    by_cases hp : pl = b
    · subst hp
      rw [hb] at hk
      cases Option.some.inj hk
      exact hra hi pl ko r htab hold (hsh.poolEnt r hpe)
    · rw [hne pl hp] at hk
      exact hra hi pl ko0 r htab hk hpe
  · rintro c - ⟨sl, hh, hc⟩
    have hp : sl.1 ≠ b := by
      rintro e
      unfold HolderOkA at hh
      rw [e, hb] at hh
      rcases hh with ⟨t, ht⟩ | ⟨r, cs, ht, -⟩
      · exact h2.2.2.2.1 t (Option.some.inj ht)
      · exact h2.2.2.2.2 r cs (Option.some.inj ht)
    exact ⟨sl, by unfold HolderOkA at hh ⊢; rwa [hne _ hp] at hh, by unfold capsOfState at hc ⊢; rwa [hne _ hp] at hc⟩

/-- The outcome of a step: `Integrity` from `σ`, `PasRefined` after, and `K`'s view kept. -/
structure PIVS (aag : PASX L) (σ σ' : State Z) : Prop where
  int : Integrity aag σ σ'
  pas : PasRefined aag σ'
  ks : KS σ σ'

theorem PIVS.refl {σ : State Z} (hp : PasRefined aag σ) : PIVS aag σ σ := ⟨Integrity.refl aag σ, hp, KS.refl σ⟩

theorem PIVS.then {σ s1 s2 : State Z} (h1 : PIVS aag σ s1) (h2 : PIVS aag s1 s2) : PIVS aag σ s2 :=
  ⟨Integrity.trans h1.1 h2.1, h2.2, h1.3.trans h2.3⟩

theorem PIVS.ofIP {σ σ' : State Z} (h : Integrity aag σ σ' ∧ PasRefined aag σ') (k : HeapSame σ σ') : PIVS aag σ σ' :=
  ⟨h.1, h.2, KS.of_heapSame k⟩

/-- Replacing a VSpace object of the subject by a shrunk one. -/
theorem storeStep {σ σ' : State Z} (hp : PasRefined aag σ) {b : ObjRef} {ko ko' : KernelObject}
    (hold : σ.kheap b = some ko) (hown : aag.objAbs b = aag.subject) (hsh : VsObjShrink ko ko')
    (he : σ' = updHeap σ b ko') : PIVS aag σ σ' := by
  subst he
  exact ⟨Integrity.of_ownedUpd σ b ko' hown, hp.of_vsObjShrink hold rfl rfl rfl rfl hsh, KS.of_vsUpd hold hsh⟩

theorem catch_ret_mem {ε : Type} {m : NonDetE (State Z) ε Unit} {σ : State Z} {x : Unit × State Z}
    (h : x ∈ (NonDetE.catch m (fun _ => (return () : SMonad Z Unit)) σ).1) :
    ∃ r s1, (r, s1) ∈ (m σ).1 ∧ x.2 = s1 := by
  unfold NonDetE.catch at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := bind_mem h
  refine ⟨r, s1, h1, ?_⟩
  cases r with
  | ok a => rw [pure_mem h2]
  | error e => rw [pure_mem h2]

theorem flushAll_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {v : ObjRef} {a : Asid} {x : Unit × State Z}
    (hx : x ∈ ((flushAll v a : SMonad Z Unit) σ).1) : HeapSame σ x.2 ∧ PIVS aag σ x.2 :=
  ⟨hwAsidInvalidate_kh a v σ x hx, PIVS.ofIP (hwAsidInvalidate_piv a v σ hp x hx) (hwAsidInvalidate_kh a v σ x hx)⟩

theorem storePml4e_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pml4Bits) = b)
    {f : BitVec 9 → PML4E} (hk : s.kheap b = some (.archObj (.pageMapL4 f))) (hown : aag.objAbs b = aag.subject)
    {x : Unit × State Z} (hx : x ∈ ((storePml4e slot .invalidPML4E : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', e⟩ := storePml4e_mem hx
  rw [hb] at hk' e
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [e]
  exact storeStep hp hk hown (pageMapL4_clear_shrink f _) rfl

theorem storePdpte_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pdptBits) = b)
    {f : BitVec 9 → PDPTE} (hk : s.kheap b = some (.archObj (.pdPointerTable f))) (hown : aag.objAbs b = aag.subject)
    {x : Unit × State Z} (hx : x ∈ ((storePdpte slot .invalidPDPTE : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', e⟩ := storePdpte_mem hx
  rw [hb] at hk' e
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [e]
  exact storeStep hp hk hown (pdPointerTable_clear_shrink f _) rfl

theorem storePde_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask pdBits) = b)
    {f : BitVec 9 → PDE} (hk : s.kheap b = some (.archObj (.pageDirectory f))) (hown : aag.objAbs b = aag.subject)
    {x : Unit × State Z} (hx : x ∈ ((storePde slot .invalidPDE : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', e⟩ := storePde_mem hx
  rw [hb] at hk' e
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [e]
  exact storeStep hp hk hown (pageDirectory_clear_shrink f _) rfl

theorem storePte_step {s : State Z} (hp : PasRefined aag s) {slot b : ObjRef} (hb : slot &&& ~~~(mask ptBits) = b)
    {f : BitVec 9 → PTE} (hk : s.kheap b = some (.archObj (.pageTable f))) (hown : aag.objAbs b = aag.subject)
    {x : Unit × State Z} (hx : x ∈ ((storePte slot .invalidPTE : SMonad Z Unit) s).1) : PIVS aag s x.2 := by
  obtain ⟨t, hk', e⟩ := storePte_mem hx
  rw [hb] at hk' e
  obtain rfl : f = t := by simpa using hk.symm.trans hk'
  rw [e]
  exact storeStep hp hk hown (pageTable_clear_shrink f _) rfl

theorem single_mkp [VsMachP] (v a : Word) : MKp (invalidateTranslationSingleASID v a) := by
  unfold invalidateTranslationSingleASID; exact MKp.machineOpLift _ (VsMachP.single _ _)

theorem psc_mkp [VsMachP] (v a : Word) : MKp (invalidateLocalPageStructureCacheASID v a) := by
  unfold invalidateLocalPageStructureCacheASID; exact MKp.machineOpLift _ (VsMachP.psc _ _)

theorem psc_step [VsMachP] {s : State Z} (hp : PasRefined aag s) {v : ObjRef} {a : Asid} {x : Unit × State Z}
    (hx : x ∈ ((invalidatePageStructureCacheAsid v a : SMonad Z Unit) s).1) : PIVS aag s x.2 :=
  PIVS.ofIP (PIV.doMachineOp (psc_mkp _ _) s hp x hx) (KH.doMachineOp _ s x hx)

theorem mapMx_step {α : Type} {f : α → SMonad Z Unit}
    (h : ∀ a s, PasRefined aag s → ∀ x ∈ (f a s).1, HeapSame s x.2 ∧ PIVS aag s x.2) :
    ∀ (l : List α) (s : State Z), PasRefined aag s → ∀ x ∈ ((NonDet.mapMx f l : SMonad Z Unit) s).1,
      HeapSame s x.2 ∧ PIVS aag s x.2
  | [], s, hs, x, hx => by
    unfold NonDet.mapMx at hx
    rw [pure_mem hx]
    exact ⟨HeapSame.refl _, PIVS.refl hs⟩
  | a :: l, s, hs, x, hx => by
    unfold NonDet.mapMx at hx
    obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hx
    obtain ⟨k1, p1⟩ := h a s hs _ h1
    obtain ⟨k2, p2⟩ := mapMx_step h l s1 p1.2 x h2
    exact ⟨k1.trans k2, p1.then p2⟩

theorem flushTable_step [VsMachP] {σ : State Z} (hp : PasRefined aag σ) {v : ObjRef} {vaddr : VSpaceRef} {pt : ObjRef} {a : Asid}
    {x : Unit × State Z} (hx : x ∈ ((flushTable v vaddr pt a : SMonad Z Unit) σ).1) :
    HeapSame σ x.2 ∧ PIVS aag σ x.2 := by
  unfold flushTable at hx
  obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem hx
  have hs1 : s1 = σ := (Prod.mk.inj h1.2).2
  rw [hs1] at h2
  obtain ⟨⟨pt', s2⟩, h3, h4⟩ := bind_mem h2
  have hs2 : s2 = σ := (getPt_mem h3).2
  rw [hs2] at h4
  unfold NonDet.forMx at h4
  generalize (uptoEnum (0 : BitVec 9) (-1)) = lst at h4
  refine mapMx_step (f := fun index => (do
      let pte ← (pure (pt' index) : SMonad Z _)
      match pte with
      | .invalidPTE => return ()
      | _ => doMachineOp (invalidateTranslationSingleASID (vaddr + (ucast 64 index <<< pageBits)) (ucast 64 a))))
    (fun idx s hs x hx => ?_) _ σ hp x h4
  obtain ⟨y, hy, h5⟩ := bind_mem hx
  have ey := pure_mem hy
  subst ey
  generalize pt' idx = pte at h5
  cases pte with
  | invalidPTE => dsimp only at h5; rw [pure_mem h5]; exact ⟨HeapSame.refl _, PIVS.refl hs⟩
  | _ => dsimp only at h5; exact ⟨KH.doMachineOp _ _ x h5, PIVS.ofIP (PIV.doMachineOp (single_mkp _ _) _ hs x h5) (KH.doMachineOp _ _ x h5)⟩

theorem unmapPdpt_piv [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hra : RootAlignedA σ)
    {asid : Asid} (hasid : aag.asidAbs asid = aag.subject) {vaddr : VSpaceRef} {pdpt : ObjRef}
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) {x : Unit × State Z}
    (hx : x ∈ ((unmapPdpt asid vaddr pdpt : SMonad Z Unit) σ).1) : PIVS aag σ x.2 := by
  unfold unmapPdpt at hx
  obtain ⟨r, s1, h1, hs1⟩ := catch_ret_mem hx
  rw [hs1]
  rcases bindE_mem h1 with ⟨v, s2, h2, h3⟩ | ⟨e, s2, h2, hy2⟩
  · obtain ⟨hs2, hw⟩ := findVspaceForAsid_walk hp hra hasid h2
    have hs2' : s2 = σ := hs2
    have hwv := hw v rfl
    rw [hs2'] at h3
    have h4 := returnOk_bind_mem h3
    rcases bindE_mem h4 with ⟨pe, s3, h5, h6⟩ | ⟨e, s3, h5, hy3⟩
    · obtain ⟨pe', s4, hg, e4⟩ := liftE_mem h5
      have hi : (getPml4Index vaddr).toNat < 512 := idx_lt vaddr _
      obtain ⟨hs4, f, hk, hpe⟩ := getPml4e_at (v := v) (i := getPml4Index vaddr) hwv.al hi hg
      have hs3 : s3 = σ := (Prod.mk.inj e4).2.trans hs4
      have hpe' : pe = f (ucast 9 (getPml4Index vaddr)) := (Except.ok.inj (Prod.mk.inj e4).1).trans hpe
      rw [hs3] at h6
      cases pe with
      | pdPointerTablePML4E pt' at' r' =>
        dsimp only at h6
        by_cases hc : pt' = addrFromPPtr pdpt
        · rw [if_pos hc] at h6
          rcases bindE_mem h6 with ⟨u, s5, h7, h8⟩ | ⟨e, s5, h7, hy5⟩
          · have hs5 : s5 = σ := (Prod.mk.inj (returnOkE_mem h7)).2
            rw [hs5] at h8
            obtain ⟨a, s6, h9, e9⟩ := liftE_mem h8
            rw [(Prod.mk.inj e9).2]
            obtain ⟨⟨u2, sf⟩, hfl, hst⟩ := bind_mem h9
            obtain ⟨hh, hpf⟩ := flushAll_step hp hfl
            have hkb : sf.kheap v = some (.archObj (.pageMapL4 f)) := by rw [hh.1]; exact hk
            have hbase := slot_base (b := pml4Bits) rfl hwv.al hi
            exact hpf.then (storePml4e_step hpf.2 hbase hkb hwv.own hst)
          · exact absurd (returnOkE_mem h7) (by intro e; cases e)
        · rw [if_neg hc] at h6
          rcases bindE_mem h6 with ⟨u, s5, h7, h8⟩ | ⟨e, s5, h7, hy5⟩
          · exact absurd (throwE_mem h7) (by intro e; cases e)
          · rw [(Prod.mk.inj hy5).2, (Prod.mk.inj (throwE_mem h7)).2]; exact PIVS.refl hp
      | invalidPML4E =>
        dsimp only at h6
        rcases bindE_mem h6 with ⟨u, s5, h7, h8⟩ | ⟨e, s5, h7, hy5⟩
        · exact absurd (throwE_mem h7) (by intro e; cases e)
        · rw [(Prod.mk.inj hy5).2, (Prod.mk.inj (throwE_mem h7)).2]; exact PIVS.refl hp
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h5
      cases e'
  · have hs : s2 = σ := (findVspaceForAsid_walk hp hra hasid h2).1
    rw [(Prod.mk.inj hy2).2, hs]; exact PIVS.refl hp

theorem unmapPd_piv [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {asid : Asid} (hasid : aag.asidAbs asid = aag.subject) {vaddr : VSpaceRef} {pd : ObjRef}
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) {x : Unit × State Z}
    (hx : x ∈ ((unmapPd asid vaddr pd : SMonad Z Unit) σ).1) : PIVS aag σ x.2 := by
  unfold unmapPd at hx
  obtain ⟨r, s1, h1, hs1⟩ := catch_ret_mem hx
  rw [hs1]
  rcases bindE_mem h1 with ⟨v, s2, h2, h3⟩ | ⟨e, s2, h2, hy2⟩
  · obtain ⟨hs2, hw⟩ := findVspaceForAsid_walk hp hra hasid h2
    have hs2' : s2 = σ := hs2
    have hwv := hw v rfl
    rw [hs2'] at h3
    rcases bindE_mem h3 with ⟨slot, s3, h4, h5⟩ | ⟨e, s3, h4, hy3⟩
    · obtain ⟨hs3, hws⟩ := lookupPdptSlot_walk hp hal hwv hu h4
      have hs3' : s3 = σ := hs3
      obtain ⟨t, ht, hwt⟩ := hws slot rfl
      subst ht
      rw [hs3'] at h5
      rcases bindE_mem h5 with ⟨pe, s4, h6, h7⟩ | ⟨e, s4, h6, hy4⟩
      · obtain ⟨pe', s5, hg, e5⟩ := liftE_mem h6
        have hi : (getPdptIndex vaddr).toNat < 512 := idx_lt vaddr _
        obtain ⟨hs5, f, hk, hpe⟩ := getPdpte_at (v := t) (i := getPdptIndex vaddr) hwt.al hi hg
        have hs4 : s4 = σ := (Prod.mk.inj e5).2.trans hs5
        rw [hs4] at h7
        cases pe with
        | pageDirectoryPDPTE tab at' r' =>
          dsimp only at h7
          by_cases hc : tab = addrFromPPtr pd
          · rw [if_pos hc] at h7
            rcases bindE_mem h7 with ⟨u, s6, h8, h9⟩ | ⟨e, s6, h8, hy6⟩
            · have hs6 : s6 = σ := (Prod.mk.inj (returnOkE_mem h8)).2
              rw [hs6] at h9
              obtain ⟨a, s7, h10, e10⟩ := liftE_mem h9
              rw [(Prod.mk.inj e10).2]
              obtain ⟨⟨u1, sf⟩, hfl, h11⟩ := bind_mem h10
              obtain ⟨hh, hpf⟩ := flushAll_step hp hfl
              obtain ⟨⟨u2, s8⟩, hst, h12⟩ := bind_mem h11
              have hkb : sf.kheap t = some (.archObj (.pdPointerTable f)) := by rw [hh.1]; exact hk
              have hbase := slot_base (b := pdptBits) rfl hwt.al hi
              have hps := hpf.then (storePdpte_step hpf.2 hbase hkb hwt.own hst)
              exact hps.then (psc_step hps.2 h12)
            · exact absurd (returnOkE_mem h8) (by intro e; cases e)
          · rw [if_neg hc] at h7
            rcases bindE_mem h7 with ⟨u, s6, h8, h9⟩ | ⟨e, s6, h8, hy6⟩
            · exact absurd (throwE_mem h8) (by intro e; cases e)
            · rw [(Prod.mk.inj hy6).2, (Prod.mk.inj (throwE_mem h8)).2]; exact PIVS.refl hp
        | _ =>
          dsimp only at h7
          rcases bindE_mem h7 with ⟨u, s6, h8, h9⟩ | ⟨e, s6, h8, hy6⟩
          · exact absurd (throwE_mem h8) (by intro e; cases e)
          · rw [(Prod.mk.inj hy6).2, (Prod.mk.inj (throwE_mem h8)).2]; exact PIVS.refl hp
      · obtain ⟨a, s', -, e'⟩ := liftE_mem h6
        cases e'
    · have hs : s3 = σ := (lookupPdptSlot_walk hp hal hwv hu h4).1
      rw [(Prod.mk.inj hy3).2, hs]; exact PIVS.refl hp
  · have hs : s2 = σ := (findVspaceForAsid_walk hp hra hasid h2).1
    rw [(Prod.mk.inj hy2).2, hs]; exact PIVS.refl hp

theorem unmapPageTable_piv [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {asid : Asid} (hasid : aag.asidAbs asid = aag.subject) {vaddr : VSpaceRef} {pt : ObjRef}
    (hu : UserPml4 (ucast 9 (getPml4Index vaddr))) {x : Unit × State Z}
    (hx : x ∈ ((unmapPageTable asid vaddr pt : SMonad Z Unit) σ).1) : PIVS aag σ x.2 := by
  unfold unmapPageTable at hx
  obtain ⟨r, s1, h1, hs1⟩ := catch_ret_mem hx
  rw [hs1]
  rcases bindE_mem h1 with ⟨v, s2, h2, h3⟩ | ⟨e, s2, h2, hy2⟩
  · obtain ⟨hs2, hw⟩ := findVspaceForAsid_walk hp hra hasid h2
    have hs2' : s2 = σ := hs2
    have hwv := hw v rfl
    rw [hs2'] at h3
    rcases bindE_mem h3 with ⟨slot, s3, h4, h5⟩ | ⟨e, s3, h4, hy3⟩
    · obtain ⟨hs3, hws⟩ := lookupPdSlot_walk hp hal hwv hu h4
      have hs3' : s3 = σ := hs3
      obtain ⟨t, ht, hwt⟩ := hws slot rfl
      subst ht
      rw [hs3'] at h5
      rcases bindE_mem h5 with ⟨pe, s4, h6, h7⟩ | ⟨e, s4, h6, hy4⟩
      · obtain ⟨pe', s5, hg, e5⟩ := liftE_mem h6
        have hi : (getPdIndex vaddr).toNat < 512 := idx_lt vaddr _
        obtain ⟨hs5, f, hk, hpe⟩ := getPde_at (v := t) (i := getPdIndex vaddr) hwt.al hi hg
        have hs4 : s4 = σ := (Prod.mk.inj e5).2.trans hs5
        rw [hs4] at h7
        cases pe with
        | pageTablePDE tab at' r' =>
          dsimp only at h7
          by_cases hc : addrFromPPtr pt = tab
          · rw [if_pos hc] at h7
            rcases bindE_mem h7 with ⟨u, s6, h8, h9⟩ | ⟨e, s6, h8, hy6⟩
            · have hs6 : s6 = σ := (Prod.mk.inj (returnOkE_mem h8)).2
              rw [hs6] at h9
              obtain ⟨a, s7, h10, e10⟩ := liftE_mem h9
              rw [(Prod.mk.inj e10).2]
              obtain ⟨⟨u1, sf⟩, hfl, h11⟩ := bind_mem h10
              obtain ⟨hh, hpf⟩ := flushTable_step hp hfl
              obtain ⟨⟨u2, s8⟩, hst, h12⟩ := bind_mem h11
              have hkb : sf.kheap t = some (.archObj (.pageDirectory f)) := by rw [hh.1]; exact hk
              have hbase := slot_base (b := pdBits) rfl hwt.al hi
              have hps := hpf.then (storePde_step hpf.2 hbase hkb hwt.own hst)
              exact hps.then (psc_step hps.2 h12)
            · exact absurd (returnOkE_mem h8) (by intro e; cases e)
          · rw [if_neg hc] at h7
            rcases bindE_mem h7 with ⟨u, s6, h8, h9⟩ | ⟨e, s6, h8, hy6⟩
            · exact absurd (throwE_mem h8) (by intro e; cases e)
            · rw [(Prod.mk.inj hy6).2, (Prod.mk.inj (throwE_mem h8)).2]; exact PIVS.refl hp
        | _ =>
          dsimp only at h7
          rcases bindE_mem h7 with ⟨u, s6, h8, h9⟩ | ⟨e, s6, h8, hy6⟩
          · exact absurd (throwE_mem h8) (by intro e; cases e)
          · rw [(Prod.mk.inj hy6).2, (Prod.mk.inj (throwE_mem h8)).2]; exact PIVS.refl hp
      · obtain ⟨a, s', -, e'⟩ := liftE_mem h6
        cases e'
    · have hs : s3 = σ := (lookupPdSlot_walk hp hal hwv hu h4).1
      rw [(Prod.mk.inj hy3).2, hs]; exact PIVS.refl hp
  · have hs : s2 = σ := (findVspaceForAsid_walk hp hra hasid h2).1
    rw [(Prod.mk.inj hy2).2, hs]; exact PIVS.refl hp

theorem unlessE_state {ε : Type} {c : Prop} {i : Decidable c} {e : ε} {σ : State Z} {y : Except ε Unit × State Z}
    (h : y ∈ ((@NonDetE.unlessE (State Z) ε c i (NonDetE.throwError e)) σ).1) : y.2 = σ := by
  unfold NonDetE.unlessE at h
  by_cases hc : c
  · rw [if_pos hc] at h; exact (Prod.mk.inj (returnOkE_mem h)).2
  · rw [if_neg hc] at h; exact (Prod.mk.inj (throwE_mem h)).2

/-- **The shared shape of an `unmapPage` arm**: look up a slot, read the entry, check it maps the frame, clear the slot. -/
theorem unmapArm_gen {σ : State Z} {E : Type} {Q : ObjRef → Prop}
    {lk : NonDetE (State Z) LookupFailure ObjRef} {get : ObjRef → SMonad Z E} {store : ObjRef → SMonad Z Unit}
    {c : E → Prop} {inst : ∀ e, Decidable (c e)} {fin : NonDetE (State Z) LookupFailure Unit}
    (hfin : ∀ s, PIVS aag σ s → ∀ y ∈ (fin s).1, PIVS aag σ y.2)
    (hlk : ∀ y ∈ (lk σ).1, y.2 = σ ∧ ∀ slot, y.1 = .ok slot → Q slot)
    (hget : ∀ slot, Q slot → ∀ y ∈ (get slot σ).1, y.2 = σ)
    (hst : ∀ slot, Q slot → ∀ x ∈ (store slot σ).1, PIVS aag σ x.2)
    {y : Except LookupFailure Unit × State Z}
    (h : y ∈ ((do
      let slot ← lk
      let e ← NonDetE.liftE (get slot)
      @NonDetE.unlessE (State Z) LookupFailure (c e) (inst e) (NonDetE.throwError .invalidRoot)
      NonDetE.liftE (store slot)
      fin : NonDetE (State Z) LookupFailure Unit) σ).1) (hp : PasRefined aag σ) :
    PIVS aag σ y.2 := by
  rcases bindE_mem h with ⟨slot, s1, h1, h2⟩ | ⟨e, s1, h1, hy⟩
  · obtain ⟨hs1, hq⟩ := hlk _ h1
    have hs1' : s1 = σ := hs1
    have hQ := hq slot rfl
    rw [hs1'] at h2
    rcases bindE_mem h2 with ⟨pe, s2, h3, h4⟩ | ⟨e, s2, h3, hy⟩
    · obtain ⟨pe', s3, hg, e3⟩ := liftE_mem h3
      have hs2 : s2 = σ := (Prod.mk.inj e3).2.trans (hget slot hQ _ hg)
      rw [hs2] at h4
      rcases bindE_mem h4 with ⟨u, s4, h5, h6⟩ | ⟨e, s4, h5, hy⟩
      · have hs4 : s4 = σ := unlessE_state h5
        rw [hs4] at h6
        rcases bindE_mem h6 with ⟨u2, s5, h7, h8⟩ | ⟨e, s5, h7, hy⟩
        · obtain ⟨a, s6, h9, e9⟩ := liftE_mem h7
          have hs5 : s5 = s6 := (Prod.mk.inj e9).2
          have hP := hst slot hQ _ h9
          rw [← hs5] at hP
          exact hfin s5 hP y h8
        · obtain ⟨a, s', -, e'⟩ := liftE_mem h7
          cases e'
      · rw [hy, show s4 = σ from unlessE_state h5]; exact PIVS.refl hp
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h3
      cases e'
  · rw [hy, show s1 = σ from (hlk _ h1).1]; exact PIVS.refl hp

theorem unmapSmall_arm {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {v vptr pptr : ObjRef}
    (hv : WalkAt aag σ v) (hu : UserPml4 (ucast 9 (getPml4Index vptr))) {fin : NonDetE (State Z) LookupFailure Unit}
    (hfin : ∀ s, PIVS aag σ s → ∀ y ∈ (fin s).1, PIVS aag σ y.2) {y : Except LookupFailure Unit × State Z}
    (h : y ∈ ((do
      let ptSlot ← lookupPtSlot v vptr
      let pte ← NonDetE.liftE (getPte ptSlot)
      NonDetE.unlessE (checkMappingPptr pptr (.vmPTE pte)) <| NonDetE.throwError .invalidRoot
      NonDetE.liftE (storePte ptSlot .invalidPTE)
      fin : NonDetE (State Z) LookupFailure Unit) σ).1) : PIVS aag σ y.2 := by
  have hi : (getPtIndex vptr).toNat < 512 := idx_lt vptr _
  refine unmapArm_gen (Q := fun slot => ∃ t, slot = t + (getPtIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t)
    (c := fun pte => checkMappingPptr pptr (.vmPTE pte) = true) (inst := fun _ => inferInstance)
    hfin (fun y hy => lookupPtSlot_walk hp hal hv hu hy) ?_ ?_ h hp
  · rintro slot ⟨t, rfl, hw⟩ y hy
    exact (getPte_at hw.al hi hy).1
  · rintro slot ⟨t, rfl, hw⟩ x hx
    obtain ⟨f, hk, -⟩ := storePte_mem hx
    have hbase := slot_base (b := ptBits) rfl hw.al hi
    rw [hbase] at hk
    exact storePte_step hp hbase hk hw.own hx

theorem unmapLarge_arm {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {v vptr pptr : ObjRef}
    (hv : WalkAt aag σ v) (hu : UserPml4 (ucast 9 (getPml4Index vptr))) {fin : NonDetE (State Z) LookupFailure Unit}
    (hfin : ∀ s, PIVS aag σ s → ∀ y ∈ (fin s).1, PIVS aag σ y.2) {y : Except LookupFailure Unit × State Z}
    (h : y ∈ ((do
      let pdSlot ← lookupPdSlot v vptr
      let pde ← NonDetE.liftE (getPde pdSlot)
      NonDetE.unlessE (checkMappingPptr pptr (.vmPDE pde)) <| NonDetE.throwError .invalidRoot
      NonDetE.liftE (storePde pdSlot .invalidPDE)
      fin : NonDetE (State Z) LookupFailure Unit) σ).1) : PIVS aag σ y.2 := by
  have hi : (getPdIndex vptr).toNat < 512 := idx_lt vptr _
  refine unmapArm_gen (Q := fun slot => ∃ t, slot = t + (getPdIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t)
    (c := fun pde => checkMappingPptr pptr (.vmPDE pde) = true) (inst := fun _ => inferInstance)
    hfin (fun y hy => lookupPdSlot_walk hp hal hv hu hy) ?_ ?_ h hp
  · rintro slot ⟨t, rfl, hw⟩ y hy
    exact (getPde_at hw.al hi hy).1
  · rintro slot ⟨t, rfl, hw⟩ x hx
    obtain ⟨f, hk, -⟩ := storePde_mem hx
    have hbase := slot_base (b := pdBits) rfl hw.al hi
    rw [hbase] at hk
    exact storePde_step hp hbase hk hw.own hx

theorem unmapHuge_arm {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) {v vptr pptr : ObjRef}
    (hv : WalkAt aag σ v) (hu : UserPml4 (ucast 9 (getPml4Index vptr))) {fin : NonDetE (State Z) LookupFailure Unit}
    (hfin : ∀ s, PIVS aag σ s → ∀ y ∈ (fin s).1, PIVS aag σ y.2) {y : Except LookupFailure Unit × State Z}
    (h : y ∈ ((do
      let pdptSlot ← lookupPdptSlot v vptr
      let pdpte ← NonDetE.liftE (getPdpte pdptSlot)
      NonDetE.unlessE (checkMappingPptr pptr (.vmPDPTE pdpte)) <| NonDetE.throwError .invalidRoot
      NonDetE.liftE (storePdpte pdptSlot .invalidPDPTE)
      fin : NonDetE (State Z) LookupFailure Unit) σ).1) : PIVS aag σ y.2 := by
  have hi : (getPdptIndex vptr).toNat < 512 := idx_lt vptr _
  refine unmapArm_gen (Q := fun slot => ∃ t, slot = t + (getPdptIndex vptr <<< wordSizeBits) ∧ WalkAt aag σ t)
    (c := fun pdpte => checkMappingPptr pptr (.vmPDPTE pdpte) = true) (inst := fun _ => inferInstance)
    hfin (fun y hy => lookupPdptSlot_walk hp hal hv hu hy) ?_ ?_ h hp
  · rintro slot ⟨t, rfl, hw⟩ y hy
    exact (getPdpte_at hw.al hi hy).1
  · rintro slot ⟨t, rfl, hw⟩ x hx
    obtain ⟨f, hk, -⟩ := storePdpte_mem hx
    have hbase := slot_base (b := pdptBits) rfl hw.al hi
    rw [hbase] at hk
    exact storePdpte_step hp hbase hk hw.own hx

theorem unmapPage_piv [VsMachP] {σ : State Z} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {asid : Asid} (hasid : aag.asidAbs asid = aag.subject) {pgsz : VMPageSize} {vptr : VSpaceRef} {pptr : ObjRef}
    (hu : UserPml4 (ucast 9 (getPml4Index vptr))) {x : Unit × State Z}
    (hx : x ∈ ((unmapPage pgsz asid vptr pptr : SMonad Z Unit) σ).1) : PIVS aag σ x.2 := by
  unfold unmapPage at hx
  obtain ⟨r, s1, h1, hs1⟩ := catch_ret_mem hx
  rw [hs1]
  have hfin : ∀ s3, PIVS aag σ s3 → ∀ y ∈ ((NonDetE.liftE (doMachineOp (invalidateTranslationSingleASID vptr (ucast 64 asid))) :
      NonDetE (State Z) LookupFailure Unit) s3).1, PIVS aag σ y.2 := by
    intro s3 hP y hy
    obtain ⟨a, s', h6, e6⟩ := liftE_mem hy
    rw [e6]
    exact hP.then (PIVS.ofIP (PIV.doMachineOp (single_mkp _ _) _ hP.2 _ h6) (KH.doMachineOp _ s3 (a, s') h6))
  rcases bindE_mem h1 with ⟨v, s2, h2, h3⟩ | ⟨e, s2, h2, hy2⟩
  · obtain ⟨hs2, hw⟩ := findVspaceForAsid_walk hp hra hasid h2
    have hs2' : s2 = σ := hs2
    have hwv := hw v rfl
    rw [hs2'] at h3
    cases pgsz with
    | x64SmallPage => dsimp only at h3; exact unmapSmall_arm hp hal hwv hu hfin h3
    | x64LargePage => dsimp only at h3; exact unmapLarge_arm hp hal hwv hu hfin h3
    | x64HugePage => dsimp only at h3; exact unmapHuge_arm hp hal hwv hu hfin h3
  · have hs : s2 = σ := (findVspaceForAsid_walk hp hra hasid h2).1
    rw [(Prod.mk.inj hy2).2, hs]; exact PIVS.refl hp

end

end Fl4Proofs.P4
