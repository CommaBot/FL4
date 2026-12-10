/-
P4 (DESIGN.md §9), S2f, x86 map line (item 3): **what the page-table decoders return** (`decodePageTableInvocation`).
An ok outcome is the unmap of the held cap, or a map whose extra cap is the held PML4 cap `pml4Cap pml4 (some asid)`, whose target slot lies in a PD the
subject owns (`lookupPdSlot_walk`) and whose old entry is invalid. The decode is read-only (`roe_archDecodeInvocation`).
-/
import Fl4Proofs.P4.AcVsDecAsid

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L] {aag : PASX L}

theorem lookupErr_ok {Z : Type} [StateExt Z] {s : Bool} {α : Type} {m : LFMonad Z α} {σ : State Z} {a : α} {s' : State Z}
    (h : (Except.ok a, s') ∈ ((lookupErrorOnFailure s m : SEMonad Z α) σ).1) : (Except.ok a, s') ∈ (m σ).1 := by
  unfold lookupErrorOnFailure at h
  rcases handleE_ok_mem h with h3 | ⟨e, s0, -, h4⟩
  · exact h3
  · have := throwE_mem h4
    simp at this

/-- A checked user address indexes a user PML4 slot. -/
theorem userPml4_of_le {v : VSpaceRef} (h : ¬ userVtop < v) : UserPml4 (ucast 9 (getPml4Index v)) := by
  have h' : v.toNat ≤ 140737488355327 := by
    simp only [userVtop, pptrUserTop, BitVec.lt_def, not_lt] at h
    simpa using h
  have e1 : (getPml4Index v).toNat ≤ v.toNat >>> 39 := by
    unfold getPml4Index
    rw [BitVec.toNat_and]
    refine (Nat.and_le_left).trans ?_
    simp [BitVec.toNat_ushiftRight, pml4ShiftBits, pageBits, ptTranslationBits]
  have e2 : v.toNat >>> 39 ≤ 255 := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold UserPml4
  simp only [ucast, BitVec.toNat_setWidth]
  omega

theorem ptrFromPAddr_addrFromPPtr (p : ObjRef) : ptrFromPAddr (addrFromPPtr p) = p := by
  simp [ptrFromPAddr, addrFromPPtr]

/-- The common start of the three map decoders: the ASID's root is the PML4 of the held cap, which is walked. -/
theorem findPrefix {σ : State Unit} (hp : PasRefined aag σ) (hra : RootAlignedA σ) {asid : Asid} {pml4 : ObjRef}
    (hasid : aag.asidAbs asid = aag.subject) {β : Type} {rest : SEMonad Unit β} {b : β} {s' : State Unit}
    (h : (Except.ok b, s') ∈ ((lookupErrorOnFailure false (findVspaceForAsid asid) >>= fun pml4' =>
      NonDetE.whenE (pml4' ≠ pml4) (NonDetE.throwError (SyscallError.invalidCapability 1)) >>= fun _ => rest : SEMonad Unit β) σ).1) :
    WalkAt aag σ pml4 ∧ (Except.ok b, s') ∈ (rest σ).1 := by
  obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨hs1, hw⟩ := findVspaceForAsid_walk hp hra hasid (lookupErr_ok h1)
  have hs1' : s1 = σ := hs1
  rw [hs1'] at h2
  obtain ⟨hne, h3⟩ := bindE_when h2
  have ha : a1 = pml4 := not_not.1 hne
  subst ha
  exact ⟨hw a1 rfl, h3⟩

theorem decodePageTable_facts {σ s' : State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef} {md : Option (Asid × VSpaceRef)}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    (hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageTableCap p md) ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ((∃ asid vaddr' pml4 pml4Slot rest pdSlot t f at', md = none ∧
        ex = (.archObjectCap (.pml4Cap pml4 (some asid)), pml4Slot) :: rest ∧ pdSlot = t + (getPdIndex vaddr' <<< wordSizeBits) ∧
        WalkAt aag σ t ∧ σ.kheap t = some (.archObj (.pageDirectory f)) ∧
        inv = .invokePageTable (.pageTableMap (.archObjectCap (.pageTableCap p (some (asid, vaddr')))) cte
          (.pageTablePDE (addrFromPPtr p) at' vmReadWrite) pdSlot pml4)) ∨
      inv = .invokePageTable (.pageTableUnmap (.archObjectCap (.pageTableCap p md)) cte)) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte (.pageTableCap p md) ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation, decodePageTableInvocation] at h
  by_cases hm : invocationType label = .archInvocationLabel .x64PageTableMap
  · rw [if_pos hm] at h
    by_cases hlen : args.length > 1 ∧ ex.length > 0
    swap
    · rw [if_neg hlen] at h; thr h
    rw [if_pos hlen] at h
    left
    obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, ex = c0 :: rest := by
      rcases ex with _ | ⟨c0, rest⟩
      · simp at hlen
      · exact ⟨c0, rest, rfl⟩
    subst hex
    obtain ⟨pc, ps⟩ := c0
    simp only [the, List.getElem?_cons_zero] at h
    obtain ⟨hmd, h⟩ := bindE_when h
    have hmd' : md = none := not_not.1 hmd
    dR h
    cases pc with
    | archObjectCap ac =>
      cases ac with
      | pml4Cap r m =>
        cases m with
        | none => thr h
        | some asid =>
          dsimp only at h
          dR h
          dsimp only at h
          obtain ⟨hu, h⟩ := bindE_when h
          have hu' := userPml4_of_le hu
          have hasid := hasids (.archObjectCap (.pml4Cap r (some asid)), ps) (by simp) r asid rfl
          obtain ⟨hw, h⟩ := findPrefix hp hra hasid h
          obtain ⟨a3, s3, h4, h5⟩ := bindE_ok h
          obtain ⟨hs3, hw3⟩ := lookupPdSlot_walk hp hal hw hu' (lookupErr_ok h4)
          have hs3' : s3 = σ := hs3
          rw [hs3'] at h5
          obtain ⟨t, ht, hwt⟩ := hw3 a3 rfl
          subst ht
          obtain ⟨a4, s4, h6, h7⟩ := bindE_ok h5
          obtain ⟨pe, s5, h8, e8⟩ := liftE_mem h6
          obtain ⟨he2, hs2⟩ := Prod.mk.inj e8
          have he2' := Except.ok.inj he2
          subst hs2
          subst he2'
          obtain ⟨hs6, f, hk, -⟩ := getPde_at (v := t) (i := getPdIndex _) hwt.al (idx_lt _ _) h8
          subst hs6
          dU h7
          dR h7
          dR h7
          obtain ⟨ei, -⟩ := returnOkE_ok h7
          exact ⟨asid, _, r, ps, rest, _, t, f, _, hmd', rfl, rfl, hwt, hk, ei⟩
      | _ => thr h
    | _ => thr h
  · rw [if_neg hm] at h
    by_cases hu : invocationType label = .archInvocationLabel .x64PageTableUnmap
    swap
    · rw [if_neg hu] at h; thr h
    rw [if_pos hu] at h
    right
    dL h
    dU h
    obtain ⟨ei, -⟩ := returnOkE_ok h
    exact ei


theorem decodePageDirectory_facts {σ s' : State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef} {md : Option (Asid × VSpaceRef)}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    (hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageDirectoryCap p md) ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ((∃ asid vaddr' pml4 pml4Slot rest pdptSlot t f at', md = none ∧
        ex = (.archObjectCap (.pml4Cap pml4 (some asid)), pml4Slot) :: rest ∧ pdptSlot = t + (getPdptIndex vaddr' <<< wordSizeBits) ∧
        WalkAt aag σ t ∧ σ.kheap t = some (.archObj (.pdPointerTable f)) ∧
        inv = .invokePageDirectory (.pageDirectoryMap (.archObjectCap (.pageDirectoryCap p (some (asid, vaddr')))) cte
          (.pageDirectoryPDPTE (addrFromPPtr p) at' vmReadWrite) pdptSlot pml4)) ∨
      inv = .invokePageDirectory (.pageDirectoryUnmap (.archObjectCap (.pageDirectoryCap p md)) cte)) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte (.pageDirectoryCap p md) ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation, decodePageDirectoryInvocation] at h
  by_cases hm : invocationType label = .archInvocationLabel .x64PageDirectoryMap
  · rw [if_pos hm] at h
    by_cases hlen : args.length > 1 ∧ ex.length > 0
    swap
    · rw [if_neg hlen] at h; thr h
    rw [if_pos hlen] at h
    left
    obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, ex = c0 :: rest := by
      rcases ex with _ | ⟨c0, rest⟩
      · simp at hlen
      · exact ⟨c0, rest, rfl⟩
    subst hex
    obtain ⟨pc, ps⟩ := c0
    simp only [the, List.getElem?_cons_zero] at h
    obtain ⟨hmd, h⟩ := bindE_when h
    have hmd' : md = none := not_not.1 hmd
    dR h
    cases pc with
    | archObjectCap ac =>
      cases ac with
      | pml4Cap r m =>
        cases m with
        | none => thr h
        | some asid =>
          dsimp only at h
          dR h
          dsimp only at h
          obtain ⟨hu, h⟩ := bindE_when h
          have hu' := userPml4_of_le hu
          have hasid := hasids (.archObjectCap (.pml4Cap r (some asid)), ps) (by simp) r asid rfl
          obtain ⟨hw, h⟩ := findPrefix hp hra hasid h
          obtain ⟨a3, s3, h4, h5⟩ := bindE_ok h
          obtain ⟨hs3, hw3⟩ := lookupPdptSlot_walk hp hal hw hu' (lookupErr_ok h4)
          have hs3' : s3 = σ := hs3
          rw [hs3'] at h5
          obtain ⟨t, ht, hwt⟩ := hw3 a3 rfl
          subst ht
          obtain ⟨a4, s4, h6, h7⟩ := bindE_ok h5
          obtain ⟨pe, s5, h8, e8⟩ := liftE_mem h6
          obtain ⟨he2, hs2⟩ := Prod.mk.inj e8
          have he2' := Except.ok.inj he2
          subst hs2
          subst he2'
          obtain ⟨hs6, f, hk, -⟩ := getPdpte_at (v := t) (i := getPdptIndex _) hwt.al (idx_lt _ _) h8
          subst hs6
          dU h7
          dR h7
          dR h7
          obtain ⟨ei, -⟩ := returnOkE_ok h7
          exact ⟨asid, _, r, ps, rest, _, t, f, _, hmd', rfl, rfl, hwt, hk, ei⟩
      | _ => thr h
    | _ => thr h
  · rw [if_neg hm] at h
    by_cases hu : invocationType label = .archInvocationLabel .x64PageDirectoryUnmap
    swap
    · rw [if_neg hu] at h; thr h
    rw [if_pos hu] at h
    right
    dL h
    dU h
    obtain ⟨ei, -⟩ := returnOkE_ok h
    exact ei


theorem decodePdpt_facts {σ s' : State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef} {md : Option (Asid × VSpaceRef)}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    (hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pdPointerTableCap p md) ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ((∃ asid vaddr' pml4 pml4Slot rest f at', md = none ∧
        ex = (.archObjectCap (.pml4Cap pml4 (some asid)), pml4Slot) :: rest ∧ WalkAt aag σ pml4 ∧ σ.kheap pml4 = some (.archObj (.pageMapL4 f)) ∧
        inv = .invokePDPT (.pdptMap (.archObjectCap (.pdPointerTableCap p (some (asid, vaddr')))) cte
          (.pdPointerTablePML4E (addrFromPPtr p) at' vmReadWrite) (lookupPml4Slot pml4 vaddr') pml4)) ∨
      inv = .invokePDPT (.pdptUnmap (.archObjectCap (.pdPointerTableCap p md)) cte)) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte (.pdPointerTableCap p md) ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation, decodePdptInvocation] at h
  by_cases hm : invocationType label = .archInvocationLabel .x64PDPTMap
  · rw [if_pos hm] at h
    by_cases hlen : args.length > 1 ∧ ex.length > 0
    swap
    · rw [if_neg hlen] at h; thr h
    rw [if_pos hlen] at h
    left
    obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, ex = c0 :: rest := by
      rcases ex with _ | ⟨c0, rest⟩
      · simp at hlen
      · exact ⟨c0, rest, rfl⟩
    subst hex
    obtain ⟨pc, ps⟩ := c0
    simp only [the, List.getElem?_cons_zero] at h
    obtain ⟨hmd, h⟩ := bindE_when h
    have hmd' : md = none := not_not.1 hmd
    dR h
    cases pc with
    | archObjectCap ac =>
      cases ac with
      | pml4Cap r m =>
        cases m with
        | none => thr h
        | some asid =>
          dsimp only at h
          dR h
          dsimp only at h
          obtain ⟨hu, h⟩ := bindE_when h
          have hu' := userPml4_of_le hu
          have hasid := hasids (.archObjectCap (.pml4Cap r (some asid)), ps) (by simp) r asid rfl
          obtain ⟨hw, h⟩ := findPrefix hp hra hasid h
          dR h
          obtain ⟨a4, s4, h6, h7⟩ := bindE_ok h
          obtain ⟨pe, s5, h8, e8⟩ := liftE_mem h6
          obtain ⟨he2, hs2⟩ := Prod.mk.inj e8
          have he2' := Except.ok.inj he2
          subst hs2
          subst he2'
          obtain ⟨hs6, f, hk, -⟩ := getPml4e_at (v := r) (i := getPml4Index _) hw.al (idx_lt _ _) h8
          subst hs6
          dU h7
          dR h7
          dR h7
          obtain ⟨ei, -⟩ := returnOkE_ok h7
          exact ⟨asid, _, r, ps, rest, f, _, hmd', rfl, hw, hk, ei⟩
      | _ => thr h
    | _ => thr h
  · rw [if_neg hm] at h
    by_cases hu : invocationType label = .archInvocationLabel .x64PDPTUnmap
    swap
    · rw [if_neg hu] at h; thr h
    rw [if_pos hu] at h
    right
    dL h
    dU h
    obtain ⟨ei, -⟩ := returnOkE_ok h
    exact ei

/-- A table whose entries are all invalid is fresh and has no edges (`FreshTab`, the policy side of `pageTableMap_step`'s `hlink`). -/
theorem freshTab_pt {f : BitVec 9 → PTE} (h : ∀ i, f i = .invalidPTE) :
    FreshTab (.archObj (.pageTable f)) ∧ ∀ x ∈ VsEdge (.archObj (.pageTable f)), False := by
  refine ⟨⟨fun p hp => by simp [VsTable] at hp, fun r hr => by simp [PoolEnt] at hr⟩, fun x hx => ?_⟩
  rcases hx with ⟨r, hr, -⟩ | ⟨p, hp, -⟩ | ⟨p, n, r, hf, -⟩
  · simp [PoolEnt] at hr
  · simp [VsTable] at hp
  · simp only [VsFrame] at hf
    obtain ⟨i, fr, at', he, -⟩ := hf
    rw [h] at he; cases he

theorem freshTab_pd {f : BitVec 9 → PDE} (h : ∀ i, f i = .invalidPDE) :
    FreshTab (.archObj (.pageDirectory f)) ∧ ∀ x ∈ VsEdge (.archObj (.pageDirectory f)), False := by
  have hv : ∀ p, ¬ VsTable (.archObj (.pageDirectory f)) p := fun p hp => by
    simp only [VsTable] at hp
    obtain ⟨i, t, a, r, he, -⟩ := hp
    rw [h] at he; cases he
  refine ⟨⟨hv, fun r hr => by simp [PoolEnt] at hr⟩, fun x hx => ?_⟩
  rcases hx with ⟨r, hr, -⟩ | ⟨p, hp, -⟩ | ⟨p, n, r, hf, -⟩
  · simp [PoolEnt] at hr
  · exact hv p hp
  · simp only [VsFrame] at hf
    obtain ⟨i, fr, at', he, -⟩ := hf
    rw [h] at he; cases he

theorem freshTab_pdpt {f : BitVec 9 → PDPTE} (h : ∀ i, f i = .invalidPDPTE) :
    FreshTab (.archObj (.pdPointerTable f)) ∧ ∀ x ∈ VsEdge (.archObj (.pdPointerTable f)), False := by
  have hv : ∀ p, ¬ VsTable (.archObj (.pdPointerTable f)) p := fun p hp => by
    simp only [VsTable] at hp
    obtain ⟨i, t, a, r, he, -⟩ := hp
    rw [h] at he; cases he
  refine ⟨⟨hv, fun r hr => by simp [PoolEnt] at hr⟩, fun x hx => ?_⟩
  rcases hx with ⟨r, hr, -⟩ | ⟨p, hp, -⟩ | ⟨p, n, r, hf, -⟩
  · simp [PoolEnt] at hr
  · exact hv p hp
  · simp only [VsFrame] at hf
    obtain ⟨i, fr, at', he, -⟩ := hf
    rw [h] at he; cases he

/-- **The page-table arm**: decode followed by perform keeps `Integrity` and `PasRefined`. Premises: the held PT cap and the held PML4 cap (map), `VsCapsA`. -/
theorem pageTable_decode_perform [VsMachP] {σ s' : State Unit} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef}
    {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : PageTableInvocation} {y : Unit × State Unit}
    {σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) (hv : VsCapsA σ)
    (hcte : HeldAt aag σ cte (.archObjectCap (.pageTableCap p md))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageTableCap p md) ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokePageTable i) (hperf : y ∈ ((performPageTableInvocation i : SMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have hK := vsKeep_of_carry C
  have hal' := VsAligned.of_keep hal hK
  have hra' := RootAlignedA.of_keep hK hra
  have hv' := VsCapsA.of_keep hv hK C.caps (fun _ hh => C.holder hh)
  have hcte' := hcte.carry C
  have hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject :=
    fun c hc r a hca => (hx c hc).asid_owned hp hca (by simp [acapAsid])
  obtain ⟨-, hcase⟩ := decodePageTable_facts hp hal hra hasids hdec
  obtain ⟨hal4, hfit, hobj, hvu⟩ := hv'.pt cte p md hcte'.holder hcte'.cap
  have hown : aag.objAbs p = aag.subject :=
    hcte.control_owned hp (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred])
  rcases hcase with ⟨asid, vaddr', pml4, pml4Slot, rest, pdSlot, t, f, at', hmd, hex, hsl, hwt, hkt, hinv⟩ | hinv
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    subst hmd
    obtain ⟨fk, hkp, hemp⟩ := hobj rfl
    have hasid := hasids _ (by rw [hex]; exact List.mem_cons_self) pml4 asid rfl
    have hsl' : pdSlot &&& ~~~(mask pdBits) = t := by rw [hsl]; exact slot_base (b := pdBits) rfl hwt.al (idx_lt _ _)
    have hkt' := (hK.obj _ (by simp [IsVsObj])).2 hkt
    obtain ⟨hfr, hed⟩ := freshTab_pt hemp
    exact pageTableMap_step hpp hcte.own hasid hcte'.cap
      ⟨addrFromPPtr p, at', vmReadWrite, .archObj (.pageTable fk), rfl, ptrFromPAddr_addrFromPPtr p, hkp, trivial, hfr,
        fun x hx => (hed x hx).elim, by rw [hsl']; intro e; subst e; rw [hkt'] at hkp; cases hkp⟩
      ⟨f, by rw [hsl']; exact hkt', by rw [hsl']; exact hwt.own⟩ hperf
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    cases md with
    | none =>
      simp only [performPageTableInvocation] at hperf
      exact unmapTail_step hpp hcte.own (Or.inl rfl) hcte'.cap hperf
    | some av =>
      obtain ⟨asid, v⟩ := av
      have hasid : aag.asidAbs asid = aag.subject := hcte.asid_owned hp rfl (by simp [acapAsid])
      exact pageTableUnmap_step hpp hal' hra' hcte.own hasid (hvu asid v rfl) hown hal4 hfit hcte'.cap hperf


/-- **The page-directory arm**: decode followed by perform keeps `Integrity` and `PasRefined`. Premises: the held PD cap and the held PML4 cap (map), `VsCapsA`. -/
theorem pageDirectory_decode_perform [VsMachP] {σ s' : State Unit} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef}
    {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : PageDirectoryInvocation} {y : Unit × State Unit}
    {σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) (hv : VsCapsA σ)
    (hcte : HeldAt aag σ cte (.archObjectCap (.pageDirectoryCap p md))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageDirectoryCap p md) ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokePageDirectory i) (hperf : y ∈ ((performPageDirectoryInvocation i : SMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have hK := vsKeep_of_carry C
  have hal' := VsAligned.of_keep hal hK
  have hra' := RootAlignedA.of_keep hK hra
  have hv' := VsCapsA.of_keep hv hK C.caps (fun _ hh => C.holder hh)
  have hcte' := hcte.carry C
  have hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject :=
    fun c hc r a hca => (hx c hc).asid_owned hp hca (by simp [acapAsid])
  obtain ⟨-, hcase⟩ := decodePageDirectory_facts hp hal hra hasids hdec
  obtain ⟨hal4, hfit, hobj, hvu⟩ := hv'.pd cte p md hcte'.holder hcte'.cap
  have hown : aag.objAbs p = aag.subject :=
    hcte.control_owned hp (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred])
  rcases hcase with ⟨asid, vaddr', pml4, pml4Slot, rest, pdptSlot, t, f, at', hmd, hex, hsl, hwt, hkt, hinv⟩ | hinv
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    subst hmd
    obtain ⟨fk, hkp, hemp⟩ := hobj rfl
    have hasid := hasids _ (by rw [hex]; exact List.mem_cons_self) pml4 asid rfl
    have hsl' : pdptSlot &&& ~~~(mask pdptBits) = t := by rw [hsl]; exact slot_base (b := pdptBits) rfl hwt.al (idx_lt _ _)
    have hkt' := (hK.obj _ (by simp [IsVsObj])).2 hkt
    obtain ⟨hfr, hed⟩ := freshTab_pd hemp
    exact pageDirectoryMap_step hpp hcte.own hasid hcte'.cap
      ⟨addrFromPPtr p, at', vmReadWrite, .archObj (.pageDirectory fk), rfl, ptrFromPAddr_addrFromPPtr p, hkp, trivial, hfr,
        fun x hx => (hed x hx).elim, by rw [hsl']; intro e; subst e; rw [hkt'] at hkp; cases hkp⟩
      ⟨f, by rw [hsl']; exact hkt', by rw [hsl']; exact hwt.own⟩ hperf
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    cases md with
    | none =>
      simp only [performPageDirectoryInvocation] at hperf
      exact unmapTail_step hpp hcte.own (Or.inr (Or.inl rfl)) hcte'.cap hperf
    | some av =>
      obtain ⟨asid, v⟩ := av
      have hasid : aag.asidAbs asid = aag.subject := hcte.asid_owned hp rfl (by simp [acapAsid])
      exact pageDirectoryUnmap_step hpp hal' hra' hcte.own hasid (hvu asid v rfl) hown hal4 hfit hcte'.cap hperf


/-- **The PDPT arm**: decode followed by perform keeps `Integrity` and `PasRefined`. Premises: the held PDPT cap and the held PML4 cap (map), `VsCapsA`. -/
theorem pdpt_decode_perform [VsMachP] {σ s' : State Unit} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {p : ObjRef}
    {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : PdptInvocation} {y : Unit × State Unit}
    {σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) (hv : VsCapsA σ)
    (hcte : HeldAt aag σ cte (.archObjectCap (.pdPointerTableCap p md))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pdPointerTableCap p md) ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokePDPT i) (hperf : y ∈ ((performPdptInvocation i : SMonad Unit Unit) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have hK := vsKeep_of_carry C
  have hal' := VsAligned.of_keep hal hK
  have hra' := RootAlignedA.of_keep hK hra
  have hv' := VsCapsA.of_keep hv hK C.caps (fun _ hh => C.holder hh)
  have hcte' := hcte.carry C
  have hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject :=
    fun c hc r a hca => (hx c hc).asid_owned hp hca (by simp [acapAsid])
  obtain ⟨-, hcase⟩ := decodePdpt_facts hp hal hra hasids hdec
  obtain ⟨hal4, hfit, hobj, hvu⟩ := hv'.pdpt cte p md hcte'.holder hcte'.cap
  have hown : aag.objAbs p = aag.subject :=
    hcte.control_owned hp (by simp [objRefsAc, archObjRefsAc, aobjRef]) (by simp [capAuthConferred, archCapAuthConferred])
  rcases hcase with ⟨asid, vaddr', pml4, pml4Slot, rest, f, at', hmd, hex, hwt, hkt, hinv⟩ | hinv
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    subst hmd
    obtain ⟨fk, hkp, hemp⟩ := hobj rfl
    have hasid := hasids _ (by rw [hex]; exact List.mem_cons_self) pml4 asid rfl
    have hsl' : lookupPml4Slot pml4 vaddr' &&& ~~~(mask pml4Bits) = pml4 := slot_base (b := pml4Bits) rfl hwt.al (idx_lt _ _)
    have hkt' := (hK.obj _ (by simp [IsVsObj])).2 hkt
    obtain ⟨hfr, hed⟩ := freshTab_pdpt hemp
    exact pdptMap_step hpp hcte.own hasid hcte'.cap
      ⟨addrFromPPtr p, at', vmReadWrite, .archObj (.pdPointerTable fk), rfl, ptrFromPAddr_addrFromPPtr p, hkp, trivial, hfr,
        fun x hx => (hed x hx).elim, by rw [hsl']; intro e; subst e; rw [hkt'] at hkp; cases hkp⟩
      ⟨f, by rw [hsl']; exact hkt', by rw [hsl']; exact hwt.own⟩ hperf
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    cases md with
    | none =>
      simp only [performPdptInvocation] at hperf
      exact unmapTail_step hpp hcte.own (Or.inr (Or.inr rfl)) hcte'.cap hperf
    | some av =>
      obtain ⟨asid, v⟩ := av
      have hasid : aag.asidAbs asid = aag.subject := hcte.asid_owned hp rfl (by simp [acapAsid])
      exact pdptUnmap_step hpp hal' hra' hcte.own hasid (hvu asid v rfl) hown hal4 hfit hcte'.cap hperf

/-- **The page decoder, unmap and get-address labels** (the map label is `decodePage_map_facts`). -/
theorem decodePage_nomap_facts {σ s' : State Unit} {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {dev : Bool} {p : ObjRef}
    {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    (hnm : ¬ invocationType label = .archInvocationLabel .x64PageMap)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageCap dev p R mt sz md) ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ (inv = .invokePage (.pageUnmap (.pageCap dev p R mt sz md) cte) ∨ inv = .invokePage (.pageGetAddr p)) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte (.pageCap dev p R mt sz md) ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation, decodePageInvocation] at h
  rw [if_neg hnm] at h
  by_cases hu : invocationType label = .archInvocationLabel .x64PageUnmap
  · rw [if_pos hu] at h
    exact Or.inl (returnOkE_ok h).1
  rw [if_neg hu] at h
  by_cases hg : invocationType label = .archInvocationLabel .x64PageGetAddress
  · rw [if_pos hg] at h
    exact Or.inr (returnOkE_ok h).1
  rw [if_neg hg] at h
  thr h

/-- **The page arm, unmap and get-address**: decode followed by perform keeps `Integrity` and `PasRefined`. -/
theorem page_nomap_decode_perform [VsMachP] {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType}
    {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : PageInvocation}
    {y : List Data × State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) (hv : VsCapsA σ)
    (hcte : HeldAt aag σ cte (.archObjectCap (.pageCap dev p R mt sz md)))
    (hnm : ¬ invocationType label = .archInvocationLabel .x64PageMap)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageCap dev p R mt sz md) ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokePage i) (hperf : y ∈ ((performPageInvocation i : SMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  obtain ⟨-, hcase⟩ := decodePage_nomap_facts hnm hdec
  rcases hcase with hinv | hinv
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    simp only [performPageInvocation] at hperf
    cases md with
    | none =>
      have e := pure_mem (show y ∈ ((pure ([] : List Data) : SMonad Unit (List Data)) σp).1 from hperf)
      rw [e]
      exact ⟨Integrity.refl _ _, hpp⟩
    | some av =>
      obtain ⟨asid, v⟩ := av
      cases mt with
      | vmVSpaceMap =>
        obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hperf
        have e := pure_mem h2
        have hu := hv.page cte dev p R .vmVSpaceMap sz asid v hcte.holder hcte.cap
        have hasid : aag.asidAbs asid = aag.subject := hcte.asid_owned hp rfl (by simp [acapAsid])
        have hK := vsKeep_of_carry C
        rw [e]
        exact pageUnmap_step hpp (VsAligned.of_keep hal hK) (RootAlignedA.of_keep hK hra) hcte.own
          (by rw [C.caps]; exact hcte.cap) hasid hu h1
      | _ => exact absurd hperf (by simp [NonDet.fail])
  · have hinv' := hi.symm.trans hinv
    injection hinv' with hi'
    subst hi'
    simp only [performPageInvocation] at hperf
    have e := pure_mem (show y ∈ ((pure [addrFromPPtr p] : SMonad Unit (List Data)) σp).1 from hperf)
    rw [e]
    exact ⟨Integrity.refl _ _, hpp⟩

/-- A masked frame mapping confers no more than the frame cap: the range is the cap's and the rights are a subset. -/
theorem mapCov {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType} {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {rm : Data}
    (n : Nat) (hn : n = pageBitsForSize sz) :
    ∀ o ∈ ptrRange (ptrFromPAddr (addrFromPPtr p)) n, ∀ a ∈ vspaceCapRightsToAuth (maskVmRights R (dataToRights rm)),
      o ∈ objRefsAc (.archObjectCap (.pageCap dev p R mt sz md)) ∧ a ∈ capAuthConferred (.archObjectCap (.pageCap dev p R mt sz md)) := by
  intro o ho a ha
  rw [ptrFromPAddr_addrFromPPtr] at ho
  subst hn
  refine ⟨ho, ?_⟩
  have hs : ∀ x ∈ maskVmRights R (dataToRights rm), x ∈ R := fun x hx => (validateVmRights_sub _ x hx).1
  show a ∈ vspaceCapRightsToAuth R
  rcases ha with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · exact Or.inl ⟨rfl, hs _ hr⟩
  · exact Or.inr ⟨rfl, hs _ hr⟩

theorem decodePage_map_tail {σ s' : State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) {dev : Bool} {p : ObjRef} {R : CapRights}
    {mt : VMMapType} {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {asid : Asid} {vspace : ObjRef} {vaddr rm attr : Data}
    {cte : CslotPtr} {inv : ArchInvocation} (hw : WalkAt aag σ vspace) (hu : UserPml4 (ucast 9 (getPml4Index vaddr)))
    (h : (Except.ok inv, s') ∈ ((NonDetE.returnOk (maskVmRights R (dataToRights rm)) >>= fun vmRights =>
      checkVpAlignment sz vaddr >>= fun _ =>
      createMappingEntries (addrFromPPtr p) vaddr sz vmRights (attribsFromWord attr) vspace >>= fun entries =>
      ensureSafeMapping entries >>= fun _ =>
      NonDetE.returnOk (ArchInvocation.invokePage (.pageMap (.archObjectCap (.pageCap dev p R .vmVSpaceMap sz (some (asid, vaddr)))) cte
        entries vspace)) : SEMonad Unit ArchInvocation) σ).1) :
    ∃ entries, inv = .invokePage (.pageMap (.archObjectCap (.pageCap dev p R .vmVSpaceMap sz (some (asid, vaddr)))) cte entries vspace) ∧
      MapEntryOk aag (.archObjectCap (.pageCap dev p R mt sz md)) entries := by
  dR h
  obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
  have hs1 : s1 = σ := (roe_checkVpAlignment sz vaddr).ro σ _ h1
  rw [hs1] at h2
  obtain ⟨a2, s2, h3, h4⟩ := bindE_ok h2
  have hs2 : s2 = σ := (roe_createMappingEntries _ _ _ _ _ _).ro σ _ h3
  rw [hs2] at h4
  obtain ⟨a5, s5, h5, h6⟩ := bindE_ok h4
  obtain ⟨ei, -⟩ := returnOkE_ok h6
  refine ⟨a2, ei, ?_⟩
  cases sz with
  | x64SmallPage =>
    simp only [createMappingEntries] at h3
    obtain ⟨a3, s3, h7, h8⟩ := bindE_ok h3
    obtain ⟨-, hw3⟩ := lookupPtSlot_walk hp hal hw hu (lookupErr_ok h7)
    obtain ⟨t, ht, hwt⟩ := hw3 a3 rfl
    obtain ⟨ea, -⟩ := returnOkE_ok h8
    subst ea
    have hi : (getPtIndex vaddr).toNat < 512 := idx_lt vaddr _
    refine ⟨?_, fun fr at' r' he => ?_⟩
    · rw [ht, slot_base (b := ptBits) rfl hwt.al hi]; exact hwt.own
    · injection he with e1 e2 e3
      subst e1; subst e3
      exact mapCov 12 rfl
  | x64LargePage =>
    simp only [createMappingEntries] at h3
    obtain ⟨a3, s3, h7, h8⟩ := bindE_ok h3
    obtain ⟨-, hw3⟩ := lookupPdSlot_walk hp hal hw hu (lookupErr_ok h7)
    obtain ⟨t, ht, hwt⟩ := hw3 a3 rfl
    obtain ⟨ea, -⟩ := returnOkE_ok h8
    subst ea
    have hi : (getPdIndex vaddr).toNat < 512 := idx_lt vaddr _
    refine ⟨?_, ?_⟩
    · rw [ht, slot_base (b := pdBits) rfl hwt.al hi]; exact hwt.own
    · refine ⟨fun t' at' r' he => (by cases he), fun fr at' r' he => ?_⟩
      injection he with e1 e2 e3
      subst e1; subst e3
      exact mapCov 21 rfl
  | x64HugePage =>
    simp only [createMappingEntries] at h3
    obtain ⟨a3, s3, h7, h8⟩ := bindE_ok h3
    obtain ⟨hs3, -⟩ := liftRO_ok h7
    rw [hs3] at h8
    dU h8
    obtain ⟨a4, s4, h9, h10⟩ := bindE_ok h8
    obtain ⟨-, hw3⟩ := lookupPdptSlot_walk hp hal hw hu (lookupErr_ok h9)
    obtain ⟨t, ht, hwt⟩ := hw3 a4 rfl
    obtain ⟨ea, -⟩ := returnOkE_ok h10
    subst ea
    have hi : (getPdptIndex vaddr).toNat < 512 := idx_lt vaddr _
    refine ⟨?_, ?_⟩
    · rw [ht, slot_base (b := pdptBits) rfl hwt.al hi]; exact hwt.own
    · refine ⟨fun t' at' r' he => (by cases he), fun fr at' r' he => ?_⟩
      injection he with e1 e2 e3
      subst e1; subst e3
      exact mapCov 30 rfl

/-- **The page decoder, map label**: the held PML4 cap supplies the ASID and root, the entry is walked to a subject-owned table and
`MapEntryOk` holds (the frame is the cap's, the rights are masked from the cap's). -/
theorem decodePage_map_facts {σ s' : State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType}
    {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation}
    (hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject)
    (hvu : ∀ a v, md = some (a, v) → UserPml4 (ucast 9 (getPml4Index v)))
    (hm : invocationType label = .archInvocationLabel .x64PageMap)
    (h : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageCap dev p R mt sz md) ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ asid vaddr pml4 pml4Slot rest entries, ex = (.archObjectCap (.pml4Cap pml4 (some asid)), pml4Slot) :: rest ∧
      inv = .invokePage (.pageMap (.archObjectCap (.pageCap dev p R .vmVSpaceMap sz (some (asid, vaddr)))) cte entries pml4) ∧
      MapEntryOk aag (.archObjectCap (.pageCap dev p R mt sz md)) entries ∧ UserPml4 (ucast 9 (getPml4Index vaddr)) := by
  have hs' : s' = σ := (roe_archDecodeInvocation label args xs cte (.pageCap dev p R mt sz md) ex).ro σ _ h
  refine ⟨hs', ?_⟩
  rw [hs'] at h
  simp only [archDecodeInvocation, decodePageInvocation] at h
  rw [if_pos hm] at h
  by_cases hlen : args.length > 2 ∧ ex.length > 0
  swap
  · rw [if_neg hlen] at h; thr h
  rw [if_pos hlen] at h
  obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, ex = c0 :: rest := by
    rcases ex with _ | ⟨c0, rest⟩
    · simp at hlen
    · exact ⟨c0, rest, rfl⟩
  subst hex
  obtain ⟨pc, ps⟩ := c0
  simp only [the, List.getElem?_cons_zero] at h
  cases pc with
  | archObjectCap ac =>
    cases ac with
    | pml4Cap r m =>
      cases m with
      | none => thr h
      | some asid =>
        dsimp only at h
        dR h
        dsimp only at h
        have hasid := hasids (.archObjectCap (.pml4Cap r (some asid)), ps) (by simp) r asid rfl
        cases md with
        | some av =>
          obtain ⟨a', v'⟩ := av
          dsimp only at h
          obtain ⟨-, h⟩ := bindE_when h
          obtain ⟨-, h⟩ := bindE_when h
          obtain ⟨hn3, h⟩ := bindE_when h
          have hv' : v' = _ := not_not.1 hn3
          obtain ⟨hw, h⟩ := findPrefix hp hra hasid h
          have hu := hv' ▸ hvu a' v' rfl
          obtain ⟨entries, hinv, hok⟩ := decodePage_map_tail hp hal hw hu h
          exact ⟨asid, _, r, ps, rest, entries, rfl, hinv, hok, hu⟩
        | none =>
          dsimp only at h
          dR h
          obtain ⟨hn, h⟩ := bindE_when h
          obtain ⟨hw, h⟩ := findPrefix hp hra hasid h
          have hu := userPml4_of_le (fun hlt => hn (Or.inl hlt))
          obtain ⟨entries, hinv, hok⟩ := decodePage_map_tail hp hal hw hu h
          exact ⟨asid, _, r, ps, rest, entries, rfl, hinv, hok, hu⟩
    | _ => thr h
  | _ => thr h

/-- **The page arm, map**: decode followed by perform keeps `Integrity` and `PasRefined`. -/
theorem page_map_decode_perform [VsMachP] {σ s' σp : State Unit} {t0 : ObjRef} (C : Carry t0 σ σp) (hpp : PasRefined aag σp)
    {label : Data} {args : List Data} {xs : CapRef} {cte : CslotPtr} {dev : Bool} {p : ObjRef} {R : CapRights} {mt : VMMapType}
    {sz : VMPageSize} {md : Option (Asid × VSpaceRef)} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {i : PageInvocation}
    {y : List Data × State Unit} (hp : PasRefined aag σ) (hal : VsAligned σ) (hra : RootAlignedA σ) (hv : VsCapsA σ)
    (hcte : HeldAt aag σ cte (.archObjectCap (.pageCap dev p R mt sz md))) (hx : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (hm : invocationType label = .archInvocationLabel .x64PageMap)
    (hdec : (Except.ok inv, s') ∈ ((archDecodeInvocation label args xs cte (.pageCap dev p R mt sz md) ex : SEMonad Unit ArchInvocation) σ).1)
    (hi : inv = .invokePage i) (hperf : y ∈ ((performPageInvocation i : SMonad Unit (List Data)) σp).1) :
    Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have hasids : ∀ c ∈ ex, ∀ r a, c.1 = .archObjectCap (.pml4Cap r (some a)) → aag.asidAbs a = aag.subject :=
    fun c hc r a hca => (hx c hc).asid_owned hp hca (by simp [acapAsid])
  obtain ⟨-, asid, vaddr, pml4, pml4Slot, rest, entries, hex, hinv, hok, -⟩ := decodePage_map_facts hp hal hra hasids
    (fun a v hmd => hv.page cte dev p R mt sz a v hcte.holder (by have := hcte.cap; rw [hmd] at this; exact this)) hm hdec
  have hinv' := hi.symm.trans hinv
  injection hinv' with hi'
  subst hi'
  have hasid := hasids _ (by rw [hex]; exact List.mem_cons_self) pml4 asid rfl
  exact pageMap_step hpp hcte.own hasid (by rw [C.caps]; exact hcte.cap) hok hperf

end

end Fl4Proofs.P4
