/-
P4 (DESIGN.md §9), S4b, AArch64: **what the arch decoders return** (first half: the shapes; l4v `decode_*_invocation`).

* `bindE_ok`, `liftE_ok`, `unlessE_ok`, `returnOk_ok`: peeling an *ok* outcome of an exception-monad `do` block.
* `decodeFrameInvocation_cases`: an ok outcome of the frame decoder is a page unmap / get-address / flush, or a page map
  (`pageMap …`), with the state unchanged.
* `decodePageTableInvocation_cases`, `decodeVspaceInvocation_cases`: same for the page-table and VSpace decoders.
No premises.
-/
import Fl4ProofsA64.P4.AcVsTop
import Fl4ProofsA64.P4.AcCsDecode

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem bindE_ok {ε α β : Type} {σ : State Z} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} {b : β}
    {s' : State Z} (h : (Except.ok b, s') ∈ ((m >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ a s1, (Except.ok a, s1) ∈ (m σ).1 ∧ (Except.ok b, s') ∈ ((f a) s1).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · exact ⟨a, s1, h1, h2⟩
  · exact absurd (Prod.mk.inj h2).1 (by intro x; cases x)

theorem liftE_ok {ε α : Type} {σ : State Z} {m : SMonad Z α} {a : α} {s' : State Z}
    (h : (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State Z) ε α) σ).1) : (a, s') ∈ (m σ).1 := by
  obtain ⟨a', s'', ha, e⟩ := liftE_mem h
  have e1 := Except.ok.inj (Prod.mk.inj e).1
  have e2 := (Prod.mk.inj e).2
  subst e1
  subst e2
  exact ha

theorem returnOk_ok {ε α : Type} {σ : State Z} {a a' : α} {s' : State Z}
    (h : (Except.ok a', s') ∈ ((NonDetE.returnOk a : NonDetE (State Z) ε α) σ).1) : a' = a ∧ s' = σ := by
  have := returnOkE_mem h
  exact ⟨Except.ok.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem unlessE_ok {ε β : Type} {σ : State Z} {c : Prop} [Decidable c] {e : ε} {f : Unit → NonDetE (State Z) ε β}
    {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.unlessE c (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    c ∧ (Except.ok b, s') ∈ ((f ()) σ).1 := by
  rcases unlessE_bind_mem h with h1 | ⟨-, h1⟩
  · exact h1
  · exact absurd (Prod.mk.inj h1).1 (by intro x; cases x)

theorem whenE_ok {ε β : Type} {σ : State Z} {c : Prop} [Decidable c] {e : ε} {f : Unit → NonDetE (State Z) ε β}
    {b : β} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.whenE c (NonDetE.throwError e) >>= f : NonDetE (State Z) ε β) σ).1) :
    ¬ c ∧ (Except.ok b, s') ∈ ((f ()) σ).1 := by
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨hn, e1⟩ := whenE_throw_ok h1
  subst e1
  exact ⟨hn, h2⟩

theorem fail_no {α : Type} {σ : State Z} {a : α} {s' : State Z} (h : (a, s') ∈ ((NonDet.fail : SMonad Z α) σ).1) :
    False := by
  simp [NonDet.fail] at h

theorem decodeFrInvFlush_shape {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeFrInvFlush label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    ∃ t s e ps sp a, inv = .invokePage (.pageFlush t s e ps sp a) := by
  unfold decodeFrInvFlush at h
  cases cap with
  | frameCap p R sz d m =>
    dsimp only at h
    by_cases hl : args.length > 1
    · rw [if_pos hl] at h
      cases m with
      | none =>
        obtain ⟨a1, s1, h1, -⟩ := bindE_ok h
        exact absurd (Prod.mk.inj (throwE_mem h1)).1 (by intro x; cases x)
      | some a =>
        obtain ⟨a1, s1, -, h2⟩ := bindE_ok h
        obtain ⟨a2, s2, -, h3⟩ := bindE_ok h2
        obtain ⟨-, h4⟩ := whenE_ok h3
        obtain ⟨a3, s3, -, h5⟩ := bindE_ok h4
        obtain ⟨-, h6⟩ := whenE_ok h5
        obtain ⟨a4, s4, -, h7⟩ := bindE_ok h6
        obtain ⟨-, h8⟩ := whenE_ok h7
        obtain ⟨e, -⟩ := returnOk_ok h8
        exact ⟨_, _, _, _, _, _, e⟩
    · rw [if_neg hl] at h
      exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | _ => exact (fail_no (liftE_ok h)).elim

theorem checkVspaceRoot_ok {c : Cap} {n : Nat} {σ : State Z} {r : ObjRef × Asid} {s' : State Z}
    (h : (Except.ok r, s') ∈ ((checkVspaceRoot c n : SEMonad Z (ObjRef × Asid)) σ).1) :
    s' = σ ∧ ∃ pt asid v, c = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, v))) ∧ r = (pt, asid) := by
  unfold checkVspaceRoot at h
  split at h
  · rename_i pt asid v
    obtain ⟨e, e2⟩ := returnOk_ok h
    exact ⟨e2, pt, asid, v, rfl, e⟩
  · exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

theorem lookupErrorOnFailure_findVspace {asid : Asid} {σ : State Z} {pt : ObjRef} {s' : State Z}
    (h : (Except.ok pt, s') ∈ ((lookupErrorOnFailure false (findVspaceForAsid asid) : SEMonad Z ObjRef) σ).1) :
    s' = σ ∧ vspaceForAsid asid σ = some pt ∧ ∀ e, σ.kheap pt ≠ some (.archObj (.ext e)) := by
  unfold lookupErrorOnFailure at h
  rcases handleE_ok_mem h with h1 | ⟨e, s0, h1, h2⟩
  · obtain ⟨hs, hok⟩ := findVspaceForAsid_mem h1
    obtain ⟨hv, hn⟩ := hok pt rfl
    exact ⟨hs, hv, hn⟩
  · exact absurd (Prod.mk.inj (throwE_mem h2)).1 (by intro x; cases x)

theorem the_getElem0_mem {α : Type} [Nonempty α] {l : List α} (hl : 0 < l.length) : the l[0]? ∈ l := by
  rw [List.getElem?_eq_getElem hl]
  exact List.getElem_mem hl

/-- **What a successful frame map decode names** (l4v `decode_fr_inv_map`): the frame cap, the VSpace root cap (the first
extra cap), the lookup of the slot and the page table entry written. The state is unchanged. -/
theorem decodeFrInvMap_facts {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeFrInvMap label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    s' = σ ∧ 0 < ex.length ∧ ∃ p R sz dev md asid vaddr pt v0 level slot,
      cap = .frameCap p R sz dev md ∧ (the ex[0]?).1 = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, v0))) ∧
      vspaceForAsid asid σ = some pt ∧ (∀ e, σ.kheap pt ≠ some (.archObj (.ext e))) ∧
      ptLookupSlot pt vaddr (ptesOf σ) = some (level, slot) ∧ ptBitsLeft level = pageBitsForSize sz ∧
      ∃ rm at', inv = .invokePage (.pageMap (.frameCap p R sz dev (some (asid, vaddr))) cte
        (makeUserPte (addrFromPPtr p) (attribsFromWord at') (maskVmRights R (dataToRights rm)) R sz, slot, level)) := by
  unfold decodeFrInvMap at h
  cases cap with
  | frameCap p R sz dev md =>
    dsimp only at h
    by_cases hl : args.length > 2 ∧ ex.length > 0
    · rw [if_pos hl] at h
      obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
      obtain ⟨es1, ⟨pt, asid, v0, hvc, ea1⟩⟩ := checkVspaceRoot_ok h1
      have es1' := es1.symm
      subst es1'
      subst ea1
      obtain ⟨a2, s2, h3, h4⟩ := bindE_ok h2
      obtain ⟨es2, hv2, hn2⟩ := lookupErrorOnFailure_findVspace h3
      have es2' := es2.symm
      subst es2'
      obtain ⟨hne, h5⟩ := whenE_ok h4
      have hpt : a2 = pt := by simpa using hne
      subst hpt
      unfold checkVpAlignment at h5
      obtain ⟨-, h6⟩ := unlessE_ok h5
      obtain ⟨a3, s3, h6', h7⟩ := bindE_ok h6
      obtain ⟨ea3, es3⟩ := returnOk_ok h6'
      have es3' := es3.symm
      subst es3'
      subst ea3
      cases md with
      | none =>
        dsimp only at h7
        obtain ⟨a4, s4, h8, h9⟩ := bindE_ok h7
        obtain ⟨-, es4⟩ := returnOk_ok h8
        have es4' := es4.symm
        subst es4'
        obtain ⟨-, h10⟩ := whenE_ok h9
        obtain ⟨a5, s5, h11, h12⟩ := bindE_ok h10
        obtain ⟨hl5, es5⟩ := getsThe_memV (liftE_ok h11)
        have es5' := es5.symm
        subst es5'
        obtain ⟨hlev, h13⟩ := unlessE_ok h12
        obtain ⟨a6, s6, h14, h15⟩ := bindE_ok h13
        obtain ⟨ea6, es6⟩ := returnOk_ok h14
        have es6' := es6.symm
        subst es6'
        subst ea6
        obtain ⟨a7, s7, h16, h17⟩ := bindE_ok h15
        obtain ⟨ea7, es7⟩ := returnOk_ok h16
        have es7' := es7.symm
        subst es7'
        subst ea7
        obtain ⟨a8, s8, h18, h19⟩ := bindE_ok h17
        obtain ⟨ea8, es8⟩ := returnOk_ok h18
        have es8' := es8.symm
        subst es8'
        subst ea8
        obtain ⟨e8, es9⟩ := returnOk_ok h19
        refine ⟨es9, hl.2, p, R, sz, dev, none, asid, the args[0]?, a2, v0, a5.1, a5.2, rfl, hvc, hv2, hn2, hl5,
          hlev, the args[1]?, the args[2]?, ?_⟩
        rw [e8]
      | some am =>
        obtain ⟨asid', vaddr'⟩ := am
        dsimp only at h7
        obtain ⟨-, h8⟩ := whenE_ok h7
        obtain ⟨-, h9⟩ := whenE_ok h8
        obtain ⟨a5, s5, h11, h12⟩ := bindE_ok h9
        obtain ⟨hl5, es5⟩ := getsThe_memV (liftE_ok h11)
        have es5' := es5.symm
        subst es5'
        obtain ⟨hlev, h13⟩ := unlessE_ok h12
        obtain ⟨a6, s6, h14, h15⟩ := bindE_ok h13
        obtain ⟨ea6, es6⟩ := returnOk_ok h14
        have es6' := es6.symm
        subst es6'
        subst ea6
        obtain ⟨a7, s7, h16, h17⟩ := bindE_ok h15
        obtain ⟨ea7, es7⟩ := returnOk_ok h16
        have es7' := es7.symm
        subst es7'
        subst ea7
        obtain ⟨a8, s8, h18, h19⟩ := bindE_ok h17
        obtain ⟨ea8, es8⟩ := returnOk_ok h18
        have es8' := es8.symm
        subst es8'
        subst ea8
        obtain ⟨e8, es9⟩ := returnOk_ok h19
        refine ⟨es9, hl.2, p, R, sz, dev, some (asid', vaddr'), asid, the args[0]?, a2, v0, a5.1, a5.2, rfl, hvc, hv2, hn2,
          hl5, hlev, the args[1]?, the args[2]?, ?_⟩
        rw [e8]
    · rw [if_neg hl] at h
      exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | _ => exact (fail_no (liftE_ok h)).elim

/-- **What a successful page-table map decode names** (l4v `decode_pt_inv_map`): an unmapped page-table cap, the VSpace
root cap (the first extra cap), the slot found, and that it is an invalid entry below page level. -/
theorem decodePtInvMap_facts {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodePtInvMap label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    s' = σ ∧ 0 < ex.length ∧ ∃ p t asid vaddr pt v0 level slot,
      cap = .pageTableCap p t none ∧ (the ex[0]?).1 = .archObjectCap (.pageTableCap pt .vsRootPtT (some (asid, v0))) ∧
      vspaceForAsid asid σ = some pt ∧ (∀ e, σ.kheap pt ≠ some (.archObj (.ext e))) ∧
      ptLookupSlot pt vaddr (ptesOf σ) = some (level, slot) ∧ ptesOf σ (levelType level) slot = some .invalidPTE ∧
      ptBitsLeft level ≠ pageBits ∧
      inv = .invokePageTable (.pageTableMap (.pageTableCap p t (some (asid, vaddr &&& ~~~(mask (ptBitsLeft level)))))
        cte (.pageTablePTE (ppnFromPptr p)) slot level) := by
  unfold decodePtInvMap at h
  cases cap with
  | pageTableCap p t md =>
    dsimp only at h
    by_cases hl : args.length > 1 ∧ ex.length > 0
    · rw [if_pos hl] at h
      obtain ⟨hmd, h1⟩ := whenE_ok h
      have hmd' : md = none := by simpa using hmd
      subst hmd'
      obtain ⟨a1, s1, h2, h3⟩ := bindE_ok h1
      obtain ⟨es1, ⟨pt, asid, v0, hvc, ea1⟩⟩ := checkVspaceRoot_ok h2
      have es1' := es1.symm
      subst es1'
      subst ea1
      obtain ⟨-, h4⟩ := whenE_ok h3
      obtain ⟨a2, s2, h5, h6⟩ := bindE_ok h4
      obtain ⟨es2, hv2, hn2⟩ := lookupErrorOnFailure_findVspace h5
      have es2' := es2.symm
      subst es2'
      obtain ⟨hne, h7⟩ := whenE_ok h6
      have hpt : a2 = pt := by simpa using hne
      subst hpt
      obtain ⟨a3, s3, h8, h9⟩ := bindE_ok h7
      obtain ⟨hl3, es3⟩ := getsThe_memV (liftE_ok h8)
      have es3' := es3.symm
      subst es3'
      obtain ⟨a4, s4, h10, h11⟩ := bindE_ok h9
      obtain ⟨hl4, es4⟩ := getPte_mem (liftE_ok h10)
      have es4' := es4.symm
      subst es4'
      obtain ⟨hnot, h12⟩ := whenE_ok h11
      have hold : a4 = .invalidPTE := by
        by_contra hne4
        exact hnot (Or.inr hne4)
      have hbits : ptBitsLeft a3.1 ≠ pageBits := fun e => hnot (Or.inl e)
      obtain ⟨a5, s5, h13, h14⟩ := bindE_ok h12
      obtain ⟨ea5, es5⟩ := returnOk_ok h13
      have es5' := es5.symm
      subst es5'
      subst ea5
      obtain ⟨a6, s6, h15, h16⟩ := bindE_ok h14
      obtain ⟨ea6, es6⟩ := returnOk_ok h15
      have es6' := es6.symm
      subst es6'
      subst ea6
      obtain ⟨e7, es7⟩ := returnOk_ok h16
      refine ⟨es7, hl.2, p, t, asid, _, a2, v0, a3.1, a3.2, rfl, hvc, hv2, hn2, hl3, ?_, hbits, ?_⟩
      · rw [← hold]; exact hl4
      · rw [e7]
    · rw [if_neg hl] at h
      exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | _ => exact (fail_no (liftE_ok h)).elim

/-- **The frame decoder's outcomes** (l4v `decode_frame_invocation`): unmap, get-address, flush, or a page map (whose
facts are `decodeFrInvMap_facts`). -/
theorem decodeFrameInvocation_cases {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeFrameInvocation label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    inv = .invokePage (.pageUnmap cap cte) ∨ (∃ ptr, inv = .invokePage (.pageGetAddr ptr)) ∨
      (∃ t s e ps sp a, inv = .invokePage (.pageFlush t s e ps sp a)) ∨
      (Except.ok inv, s') ∈ ((decodeFrInvMap label args cte cap ex : SEMonad Z ArchInvocation) σ).1 := by
  unfold decodeFrameInvocation at h
  by_cases h1 : invocationType label = .archInvocationLabel .armPageMap
  · rw [if_pos h1] at h
    exact Or.inr (Or.inr (Or.inr h))
  · rw [if_neg h1] at h
    by_cases h2 : invocationType label = .archInvocationLabel .armPageUnmap
    · rw [if_pos h2] at h
      exact Or.inl (returnOk_ok h).1
    · rw [if_neg h2] at h
      by_cases h3 : invocationType label = .archInvocationLabel .armPageGetAddress
      · rw [if_pos h3] at h
        exact Or.inr (Or.inl ⟨_, (returnOk_ok h).1⟩)
      · rw [if_neg h3] at h
        by_cases h4 : isPageFlushLabel (invocationType label)
        · rw [if_pos h4] at h
          exact Or.inr (Or.inr (Or.inl (decodeFrInvFlush_shape h)))
        · rw [if_neg h4] at h
          exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

/-- **The page-table decoder's outcomes** (l4v `decode_page_table_invocation`): unmap, or a page-table map. -/
theorem decodePageTableInvocation_cases {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodePageTableInvocation label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    inv = .invokePageTable (.pageTableUnmap cap cte) ∨
      (Except.ok inv, s') ∈ ((decodePtInvMap label args cte cap ex : SEMonad Z ArchInvocation) σ).1 := by
  unfold decodePageTableInvocation at h
  by_cases h1 : invocationType label = .archInvocationLabel .armPageTableMap
  · rw [if_pos h1] at h
    exact Or.inr h
  · rw [if_neg h1] at h
    by_cases h2 : invocationType label = .archInvocationLabel .armPageTableUnmap
    · rw [if_pos h2] at h
      obtain ⟨a1, s1, -, h3⟩ := bindE_ok h
      obtain ⟨-, h4⟩ := unlessE_ok h3
      exact Or.inl (returnOk_ok h4).1
    · rw [if_neg h2] at h
      exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

end

end Fl4ProofsA64.P4
