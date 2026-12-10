/-
P4 (DESIGN.md §9), S4b, AArch64: **what the ASID-control (MakePool) and ASID-pool (assign) decoders return**
(l4v `decode_asid_control_invocation`, `decode_asid_pool_invocation`).

* `decodeAsidControl_facts`: an ok outcome leaves the state alone; the extra caps are a free untyped page `(untypedCap false p
  pageBits fi, parent)` and a root CNode cap; the destination slot (`lookupTargetSlot` in the root, `ensureEmpty`) is in the
  subject's objects; the invocation is `makePool p dest parent (free <<< asidLowBits)`.
* `decodeAsidPool_facts`: an ok outcome leaves the state alone; the first extra cap is an unmapped Stage-1 root cap
  `(pageTableCap _ vsRootPtT none, slot)`; the ASID table names the pool at the cap's high ASID bits; the invocation is
  `assign (offset + base) pool slot` with a free `offset` and `offset + base ≠ 0`.
No premises. New module.
-/
import Fl4ProofsA64.P4.AcVsDec1
import Fl4ProofsA64.P4.AcDecodeIrq
import Fl4ProofsA64.P4.AcFinRec
import Fl4ProofsA64.P4.AcVsPool

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

theorem bindE_throw_no {ε α β : Type} {σ : State Unit} {e : ε} {f : α → NonDetE (State Unit) ε β} {b : β}
    {s' : State Unit} (h : (Except.ok b, s') ∈ ((NonDetE.throwError e >>= f : NonDetE (State Unit) ε β) σ).1) :
    False := by
  rcases bindE_mem h with ⟨a, s1, h1, -⟩ | ⟨e', s1, -, h2⟩
  · exact absurd (Prod.mk.inj (throwE_mem h1)).1 (by intro x; cases x)
  · exact absurd (Prod.mk.inj h2).1 (by intro x; cases x)

theorem throwE_mem' {ε β : Type} {σ : State Unit} {e : ε} {b : β} {s' : State Unit}
    (h : (Except.ok b, s') ∈ ((NonDetE.throwError e : NonDetE (State Unit) ε β) σ).1) : False :=
  absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

theorem decodeAsidControl_facts {σ : State Unit} (hp : PasRefined aag σ) {label : Data} {args : List Data}
    {cte : CslotPtr} {cap : ArchCap} {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {s' : State Unit}
    (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (h : (Except.ok inv, s') ∈ ((decodeAsidControlInvocation label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ p fi parent rootCap rootSlot rest dest, ∃ free : AsidHighIndex,
      ex = (.untypedCap false p pageBits fi, parent) :: (rootCap, rootSlot) :: rest ∧ aag.objAbs dest.1 = aag.subject ∧
      inv = .invokeASIDControl (.makePool p dest parent ((ucast asidRepLen free : Asid) <<< asidLowBits)) := by
  unfold decodeAsidControlInvocation at h
  by_cases hl : invocationType label = .archInvocationLabel .armASIDControlMakePool
  swap
  · rw [if_neg hl] at h
    exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  rw [if_pos hl] at h
  by_cases hlen : args.length > 1 ∧ ex.length > 1
  swap
  · rw [if_neg hlen] at h
    exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  rw [if_pos hlen] at h
  obtain ⟨c0, c1, rest, hex⟩ : ∃ c0 c1 rest, ex = c0 :: c1 :: rest := by
    rcases ex with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨c0, c1, rest, rfl⟩
  subst hex
  obtain ⟨u, ps⟩ := c0
  obtain ⟨rc, rs⟩ := c1
  have hroot : HeldOwned aag σ rc := hx (rc, rs) (by simp)
  simp only [the, List.getElem?_cons_zero, List.getElem?_cons_succ] at h
  obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
  have hs1 : s1 = σ := (Prod.mk.inj (liftE_ok h1)).2
  rw [hs1] at h2
  have h3 := bindE_ret h2
  obtain ⟨-, h5⟩ := whenE_ok h3
  obtain ⟨a3, s3, h6, h7⟩ := bindE_ok h5
  have hs3 : s3 = σ := (selectExt_inv (liftE_ok h6)).2
  rw [hs3] at h7
  have h8 := bindE_ret h7
  cases u with
  | untypedCap dev p n fi =>
    cases dev with
    | true => exact (bindE_throw_no h8).elim
    | false =>
      dsimp only at h8
      have h9 := bindE_ret h8
      by_cases hn : n = pageBits
      · rw [if_pos hn] at h9
        obtain ⟨a4, s4, h10, h11⟩ := bindE_ok h9
        obtain ⟨u5, s5, h12, h13⟩ := bindE_ok h10
        have hs5 : s5 = σ := (Prod.mk.inj (liftE_ok h12)).2
        rw [hs5] at h13
        obtain ⟨-, hs4⟩ := whenE_throw_ok h13
        rw [hs4] at h11
        have h11' := bindE_ret h11
        have hcps : ∀ c ∈ [rc], HeldOwned aag σ c := fun c hc => by
          rw [List.mem_singleton] at hc; subst hc; exact hroot
        obtain ⟨dest, hdo, hrest⟩ := irqIssue_tail (cps := [rc]) hp hcps (by simp) h11'
        obtain ⟨ei, es⟩ := returnOk_ok hrest
        subst hn
        exact ⟨es, p, fi, ps, rc, rs, rest, dest, _, rfl, hdo, by rw [ei]⟩
      · rw [if_neg hn] at h9
        exact (bindE_throw_no h9).elim
  | _ => exact (bindE_throw_no h8).elim

theorem decodeAsidPool_facts {σ : State Unit} {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {inv : ArchInvocation} {s' : State Unit}
    (h : (Except.ok inv, s') ∈ ((decodeAsidPoolInvocation label args cte cap ex : SEMonad Unit ArchInvocation) σ).1) :
    s' = σ ∧ ∃ ptp ptSlot rest, ∃ offset : AsidLowIndex,
      ex = (.archObjectCap (.pageTableCap ptp .vsRootPtT none), ptSlot) :: rest ∧
      asidTable σ (asidHighBitsOf cap.acapAsidBase) = some cap.acapObj ∧
      (ucast asidRepLen offset : Asid) + cap.acapAsidBase ≠ 0 ∧
      inv = .invokeASIDPool (.assign ((ucast asidRepLen offset : Asid) + cap.acapAsidBase) cap.acapObj ptSlot) := by
  unfold decodeAsidPoolInvocation at h
  by_cases hl : invocationType label = .archInvocationLabel .armASIDPoolAssign
  swap
  · rw [if_neg hl] at h
    exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  rw [if_pos hl] at h
  by_cases hlen : ex.length > 0
  swap
  · rw [if_neg hlen] at h
    exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  rw [if_pos hlen] at h
  obtain ⟨c0, rest, hex⟩ : ∃ c0 rest, ex = c0 :: rest := by
    rcases ex with _ | ⟨c0, rest⟩
    · simp at hlen
    · exact ⟨c0, rest, rfl⟩
  subst hex
  obtain ⟨ptCap, ptSlot⟩ := c0
  simp only [the, List.getElem?_cons_zero] at h
  cases ptCap with
  | archObjectCap ac =>
    cases ac with
    | pageTableCap ptp ty md =>
      cases ty with
      | normalPtT => exact (throwE_mem' h).elim
      | vsRootPtT =>
        cases md with
        | some m => exact (throwE_mem' h).elim
        | none =>
          obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
          have e1 : (a1, s1) = (asidTable σ, σ) := liftE_ok h1
          obtain ⟨ha1, hs1⟩ := Prod.mk.inj e1
          rw [hs1] at h2
          subst ha1
          have h3 := bindE_ret h2
          obtain ⟨hne1, h4⟩ := whenE_ok h3
          obtain ⟨hne2, h5⟩ := whenE_ok h4
          obtain ⟨a6, s6, h6, h7⟩ := bindE_ok h5
          have hs6 : s6 = σ := (getAsidPool_mem (liftE_ok h6)).2
          rw [hs6] at h7
          have h8 := bindE_ret h7
          obtain ⟨hne3, h9⟩ := whenE_ok h8
          obtain ⟨a10, s10, h10, h11⟩ := bindE_ok h9
          have e10 := selectExt_inv (liftE_ok h10)
          have hs10 : s10 = σ := e10.2
          rw [hs10] at h11
          obtain ⟨ei, es⟩ := returnOk_ok h11
          refine ⟨es, ptp, ptSlot, rest, a10, rfl, ?_, e10.1.2, by rw [ei]⟩
          cases hq : asidTable σ (asidHighBitsOf cap.acapAsidBase) with
          | none => exact absurd hq hne1
          | some q =>
            rw [hq] at hne2
            have e := not_not.1 hne2
            simp only [the] at e
            rw [e]
    | _ => exact (throwE_mem' h).elim
  | _ => exact (throwE_mem' h).elim

end

end Fl4ProofsA64.P4
