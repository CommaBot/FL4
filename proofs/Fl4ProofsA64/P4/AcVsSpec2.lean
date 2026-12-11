/-
P4 (DESIGN.md §9), S4b, AArch64: **the cache-maintenance decoders return flushes** (`FlushShape`), the part of the
`spec` arm of `fl4ArchDecodeInvocation` that needs no premise (`VsArchInvOk` of a flush / get-address / VSpace flush is
`True`). No premises.
-/
import Fl4ProofsA64.P4.AcVsDec1

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- A flush: nothing the VSpace proof needs. -/
def FlushShape : ArchInvocation → Prop
  | .invokeVSpace _ => True
  | .invokePage (.pageFlush ..) => True
  | _ => False

theorem FlushShape.ok {σ : State Z} {inv : ArchInvocation} (h : FlushShape inv) : VsArchInvOk aag σ inv := by
  rcases inv with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
  all_goals first | trivial | (rename_i i; cases i <;> first | trivial | exact h.elim)

theorem fl4VsFlushFrame_shape {label start e : Data} {vs : ObjRef} {asid : Asid} {fi : Option (VMPageSize × PTE)}
    {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((fl4VsFlushFrame label start e vs asid fi : SEMonad Z ArchInvocation) σ).1) :
    FlushShape inv := by
  unfold fl4VsFlushFrame at h
  cases fi with
  | none => rw [(returnOk_ok h).1]; trivial
  | some r =>
    obtain ⟨sz, pte⟩ := r
    dsimp only at h
    split_ifs at h with h1 h2
    · exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
    · exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
    · rw [(returnOk_ok h).1]; trivial

theorem fl4FrFlushFrame_shape {label start e : Data} {p : ObjRef} {sz : VMPageSize} {va : VSpaceRef} {vs : ObjRef}
    {asid : Asid} {fi : Option (VMPageSize × PTE)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((fl4FrFlushFrame label start e p sz va vs asid fi : SEMonad Z ArchInvocation) σ).1) :
    FlushShape inv := by
  unfold fl4FrFlushFrame at h
  cases fi with
  | none => exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | some r =>
    obtain ⟨sz', pte⟩ := r
    dsimp only at h
    split_ifs at h with h1 h2
    · exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
    · rw [(returnOk_ok h).1]; trivial
    · exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)

theorem decodeFl4VsInvFlush_shape {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeFl4VsInvFlush label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    FlushShape inv := by
  unfold decodeFl4VsInvFlush at h
  cases cap with
  | pageTableCap p t m =>
    cases t with
    | normalPtT => exact (fail_no (liftE_ok h)).elim
    | vsRootPtT =>
      dsimp only at h
      by_cases hl : args.length > 1
      · rw [if_pos hl] at h
        obtain ⟨-, h1⟩ := whenE_ok h
        obtain ⟨-, h2⟩ := whenE_ok h1
        obtain ⟨a3, s3, -, h3⟩ := bindE_ok h2
        obtain ⟨a4, s4, -, h4⟩ := bindE_ok h3
        obtain ⟨-, h5⟩ := whenE_ok h4
        obtain ⟨a6, s6, -, h6⟩ := bindE_ok h5
        exact fl4VsFlushFrame_shape h6
      · rw [if_neg hl] at h
        exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | _ => exact (fail_no (liftE_ok h)).elim

theorem decodeFl4FrInvFlush_shape {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeFl4FrInvFlush label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    FlushShape inv := by
  unfold decodeFl4FrInvFlush at h
  cases cap with
  | frameCap p R sz d m =>
    dsimp only at h
    by_cases hl : args.length > 1
    · rw [if_pos hl] at h
      cases m with
      | none =>
        obtain ⟨a1, s1, h1, -⟩ := bindE_ok h
        exact absurd (Prod.mk.inj (throwE_mem h1)).1 (by intro x; cases x)
      | some av =>
        obtain ⟨asid, v⟩ := av
        dsimp only at h
        by_cases a0 : asid = 0
        · rw [if_pos a0] at h
          obtain ⟨a1, s1, h1, -⟩ := bindE_ok h
          exact absurd (Prod.mk.inj (throwE_mem h1)).1 (by intro x; cases x)
        · rw [if_neg a0] at h
          obtain ⟨a1, s1, -, h2⟩ := bindE_ok h
          obtain ⟨-, h3⟩ := whenE_ok h2
          obtain ⟨-, h4⟩ := whenE_ok h3
          obtain ⟨a5, s5, -, h5⟩ := bindE_ok h4
          obtain ⟨a6, s6, -, h6⟩ := bindE_ok h5
          exact fl4FrFlushFrame_shape h6
    · rw [if_neg hl] at h
      exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | _ => exact (fail_no (liftE_ok h)).elim

theorem decodeVsInvFlush_shape {label : Data} {args : List Data} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {σ : State Z} {inv : ArchInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeVsInvFlush label args cte cap ex : SEMonad Z ArchInvocation) σ).1) :
    FlushShape inv := by
  unfold decodeVsInvFlush at h
  cases cap with
  | pageTableCap p t m =>
    cases t with
    | normalPtT => exact (fail_no (liftE_ok h)).elim
    | vsRootPtT =>
      dsimp only at h
      by_cases hl : args.length > 1
      · rw [if_pos hl] at h
        obtain ⟨-, h1⟩ := whenE_ok h
        obtain ⟨-, h2⟩ := whenE_ok h1
        obtain ⟨a3, s3, -, h3⟩ := bindE_ok h2
        obtain ⟨a4, s4, -, h4⟩ := bindE_ok h3
        obtain ⟨-, h5⟩ := whenE_ok h4
        obtain ⟨a6, s6, -, h6⟩ := bindE_ok h5
        cases a6 with
        | none => rw [(returnOk_ok h6).1]; trivial
        | some r =>
          obtain ⟨sz, pa⟩ := r
          dsimp only at h6
          obtain ⟨a7, s7, -, h7⟩ := bindE_ok h6
          obtain ⟨a8, s8, -, h8⟩ := bindE_ok h7
          obtain ⟨a9, s9, -, h9⟩ := bindE_ok h8
          obtain ⟨-, h10⟩ := whenE_ok h9
          obtain ⟨a11, s11, -, h11⟩ := bindE_ok h10
          obtain ⟨-, h12⟩ := whenE_ok h11
          rw [(returnOk_ok h12).1]; trivial
      · rw [if_neg hl] at h
        exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
  | _ => exact (fail_no (liftE_ok h)).elim

end

end Fl4ProofsA64.P4
