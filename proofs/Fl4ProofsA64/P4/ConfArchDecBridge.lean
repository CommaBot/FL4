/-
P4 (DESIGN.md §9), confidentiality **C9: from the architecture decoder's outcome to the seven architecture arms of `c7Pre`**
(page-table map / unmap, page map / unmap, ASID control, ASID pool).

The facts are the integrity side's (`archDecode_vs_ok`, at `State Unit`), reached through `ConfArchDecTrunc`; the
preconditions of `c7Pre` are read off them at `DetExt`.

Premises: **[P] `ArchEntryA (trunc σ)`**, the integrity side's syscall-entry record (`JStage3EntryA` for some store), and
**[P]** the Stage-2 width `s2IpaBits = 40`; `PolicyWfNI`, `PasRefined`, the current thread is the subject's, and the invoked
and extra caps are held by the subject. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfArchDecTrunc
import Fl4ProofsA64.P4.ConfHandleInvC7
import Fl4ProofsA64.P4.ConfArchInvBridge
import Fl4ProofsA64.P4.ConfTruncRd
import Fl4ProofsA64.P4.AcArchSpecS3b
import Fl4ProofsA64.P4.AcVsVcpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- The architecture caps whose invocations the seven arms come from. -/
def DecVsCap : ArchCap → Prop
  | .pageTableCap .. | .frameCap .. | .asidControlCap | .asidPoolCap .. => True
  | _ => False

/-- A successful `DetExt` decode of such a cap is, truncated, a successful `Unit` decode. -/
theorem archDecode_trunc {label : Data} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {σ s' : State DetExt} (hk : DecVsCap cap)
    (h : (Except.ok i, s') ∈ ((archDecodeInvocation label args xSlot cte cap ex : SEMonad DetExt ArchInvocation) σ).1) :
    (Except.ok i, trunc s') ∈ ((archDecodeInvocation label args xSlot cte cap ex : SEMonad Unit ArchInvocation) (trunc σ)).1 := by
  have key : TSX (archDecodeInvocation label args xSlot cte cap ex : SEMonad DetExt ArchInvocation)
      (archDecodeInvocation label args xSlot cte cap ex) := by
    unfold archDecodeInvocation
    cases cap with
    | pageTableCap p t m =>
      cases t
      · exact (by dsimp only; exact tsx_decodeVspaceInvocation _ _ _ _ _)
      · exact (by dsimp only; exact tsx_decodePageTableInvocation _ _ _ _ _)
    | frameCap => exact (by dsimp only; exact tsx_decodeFrameInvocation _ _ _ _ _)
    | asidControlCap => exact (by dsimp only; exact tsx_decodeAsidControlInvocation _ _ _ _ _)
    | asidPoolCap => exact (by dsimp only; exact tsx_decodeAsidPoolInvocation _ _ _ _ _)
    | _ => exact hk.elim
  obtain ⟨b, rfl, hb⟩ := key σ _ s' h
  exact hb

/-- An unmap the decoder returns carries the invoked frame or page-table cap. -/
theorem archDecode_unmap_shape {label : Data} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {σ s' : State Unit} (hk : DecVsCap cap)
    (h : (Except.ok i, s') ∈ ((archDecodeInvocation label args xSlot cte cap ex : SEMonad Unit ArchInvocation) σ).1)
    (hctl : cap = .asidControlCap → ∃ j, i = .invokeASIDControl j)
    (hpool : ∀ p b, cap = .asidPoolCap p b → ∃ j, i = .invokeASIDPool j) :
    (∀ c ct, i = .invokePage (.pageUnmap c ct) → c.isFrameCap = true) ∧
    (∀ c ct, i = .invokePageTable (.pageTableUnmap c ct) → c.isPageTableCap = true) := by
  unfold archDecodeInvocation at h
  cases cap with
  | pageTableCap p t m =>
    cases t with
    | vsRootPtT =>
      dsimp only at h
      unfold decodeVspaceInvocation at h
      split at h
      · have f := decodeVsInvFlush_shape h
        exact ⟨fun c ct e => (by rw [e] at f; exact f.elim), fun c ct e => (by rw [e] at f; exact f.elim)⟩
      · exact absurd (Prod.mk.inj (throwE_mem h)).1 (by intro x; cases x)
    | normalPtT =>
      dsimp only at h
      rcases decodePageTableInvocation_cases h with e | e
      · refine ⟨fun c ct e' => (by rw [e] at e'; cases e'), fun c ct e' => ?_⟩
        rw [e] at e'; cases e'; rfl
      · obtain ⟨-, -, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hinv⟩ := decodePtInvMap_facts e
        exact ⟨fun c ct e' => (by rw [hinv] at e'; cases e'), fun c ct e' => (by rw [hinv] at e'; cases e')⟩
  | frameCap p R sz d m =>
    dsimp only at h
    rcases decodeFrameInvocation_cases h with e | ⟨q, e⟩ | ⟨t, s, en, ps, sp, a, e⟩ | e
    · refine ⟨fun c ct e' => ?_, fun c ct e' => (by rw [e] at e'; cases e')⟩
      rw [e] at e'; cases e'; rfl
    · exact ⟨fun c ct e' => (by rw [e] at e'; cases e'), fun c ct e' => (by rw [e] at e'; cases e')⟩
    · exact ⟨fun c ct e' => (by rw [e] at e'; cases e'), fun c ct e' => (by rw [e] at e'; cases e')⟩
    · obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, _, _, hinv⟩ := decodeFrInvMap_facts e
      exact ⟨fun c ct e' => (by rw [hinv] at e'; cases e'), fun c ct e' => (by rw [hinv] at e'; cases e')⟩
  | asidControlCap =>
    obtain ⟨j, e⟩ := hctl rfl
    exact ⟨fun c ct e' => (by rw [e] at e'; cases e'), fun c ct e' => (by rw [e] at e'; cases e')⟩
  | asidPoolCap p b =>
    obtain ⟨j, e⟩ := hpool p b rfl
    exact ⟨fun c ct e' => (by rw [e] at e'; cases e'), fun c ct e' => (by rw [e] at e'; cases e')⟩
  | _ => exact hk.elim

/-- **The seven arms' `c7Pre` from the integrity side's `VsArchInvOk`** at the truncated state. -/
theorem c7Pre_of_vsOk (l : L) {σ : State DetExt} {i : ArchInvocation} (hn : PolicyWfNI aag) (hp : PasRefined aag σ)
    (hroot : RootAlignedA σ) (ok : VsArchInvOk aag (trunc σ) i)
    (hfr : ∀ c ct, i = .invokePage (.pageUnmap c ct) → c.isFrameCap = true)
    (hpt : ∀ c ct, i = .invokePageTable (.pageTableUnmap c ct) → c.isPageTableCap = true)
    {P : State DetExt → Prop} (hP : c7Pre aag l (.invokeArchObject i) = some P) : P σ := by
  unfold c7Pre at hP
  split at hP <;> rename_i heq <;> first | (cases hP; done) | (cases heq; done) | (cases heq; obtain rfl := Option.some.inj hP)
  · have u : UnmapInvOk aag σ _ _ := ok.1
    have hc := hpt _ _ rfl
    exact ⟨canRead_of_owned u.1, fun a v hm => ⟨u.unmapOk (Or.inr hc) hp hroot a v hm,
      canRead_of_owned (u.tableOwned hc hp), ok.2 (by rw [hm]; simp)⟩⟩
  · have mp : MapInvOk aag (trunc σ) _ _ _ _ _ := ok
    exact ⟨canRead_of_owned mp.1, canRead_of_owned mp.2.2.1⟩
  · have u : UnmapInvOk aag σ _ _ := ok
    exact ⟨canRead_of_owned u.1, fun a v hm => u.unmapOk (Or.inl (hfr _ _ rfl)) hp hroot a v hm⟩
  · have mp : MapInvOk aag (trunc σ) _ _ _ _ _ := ok
    exact ⟨canRead_of_owned mp.1, canRead_of_owned mp.2.2.1⟩
  · have ac : AsidCtlInvOk aag (trunc σ) (.makePool _ _ _ _) := ok
    obtain ⟨-, hreg, hpar, hsl, -⟩ := ac
    have hfr := hreg _ le_rfl (by have := Nat.two_pow_pos pageBits; omega)
    exact ⟨canRead_of_owned hpar, canRead_of_owned hsl, canRead_of_owned hfr, hpar.trans hsl.symm, CdtLab.ofPas hp hn⟩
  · have ap : AsidPoolInvOk aag (trunc σ) (.assign _ _ _) := ok
    obtain ⟨acap, h1, -, -, -, hpo⟩ := ap
    exact ⟨canRead_of_owned h1, canRead_of_owned hpo.own⟩

/-- **C9: the architecture decoder's outcome satisfies its `c7Pre` arm.** -/
theorem c7Pre_of_archDecode (l : L) {σ s' : State DetExt} (E : ArchEntryA (trunc σ))
    (hI : fl4A64Platform.s2IpaBits = 40) (hn : PolicyWfNI aag) (hp : PasRefined aag σ)
    (hown : aag.objAbs σ.curThread = aag.subject) {label : Data} {args : List Data} {xSlot : CapRef} {cte : CslotPtr}
    {cap : ArchCap} {ex : List (Cap × CslotPtr)} {i : ArchInvocation} (hk : DecVsCap cap)
    (hc : HeldAt aag (trunc σ) cte (.archObjectCap cap)) (hex : ∀ c ∈ ex, HeldAt aag (trunc σ) c.2 c.1)
    (h : (Except.ok i, s') ∈ ((archDecodeInvocation label args xSlot cte cap ex : SEMonad DetExt ArchInvocation) σ).1)
    {P : State DetExt → Prop} (hP : c7Pre aag l (.invokeArchObject i) = some P) : P σ := by
  obtain ⟨S, st, Law, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E', Rp, Bf, stack, κ, n, s0, a, m, X⟩ := E
  have ht := archDecode_trunc hk h
  have hpu : PasRefined aag (trunc σ) := pasRefined_trunc.2 hp
  have hroot := rootAligned_of_entry X
  have ctl : ∀ {label args cte ex inv s'}, HeldAt aag (trunc σ) cte (.archObjectCap .asidControlCap) →
      (∀ c ∈ ex, HeldAt aag (trunc σ) c.2 c.1) →
      (Except.ok inv, s') ∈ ((decodeAsidControlInvocation label args cte .asidControlCap ex : SEMonad Unit ArchInvocation) (trunc σ)).1 →
      ∃ j, inv = .invokeASIDControl j ∧ VsArchInvOk aag (trunc σ) inv := fun hc' hx' hm => by
    obtain ⟨-, j, e, ok⟩ := decodeAsidControl_ok X hpu hown hc' hx' hm
    exact ⟨j, e, by rw [e]; exact ok⟩
  have pool : ∀ {label args cte p b ex inv s'}, HeldAt aag (trunc σ) cte (.archObjectCap (.asidPoolCap p b)) →
      (∀ c ∈ ex, HeldAt aag (trunc σ) c.2 c.1) →
      (Except.ok inv, s') ∈ ((decodeAsidPoolInvocation label args cte (.asidPoolCap p b) ex : SEMonad Unit ArchInvocation) (trunc σ)).1 →
      ∃ j, inv = .invokeASIDPool j ∧ VsArchInvOk aag (trunc σ) inv := fun hc' hx' hm => by
    obtain ⟨-, j, e, ok⟩ := decodeAsidPool_ok X hpu (poolBase_of_entry X.toJStage3A hc'.holder hc'.cap) hc' hx' hm
    exact ⟨j, e, by rw [e]; exact ok⟩
  have ok : VsArchInvOk aag (trunc σ) i := archDecode_vs_ok hpu hroot (fun _ _ _ => lvUniq_of_entry X hI)
    (fun _ _ hh => unmTbl_of_entry X hI hh.holder hh.cap) (fun _ _ _ _ _ hh => ptCapAligned_of_entry X hh.holder hh.cap)
    (fun hc' hx' hm => (ctl hc' hx' hm).choose_spec.2) (fun hc' hx' hm => (pool hc' hx' hm).choose_spec.2)
    (fun hm => (decodeVcpuInvocation_shape hm).ok) hc hex ht
  have sh := archDecode_unmap_shape hk ht
    (fun e => by subst e; exact (ctl (label := label) (args := args) hc hex ht).imp fun _ h => h.1)
    (fun p b e => by subst e; exact (pool (label := label) (args := args) hc hex ht).imp fun _ h => h.1)
  exact c7Pre_of_vsOk l hn hp hroot ok sh.1 sh.2 hP

end

end Fl4ProofsA64.P4
