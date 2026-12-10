/-
P4 (DESIGN.md §9), X2, x86: **what a performed invocation's reply needs** (`perform_reply_ok`): the returned words fit the message registers
(at most four), **or** the thread `t` still has its IPC-buffer facts (`BufFactsA`) afterwards. Two invocations return more than four words:
`TCBReadRegisters` (up to the whole register set) and `TCBGetBreakpoint` (five); the second changes no state, the first only suspends
the source, which is not `t` (`hro`, from the decoder), and reads its registers. No premises.
(It replaces the premise "every reply is at most four words", which is false on x86.)
-/
import Fl4Proofs.P4.AcReplyKernelS3b
import Fl4Proofs.P4.AcIpcXfer
import Fl4Proofs.P4.AcS3bTops
import Fl4Proofs.P3.TcbReadRegsSpec

set_option maxHeartbeats 2000000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {Z : Type} [StateExt Z]

/-- The `getBreakpoint` invocation. -/
def IsGetBp (i : Fl4TcbInvocation) (_ : Unit) : Prop :=
  match i with
  | .getBreakpoint .. => True
  | _ => False

/-- Every word list `m` returns has at most four words. -/
def ShortS (m : SMonad Z (List Data)) : Prop := ∀ σ, ∀ x ∈ (m σ).1, x.1.length ≤ 4

/-- The same for the normal results of an exceptional computation. -/
def ShortE {ε : Type} (m : NonDetE (State Z) ε (List Data)) : Prop :=
  ∀ σ, ∀ x ∈ (m σ).1, ∀ r, x.1 = Except.ok r → r.length ≤ 4

theorem ShortS.pure (l : List Data) (h : l.length ≤ 4) : ShortS (Pure.pure l : SMonad Z (List Data)) :=
  fun σ x hx => by
    have : x = (l, σ) := hx
    rw [this]; exact h

theorem ShortS.bind {α : Type} {m : SMonad Z α} {f : α → SMonad Z (List Data)} (h : ∀ a, ShortS (f a)) :
    ShortS (m >>= f) := fun σ x hx => by
  obtain ⟨y, _, hx'⟩ := hx
  exact h y.1 y.2 x hx'

theorem ShortS.fail : ShortS (NonDet.fail : SMonad Z (List Data)) := fun σ x hx => absurd hx (by simp [NonDet.fail])

theorem ShortE.returnOk {ε : Type} (l : List Data) (h : l.length ≤ 4) :
    ShortE (NonDetE.returnOk l : NonDetE (State Z) ε (List Data)) := fun σ x hx r hr => by
  have : x = (Except.ok l, σ) := hx
  rw [this] at hr
  cases hr; exact h

theorem ShortE.bind {ε α : Type} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε (List Data)}
    (h : ∀ a, ShortE (f a)) : ShortE (m >>= f) := fun σ x hx r hr => by
  rcases bindE_mem hx with ⟨a, s1, -, g2⟩ | ⟨e, s1, -, g2⟩
  · exact h a s1 x g2 r hr
  · rw [g2] at hr; cases hr

theorem ShortE.liftE {ε : Type} {m : SMonad Z (List Data)} (h : ShortS m) :
    ShortE (NonDetE.liftE m : NonDetE (State Z) ε (List Data)) := fun σ x hx r hr => by
  obtain ⟨a, s', ha, e⟩ := liftE_mem hx
  rw [e] at hr
  cases hr
  exact h σ _ ha

theorem ShortS.select (A : Set (List Data)) (h : ∀ l ∈ A, l.length ≤ 4) : ShortS (NonDet.select A : SMonad Z (List Data)) :=
  fun _ x hx => h x.1 hx.1

macro "short" : tactic => `(tactic|
  repeat' (first
    | exact ShortS.fail
    | exact ShortS.pure _ (by simp [wordsFromTime])
    | exact ShortE.returnOk _ (by simp [wordsFromTime])
    | exact ShortS.select _ (fun l hl => by have e : l = [0] ∨ l = [1] := hl; rcases e with e | e <;> rw [e] <;> exact Nat.le_of_ble_eq_true rfl)
    | refine ShortS.bind (fun _ => ?_)
    | refine ShortE.bind (fun _ => ?_)
    | refine ShortE.liftE ?_
    | split
    | dsimp only))

theorem invokeSchedContext_short (i : SchedContextInvocation) :
    ShortS (invokeSchedContext i : SMonad Z (List Data)) := by
  unfold invokeSchedContext returnConsumed schedContextYieldTo; short

theorem invokeFl4Tcb_short (i : Fl4TcbInvocation) (h : ∀ i', i = i' → ∀ x, ¬ IsGetBp i' x) :
    ShortE (invokeFl4Tcb i : PMonad Z (List Data)) := by
  cases i
  case getBreakpoint => exact (h _ rfl () trivial).elim
  all_goals (unfold invokeFl4Tcb; dsimp only; short)

theorem invokeTcb_short (i : TcbInvocation) (h : ∀ a b c d, i ≠ .readRegisters a b c d) :
    ShortE (invokeTcb i : PMonad Z (List Data)) := by
  cases i with
  | readRegisters => exact absurd rfl (h _ _ _ _)
  | notificationControl t o => cases o <;> (unfold invokeTcb; short)
  | _ => unfold invokeTcb; short

theorem archPerform_short (i : ArchInvocation) : ShortE (archPerformInvocation i : PMonad Z (List Data)) := by
  unfold archPerformInvocation
  cases i with
  | invokePage o =>
    dsimp only
    refine ShortE.liftE ?_
    unfold performPageInvocation
    short
  | invokeIOPort o =>
    dsimp only
    refine ShortE.liftE ?_
    unfold performIoPortInvocation portIn portOut
    short
  | _ =>
    dsimp only
    unfold archNoReturn
    short

theorem fl4ArchPerform_short (i : Fl4ArchInvocation) : ShortE (fl4ArchPerformInvocation i : PMonad Z (List Data)) := by
  cases i with
  | spec j => exact archPerform_short j
  | pml4Flush j => unfold fl4ArchPerformInvocation archNoReturn; short
  | deriveSubframe j => unfold fl4ArchPerformInvocation archNoReturn; short
  | testAndClearAccessed f => unfold fl4ArchPerformInvocation performTestAndClearAccessed; short
  | tdx j => unfold fl4ArchPerformInvocation performTdxInvocation tdxStatus; short
  | frameBatch j => unfold fl4ArchPerformInvocation performFrameBatch performFrameBatchWith; short

/-- **Every invocation but `readRegisters` and `getBreakpoint` returns at most four words.** -/
theorem fl4PerformInvocation_short (block call donate : Bool) (i : Fl4Invocation)
    (hr : ∀ a b c d, i ≠ .invokeTCB (.readRegisters a b c d))
    (hg : ∀ j, i = .invokeFl4TCB j → ∀ x, ¬ IsGetBp j x) :
    ShortE (fl4PerformInvocation block call donate i : PMonad Z (List Data)) := by
  cases i with
  | invokeTCB j =>
    unfold fl4PerformInvocation
    exact invokeTcb_short j (fun a b c d e => hr a b c d (by rw [e]))
  | invokeFl4TCB j =>
    unfold fl4PerformInvocation
    exact invokeFl4Tcb_short j (fun i' e => hg i' (by rw [e]))
  | invokeSchedContext j =>
    unfold fl4PerformInvocation
    exact ShortE.liftE (invokeSchedContext_short j)
  | invokeArchObject j =>
    unfold fl4PerformInvocation
    exact fl4ArchPerform_short j
  | _ => unfold fl4PerformInvocation; short

/-! ## The two long replies -/

/-- `suspend` keeps the IPC-buffer facts of every **other** thread (P3 `pxk_suspend`: it writes no other TCB). -/
theorem suspend_keeps_buf {t' t : ObjRef} (ne : t ≠ t') {σ : State Unit} (h : BufFactsA σ t) {x : Unit × State Unit}
    (hx : x ∈ ((suspend t' : SMonad Unit Unit) σ).1) : BufFactsA x.2 t := by
  obtain ⟨y, hy, al, nw⟩ := h
  exact ⟨y, (Fl4Proofs.P3.Sched.pxk_suspend (p := t') σ x hx).1 t y ne hy, al, nw⟩

/-- A user-context step keeps the buffer facts. -/
theorem BufFactsA.asUser {α : Type} {σ : State Unit} {t src : ObjRef} {f : UserMonad α} {x : α × State Unit}
    (h : BufFactsA σ t) (hx : x ∈ ((Fl4Spec.asUser src f : SMonad Unit α) σ).1) : BufFactsA x.2 t := by
  obtain ⟨tcb, uc', hk, -, hh, -⟩ := asUser_memX hx
  obtain ⟨y, hy, al, nw⟩ := h
  by_cases e : t = src
  · subst e
    rw [hk] at hy; cases hy
    exact ⟨{ tcb with tcbArch := archTcbContextSet uc' tcb.tcbArch }, by rw [hh]; simp, al, nw⟩
  · exact ⟨y, by rw [hh, Function.update_of_ne e]; exact hy, al, nw⟩

/-- **The reply of a performed invocation** (module docstring). -/
theorem perform_reply_ok (block call donate : Bool) (oper : Fl4Invocation) {σp : State Unit} {t : ObjRef}
    (hb : BufFactsA σp t) (hro : ∀ src sus n a, oper = .invokeTCB (.readRegisters src sus n a) → t ≠ src) :
    ∀ y ∈ ((fl4PerformInvocation block call donate oper : PMonad Unit (List Data)) σp).1,
      ∀ rep, y.1 = .ok rep → rep.length ≤ 4 ∨ BufFactsA y.2 t := by
  intro y hy rep hrep
  by_cases hr : ∃ a b c d, oper = .invokeTCB (.readRegisters a b c d)
  · obtain ⟨src, sus, n, ar, rfl⟩ := hr
    right
    unfold fl4PerformInvocation invokeTcb at hy
    obtain ⟨a, s', ha, e⟩ := liftE_mem hy
    obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem ha
    have b1 : BufFactsA s1 t := by
      rcases when_cases h1 with ⟨-, e1⟩ | ⟨-, h1'⟩
      · rw [show s1 = σp from (Prod.mk.inj e1).2]; exact hb
      · exact suspend_keeps_buf (hro _ _ _ _ rfl) hb h1'
    obtain ⟨⟨self, s2⟩, h3, h4⟩ := bind_mem h2
    have e2 : s2 = s1 := (Prod.mk.inj (show (self, s2) = (s1.curThread, s1) from h3)).2
    obtain ⟨⟨regs, s3⟩, h5, h6⟩ := bind_mem h4
    have e3 : s3 = s2 := (Prod.mk.inj (pure_mem h5)).2
    have h6' : (a, s') ∈ ((Fl4Spec.asUser src (NonDet.mapM getRegister regs) : SMonad Unit (List Word)) s3).1 := h6
    rw [e3, e2] at h6'
    rw [e]
    exact (BufFactsA.asUser (x := (a, s')) b1 h6' :)
  by_cases hg : ∃ j, oper = .invokeFl4TCB j ∧ IsGetBp j ()
  · obtain ⟨j, rfl, hj⟩ := hg
    right
    cases j with
    | getBreakpoint =>
      unfold fl4PerformInvocation invokeFl4Tcb at hy
      obtain ⟨a, s', ha, e⟩ := liftE_mem hy
      rw [e]
      show BufFactsA s' t
      rw [show s' = σp from ha.2]; exact hb
    | _ => exact hj.elim
  left
  exact fl4PerformInvocation_short block call donate oper (fun a b c d e => hr ⟨a, b, c, d, e⟩)
    (fun j e x hj => hg ⟨j, e, hj⟩) σp y hy rep hrep

end

end Fl4Proofs.P4
