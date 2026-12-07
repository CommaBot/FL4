/-
P4 (DESIGN.md §9), S0, x86_64: **negative examples for the narrowed rules** (twin of `Fl4ProofsA64/P4/AcNegD7`; the
guest-run one, `not_integrity_vcpuRegs`, is in `P4/AcNeg`). Labels as in `aag0` (the bystander is label 1, the subject 0).
Under `mayActivate` completing a yield writes only `yieldRegs`; a signal or `activate` hands a bystander thread no
bystander context and rebinds none; `sigDonate` is not `schedBind` (`aagD` is `PolicyWf`, `aagS` is not). No premises.
-/
import Fl4Proofs.P4.AcNeg

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- `aag0` with the extra edges `E`. -/
def aagE (E : Set (Nat × Auth × Nat)) : PASX Nat := { aag0 with policy := {x | x.1 = x.2.2 ∨ x ∈ E} }

/-- A property of one object kept by every atomic step on it is kept by `IntegritySubjects`. -/
theorem not_integrity_of_keep {aag : PASX Nat} {act : Prop} {σ σ' : State Unit} {p : ObjRef}
    (hp : aag.objAbs p = 1) (Q : Option KernelObject → Prop)
    (step : ∀ a b, IntegrityAtomic aag act {0} 1 a b → Q a → Q b) (h0 : Q (σ.kheap p)) (h1 : ¬ Q (σ'.kheap p)) :
    ¬ IntegritySubjects aag {0} act σ σ' := fun h => by
  have key : ∀ a b, IntegrityObj (IntegrityAtomic aag act {0} 1) a b → Q a → Q b := fun a b hab ha => by
    induction hab with
    | refl => exact ha
    | tail _ s ih => exact step _ _ s ih
  exact h1 (key _ _ (hp ▸ h.obj p) h0)

local macro "auth_simp" : tactic => `(tactic| simp_all [aag0, aagE, Fl4AcBase.PAS.hasAuthTo,
  Fl4AcBase.PAS.hasAuthToLabel, directSend, directCall, directReply, indirectSend, StopAuth, receiveBlockedOn,
  sendBlockedOn, epRecvBlocked, awaitingReply, callBlocked, allowedCallBlocked, blockedOn])

local macro "close_nat" : tactic => `(tactic| all_goals first
  | omega
  | (split_ifs at * <;> first | omega | (simp_all; done) | (simp_all; omega)))

/-! ### Registers of a completed yield -/

/-- A bystander thread that yielded and is `inactive`, with the registers outside the yield's reply as in `R`. -/
def YdQ (R : UserRegs) : Option KernelObject → Prop
  | some (.tcb t) => t.tcbState = .inactive ∧ t.tcbSchedContext = none ∧ t.tcbBoundNotification = none ∧
      RegsKeep yieldRegs R t.tcbArch.tcbContext.userRegs
  | _ => False

theorem ydQ_step (R : UserRegs) (a b : Option KernelObject) (h : IntegrityAtomic aag0 True {0} 1 a b)
    (q : YdQ R a) : YdQ R b := by
  cases h
  case lrefl h => simp at h
  case tcbFpu t a' h1 => simpa [YdQ, h1] using q
  case tcbCompleteYieldToAct t regs _ _ hr =>
    exact ⟨q.1, q.2.1, q.2.2.1, fun r hr' => (hr r hr').trans (q.2.2.2 r hr')⟩
  case tcbSc t sc' h =>
    rcases h with h | ⟨sc, -, h1, h2⟩
    · auth_simp
    · exfalso; simp [aag0] at h1 h2; exact h1.2 (h2 h1.1)
  all_goals
    exfalso
    obtain ⟨hst, -, hbn, -⟩ := q <;> auth_simp
    all_goals close_nat

/-- **Completing a yield writes no register outside `yieldRegs`.** -/
theorem not_integrity_yieldRegs {σ σ' : State Unit} {p : ObjRef} {t t' : Tcb} {r : Register}
    (hp : aag0.objAbs p = 1) (h0 : σ.kheap p = some (.tcb t)) (h1 : σ'.kheap p = some (.tcb t'))
    (hs : t.tcbState = .inactive) (hsc : t.tcbSchedContext = none) (hb : t.tcbBoundNotification = none)
    (hr : r ∉ yieldRegs) (hne : t'.tcbArch.tcbContext.userRegs r ≠ t.tcbArch.tcbContext.userRegs r) :
    ¬ IntegritySubjects aag0 {0} True σ σ' :=
  not_integrity_of_keep hp (YdQ t.tcbArch.tcbContext.userRegs) (ydQ_step _)
    (by rw [h0]; exact ⟨hs, hsc, hb, fun _ _ => rfl⟩) (by rw [h1]; exact fun q => hne (q.2.2.2 r hr))

/-! ### Signals and `activate` hand out no unrelated context -/

/-- The bystander receives on the subject's notifications; nothing else crosses labels. -/
def aagR : PASX Nat := aagE {(1, .receive, 0)}

/-- A bystander thread that is not bound to the context `q`. -/
def NoScQ (q : ObjRef) : Option KernelObject → Prop
  | some (.tcb t) => t.tcbSchedContext ≠ some q
  | _ => False

theorem noScQ_step {q : ObjRef} (hq : aagR.objAbs q = 1) (a b : Option KernelObject)
    (h : IntegrityAtomic aagR True {0} 1 a b) (k : NoScQ q a) : NoScQ q b := by
  have lab : ∀ sc : ObjRef, aagR.objAbs sc = 0 → some sc ≠ some q := fun sc h e => by
    cases e; rw [hq] at h; omega
  cases h
  case lrefl h => simp at h
  case tcbFpu t a' h1 => exact k
  case tcbBoundWake t regs ep ntfn sc' f' s hb hbn hs hn hr hsc hf =>
    rcases hsc with e | ⟨-, sc, e, hd⟩
    · simpa [NoScQ, e] using k
    · subst e
      simp [aagR, aagE] at hs hn hr hd
      refine lab sc ?_
      simp only [aagR, aagE]; omega
  case tcbNtfnWake t regs ntfn sc' f' s hs hn hr hst hsc hf =>
    rcases hsc with e | ⟨-, sc, e, hd⟩
    · simpa [NoScQ, e] using k
    · subst e
      simp [aagR, aagE] at hs hn hr hd
      refine lab sc ?_
      simp only [aagR, aagE]; omega
  case tcbCallDonate t regs ep sc hd hn hs =>
    obtain ⟨s, hs, h⟩ := hs
    simp [aagR, aagE] at hs h
    refine lab sc ?_
    simp only [aagR, aagE]; omega
  case tcbReceive t ep st sc' hst hsb hr hsc =>
    rcases hsc with e | ⟨e, -⟩
    · simpa [NoScQ, e] using k
    · simp [NoScQ, e]
  case tcbSc t sc' h =>
    rcases h with ⟨s, hs, h⟩ | ⟨sc, -, ⟨s, hs, h1⟩, h2⟩
    · simp [aagR, aagE] at hs h; omega
    · simp [aagR, aagE] at hs h1 h2; omega
  all_goals first
    | exact k
    | (exfalso; simp [aagR, NoScQ] at *; done)
    | (exfalso; simp only [aagR] at *
       auth_simp
       all_goals close_nat)

/-- **A signal or `activate` gives a bystander thread no context of the bystander's own label.** -/
theorem not_integrity_tcbSc_of {σ σ' : State Unit} {p q : ObjRef} {t t' : Tcb} (hp : aagR.objAbs p = 1)
    (hq : aagR.objAbs q = 1) (h0 : σ.kheap p = some (.tcb t)) (h1 : σ'.kheap p = some (.tcb t'))
    (hn : t.tcbSchedContext ≠ some q) (hc : t'.tcbSchedContext = some q) :
    ¬ IntegritySubjects aagR {0} True σ σ' :=
  not_integrity_of_keep hp (NoScQ q) (noScQ_step hq) (by rw [h0]; exact hn) (by rw [h1]; exact fun k => k hc)

/-- A bystander context bound as `b`. -/
def ScTcbQ (b : Option ObjRef) : Option KernelObject → Prop
  | some (.schedContext sc _) => sc.scTcb = b
  | _ => False

theorem scTcbQ_step {E : Set (Nat × Auth × Nat)} (hE : E ⊆ {(1, .receive, 0), (0, .sigDonate, 1)}) {b : Option ObjRef}
    (hb : (0, Auth.sigDonate, 1) ∈ E → b ≠ none) (a c : Option KernelObject)
    (h : IntegrityAtomic (aagE E) True {0} 1 a c) (k : ScTcbQ b a) : ScTcbQ b c := by
  have mem : ∀ x : Nat × Auth × Nat, x ∈ (aagE E).policy → x.1 = x.2.2 ∨ x = (1, .receive, 0) ∨ x = (0, .sigDonate, 1) :=
    fun x hx => hx.imp id fun h => by simpa using hE h
  cases h
  case lrefl h => simp at h
  case scNtfnDonate sc n t' ntfn s hs hn hd hnone hw =>
    have es : s = 0 := hs
    subst es
    rcases mem _ hn with e | e | e <;> simp at e
    rcases hd with hd | hd
    · simp at hd; omega
    · rcases mem _ (Or.inr hd) with e' | e' | e' <;> simp at e'
      · omega
      · exact absurd (k.symm.trans hnone) (hb (by rw [e'] at hd; exact hd))
  case scSubjectBound sc n t' y' rs s hs hp hy =>
    have es : s = 0 := hs
    subst es
    rcases mem _ hp with e | e | e <;> simp at e
  case scReturn sc n t rs y hr hy =>
    obtain ⟨s, hs, h⟩ := hr
    have es : s = 0 := hs
    subst es
    rcases mem _ h with e | e | e <;> simp at e
  case scLink sc n t' y' nt' h =>
    obtain ⟨s, hs, h⟩ := h
    have es : s = 0 := hs
    subst es
    rcases mem _ h with e | e | e <;> simp at e
  case scPushReply sc n t r tl hr hs _ _ =>
    obtain ⟨s, hs', h⟩ := hr
    have es : s = 0 := hs'
    subst es
    rcases mem _ h with e | e | e <;> simp at e
    subst e
    rcases mem _ hs with e | e | e <;> simp at e
  all_goals first
    | exact k
    | (exfalso; simp [ScTcbQ] at k; done)

/-- **A signal or `activate` rebinds no bystander context**: without a `sigDonate` edge to it, or when already bound. -/
theorem not_integrity_scTcb_of {E : Set (Nat × Auth × Nat)} (hE : E ⊆ {(1, .receive, 0), (0, .sigDonate, 1)})
    {σ σ' : State Unit} {p : ObjRef} {sc sc' : SchedContext} {n n' : Nat} (hp : (aagE E).objAbs p = 1)
    (hb : (0, Auth.sigDonate, 1) ∈ E → sc.scTcb ≠ none) (h0 : σ.kheap p = some (.schedContext sc n))
    (h1 : σ'.kheap p = some (.schedContext sc' n')) (hne : sc'.scTcb ≠ sc.scTcb) :
    ¬ IntegritySubjects (aagE E) {0} True σ σ' :=
  not_integrity_of_keep hp (ScTcbQ sc.scTcb) (scTcbQ_step hE hb) (by rw [h0]; rfl) (by rw [h1]; exact hne)

end

end Fl4Proofs.P4
