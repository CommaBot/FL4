/-
P4 (DESIGN.md §9), S3b, AArch64: **decode-side authority of S2c's perform arms** (l4v `decode_invocation_authorised`).

S2c's perform theorems (`AcTcbRegs`, `AcTcbNtfn`, `AcTcbFl4`, `AcDom`, `AcSc`, `AcScInv`) take per-arm premises (the thread /
scheduling context written belongs to the subject; the notification edges of a bind). Here they are extracted from the **decode**
output: every decoder is read-only, and the objects it names come from the invoked cap and the extra caps, which are held in
slots of the subject's objects (`P4/AcLookupS3b`), so
* `HeldOwned aag σ c`: the cap `c` is held in a slot of the subject's objects; then a thread / scheduling-context cap names the
  subject's object (`cap_ref_owned`, `control`), and a notification cap gives the subject's `reset` edge (always) and `receive` /
  `timerBound` (with the read right) to the notification;
* one lemma per decoder: an ok outcome leaves the state alone and its invocation satisfies the arm's premises.
No premises beyond `HeldOwned` of the caps the decoder is given.
-/
import Fl4ProofsA64.P4.AcLookupS3b
import Fl4ProofsA64.P4.AcWake5
import Fl4ProofsA64.P4.AcScInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

/-- The cap is held in a slot of the subject's objects. -/
def HeldOwned (aag : PASA L) (σ : State Z) (c : Cap) : Prop :=
  ∃ slot, aag.objAbs slot.1 = aag.subject ∧ capsOfState σ slot = some c

theorem HeldOwned.threadCap {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} (h : HeldOwned aag σ (.threadCap t)) :
    aag.objAbs t = aag.subject := by
  obtain ⟨slot, hs, hc⟩ := h
  exact hp.threadCap_target_owned hs hc

theorem HeldOwned.schedContextCap {σ : State Z} (hp : PasRefined aag σ) {sc : ObjRef} {sz : Nat}
    (h : HeldOwned aag σ (.schedContextCap sc sz)) : aag.objAbs sc = aag.subject := by
  obtain ⟨slot, hs, hc⟩ := h
  exact hp.schedContextCap_target_owned hs hc

theorem HeldOwned.ntfn_reset {σ : State Z} (hp : PasRefined aag σ) {n : ObjRef} {b : Badge} {r : CapRights}
    (h : HeldOwned aag σ (.notificationCap n b r)) : (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.objs slot.1 .reset n (.caps slot (.notificationCap n b r) n .reset hc (by simp [objRefsAc, objRefs])
    (by simp [capAuthConferred, capRightsToAuth]))
  rwa [hs] at this

theorem HeldOwned.ntfn_receive {σ : State Z} (hp : PasRefined aag σ) {n : ObjRef} {b : Badge} {r : CapRights}
    (h : HeldOwned aag σ (.notificationCap n b r)) (hr : AllowRecv ∈ r) :
    (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.objs slot.1 .receive n (.caps slot (.notificationCap n b r) n .receive hc (by simp [objRefsAc, objRefs])
    (by simp [capAuthConferred, capRightsToAuth]; exact hr))
  rwa [hs] at this

theorem HeldOwned.ntfn_timerBound {σ : State Z} (hp : PasRefined aag σ) {n : ObjRef} {b : Badge} {r : CapRights}
    (h : HeldOwned aag σ (.notificationCap n b r)) (hr : AllowRecv ∈ r) :
    (aag.subject, Auth.timerBound, aag.objAbs n) ∈ aag.policy := by
  obtain ⟨slot, hs, hc⟩ := h
  have := hp.objs slot.1 .timerBound n (.caps slot (.notificationCap n b r) n .timerBound hc
    (by simp [objRefsAc, objRefs]) (by simp [capAuthConferred, capRightsToAuth]; exact hr))
  rwa [hs] at this

/-! ## TCB invocations -/

theorem decodeSetTlsBase_owned {σ : State Z} {args : List Data} {cap : Cap} {t : ObjRef} (hcap : cap = .threadCap t)
    (ht : aag.objAbs t = aag.subject) {inv : TcbInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeSetTlsBase args cap : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∀ t' b, inv = .setTLSBase t' b → aag.objAbs t' = aag.subject := by
  subst hcap
  unfold decodeSetTlsBase at h
  obtain ⟨-, h1⟩ := bindE_when h
  have e := returnOkE_mem h1
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨rfl, fun t' b hb => ?_⟩
  simp only [TcbInvocation.setTLSBase.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ht

/-! ## read-only decoding helpers -/

instance roGetNotification (p : ObjRef) : IsRO (getNotification p : SMonad Z Notification) := by
  refine ⟨fun σ x hx => ?_⟩
  unfold getNotification getSimpleKo at hx
  obtain ⟨⟨ko, s1⟩, h1, h2⟩ := hx
  have e1 : s1 = σ := (inferInstance : IsRO (getObject (Z := Z) p)).ro σ _ h1
  subst e1
  obtain ⟨⟨u, s2⟩, h3, h4⟩ := h2
  have e2 : s2 = s1 := (inferInstance : IsRO (NonDet.assert (isSimpleType ko) : SMonad Z Unit)).ro s1 _ h3
  subst e2
  revert h4
  split
  · intro h4; have : x = (_, s2) := h4; rw [this]
  · intro h4; exact absurd h4 (by simp [NonDet.fail])

theorem bindE_ok {ε α β : Type} {σ : State Z} {m : NonDetE (State Z) ε α} {f : α → NonDetE (State Z) ε β} {b : β}
    {s' : State Z} (h : (Except.ok b, s') ∈ ((m >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ a s1, (Except.ok a, s1) ∈ (m σ).1 ∧ (Except.ok b, s') ∈ ((f a) s1).1 := by
  rcases bindE_mem h with ⟨a, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
  · exact ⟨a, s1, h1, h2⟩
  · simp at h2

theorem liftRO_ok {ε α : Type} {σ : State Z} {m : SMonad Z α} [IsRO m] {a : α} {s' : State Z}
    (h : (Except.ok a, s') ∈ ((NonDetE.liftE m : NonDetE (State Z) ε α) σ).1) : s' = σ ∧ (a, σ) ∈ (m σ).1 := by
  obtain ⟨a', s2, h1, e⟩ := liftE_mem h
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := (inferInstance : IsRO m).ro σ _ h1
  simp only at this
  subst this
  exact ⟨rfl, h1⟩

theorem decodeUnbindNotification_owned {σ : State Z} {cap : Cap} {inv : TcbInvocation} {s' : State Z}
    (hcap : HeldOwned aag σ cap) (hp : PasRefined aag σ)
    (h : (Except.ok inv, s') ∈ ((decodeUnbindNotification cap : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∃ t, inv = .notificationControl t none ∧ aag.objAbs t = aag.subject := by
  unfold decodeUnbindNotification at h
  cases cap <;> try (have := throwE_mem h; simp at this; done)
  rename_i t
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨rfl, -⟩ := liftRO_ok h1
  cases a with
  | none => obtain ⟨a2, s2, h3, h4⟩ := bindE_ok h2; have := throwE_mem h3; simp at this
  | some _ =>
    obtain ⟨a2, s2, h3, h4⟩ := bindE_ok h2
    have e3 := returnOkE_mem h3
    simp only [Prod.mk.injEq, Except.ok.injEq, true_and] at e3
    subst e3
    have e4 := returnOkE_mem h4
    simp only [Prod.mk.injEq, Except.ok.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    exact ⟨rfl, t, rfl, hcap.threadCap hp⟩

theorem decodeBindNotification_owned {σ : State Z} {cap : Cap} {ex : List (Cap × CslotPtr)} {inv : TcbInvocation}
    {s' : State Z} (hp : PasRefined aag σ) (hcap : HeldOwned aag σ cap)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (h : (Except.ok inv, s') ∈ ((decodeBindNotification cap ex : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∃ t n, inv = .notificationControl t (some n) ∧ aag.objAbs t = aag.subject ∧
      (aag.subject, Auth.receive, aag.objAbs n) ∈ aag.policy ∧ (aag.subject, Auth.reset, aag.objAbs n) ∈ aag.policy ∧
      (aag.subject, Auth.timerBound, aag.objAbs n) ∈ aag.policy := by
  unfold decodeBindNotification at h
  cases cap <;> try (have := throwE_mem h; simp at this; done)
  rename_i t
  obtain ⟨hne, h1⟩ := bindE_when h
  rcases ex with _ | ⟨x, xs⟩
  · exact absurd rfl hne
  obtain ⟨a, s1, h2, h3⟩ := bindE_ok h1
  obtain ⟨rfl, -⟩ := liftRO_ok h2
  cases a with
  | some _ => obtain ⟨a2, s2, h4, h5⟩ := bindE_ok h3; have := throwE_mem h4; simp at this
  | none =>
    obtain ⟨a2, s2, h4, h5⟩ := bindE_ok h3
    have e4 := returnOkE_mem h4
    simp only [Prod.mk.injEq, Except.ok.injEq, true_and] at e4
    subst e4
    dsimp only at h5
    have hh : (the (x :: xs).head?).1 = x.1 := rfl
    rw [hh] at h5
    have hxo := hx x (List.mem_cons_self)
    cases hc : x.1 <;> rw [hc] at h5 <;>
      try (first
        | (have := throwE_mem h5; simp at this; done)
        | (obtain ⟨_, _, h6', _⟩ := bindE_ok h5; have := throwE_mem h6'; simp at this; done))
    rename_i n b r
    obtain ⟨⟨ptr, rights⟩, s3, h6, h7⟩ := bindE_ok h5
    have e6 := returnOkE_mem h6
    simp only [Prod.mk.injEq, Except.ok.injEq] at e6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e6
    rw [hc] at hxo
    obtain ⟨hr0, h8⟩ := bindE_when h7
    have hr : AllowRecv ∈ rights := by simpa using hr0
    obtain ⟨ntf, s4, h9, h10⟩ := bindE_ok h8
    obtain ⟨rfl, -⟩ := liftRO_ok h9
    generalize ntf.ntfnObj = o at h10
    generalize ntf.ntfnBoundTcb = bt at h10
    cases o <;> cases bt <;>
      first
      | (have := throwE_mem h10; simp at this; done)
      | (obtain ⟨_, _, h11, _⟩ := bindE_ok h10; have := throwE_mem h11; simp at this; done)
      | (obtain ⟨_, s5, h11, h12⟩ := bindE_ok h10
         have e0 := returnOkE_mem h11
         simp only [Prod.mk.injEq, true_and] at e0
         subst e0
         have e := returnOkE_mem h12
         simp only [Prod.mk.injEq, Except.ok.injEq] at e
         obtain ⟨rfl, rfl⟩ := e
         exact ⟨rfl, t, ptr, rfl, hcap.threadCap hp, hxo.ntfn_receive hp hr, hxo.ntfn_reset hp,
           hxo.ntfn_timerBound hp hr⟩)

/-! ### register transfer and domain decoders

For `readRegisters`/`writeRegisters`/`copyRegisters` the invoked cap is a thread cap by the routing of
`fl4DecodeTcbInvocation` (the `undefined` arm is never taken); ownership of `t` is `HeldOwned.threadCap` of the invoked
cap. The decoders are read-only. -/

/-- Close a goal whose hypothesis `h` is an ok outcome of a throwing step (possibly followed by a continuation). -/
macro "thr " h:ident : tactic =>
  `(tactic| first
    | (have hh := throwE_mem $h; simp at hh; done)
    | (obtain ⟨_, _, hh', _⟩ := bindE_ok $h; have hh := throwE_mem hh'; simp at hh; done))

theorem decodeReadRegisters_ok {σ : State Z} {data : List Data} {t : ObjRef} {inv : TcbInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeReadRegisters data (.threadCap t) : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∃ f n e, inv = .readRegisters t f n e := by
  unfold decodeReadRegisters rangeCheck at h
  rcases data with _ | ⟨fl, _ | ⟨n, rest⟩⟩
  · thr h
  · thr h
  obtain ⟨-, h1⟩ := bindE_unless h
  obtain ⟨p, s2, h2, h3⟩ := bindE_ok h1
  have e2 := returnOkE_mem h2
  simp only [Prod.mk.injEq, Except.ok.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨a, s3, h4, h5⟩ := bindE_ok h3
  obtain ⟨rfl, -⟩ := liftRO_ok h4
  obtain ⟨-, h6⟩ := bindE_when h5
  have e6 := returnOkE_mem h6
  simp only [Prod.mk.injEq, Except.ok.injEq] at e6
  obtain ⟨rfl, rfl⟩ := e6
  exact ⟨rfl, _, _, _, rfl⟩

theorem decodeWriteRegisters_ok {σ : State Z} {data : List Data} {t : ObjRef} {inv : TcbInvocation} {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeWriteRegisters data (.threadCap t) : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∃ f vs e, inv = .writeRegisters t f vs e := by
  unfold decodeWriteRegisters at h
  rcases data with _ | ⟨fl, _ | ⟨n, rest⟩⟩
  · thr h
  · thr h
  obtain ⟨-, h1⟩ := bindE_when h
  obtain ⟨p, s2, h2, h3⟩ := bindE_ok h1
  have e2 := returnOkE_mem h2
  simp only [Prod.mk.injEq, Except.ok.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨a, s3, h4, h5⟩ := bindE_ok h3
  obtain ⟨rfl, -⟩ := liftRO_ok h4
  obtain ⟨-, h6⟩ := bindE_when h5
  have e6 := returnOkE_mem h6
  simp only [Prod.mk.injEq, Except.ok.injEq] at e6
  obtain ⟨rfl, rfl⟩ := e6
  exact ⟨rfl, _, _, _, rfl⟩

theorem decodeCopyRegisters_ok {σ : State Z} {data : List Data} {t : ObjRef} {ex : List Cap} {inv : TcbInvocation}
    {s' : State Z}
    (h : (Except.ok inv, s') ∈ ((decodeCopyRegisters data (.threadCap t) ex : SEMonad Z TcbInvocation) σ).1) :
    s' = σ ∧ ∃ src a b c d e, inv = .copyRegisters t src a b c d e ∧ Cap.threadCap src ∈ ex := by
  unfold decodeCopyRegisters at h
  rcases data with _ | ⟨fl, rest⟩
  · thr h
  obtain ⟨a1, s1, h1, h2⟩ := bindE_ok h
  have e1 := returnOkE_mem h1
  simp only [Prod.mk.injEq, Except.ok.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨a2, s2, h3, h4⟩ := bindE_ok h2
  have e3 := returnOkE_mem h3
  simp only [Prod.mk.injEq, Except.ok.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  obtain ⟨a3, s3, h5, h6⟩ := bindE_ok h4
  have e5 := returnOkE_mem h5
  simp only [Prod.mk.injEq, Except.ok.injEq] at e5
  obtain ⟨rfl, rfl⟩ := e5
  obtain ⟨a4, s4, h7, h8⟩ := bindE_ok h6
  have e7 := returnOkE_mem h7
  simp only [Prod.mk.injEq, Except.ok.injEq] at e7
  obtain ⟨rfl, rfl⟩ := e7
  obtain ⟨hne, h9⟩ := bindE_when h8
  rcases ex with _ | ⟨c, cs⟩
  · exact absurd rfl hne
  cases c <;> try (thr h9)
  rename_i src
  obtain ⟨a5, s5, h10, h11⟩ := bindE_ok h9
  have e10 := returnOkE_mem h10
  simp only [Prod.mk.injEq, Except.ok.injEq] at e10
  obtain ⟨rfl, rfl⟩ := e10
  obtain ⟨a6, s6, h12, h13⟩ := bindE_ok h11
  have e12 := returnOkE_mem h12
  simp only [Prod.mk.injEq, Except.ok.injEq] at e12
  obtain ⟨rfl, rfl⟩ := e12
  have e13 := returnOkE_mem h13
  simp only [Prod.mk.injEq, Except.ok.injEq] at e13
  obtain ⟨rfl, rfl⟩ := e13
  exact ⟨rfl, _, _, _, _, _, _, rfl, List.mem_cons_self⟩

/-! ### scheduling-context decoders (`ScInvAuth`)

Every step of the decoders is a read, a check or a `returnOk`; `dstep` consumes one of them. -/

instance roGetThreadState (p : ObjRef) : IsRO (getThreadState p : SMonad Z ThreadState) := by
  unfold getThreadState; infer_instance

instance roGetScReleased (p : ObjRef) : IsRO (getScReleased p : SMonad Z Bool) := by
  unfold getScReleased; infer_instance

theorem bindE_lift1 {ε α β : Type} {σ : State Z} {m : SMonad Z α} [IsRO m] {f : α → NonDetE (State Z) ε β} {b : β}
    {s' : State Z} (h : (Except.ok b, s') ∈ ((NonDetE.liftE m >>= f : NonDetE (State Z) ε β) σ).1) :
    ∃ a, (Except.ok b, s') ∈ ((f a) σ).1 := by
  obtain ⟨a, s1, h1, h2⟩ := bindE_ok h
  obtain ⟨rfl, -⟩ := liftRO_ok h1
  exact ⟨a, h2⟩

theorem returnOkE_ok {ε α : Type} {σ : State Z} {a b : α} {s' : State Z}
    (h : (Except.ok b, s') ∈ ((NonDetE.returnOk a : NonDetE (State Z) ε α) σ).1) : b = a ∧ s' = σ := by
  have e := returnOkE_mem h
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  exact e

/-- One check (`whenE`/`unlessE` throwing) of the ok decode outcome `h`. -/
macro "dW " h:ident : tactic => `(tactic| replace $h := (bindE_when $h).2)

/-- One read-only monadic step of the ok decode outcome `h`. -/
macro "dL " h:ident : tactic => `(tactic| obtain ⟨_, $h⟩ := bindE_lift1 $h)

/-- One `returnOk` binding of the ok decode outcome `h`. -/
macro "dR " h:ident : tactic => `(tactic| replace $h := bindE_ret $h)

/-- `dR` followed by reducing the `the … head?` of an extra-cap head. -/
macro "dH " h:ident : tactic =>
  `(tactic| (replace $h := bindE_ret $h; try simp only [the, List.head?] at *))

theorem decodeSchedContextBind_auth {σ : State Z} {sc : ObjRef} {ex : List Cap} {inv : SchedContextInvocation}
    {s' : State Z} (hp : PasRefined aag σ) (hs : aag.objAbs sc = aag.subject)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextBind sc ex : SEMonad Z SchedContextInvocation) σ).1) :
    s' = σ ∧ ScInvAuth aag σ inv := by
  unfold decodeSchedContextBind at h
  obtain ⟨hne, h⟩ := bindE_when h
  rcases ex with _ | ⟨c, cs⟩
  · exact absurd rfl hne
  have hxo := hx c List.mem_cons_self
  cases c
  case threadCap t =>
    dH h; dL h; dW h; dL h; dW h; dL h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hxo.threadCap hp⟩
  case notificationCap p n b =>
    dH h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hxo.ntfn_reset hp, hsb _ _ _ List.mem_cons_self⟩
  all_goals (dH h; dL h; thr h)

theorem decodeSchedContextUnbindObject_auth {σ : State Z} {sc : ObjRef} {ex : List Cap} {inv : SchedContextInvocation}
    {s' : State Z} (hp : PasRefined aag σ) (hs : aag.objAbs sc = aag.subject) (hAux : ScAux aag sc σ)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextUnbindObject sc ex : SEMonad Z SchedContextInvocation) σ).1) :
    s' = σ ∧ ScInvAuth aag σ inv := by
  unfold decodeSchedContextUnbindObject at h
  obtain ⟨hne, h⟩ := bindE_when h
  rcases ex with _ | ⟨c, cs⟩
  · exact absurd rfl hne
  cases c
  case threadCap t =>
    dH h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs⟩
  case notificationCap p n b =>
    dH h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hAux⟩
  all_goals (dH h; thr h)

set_option maxHeartbeats 800000 in
theorem decodeSchedContextInvocation_auth {σ : State Z} {label : Data} {sc : ObjRef} {ex : List Cap}
    {inv : SchedContextInvocation} {s' : State Z} (hp : PasRefined aag σ) (hs : aag.objAbs sc = aag.subject)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c) (hAux : ScAux aag sc σ)
    (hsb : ∀ n b r, Cap.notificationCap n b r ∈ ex → (aag.objAbs n, Auth.sigDonate, aag.objAbs sc) ∈ aag.policy)
    (h : (Except.ok inv, s') ∈ ((decodeSchedContextInvocation label sc ex : SEMonad Z SchedContextInvocation) σ).1) :
    s' = σ ∧ ScInvAuth aag σ inv := by
  unfold decodeSchedContextInvocation at h
  generalize genInvocationType label = g at h
  by_cases e1 : g = .schedContextConsumed
  · subst e1
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs⟩
  by_cases e2 : g = .schedContextBind
  · subst e2; exact decodeSchedContextBind_auth hp hs hx hsb h
  by_cases e3 : g = .schedContextUnbindObject
  · subst e3; exact decodeSchedContextUnbindObject_auth hp hs hAux h
  by_cases e4 : g = .schedContextYieldTo
  · subst e4
    unfold decodeSchedContextYieldTo at h
    dL h; dW h; dL h; dW h; dL h; dL h; dW h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs⟩
  by_cases e5 : g = .schedContextUnbind
  · subst e5
    dL h; dL h; dW h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, hs, hAux⟩
  cases g <;> first
    | exact absurd rfl e1 | exact absurd rfl e2 | exact absurd rfl e3 | exact absurd rfl e4 | exact absurd rfl e5
    | (thr h)

/-- One `unlessE … throw` check of the ok decode outcome `h`. -/
macro "dU " h:ident : tactic => `(tactic| replace $h := (bindE_unless $h).2)

/-- **`SchedControl_ConfigureFlags`**: the context configured is the one named by the (held) scheduling-context cap. -/
theorem decodeFl4SchedControlInvocation_owned {σ : State Z} {label : Data} {args : List Data} {ex : List Cap}
    {inv : SchedControlInvocation} {s' : State Z} (hp : PasRefined aag σ) (hx : ∀ c ∈ ex, HeldOwned aag σ c)
    (h : (Except.ok inv, s') ∈ ((decodeFl4SchedControlInvocation label args ex : SEMonad Z SchedControlInvocation) σ).1) :
    s' = σ ∧ ∃ p b pr m bd fl, inv = .invokeSchedControlConfigureFlags p b pr m bd fl ∧ aag.objAbs p = aag.subject := by
  unfold decodeFl4SchedControlInvocation at h
  dU h
  obtain ⟨hne, h⟩ := bindE_when h
  dW h
  dR h; dW h; dR h; dW h; dW h; dW h; dW h
  rcases ex with _ | ⟨c, cs⟩
  · exact absurd rfl hne
  have hxo := hx c List.mem_cons_self
  cases c
  case schedContextCap p sz =>
    dH h; dW h; dR h; dL h; dR h; dW h; dR h; dR h
    obtain ⟨rfl, rfl⟩ := returnOkE_ok h
    exact ⟨rfl, _, _, _, _, _, _, rfl, hxo.schedContextCap hp⟩
  all_goals
    (dH h
     obtain ⟨hn, h⟩ := bindE_when h
     exact (hn (by simp [isSchedContextCap])).elim)

/-! ### `TCBReadFpu` / `TCBWriteFpu`: the frame written is writable by the subject (`hfr`) -/

/-- A held frame cap with the write right gives the subject `write` over every address of its frame (the frame is
named by the cap: `ptrRange`). -/
theorem HeldOwned.frame_write {σ : State Z} (hp : PasRefined aag σ) {a : ArchCap} (hF : a.isFrameCap = true)
    (hc : HeldOwned aag σ (.archObjectCap a)) (hw : Rights.allowWrite ∈ a.acapRights) :
    ∀ o ∈ ptrRange a.acapObj (pageBitsForSize a.acapFsize), aag.hasAuthTo {aag.subject} .write o := by
  obtain ⟨slot, hs, hcs⟩ := hc
  intro o ho
  have key : ∀ (cap : Cap), capsOfState σ slot = some cap → o ∈ objRefsAc cap →
      Auth.write ∈ capAuthConferred cap → aag.hasAuthTo {aag.subject} .write o := fun cap hc' h1 h2 => by
    have := hp.objs slot.1 .write o (.caps slot cap o .write hc' h1 h2)
    rw [hs] at this
    exact ⟨aag.subject, rfl, this⟩
  cases a with
  | frameCap p r sz d md =>
    have ho' : o ∈ ptrRange p (pageBitsForSize sz) := ho
    have hw' : Rights.allowWrite ∈ r := hw
    exact key _ hcs (by simpa [objRefsAc, archObjRefsAc] using ho')
      (by simpa [capAuthConferred, archCapAuthConferred, vspaceCapRightsToAuth] using hw')
  | ext e =>
    cases e with
    | stage2FrameCap p r sz d md =>
      have ho' : o ∈ ptrRange p (pageBitsForSize sz) := ho
      have hw' : Rights.allowWrite ∈ r := hw
      exact key _ hcs (by simpa [objRefsAc, archObjRefsAc] using ho')
        (by simpa [capAuthConferred, archCapAuthConferred, vspaceCapRightsToAuth] using hw')
    | stage2VSpaceCap _ _ => simp [ArchCap.isFrameCap] at hF
    | highVSpaceCap _ _ => simp [ArchCap.isFrameCap] at hF
  | _ => simp [ArchCap.isFrameCap] at hF

/-- Address arithmetic of `fpuTransfer`: the 520 bytes at `base + offset` lie in the frame, given that the frame does not
wrap the address space. -/
theorem fpuFrame_mem {base offset : ObjRef} {bits n : Nat} (hnw : base.toNat + 2 ^ bits ≤ 2 ^ 64)
    (h1 : offset.toNat < 2 ^ bits) (h2 : 2 ^ bits - offset.toNat ≥ fl4FpuStateSize) (hn : n < 520) :
    base + offset + BitVec.ofNat 64 n ∈ ptrRange base bits := by
  unfold fl4FpuStateSize at h2
  have hn' : n < 2 ^ 64 := by omega
  have hb : (base + offset).toNat = base.toNat + offset.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hn2 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn'
  have e : (base + offset + BitVec.ofNat 64 n).toNat = base.toNat + offset.toNat + n := by
    rw [BitVec.toNat_add, hb, hn2]; exact Nat.mod_eq_of_lt (by omega)
  show base.toNat ≤ _ ∧ _ < base.toNat + 2 ^ bits
  rw [e]
  omega

/-- **`TCBReadFpu`/`TCBWriteFpu` decode ⇒ `hfr`** (S2c `invokeFl4Tcb_fpuTransfer_pive`): the 520 bytes written
(`toFrame`) lie in the held frame, whose cap has `AllowWrite` (decode rejects `toFrame` unless the rights are
`vmReadWrite`). **`hnw` [J-pending, S3b]**: a held frame cap's range `[p, p + 2^bits)` does not wrap the 64-bit
address space (a platform fact of the cap's physical address; `ptrRange` is over `Nat`). -/
theorem decodeFl4FpuTransfer_hfr {σ : State Z} {toFrame : Bool} {args : List Data} {t : ObjRef}
    {ex : List (Cap × CslotPtr)} {inv : Fl4TcbInvocation} {s' : State Z} (hp : PasRefined aag σ)
    (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (hnw : ∀ c ∈ ex, ∀ a, c.1 = .archObjectCap a → a.isFrameCap = true →
      a.acapObj.toNat + 2 ^ pageBitsForSize a.acapFsize ≤ 2 ^ 64)
    (h : (Except.ok inv, s') ∈ ((decodeFl4FpuTransfer toFrame args t ex : SEMonad Z Fl4TcbInvocation) σ).1) :
    s' = σ ∧ ∃ fr, inv = .fpuTransfer t toFrame fr ∧
      (toFrame = true → ∀ n, n < 520 → aag.hasAuthTo {aag.subject} .write (fr + BitVec.ofNat 64 n)) := by
  unfold decodeFl4FpuTransfer at h
  obtain ⟨hne, h⟩ := bindE_when h
  rcases ex with _ | ⟨⟨cap, slot⟩, cs⟩
  · exact absurd (Or.inl rfl) hne
  rcases args with _ | ⟨x, xs⟩
  · exact absurd (Or.inr (by simp)) hne
  dR h
  have hxo : HeldOwned aag σ cap := hx (cap, slot) List.mem_cons_self
  simp only [the, List.getElem?_cons_zero] at h
  cases cap with
  | archObjectCap a =>
    by_cases hF : a.isFrameCap = true
    · simp only [fl4TcbFrame, hF, if_true] at h
      split at h
      · thr h
      · rename_i hc
        obtain ⟨hn, h⟩ := bindE_when h
        obtain ⟨rfl, rfl⟩ := returnOkE_ok h
        refine ⟨rfl, _, rfl, fun hT n hn' => ?_⟩
        have hrw : a.acapRights = vmReadWrite := by
          by_contra hne'
          exact hc (Or.inr (Or.inr ⟨hT, hne'⟩))
        have hw : Rights.allowWrite ∈ a.acapRights := by rw [hrw]; simp [vmReadWrite]
        push_neg at hn
        obtain ⟨-, h1, h2⟩ := hn
        exact hxo.frame_write hp hF hw _
          (fpuFrame_mem (hnw (_, slot) List.mem_cons_self a rfl hF) h1 h2 hn')
    · have hF' : a.isFrameCap = false := by simpa using hF
      simp only [fl4TcbFrame, hF', Bool.false_eq_true, if_false] at h
      thr h
  | _ => (simp only [fl4TcbFrame] at h; thr h)

/-- **`DomainSetSet`** decode: the thread whose domain is set is the one named by the (held) thread cap. -/
theorem decodeDomainSet_owned {σ : State Z} {args : List Data} {ex : List (Cap × CslotPtr)} {inv : DomainInvocation}
    {s' : State Z} (hp : PasRefined aag σ) (hx : ∀ c ∈ ex, HeldOwned aag σ c.1)
    (h : (Except.ok inv, s') ∈ ((decodeDomainSet args ex : SEMonad Z DomainInvocation) σ).1) :
    s' = σ ∧ ∃ ptr d, inv = .invokeDomainSet ptr d ∧ aag.objAbs ptr = aag.subject := by
  unfold decodeDomainSet at h
  obtain ⟨d, s1, h1, h2⟩ := bindE_ok h
  rcases args with _ | ⟨a0, as0⟩
  · thr h1
  obtain ⟨-, h1'⟩ := bindE_when h1
  obtain ⟨-, hs1⟩ := returnOkE_ok h1'
  rw [hs1] at h2
  obtain ⟨hne, h3⟩ := bindE_when h2
  rcases ex with _ | ⟨⟨cap, slot⟩, cs⟩
  · exact absurd rfl hne
  have hxo : HeldOwned aag σ cap := hx (cap, slot) List.mem_cons_self
  cases cap with
  | threadCap ptr =>
    obtain ⟨hinv, hs'⟩ := returnOkE_ok h3
    exact ⟨hs', ptr, _, hinv, hxo.threadCap hp⟩
  | _ => thr h3

end

end Fl4ProofsA64.P4
