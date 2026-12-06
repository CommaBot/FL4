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

end

end Fl4ProofsA64.P4
