/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S3c: `invokeSchedContext`, the `yieldTo` arm with a pending yield-from** (`completeYieldTo`), and the unified arm.

`completeYieldTo yf` has one outcome `cyS`: the consumed update of the context, the reply to `yf` (`rfkS`, `ConfReplyKernel`), and the two writes that cut the yield link; the rest is
`ytRest` (`ConfInvScYield`). Premises, all single-state: [P] `yf` is the subject's (`aag.objAbs yf = aag.subject`) and its `tcbYieldTo` is this context (the inverse of `scYieldFrom`);
`yf`'s buffer words are aligned and in a user frame; `YtPre` holds of the computed state `cyS` (stated on that deterministic output, not derived from the entry state). No [J]/[W], no `∀ σ` hook.
-/
import Fl4ProofsA64.P4.ConfInvScYield
import Fl4ProofsA64.P4.ConfReplyKernel

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section
variable {L : Type}

/-- The context after the consumed update. -/
def cyC (c : SchedContext) : SchedContext := scConsumedUpdate (fun _ => (consV c).2) c

/-- The TCB `replyFromKernel` leaves. -/
def cyX (x : Tcb) (msg : List Word) : Tcb :=
  rfkTcb3 (withRegs (rfkTcb1 x) (mrRegs (rfkTcb1 x).tcbArch.tcbContext.userRegs msg)) (rfkLen (ipcBufOfA true x) msg) 0

/-- The state after the reply to `yf`. -/
def cyR (σ : State DetExt) (sc yf : ObjRef) (c : SchedContext) (m : Nat) (x : Tcb) : State DetExt :=
  rfkS (updK σ sc (.schedContext (cyC c) m)) yf x 0 (wordsFromTime (consV c).1)

/-- The state after `completeYieldTo yf`. -/
def cyS (σ : State DetExt) (sc yf : ObjRef) (c : SchedContext) (m : Nat) (x : Tcb) : State DetExt :=
  updK (updK (cyR σ sc yf c m x) sc (.schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m)) yf
    (.tcb (tcbYieldToUpdate (fun _ => none) (cyX x (wordsFromTime (consV c).1))))

def YfPre (sc yf : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m x, σ.kheap sc = some (.schedContext c m) ∧ c.scYieldFrom = some yf ∧ σ.kheap yf = some (.tcb x) ∧ x.tcbYieldTo = some sc ∧
    ∀ p, ipcBufOfA true x = some p → ∀ q ∈ mrPairs (wordsFromTime (consV c).1), (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ

theorem completeYieldTo_eq {σ : State DetExt} {sc yf : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hk : σ.kheap yf = some (.tcb x)) (hyt : x.tcbYieldTo = some sc)
    (hal : ∀ p, ipcBufOfA true x = some p → ∀ q ∈ mrPairs (wordsFromTime (consV c).1), (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    completeYieldTo (Z := DetExt) yf σ = ({((), cyS σ sc yf c m x)}, False) := by
  have ne : yf ≠ sc := fun e => by rw [e, hs] at hk; cases hk
  have k1 : (updK σ sc (.schedContext (cyC c) m)).kheap yf = some (.tcb x) := by rw [updK_kheap, Function.update_of_ne ne]; exact hk
  have hset : setConsumed (Z := DetExt) sc yf σ = ({((), cyR σ sc yf c m x)}, False) := by
    unfold setConsumed
    rw [nd_bind_one (updateConsumed_eq hs)]
    exact replyFromKernel_eqD k1 0 _ fun p hp q hq => ⟨(hal p hp q hq).1, inUserFrame_updKD hs (fun _ h => by cases h) _ (hal p hp q hq).2⟩
  have k2 : (cyR σ sc yf c m x).kheap yf = some (.tcb (cyX x (wordsFromTime (consV c).1))) := by simp [cyR, rfkS, cyX, updK]
  have s2 : (cyR σ sc yf c m x).kheap sc = some (.schedContext (cyC c) m) := by
    simp [cyR, rfkS, mrStateD, setUmD, updK, Function.update_of_ne ne.symm]
  have hyt2 : (cyX x (wordsFromTime (consV c).1)).tcbYieldTo = some sc := hyt
  unfold completeYieldTo
  rw [nd_bind_one (getTcbObjRef_eq hk), hyt]
  show (setConsumed sc yf >>= fun _ => schedContextCancelYieldTo yf : SMonad DetExt Unit) σ = _
  rw [nd_bind_one hset]
  unfold schedContextCancelYieldTo
  rw [nd_bind_one (getTcbObjRef_eq k2), hyt2]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (updateSchedContext_eq _ s2)]
  exact threadSet_eq _ (by rw [updK_kheap, Function.update_of_ne ne]; exact k2)

theorem yieldTo_some_eq {σ : State DetExt} {sc yf : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hy : c.scYieldFrom = some yf) (hk : σ.kheap yf = some (.tcb x)) (hyt : x.tcbYieldTo = some sc)
    (hal : ∀ p, ipcBufOfA true x = some p → ∀ q ∈ mrPairs (wordsFromTime (consV c).1), (bufAddr p q.1).toNat % 8 = 0 ∧ inUserFrame (bufAddr p q.1) σ) :
    invokeSchedContext (Z := DetExt) (.invokeSchedContextYieldTo sc) σ = ytRest sc (cyS σ sc yf c m x) := by
  have ne : sc ≠ yf := fun e => by rw [← e, hs] at hk; cases hk
  have s3 : (cyS σ sc yf c m x).kheap sc = some (.schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m) := by
    unfold cyS; rw [updK_kheap, Function.update_of_ne ne, updK_kheap, Function.update_self]
  have hblk : (do
      completeYieldTo yf
      let o ← getScObjRef SchedContext.scYieldFrom sc
      NonDet.assert (o = none) : SMonad DetExt Unit) σ = ({((), cyS σ sc yf c m x)}, False) := by
    rw [nd_bind_one (completeYieldTo_eq hs hk hyt hal), nd_bind_one (show getScObjRef (Z := DetExt) SchedContext.scYieldFrom sc (cyS σ sc yf c m x) =
      ({(none, cyS σ sc yf c m x)}, False) by unfold getScObjRef; rw [nd_bind_one (getSchedContext_eq' s3)]; rfl)]
    unfold NonDet.assert
    exact Prod.ext (by ext; simp) (by simp)
  show schedContextYieldTo (Z := DetExt) sc σ = _
  unfold schedContextYieldTo
  rw [nd_bind_one (show getScObjRef (Z := DetExt) SchedContext.scYieldFrom sc σ = ({(c.scYieldFrom, σ)}, False) by
    unfold getScObjRef; rw [nd_bind_one (getSchedContext_eq' hs)]; rfl), hy]
  unfold NonDet.when
  rw [if_pos (Option.some_ne_none yf)]
  refine (nd_bind_one hblk _).trans ?_
  rfl

/-- The whole arm's single-state precondition: no pending yield-from, or a pending one of the subject's thread `yf`. -/
def YtAll (aag : PASA L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  (YtNone sc σ ∧ YtPre aag sc σ) ∨ ∃ yf, aag.objAbs yf = aag.subject ∧ YfPre sc yf σ ∧
    ∀ c m x, σ.kheap sc = some (.schedContext c m) → σ.kheap yf = some (.tcb x) → YtPre aag sc (cyS σ sc yf c m x)

/-- **`invokeSchedContext` respects the equivalence, `yieldTo` arm.** -/
theorem invokeSchedContextYieldTo_full_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    {sc : ObjRef} (hsr : aag.canRead sc) (hps : YtAll aag sc s) (hpt : YtAll aag sc t) {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have e := kheap_eq_of_obs hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  have ex : ∀ σ : State DetExt, YtPre aag sc σ → ∃ c m, σ.kheap sc = some (.schedContext c m) := fun σ ⟨c, m, _, _, _, h, _⟩ => ⟨c, m, h⟩
  rcases hps with ⟨hn, hp⟩ | ⟨yf, hown, ⟨c, m, xf, hs, hyf, hk, hyt, hal⟩, hpost⟩ <;>
    rcases hpt with ⟨hn', hp'⟩ | ⟨yf', -, ⟨c', m', xf', hs', hyf', hk', hyt', hal'⟩, hpost'⟩
  · exact invokeSchedContextYieldTo_rr aag l hI hA hsr hp hp' hn hn' hx hy
  · exact absurd ((hn c' m' (e.trans hs')).symm.trans hyf') (by simp)
  · exact absurd ((hn' c m (e.symm.trans hs)).symm.trans hyf) (by simp)
  · rw [hs, hs'] at e
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : yf = yf' := Option.some.inj (hyf.symm.trans hyf')
    have et := tcb_eq_owned aag l hI hA hown
    rw [hk, hk'] at et
    obtain rfl : xf = xf' := KernelObject.tcb.inj (Option.some.inj et)
    rw [yieldTo_some_eq hs hyf hk hyt hal] at hx
    rw [yieldTo_some_eq hs' hyf hk' hyt hal'] at hy
    have w1 := write2_equiv hI hA sc (NonArch.schedContext (cyC c) m) (NonArch.schedContext (cyC c) m) fun _ => rfl
    have r := rfkS_equiv aag l w1.1 w1.2 yf xf 0 (wordsFromTime (consV c).1)
    have w2 := write2_equiv r.1 r.2 sc (NonArch.schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m)
      (NonArch.schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m) fun _ => rfl
    have w3 := write2_equiv w2.1 w2.2 yf (NonArch.tcb (tcbYieldToUpdate (fun _ => none) (cyX xf (wordsFromTime (consV c).1))))
      (NonArch.tcb (tcbYieldToUpdate (fun _ => none) (cyX xf (wordsFromTime (consV c).1)))) fun _ => rfl
    exact ytRest_rr aag l w3.1 w3.2 hsr (hpost c m xf hs hk) (hpost' c m xf hs' hk') hx hy

end

end Fl4ProofsA64.P4
