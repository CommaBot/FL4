/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the fault Reply up to the SC tail** (spec only), the sibling of
`replyLive_midA`.

* **`replyFault_midA`**: after `reply_remove`, the refill test, the register writes, the fault clear and the state
  write: the donating `SIKA` from the pre-state with the caller's fault cleared (`faultClrA`), `FIA` and the caller's
  active SC (`BoundActive`), the facts the SC tail's locality (`tailS`) is read from.
* **`replyFault_noSwA`**: the caller is not a pending switch target after those steps, given no pending switch at the
  start (`SwN`).

Premises: the record's `LoopInvA` (for `replyRemove_stepA`'s `NoSwA`). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyFaultKeepSpecA
import Fl4ProofsA64.P3.Stage3ReplyKeepSpecA
import Fl4ProofsA64.P3.Stage3SigSwA
import Fl4ProofsA64.P3.ReplyRemoveInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

/-- **The fault Reply up to the SC tail** (module docstring). -/
theorem replyFault_midA {σ σ1 σ2 σ3 σ3c σ4 : State Unit} {m : McState} {n : Nat} {t r : ObjRef}
    {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply r)
    (hinv : SInvXA σ m n) (hI : SIdleA σ m n) (hV : SchedValidA σ) (hD : RqDomPrio σ) (hA : ActRepA σ)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    {uc : UserContext}
    (h3 : ((), σ3) ∈ (asUser (Z := Unit) t (fun _ => ({((), uc)}, False)) σ2).1)
    (h3c : ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t σ3).1)
    {ts : ThreadState} (hts : ts = .restart ∨ ts = .inactive)
    (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) t ts σ3c).1) :
    SIKA σ.idleThread (· = t) (· = t) true (faultClrA σ t xt) σ4 ∧ FIA σ4 ∧ BoundActive t σ4 := by
  have htsB : BlockedTsA ts = false := by rcases hts with rfl | rfl <;> rfl
  have htsI : ts ≠ .idleThreadState := by rcases hts with rfl | rfl <;> intro c <;> cases c
  have hidl : ∀ c < n, m.idleThreadOf c ≠ t := fun c hc e => by
    obtain ⟨x, hx, hs⟩ := hI.f3 c hc
    rw [e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  have hti : t ≠ σ.idleThread := fun e => by
    obtain ⟨x, hx, hs⟩ := hinv.idleTcb
    rw [← e, hkt] at hx
    cases hx
    rw [hst] at hs
    cases hs
  obtain ⟨S1, P1, hsc1, BK1⟩ := replyRemove_keepA (i := σ.idleThread) (t := t) rfl hI hti hkt h1
  have F1 : FIA σ1 := replyRemove_fia t r σ ⟨SchedValidA.toFIA hV, hD⟩ _ h1
  have B1 : BAs [t] σ1 := fun u hu x1 sc hx1 hs => by
    obtain rfl := List.mem_singleton.1 hu
    have act : ScActiveAtA σ sc := by
      rcases hsc1 x1 sc hx1 hs with ⟨a, -⟩ | ⟨⟨y, k, hy, ne⟩, -⟩
      · exact (SchedValidA.toFIA hV).1.blk _ xt sc hkt (by rw [hst]; rfl) a
      · exact ⟨y, k, hy, hA sc y k hy ne⟩
    obtain ⟨y, k, hy, a⟩ := act
    obtain ⟨y', hy', g⟩ := S1.scF hy
    exact ⟨x1, sc, hx1, hs, y', k, hy', by unfold scActive at a ⊢; rw [g.rm]; exact a⟩
  have S2 : SIKA σ.idleThread (· = t) (· = t) false σ1 σ2 :=
    PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _))
      (fun o => refillCheck_sikA o) σ1 _ h2
  have F2 : FIA σ2 ∧ BAs [t] σ2 := by
    obtain ⟨⟨o, s⟩, hg, hr⟩ := mem_bindA.1 h2
    have es : σ1 = s := (show PresR (@Eq (State Unit)) (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t) by
      unfold getTcbObjRef; exact threadGet_eqPres _ _) σ1 _ hg
    subst es
    exact refillCheckT_fia o (BAs [t]) (fun _ _ k h => h.ofTKeep k) σ1 ⟨F1, B1⟩ _ hr
  have S3 : SIKA σ.idleThread (· = t) (· = t) false σ2 σ3 := asUser_sikA t _ σ2 _ h3
  obtain ⟨y3, uc3, hy3, e3a⟩ := asUser_memA t _ h3
  have e3a' : σ3 = { σ2 with kheap := Function.update σ2.kheap t (some (.tcb { y3 with tcbArch := archTcbContextSet uc3 y3.tcbArch })) } := e3a
  have F3 : FIA σ3 := by
    rw [e3a']
    exact F2.1.ofTcbUpd hy3 rfl (fun _ => rfl)
  have B3 : BAs [t] σ3 := by
    rw [e3a']
    exact F2.2.tcbUpd hy3 rfl
  have S13 : SIKA σ.idleThread (· = t) (· = t) false σ1 σ3 := S2.trans S3
  have S03 : SIKA σ.idleThread (· = t) (· = t) true σ σ3 := S1.trans S13.up
  obtain ⟨x1, hx1, -⟩ := S1.tcbF hkt
  obtain ⟨x3, hx3, g3⟩ := S03.tcbF hkt
  obtain ⟨x3', hx3', e3c⟩ := threadSet_memA _ t h3c
  have ex : x3' = x3 := by
    rw [hx3] at hx3'
    exact (KernelObject.tcb.inj (Option.some.inj hx3')).symm
  have e3 : σ3c = faultClrA σ3 t x3 := by
    rw [ex] at e3c
    exact e3c
  have F3c : FIA σ3c := by
    rw [e3]
    exact F3.ofTcbUpd hx3 rfl (fun _ => rfl)
  have B3c : BAs [t] σ3c := by
    rw [e3]
    exact B3.tcbUpd hx3 rfl
  have F4 : FIA σ4 ∧ BAs [t] σ4 :=
    setThreadState_fia t ts htsB (BAs [t]) (fun σ p x x' hx h1 h => h.tcbUpd hx h1)
      (fun σ a h => h.act a) σ3c ⟨F3c, B3c⟩ _ h4
  have S4 : SIKA σ.idleThread (· = t) (· = t) false σ3c σ4 :=
    setThreadState_sikA (i := σ.idleThread) (M := (· = t)) (N := (· = t)) (don := false) t rfl ts htsI σ3c _ h4
  have S04c : SIKA σ.idleThread (· = t) (· = t) true (faultClrA σ t xt) σ4 :=
    (S03.clrA hkt hx3).trans (e3 ▸ S4).up
  exact ⟨S04c, F4.1, F4.2 _ (List.mem_singleton_self _)⟩

/-- **No pending switch target is the caller** across the steps of the fault Reply (module docstring). -/
theorem replyFault_noSwA {σ σ1 σ2 σ3 σ3c σ4 : State Unit} {m : McState} {n : Nat} {t r : ObjRef}
    {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt)) (hst : xt.tcbState = .blockedOnReply r)
    (hL : LoopInvA σ m n) (hsw : NoSwA σ)
    (h1 : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1)
    (h2 : ((), σ2) ∈ ((getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t >>=
      ifSporadicCurScTestRefillUnblockCheck) σ1).1)
    {uc : UserContext}
    (h3 : ((), σ3) ∈ (asUser (Z := Unit) t (fun _ => ({((), uc)}, False)) σ2).1)
    (h3c : ((), σ3c) ∈ (threadSet (Z := Unit) (fun tcb => { tcb with tcbFault := none }) t σ3).1)
    {ts : ThreadState} (h4 : ((), σ4) ∈ (setThreadState (Z := Unit) t ts σ3c).1) :
    SwN t σ4 := by
  obtain ⟨-, -, -, -, -, ns1⟩ := replyRemove_stepA hL hkt (Or.inl hst) h1
  have s1 : SwN t σ1 := fun u e => absurd e (ns1 hsw u)
  have s2 : SwN t σ2 := (HT.bind (Q := fun _ => SwN t) (HT.swn (by unfold getTcbObjRef; tpres) t) fun _ =>
    HT.swn (by unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck; tpres) t) σ1 s1 _ h2
  have s3 : SwN t σ3 := HT.swn (asUser_tpres t _) t σ2 s2 _ h3
  have s3c : SwN t σ3c := threadSet_swn t _ σ3 s3 _ h3c
  exact setThreadState_swn t ts σ3c s3c _ h4

end

end Fl4ProofsA64.P3.Sched
