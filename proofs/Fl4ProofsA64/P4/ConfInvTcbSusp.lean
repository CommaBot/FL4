/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `suspend`** (`invokeTcb`'s `suspend`, l4v `suspend_reads_respects`).

`suspend t` is `cancelIpc t` (E2's `cancelIpc_reads_respects`, all five blocked-state classes) followed by a deterministic rest: update the restart PC when the thread is running
(`faultIP := nextIP`), dequeue it from its ready queue, remove it from the release queue, cancel a pending `yieldTo` (clears the context's `yieldFrom` and the thread's `yieldTo`),
and set it `inactive`. The rest is one outcome (`suspendRest_out`: `susMid` then `susEnd`); the thread is the subject's (a thread cap confers `control`), so its TCB is equal in two
related runs, its domain's ready queue is observed or not alike (`rqMap_equiv`), the release queue is compared on the observed part (`ReadsEquiv.relDeq`, with the
unobserved `reprogramTimer`), the context written by the `yieldTo` cancel is written with the same change (`write2_equiv`).

No scheduler premise (`suspend` calls no `rescheduleRequired`). The composition with `cancelIpc` needs the thread's TCB to survive it (`CancelAlive`, [P]: `cancelIpc` only rewrites
objects of the same type). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfTcbBaseD
import Fl4ProofsA64.P4.ConfInvTcbRegs
import Fl4ProofsA64.P4.ConfCancelIpc
import Fl4ProofsA64.P4.ConfRelease
import Fl4ProofsA64.P4.ConfIpcWait
import Fl4ProofsA64.P4.ConfSc
import Fl4ProofsA64.P4.ConfReplyRecv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- `update_restart_pc`'s TCB. -/
def xRpc (x : Tcb) : Tcb :=
  { x with tcbArch := archTcbContextSet (setRegUc (archTcbContextGet x.tcbArch) faultRegister
    ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister)) x.tcbArch }

def xa (x : Tcb) : Tcb := if x.tcbState = .running then xRpc x else x

theorem xa_keep (x : Tcb) : (xa x).tcbDomain = x.tcbDomain ∧ (xa x).tcbPriority = x.tcbPriority ∧ (xa x).tcbYieldTo = x.tcbYieldTo ∧
    (xa x).tcbSchedContext = x.tcbSchedContext := by
  unfold xa; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem updateRestartPc_out {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    updateRestartPc (Z := DetExt) t σ = ({((), updK σ t (.tcb (xRpc x)))}, False) := by
  unfold updateRestartPc
  exact asUser_writeD hk (f := (getRegister nextInstructionRegister).bind (setRegister faultRegister))
    (u := setRegUc (archTcbContextGet x.tcbArch) faultRegister ((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister))
    (by
      rw [nd_bind_one' (show getRegister nextInstructionRegister (archTcbContextGet x.tcbArch) =
        ({((archTcbContextGet x.tcbArch).userRegs nextInstructionRegister, archTcbContextGet x.tcbArch)}, False) from rfl)]
      rfl)

/-- The state after the update, the ready-queue dequeue and the release-queue removal. -/
def susMid (σ : State DetExt) (t : ObjRef) (x : Tcb) : State DetExt :=
  relDeq (rqMap (updK σ t (.tcb (xa x))) (xa x).tcbDomain (xa x).tcbPriority (tcbSchedDequeue t)) t
    (if (rqMap (updK σ t (.tcb (xa x))) (xa x).tcbDomain (xa x).tcbPriority (tcbSchedDequeue t)).releaseQueue ≠ [] ∧
      the (rqMap (updK σ t (.tcb (xa x))) (xa x).tcbDomain (xa x).tcbPriority (tcbSchedDequeue t)).releaseQueue.head? = t then true
    else (rqMap (updK σ t (.tcb (xa x))) (xa x).tcbDomain (xa x).tcbPriority (tcbSchedDequeue t)).reprogramTimer)

theorem susMid_kheap (σ : State DetExt) (t : ObjRef) (x : Tcb) :
    (susMid σ t x).kheap = Function.update σ.kheap t (some (.tcb (xa x))) := by
  unfold susMid rqMap; rw [rqUpd_eq]; rfl

theorem blockStep_updK (σ : State DetExt) (t : ObjRef) (a : KernelObject) (x : Tcb) (ts : ThreadState) :
    blockStep (updK σ t a) t x ts = blockStep σ t x ts := by
  unfold blockStep
  have h1 : (updK σ t a).curThread = σ.curThread := rfl
  have h2 : (updK σ t a).schedulerAction = σ.schedulerAction := rfl
  rw [h1, h2]
  split_ifs <;> simp only [updK_updKD]

/-- The rest of `suspend` after `cancelIpc`. -/
def suspRest (t : ObjRef) : SMonad DetExt Unit := do
  let state ← getThreadState t
  NonDet.when (state = .running) <| updateRestartPc t
  tcbSchedAction tcbSchedDequeue t
  tcbReleaseRemove t
  schedContextCancelYieldTo t
  setThreadState t .inactive

theorem suspend_eq (t : ObjRef) : (suspend t : SMonad DetExt Unit) = (cancelIpc t >>= fun _ => suspRest t) := rfl

theorem restartPart_eq {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    (NonDet.when (x.tcbState = .running) (updateRestartPc t) : SMonad DetExt Unit) σ =
      ({((), updK σ t (.tcb (xa x)))}, False) := by
  unfold NonDet.when
  by_cases h : x.tcbState = .running
  · rw [if_pos h, updateRestartPc_out hk]
    unfold xa; rw [if_pos h]
  · rw [if_neg h]
    unfold xa; rw [if_neg h, updK_selfD hk]; rfl

theorem cancelYield_none {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = none) :
    schedContextCancelYieldTo (Z := DetExt) t σ = ({((), σ)}, False) := by
  unfold schedContextCancelYieldTo
  rw [nd_bind_one (getTcbObjRef_eq hk), hy]
  exact np σ

theorem cancelYield_some {σ : State DetExt} {t scp : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = some scp) (hsc : σ.kheap scp = some (.schedContext c n)) :
    schedContextCancelYieldTo (Z := DetExt) t σ =
      ({((), updK (updK σ scp (.schedContext { c with scYieldFrom := none } n)) t (.tcb { x with tcbYieldTo := none }))}, False) := by
  have hne : scp ≠ t := fun h => by rw [h, hk] at hsc; exact KernelObject.noConfusion (Option.some.inj hsc)
  unfold schedContextCancelYieldTo
  rw [nd_bind_one (getTcbObjRef_eq hk), hy]
  show (updateSchedContext scp (scYieldFromUpdate fun _ => none) >>= fun _ => threadSet (tcbYieldToUpdate fun _ => none) t) σ = _
  rw [nd_bind_one (updateSchedContext_eq _ hsc)]
  have hk' : (updK σ scp (.schedContext (scYieldFromUpdate (fun _ => none) c) n)).kheap t = some (.tcb x) := by
    simp [updK, Function.update_of_ne hne.symm, hk]
  rw [threadSet_eq _ hk']
  rfl

theorem suspRest_none {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = none) :
    suspRest t σ = ({((), blockStep (susMid σ t x) t (xa x) .inactive)}, False) := by
  obtain ⟨hd, hp, hyy, hs⟩ := xa_keep x
  have k1 : (updK σ t (.tcb (xa x))).kheap t = some (.tcb (xa x)) := by simp [updK]
  have kM : (susMid σ t x).kheap t = some (.tcb (xa x)) := by rw [susMid_kheap]; simp
  unfold suspRest
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (restartPart_eq hk), nd_bind_one (tcbSchedAction_eq _ k1),
    nd_bind_one (tcbReleaseRemove_eq _ t)]
  show (schedContextCancelYieldTo t >>= fun _ => setThreadState t .inactive) (susMid σ t x) = _
  rw [nd_bind_one (cancelYield_none kM (by rw [hyy, hy])), setThreadState_block_eq kM rfl]

theorem suspRest_some {σ : State DetExt} {t scp : ObjRef} {x : Tcb} {c : SchedContext} {n : Nat}
    (hk : σ.kheap t = some (.tcb x)) (hy : x.tcbYieldTo = some scp) (hsc : σ.kheap scp = some (.schedContext c n)) :
    suspRest t σ = ({((), blockStep (updK (susMid σ t x) scp (.schedContext { c with scYieldFrom := none } n)) t
      { xa x with tcbYieldTo := none } .inactive)}, False) := by
  obtain ⟨hd, hp, hyy, hs⟩ := xa_keep x
  have hne : scp ≠ t := fun h => by rw [h, hk] at hsc; exact KernelObject.noConfusion (Option.some.inj hsc)
  have k1 : (updK σ t (.tcb (xa x))).kheap t = some (.tcb (xa x)) := by simp [updK]
  have kM : (susMid σ t x).kheap t = some (.tcb (xa x)) := by rw [susMid_kheap]; simp
  have kS : (susMid σ t x).kheap scp = some (.schedContext c n) := by
    rw [susMid_kheap]; simp [Function.update_of_ne hne, hsc]
  unfold suspRest
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (restartPart_eq hk), nd_bind_one (tcbSchedAction_eq _ k1),
    nd_bind_one (tcbReleaseRemove_eq _ t)]
  show (schedContextCancelYieldTo t >>= fun _ => setThreadState t .inactive) (susMid σ t x) = _
  rw [nd_bind_one (cancelYield_some kM (by rw [hyy, hy]) kS)]
  have kF : (updK (updK (susMid σ t x) scp (.schedContext { c with scYieldFrom := none } n)) t
      (.tcb { xa x with tcbYieldTo := none })).kheap t = some (.tcb { xa x with tcbYieldTo := none }) := by simp [updK]
  rw [setThreadState_block_eq kF rfl, blockStep_updK]

/-! ### `reads_respects` -/

theorem susMid_kt (σ : State DetExt) (t : ObjRef) (x : Tcb) : (susMid σ t x).kheap t = some (.tcb (xa x)) := by
  rw [susMid_kheap]; simp

theorem susMid_equiv {aag : PASA L} {l : L} {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (t : ObjRef) (x : Tcb) :
    ReadsEquiv aag (susMid s t x) (susMid s' t x) ∧ AffectsEquiv aag l (susMid s t x) (susMid s' t x) := by
  have w := write2_equiv hI hA t (NonArch.tcb (xa x)) (NonArch.tcb (xa x)) (fun _ => rfl)
  have r := rqMap_equiv w.1 w.2 (xa x).tcbDomain (xa x).tcbPriority (tcbSchedDequeue t)
  unfold susMid
  exact ⟨r.1.relDeq t _ _, r.2.relDeq t _ _⟩

/-- `blockStep` with one new TCB on both sides. -/
theorem blockStep_same {aag : PASA L} {l : L} {s s' : State DetExt} (hI : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (p : ObjRef) (z : Tcb) (ts : ThreadState) :
    ReadsEquiv aag (blockStep s p z ts) (blockStep s' p z ts) ∧ AffectsEquiv aag l (blockStep s p z ts) (blockStep s' p z ts) := by
  have w := write2_equiv hI hA p (NonArch.tcb { z with tcbState := ts }) (NonArch.tcb { z with tcbState := ts }) (fun _ => rfl)
  unfold blockStep
  rw [← hI.curThread, ← hI.schedulerAction]
  split_ifs
  · exact ⟨w.1.schedUpd_same _, w.2.schedUpd_any _ _⟩
  · exact w

/-- The state after `cancelIpc`: the thread's TCB, and the context its `yieldTo` names (if any), are there. -/
def SuspPre (t : ObjRef) (s : State DetExt) : Prop :=
  ∃ x, s.kheap t = some (.tcb x) ∧ (x.tcbYieldTo = none ∨ ∃ scp c n, x.tcbYieldTo = some scp ∧ s.kheap scp = some (.schedContext c n))

theorem suspRest_reads_respects (aag : PASA L) (l : L) (t : ObjRef) (hsub : aag.canRead t) :
    ReadsRespects aag l (SuspPre t) (suspRest t) := by
  intro s s' hI hA ⟨x, hk, hy⟩ ⟨x', hk', hy'⟩ a ha a' ha'
  obtain rfl := tcb_same hI hA hsub hk hk'
  have e := susMid_equiv hI hA t x
  rcases hy with hy | ⟨scp, c, n, hy, hsc⟩ <;> rcases hy' with hy' | ⟨scp', c', n', hy', hsc'⟩
  · rw [suspRest_none hk hy] at ha
    rw [suspRest_none hk' hy'] at ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    have b := blockStep_same e.1 e.2 t (xa x) .inactive
    exact ⟨rfl, b.1, b.2⟩
  · exact absurd (hy.symm.trans hy') (by simp)
  · exact absurd (hy'.symm.trans hy) (by simp)
  · obtain rfl : scp = scp' := Option.some.inj (hy.symm.trans hy')
    rw [suspRest_some hk hy hsc] at ha
    rw [suspRest_some hk' hy' hsc'] at ha'
    obtain rfl := Set.mem_singleton_iff.mp ha
    obtain rfl := Set.mem_singleton_iff.mp ha'
    have w2 := write2_equiv e.1 e.2 scp (NonArch.schedContext { c with scYieldFrom := none } n)
      (NonArch.schedContext { c' with scYieldFrom := none } n') (fun h => by
        have e0 := kheap_eq_of_obs hI hA h
        rw [hsc, hsc'] at e0
        simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e0
        obtain ⟨rfl, rfl⟩ := e0
        rfl)
    have b := blockStep_same w2.1 w2.2 t { xa x with tcbYieldTo := none } .inactive
    exact ⟨rfl, b.1, b.2⟩

/-- **`reads_respects` of `suspend`.** `hkeep` [P]: after `cancelIpc` the thread's TCB and its `yieldTo` context are still there
(`cancelIpc` rewrites objects of the same type: `CancelKeepA`, derivable from `cancelIpc_keepA`). -/
theorem suspend_reads_respects (aag : PASA L) (l : L) (t : ObjRef) (hsub : aag.canRead t)
    (hkeep : ∀ s, CancelPre aag t s → ∀ r ∈ ((cancelIpc t : SMonad DetExt Unit) s).1, SuspPre t r.2) :
    ReadsRespects aag l (CancelPre aag t) (suspend t : SMonad DetExt Unit) := by
  rw [suspend_eq]
  have h := ReadsRespects.seqD (cancelIpc_reads_respects aag l t hsub) (suspRest_reads_respects aag l t hsub)
  intro s s' hI hA hs hs' a ha a' ha'
  exact h s s' hI hA ⟨hs, hkeep s hs⟩ ⟨hs', hkeep s' hs'⟩ a ha a' ha'

end

end Fl4ProofsA64.P4
