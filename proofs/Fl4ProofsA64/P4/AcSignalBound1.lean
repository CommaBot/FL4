/-
P4 (DESIGN.md §9), S1b, AArch64: **the `cancelIpc` of a receive-blocked bound thread, with the thread deferred**
(`NotRecvBound`'s retirement, part (a)). A signal wakes the thread `T` bound to a notification `n` that waits on an
endpoint `e`: `tcbEpDequeue`, `replyUnlinkTcb`, `setThreadState T inactive` (an intermediate TCB no `IntegrityAtomic`
covers, so `T` is the deferred thread of S3a's `SendK`). The endpoint is rewritten by `epUnblock` (the subject may notify
the bound `n`, and `T`'s label receives on `n` and on `e`), the Reply object by `replyUnlinkRecv` with the label of `n`.
No [J]/[P]/[W] premises beyond the policy edges each lemma names.
-/
import Fl4ProofsA64.P4.AcIpcTmo

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- **`tcbEpDequeue` of a thread of another label** (`epUnblock`): the endpoint is rewritten, everything else is
kept. -/
theorem SendK.epDequeueUnblock (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {t e n : ObjRef} {tl : L}
    (hnot : aag.hasAuthTo {aag.subject} .notify n) (hn : (tl, .receive, aag.objAbs n) ∈ aag.policy)
    (he : (tl, .receive, aag.objAbs e) ∈ aag.policy) (hep : e ≠ p)
    {x : Unit × State Z} (h : x ∈ ((tcbEpDequeue t e : SMonad Z Unit) σ).1) :
    SendK aag σ0 p B x.2 ∧ ∃ ep', x.2 = updHeap σ e (.endpoint ep') := by
  unfold tcbEpDequeue at h
  obtain ⟨⟨e0, s1⟩, h1, h2⟩ := bind_mem h
  have es1 : s1 = σ := (getSimpleKo_val KernelObject.endpoint (show (e0, s1) ∈ ((getSimpleKo KernelObject.endpoint e :
    SMonad Z Endpoint) σ).1 from h1)).2
  rw [es1] at h2
  obtain ⟨⟨q0, s2⟩, h3, h4⟩ := bind_mem h2
  have es2 : s2 = σ := (Prod.mk.inj (pure_mem h3)).2
  rw [es2] at h4
  obtain ⟨⟨u, s3⟩, h5, h6⟩ := bind_mem h4
  have es3 : s3 = σ := (Prod.mk.inj (assert_memS h5).2).2
  rw [es3] at h6
  obtain ⟨⟨q1, s4⟩, h7, h8⟩ := bind_mem h6
  have es4 : s4 = σ := (Prod.mk.inj (pure_mem h7)).2
  rw [es4] at h8
  obtain ⟨⟨ep1, s5⟩, h9, h10⟩ := bind_mem h8
  have es5 : s5 = σ := (Prod.mk.inj (pure_mem h9)).2
  rw [es5] at h10
  change x ∈ ((setSimpleKo KernelObject.endpoint e ep1 : SMonad Z Unit) σ).1 at h10
  obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint h10
  have ex2 : x.2 = updHeap σ e (.endpoint ep1) := by rw [ex]
  refine ⟨?_, ep1, ex2⟩
  rw [ex2]
  exact k.write hm hold trivial trivial (fun _ => rfl) rfl (PasRefined.of_epWrite k.pas hold)
    (fun e' => absurd e' hep) (fun _ => IntegrityAtomic.epUnblock old _ tl n hn he hnot)

end

end Fl4ProofsA64.P4
