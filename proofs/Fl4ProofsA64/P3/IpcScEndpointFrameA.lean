/-
P3 (AArch64): endpoint transfers and scheduler steps preserve the IPC
reply stack when their SC changes leave reply lists intact.
-/
import Fl4ProofsA64.P3.IpcScPushTopA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem epStepScUnchangedA {σ σ' : State Unit} (hStep : EpStep σ σ')
    {p : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext x n)) :
    σ'.kheap p = some (.schedContext x n) := by
  rcases hStep.2.2 p with h | ⟨_, _, he, _⟩ | ⟨_, _, he, _, _⟩ | ⟨_, _, he, _, _⟩
  · exact h.trans hk
  all_goals rw [hk] at he; cases he

private theorem epStepReplyOwnerA {σ σ' : State Unit} (hStep : EpStep σ σ')
    {p : ObjRef} {x y : Reply} (hk : σ.kheap p = some (.reply x))
    (hk' : σ'.kheap p = some (.reply y)) :
    ∃ r, σ.kheap p = some (.reply r) ∧ y.replySc = r.replySc := by
  rcases hStep.2.2 p with h | ⟨_, _, he, _⟩ | ⟨r, r', he, he', hsc⟩ | ⟨_, _, he, _, _⟩
  · have eq := KernelObject.reply.inj (Option.some.inj (hk'.symm.trans (h.trans hk)))
    exact ⟨x, hk, congrArg Reply.replySc eq⟩
  · rw [hk] at he
    cases he
  · have eq := KernelObject.reply.inj (Option.some.inj (hk'.symm.trans he'))
    exact ⟨r, he, (congrArg Reply.replySc eq).trans hsc⟩
  · rw [hk] at he
    cases he

theorem endpointStackFrameA {s s' : S} {σ σ' : State Unit} {stack : U64 → List U64}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (w : WritesIn st s s' (EWrite Z.T E R Bf)) (hStep : EpStep σ σ') :
    ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack := by
  apply HS.frame
  · intro r hr
    obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hr
    obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hr
    exact ⟨w.mem_eq na (fun hb => replyLinkOffEp H P PE hr (by omega) (by omega) hb.foot),
      w.mem_eq pa (fun hb => replyLinkOffEp H P PE hr (by omega) (by omega) hb.foot)⟩
  · intro c _ x n hk
    exact ⟨x, n, epStepScUnchangedA hStep hk, rfl⟩
  · intro r hr y hk
    obtain ⟨x, hx, _⟩ := HE.reply r hr
    exact epStepReplyOwnerA hStep hx hk

theorem endpointKeepsIsolatedA {s s' : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) {r : U64} (hr : r ∈ R)
    (h : ReplyIsolatedA (L.mem s) Z.C stack r) (w : WritesIn st s s' (EWrite Z.T E R Bf)) :
    ReplyIsolatedA (L.mem s') Z.C stack r := by
  obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hr
  obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hr
  exact ⟨h.1, (w.mem_eq na (fun hb => replyLinkOffEp H P PE hr (by omega) (by omega) hb.foot)).trans h.2.1,
    (w.mem_eq pa (fun hb => replyLinkOffEp H P PE hr (by omega) (by omega) hb.foot)).trans h.2.2⟩

theorem endpointKeepsVcpuA {s s' : S} (PE : EPlaced Z.T E R Bf) {t : U64} (ht : t ∈ Z.T)
    (w : WritesIn st s s' (EWrite Z.T E R Bf)) :
    L.mem s' (core.num.U64.wrapping_add t 3664#u64) = L.mem s (core.num.U64.wrapping_add t 3664#u64) := by
  apply w.mem_eq (field_aligned (K := 3664#u64) (PE.tcb t ht) (by decide) (by decide))
  apply not_ew_offA PE ht (K := 3664#u64) (by decide) _ (by decide) (by decide)
  change ¬ TWOffN 3664
  unfold TWOffN
  omega

theorem mcsReplyLinksA {s s' : S} {σ σ' : State Unit}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) (F : MFrA (st := st) Z m s s' σ σ') :
    ∀ r ∈ R, L.mem s' (rNextA r) = L.mem s (rNextA r) ∧ L.mem s' (rPrevA r) = L.mem s (rPrevA r) := by
  intro r hr
  obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hr
  obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hr
  exact ⟨F.wr.mem_eq na (replyWordOffSchedA H P hr (by omega) (by omega)).2,
    F.wr.mem_eq pa (replyWordOffSchedA H P hr (by omega) (by omega)).2⟩

theorem mcsReplyFrameA {s s' : S} {σ σ' : State Unit} {stack : U64 → List U64}
    (H : SchedSRN st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf)
    (PE : EPlaced Z.T E R Bf) (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    (F : MFrA (st := st) Z m s s' σ σ')
    (hSc : ∀ p x n, σ.kheap p = some (.schedContext x n) →
      ∃ y, σ'.kheap p = some (.schedContext y n) ∧ y.scReplies = x.scReplies) :
    ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack := by
  apply HS.frame (mcsReplyLinksA H P PE F)
  · intro c _ x n hk
    obtain ⟨y, hy, hEq⟩ := hSc _ _ _ hk
    exact ⟨y, n, hy, hEq⟩
  · intro r hr y hy
    obtain ⟨x, hx, _⟩ := HE.reply r hr
    have hx' := F.keep.obj (specPtr r) (.reply x) hx (fun _ _ e => by cases e) (fun _ e => by cases e)
    exact ⟨x, hx, congrArg Reply.replySc (KernelObject.reply.inj (Option.some.inj (hy.symm.trans hx')))⟩

theorem epStepTcbScA {σ σ' : State Unit} {p : ObjRef} {x y : Tcb} (hStep : EpStep σ σ')
    (hk : σ.kheap p = some (.tcb x)) (hk' : σ'.kheap p = some (.tcb y)) :
    y.tcbSchedContext = x.tcbSchedContext := by
  rcases hStep.2.2 p with h | ⟨_, _, he, _⟩ | ⟨_, _, he, _, _⟩ | ⟨a, b, he, he', e⟩
  · exact congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hk'.symm.trans (h.trans hk))))
  · rw [hk] at he
    cases he
  · rw [hk] at he
    cases he
  · have eqA := KernelObject.tcb.inj (Option.some.inj (he.symm.trans hk))
    have eqB := KernelObject.tcb.inj (Option.some.inj (hk'.symm.trans he'))
    have e' : b.tcbSchedContext = a.tcbSchedContext := by rw [e]
    exact (congrArg Tcb.tcbSchedContext eqB).trans (e'.trans (congrArg Tcb.tcbSchedContext eqA))

theorem schedTcbScA {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    x.tcbSchedContext = optScA m (L.mem s (scA t)) := by
  obtain ⟨y, hy, hs⟩ := H.sch.tcb t ht
  exact (congrArg Tcb.tcbSchedContext (KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hy)))).trans hs


end
end Fl4ProofsA64.P3.Endp
