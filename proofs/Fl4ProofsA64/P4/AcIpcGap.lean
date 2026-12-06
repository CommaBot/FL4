/-
P4 (DESIGN.md §9), S3a, AArch64: **what `PolicyWf` does not give an IPC `Call` with donation.** One well-formed policy
(`gapAag`) with every edge the entry state of the following scenario confers, and without the edges the kernel's writes
need. Labels: `0` the subject (calls), `1` a passive server blocked receiving on the endpoint with Reply object `r`,
`2` a third party holding a second cap to `r`, `3` the label of `r`, `4` the endpoint, `5` the label of the scheduling
context the subject runs on.

Held: the subject's `call` cap; the server's receive; both reply caps (`reply` over `3`); the context bound to the
subject (`(5, schedBind, 0)`).
Not implied (`gap_*`):
* donation: `(5, schedBind, 1)`, and `(0, schedBind, 1)` even for a context of the subject's own label
  (`PasRefined` needs it: `StateObjsToPolicy.tcbSc` / `.scTcb`);
* linking `r.replyTcb := subject`: `(2, reply, 0)` (`StateObjsToPolicy.replyCapTcb`);
* the guards of `replyLink` / `replyUnlinkRecv`: `(3, receive, 4)`;
* writing a context of another label: the subject has neither `reply` nor `schedBind` over `5`, and `5` is not a subject
  (`tcbCallDonate`, `replyScUnlink`, `scReturn`, `scLink`).

No premises.
-/
import Fl4ProofsA64.P4.AcDefs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64

/-- Every authority. -/
def gapAuths : List Auth :=
  [.control, .receive, .syncSend, .notify, .reset, .grant, .call, .reply, .write, .read, .deleteDerived,
    .asidPoolMapsAsid, .schedBind, .timerBound]

def gapEdges : List (Fin 6 × Auth × Fin 6) :=
  gapAuths.map (fun a => (0, a, 0)) ++
  [(0, .call, 4), (0, .syncSend, 4), (1, .receive, 4), (1, .reply, 0), (0, .deleteDerived, 1),
    (5, .schedBind, 0), (1, .reply, 3), (3, .deleteDerived, 1), (2, .reply, 3), (3, .deleteDerived, 2)]

def gapAag : PASA (Fin 6) where
  objAbs _ := 0
  asidAbs _ := 0
  irqAbs _ := 0
  policy := {e | e ∈ gapEdges}
  subject := 0
  mayActivate := True
  mayEditReadyQueues := True
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs _ := Set.univ

set_option maxRecDepth 8000 in
theorem gapAag_wf : gapAag.PolicyWf := by
  have h1 : ∀ x ∈ gapEdges, x.1 = 0 → x.2.1 = .control → (0 : Fin 6) = x.2.2 := by decide
  have h2 : ∀ a : Auth, ((0 : Fin 6), a, (0 : Fin 6)) ∈ gapEdges := by
    intro a; cases a <;> decide
  have h3 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .grant → y.2.1 = .receive → x.2.2 = y.2.2 →
      (x.1, Auth.control, y.1) ∈ gapEdges ∧ (y.1, Auth.control, x.1) ∈ gapEdges := by decide
  have h5 : ∀ x ∈ gapEdges, x.2.1 = .call → (x.1, Auth.syncSend, x.2.2) ∈ gapEdges := by decide
  have h6 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .call → y.2.1 = .receive → x.2.2 = y.2.2 →
      (y.1, Auth.reply, x.1) ∈ gapEdges := by decide
  have h7 : ∀ x ∈ gapEdges, x.2.1 = .reply → (x.2.2, Auth.deleteDerived, x.1) ∈ gapEdges := by decide
  have h8 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .deleteDerived → y.2.1 = .deleteDerived → x.2.2 = y.1 →
      (x.1, Auth.deleteDerived, y.2.2) ∈ gapEdges := by decide
  have h10 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .receive → y.2.1 = .schedBind → x.2.2 = y.1 →
      (y.2.2, Auth.schedBind, x.1) ∈ gapEdges := by decide
  refine ⟨?_, h2, ?_, fun h => h.elim, ?_, ?_, ?_, ?_, ?_, ?_, fun h => h.elim, fun h => h.elim⟩
  · exact fun a h => h1 _ h rfl rfl
  · exact fun s r ep hg hr => h3 _ hg _ hr rfl rfl rfl
  · exact fun s ep h => h5 _ h rfl
  · exact fun s r ep hc hr => h6 _ hc _ hr rfl rfl rfl
  · exact fun s r h => h7 _ h rfl
  · exact fun a b c hx hy => h8 _ hx _ hy rfl rfl rfl
  · intro s r ep hc _ hg
    have hg0 : ∀ x ∈ gapEdges, x.2.1 = .grant → x.1 = 0 ∧ x.2.2 = 0 := by decide
    have hc0 : ∀ x ∈ gapEdges, x.2.1 = .call → x.2.2 = 0 → x.1 = 0 := by decide
    obtain ⟨er, ee⟩ := hg0 _ hg rfl
    have es : s = 0 := hc0 _ hc rfl ee
    have er' : r = 0 := er
    subst es er'
    exact ⟨h2 _, h2 _⟩
  · exact fun t n sc hr hs => h10 _ hr _ hs rfl rfl rfl

theorem gap_donate : ((5 : Fin 6), Auth.schedBind, (1 : Fin 6)) ∉ gapAag.policy ∧
    ((0 : Fin 6), Auth.schedBind, (1 : Fin 6)) ∉ gapAag.policy := by
  constructor <;> show _ ∉ gapEdges <;> decide

theorem gap_replyCapHolder : ((2 : Fin 6), Auth.reply, (0 : Fin 6)) ∉ gapAag.policy := by
  show _ ∉ gapEdges; decide

theorem gap_replyLabel : ((3 : Fin 6), Auth.receive, (4 : Fin 6)) ∉ gapAag.policy := by
  show _ ∉ gapEdges; decide

theorem gap_foreignSc : ¬ gapAag.hasAuthToLabel {gapAag.subject} .reply (5 : Fin 6) ∧
    ¬ gapAag.hasAuthToLabel {gapAag.subject} .schedBind (5 : Fin 6) ∧
    (5 : Fin 6) ∉ ({gapAag.subject} : Set (Fin 6)) := by
  have key : ∀ a : Auth, a = .reply ∨ a = .schedBind → ((0 : Fin 6), a, (5 : Fin 6)) ∉ gapEdges := by
    rintro a (rfl | rfl) <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    have e : s = 0 := hs
    subst e
    exact key _ (Or.inl rfl) h
  · rintro ⟨s, hs, h⟩
    have e : s = 0 := hs
    subst e
    exact key _ (Or.inr rfl) h
  · intro h
    have e : (5 : Fin 6) = 0 := h
    exact absurd e (by decide)

end Fl4ProofsA64.P4
