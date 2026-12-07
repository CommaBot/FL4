/-
P4 (DESIGN.md §9), S3a, AArch64: **what `PolicyWf` does not give when `Call` links a Reply object** (G15).
`StateObjsToPolicy.replyCapTcb` gives every holder of a cap to Reply `r` the authority `replyCapRightsToAuth` of that
cap's rights over `r.replyTcb`; the default Reply cap has Grant (`Retype`), which confers every authority. G2 makes the
holder's label that of `r`. So `replyPush`'s link `r.replyTcb := caller` keeps `PasRefined` only with every authority from
`r`'s label over the caller's.

`gapAag`: label `0` the subject (the caller), `1` the server (and its Reply object), `4` the endpoint. It has the caller's
`call`, the server's `receive`, and every edge `PolicyWf` derives from them, and no `control` / `grant` of `1` over `0`.
Policy level only: that a concrete state with `PasRefined` realizes it is not machine-checked. No premises.
-/
import Fl4ProofsA64.P4.AcDefs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-- Every authority. -/
def gapAuths : List Auth :=
  [.control, .receive, .syncSend, .notify, .reset, .grant, .call, .reply, .write, .read, .deleteDerived,
    .asidPoolMapsAsid, .schedBind, .timerBound, .ntfnBind]

def gapEdges : List (Fin 5 × Auth × Fin 5) :=
  gapAuths.map (fun a => (0, a, 0)) ++
  [(0, .call, 4), (0, .syncSend, 4), (1, .receive, 4), (1, .reply, 0), (0, .deleteDerived, 1),
    (0, .schedBind, 1), (1, .schedBind, 0), (1, .schedBind, 1)]

def gapAag : PASA (Fin 5) where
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
  have h1 : ∀ x ∈ gapEdges, x.1 = 0 → x.2.1 = .control → (0 : Fin 5) = x.2.2 := by decide
  have h2 : ∀ a : Auth, ((0 : Fin 5), a, (0 : Fin 5)) ∈ gapEdges := by
    intro a; cases a <;> decide
  have h3 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .grant → y.2.1 = .receive → x.2.2 = y.2.2 →
      (x.1, Auth.control, y.1) ∈ gapEdges ∧ (y.1, Auth.control, x.1) ∈ gapEdges := by decide
  have h5 : ∀ x ∈ gapEdges, x.2.1 = .call → (x.1, Auth.syncSend, x.2.2) ∈ gapEdges := by decide
  have h6 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .call → y.2.1 = .receive → x.2.2 = y.2.2 →
      (y.1, Auth.reply, x.1) ∈ gapEdges := by decide
  have h7 : ∀ x ∈ gapEdges, x.2.1 = .reply → (x.2.2, Auth.deleteDerived, x.1) ∈ gapEdges := by decide
  have h8 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .deleteDerived → y.2.1 = .deleteDerived → x.2.2 = y.1 →
      (x.1, Auth.deleteDerived, y.2.2) ∈ gapEdges := by decide
  have h9 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, ∀ z ∈ gapEdges, x.2.1 = .call → y.2.1 = .receive → z.2.1 = .grant →
      x.2.2 = y.2.2 → z.1 = y.1 → z.2.2 = y.2.2 →
      (x.1, Auth.control, y.1) ∈ gapEdges ∧ (y.1, Auth.control, x.1) ∈ gapEdges := by decide
  have h10 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .receive → y.2.1 = .schedBind → x.2.2 = y.1 →
      (y.2.2, Auth.schedBind, x.1) ∈ gapEdges := by decide
  have h13 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, ∀ z ∈ gapEdges, x.2.1 = .syncSend → y.2.1 = .receive →
      z.2.1 = .schedBind → x.2.2 = y.2.2 → z.2.2 = x.1 → (z.1, Auth.schedBind, y.1) ∈ gapEdges := by decide
  have h14 : ∀ x ∈ gapEdges, ∀ y ∈ gapEdges, x.2.1 = .reply → y.2.1 = .schedBind → y.2.2 = x.1 →
      (y.1, Auth.schedBind, x.2.2) ∈ gapEdges := by decide
  have h15 : ∀ x ∈ gapEdges, x.2.1 = .ntfnBind → (x.2.2, Auth.schedBind, x.1) ∈ gapEdges := by decide
  refine ⟨?_, h2, ?_, fun h => h.elim, ?_, ?_, ?_, ?_, ?_, ?_, fun h => h.elim, fun h => h.elim, ?_, ?_, ?_⟩
  · exact fun a h => h1 _ h rfl rfl
  · exact fun s r ep hg hr => h3 _ hg _ hr rfl rfl rfl
  · exact fun s ep h => h5 _ h rfl
  · exact fun s r ep hc hr => h6 _ hc _ hr rfl rfl rfl
  · exact fun s r h => h7 _ h rfl
  · exact fun a b c hx hy => h8 _ hx _ hy rfl rfl rfl
  · exact fun s r ep hc hr hg => h9 _ hc _ hr _ hg rfl rfl rfl rfl rfl rfl
  · exact fun t n sc hr hs => h10 _ hr _ hs rfl rfl rfl
  · exact fun s t ep sc hx hy hz => h13 _ hx _ hy _ hz rfl rfl rfl rfl rfl
  · exact fun t c sc hx hy => h14 _ hx _ hy rfl rfl rfl
  · exact fun s n h => h15 _ h rfl

/-- The default Reply cap's rights confer `control`, which the policy does not give the server over the caller. -/
theorem gap_replyGrant : Auth.control ∈ replyCapRightsToAuth {.allowGrant, .allowWrite} ∧
    ((1 : Fin 5), Auth.control, (0 : Fin 5)) ∉ gapAag.policy := by
  refine ⟨Or.inr (by simp), ?_⟩
  show _ ∉ gapEdges; decide

end Fl4ProofsA64.P4
