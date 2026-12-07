/-
P4 (DESIGN.md §9), confidentiality **two-label witnesses** (`P4/ConfWitOut`). The same family `jS`, a different policy: the endpoint
`2` and the partner thread `5` have their own label `mid`, the subject's objects are `lo`, the notification `0` is `hi`. The
subject's cross-label edges `(lo, syncSend / receive, mid)` are in the policy, and `lo` reads the partner through `EpPeer.read`
(`(mid, syncSend, mid)`: the policy's `epSenders` rule), not through `lrefl`. **Why the endpoint is `mid`, not `lo`**: no thread of
another label can have `receive`, `call` or `grant` on an endpoint of the subject's label (`PolicyWf.no_foreign_ep`: the subject
has every authority over itself, so `grant` on the endpoint plus a foreign `receive` forces a `control` edge from the subject). Three tops, each
with its full outcome statement: a plain Send, a plain receive, a receive with a Reply cap (the Call's sender, thread `5`, is the
`mid` one). The policy fits `WitAag`, so the outcome witnesses of `P4/ConfWitOut` apply unchanged. No premises.
-/
import Fl4ProofsA64.P4.ConfWitOut

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

inductive Lb3 | lo | mid | hi
  deriving DecidableEq

/-- The edges between the labels that are not `hi`, but the ones `PolicyWf` rules out: `control` and `grant` from `lo` to `mid`,
`grant` from `mid`, and `receive` / `call` from `mid` to `lo`. -/
def gF3 : AuthGraph Lb3 := {x | x.1 ≠ Lb3.hi ∧ x.2.2 ≠ Lb3.hi ∧ ¬(x.1 = Lb3.lo ∧ x.2.2 = Lb3.mid ∧ (x.2.1 = .control ∨ x.2.1 = .grant)) ∧
  ¬(x.1 = Lb3.mid ∧ x.2.1 = .grant) ∧ ¬(x.1 = Lb3.mid ∧ x.2.2 = Lb3.lo ∧ (x.2.1 = .receive ∨ x.2.1 = .call))}

/-- `0` is `hi`, the endpoint `2` and the partner `5` are `mid`, the rest is `lo`. -/
def aag3 : PASA Lb3 where
  objAbs := fun p => if p = 0 then Lb3.hi else if p = 2 ∨ p = 5 then Lb3.mid else Lb3.lo
  asidAbs := fun _ => Lb3.lo
  irqAbs := fun _ => Lb3.lo
  policy := gF3
  subject := Lb3.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => {Lb3.lo, Lb3.mid}
  replyGrantLabels := ∅

theorem aag3_rg : aag3.replyGrantLabels = ∅ := rfl

set_option maxHeartbeats 3000000 in
theorem aag3_wf : aag3.PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals (try casesm* Lb3)
  all_goals simp_all [aag3, gF3, aag3_rg]

/-- **No thread of another label has `receive`, `call` or `grant` on an endpoint of the subject's label.** -/
theorem PolicyWf.no_foreign_ep {L : Type} {aag : PASA L} (hwf : aag.PolicyWf) {x : L} {a : Auth}
    (ha : a = .receive ∨ a = .call ∨ a = .grant) (h : (x, a, aag.subject) ∈ aag.policy) : x = aag.subject := by
  obtain ⟨c1, c2, c3, -, -, -, -, -, c9, -⟩ := hwf
  rcases ha with rfl | rfl | rfl
  · exact (c1 x (c3 _ _ _ (c2 .grant) h).1).symm
  · exact (c1 x (c9 x _ _ h (c2 .receive) (c2 .grant)).2).symm
  · exact (c1 x (c3 x _ _ h (c2 .receive)).2).symm

theorem gF3_reads {d : Lb3} (h : SubjectReads gF3 Lb3.lo d) : d ≠ Lb3.hi := by
  induction h <;> first
    | decide
    | exact (‹_ ∈ gF3›).1
    | exact (‹_ ∈ gF3›).2.1
    | assumption

theorem aag3_lab {p : ObjRef} (hp : p ≠ 0) :
    ((p = 2 ∨ p = 5) ∧ aag3.objAbs p = Lb3.mid) ∨ (¬(p = 2 ∨ p = 5) ∧ aag3.objAbs p = Lb3.lo) := by
  have e : aag3.objAbs p = if p = 2 ∨ p = 5 then Lb3.mid else Lb3.lo := if_neg hp
  by_cases h : p = 2 ∨ p = 5
  · exact Or.inl ⟨h, by rw [e, if_pos h]⟩
  · exact Or.inr ⟨h, by rw [e, if_neg h]⟩

theorem aag3_obj {p : ObjRef} (hp : p ≠ 0) : aag3.objAbs p ≠ Lb3.hi := by
  rcases aag3_lab hp with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> decide

theorem aag3_peer : EpPeer aag3 5 2 :=
  ⟨.syncSend, Or.inl rfl, by
    have e5 : aag3.objAbs 5 = Lb3.mid := by simp [aag3]
    have e2 : aag3.objAbs 2 = Lb3.mid := by simp [aag3]
    show (aag3.objAbs 5, Auth.syncSend, aag3.objAbs 2) ∈ gF3
    rw [e5, e2]; simp [gF3]⟩

theorem aag3_rd2 : aag3.canRead 2 := by
  have e : aag3.objAbs 2 = Lb3.mid := by simp [aag3]
  show SubjectReads gF3 Lb3.lo (aag3.objAbs 2)
  rw [e]; exact .ep (auth := .syncSend) (by simp [gF3]) (Or.inl rfl)

/-- The edges of the family states that the policy has: not the excluded ones (`control` and `grant`, and anything out of the
endpoint `2` or the partner `5` to another label). -/
def ex3 (x : ObjRef) (a : Auth) (y : ObjRef) : Prop := a = .control ∨ a = .grant ∨ ((x = 2 ∨ x = 5) ∧ y ≠ 2 ∧ y ≠ 5)

theorem aag3_hall : ∀ x y a, x ≠ 0 → y ≠ 0 → ¬ ex3 x a y → (aag3.objAbs x, a, aag3.objAbs y) ∈ gF3 := by
  intro x y a hx hy hn
  unfold ex3 at hn
  rcases aag3_lab hx with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases aag3_lab hy with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] <;>
    simp_all [gF3]

theorem tcbSt_ne_control {st : ThreadState} {o : ObjRef} {a : Auth} (h : (o, a) ∈ tcbStToAuth st) : a ≠ .control := by
  rintro rfl
  cases st <;> simp [tcbStToAuth] at h

/-- **Every state that is `WitSt` and `Good` is `PasRefined` for the two-label policy.** -/
theorem aag3_refined {σ : State Unit} (S : WitSt σ) (G : Good σ) : PasRefined aag3 σ := by
  have hst : ∀ t x o a, σ.kheap t = some (.tcb x) → (o, a) ∈ tcbStToAuth x.tcbState → ¬ ex3 t a o := by
    intro t x o a hk h hn
    obtain ⟨hI, -⟩ := G.tcb t x hk
    obtain ⟨hg, ho⟩ := hI o a h
    unfold ex3 at hn
    rcases hn with rfl | rfl | ⟨ht, h2, h5⟩
    · exact tcbSt_ne_control h rfl
    · exact hg rfl
    · rcases ht with rfl | rfl
      · obtain ⟨q, hq⟩ := G.q2; rw [hk] at hq; cases hq
      · exact h2 (ho rfl)
  have hbd : ∀ t x n a, σ.kheap t = some (.tcb x) → x.tcbBoundNotification = some n →
      (a = .receive ∨ a = .reset ∨ a = .timerBound) → ¬ ex3 t a n := by
    intro t x n a hk hb ha hn
    unfold ex3 at hn
    rcases hn with rfl | rfl | ⟨ht, -⟩
    · rcases ha with h | h | h <;> cases h
    · rcases ha with h | h | h <;> cases h
    · rcases ht with rfl | rfl
      · obtain ⟨q, hq⟩ := G.q2; rw [hk] at hq; cases hq
      · rw [(G.tcb 5 x hk).2 rfl] at hb; cases hb
  have hrp : ∀ r y t, σ.kheap r = some (.reply y) → y.replyTcb = some t → ¬ ex3 r .reply t := by
    intro r y t hk _ hn
    unfold ex3 at hn
    rcases hn with h | h | ⟨hr, -⟩
    · cases h
    · cases h
    · rcases hr with rfl | rfl
      · obtain ⟨q, hq⟩ := G.q2; rw [hk] at hq; cases hq
      · obtain ⟨z, hz⟩ := G.t5; rw [hk] at hz; cases hz
  have hcap : ∀ ptr e b R a, capsOfState σ ptr = some (.endpointCap e b R) → a ∈ capAuthConferred (.endpointCap e b R) →
      ¬ ex3 ptr.1 a e := by
    intro ptr e b R a h ha hn
    obtain ⟨n, cs, hk, hcs⟩ := S.capsEp h
    have hR := G.cn _ _ _ _ _ _ _ hk hcs
    unfold ex3 at hn
    rcases hn with rfl | rfl | ⟨hp, -⟩
    · simp [capAuthConferred, capRightsToAuth, hR] at ha
    · simp [capAuthConferred, capRightsToAuth, hR] at ha
    · rcases hp with hp | hp
      · obtain ⟨q, hq⟩ := G.q2; rw [hp] at hk; rw [hk] at hq; cases hq
      · obtain ⟨z, hz⟩ := G.t5; rw [hp] at hk; rw [hk] at hz; cases hz
  exact pasRefined_wit aag3 S aag3_wf (fun i => by simp [aag3])
    (fun p hp => by rcases aag3_lab hp with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp [aag3])
    ex3 aag3_hall hcap hst hbd hrp (fun t x ep r pl hk hs => absurd hs (G.nrr t x ep r pl hk))

/-- The two-label policy fits the outcome witnesses; the partner `5` is read through `EpPeer.read`. -/
theorem A3 : WitAag aag3 Lb3.lo where
  lsub := rfl
  refined := fun _ S G => aag3_refined S G
  hidden := fun h => gF3_reads h (by simp [aag3])
  cap4 := by simp [aag3]
  rd1 := by
    have e : aag3.objAbs 1 = Lb3.lo := by simp [aag3]
    show SubjectReads gF3 Lb3.lo (aag3.objAbs 1)
    rw [e]; exact .lrefl
  rd5 := aag3_peer.read aag3_rd2

theorem sendIpc_plain_outcome3 :
    FullOutcome aag3 Lb3.lo (sendIpc (Z := Unit) true false 7 false false false 1 2) (fSend none) :=
  FullOutcome.of_core A3 (fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) (fSend_q none) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)))
      (jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => by cases h) (tiF_run 1) (tiF_rcv none)))
    (sendIpc_plain_core_gen A3)

theorem receiveIpc_plain_outcome3 :
    FullOutcome aag3 Lb3.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true .nullCap) (fRecv plP) :=
  FullOutcome.of_core A3 (fun o ho => fRecv_ok plP o (ntfn_ok ho)) (fRecv_q plP) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fRecv_ok plP o (ntfn_ok ho)))
      (jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) (tiF_snd plP rfl)))
    (receiveIpc_plain_core_gen A3)

theorem receiveIpc_call_outcome3 :
    FullOutcome aag3 Lb3.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 {}) true (.replyCap 3 {})) (fRecv clP) :=
  FullOutcome.of_core A3 (fun o ho => fRecv_ok clP o (ntfn_ok ho)) (fRecv_q clP) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fRecv_ok clP o (ntfn_ok ho)))
      (jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) (tiF_snd clP rfl)))
    (receiveIpc_call_core_gen A3)

end

end Fl4ProofsA64.P4
