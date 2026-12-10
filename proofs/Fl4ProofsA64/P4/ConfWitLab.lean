/-
P4 (DESIGN.md §9), confidentiality **two-label witnesses** (`P4/ConfWitOut`). The same family `jS`, a different policy `aagB e`:
the subject's objects are `lo`, the partner thread `5` is `mid`, the notification `0` is `hi`, and the endpoint `2` has the label `e`.
Three tops, each with its full outcome statement, on 3 of the 13 operations of `ConfWitOut`:
* a plain Send (partner is the *receiver*) and a receive with a Reply cap (partner is the Call's sender): `e = mid`. The subject's
  `(lo, syncSend / receive, mid)` edges are in the policy, and `lo` reads the receiver through `EpPeer.read` from the `mid` endpoint.
  **Why the endpoint is `mid` here, not `lo`**: a *receiver* of another label on a `lo` endpoint is impossible, no thread of another
  label can have `receive`, `call` or `grant` on an endpoint of the subject's label (`PolicyWf.no_foreign_ep`: the subject has
  every authority over itself, so `grant` on the endpoint plus a foreign `receive` forces a `control` edge from the subject).
* a plain receive (partner is a plain *sender*): `e = lo`. The partner's edge `(mid, syncSend, lo)` is allowed
  (`no_foreign_ep` does not cover `syncSend`), so `lo` reads the partner through `EpPeer.read` from its own endpoint, not `lrefl`.
The policies fit `WitAag`, so the outcome witnesses of `P4/ConfWitOut` apply unchanged. No premises.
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

/-- `0` is `hi`, the endpoint `2` has the label `e`, the partner `5` is `mid`, the rest is `lo`. -/
def aagB (e : Lb3) : PASA Lb3 where
  objAbs := fun p => if p = 0 then Lb3.hi else if p = 2 then e else if p = 5 then Lb3.mid else Lb3.lo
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

abbrev aag3 : PASA Lb3 := aagB .mid
abbrev aag4 : PASA Lb3 := aagB .lo

theorem aagB_rg (e : Lb3) : (aagB e).replyGrantLabels = ∅ := rfl

set_option maxHeartbeats 3000000 in
theorem aagB_wf (e : Lb3) : (aagB e).PolicyWf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals (try casesm* Lb3)
  all_goals simp_all [aagB, gF3, aagB_rg]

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

section
variable {e : Lb3}

theorem aB_eq (e : Lb3) {p : ObjRef} (hp : p ≠ 0) :
    (aagB e).objAbs p = if p = 2 then e else if p = 5 then Lb3.mid else Lb3.lo := if_neg hp

theorem aB_2 : (aagB e).objAbs 2 = e := by simp [aagB]

theorem aB_lm (he : e = .lo ∨ e = .mid) {p : ObjRef} (hp : p ≠ 0) :
    (aagB e).objAbs p = .lo ∨ (aagB e).objAbs p = .mid := by
  rw [aB_eq e hp]
  split_ifs <;> first | exact he | simp

theorem aB_mid {p : ObjRef} (h : (aagB e).objAbs p = .mid) : p = 2 ∨ p = 5 := by
  by_cases hp : p = 0
  · have : (aagB e).objAbs 0 = Lb3.hi := by simp [aagB]
    rw [hp, this] at h; cases h
  · rw [aB_eq e hp] at h
    split_ifs at h with h2 h5
    · exact Or.inl h2
    · exact Or.inr h5

/-- The edges of the family states that the policy has: not `control` and `grant`, and not `receive` / `call` from `mid` to `lo`. -/
def exB (e : Lb3) (x : ObjRef) (a : Auth) (y : ObjRef) : Prop :=
  (a = .control ∧ (aagB e).objAbs x ≠ (aagB e).objAbs y) ∨ a = .grant ∨ ((aagB e).objAbs x = .mid ∧ (aagB e).objAbs y = .lo ∧ (a = .receive ∨ a = .call))

theorem aB_hall (he : e = .lo ∨ e = .mid) :
    ∀ x y a, x ≠ 0 → y ≠ 0 → ¬ exB e x a y → ((aagB e).objAbs x, a, (aagB e).objAbs y) ∈ gF3 := by
  intro x y a hx hy hn
  unfold exB at hn
  rcases aB_lm he hx with h1 | h1 <;> rcases aB_lm he hy with h2 | h2 <;> rw [h1, h2] <;> simp only [h1, h2] at hn <;> simp_all [gF3]

theorem tcbSt_ne_control {st : ThreadState} {o : ObjRef} {a : Auth} (h : (o, a) ∈ tcbStToAuth st) : a ≠ .control := by
  rintro rfl
  cases st <;> simp [tcbStToAuth] at h

/-- **Every state that is `WitSt` and `Good` is `PasRefined` for `aagB e`**, when the partner's authorities `Q` do not include
`receive` / `call` on a `lo` endpoint. -/
theorem aB_refined {Q : Auth → Prop} (he : e = .lo ∨ e = .mid) (hQ : e = .lo → ∀ a, Q a → a ≠ .receive ∧ a ≠ .call)
    {σ : State Unit} (S : WitSt σ) (G : Good Q σ) : PasRefined (aagB e) σ := by
  have hcn : ∀ ptr o r g a, capsOfState σ ptr = some (.cnodeCap o r g) → a ∈ capAuthConferred (.cnodeCap o r g) → ¬ exB e ptr.1 a o := by
    intro ptr o r g a h ha hn
    obtain ⟨x, hk, hc, -⟩ := S.capsCn h
    rcases (G.tcb _ x hk).2.2 with h0 | ⟨ht1, r', g', h1⟩
    · rw [h0] at hc; cases hc
    · rw [h1] at hc
      cases hc
      rw [ht1] at hn
      have hg : a = .control := by simpa [capAuthConferred] using ha
      subst hg
      unfold exB at hn
      simp [aagB] at hn
  have hst : ∀ t x o a, σ.kheap t = some (.tcb x) → (o, a) ∈ tcbStToAuth x.tcbState → ¬ exB e t a o := by
    intro t x o a hk h hn
    obtain ⟨hI, -⟩ := G.tcb t x hk
    obtain ⟨hg, ho⟩ := hI o a h
    unfold exB at hn
    rcases hn with ⟨rfl, -⟩ | rfl | ⟨hm, hl, ha⟩
    · exact tcbSt_ne_control h rfl
    · exact hg rfl
    · rcases aB_mid hm with rfl | rfl
      · obtain ⟨q, hq⟩ := G.q2; rw [hk] at hq; cases hq
      · obtain ⟨rfl, hqa⟩ := ho rfl
        rw [aB_2] at hl
        obtain ⟨n1, n2⟩ := hQ hl a hqa
        rcases ha with ha | ha
        · exact n1 ha
        · exact n2 ha
  have hbd : ∀ t x n a, σ.kheap t = some (.tcb x) → x.tcbBoundNotification = some n →
      (a = .receive ∨ a = .reset ∨ a = .timerBound) → ¬ exB e t a n := by
    intro t x n a hk hb ha hn
    unfold exB at hn
    rcases hn with ⟨rfl, -⟩ | rfl | ⟨hm, -, -⟩
    · rcases ha with h | h | h <;> cases h
    · rcases ha with h | h | h <;> cases h
    · rcases aB_mid hm with rfl | rfl
      · obtain ⟨q, hq⟩ := G.q2; rw [hk] at hq; cases hq
      · rw [(G.tcb 5 x hk).2.1 rfl] at hb; cases hb
  have hrp : ∀ r y t, σ.kheap r = some (.reply y) → y.replyTcb = some t → ¬ exB e r .reply t := by
    intro r y t _ _ hn
    unfold exB at hn
    rcases hn with ⟨h, -⟩ | h | ⟨-, -, h | h⟩ <;> cases h
  have hcap : ∀ ptr c b R a, capsOfState σ ptr = some (.endpointCap c b R) → a ∈ capAuthConferred (.endpointCap c b R) →
      ¬ exB e ptr.1 a c := by
    intro ptr c b R a h ha hn
    obtain ⟨n, cs, hk, hcs⟩ := S.capsEp h
    have hR := G.cn _ _ _ _ _ _ _ hk hcs
    unfold exB at hn
    rcases hn with ⟨rfl, -⟩ | rfl | ⟨hm, -, -⟩
    · simp [capAuthConferred, capRightsToAuth, hR] at ha
    · simp [capAuthConferred, capRightsToAuth, hR] at ha
    · rcases aB_mid hm with hp | hp
      · obtain ⟨q, hq⟩ := G.q2; rw [hp] at hk; rw [hk] at hq; cases hq
      · obtain ⟨z, hz⟩ := G.t5; rw [hp] at hk; rw [hk] at hz; cases hz
  have hfr : ∀ ptr p R vms md a o, capsOfState σ ptr = some (.archObjectCap (.frameCap p R vms false md)) →
      a ∈ capAuthConferred (.archObjectCap (.frameCap p R vms false md)) →
      o ∈ objRefsAc (.archObjectCap (.frameCap p R vms false md)) → ¬ exB e ptr.1 a o := by
    intro ptr p R vms md a o _ ha _ hn
    simp only [capAuthConferred, archCapAuthConferred, vspaceCapRightsToAuth, Set.mem_setOf_eq] at ha
    unfold exB at hn
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hn with ⟨h, -⟩ | h | ⟨-, -, h | h⟩ <;> cases h
  have hsb : ∀ x y, x ≠ 0 → y ≠ 0 → ¬ exB e x .schedBind y := by
    intro x y _ _ hn
    unfold exB at hn
    rcases hn with ⟨h, -⟩ | h | ⟨-, -, h | h⟩ <;> cases h
  have hext : ∀ ptr c a y, ExtCap c → capsOfState σ ptr = some c → ((a ∈ capAuthConferred c ∧ y ∈ objRefsAc c) ∨ (a = .control ∧ y ∈ untypedRange c)) →
      ¬ exB e ptr.1 a y := by
    intro ptr c a y hx hc hm hn
    obtain ⟨n, cs, hk⟩ := S.capsExt hc hx
    obtain ⟨hp0, -⟩ := S.caps hc
    have hp2 : ptr.1 ≠ 2 := fun e' => by obtain ⟨q, hq⟩ := G.q2; rw [e'] at hk; rw [hk] at hq; cases hq
    have hp5 : ptr.1 ≠ 5 := fun e' => by obtain ⟨z, hz⟩ := G.t5; rw [e'] at hk; rw [hk] at hz; cases hz
    obtain ⟨hy0, hy2, hy5⟩ := hx.ne (by rcases hm with ⟨-, h⟩ | ⟨-, h⟩; exacts [Or.inl h, Or.inr h])
    have lx : (aagB e).objAbs ptr.1 = .lo := by rw [aB_eq e hp0, if_neg hp2, if_neg hp5]
    have ly : (aagB e).objAbs y = .lo := by rw [aB_eq e hy0, if_neg hy2, if_neg hy5]
    have ha : a = .control := by
      rcases hm with ⟨h, -⟩ | ⟨h, -⟩
      · exact hx.auth h
      · exact h
    subst ha
    unfold exB at hn
    rcases hn with ⟨-, hne⟩ | h | ⟨-, -, h | h⟩
    · exact hne (by rw [lx, ly])
    all_goals cases h
  have hirqe : ∀ x i, x ≠ 0 → ((aagB e).objAbs x, Auth.control, (aagB e).irqAbs i) ∈ gF3 := by
    intro x i hx
    show ((aagB e).objAbs x, Auth.control, Lb3.lo) ∈ gF3
    rcases aB_lm he hx with h | h <;> (rw [h]; simp [gF3])
  exact pasRefined_wit (aagB e) S (aagB_wf e) (fun i => by simp [aagB])
    (fun p hp => by rcases aB_lm he hp with h | h <;> rw [h] <;> simp [aagB])
    (exB e) (aB_hall he) hcap hcn hext hirqe hst hbd hrp hsb hfr (fun t x ep r pl hk hs => absurd hs (G.nrr t x ep r pl hk))

/-- `aagB e` fits the outcome witnesses, given that the subject reads the endpoint `2` and the partner `5` may be queued at it. -/
theorem aB_wit {Q : Auth → Prop} (he : e = .lo ∨ e = .mid) (hQ : e = .lo → ∀ a, Q a → a ≠ .receive ∧ a ≠ .call)
    (rd2 : (aagB e).canRead 2) (peer : EpPeer (aagB e) 5 2) : WitAag (aagB e) Lb3.lo Q where
  lsub := rfl
  refined := fun _ S G => aB_refined he hQ S G
  hidden := fun h => gF3_reads h (by simp [aagB])
  cap4 := by simp [aagB]
  rd1 := by
    have e1 : (aagB e).objAbs 1 = Lb3.lo := by simp [aagB]
    show SubjectReads gF3 Lb3.lo ((aagB e).objAbs 1)
    rw [e1]; exact .lrefl
  rd5 := peer.read rd2

end

/-- The endpoint is `mid`: the subject reads it through its `(lo, syncSend, mid)` edge, the partner through `EpPeer.read`. -/
theorem A3 : WitAag aag3 Lb3.lo (fun _ => True) :=
  aB_wit (Or.inr rfl) (fun h => nomatch h)
    (by show SubjectReads gF3 Lb3.lo (aag3.objAbs 2); rw [aB_2]; exact .ep (auth := .syncSend) (by simp [gF3]) (Or.inl rfl))
    ⟨.syncSend, Or.inl rfl, by
      show ((aagB .mid).objAbs 5, Auth.syncSend, (aagB .mid).objAbs 2) ∈ gF3
      rw [aB_2]; have : (aagB Lb3.mid).objAbs 5 = Lb3.mid := by simp [aagB]
      rw [this]; simp [gF3]⟩

/-- The endpoint is `lo`, the partner is a sender and `mid`: its edge `(mid, syncSend, lo)` is allowed (only `receive`, `call` and
`grant` are not), and the subject reads it through `EpPeer.read`. -/
theorem A4 : WitAag aag4 Lb3.lo (fun a => a = .syncSend) :=
  aB_wit (Or.inl rfl) (fun _ a h => by subst h; decide)
    (by show SubjectReads gF3 Lb3.lo (aag4.objAbs 2); rw [aB_2]; exact .lrefl)
    ⟨.syncSend, Or.inl rfl, by
      show ((aagB .lo).objAbs 5, Auth.syncSend, (aagB .lo).objAbs 2) ∈ gF3
      rw [aB_2]; have : (aagB Lb3.lo).objAbs 5 = Lb3.mid := by simp [aagB]
      rw [this]; simp [gF3]⟩

theorem sendIpc_plain_outcome3 :
    FullOutcome aag3 Lb3.lo (sendIpc (Z := Unit) true false 7 false false false 1 2) (fSend none) :=
  FullOutcome.of_core A3 (fun o ho => fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)) (fSend_q none) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fSend_ok none (fun _ h => nomatch h) o (ntfn_ok ho)))
      (jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => by cases h) (tiF_run 1) (tiF_rcv none trivial)))
    (sendIpc_plain_core_gen A3 trivial)

theorem receiveIpc_plain_outcome4 :
    FullOutcome aag4 Lb3.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true .nullCap) (fRecv plP) :=
  FullOutcome.of_core A4 (fun o ho => fRecv_ok plP o (ntfn_ok ho)) (fRecv_q plP) (fun _ => rfl)
    (fun o ho => A4.refined _ (jS_witSt (fRecv_ok plP o (ntfn_ok ho)))
      (jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) (tiF_snd plP rfl rfl (fun h => by cases h))))
    (receiveIpc_plain_core_gen A4 rfl)

theorem receiveIpc_call_outcome3 :
    FullOutcome aag3 Lb3.lo (receiveIpc (Z := Unit) 1 (.endpointCap 2 0 rwF) true (.replyCap 3 {})) (fRecv clP) :=
  FullOutcome.of_core A3 (fun o ho => fRecv_ok clP o (ntfn_ok ho)) (fRecv_q clP) (fun _ => rfl)
    (fun o ho => A3.refined _ (jS_witSt (fRecv_ok clP o (ntfn_ok ho)))
      (jS_good (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (tiF_run 1) (tiF_snd clP rfl trivial (fun _ => trivial))))
    (receiveIpc_call_core_gen A3 trivial trivial)

end

end Fl4ProofsA64.P4
