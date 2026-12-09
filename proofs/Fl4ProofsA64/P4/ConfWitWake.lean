/-
P4 (DESIGN.md §9), confidentiality **C3 witness: the wake-up Signal, non-vacuous** (`sendSignal_wake_reads_respects`).

A concrete policy-refined state: `hi`'s notification `0` waits with queue `[q]` (`q` `hi`'s thread, blocked on `0`, no scheduling
context), `lo`'s thread `2` runs, the policy has `lo —notify→ hi` (and every label's self edges). `kS_pasRefined` proves
`PasRefined` for it (no capabilities, no CDT edges, no VSpace). The two states `kS 1` and `kS 3` differ in which `hi` thread waits;
`lo` cannot tell them apart; the signal wakes thread `1` in one and `3` in the other, the results still differ and are `ReadsEquiv`
for `lo`: the unobserved branch of the proof, with different woken threads (`write_unobs2`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWake
import Fl4ProofsA64.P4.ConfWitXfer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- Self edges for every authority, and `lo —notify→ hi`. -/
def edgeW (a : Lv) (x : Auth) (b : Lv) : Bool := decide (a = b) || (decide (a = Lv.lo) && decide (b = Lv.hi) && decide (x = Auth.notify))

/-- Objects `0`, `1`, `3` are `hi`'s, the rest `lo`'s; the subject is `lo`. -/
def kAag : PASA Lv where
  objAbs := fun p => if p = 0 ∨ p = 1 ∨ p = 3 then Lv.hi else Lv.lo
  asidAbs := fun _ => Lv.lo
  irqAbs := fun _ => Lv.lo
  policy := {e | edgeW e.1 e.2.1 e.2.2 = true}
  subject := Lv.lo
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun _ => Set.univ
  replyGrantLabels := ∅

theorem kAag_wf : kAag.PolicyWf := by
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals simp_all [kAag, edgeW]

/-- The waiting thread `q` (`1` or `3`), the notification `0` waiting on `[q]`, the running thread `2`. -/
def kS (q : ObjRef) : State Unit :=
  { exS with
    kheap := fun x =>
      if x = 0 then some (.notification ⟨.waitingNtfn [q], none, none⟩)
      else if x = q then some (.tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 })
      else if x = 2 then some (.tcb { defaultTcb 0 with tcbState := .running })
      else none
    cdt := fun _ => none
    interruptIrqNode := fun _ => 100
    curThread := 2 }


/-! ### `PasRefined (kS q)` -/

theorem tcbCnodeMap_null (x : Tcb) (h1 : x.tcbCtable = .nullCap) (h2 : x.tcbVtable = .nullCap) (h3 : x.tcbIpcframe = .nullCap)
    (h4 : x.tcbFaultHandler = .nullCap) (h5 : x.tcbTimeoutHandler = .nullCap) (h6 : x.tcbExt.tcbStage2 = .nullCap)
    (h7 : x.tcbExt.tcbHighVSpace = .nullCap) {i : CnodeIndex} {cap : Cap} (h : tcbCnodeMap x i = some cap) : cap = .nullCap := by
  unfold tcbCnodeMap at h
  simp only [Function.update_apply] at h
  split_ifs at h <;> first | (obtain rfl := Option.some.inj h; assumption) | simp at h

/-- The objects of `kS q`: the notification `0`, the waiter `q`, the running thread `2`. -/
theorem kS_kheap_cases {q : ObjRef} {p : ObjRef} {ko : KernelObject} (h : (kS q).kheap p = some ko) :
    (p = 0 ∧ ko = .notification ⟨.waitingNtfn [q], none, none⟩) ∨
    (p ≠ 0 ∧ p = q ∧ ko = .tcb { defaultTcb 0 with tcbState := .blockedOnNotification 0 }) ∨
    (p ≠ 0 ∧ p ≠ q ∧ p = 2 ∧ ko = .tcb { defaultTcb 0 with tcbState := .running }) := by
  simp only [kS] at h
  by_cases h0 : p = 0
  · rw [if_pos h0] at h; exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · rw [if_neg h0] at h
    by_cases hq : p = q
    · rw [if_pos hq] at h; exact Or.inr (Or.inl ⟨h0, hq, (Option.some.inj h).symm⟩)
    · rw [if_neg hq] at h
      by_cases h2 : p = 2
      · rw [if_pos h2] at h; exact Or.inr (Or.inr ⟨h0, hq, h2, (Option.some.inj h).symm⟩)
      · rw [if_neg h2] at h; cases h

theorem kS_caps {q : ObjRef} {ptr : CslotPtr} {cap : Cap} (h : capsOfState (kS q) ptr = some cap) : cap = .nullCap := by
  unfold capsOfState at h
  cases hk : (kS q).kheap ptr.1 with
  | none => rw [hk] at h; cases h
  | some ko =>
    rw [hk] at h
    rcases kS_kheap_cases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact absurd h (by simp [capOf])
    · exact tcbCnodeMap_null _ rfl rfl rfl rfl rfl rfl rfl h
    · exact tcbCnodeMap_null _ rfl rfl rfl rfl rfl rfl rfl h

theorem kS_noVs {q : ObjRef} {p : ObjRef} {sh : Nat} : ¬ VsReach (kS q) p sh := by
  intro h
  induction h with
  | pool hi p f ht _ => exact absurd ht (by simp [kS, exS])
  | root pl sh r ko _ _ _ ih => exact ih
  | child q' sh ko e p _ _ _ _ _ _ ih => exact ih

theorem kS_vrefs {q p : ObjRef} : stateVrefs (kS q) p = ∅ := by
  ext x
  simp only [stateVrefs, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨sh, ko, hr, _⟩
  exact kS_noVs hr

theorem kS_pasRefined (q : ObjRef) (hq : q = 1 ∨ q = 3) : PasRefined kAag (kS q) := by
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
  have hq2 : q ≠ 2 := by rcases hq with rfl | rfl <;> decide
  have hqh : kAag.objAbs q = Lv.hi := by rcases hq with rfl | rfl <;> simp [kAag]
  have h0h : kAag.objAbs 0 = Lv.hi := by simp [kAag]
  refine
    { wf := kAag_wf
      irqMap := fun i => by simp [kAag, kS]
      domMap := fun p t _ => by simp [kAag]
      objs := ?_
      asids := ?_
      irqs := ?_
      replyCapLabel := fun sl r rr h => by have := kS_caps h; cases this
      recvReplyLabel := ?_
      replyGrantLabel := fun sl r rr h _ => by have := kS_caps h; cases this }
  · intro x a y h
    match h with
    | .caps ptr cap oref a h1 h2 h3 => have := kS_caps h1; subst this; simp [capAuthConferred] at h3
    | .untyped ptr cap oref h1 h2 => have := kS_caps h1; subst this; simp [untypedRange] at h2
    | .threadSt oref oref' st a h1 h2 =>
      simp only [tcbStates, tcbOf] at h1
      cases hk : (kS q).kheap oref with
      | none => rw [hk] at h1; cases h1
      | some ko =>
        rw [hk] at h1
        rcases kS_kheap_cases hk with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases h1
        · have : st = .blockedOnNotification 0 := (Option.some.inj h1).symm
          subst this
          have h2' : (oref', a) = (0, Auth.receive) := h2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          rw [hqh, h0h]
          simp [edgeW, kAag]
        · have : st = .running := (Option.some.inj h1).symm
          subst this
          cases h2
    | .bound oref oref' a h1 h2 =>
      obtain ⟨t, ht, hb⟩ := h1
      simp only [tcbOf] at ht
      cases hk : (kS q).kheap oref with
      | none => rw [hk] at ht; cases ht
      | some ko =>
        rw [hk] at ht
        rcases kS_kheap_cases hk with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases ht
        · obtain rfl := Option.some.inj ht; simp [defaultTcb] at hb
        · obtain rfl := Option.some.inj ht; simp [defaultTcb] at hb
    | .cdt slot slot' h1 => simp [kS] at h1
    | .cdtDel slot slot' h1 => simp [kS] at h1
    | .hrefTcb t v h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      simp only [tcbOf] at hx
      cases hk : (kS q).kheap t with
      | none => rw [hk] at hx; cases hx
      | some ko =>
        rw [hk] at hx
        rcases kS_kheap_cases hk with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hx
        · obtain rfl := Option.some.inj hx; simp [defaultTcb, defaultArchTcb] at hv
        · obtain rfl := Option.some.inj hx; simp [defaultTcb, defaultArchTcb] at hv
    | .hrefVcpu v t h1 =>
      obtain ⟨vc, hv, _⟩ := h1
      rcases kS_kheap_cases hv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | .runTcb t v h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      simp only [tcbOf] at hx
      cases hk : (kS q).kheap t with
      | none => rw [hk] at hx; cases hx
      | some ko =>
        rw [hk] at hx
        rcases kS_kheap_cases hk with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hx
        · obtain rfl := Option.some.inj hx; simp [defaultTcb, ExtTcb.default] at hv
        · obtain rfl := Option.some.inj hx; simp [defaultTcb, ExtTcb.default] at hv
    | .runVcpu v t h1 =>
      obtain ⟨vc, hv, _⟩ := h1
      rcases kS_kheap_cases hv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | .scTcb sc t h1 =>
      obtain ⟨s, n, hs, _⟩ := h1
      rcases kS_kheap_cases hs with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | .tcbSc t sc h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      simp only [tcbOf] at hx
      cases hk : (kS q).kheap t with
      | none => rw [hk] at hx; cases hx
      | some ko =>
        rw [hk] at hx
        rcases kS_kheap_cases hk with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hx
        · obtain rfl := Option.some.inj hx; simp [defaultTcb] at hv
        · obtain rfl := Option.some.inj hx; simp [defaultTcb] at hv
    | .ntfnSc n sc h1 =>
      obtain ⟨x, hx, hv⟩ := h1
      rcases kS_kheap_cases hx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
      · obtain rfl := KernelObject.notification.inj h; simp at hv
      · cases h
      · cases h
    | .replyCapTcb ptr r t a h1 =>
      obtain ⟨r', hc, _⟩ := h1
      have := kS_caps hc; cases this
    | .scReply sc r h1 =>
      obtain ⟨s, n, hs, _⟩ := h1
      rcases kS_kheap_cases hs with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | .replyTcb r t h1 =>
      obtain ⟨x, hx, _⟩ := h1
      rcases kS_kheap_cases hx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    | .vref p p' a h1 => rw [kS_vrefs] at h1; cases h1
    | .scYieldFrom sc t h1 =>
      obtain ⟨s, n, hs, _⟩ := h1
      rcases kS_kheap_cases hs with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · intro l a l' h
    cases h with
    | asid ptr a' asid h1 _ => have := kS_caps h1; cases this
    | pool asid poolptr h1 _ => exact absurd h1 (by simp [kS, exS])
    | lookup asid poolptr root h1 _ => exact absurd h1 (by simp [kS, exS])
  · intro l a l' h
    cases h with
    | controlled ptr cap irq h1 h2 => have := kS_caps h1; subst this; simp [capIrqsControlled] at h2
  · intro t x ep r pl hk hst
    rcases kS_kheap_cases hk with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · cases h
    · obtain rfl := KernelObject.tcb.inj h; simp at hst
    · obtain rfl := KernelObject.tcb.inj h; simp at hst

/-! ### The witness -/

/-- With these edges `lo` reads only `lo`. -/
theorem kReads {d : Lv} (h : SubjectReads kAag.policy Lv.lo d) : d = Lv.lo := by
  induction h <;> simp_all [kAag, edgeW] <;> aesop

theorem kAag_canRead_ne {x : ObjRef} (h : kAag.canRead x) : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3 := by
  have := kReads h
  simp only [kAag] at this
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp at this

theorem kS_kheap_eq {x : ObjRef} (h : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3) : (kS 1).kheap x = (kS 3).kheap x := by
  obtain ⟨h0, h1, h3⟩ := h
  show (if x = 0 then _ else if x = 1 then _ else if x = 2 then _ else none) =
    (if x = 0 then _ else if x = 3 then _ else if x = 2 then _ else none)
  rw [if_neg h0, if_neg h0, if_neg h1, if_neg h3]

theorem kS_pre (q : ObjRef) (hq : q = 1 ∨ q = 3) : WakePre 0 (kS q) := by
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
  have hq2 : q ≠ 2 := by rcases hq with rfl | rfl <;> decide
  refine ⟨⟨.waitingNtfn [q], none, none⟩, q, [], { defaultTcb 0 with tcbState := .blockedOnNotification 0 }, ?_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · simp [kS]
  · show (if q = 0 then _ else if q = q then _ else if q = 2 then _ else none) = _
    rw [if_neg hq0, if_pos rfl]
  · intro xc hxc m
    have : (kS q).kheap 2 = some (.tcb xc) := hxc
    rcases kS_kheap_cases this with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h⟩
    · exact absurd h (by decide)
    · exact absurd h.symm hq2
    · obtain rfl := KernelObject.tcb.inj h; simp

/-- **The wake-up Signal, non-vacuous**: two `lo`-indistinguishable states in which a different `hi` thread waits; the Signal wakes
thread `1` in one and `3` in the other; the results differ (thread `1` is woken, or not) and are still `ReadsEquiv` for `lo`. -/
theorem signal_wake_nonvacuous :
    ∃ s t s' t' : State Unit, ReadsEquiv kAag s t ∧ s ≠ t ∧
      (sendSignal (Z := Unit) 0 5 s).1 = {((), s')} ∧ (sendSignal (Z := Unit) 0 5 t).1 = {((), t')} ∧
      s'.kheap 1 ≠ t'.kheap 1 ∧ ReadsEquiv kAag s' t' := by
  have hI : ReadsEquiv kAag (kS 1) (kS 3) :=
    ReadsEquiv.of_kheap kAag (kS 1) (kS 3).kheap (fun x hx => kS_kheap_eq (kAag_canRead_ne hx)) (fun _ => rfl)
  have hA : AffectsEquiv kAag Lv.lo (kS 1) (kS 3) :=
    AffectsEquiv.of_kheap kAag Lv.lo (kS 1) (kS 3).kheap (fun x hx => kS_kheap_eq (kAag_canRead_ne hx.2)) (fun _ => rfl)
  have hps := kS_pre 1 (Or.inl rfl)
  have hpt := kS_pre 3 (Or.inr rfl)
  have hauth : (kAag.subject, Auth.notify, kAag.objAbs 0) ∈ kAag.policy := by simp [kAag, edgeW]
  obtain ⟨x, d, rest, xd, hk, hq, hkd, hsc, hnsc, hst, hcur⟩ := hps
  obtain ⟨x', d', rest', xd', hk', hq', hkd', hsc', hnsc', hst', hcur'⟩ := hpt
  have hds : d ≠ (kS 1).curThread := fun e => hcur xd (e ▸ hkd) 0 hst
  have hds' : d' ≠ (kS 3).curThread := fun e => hcur' xd' (e ▸ hkd') 0 hst'
  have he := sendSignal_wake_eq (σ := kS 1) 5 hk hq hkd hsc hnsc hds
  have he' := sendSignal_wake_eq (σ := kS 3) 5 hk' hq' hkd' hsc' hnsc' hds'
  have R := sendSignal_wake_reads_respects kAag Lv.lo 0 5 hauth (kS 1) (kS 3) hI hA
    ⟨kS_pasRefined 1 (Or.inl rfl), ⟨x, d, rest, xd, hk, hq, hkd, hsc, hnsc, hst, hcur⟩⟩
    ⟨kS_pasRefined 3 (Or.inr rfl), ⟨x', d', rest', xd', hk', hq', hkd', hsc', hnsc', hst', hcur'⟩⟩
    ((), wakeSt (kS 1) 0 d x xd 5) (by rw [he]; rfl) ((), wakeSt (kS 3) 0 d' x' xd' 5) (by rw [he']; rfl)
  have hd1 : d = 1 := by
    have : x = ⟨.waitingNtfn [1], none, none⟩ := by simpa [kS] using hk.symm
    subst this; simp at hq; exact hq.1.symm
  have hd3 : d' = 3 := by
    have : x' = ⟨.waitingNtfn [3], none, none⟩ := by simpa [kS] using hk'.symm
    subst this; simp at hq'; exact hq'.1.symm
  subst hd1 hd3
  refine ⟨kS 1, kS 3, _, _, hI, ?_, by rw [he], by rw [he'], ?_, R.2.1⟩
  · intro h
    have := congrArg (fun σ : State Unit => σ.kheap 1) h
    simp [kS] at this
  · simp [wakeSt, updK, kS]

end

end Fl4ProofsA64.P4
