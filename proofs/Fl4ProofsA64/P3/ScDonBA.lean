/-
P3 (aarch64, A64-P3-MCS gen 7): **the donation step `SchedSRA → SchedSRB`** (ruling 00:22Z gen-7 item 1; x86
`P3/ScReturn`'s `ScRelW.wr_hdr` / `SchedRel.set_sc_tcb` / `SchedRel.set_tcb_sc` and `P3/ScDonateRef`'s
`donate_refines` relation part, ported).

* `HdrKA`, **`ScRelWA.wr_hdr`** (x86 `ScRelW.wr_hdr`, with x86 `ScRel1.wr_hdr` inline): a write to a non-ring
  header word of a related SC keeps its ring, refill max, period and the other header words.
* **`ScRelWA.set_tcb`** / **`ScStateRelA.set_sc_tcb`** (x86 `SchedRel.set_sc_tcb`, SC part): writing the SC's `TCB`
  word is the spec's `sc_tcb := optRef v`; the SC relation and its placement hold after.
* `SchedSRN.donW`: what the two donation writes (the SC's `TCB` word, the TCB's `SC` word) keep: every node word,
  the kernel-state block, every other TCB word, every other SC word.
* `donStA_kheap`: the spec heap after `sched_context_donate` (`donStA`, P3/ScDonRefA).
* **`SchedSRA.donateB`** (x86 `donate_refines`'s relation, `SchedRel.set_sc_tcb` + `set_tcb_sc` + `ScInv` kept):
  from `SchedSRA`, an SC `sc ∈ Z.C` bound to no TCB and a TCB `t ∈ Z.T` bound to no SC, the two writes
  `sc.TCB := t`, `t.SC := sc` relate to `donStA` by **`SchedSRB … (specPtr t)`** (`rd` everywhere but at `t`: the
  donated SC may be unreleased until `sched_context_resume`, ruling 23:44Z item 1). `ScInvA` is kept: `t` is not
  released (it had no SC, `relSc`), the SC was bound to nobody (`back`), so no release-queue member and no other
  binding reads the changed objects.

No named premise. Hypotheses: `hsc` / `ht` (related objects), `hsc0` (the SC word is not null: the case selector of
`maybe_donate_sched_context`), `htw0` / `hts0` (bound to nobody: case selectors), `hks` / `hkt` (the spec objects).
-/
import Fl4ProofsA64.P3.ScResumeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Header words of an SC -/

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- A non-ring header word (x86 `HdrK`). -/
def HdrKA (K : U64) : Prop :=
  K = 8#u64 ∨ K = 24#u64 ∨ K = 32#u64 ∨ K = 40#u64 ∨ K = 48#u64 ∨ K = 56#u64 ∨ K = 64#u64

theorem HdrKA.vals {K : U64} (hK : HdrKA K) : K.val < 72 ∧ 8 ≤ K.val ∧ K.val % 8 = 0 := by
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **A write to a non-ring header word** (x86 `ScRelW.wr_hdr`, with x86 `ScRel1.wr_hdr` inline for the ring). -/
theorem ScRelWA.wr_hdr {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) {K : U64} (hK : HdrKA K) (v : U64) :
    let s' := L.wr s (scWA sc K) v
    ((L.rmax s sc).val ≠ 0 → RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) ∧
        L.refills s' sc = L.refills s sc) ∧
      L.rperiod s' sc = L.rperiod s sc ∧ L.rmax s' sc = L.rmax s sc ∧
      (∀ K' : U64, K'.val < 96 → K'.val % 8 = 0 → K' ≠ K → L.mem s' (scWA sc K') = L.mem s (scWA sc K')) ∧
      L.mem s' (scWA sc K) = v ∧ WritesIn st s s' (ScObjA sc n) := by
  intro s'
  obtain ⟨h8, h2, hfit⟩ := h.bounds
  obtain ⟨hK1, hK2, hK3⟩ := hK.vals
  have ha := h.hdr (K := K) (by omega) hK3
  have hv := scWA_val (sc := sc) (K := K) (by omega)
  have hne : ∀ b : U64, Aligned b → b.val ≠ (scWA sc K).val → L.mem s' b = L.mem s b :=
    fun b hb hb' => L.mem_wr_ne ha.1 hb (Ne.symm hb')
  have hw : ∀ K' : U64, K'.val < 96 → K'.val % 8 = 0 → K' ≠ K → L.mem s' (scWA sc K') = L.mem s (scWA sc K') := by
    intro K' h1 h2' h3
    refine hne _ (h.hdr h1 h2').1 ?_
    rw [scWA_val (by omega), hv]
    exact fun e => h3 (UScalar.eq_of_val_eq (by omega))
  have em : L.rmax s' sc = L.rmax s sc := by
    simp only [LawfulStore.rmax, maxA_eqS]; exact hw _ (by simp) (by simp) (fun e => by subst e; simp at hK1)
  have ep : L.rperiod s' sc = L.rperiod s sc := by
    simp only [LawfulStore.rperiod, periodA_eqS]; exact hw _ (by simp) (by simp) (fun e => by subst e; simp at hK2)
  refine ⟨fun h0 => ?_, ep, em, hw, L.mem_wr_same ha.1,
    (writesIn_wr ha.1).mono fun b e => by subst e; exact h.in_obj ha.2⟩
  have h1 := h.act h0
  have eh : L.rhead s' sc = L.rhead s sc := by
    simp only [LawfulStore.rhead, headA_eqS]; exact hw _ (by simp) (by simp) (fun e => by subst e; simp at hK1)
  have et : L.rtail s' sc = L.rtail s sc := by
    simp only [LawfulStore.rtail, tailA_eqS]; exact hw _ (by simp) (by simp) (fun e => by subst e; simp at hK1)
  have hW' : RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) :=
    h1.wf.of_hdr em (by rw [eh]; exact h1.wf.head_lt) (by rw [et]; exact h1.wf.tail_lt)
  have hsz : L.size s' sc = L.size s sc := by simp only [LawfulStore.size, em, eh, et]
  refine ⟨hW', ?_⟩
  simp only [LawfulStore.refills, hsz]
  refine List.map_congr_left fun k _ => ?_
  have hix : L.ix s' sc k = L.ix s sc k := by simp only [LawfulStore.ix, em, eh]
  obtain ⟨-, -, -, -, -, hin⟩ := h1.wf.inside
  obtain ⟨g1, g2, -⟩ := hin _ (h1.wf.ix_lt k)
  unfold LawfulStore.rf LawfulStore.refill
  rw [hix, hne _ (by unfold Aligned; rw [g1]; omega) (by rw [g1, hv]; omega),
    hne _ (by unfold Aligned; rw [g2]; omega) (by rw [g2, hv]; omega)]

/-- **Writing an SC's `TCB` word** (x86 `SchedRel.set_sc_tcb`, the SC's relation). -/
theorem ScRelWA.set_tcb {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (v : U64) :
    ScRelWA st ii (L.wr s (scWA sc 24#u64) v) sc { x with scTcb := optRefS v } n ∧
      WritesIn st s (L.wr s (scWA sc 24#u64) v) (ScObjA sc n) := by
  obtain ⟨hst, ep, em, hw, hv, hwr⟩ := h.wr_hdr (K := 24#u64) (Or.inr (Or.inl rfl)) v
  have k : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 24 →
      L.mem (L.wr s (scWA sc 24#u64) v) (scWA sc K) = L.mem s (scWA sc K) :=
    fun K h1 h2 h3 => hw K h1 h2 (fun e => h3 (by subst e; simp))
  refine ⟨⟨h.pl, by rw [ep]; exact h.period, by rw [k 8#u64 (by simp) (by simp) (by simp)]; exact h.consumed,
    by rw [hv], by rw [k 32#u64 (by simp) (by simp) (by simp)]; exact h.reply,
    by rw [k 40#u64 (by simp) (by simp) (by simp)]; exact h.ntfn,
    by rw [k 48#u64 (by simp) (by simp) (by simp)]; exact h.badge,
    by rw [k 56#u64 (by simp) (by simp) (by simp)]; exact h.yieldFrom,
    by rw [k 64#u64 (by simp) (by simp) (by simp)]; exact h.sporadic,
    fun h0 => by rw [em]; exact h.spor (by rwa [k 64#u64 (by simp) (by simp) (by simp)] at h0),
    fun h0 => by rw [em]; exact h.idle h0, by rw [em]; exact h.max, fun h0 => ?_⟩, hwr⟩
  have h0' : (L.rmax s sc).val ≠ 0 := by rwa [em] at h0
  have h1 := h.act h0'
  exact ⟨(hst h0').1, by rw [ep]; exact h1.period, by rw [k 8#u64 (by simp) (by simp) (by simp)]; exact h1.consumed,
    by rw [hv], by rw [k 32#u64 (by simp) (by simp) (by simp)]; exact h1.reply,
    by rw [k 40#u64 (by simp) (by simp) (by simp)]; exact h1.ntfn,
    by rw [k 48#u64 (by simp) (by simp) (by simp)]; exact h1.badge,
    by rw [k 56#u64 (by simp) (by simp) (by simp)]; exact h1.yieldFrom,
    by rw [k 64#u64 (by simp) (by simp) (by simp)]; exact h1.sporadic, by rw [em]; exact h1.max,
    by rw [(hst h0').2]; exact h1.refills⟩

/-- **Writing an SC's `TCB` word keeps the SC relation and its placement** (x86 `SchedRel.set_sc_tcb`, SC part). -/
theorem ScStateRelA.set_sc_tcb {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {sc : U64} (hc : sc ∈ C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) (v : U64) :
    ScStateRelA st C m (L.wr s (scTcbA sc) v)
        (updKSc σ (scNameA m sc) (.schedContext { x with scTcb := optRefS v } n)) ∧
      ScPlacedA th ksb C m (updKSc σ (scNameA m sc) (.schedContext { x with scTcb := optRefS v } n)) := by
  obtain ⟨x', n', hk', hx⟩ := h.sc sc hc
  rw [hk] at hk'; cases hk'
  rw [scTcbA_eqSc]
  obtain ⟨h1, hw⟩ := hx.set_tcb v
  exact h.upd P hc hk hw h1

end

/-! ## The spec heap after the donation -/

section Spec
open Fl4SpecA64

theorem donStA_kheap {σ : State Unit} {N T : ObjRef} {xs : SchedContext} {ns : Nat} {xt : Tcb} (hNT : N ≠ T)
    (p : ObjRef) :
    (donStA σ N T xs ns xt).kheap p = if p = T then some (.tcb { xt with tcbSchedContext := some N })
      else if p = N then some (.schedContext { xs with scTcb := some T } ns) else σ.kheap p := by
  by_cases h1 : p = T
  · subst h1; simp [donStA, updKSc]
  · by_cases h2 : p = N
    · subst h2; simp [donStA, updKSc, h1]
    · simp [donStA, updKSc, h1, h2]

end Spec

/-! ## The two donation writes -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **What the donation's two writes keep** (the SC's `TCB` word, the TCB's `SC` word): every node word, the
kernel-state block, every other TCB word, every SC word but the `TCB` word written. -/
theorem SchedSRN.donW {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (fun b => b = scTcbA sc ∨ b = scA t)) :
    (∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)) ∧
    (∀ K : U64, K.val < 223488 → K.val % 8 = 0 → L.mem s' (wa (L.ksb s) K) = L.mem s (wa (L.ksb s) K)) ∧
    (∀ y ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 → (y = t → K.val ≠ 3464) →
      L.mem s' (wa y K) = L.mem s (wa y K)) ∧
    (∀ a, Aligned a → ScFootA Z.C m σ a → a.val ≠ (scTcbA sc).val → L.mem s' a = L.mem s a) := by
  obtain ⟨nn, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hsc
  have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
  have hF : ScFootA Z.C m σ (scTcbA sc) := by rw [scTcbA_eqSc]; exact ⟨sc, hsc, x, n, hk, hx.in_obj h24.2⟩
  have hFk := H.scp.ks_out hF
  have hFt : ∀ y ∈ Z.T, (scTcbA sc).val < y.val ∨ y.val + 4096 ≤ (scTcbA sc).val := fun y hy => by
    have := H.scp.th_out hF ((H.thT y).2 hy); simpa [ObjKindA.size] using this
  have hT := H.core.tcbs t ht
  have hTf := hT.fits
  have hTa := hT.align
  have hv2 : (scA t).val = t.val + 3464 := by
    show (wa t 3464#u64).val = _
    rw [wa_valm]; have : (3464#u64 : U64).val = 3464 := by simp
    omega
  have htk := H.tcb_ks ht
  have keep : ∀ b, Aligned b → b.val ≠ (scTcbA sc).val → b.val ≠ (scA t).val → L.mem s' b = L.mem s b :=
    fun b hb h1 h2 => hw.mem_eq hb (fun hb' => hb'.elim (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])))
  unfold ksSizeA at hf hFk htk
  refine ⟨fun c hc o ho h8 => ?_, fun K hK h8 => ?_, fun y hy K hK h8 hyt => ?_, fun a ha hfa hne => ?_⟩
  · have hv := nodeAt_valSc (s := s) H.ksFit (hcl c hc) ho
    have hc' := hcl c hc
    exact keep _ (by unfold Aligned; rw [hv]; omega) (by rw [hv]; omega) (by rw [hv, hv2]; omega)
  · have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; omega
    exact keep _ (by unfold Aligned; rw [hv]; omega) (by rw [hv]; omega) (by rw [hv, hv2]; omega)
  · have hY := H.core.tcbs y hy
    have hYf := hY.fits
    have hYa := hY.align
    have hv : (wa y K).val = y.val + K.val := by rw [wa_valm]; omega
    have hyF := hFt y hy
    refine keep _ (by unfold Aligned; rw [hv]; omega) (by rw [hv]; omega) (by
      rw [hv, hv2]
      by_cases e : y = t
      · have := hyt e; subst e; omega
      · have : y.val ≠ t.val := fun e' => e (UScalar.eq_of_val_eq e')
        omega)
  · have := H.scp.th_out hfa ((H.thT t).2 ht)
    simp only [ObjKindA.size] at this
    exact keep a ha hne (by rw [hv2]; omega)

/-- (gen 11) **`SchedSRN` after a step writing at most an SC's `TCB` word and a TCB's `SC` word** (the shared tail of
`donateG`, `unbindA` and `unbindTA`): the spec step keeps the scheduler scalars, the action and the queues, the TCBs
keep state, domain and priority; the SC relation and placement, the TCBs' SC words and `ScInvA` after are given. -/
theorem SchedSRA.rebuild2 {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ σ2 : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (fun b => b = scTcbA sc ∨ b = scA t)) (hfix : SFixA σ σ2)
    (hact : σ2.schedulerAction = σ.schedulerAction) (hrq : σ2.readyQueues = σ.readyQueues)
    (hrel : σ2.releaseQueue = σ.releaseQueue)
    (hS2 : ScStateRelA st Z.C m s' σ2) (hP2 : ScPlacedA Z.th (L.ksb s) Z.C m σ2)
    (hTk : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ2.kheap u = some (.tcb x') ∧
      x'.tcbState = x.tcbState ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority)
    (htcbSc : ∀ u ∈ Z.T, ∃ x, σ2.kheap (specPtr u) = some (.tcb x) ∧
      x.tcbSchedContext = optScA m (L.mem s' (scA u)))
    (hscMem : ∀ u ∈ Z.T, L.mem s' (scA u) ≠ 0#u64 → L.mem s' (scA u) ∈ Z.C) (hinv : ScInvA m σ2) :
    SchedSRN st Z m κ s' σ2 := by
  obtain ⟨nK, gK, tK, sK⟩ := H.donW hsc ht hw
  obtain ⟨xs, ns, hks, hx⟩ := H.scr.sc sc hsc
  have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
  have hcc : ∀ c ∈ Z.C, (scCoreA c).val ≠ (scTcbA sc).val := by
    intro c hc e
    have e' : scCoreA c = scTcbA sc := UScalar.eq_of_val_eq e
    obtain ⟨y, k, hy, hyr⟩ := H.scr.sc c hc
    have h16 := hyr.hdr (K := 16#u64) (by simp) (by simp)
    have hcE : scCoreA c = scWA c 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
    by_cases ec : c = sc
    · rw [ec] at e'
      obtain ⟨-, -, hfit⟩ := hx.bounds
      have v1 := scWA_val (sc := sc) (K := 16#u64) (by simp; omega)
      have v2 := scWA_val (sc := sc) (K := 24#u64) (by simp; omega)
      have := congrArg UScalar.val e'
      rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl, scTcbA_eqSc, v1, v2] at this
      simp at this
    · refine H.scp.disj c hc sc hsc ec y k xs ns hy hks (scCoreA c) (by rw [hcE]; exact hyr.in_obj h16.2) ?_
      rw [e', scTcbA_eqSc]; exact hx.in_obj h24.2
  exact H.toSchedSRN.rebuildG (Q' := Z.Q) (R' := Z.R) (s' := s') (σ' := σ2) hw.1 hw.2.1
    (fun c hc o h1 h2 _ _ => nK c hc o (by omega) h2)
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun y hy K hK => tK y hy K (by rcases hK with rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl <;> simp) (fun _ => by rcases hK with rfl | rfl | rfl <;> simp))
    hS2 hP2
    (fun u hu x hx => by obtain ⟨x', h1, -, h2, h3⟩ := hTk _ x hx; exact ⟨x', h1, h2, h3⟩)
    htcbSc hscMem
    ⟨hfix.curThread, hfix.curSc, hfix.idleThread, hfix.curTime, hfix.consumedTime, rfl, hfix.curDomain,
      hfix.domainTime⟩
    (by
      rw [hfix.reprogramTimer, nK _ H.sch.cpuCs layout.node.REPROGRAM (by simp [layout.node.REPROGRAM])
        (by simp [layout.node.REPROGRAM])]
      exact H.rest.repr)
    (by
      rw [hact, nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    (fun u h => H.actOn u (by rw [← hact]; exact h)) hinv
    (H.core.agree hw.1
      (fun u hu => ⟨tK u hu 3480#u64 (by simp) (by simp) (fun _ => by simp),
        tK u hu 3488#u64 (by simp) (by simp) (fun _ => by simp)⟩)
      (fun c hc o h1 h2 _ => nK c hc o h1 h2) (fun u hu => tK u hu 3592#u64 (by simp) (by simp) (fun _ => by simp))
      (fun u hu => tK u hu 3520#u64 (by simp) (by simp) (fun _ => by simp))
      (fun u hu => tK u hu 3448#u64 (by simp) (by simp) (fun _ => by simp)))
    (by rw [hrq]; exact H.rest.rq) (by rw [hrq]; exact H.rest.rqDom) (by rw [hrel]; exact H.rest.rel)
    ⟨fun d p u hu => by
        obtain ⟨x, h1, h2⟩ := H.run.1 d p u (by rw [← hrq]; exact hu)
        obtain ⟨x', h1', e1, -, -⟩ := hTk u x h1
        exact ⟨x', h1', by rw [e1]; exact h2⟩,
      fun u hu => by
        obtain ⟨x, h1, h2⟩ := H.run.2 u (by rw [← hrel]; exact hu)
        obtain ⟨x', h1', e1, -, -⟩ := hTk u x h1
        exact ⟨x', h1', by rw [e1]; exact h2⟩⟩
    (fun c hc => sK _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2 (hcc c hc))

/-- **The donation step, general form** (gen 11): `donateB` with "no TCB is bound to the SC" (`hfree`) for "the
SC's `TCB` word is null" (the SC of `sched_context_donate`'s `from` branch still names `from` after `from`'s
unbinding), and (ruling 02:05Z) the donated SC not idle (`hni`, for `ScInvA.tcbScNotIdle`). -/
theorem SchedSRA.donateG {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T) (hsc0 : sc ≠ 0#u64)
    (hfree : ∀ u x, σ.kheap u = some (.tcb x) → x.tcbSchedContext ≠ some (scNameA m sc))
    (hts0 : L.mem s (scA t) = 0#u64) (hni : NotIdleScA m (scNameA m sc))
    {xs : Fl4SpecA64.SchedContext} {ns : Nat} {xt : Fl4SpecA64.Tcb}
    (hks : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    SchedSRB st Z m κ (L.wr (L.wr s (scTcbA sc) t) (scA t) sc)
      (donStA σ (scNameA m sc) (specPtr t) xs ns xt) (specPtr t) := by
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  obtain ⟨x', n', hk', hx⟩ := H.scr.sc sc hsc
  rw [hks] at hk'; cases hk'
  have hxt0 : xt.tcbSchedContext = none := by
    obtain ⟨y, hy, hys⟩ := H.sch.tcb t ht
    rw [hkt] at hy; cases hy; rw [hys, hts0]; simp [optScA]
  have hNT : scNameA m sc ≠ specPtr t := fun e => by rw [e, hkt] at hks; cases hks
  set σ2 := donStA σ (scNameA m sc) (specPtr t) xs ns xt with hσ2
  have hk2 : ∀ p, p ≠ specPtr t → p ≠ scNameA m sc → σ2.kheap p = σ.kheap p := fun p h1 h2 => by
    rw [hσ2, donStA_kheap hNT, if_neg h1, if_neg h2]
  have hk2T : σ2.kheap (specPtr t) = some (.tcb { xt with tcbSchedContext := some (scNameA m sc) }) := by
    rw [hσ2, donStA_kheap hNT, if_pos rfl]
  have hk2N : σ2.kheap (scNameA m sc) = some (.schedContext { xs with scTcb := some (specPtr t) } ns) := by
    rw [hσ2, donStA_kheap hNT, if_neg hNT, if_pos rfl]
  -- the spec facts
  have hTq : specPtr t ∉ σ.releaseQueue := fun hm => by
    obtain ⟨x, p, y, n, h1, h2, -, -⟩ := H.inv.relSc _ hm
    rw [hkt] at h1; cases h1; rw [hxt0] at h2; cases h2
  have hpN : ∀ u x p, σ.kheap u = some (.tcb x) → x.tcbSchedContext = some p →
      p ≠ specPtr t ∧ p ≠ scNameA m sc := by
    intro u x p hu hp
    obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x p hu hp
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e, hkt] at hy; cases hy
    · exact hfree u x hu (by rw [← e]; exact hp)
  have hTk : ∀ u x, σ.kheap u = some (.tcb x) → ∃ x', σ2.kheap u = some (.tcb x') ∧
      x'.tcbState = x.tcbState ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority := by
    intro u x hu
    by_cases e1 : u = specPtr t
    · rw [e1, hkt] at hu; cases hu; rw [e1]; exact ⟨_, hk2T, rfl, rfl, rfl⟩
    · have e2 : u ≠ scNameA m sc := fun e => by rw [e, hks] at hu; cases hu
      exact ⟨x, by rw [hk2 u e1 e2]; exact hu, rfl, rfl, rfl⟩
  have hSC : ∀ p y n, σ2.kheap p = some (.schedContext y n) →
      σ.kheap p = some (.schedContext y n) ∨
        (p = scNameA m sc ∧ y = { xs with scTcb := some (specPtr t) } ∧ n = ns) := by
    intro p y n hp
    by_cases e1 : p = specPtr t
    · rw [e1, hk2T] at hp; cases hp
    · by_cases e2 : p = scNameA m sc
      · rw [e2, hk2N] at hp; cases hp; exact Or.inr ⟨e2, rfl, rfl⟩
      · rw [hk2 p e1 e2] at hp; exact Or.inl hp
  have hNf : ∀ q z, σ2.kheap q = some (.notification z) → σ.kheap q = some (.notification z) := by
    intro q z hq
    by_cases e1 : q = specPtr t
    · rw [e1, hk2T] at hq; cases hq
    · by_cases e2 : q = scNameA m sc
      · rw [e2, hk2N] at hq; cases hq
      · rwa [hk2 q e1 e2] at hq
  have hinv : ScInvA m σ2 := by
    have hR := H.inv.relKeep (σ' := σ2) rfl
      (fun u hu x hx => ⟨x, by
        rw [hk2 u (fun e => hTq (e ▸ hu)) (fun e => by rw [e, hks] at hx; cases hx)]; exact hx, rfl⟩)
      (fun u _ x p hx hp => hk2 p (hpN u x p hx hp).1 (hpN u x p hx hp).2)
    refine ⟨fun p y n hy ha hp => ?_, fun p y n hy ha hp => ?_, fun q z hz => H.inv.ntfnIdle q z (hNf q z hz),
      fun q z hz => H.inv.ntfnIdleOf q z (hNf q z hz), hR.1, hR.2, fun u x p hx hp => ?_,
      fun u x p hx hp hi => ?_⟩
    · rcases hSC p y n hy with h | ⟨rfl, rfl, rfl⟩
      · exact H.inv.refills p y n h ha hp
      · exact H.inv.refills _ xs _ hks ha hp
    · rcases hSC p y n hy with h | ⟨rfl, rfl, rfl⟩
      · exact H.inv.rr p y n h ha hp
      · exact H.inv.rr _ xs _ hks ha hp
    · by_cases e1 : u = specPtr t
      · rw [e1, hk2T] at hx; cases hx; cases hp; rw [e1]; exact ⟨_, ns, hk2N, rfl⟩
      · have e2 : u ≠ scNameA m sc := fun e => by rw [e, hk2N] at hx; cases hx
        rw [hk2 u e1 e2] at hx
        obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x p hx hp
        exact ⟨y, n, by rw [hk2 p (hpN u x p hx hp).1 (hpN u x p hx hp).2]; exact hy, hyu⟩
    · by_cases e1 : u = specPtr t
      · rw [e1, hk2T] at hx; cases hx; cases hp; exact hni
      · have e2 : u ≠ scNameA m sc := fun e => by rw [e, hk2N] at hx; cases hx
        rw [hk2 u e1 e2] at hx
        exact H.inv.tcbScNotIdle u x p hx hp hi
  -- the FL4 writes
  have h24 := hx.hdr (K := 24#u64) (by simp) (by simp)
  have hA1 : Aligned (scTcbA sc) := by rw [scTcbA_eqSc]; exact h24.1
  have hT := H.core.tcbs t ht
  have hA2 : Aligned (scA t) := by
    have hTf := hT.fits; have hTa := hT.align
    unfold Aligned; show (wa t 3464#u64).val % 8 = 0
    rw [wa_valm]; have : (3464#u64 : U64).val = 3464 := by simp
    omega
  have hw : WritesIn st s (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (fun b => b = scTcbA sc ∨ b = scA t) :=
    (writesIn_wr hA1).trans (writesIn_wr hA2)
  obtain ⟨nK, gK, tK, sK⟩ := H.donW hsc ht hw
  obtain ⟨hS1, hP1⟩ := H.scr.set_sc_tcb H.scp hsc hks t
  rw [optRefS_ne ht0] at hS1 hP1
  have hkc : ∀ c ∈ Z.C, σ2.kheap (scNameA m c) =
      (updKSc σ (scNameA m sc) (.schedContext { xs with scTcb := some (specPtr t) } ns)).kheap (scNameA m c) := by
    intro c hc
    obtain ⟨y, k, hy, -⟩ := hS1.sc c hc
    have hne : scNameA m c ≠ specPtr t := fun e => by
      rw [e, updKSc_kheap, Function.update_of_ne (Ne.symm hNT), hkt] at hy; cases hy
    rw [hy]; rw [hσ2, donStA_kheap hNT, if_neg hne]
    by_cases e2 : scNameA m c = scNameA m sc
    · rw [if_pos e2, ← hy, e2, updKSc_kheap, Function.update_self]
    · rw [if_neg e2, ← hy, updKSc_kheap, Function.update_of_ne e2]
  have hS2 : ScStateRelA st Z.C m (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) σ2 :=
    hS1.frame (fun a ha hfa => L.mem_wr_ne hA2 ha (by
      have := hP1.th_out hfa ((H.thT t).2 ht)
      have hTf := hT.fits
      simp only [ObjKindA.size] at this
      show (wa t 3464#u64).val ≠ a.val
      rw [wa_valm]; have : (3464#u64 : U64).val = 3464 := by simp
      omega)) hkc
  have hP2 : ScPlacedA Z.th (L.ksb s) Z.C m σ2 := hP1.of_kheap hkc
  have N2 := H.rebuild2 (σ2 := σ2) hsc ht hw ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hS2 hP2 hTk
    (fun u hu => by
      by_cases e : u = t
      · subst e
        refine ⟨_, hk2T, ?_⟩
        rw [L.mem_wr_same hA2]; unfold optScA; rw [if_neg hsc0]; rfl
      · have hne : specPtr u ≠ specPtr t := fun h => e (specPtr_inj h)
        obtain ⟨x, h1, h3⟩ := H.sch.tcb u hu
        have e2 : specPtr u ≠ scNameA m sc := fun h => by rw [h, hks] at h1; cases h1
        refine ⟨x, by rw [hk2 _ hne e2]; exact h1, ?_⟩
        rw [show scA u = wa u 3464#u64 from rfl, tK u hu 3464#u64 (by simp) (by simp)
          (fun h => absurd h e)]
        exact h3)
    (fun u hu h => by
      by_cases e : u = t
      · subst e; rw [L.mem_wr_same hA2]; exact hsc
      · rw [show scA u = wa u 3464#u64 from rfl, tK u hu 3464#u64 (by simp) (by simp)
          (fun h => absurd h e)] at h ⊢
        exact H.rest.scMem u hu h)
    hinv
  refine ⟨N2, fun u x hu hx hc => ?_⟩
  have huN : u ≠ scNameA m sc := fun e => by rw [e, hk2N] at hx; cases hx
  rw [hk2 u hu huN] at hx
  intro x' scp y k h1 h2 h3 h4 h5
  rw [hk2 u hu huN] at h1
  obtain ⟨hp1, hp2⟩ := hpN u x' scp h1 h2
  rw [hk2 scp hp1 hp2] at h3
  exact H.rd u x hx hc x' scp y k h1 h2 h3 h4 h5


/-- **The donation step** (module docstring; x86 `donate_refines`'s relation part; gen 11: via `donateG`, + `hni`). -/
theorem SchedSRA.donateB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T) (hsc0 : sc ≠ 0#u64)
    (htw0 : L.mem s (scTcbA sc) = 0#u64) (hts0 : L.mem s (scA t) = 0#u64) (hni : NotIdleScA m (scNameA m sc))
    {xs : Fl4SpecA64.SchedContext} {ns : Nat} {xt : Fl4SpecA64.Tcb}
    (hks : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    SchedSRB st Z m κ (L.wr (L.wr s (scTcbA sc) t) (scA t) sc)
      (donStA σ (scNameA m sc) (specPtr t) xs ns xt) (specPtr t) := by
  refine H.donateG hsc ht hsc0 (fun u x hu hp => ?_) hts0 hni hks hkt
  obtain ⟨x', n', hk', hx⟩ := H.scr.sc sc hsc
  rw [hks] at hk'; cases hk'
  obtain ⟨y, n, hy, hyu⟩ := H.inv.back u x _ hu hp
  rw [hks] at hy; cases hy
  rw [hx.tcb, ← scTcbA_eqSc, htw0, optRefS_zero] at hyu; cases hyu
end

end

end Fl4ProofsA64.P3.Sched
