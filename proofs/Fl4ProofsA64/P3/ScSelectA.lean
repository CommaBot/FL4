import Fl4ProofsA64.P3.ScArchSwA
import Fl4ProofsA64.P3.ScDeqA
import Fl4ProofsA64.P3.ScCfgChargeA
import Fl4SpecA64.Ext.SchedTail
import Fl4ProofsA64.P1.QueueChoose

/-!
The selected-thread switch. [J] The selected TCB is typed and local.
[P] `ArchSwFA` accounts for roots while the extracted scheduler
dequeues and writes CUR_THREAD. The outgoing SC is still current at
this point.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

set_option maxHeartbeats 85000

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Switch the roots before dequeuing the selected TCB. CUR_THREAD is
the final write; the outgoing SC is billed later. -/
theorem switch_to_thread_wordsA {Z : XSetsA} {m : McState}
    {s : S} {a : A} {σ : State Unit} {AR : A → HwRootA → Prop}
    (J : JAtZAX (L := L) AR Z s a σ m) (P : ArchSwFA st ar) (V : VsRootOKA σ) (T : ArchTieA (L := L) Z s σ)
    {t : U64} (ht : t ∈ Z.T) (hD : ∃ s1, sched.dequeue st s t = ok s1) :
    sched.switch_to_thread st ar s a t ⦃ r => ∃ s1,
      sched.dequeue st s t = ok s1 ∧
      P.rootWrites a r.2 (L.cpu s).val (threadRootWritesA σ (specPtr t)) ∧
      r.1 = L.wr s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) t ⦄ := by
  obtain ⟨s1, deq⟩ := hD
  unfold sched.switch_to_thread
  refine WP.spec_bind (P.execThread s a (L.cpu s).val σ t Z m AR J rfl ht V T.Y0 T.K (T.R t ht) T.c0) ?_
  rintro ⟨s0, a1⟩ ⟨e, trace⟩
  change s0 = s at e
  subst s0
  simp only [uncurry_apply_pair]
  rw [deq, bind_ok]
  refine WP.spec_bind (sched.set_cur_thread.spec s1 t) ?_
  intro s2 hs
  exact (WP.spec_ok _).2 ⟨s1, rfl, trace, hs⟩

/-- The idle path writes the kernel root and then CUR_THREAD. -/
theorem switch_to_idle_thread_wordsA {Z : XSetsA} {m : McState}
    {s : S} {a : A} {σ : State Unit} {AR : A → HwRootA → Prop}
    (J : JAtZAX (L := L) AR Z s a σ m) (P : ArchSwFA st ar) (V : IdleVtA σ) (T : ArchTieA (L := L) Z s σ) :
    sched.switch_to_idle_thread st ar s a ⦃ r =>
      P.rootWrites a r.2 (L.cpu s).val (kernelRootWritesA σ) ∧
      r.1 = L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) (L.idleW s) ⦄ := by
  unfold sched.switch_to_idle_thread
  refine WP.spec_bind (sched.idle_thread.spec' s) ?_
  intro t ht
  refine WP.spec_bind (P.execIdle s a (L.cpu s).val σ Z m AR J rfl V T.K T.c0) ?_
  rintro ⟨s1, a1⟩ ⟨e, trace⟩
  change s1 = s at e
  subst s1
  refine WP.spec_bind (sched.set_cur_thread.spec s t) ?_
  intro s2 hs
  rw [WP.spec_ok]
  exact ⟨trace, hs.trans (congrArg _ ht)⟩

private abbrev queuePrioA (p : U64) : Fl4SpecA64.Priority := BitVec.ofNat 8 p.val

private theorem prioWordA (q : Fl4SpecA64.Priority) : ∃ p : U64, p.val < 256 ∧ queuePrioA p = q := by
  refine ⟨⟨BitVec.ofNat 64 q.toNat⟩, ?_, ?_⟩
  · have := q.isLt
    show (BitVec.ofNat 64 q.toNat).toNat < 256
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 8 (BitVec.ofNat 64 q.toNat).toNat).toNat = q.toNat
    have := q.isLt
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

private theorem queuePrio_leA {p q : U64} (hp : p.val < 256) (hq : q.val < 256) :
    queuePrioA p ≤ queuePrioA q ↔ p.val ≤ q.val := by
  rw [BitVec.le_def]
  simp only [queuePrioA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

private theorem queueMaxA {Q : Set Fl4SpecA64.Priority} {m : Fl4SpecA64.Priority}
    (hm : m ∈ Q) (hle : ∀ x ∈ Q, x ≤ m) : Fl4SpecA64.setMax Q = m := by
  have unique : ∃! x, x ∈ Q ∧ ∀ y ∈ Q, y ≤ x :=
    ⟨m, ⟨hm, hle⟩, fun y hy => BitVec.le_antisymm (hle y hy.1) (hy.2 m hm)⟩
  unfold Fl4SpecA64.setMax Fl4SpecA64.The
  rw [dif_pos unique]
  exact unique.unique (Classical.choose_spec unique).1 ⟨hm, hle⟩

theorem readyBitmapEmptyA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) :
    L.l1W s (L.cpu s) = 0#u64 ↔ ∀ p, σ.readyQueues σ.curDomain p = [] := by
  let c := L.cpu s
  have hB := (H.core.ready c H.sch.cpuCs).2
  rw [H.rest.curDom.1]
  have all : (∀ prio, σ.readyQueues 0 prio = []) ↔ ∀ p : U64, p.val < 256 → Z.Q c p = [] := by
    constructor
    · intro h p hp
      have z := h (queuePrioA p)
      rw [H.rest.rq p hp] at z
      exact List.map_eq_nil_iff.1 z
    · intro h q
      obtain ⟨p, hp, rfl⟩ := prioWordA q
      rw [H.rest.rq p hp, h p hp]
      rfl
  rw [all]
  constructor
  · intro h0 p hp
    by_contra hne
    have h2 := (hB.l2 p hp).2 hne
    have h1 := (hB.l1 (p.val / 64) (by omega)).2 ⟨by omega, fun e => by rw [e] at h2; simp at h2⟩
    rw [h0] at h1
    simp at h1
  · intro h
    by_contra h0
    obtain ⟨i, hi, hb⟩ := (ne_zero_iff_bit _).1 h0
    obtain ⟨hi4, hl2⟩ := (hB.l1 i hi).1 hb
    obtain ⟨j, hj, hbj⟩ := (ne_zero_iff_bit _).1 hl2
    have hp : (64 * i + j) < 256 := by omega
    let p : U64 := ⟨BitVec.ofNat 64 (64 * i + j)⟩
    have hv : p.val = 64 * i + j := by
      change (BitVec.ofNat 64 (64 * i + j)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hp' : p.val < 256 := by rw [hv]; exact hp
    apply (hB.l2 p hp').1 _ (h p hp')
    rw [hv, show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega]
    exact hbj

private theorem queueMaxWordA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {p : U64} (hp : p.val < 256)
    (nonempty : Z.Q (L.cpu s) p ≠ [])
    (maximal : ∀ q : U64, q.val < 256 → Z.Q (L.cpu s) q ≠ [] → q.val ≤ p.val) :
    Fl4SpecA64.setMax {q | σ.readyQueues σ.curDomain q ≠ []} = queuePrioA p := by
  rw [H.rest.curDom.1]
  refine queueMaxA (by simpa only [Set.mem_setOf_eq, H.rest.rq p hp, Ne, List.map_eq_nil_iff] using nonempty) ?_
  intro q hq
  obtain ⟨w, hw, rfl⟩ := prioWordA q
  apply (queuePrio_leA hw hp).2
  apply maximal w hw
  intro empty
  apply hq
  change σ.readyQueues 0 (queuePrioA w) = []
  rw [H.rest.rq w hw, empty]
  rfl

theorem choose_pick_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (hne : L.l1W s (L.cpu s) ≠ 0#u64) :
    (do
      let prio ← sched.highest_prio st s 0#u64
      let off ← sched.rq_head_off 0#u64 prio
      let q ← sched.q_get st s (L.cpu s) off
      ok q.head) ⦃ t => t ∈ Z.T ∧ L.mem s (affA t) = L.cpu s ∧
      specPtr t = Fl4SpecA64.the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head? ⦄ := by
  have hB := H.core.ready _ H.sch.cpuCs
  refine WP.spec_bind (sched.highest_prio.spec s 0#u64 _ (H.core.nodes _ H.sch.cpuCs) hB.2 hne) ?_
  rintro p ⟨hp, hpne, hmax⟩
  refine WP.spec_bind (sched.rq_head_off.spec 0#u64 p hp) ?_
  rintro off ⟨off_post, off_post1⟩
  refine WP.spec_bind (sched.q_get.spec s (L.cpu s) off) ?_
  intro q q_post
  rw [WP.spec_ok]
  have hq : q = L.rqQ s (L.cpu s) p := by rw [q_post, off_post1, off_post]; rfl
  have hrel := hB.1.rel p hp
  obtain ⟨t, rest, ht⟩ := List.exists_cons_of_ne_nil hpne
  have hhead : q.head = t := by rw [hq, hrel.head, ht]; rfl
  rw [hhead]
  have hmem : t ∈ Z.Q (L.cpu s) p := by rw [ht]; exact List.mem_cons_self
  refine ⟨H.core.memT H.sch.cpuCs hp hmem, (H.core.inQ _ H.sch.cpuCs p hp _ hmem).1, ?_⟩
  rw [H.rest.curDom.1]
  have hmx := queueMaxWordA H hp hpne hmax
  rw [H.rest.curDom.1] at hmx
  unfold maxNonEmptyQueue
  rw [hmx, H.rest.rq p hp, ht]
  rfl

private theorem bitmapDomainA : sched.bitmap_dom 0#u64 = ok 0#u64 := by
  unfold sched.bitmap_dom layout.NUM_DOMAINS fl4_abi.config.NUM_DOMAINS
  rfl

private theorem localBitmapOffsetA : sched.l1_off 0#u64 = ok l1Off := by
  unfold sched.l1_off l1Off layout.node.L1_BITMAP
  simp only [lift, bind_ok]
  congr 1

/-- The fast-fail bitmap test compares the candidate against the maximum
ready priority, with the empty ready queue accepted. -/
theorem is_highest_prio_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ) {p : U64} (hp : p.val < 256) :
    sched.is_highest_prio st s 0#u64 p ⦃ b =>
      b = @decide (isHighestPrio σ.curDomain (queuePrioA p) σ) (Classical.propDecidable _) ⦄ := by
  unfold sched.is_highest_prio
  rw [bitmapDomainA, bind_ok, L.cur_cpu_eq, bind_ok, localBitmapOffsetA, bind_ok,
    eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok]
  change (if L.l1W s (L.cpu s) = 0#u64 then _ else _) ⦃ _ ⦄
  by_cases empty : L.l1W s (L.cpu s) = 0#u64
  · rw [if_pos empty, WP.spec_ok]
    exact (@decide_eq_true _ (Classical.propDecidable _) (Or.inl ((readyBitmapEmptyA H).1 empty))).symm
  · rw [if_neg empty]
    have bitmap := (H.core.ready _ H.sch.cpuCs).2
    refine WP.spec_bind (sched.highest_prio.spec s 0#u64 _ (H.core.nodes _ H.sch.cpuCs) bitmap empty) ?_
    rintro q ⟨hq, nonempty, maximal⟩
    rw [WP.spec_ok]
    have maxEq := queueMaxWordA H hq nonempty maximal
    have nonemptySpec := mt (readyBitmapEmptyA H).2 empty
    unfold isHighestPrio
    rw [maxEq]
    apply decide_eq_decide.2
    rw [or_iff_right nonemptySpec]
    exact (queuePrio_leA hq hp).symm

/-- The concrete dispatch uses the idle branch exactly when all ready
queues of the current domain are empty. Otherwise it switches to the
head of the highest nonempty queue. -/
theorem choose_thread_casesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {a : A} {σ : State Unit} (H : SchedSRN st Z m κ s σ) (P : S × A → Prop)
    (idle : (∀ prio, σ.readyQueues σ.curDomain prio = []) →
      sched.switch_to_idle_thread st ar s a ⦃ r => P r ⦄)
    (run : ∀ t, t ∈ Z.T → L.mem s (affA t) = L.cpu s →
      (¬ ∀ prio, σ.readyQueues σ.curDomain prio = []) →
      specPtr t = Fl4SpecA64.the (maxNonEmptyQueue (σ.readyQueues σ.curDomain)).head? →
      sched.switch_to_thread st ar s a t ⦃ r => P r ⦄) :
    sched.choose_thread st ar s a ⦃ r => P r ⦄ := by
  unfold sched.choose_thread
  have one : ¬ layout.NUM_DOMAINS > 1#u64 := by
    simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  rw [if_neg one, bind_ok, L.cur_cpu_eq, bind_ok, bitmapDomainA, bind_ok, localBitmapOffsetA, bind_ok,
    eq_of_spec_fd (obj.node_get.spec s _ _), bind_ok]
  change (if (L.l1W s (L.cpu s) != 0#u64) = true then _ else _) ⦃ _ ⦄
  by_cases empty : L.l1W s (L.cpu s) = 0#u64
  · rw [empty]
    simp only [show (0#u64 != 0#u64) = false from by decide, Bool.false_eq_true, ↓reduceIte]
    exact idle ((readyBitmapEmptyA H).1 empty)
  · rw [if_pos (bne_iff_ne.2 empty)]
    let pri := sched.highest_prio st s 0#u64
    let read := fun p => sched.rq_head_off 0#u64 p
    let queue := fun off => sched.q_get st s (L.cpu s) off
    let choose := fun t => sched.switch_to_thread st ar s a t
    have factored :
        Std.bind pri (fun p => Std.bind (read p) (fun off => Std.bind (queue off) (fun q => choose q.head))) =
          Std.bind (Std.bind pri (fun p => Std.bind (read p) (fun off =>
            Std.bind (queue off) (fun q => ok q.head)))) choose := by
      simp only [cfgResultAssocA, bind_ok]
    change (Std.bind pri (fun p => Std.bind (read p) (fun off =>
      Std.bind (queue off) (fun q => choose q.head)))) ⦃ _ ⦄
    rw [factored]
    refine WP.spec_bind (choose_pick_refinesA H empty) ?_
    rintro t ⟨ht, hlocal, hp⟩
    exact run t ht hlocal (mt (readyBitmapEmptyA H).2 empty) hp

end

end Fl4ProofsA64.P3.Sched
