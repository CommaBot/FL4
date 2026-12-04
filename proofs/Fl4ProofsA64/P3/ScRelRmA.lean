/-
P3 (AArch64): current-core release removal, used by SC unbind.
Ports x86 `ScAwaken.release_remove_repr` and `ScConfig.release_remove_refines`.
The thread removed may still have an unreleased SC until the binding is cleared,
so the intermediate relation is `SchedSRB` at that thread. No named premises.
-/
import Fl4ProofsA64.P3.ScDeqA
import Fl4ProofsA64.P3.ScPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

section Spec
open Fl4SpecA64

def releaseRemoveStA (σ : State Unit) (t : ObjRef) : State Unit :=
  setRelA σ (tcbSchedDequeue t σ.releaseQueue)
    (if σ.releaseQueue.head? = some t then true else σ.reprogramTimer)

theorem tcbReleaseRemove_eqA (σ : State Unit) (t : ObjRef) :
    tcbReleaseRemove (Z := Unit) t σ = ({((), releaseRemoveStA σ t)}, False) := by
  unfold tcbReleaseRemove
  rw [nd_gets_bindSc]
  have hh : (σ.releaseQueue ≠ [] ∧ the σ.releaseQueue.head? = t) ↔ σ.releaseQueue.head? = some t := by
    cases e : σ.releaseQueue with
    | nil => simp
    | cons a xs => simp [the_someA]
  unfold Fl4Spec.NonDet.when releaseRemoveStA
  by_cases hhead : σ.releaseQueue.head? = some t
  · rw [if_pos (hh.2 hhead), if_pos hhead]
    have hset : Fl4Spec.NonDet.modify (fun s : State Unit => { s with reprogramTimer := true }) σ =
        ({((), { σ with reprogramTimer := true })}, False) := rfl
    rw [nd_bind_oneSc hset, nd_pure_bindSc]
    rfl
  · rw [if_neg (fun h => hhead (hh.1 h)), if_neg hhead]
    rw [nd_bind_oneSc (show Fl4Spec.NonDet.pure (σ := State Unit) () σ = ({((), σ)}, False) from rfl),
      nd_pure_bindSc]
    rfl

theorem releaseRemoveStA_notMem (σ : State Unit) (t : ObjRef) :
    t ∉ (releaseRemoveStA σ t).releaseQueue := by
  intro hm
  exact of_decide_eq_true (List.mem_filter.1 hm).2 rfl

theorem releaseRemoveStA_of_notMem {σ : State Unit} {t : ObjRef} (hn : t ∉ σ.releaseQueue) :
    releaseRemoveStA σ t = σ := by
  have hhead : σ.releaseQueue.head? ≠ some t := fun h => hn (List.mem_of_head? h)
  unfold releaseRemoveStA tcbSchedDequeue
  rw [if_neg hhead, List.filter_eq_self.2 fun u hu => by simpa using fun e : t = u => hn (e ▸ hu)]
  rfl

theorem ScInvA.releaseRemove {m : McState} {σ : State Unit} (h : ScInvA m σ) (t : ObjRef) :
    ScInvA m (releaseRemoveStA σ t) := by
  refine ⟨h.refills, h.rr, h.ntfnIdle, h.ntfnIdleOf, fun u hu => h.relSc u (List.mem_filter.1 hu).1, ?_,
    h.back, h.tcbScNotIdle⟩
  have hf := h.sorted.filter (fun u => decide (t ≠ u))
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hf
  have keep (u : ObjRef) (hu : u ∈ σ.releaseQueue) : specRtA (releaseRemoveStA σ t) u = specRtA σ u := by
    obtain ⟨x, p, y, n, h1, h2, h3, h4⟩ := h.relSc u hu
    have hh := h.ne h3 h4
    rw [specRtA_of (σ := releaseRemoveStA σ t) h1 h2 h3 hh, specRtA_of h1 h2 h3 hh]
  rw [keep a (List.mem_filter.1 ha).1, keep b (List.mem_filter.1 hb).1]
  exact hab

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add
private def relLinks (o : Nat) : Prop := o = 64 ∨ o = 72

/-- Removing the queue links and flag after the timer decision leaves the timer word alone. -/
private theorem relRemoveLinksA {T : Set U64} (s : S) (c t : U64) (xs : List U64)
    (hT : TcbPlaced T) (ht : t ∈ T) (hN : NodePlaced st T s c)
    (h : QueueRel (L.mem s) T .Sched (L.relQ s c) xs) (htx : t ∈ xs) :
    (do
      let q ← sched.q_get st s c layout.node.RELEASE_HEAD
      let (q', s') ← tcbqueue.remove st s tcbqueue.Link.Sched q t
      let s'' ← sched.q_set st s' c layout.node.RELEASE_HEAD q'
      sched.set_flag st s'' t sched.Q_RELEASE false) ⦃ r => WritesIn st s r (L.QFootN s xs c relLinks t) ⦄ := by
  refine WP.spec_bind (sched.q_get.spec s c layout.node.RELEASE_HEAD) ?_
  intro q hq
  have he : q = L.relQ s c := hq
  refine WP.spec_bind (tcbqueue.remove.rel s .Sched q t xs hT (he ▸ h) htx) ?_
  rintro ⟨q', s'⟩ hq'
  simp only [WP.uncurry'_pair] at hq'
  obtain ⟨-, hf, -, -⟩ := hq'
  refine WP.spec_bind (sched.q_set.spec s' c layout.node.RELEASE_HEAD q') ?_
  intro s'' hs''
  have hw : WritesIn st s' s'' (L.NodeOf s c relLinks) := by
    rw [hs'', nodeAt_of_ksb hf.writesIn.1, nodeAt_of_ksb hf.writesIn.1]
    exact ((writesIn_node (P := relLinks) hN (by rw [relh_val]; simp [relLinks]) (by rw [relh_val]; omega)
      (by rw [relh_val])).trans (writesIn_node (P := relLinks) hN (by rw [relt_val]; simp [relLinks])
        (by rw [relt_val]; omega) (by rw [relt_val]))).mono fun _ h => h.elim id id
  refine WP.spec_mono (sched.set_flag.spec s'' t sched.Q_RELEASE false) ?_
  intro r hr
  simp only [Bool.false_eq_true, ite_false] at hr
  have wi : WritesIn st s'' r (· = inqA t) := by rw [hr]; exact writesIn_inq (hT t ht)
  refine ((hf.writesIn.trans hw).trans wi).mono fun _ h => ?_
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- If the removed thread heads its release queue, set REPROGRAM. Otherwise keep it.
Ports x86 `release_remove_repr` and `release_remove_norepr`. -/
theorem sched.release_remove.reprogramA {T : Set U64} (s : S) (t : U64) (xs : List U64)
    (hT : TcbPlaced T) (ht : t ∈ T) (hN : NodePlaced st T s (L.mem s (affA t)))
    (hN' : NodePlaced st T s (L.cpu s)) (h : QueueRel (L.mem s) T .Sched (L.relQ s (L.mem s (affA t))) xs)
    (hb : (L.mem s (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64) (htx : t ∈ xs) :
    sched.release_remove st s t ⦃ s' =>
      L.mem s' (L.nodeAt s' (L.mem s (affA t)) layout.node.REPROGRAM) =
        if xs.head? = some t then 1#u64 else L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.REPROGRAM) ⦄ := by
  let c := L.mem s (affA t)
  have hr : layout.node.REPROGRAM.val = 56 := repr_val
  have hcond : L.mem s (L.nodeAt s c layout.node.RELEASE_HEAD) = t ↔ xs.head? = some t := by
    change (L.relQ s c).head = t ↔ _
    rw [h.head]
    obtain ⟨u, ys, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem htx)
    rw [e]
    simp only [List.headD_cons, List.head?_cons, Option.some.injEq]
  unfold sched.release_remove
  refine WP.spec_bind (sched.in_release_queue.spec s t) ?_
  rintro _ rfl
  rw [if_pos (decide_eq_true hb)]
  refine WP.spec_bind (obj.Tcb.affinity.spec s t) ?_
  rintro _ rfl
  refine WP.spec_bind (obj.node_get.spec s c layout.node.RELEASE_HEAD) ?_
  intro i hi
  rw [hi]
  have tail (s1 : S) (hk : L.ksb s1 = L.ksb s) (hc : L.cpu s1 = L.cpu s)
      (hq : QueueRel (L.mem s1) T .Sched (L.relQ s1 c) xs) :
      (do
        let q ← sched.q_get st s1 c layout.node.RELEASE_HEAD
        let (q', s') ← tcbqueue.remove st s1 tcbqueue.Link.Sched q t
        let s'' ← sched.q_set st s' c layout.node.RELEASE_HEAD q'
        sched.set_flag st s'' t sched.Q_RELEASE false) ⦃ r =>
          L.mem r (L.nodeAt r c layout.node.REPROGRAM) = L.mem s1 (L.nodeAt s1 c layout.node.REPROGRAM) ⦄ := by
    have hNc := hN.ksb hk
    have hNcur : NodePlaced st T s1 (L.cpu s1) := by rw [hc]; exact hN'.ksb hk
    refine WP.spec_mono (relRemoveLinksA s1 c t xs hT ht hNc hq htx) ?_
    intro r hw
    exact node_qfoot hT hq.mem hNc hNcur ht (hw.mono fun _ h => h.toQFoot) hNc
      (by rw [hr]; omega) (by rw [hr]) (fun _ => by rw [hr]; simp [relLinks]) (fun _ => by rw [hr]; omega)
  by_cases hhead : xs.head? = some t
  · rw [if_pos (hcond.2 hhead)]
    refine WP.spec_bind (sched.set_reprogram_on.spec s c) ?_
    rintro s1 rfl
    have hk := L.ksb_wr s (L.nodeAt s c layout.node.REPROGRAM) 1#u64
    have hc := L.cpu_wr s (L.nodeAt s c layout.node.REPROGRAM) 1#u64
    have hq : QueueRel (L.mem (L.wr s (L.nodeAt s c layout.node.REPROGRAM) 1#u64)) T .Sched
        (L.relQ (L.wr s (L.nodeAt s c layout.node.REPROGRAM) 1#u64) c) xs := by
      rw [relQ_wr_node hN hN (by rw [hr]; omega) (by rw [hr]) (fun _ => by rw [hr]; omega)]
      exact h.wr_node hT hN (by rw [hr]; omega) (by rw [hr])
    refine WP.spec_mono (tail _ hk hc hq) ?_
    intro r he
    rw [if_pos hhead, he, nodeAt_of_ksb hk, L.mem_wr_same (nodeAt_aligned hN (by rw [hr]; omega) (by rw [hr]))]
  · rw [if_neg (fun he => hhead (hcond.1 he))]
    simp only [bind_ok]
    refine WP.spec_mono (tail s rfl rfl h) ?_
    intro r he
    rw [if_neg hhead]
    exact he

set_option maxHeartbeats 1200000 in
/-- Rebuild the scheduler relation after removing one entry from the current release queue.
Only the removed thread can lose the released-or-queued condition. -/
theorem SchedSRA.releaseRemoveQ {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hw : WritesIn st s s' (L.QFoot s (Z.R (L.cpu s)) (L.cpu s) RelOffs t))
    (hcore : SchedCoreA st Z.T Z.Cs s' Z.Q (Function.update Z.R (L.cpu s) ((Z.R (L.cpu s)).erase t)))
    (hrep : (releaseRemoveStA σ (specPtr t)).reprogramTimer =
      decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64)) :
    (∀ u ∈ Z.T, L.mem s' (scA u) = L.mem s (scA u)) ∧
    SchedSRB st { Z with R := Function.update Z.R (L.cpu s) ((Z.R (L.cpu s)).erase t) } m κ s'
      (releaseRemoveStA σ (specPtr t)) (specPtr t) := by
  let σ' := releaseRemoveStA σ (specPtr t)
  have hcur := H.sch.cpuCs
  have hN := H.core.nodes _ hcur
  have hQ := H.core.release _ hcur
  have hT := H.core.tcbs
  have hW := hQ.mem
  obtain ⟨-, -, out⟩ := ext_qfoot hT hW hN hN ht hcur hcur hw
  have scK (u : U64) (hu : u ∈ Z.T) : L.mem s' (scA u) = L.mem s (scA u) :=
    sc_qfoot hT hW hN hN ht hw hu
  have nK (c : U64) (hc : c ∈ Z.Cs) (o : U64) (ho : o.val < 56) (ha : o.val % 8 = 0) :
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := by
    have hn := node_qfoot hT hW hN hN ht hw (H.core.nodes c hc) (o := o) (by omega) ha
      (fun _ => by simp only [RelOffs]; omega) (fun _ => by omega)
    rwa [nodeAt_of_ksb hw.1] at hn
  have tK (u : U64) (hu : u ∈ Z.T) (K : U64) (hK : K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64) :
      L.mem s' (wa u K) = L.mem s (wa u K) := by
    have hv : K.val = 3520 ∨ K.val = 3448 ∨ K.val = 3432 := by rcases hK with rfl | rfl | rfl <;> simp
    exact field_qfoot hT hW hN hN ht hw hu (by omega) (by omega) (by omega) (fun _ => by omega)
  have href : σ'.releaseQueue = ((Z.R (L.cpu s)).erase t).map specPtr := by
    change Fl4SpecA64.tcbSchedDequeue (specPtr t) σ.releaseQueue = _
    rw [H.rest.rel, tcbSchedDequeue_mapA hQ.nodup]
  have hscK (a : U64) (ha : Aligned a) (hf : ScFootA Z.C m σ a) : L.mem s' a = L.mem s a :=
    out a (H.toSchedSRN.scOut ha hf)
  refine ⟨scK, ⟨?_, fun u x hne hk hc y p z ns hy hp hz ha hn => ?_⟩⟩
  · refine H.toSchedSRN.rebuildG (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o ho ha _ _ => nK c hc o ho ha)
      (fun K hK => ?_) tK (H.scr.frame hscK (fun _ _ => rfl)) (H.scp.of_kheap (fun _ _ => rfl))
      (fun _ _ x hx => ⟨x, hx, rfl, rfl⟩)
      (fun u hu => by obtain ⟨x, h1, h2⟩ := H.sch.tcb u hu; exact ⟨x, h1, by rw [scK u hu]; exact h2⟩)
      (fun u hu h => by rw [scK u hu] at h ⊢; exact H.rest.scMem u hu h)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrep ?_ H.actOn (H.inv.releaseRemove _) hcore H.rest.rq
      H.rest.rqDom (by rw [Function.update_self]; exact href)
      ⟨H.run.1, fun u hu => H.run.2 u (List.mem_filter.1 hu).1⟩
      (fun c hc => hscK _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2)
    · have hKv : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
      have hf := H.ksFit
      have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
      have hkb := H.ksb_al
      refine out _ ⟨by unfold Aligned; rw [hv]; omega, fun y hy => ?_, fun c hc => ?_⟩
      · have := H.tcb_ks hy; rw [hv]; unfold ksSizeA at this; omega
      · rw [hv]; unfold LawfulStore.nodeBase; omega
    · change σ.schedulerAction = _
      rw [nK _ hcur layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION])]
      exact H.sch.act
  · have hno : u ∉ σ.releaseQueue := fun hu => hn (List.mem_filter.2 ⟨hu, by simpa using Ne.symm hne⟩)
    exact H.rd u x hk hc y p z ns hy hp hz ha hno

set_option maxHeartbeats 1200000 in
/-- Release-queue removal on the calling core, through the unlink's intermediate `SchedSRB`. -/
theorem release_remove_refines_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {t : U64} (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) :
    sched.release_remove st s t ⦃ s' => ∃ R',
      (∀ u ∈ Z.T, L.mem s' (scA u) = L.mem s (scA u)) ∧
      SchedSRB st { Z with R := R' } m κ s' (releaseRemoveStA σ (specPtr t)) (specPtr t) ∧
      MFrA (st := st) Z m s s' σ (releaseRemoveStA σ (specPtr t)) ⦄ := by
  have hcur := H.sch.cpuCs
  have hc := H.core.aff t ht
  have hT := H.core.tcbs
  have hN := H.core.nodes _ hc
  have hN' := H.core.nodes _ hcur
  have hrel := H.core.release _ hc
  have hm := (H.core.released t ht).1
  by_cases hb : (L.mem s (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64
  · refine WP.spec_mono (WP.spec_and (WP.spec_and
      (sched.release_remove.rel s t _ hT ht hN hrel hm) (sched.release_remove.footN s t _ hT ht hN hN' hrel hm))
      (sched.release_remove.reprogramA s t _ hT ht hN hN' hrel hb (hm hb))) ?_
    rintro s' ⟨⟨hq, hwN, hinq⟩, hrep⟩
    have hw := hwN.mono fun _ h => h.toQFoot
    rw [if_pos hb] at hq hinq
    have hcore := core_release_step (tIn := False) H.core hcur ht rfl (fun _ hw => Or.inr hw)
      (fun hmem _ hc' _ hp hy => H.core.QR hc' hp hy hc hmem) hw hq
      (fun u => by rw [hrel.nodup.mem_erase_iff]; simp [and_comm])
      (by rw [hinq, andn_qr_qr]; simp) (by rw [hinq, andn_qr_qq]) False.elim
    rw [hon] at hcore hw hrep
    have hdec : (releaseRemoveStA σ (specPtr t)).reprogramTimer =
        decide (L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64) := by
      rw [← nodeAt_of_ksb hw.1, hrep]
      have hhead : σ.releaseQueue.head? = some (specPtr t) ↔ (Z.R (L.cpu s)).head? = some t := by
        rw [H.rest.rel]
        cases Z.R (L.cpu s) with
        | nil => simp
        | cons u us => simp only [List.map_cons, List.head?_cons, Option.some.injEq]; exact ⟨specPtr_inj, congrArg specPtr⟩
      change (if σ.releaseQueue.head? = some (specPtr t) then true else σ.reprogramTimer) = _
      by_cases hh : (Z.R (L.cpu s)).head? = some t
      · rw [if_pos (hhead.2 hh), if_pos hh]
        simp
      · rw [if_neg (fun h => hh (hhead.1 h)), if_neg hh]
        exact H.rest.repr
    obtain ⟨hsc, H'⟩ := H.releaseRemoveQ ht hon hw hcore hdec
    have hwN' := hwN
    rw [hon] at hwN'
    exact ⟨_, hsc, H', MFrA.of_sw rfl (hwN'.mono fun _ h => H.toSchedSRN.qfoot_swr
      (H.core.release _ hcur).mem hcur ht h)⟩
  · have hb0 := not_not.1 hb
    have hn := (H.relOn ht hon).1 hb0
    refine WP.spec_mono (sched.release_remove.noop s t hb0) ?_
    intro s' hs'
    subst s'
    rw [releaseRemoveStA_of_notMem hn]
    exact ⟨Z.R, fun _ _ => rfl, H.toB _, MFrA.refl Z m s σ⟩

end

end

end Fl4ProofsA64.P3.Sched
