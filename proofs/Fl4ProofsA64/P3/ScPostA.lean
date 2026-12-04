/-
P3 (aarch64, A64-P3-MCS gen 6): **`postpone` on the donation block's relation** (ruling 23:44Z gen-6 item 1; x86
`P3/ScResume`'s `postpone_refines`, ported).

* **`RdExA σ p`** / **`SchedSRB st Z m κ s σ p`** (ruling 23:44Z item 1): `SchedSRN` (= `SchedSRA` without `rd`) with
  l4v `released_ipc_queues` at every TCB but `p` — the relation between `sched_context_donate` and
  `sched_context_resume`. **`SchedSRA.toB`**, **`SchedSRB.toA`** (`rd` back from `RelIfBoundSc` at `p`).
* `SchedSRN.scOut` (an SC word lies outside the TCBs and the nodes), **`SchedSRN.set_repr`** (x86
  `SchedRel.set_reprogram`: writing the current core's `REPROGRAM` word sets `reprogram_timer`),
  **`SchedSRN.relEnq`** (x86 `SchedRel.rstep` after `release_enqueue_refines`: the relation with the new release list,
  `reprogram_timer` read off the word).
* **`postpone_refinesA`** (x86 `postpone_refines`): FL4's `postpone sc` of a local thread `t` bound both ways to an
  active SC `sc` of the current core, in no queue, refines l4v `postpone`: single outcome, the heap, action, clock and
  ready queues kept, `t` in the release queue, and `SchedSRA` (with `rd`: `t` is released) with the new release lists.

No named premise. Hypotheses: `hsc` / `ht` / `htw` / `hts` (the binding), `hon` / `hcpu` (the local case),
`hq0` / `hr0` / `hnqs` (in no queue), `hta` (active), `hrunt` (runnable).
-/
import Fl4ProofsA64.P3.ScRelEnqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section RdEx
open Fl4SpecA64

/-- l4v `released_ipc_queues` at every TCB but `p` (ruling 23:44Z item 1). -/
def RdExA (σ : State Unit) (p : ObjRef) : Prop :=
  ∀ u x, u ≠ p → σ.kheap u = some (.tcb x) → inClassRSc x.tcbState x.tcbFault → RelIfBoundSc σ u

end RdEx

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]

/-- **The donation block's relation** (module docstring). -/
structure SchedSRB (Z : XSetsA) (m : Fl4SpecA64.McState) (κ : U64 → U64) (s : S) (σ : Fl4SpecA64.State Unit)
    (p : Fl4SpecA64.ObjRef) : Prop extends SchedSRN st Z m κ s σ where
  rdEx : RdExA σ p

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem SchedSRA.toB {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (p : Fl4SpecA64.ObjRef) : SchedSRB st Z m κ s σ p :=
  ⟨H.toSchedSRN, fun u x _ hx hc => H.rd u x hx hc⟩

theorem SchedSRB.toA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {p : Fl4SpecA64.ObjRef} (H : SchedSRB st Z m κ s σ p) (hp : RelIfBoundSc σ p) : SchedSRA st Z m κ s σ :=
  ⟨H.toSchedSRN, fun u x hx hc => by
    by_cases e : u = p
    · subst e; exact hp
    · exact H.rdEx u x e hx hc⟩

/-- An SC word lies outside the TCBs and the nodes. -/
theorem SchedSRN.scOut {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {a : U64} (ha : Aligned a) (hf : ScFootA Z.C m σ a) :
    OutsideObjs st Z.T Z.Cs s a := by
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hks := H.scp.ks_out hf
  refine ⟨ha, fun t ht => ?_, fun c hc => ?_⟩
  · have := H.scp.th_out hf ((H.thT t).2 ht)
    simp only [ObjKindA.size] at this
    norm_num; omega
  · have := (hcs c).1 hc
    unfold LawfulStore.nodeBase; unfold ksSizeA at hks; omega

/-- **Writing the current core's `REPROGRAM` word** (x86 `SchedRel.set_reprogram`): `reprogram_timer` set. -/
theorem SchedSRN.set_repr {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) :
    SchedSRN st Z m κ (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64) { σ with reprogramTimer := true } := by
  obtain ⟨hA, hout⟩ := H.reprA
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  have hw : WritesIn st s (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64)
      (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
    (writesIn_wr hA).mono fun b hb => Or.inr hb
  obtain ⟨nK, gK, tK⟩ := H.keepW hw (by rw [hr56]; omega) (fun b hb => hb)
  have hsc : ∀ a, Aligned a → ScFootA Z.C m σ a →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64) a = L.mem s a :=
    fun a ha hf => L.mem_wr_ne hA ha (fun e => hout a hf (by rw [e]))
  have tw : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) →
      L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64) (wa t K) = L.mem s (wa t K) :=
    fun t ht K hK =>
    tK t ht K (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hcore : SchedCoreA st Z.T Z.Cs (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64) Z.Q Z.R :=
    H.core.agree hw.1 (fun u hu => ⟨tw u hu 3480#u64 (by simp), tw u hu 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by rw [hr56]; omega)) (fun u hu => tw u hu 3592#u64 (by simp))
      (fun u hu => tw u hu 3520#u64 (by simp)) (fun u hu => tw u hu 3448#u64 (by simp))
  have scK : ∀ t ∈ Z.T, L.mem (L.wr s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) 1#u64) (scA t) =
      L.mem s (scA t) := fun t ht => tw t ht 3464#u64 (by simp)
  exact H.rebuildG (Q' := Z.Q) (R' := Z.R) hw.1 hw.2.1
    (fun c hc o h1 h2 h3 h4 => nK c hc o (by omega) h2 (by rw [hr56]; exact h4))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun t ht K hK => tw t ht K (by rcases hK with h | h | h <;> simp [h]))
    (H.scr.frame hsc (fun _ _ => rfl)) (ScPlacedA.of_kheap H.scp (fun _ _ => rfl))
    (fun t ht x hx => ⟨x, hx, rfl, rfl⟩)
    (fun t ht => by obtain ⟨x, h1, h3⟩ := H.sch.tcb t ht; exact ⟨x, h1, by rw [scK t ht]; exact h3⟩)
    (fun t ht h => by rw [scK t ht] at h ⊢; exact H.rest.scMem t ht h)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show true = _; rw [L.mem_wr_same hA]; simp)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by rw [hr56]; simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    H.actOn (H.inv.of_kheap rfl rfl) hcore H.rest.rq H.rest.rqDom H.rest.rel H.run
    (fun c hc => hsc _ (H.scCoreFoot hc).1 (H.scCoreFoot hc).2)

/-- **`ScInvA` with `t` inserted into the release queue by ready time** (x86 `RelOK` after `release_enqueue`). -/
theorem SchedSRN.invRel {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ σ' : Fl4SpecA64.State Unit} {t : U64}
    (H : SchedSRN st Z m κ s σ) (hk : σ'.kheap = σ.kheap)
    (hr : σ'.releaseQueue = (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))).map specPtr)
    (ht : t ∈ Z.T) (h0 : L.mem s (scA t) ≠ 0#u64) (hta : (L.rmax s (L.mem s (scA t))).val ≠ 0) :
    ScInvA m σ' := by
  have hrtv : ∀ v ∈ relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s)),
      specRtA σ' (specPtr v) = (L.rtime s v).bv := by
    intro v hv
    unfold specRtA
    rcases mem_relIns.1 hv with e | hv'
    · rw [e, H.readyTimeK hk ht h0 hta]; rfl
    · rw [H.readyTimeK hk (H.relAct v hv').1 (H.relAct v hv').2.1 (H.relAct v hv').2.2]; rfl
  refine ⟨fun p y n hy => H.inv.refills p y n (by rw [← hk]; exact hy),
    fun p y n hy => H.inv.rr p y n (by rw [← hk]; exact hy),
    fun q x hx => H.inv.ntfnIdle q x (by rw [← hk]; exact hx),
    fun q x hx => H.inv.ntfnIdleOf q x (by rw [← hk]; exact hx), fun u hu => ?_, ?_,
    fun u x p hx hp => by rw [hk] at hx ⊢; exact H.inv.back u x p hx hp,
    fun u x p hx hp => H.inv.tcbScNotIdle u x p (by rw [← hk]; exact hx) hp⟩
  · rw [hr] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    rw [hk]
    rcases mem_relIns.1 hv with e | hv'
    · rw [e]
      obtain ⟨x, hkx, hsc⟩ := H.sch.tcb t ht
      obtain ⟨y, k, hky, hy⟩ := H.scr.sc _ (H.rest.scMem t ht h0)
      exact ⟨x, _, y, k, hkx, by rw [hsc]; unfold optScA; rw [if_neg h0]; rfl, hky, hy.active_of_rmax hta⟩
    · exact H.inv.relSc _ (by rw [H.rest.rel]; exact List.mem_map_of_mem hv')
  · have hs := relIns_sorted (L.rtime s) (L.rtime s t) t _ H.relSorted rfl
    unfold TimeSorted at hs
    rw [hr, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hs
    rw [hrtv a ha, hrtv b hb]
    exact hab

/-- **The relation after `release_enqueue`** (x86 `SchedRel.rstep` in `release_enqueue_refines`): the new release
list of the current core, the spec's release queue its image, `reprogram_timer` read off FL4's word. -/
theorem SchedSRN.relEnq {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s2 : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {t : U64} (ht : t ∈ Z.T) (h0 : L.mem s (scA t) ≠ 0#u64)
    (hta : (L.rmax s (L.mem s (scA t))).val ≠ 0)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) (b : Bool)
    (hcore2 : SchedCoreA st Z.T Z.Cs s2 Z.Q
      (Function.update Z.R (L.cpu s) (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s)))))
    (hw2N : WritesIn st s s2 (L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t)) :
    SchedSRN st { Z with R := Function.update Z.R (L.cpu s) (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))) }
      m κ s2
      { setRelA σ ((relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))).map specPtr) b with
        reprogramTimer := decide (L.mem s2 (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ≠ 0#u64) } := by
  have hw2 := hw2N.mono fun _ h => h.toQFoot
  have hT := H.core.tcbs
  have hcur := H.sch.cpuCs
  have hN := H.core.nodes _ hcur
  have hW : ∀ w ∈ t :: Z.R (L.cpu s), w ∈ Z.T := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact (H.relAct w hw).1
  obtain ⟨-, -, out⟩ := ext_qfoot hT hW hN hN ht hcur hcur hw2
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  have nodeIn : ∀ c' ∈ Z.Cs, (L.ksb s).val + 223488 ≤ L.nodeBase s c' ∧
      L.nodeBase s c' + 4288 ≤ (L.ksb s).val + ksSizeA := fun c' hc' => by
    have := hcl c' hc'; unfold LawfulStore.nodeBase ksSizeA; omega
  have nK : ∀ c' ∈ Z.Cs, ∀ o : U64, o.val < 56 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s c' o) = L.mem s (L.nodeAt s c' o) := by
    intro c' hc' o ho h8
    have := node_qfoot hT hW hN hN ht hw2 (H.core.nodes c' hc') (o := o) (by omega) h8
      (fun _ => by simp only [RelOffs]; omega) (fun _ => by omega)
    rwa [nodeAt_of_ksb hw2.1] at this
  have tK : ∀ y ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s2 (wa y K) = L.mem s (wa y K) := by
    intro y hy K hK
    have hK' : K.val = 3520 ∨ K.val = 3448 ∨ K.val = 3432 ∨ K.val = 3464 := by
      rcases hK with rfl | rfl | rfl | rfl <;> simp
    exact field_qfoot hT hW hN hN ht hw2 hy (by omega) (by omega) (by omega) (fun _ => by omega)
  have scK : ∀ y ∈ Z.T, L.mem s2 (scA y) = L.mem s (scA y) := fun y hy => tK y hy 3464#u64 (by simp)
  refine H.rebuildG hw2.1 hw2.2.1 (fun c hc o h1 h2 _ _ => nK c hc o h1 h2) (fun K hK => ?_)
    (fun y hy K hK => tK y hy K (by rcases hK with h | h | h <;> simp [h]))
    (H.scr.frame (fun a ha hfa => out a (H.scOut ha hfa)) (fun _ _ => rfl))
    (ScPlacedA.of_kheap H.scp (fun _ _ => rfl)) (fun y hy x hx => ⟨x, hx, rfl, rfl⟩)
    (fun y hy => by obtain ⟨x, h1, h3⟩ := H.sch.tcb y hy; exact ⟨x, h1, by rw [scK y hy]; exact h3⟩)
    (fun y hy h => by rw [scK y hy] at h ⊢; exact H.rest.scMem y hy h)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ H.actOn ?_ hcore2 H.rest.rq H.rest.rqDom
    (by simp [setRelA]) ?_ (fun c hc => out _ (H.scOut (H.scCoreFoot hc).1 (H.scCoreFoot hc).2))
  · have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine out _ ⟨by unfold Aligned; rw [hv]; omega, fun y hy => ?_, fun c' hc' => ?_⟩
    · have := H.tcb_ks hy; rw [hv]; unfold ksSizeA at this; omega
    · have := nodeIn c' hc'; rw [hv]; omega
  · show σ.schedulerAction = _
    rw [nK _ hcur layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION])]
    exact H.sch.act
  · exact H.invRel rfl rfl ht h0 hta
  · refine ⟨H.run.1, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    rcases mem_relIns.1 hv with e | hv'
    · rw [e]
      obtain ⟨x, hk, -⟩ := H.sch.tcb t ht
      exact ⟨x, hk, hrunt x hk⟩
    · exact H.run.2 _ (by rw [H.rest.rel]; exact List.mem_map_of_mem hv')

/-- **`postpone` refines `postpone`** (x86 `postpone_refines`; module docstring). -/
theorem postponeTime_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {sc t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (htw : L.mem s (scTcbA sc) = t) (hts : L.mem s (scA t) = sc)
    (hsc0 : sc ≠ 0#u64) (hcpu : L.mem s (scCoreA sc) = L.cpu s)
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta : (L.rmax s sc).val ≠ 0) (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) :
    sched.postpone st s sc ⦃ s' => ∃ σ' R', Fl4SpecA64.postpone (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.schedulerAction = σ.schedulerAction ∧ σ'.curTime = σ.curTime ∧
      σ'.readyQueues = σ.readyQueues ∧ specPtr t ∈ σ'.releaseQueue ∧
      (∀ u, u ∈ σ.releaseQueue → u ∈ σ'.releaseQueue) ∧ (∀ y ∈ Z.T, L.mem s' (stA y) = L.mem s (stA y)) ∧
      WritesIn st s s' (fun b => L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
      SchedSRA st { Z with R := R' } m κ s' σ' ∧ σ'.machineState = σ.machineState ∧ σ'.consumedTime = σ.consumedTime ∧
      σ'.idleThread = σ.idleThread ⦄ := by
  have ht0 : t ≠ 0#u64 := fun e => (H.core.tcbs t ht).ne0 (by rw [e]; rfl)
  obtain ⟨xt, hkt, hd0, -, -⟩ := H.rest.prio t ht
  obtain ⟨xs, ns, hks, hxs⟩ := H.scr.sc sc hsc
  have h0 : L.mem s (scA t) ≠ 0#u64 := by rw [hts]; exact hsc0
  have hta' : (L.rmax s (L.mem s (scA t))).val ≠ 0 := by rw [hts]; exact hta
  unfold sched.postpone
  refine WP.spec_bind (obj.Sc.tcb.spec s sc) ?_
  rintro i rfl
  rw [htw]
  refine WP.spec_bind (sched.dequeue.noop s t hq0) ?_
  rintro s1 e1
  rw [e1]
  refine WP.spec_bind (release_enqueue_refinesA H.toSchedSRN ht hon h0 hq0 hr0 hta') ?_
  rintro s2 ⟨b, he, hcore2, hw2, -⟩
  have hW : ∀ w ∈ t :: Z.R (L.cpu s), w ∈ Z.T := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact (H.relAct w hw).1
  have hN := H.core.nodes _ H.sch.cpuCs
  obtain ⟨hstq, -, out⟩ := ext_qfoot H.core.tcbs hW hN hN ht H.sch.cpuCs H.sch.cpuCs (hw2.mono fun _ h => h.toQFoot)
  have hcA := H.scCoreFoot hsc
  have hcpu2 : L.mem s2 (scCoreA sc) = L.cpu s := by rw [out _ (H.scOut hcA.1 hcA.2)]; exact hcpu
  refine WP.spec_bind (obj.Sc.cpu.spec s2 sc) ?_
  rintro cpu rfl
  rw [hcpu2]
  refine WP.spec_mono (sched.set_reprogram_on.spec s2 (L.cpu s)) ?_
  rintro s3 rfl
  have N2 := H.toSchedSRN.relEnq ht h0 hta' hrunt b hcore2 hw2
  have hst3 : ∀ y ∈ Z.T, L.mem (L.wr s2 (L.nodeAt s2 (L.cpu s) layout.node.REPROGRAM) 1#u64) (stA y) =
      L.mem s (stA y) := by
    have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
    have hA2 := N2.reprA.1
    rw [hw2.2.1] at hA2
    obtain ⟨-, -, tK⟩ := N2.keepW (writesIn_wr hA2) (o0 := layout.node.REPROGRAM) (by rw [hr56]; omega)
      (fun b hb => Or.inr (by rw [hb, hw2.2.1]))
    intro y hy
    rw [stA_eq, tK y hy 3328#u64 (by simp) (by simp), ← stA_eq]
    exact (hstq y hy).1
  have hA3 : Aligned (L.nodeAt s2 (L.cpu s) layout.node.REPROGRAM) := by
    have h := N2.reprA.1; rw [hw2.2.1] at h; exact h
  have hw3 : WritesIn st s (L.wr s2 (L.nodeAt s2 (L.cpu s) layout.node.REPROGRAM) 1#u64)
      (fun b => L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
    (hw2.trans (writesIn_wr hA3)).mono fun b hb => hb.imp id (fun e => by rw [e, nodeAt_of_ksb hw2.1])
  have N3 := N2.set_repr
  rw [hw2.2.1] at N3
  set q := (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))).map specPtr with hq
  have htq : specPtr t ∈ q := List.mem_map_of_mem (mem_relIns.2 (Or.inl rfl))
  have hsub : ∀ u, u ∈ σ.releaseQueue → u ∈ q := fun u hu => by
    rw [H.rest.rel] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact List.mem_map_of_mem (mem_relIns.2 (Or.inr hv))
  refine ⟨{ setRelA σ q b with reprogramTimer := true },
    Function.update Z.R (L.cpu s) (relIns (L.rtime s) (L.rtime s t) t (Z.R (L.cpu s))), ?_, rfl, rfl, rfl, rfl,
    htq, hsub, hst3, hw3, ?_, rfl, rfl, rfl⟩
  · have hdq : Fl4SpecA64.tcbSchedDequeue (specPtr t) (σ.readyQueues 0 xt.tcbPriority) =
        σ.readyQueues 0 xt.tcbPriority := by
      unfold Fl4SpecA64.tcbSchedDequeue
      exact List.filter_eq_self.2 (fun a ha => by
        simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hnqs 0 _ ha)
    have hg : Fl4SpecA64.getScObjRef (Z := Unit) Fl4SpecA64.SchedContext.scTcb (scNameA m sc) σ =
        ({(xs.scTcb, σ)}, False) := by
      unfold Fl4SpecA64.getScObjRef; rw [nd_bind_oneSc (getSchedContext_eqA hks)]; rfl
    unfold Fl4SpecA64.postpone
    rw [nd_bind_oneSc hg, hxs.tcb, ← scTcbA_eqSc, htw, optRefS_ne ht0,
      nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := Fl4SpecA64.State Unit) (some (specPtr t)) σ =
        ({(specPtr t, σ)}, False) from rfl),
      nd_bind_oneSc (tcbSchedAction_eqA hkt hd0 _), hdq, setRqA_self, nd_bind_oneSc he]
    rfl
  · refine SchedSRB.toA ⟨N3, fun u x hu hx hc => ?_⟩ (fun _ _ _ _ _ _ _ _ hn => absurd htq hn)
    intro x' scp y k h1 h2 h3 h4 h5
    exact H.rdEx u x hu hx hc x' scp y k h1 h2 h3 h4 (fun hm => h5 (hsub u hm))

/-- Postpone with the scheduler and release-queue postconditions. -/
theorem postpone_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    {sc t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hon : L.mem s (affA t) = L.cpu s) (htw : L.mem s (scTcbA sc) = t) (hts : L.mem s (scA t) = sc)
    (hsc0 : sc ≠ 0#u64) (hcpu : L.mem s (scCoreA sc) = L.cpu s)
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (hr0 : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta : (L.rmax s sc).val ≠ 0) (hnqs : ∀ d p, specPtr t ∉ σ.readyQueues d p)
    (hrunt : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) :
    sched.postpone st s sc ⦃ s' => ∃ σ' R', Fl4SpecA64.postpone (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      σ'.kheap = σ.kheap ∧ σ'.schedulerAction = σ.schedulerAction ∧ σ'.curTime = σ.curTime ∧
      σ'.readyQueues = σ.readyQueues ∧ specPtr t ∈ σ'.releaseQueue ∧
      (∀ u, u ∈ σ.releaseQueue → u ∈ σ'.releaseQueue) ∧ (∀ y ∈ Z.T, L.mem s' (stA y) = L.mem s (stA y)) ∧
      WritesIn st s s' (fun b => L.QFootN s (t :: Z.R (L.cpu s)) (L.cpu s) RelOffs t b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) ∧
      SchedSRA st { Z with R := R' } m κ s' σ' ⦄ := by
  refine WP.spec_mono (postponeTime_refinesA H hsc ht hon htw hts hsc0 hcpu hq0 hr0 hta hnqs hrunt) ?_
  rintro s' ⟨σ', R', e, hk, ha, ht', hq, hr, hsub, hs, w, hS, _, _, _⟩
  exact ⟨σ', R', e, hk, ha, ht', hq, hr, hsub, hs, w, hS⟩


end

end

end Fl4ProofsA64.P3.Sched
