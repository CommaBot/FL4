/-
P3 (aarch64, A64-P3-MCS gen 3): **`enqueue` refines `tcb_sched_action tcb_sched_enqueue`** over `SchedSRA`, on the
current core and on another (x86 `P3/SchedQueue`'s `tcbSchedAction_eq` / `SchedRel.qstep` / `enqueue_refines`,
ported to every core).

* **`tcbSchedAction_eqA`** (x86 `tcbSchedAction_eq`) and `setRqA` (x86 `setRq`): the spec's `tcb_sched_action f t` of
  a TCB of domain 0 sets its ready queue `(0, prio)` to `f t q`.
* **`SchedSRA.qfoot`** (x86 `SchedRel.qstep`'s frame): an FL4 step writing inside a queue footprint `QFoot` (one
  core's queue words, the `Sched` links of `W`, `t`'s `IN_QUEUES`, the current core's IPI words) with the spec heap,
  scalars, action and release queue kept keeps `SchedSRA` with the new lists, given the new `SchedCoreA` and the
  spec's ready queues of the current core.
* **`enqueue_refines_localA`** (x86 `enqueue_refines`): for `t` on the current core (`aff t = cpu`), FL4's `enqueue t`
  has the spec's single outcome of `tcb_sched_action tcb_sched_enqueue t`, and `SchedSRA` holds after with the lists
  `enqQA`.
* **`enqueue_remoteA`** (new): for `t` on another core, FL4 enqueues `t` on that core's queue (`Z.Q (aff t)`, a list
  outside the current core's view) and `SchedSRA` holds with the spec state unchanged: the view of the current core
  does not see another core's ready queues (`SchedRestA.rq` reads `Z.Q (L.cpu s)` only).

Hypotheses in the x86 style: `ht` (`t ∈ Z.T`), `hr` (seL4's precondition: queued or not released), `hrun` (the
thread is runnable: l4v `valid_ready_qs`, which `RunQA` keeps), `hon` / `hoff` (the core case). No named premise.
-/
import Fl4ProofsA64.P3.ScStableA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec's `tcb_sched_action` -/

section Spec
open Fl4SpecA64

/-- The spec's state with ready queue `(0, p)` set to `q` (l4v `set_tcb_queue`; x86 `setRq`). -/
def setRqA (σ : State Unit) (p : Priority) (q : List ObjRef) : State Unit :=
  { σ with readyQueues := fun d' p' => if d' = 0 ∧ p' = p then q else σ.readyQueues d' p' }

/-- `tcb_sched_action` of a TCB of domain 0 (x86 `tcbSchedAction_eq`). -/
theorem tcbSchedAction_eqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hd : x.tcbDomain = 0) (f : ObjRef → List ObjRef → List ObjRef) :
    tcbSchedAction (Z := Unit) f t σ =
      ({((), setRqA σ x.tcbPriority (f t (σ.readyQueues 0 x.tcbPriority)))}, False) := by
  unfold tcbSchedAction
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), nd_bind_oneSc (threadGet_eqSc _ hk)]
  unfold getTcbQueue
  rw [nd_bind_oneSc (nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.readyQueues) σ =
    ({(σ.readyQueues, σ)}, False) from rfl) _), nd_pure_bindSc]
  simp only [hd]
  rfl

theorem ofNat_prio_eqA {p : U64} {x : Tcb} (h : p.val = x.tcbPriority.toNat) :
    BitVec.ofNat 8 p.val = x.tcbPriority := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, h]
  exact Nat.mod_eq_of_lt x.tcbPriority.isLt

theorem ofNat_prio_injA {p q : U64} (hp : p.val < 256) (hq : q.val < 256)
    (h : BitVec.ofNat 8 p.val = BitVec.ofNat 8 q.val) : p = q := by
  apply UScalar.eq_of_val_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- `set_tcb_queue` of the queue it holds changes nothing. -/
theorem setRqA_self (σ : State Unit) (p : Priority) : setRqA σ p (σ.readyQueues 0 p) = σ := by
  unfold setRqA
  have : (fun d' p' => if d' = 0 ∧ p' = p then σ.readyQueues 0 p else σ.readyQueues d' p') = σ.readyQueues := by
    funext d' p'
    by_cases e : d' = 0 ∧ p' = p
    · rw [if_pos e, e.1, e.2]
    · rw [if_neg e]
  rw [this]

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## Writes inside a queue footprint -/

/-- **`SchedSRA` after a step writing inside a queue footprint** (module docstring; x86 `SchedRel.qstep`'s frame). -/
theorem SchedSRN.qfoot {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {W : List U64} {c t : U64} (hW : ∀ w ∈ W, w ∈ Z.T) (hc : c ∈ Z.Cs) (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (L.QFoot s W c (136 ≤ ·) t)) {Q' : U64 → U64 → List U64}
    (hk : σ'.kheap = σ.kheap) (hfix : SFixA σ σ') (hact : σ'.schedulerAction = σ.schedulerAction)
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ') :
    SchedSRN st { Z with Q := Q' } m κ s' σ' := by
  have hT := H.core.tcbs
  have hcur := H.sch.cpuCs
  have hN := H.core.nodes c hc
  have hN' := H.core.nodes _ hcur
  obtain ⟨-, -, out⟩ := ext_qfoot hT hW hN hN' ht hc hcur hw
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hcl : ∀ c ∈ Z.Cs, c.val < 128 := fun c hc => by have := (hcs c).1 hc; omega
  have hf := H.ksFit
  have hkb := H.ksb_al
  have nodeIn : ∀ c' ∈ Z.Cs, (L.ksb s).val + 223488 ≤ L.nodeBase s c' ∧
      L.nodeBase s c' + 4288 ≤ (L.ksb s).val + ksSizeA := fun c' hc' => by
    have := hcl c' hc'; unfold LawfulStore.nodeBase ksSizeA; omega
  have nK : ∀ c' ∈ Z.Cs, ∀ o : U64, o.val < 120 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s c' o) = L.mem s (L.nodeAt s c' o) := by
    intro c' hc' o ho h8
    have := node_qfoot hT hW hN hN' ht hw (H.core.nodes c' hc') (o := o) (by omega) h8
      (fun _ => show ¬ 136 ≤ o.val by omega) (fun _ => by omega)
    rwa [nodeAt_of_ksb hw.1] at this
  have tK : ∀ y ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64) →
      L.mem s' (wa y K) = L.mem s (wa y K) := by
    intro y hy K hK
    have hK' : K.val = 3520 ∨ K.val = 3448 ∨ K.val = 3432 ∨ K.val = 3464 := by
      rcases hK with rfl | rfl | rfl | rfl <;> simp
    exact field_qfoot hT hW hN hN' ht hw hy (by omega) (by omega) (by omega) (fun _ => by omega)
  refine H.rebuildQueues hw.1 hw.2.1 (fun c' hc' o h1 h2 _ => nK c' hc' o h1 h2) (fun K hK => ?_) tK
    (fun a ha hfa => out a ⟨ha, fun y hy => ?_, fun c' hc' => ?_⟩)
    (fun c' _ => by rw [hk]) (SchedSRA.tcb_keep hk) hfix ?_
    (fun u hu => H.actOn u (by rw [← hact]; exact hu))
    (ScInvA.of_kheap H.inv hk hrel) hcore hrq hrqd hrel hrun
  · have hK' : K.val = 8 ∨ K.val = 16 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa (L.ksb s) K).val = (L.ksb s).val + K.val := by rw [wa_valm]; unfold ksSizeA at hf; omega
    refine out _ ⟨by unfold Aligned; rw [hv]; omega, fun y hy => ?_, fun c' hc' => ?_⟩
    · have := H.tcb_ks hy; rw [hv]; unfold ksSizeA at this; omega
    · have := nodeIn c' hc'; rw [hv]; omega
  · have := H.scp.th_out hfa ((H.thT y).2 hy); simpa [ObjKindA.size] using this
  · have := H.scp.ks_out hfa; have := nodeIn c' hc'; omega
  · rw [hact, nK _ hcur layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION])]
    exact H.sch.act

theorem SchedSRA.qfoot {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) {W : List U64} {c t : U64} (hW : ∀ w ∈ W, w ∈ Z.T) (hc : c ∈ Z.Cs) (ht : t ∈ Z.T)
    (hw : WritesIn st s s' (L.QFoot s W c (136 ≤ ·) t)) {Q' : U64 → U64 → List U64}
    (hk : σ'.kheap = σ.kheap) (hfix : SFixA σ σ') (hact : σ'.schedulerAction = σ.schedulerAction)
    (hcore : SchedCoreA st Z.T Z.Cs s' Q' Z.R)
    (hrq : ∀ p : U64, p.val < 256 → σ'.readyQueues 0 (BitVec.ofNat 8 p.val) = (Q' (L.cpu s) p).map specPtr)
    (hrqd : ∀ d p, d ≠ 0 → σ'.readyQueues d p = [])
    (hrel : σ'.releaseQueue = σ.releaseQueue) (hrun : RunQA σ') :
    SchedSRA st { Z with Q := Q' } m κ s' σ' :=
  ⟨H.toSchedSRN.qfoot hW hc ht hw hk hfix hact hcore hrq hrqd hrel hrun,
    RdA.of_eq H.rd hk hfix.curTime hrel⟩

/-! ## `enqueue` -/

/-- **`enqueue` on the current core refines `tcb_sched_action tcb_sched_enqueue`** (x86 `enqueue_refines`). -/
theorem enqueue_refines_localA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T) (hon : L.mem s (affA t) = L.cpu s)
    (hr : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 → (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hrun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) :
    sched.enqueue st s t ⦃ s' => ∃ σ', Fl4SpecA64.tcbSchedAction (Z := Unit) Fl4SpecA64.tcbSchedEnqueue (specPtr t) σ =
      ({((), σ')}, False) ∧ σ'.kheap = σ.kheap ∧ σ'.releaseQueue = σ.releaseQueue ∧
      σ'.schedulerAction = σ.schedulerAction ∧
      WritesIn st s s' (L.QFootN s (t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) (136 ≤ ·) t) ∧
      SchedSRA st { Z with Q := enqQA st s t Z.Q } m κ s' σ' ⦄ := by
  have hc := H.core.aff t ht
  have hp := H.core.prio t ht
  obtain ⟨x, hk, hd, -, hpr⟩ := H.rest.prio t ht
  have hW : ∀ w ∈ t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ Z.T := by
    intro w hw'; rcases List.mem_cons.1 hw' with rfl | hw'
    · exact ht
    · exact H.core.memT hc hp hw'
  refine WP.spec_mono (sched.enqueue.coreA s t H.core H.sch.cpuCs ht hr) ?_
  rintro s' ⟨hcore, hwS, -⟩
  have hw := hwS.mono fun _ h => h.toQFoot
  have hspec := tcbSchedAction_eqA hk hd Fl4SpecA64.tcbSchedEnqueue
  have hpe := ofNat_prio_eqA hpr
  have hq0 := H.rest.rq _ hp
  rw [hpe] at hq0
  refine ⟨_, hspec, rfl, rfl, rfl, hwS.qfootN_of hon, ?_⟩
  by_cases hqd : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64
  · have htq := (H.core.queued t ht).1 hqd
    have e : Fl4SpecA64.tcbSchedEnqueue (specPtr t) (σ.readyQueues 0 x.tcbPriority) = σ.readyQueues 0 x.tcbPriority := by
      unfold Fl4SpecA64.tcbSchedEnqueue
      rw [if_neg (by rw [not_not, hq0, ← hon, mem_map_specPtrSc]; exact htq)]
    rw [e, setRqA_self]
    have eQ : enqQA st s t Z.Q = Z.Q := by unfold enqQA; rw [if_pos hqd]
    rw [eQ] at hcore ⊢
    exact H.qfoot hW hc ht hw rfl (SFixA.refl σ) rfl hcore H.rest.rq H.rest.rqDom rfl H.run
  · have hq0' : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 := not_not.1 hqd
    have htq := H.core.notQ ht hq0' hc hp
    have e : Fl4SpecA64.tcbSchedEnqueue (specPtr t) (σ.readyQueues 0 x.tcbPriority) =
        specPtr t :: σ.readyQueues 0 x.tcbPriority := by
      unfold Fl4SpecA64.tcbSchedEnqueue
      rw [if_pos (by rw [hq0, ← hon, mem_map_specPtrSc]; exact htq)]
    rw [e]
    have eQ : enqQA st s t Z.Q = Function.update Z.Q (L.mem s (affA t)) (Function.update (Z.Q (L.mem s (affA t)))
        (L.mem s (prioA t)) (t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t)))) := by
      unfold enqQA; rw [if_neg hqd]
    rw [eQ] at hcore ⊢
    refine H.qfoot hW hc ht hw rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hcore (fun p hp' => ?_)
      (fun d p hd' => ?_) rfl ⟨fun d p y hy => ?_, H.run.2⟩
    · show (if (0 : Fl4SpecA64.Domain) = 0 ∧ BitVec.ofNat 8 p.val = x.tcbPriority then _ else _) = _
      rw [hon, Function.update_self]
      by_cases ep : p = L.mem s (prioA t)
      · subst ep
        rw [if_pos ⟨rfl, hpe⟩, Function.update_self, List.map_cons, hq0]
      · rw [if_neg (fun h => ep (ofNat_prio_injA hp' hp (h.2.trans hpe.symm))), Function.update_of_ne ep]
        exact H.rest.rq p hp'
    · show (if d = 0 ∧ p = x.tcbPriority then _ else _) = _
      rw [if_neg (fun h => hd' h.1)]; exact H.rest.rqDom d p hd'
    · change y ∈ (if d = 0 ∧ p = x.tcbPriority then _ else _) at hy
      split_ifs at hy with hdp
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, hk, hrun x hk⟩
        · exact H.run.1 0 x.tcbPriority y hy
      · exact H.run.1 d p y hy

/-- **`enqueue` on another core** (module docstring): FL4 enqueues on that core's queue; the current core's view is
unchanged. -/
theorem enqueue_remoteA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (t : U64) (ht : t ∈ Z.T) (hoff : L.mem s (affA t) ≠ L.cpu s)
    (hr : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64 → (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) :
    sched.enqueue st s t ⦃ s' =>
      WritesIn st s s' (L.QFootS s (t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t))) (L.mem s (affA t)) (136 ≤ ·) t) ∧
      SchedSRA st { Z with Q := enqQA st s t Z.Q } m κ s' σ ⦄ := by
  have hc := H.core.aff t ht
  have hp := H.core.prio t ht
  have hW : ∀ w ∈ t :: Z.Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ Z.T := by
    intro w hw'; rcases List.mem_cons.1 hw' with rfl | hw'
    · exact ht
    · exact H.core.memT hc hp hw'
  refine WP.spec_mono (sched.enqueue.coreA s t H.core H.sch.cpuCs ht hr) ?_
  rintro s' ⟨hcore, hwS, -⟩
  have hw := hwS.mono fun _ h => h.toQFoot
  have eQ : ∀ p, enqQA st s t Z.Q (L.cpu s) p = Z.Q (L.cpu s) p := fun p => by
    unfold enqQA; split_ifs
    · rfl
    · rw [Function.update_of_ne (Ne.symm hoff)]
  exact ⟨hwS, H.qfoot hW hc ht hw rfl (SFixA.refl σ) rfl hcore (fun p hp' => by rw [eQ]; exact H.rest.rq p hp')
    H.rest.rqDom rfl H.run⟩

end

end

end Fl4ProofsA64.P3.Sched
