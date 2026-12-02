/-
P1 (aarch64, gen 148): **TCB SetPriority to `ArmQIAt ∧ TabKeep ∧ OSKeep`** (Architect ruling of gen 148, item 1:
`set_priority` as a MdbDfM `DM` step; `hmcp` / `hcs` as hypotheses of the top, discharged at the entry layer from
QueueDecTcb's [P] `TcbPlace.mcp` / `TcbPlace.curSc`, no new case fact).

crates/fl4-core/src/tcb.rs `decode_set_priority` with `prio = true` (the `TCBSetPriority` label): extra slot 0 (the
authority thread), the argument, `thread_arg`, `check_prio` (`prio ≤ MCP(auth)`), the caller's restart, then
`thread_control_sched` with `SCHED_UPDATE_PRIO` only: `sched.set_priority` (sched.rs: dequeue / `PRIO` write /
enqueue / `reschedule_required` for a runnable target, `PRIO` write and `reorder_ep` / `reorder_ntfn` for a blocked
one). No deletion, no SC change.

* **`SpK T Cs s s'`** (record): what `set_priority` keeps — the state block's base, every TCB field off `PRIO` (3448),
  the two link pairs (3480..3504) and `IN_QUEUES` (3592), and every core's `DEBUG_TCBS` head. `refl` / `trans`; the
  atomic steps `SpK.ofQ` (QueueInv's queue footprint `QFoot`), `SpK.wrPrio`, `SpK.ofEp` (QueueCallers' `EpFoot`,
  QueueCancel's `epfoot_keep` / `epfoot_nodes`), `sched.reschedule_required.spk` (no TCB as the switch candidate:
  only the action word is written).
* **`sched.set_priority.spk`** (QueueTcbInv's `set_priority.kw` split, its `dpe_kw` / `running_kw` / `blocked_kw`
  restated as `dpe_spk` / `running_spk` / `blocked_spk` over `SpK`; the switch candidate tracked by `qfoot_act` /
  `act_wr_field`).
* **`sched.set_priority.dmK`**: `set_priority t` is a `DM t` step with `BlkOK` at its end — the footprint by
  QueueTcbInv's `set_priority.blk` and MdbSigL's `K8.Foot.ofQ` (TCB slots, `IPC_BUFFER`, the VCPU links kept by
  `SpK`), the liveness frame `LvF … LvX.none` (TCB liveness words by `SpK`, SC / notification / reply ones in `Sg` by
  `PFr.sig`, the idle thread by `PFr.idle`), the endpoint states by MdbLiveN's `epS_mono` (blocked threads keep
  `STATE` and `BLOCK_OBJ`), then MdbSigL's `DMD.ofNoneE` with the `K8.Foot` footprint (`DM.ofNoneE` here).
* **`tcb.decode_set_priority.prioDM`**, **`tcb.decode.prioDM`** (label 10 of `tcb.decode`'s chain: `iterate 9`),
  posting MdbDfM's `DmPost`; **`syscall.decode_invocation.prio_armQIKAt`** (MdbArmDm's `ArmQIAt.ofDMK`) and its
  `ArmQI` form **`prio_armQIK`**.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `prio_armQIKAt` also posts `ArmVsK` (last conjunct, from
`ArmQIAt.ofDMK`).

Named premises: none. Hypotheses read (ruled gen 148, discharged at the entry layer from QueueDecTcb's **[P]**
`TcbPlace`): **`hmcp`** (every TCB's `MCP` below 256 at the decode state, `TcbPlace.mcp`) and **`hcs`** (the current
thread's `SC` word nonzero, `TcbPlace.curSc`). Also read, as MdbArmDm's tops: `hks : HeapKsOff H (L.ksb s)`,
`ScApart H.scs H.scBits OS`; `hvr` is the entry record's `DelIn.del.vr`.
-/
import Fl4ProofsA64.P1.MdbArmQZ2
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-! ## What `set_priority` keeps -/

/-- **What `set_priority` keeps** (module docstring). -/
structure SpK (st : machine.Store S) [L : LawfulStore st] (T Cs : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  fld : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3448 → K.val ≠ 3480 → K.val ≠ 3488 →
    K.val ≠ 3496 → K.val ≠ 3504 → K.val ≠ 3592 →
    L.mem s' (core.num.U64.wrapping_add y K) = L.mem s (core.num.U64.wrapping_add y K)
  hd : ∀ c ∈ Cs, L.mem s' (L.nodeAt s c layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)

theorem SpK.refl (s : S) : SpK st T Cs s s := ⟨rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem SpK.trans {s1 s2 s3 : S} (h1 : SpK st T Cs s1 s2) (h2 : SpK st T Cs s2 s3) : SpK st T Cs s1 s3 :=
  ⟨h2.ksb.trans h1.ksb, fun y hy K a b c d e f g i =>
    (h2.fld y hy K a b c d e f g i).trans (h1.fld y hy K a b c d e f g i),
    fun c hc => by
      have := h2.hd c hc
      rw [nodeAt_of_ksb h1.ksb] at this
      exact this.trans (h1.hd c hc)⟩

/-- A queue operation's footprint (`QFoot`, ready-queue words from offset 136) keeps `SpK`. -/
theorem SpK.ofQ {s s' : S} {W : List U64} {c t : U64} (hT : TcbPlaced T) (hW : ∀ w ∈ W, w ∈ T)
    (hN : NodePlaced st T s c) (hN' : NodePlaced st T s (L.cpu s)) (ht : t ∈ T)
    (hNs : ∀ c ∈ Cs, NodePlaced st T s c) (hw : WritesIn st s s' (L.QFoot s W c (136 ≤ ·) t)) :
    SpK st T Cs s s' := by
  refine ⟨hw.1, fun y hy K hK hK8 _ h1 h2 h3 h4 hq =>
    field_qfoot hT hW hN hN' ht hw hy hK hK8 ⟨h1, h2, h3, h4⟩ (fun _ => hq), fun c' hc => ?_⟩
  have := node_qfoot hT hW hN hN' ht hw (hNs c' hc) (o := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega)
    (by rw [debug_val]) (fun _ => by simp only [debug_val]; omega) (fun _ => by rw [debug_val]; omega)
  rwa [nodeAt_of_ksb hw.1] at this

/-- The `PRIO` write keeps `SpK`. -/
theorem SpK.wrPrio {s : S} {t v : U64} (hT : TcbPlaced T) (hNs : ∀ c ∈ Cs, NodePlaced st T s c) (ht : t ∈ T) :
    SpK st T Cs s (L.wr s (prioA t) v) := by
  have ha : Aligned (prioA t) := field_aligned (K := 3448#u64) (hT t ht) (by simp) (by simp)
  refine ⟨L.ksb_wr _ _ _, fun y hy K hK hK8 hp _ _ _ _ _ => ?_, fun c hc => ?_⟩
  · exact L.mem_wr_ne ha (field_aligned (hT y hy) hK hK8)
      (fun e => field_ne (K1 := 3448#u64) (hT t ht) (hT y hy) (by simp) hK (fun _ h => hp (by simp at h; omega))
        (UScalar.eq_of_val_eq e))
  · have ho : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
    exact L.mem_wr_ne ha (nodeAt_aligned (hNs c hc) ho (by rw [debug_val]))
      (fun e => node_ne_field (K := 3448#u64) (hNs c hc) ho ht (hT t ht) (by simp) (UScalar.eq_of_val_eq e).symm)

/-- An `EpFoot` write (the reordering of a blocked thread) keeps `SpK`. -/
theorem SpK.ofEp {X : Set U64} {s s' : S} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {E : Set U64} {EQ : U64 → List U64} {e : U64} {W : List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hEW : EpsWit st T Cs Ω H X s E EQ) (he : e ∈ E)
    (hWT : ∀ w ∈ W, w ∈ T) (hw : WritesIn st s s' (EpFoot W e)) : SpK st T Cs s s' :=
  ⟨hw.1, fun y hy K hK hK8 _ _ _ h3 h4 _ => (epfoot_keep h hEW he hWT hw).1 y hy K hK hK8 h3 h4,
    fun c hc => epfoot_nodes h hEW he hWT hw c hc _ (by rw [debug_val]; omega) (by rw [debug_val])⟩

/-- **`reschedule_required` with no TCB as the switch candidate** writes the action word only. -/
theorem sched.reschedule_required.spk {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (s : S)
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hna : ∀ y ∈ T, L.actionW s ≠ y) :
    sched.reschedule_required st s ⦃ s' => SpK st T Cs s s' ⦄ := by
  unfold sched.reschedule_required
  step with sched.action.spec as ⟨act, act_post⟩
  refine WP.spec_bind (Pₘ := fun s1 => s1 = s) ?_ ?_
  · split
    · split
      · rename_i h1 h2
        exfalso
        rcases h.action with e | e | e
        · rw [← act_post] at e; rw [e, resume_val] at h1; simp at h1
        · rw [← act_post] at e; rw [e, choose_val] at h2; simp at h2
        · exact hna _ e rfl
      · exact (WP.spec_ok _).2 rfl
    · exact (WP.spec_ok _).2 rfl
  · intro s1 e1
    rw [e1]
    refine WP.spec_mono (sched.set_action.spec s _) fun s2 e2 => ?_
    subst e2
    have hN := h.nodes _ h.cur
    have hoa : layout.node.SCHED_ACTION.val < 4288 := by rw [act_val]; omega
    have ha := nodeAt_aligned hN hoa (by rw [act_val])
    refine ⟨L.ksb_wr _ _ _, fun y hy K hK hK8 _ _ _ _ _ _ =>
      field_wr_node h h.cur hoa (by rw [act_val]) hy hK hK8, fun c hc => ?_⟩
    have ho : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
    exact L.mem_wr_ne ha (nodeAt_aligned (h.nodes c hc) ho (by rw [debug_val]))
      (node_ne_node hN (h.nodes c hc) hoa ho fun _ => by rw [act_val, debug_val]; omega)

section spk
variable {X : Set U64}

theorem dpe_spk (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hnr : ∀ c ∈ Cs, t ∉ R c) (hrun : Runnable (L.mem s (stA t))) (hna : ∀ y ∈ T, L.actionW s ≠ y) :
    (do
      let s1 ← sched.dequeue st s t
      let s2 ← obj.Tcb.set_prio st t s1 prio
      let s3 ← sched.enqueue st s2 t
      sched.reschedule_required st s3) ⦃ s' => SpK st T Cs s s' ⦄ := by
  have hc := h.aff t ht
  have hp := h.prio t ht
  have hR1 := h.ready _ hc
  refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s t Q R h ht)
    (sched.dequeue.foot s t _ h.tcbs ht hp (h.nodes _ hc) (h.nodes _ h.cur) (hR1.1.rel _ hp)
      (h.queued t ht).1)) ?_
  rintro s1 ⟨h1, hw1, -⟩
  have hW1 : ∀ w ∈ Q (L.mem s (affA t)) (L.mem s (prioA t)), w ∈ T := fun w hw => h.memT hc hp hw
  have k1 : SpK st T Cs s s1 := SpK.ofQ h.tcbs hW1 (h.nodes _ hc) (h.nodes _ h.cur) ht h.nodes hw1
  have a1 : L.actionW s1 = L.actionW s := qfoot_act h hW1 hc ht (by simp) hw1
  obtain ⟨hsb1, -, -⟩ := ext_qfoot h.tcbs hW1 (h.nodes _ hc) (h.nodes _ h.cur) ht hc h.cur hw1
  have hq1 : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := by
    by_contra hcn
    exact notQ_after_dequeue h ht _ (h1.aff t ht) _ (h1.prio t ht) ((h1.queued t ht).1 hcn)
  step with obj.Tcb.set_prio.spec as ⟨s2, s2_post⟩
  subst s2_post
  have k2 : SpK st T Cs s1 (L.wr s1 (prioA t) prio) := SpK.wrPrio h1.tcbs h1.nodes ht
  have a2 : L.actionW (L.wr s1 (prioA t) prio) = L.actionW s1 :=
    act_wr_field (K := 3448#u64) (h1.nodes _ h1.cur) ht (h1.tcbs t ht) rfl (by simp) (by simp)
  have h2 := inv_wr_prio h1 ht hq1 hv
  have hr2 : (L.mem (L.wr s1 (prioA t) prio) (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hcn
    exact hnr _ (h2.aff t ht) ((h2.released t ht).1 hcn)
  have hrun2 : Runnable (L.mem (L.wr s1 (prioA t) prio) (stA t)) := by
    rw [(prio_wr_eps (prio := prio) h1 ht).2, (hsb1 t ht).1]
    exact hrun
  have hc2 := h2.aff t ht
  have hp2 := h2.prio t ht
  refine WP.spec_bind (WP.spec_and (sched.enqueue.inv _ t _ R h2 ht (fun _ => hr2) (fun _ => hrun2))
    (sched.enqueue.foot _ t _ h2.tcbs ht hp2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) ((h2.ready _ hc2).1.rel _ hp2)
      (fun h0 => h2.notQ ht h0 hc2 hp2))) ?_
  rintro s3 ⟨h3, hw3, -⟩
  have k3 := SpK.ofQ (Cs := Cs) h2.tcbs (fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h2.memT hc2 hp2 hw) (h2.nodes _ hc2) (h2.nodes _ h2.cur) ht h2.nodes hw3
  have a3 : L.actionW s3 = L.actionW (L.wr s1 (prioA t) prio) := qfoot_act h2 (fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ht
    · exact h2.memT hc2 hp2 hw) hc2 ht (by simp) hw3
  exact WP.spec_mono (sched.reschedule_required.spk s3 h3 fun y hy e => hna y hy (by rw [← a1, ← a2, ← a3]; exact e))
    fun s' k4 => k1.trans (k2.trans (k3.trans k4))

theorem blocked_spk (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hq0 : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htX : t ∉ X) (hb : Blocked (L.mem s (stA t)))
    (reorder : S → U64 → obj.Tcb → Result S)
    (hfoot : ∀ (s : S) (ep : U64) (xs : List U64), TcbPlaced T → EpPlaced T ep →
      QueueRel (L.mem s) T .Ep (L.epQ s ep) xs → t ∈ xs → reorder s ep t ⦃ s' => WritesIn st s s' (EpFoot xs ep) ⦄) :
    (do
      let s1 ← obj.Tcb.set_prio st t s prio
      let i ← obj.Tcb.block_obj st t s1
      reorder s1 i t) ⦃ s' => SpK st T Cs s s' ⦄ := by
  step with obj.Tcb.set_prio.spec as ⟨s1, s1_post⟩
  subst s1_post
  have k1 : SpK st T Cs s (L.wr s (prioA t) prio) := SpK.wrPrio h.tcbs h.nodes ht
  have h1 := inv_wr_prio h ht hq0 hv
  obtain ⟨-, hstt⟩ := prio_wr_eps (prio := prio) h ht
  obtain ⟨E, EQ, hEW⟩ := h1.eps
  obtain ⟨heE, htm⟩ := hEW.2.2.2.2.1 t ht htX (by rw [hstt]; exact hb)
  obtain ⟨hE, -, hq⟩ := hEW.1 _ heE
  step with obj.Tcb.block_obj.spec as ⟨i, i_post⟩
  subst i_post
  exact WP.spec_mono (hfoot _ _ _ h1.tcbs hE hq htm) fun s2 hw => k1.trans (SpK.ofEp h1 hEW heE hq.mem hw)

theorem running_spk (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hrun : Runnable (L.mem s (stA t)))
    (hcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) →
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hna : ∀ y ∈ T, L.actionW s ≠ y) :
    (do
      let b ← sched.queued st s t
      if b = true then do
        let s1 ← sched.dequeue st s t
        let s2 ← obj.Tcb.set_prio st t s1 prio
        let s3 ← sched.enqueue st s2 t
        sched.reschedule_required st s3
      else do
        let t1 ← sched.cur_thread st s
        let b1 ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq t t1
        if b1 = true then do
          let s1 ← sched.dequeue st s t
          let s2 ← obj.Tcb.set_prio st t s1 prio
          let s3 ← sched.enqueue st s2 t
          sched.reschedule_required st s3
        else obj.Tcb.set_prio st t s prio) ⦃ s' => SpK st T Cs s s' ⦄ := by
  step with sched.queued.spec as ⟨b, b_post⟩
  split
  · have hq1 : (L.mem s (inqA t) &&& sched.Q_QUEUED) ≠ 0#u64 := by
      intro hc; have := ‹b = true›; rw [b_post] at this; exact of_decide_eq_true this hc
    have htq := (h.queued t ht).1 hq1
    exact dpe_spk s t prio Q R h ht hv (fun c hc => h.QR (h.aff t ht) (h.prio t ht) htq hc) hrun hna
  · step with sched.cur_thread.spec as ⟨t1, t1_post⟩
    step with tcb_eq.blk as ⟨b1, b1_post⟩
    split
    · have e : t = t1 := by simpa [b1_post] using ‹b1 = true›
      have hr0 := hcur (e.trans t1_post)
      exact dpe_spk s t prio Q R h ht hv (fun c hc => h.notR ht hr0 hc) hrun hna
    · step with obj.Tcb.set_prio.spec as ⟨s1, s1_post⟩
      subst s1_post
      exact SpK.wrPrio h.tcbs h.nodes ht

end spk

/-- **What `set_priority` keeps** (module docstring; QueueTcbInv's `set_priority.kw` split). -/
theorem sched.set_priority.spk (s : S) (t : obj.Tcb) (prio : U64) (Q : U64 → U64 → List U64)
    (R : U64 → List U64) (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (hv : prio.val < 256)
    (hcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) →
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hna : ∀ y ∈ T, L.actionW s ≠ y) :
    sched.set_priority st s t prio ⦃ s' => SpK st T Cs s s' ⦄ := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := ts_vals
  unfold sched.set_priority
  step with obj.Tcb.state.spec as ⟨sv, sv_post⟩
  subst sv_post
  split
  · exact running_spk s t prio Q R h ht hv (Or.inl ‹_›) hcur hna
  · split
    · exact running_spk s t prio Q R h ht hv (Or.inr (Or.inl ‹_›)) hcur hna
    · split
      · exact running_spk s t prio Q R h ht hv (Or.inr (Or.inr ‹_›)) hcur hna
      · have hnr : ¬ Runnable (L.mem s (stA t)) := by rintro (e | e | e) <;> contradiction
        have hq0 := notQ_of_not_runnable h ht hnr
        have fe := fun (s : S) ep xs hT hE hq hm => endpoint.reorder_ep.foot (st := st) (T := T) s ep t xs hT hE hq hm
        have fn := fun (s : S) ep xs hT hE hq hm =>
          notification.reorder_ntfn.foot (st := st) (T := T) s ep t xs hT hE hq hm
        split
        · exact blocked_spk s t prio Q R h ht hv hq0 (by simp) (Or.inr (Or.inl ‹_›)) _ fe
        · split
          · exact blocked_spk s t prio Q R h ht hv hq0 (by simp) (Or.inl ‹_›) _ fe
          · split
            · exact blocked_spk s t prio Q R h ht hv hq0 (by simp) (Or.inr (Or.inr ‹_›)) _ fn
            · step with obj.Tcb.set_prio.spec as ⟨s1, s1_post⟩
              subst s1_post
              exact SpK.wrPrio h.tcbs h.nodes ht

end

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **A step writing no liveness word, inside the `K8` footprint with endpoints, is a `DM p` step** (MdbSigL's
`DMD.ofNoneE` with the narrower footprint). -/
theorem DM.ofNoneE {p : U64} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (f : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s')
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') (M : EpM st H s s') : DM st H Cs p s s' :=
  have d : DMD st H Cs p s s' := DMD.ofNoneE h h0 Y VR (K8.Foot.d f) g M
  ⟨f, d.lv, d.idle, d.isc, d.vr, d.sym⟩

set_option maxHeartbeats 2000000 in
/-- **`set_priority t` is a `DM t` step with `BlkOK` at its end** (module docstring). -/
theorem sched.set_priority.dmK {s : S} (t prio : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (Y : SymL st H Cs s) (hv : prio.val < 256)
    (hcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) →
      (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hbcur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) → L.mem s (scA t) ≠ 0#u64)
    (hacur : t = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) → L.mem s (scA t) ∈ Ac)
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y) :
    sched.set_priority st s t prio ⦃ s' =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ DM st H Cs t s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, -⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.set_priority.blk s t prio h ht hv hcur hbcur hacur)
    (sched.set_priority.spk s t prio Q R q ht hv hcur hna)) ?_
  rintro s' ⟨⟨h', f, pf⟩, k⟩
  have f8 : K8.Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' :=
    K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 =>
      k.fld y hy K h1 h2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s' :=
    ⟨f.1, f.2.1, pf.idle, fun c hc => by rw [nodeAt_of_ksb f.1]; exact k.hd c hc,
      fun y hy K hK _ => k.fld y hy K hK.lt.1 hK.lt.2 (by unfold LvO at hK; omega) (by unfold LvO at hK; omega)
        (by unfold LvO at hK; omega) (by unfold LvO at hK; omega) (by unfold LvO at hK; omega)
        (by unfold LvO at hK; omega),
      fun c hc o hO _ => pf.sig _ (C.sgC c hc o hO), fun n hn o hO _ => pf.sig _ (C.sgN n hn o hO),
      fun r hr o hO _ => pf.sig _ (C.obj.rword hr hO.lt.1 hO.lt.2)⟩
  have M : EpM st H s s' := epS_mono h h' fun y hy _ =>
    ⟨pf.st y hy, k.fld y hy 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)⟩
  exact ⟨h', DM.ofNoneE h h0 Y VR f8 g M⟩

set_option hygiene false in
/-- An error leaf at the stalled state (`L1` the `DmPost` there). -/
local macro "pleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 L1
  | (simp only [error.invalid_cap, error.truncated, error.illegal, error.range, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 L1))

local macro "lbl_neP" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **SetPriority after the stall to `DmPost`** (module docstring). -/
theorem tcb.decode_set_priority.prioDM {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : obj.Slot}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {prio : Bool} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (hp : prio = true)
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) :
    tcb.decode_set_priority st ar s1 a1 t { length := len, buf, call, slot, extra } prio ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
  subst hp
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have L1 : DmPost st H Cs OS ia ie Ac s s1 := DmPost.mk'
    (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) h1.bxi.blk (DmW.ofDF d1)
  unfold tcb.decode_set_priority
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x | e
  swap
  · pleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm, hx0⟩ := hx x rfl
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun p _ => ?_
  refine WP.spec_bind (tcb.thread_arg.tcb (pos := 1#u64) D h1.node hxm hx0) ?_
  rintro r ⟨-, hT2⟩
  rcases r with auth | e
  swap
  · pleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hauth := hT2 auth rfl
  refine WP.spec_bind (tcb.check_prio.le s1 p auth) ?_
  rintro r ⟨-, hle⟩
  rcases r with u | e
  swap
  · pleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hv : p.val < 256 := lt_of_le_of_lt (hle rfl)
    (by rw [h1.fld auth hauth 3440#u64 (by simp) (by simp)]; exact hmcp auth hauth)
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.restartRK D P B Y h1 d1) (h1.restart D))
    fun s2 hh => ?_
  obtain ⟨⟨R, d2⟩, -, -, ec2, k⟩ := hh
  rw [if_pos trivial]
  unfold tcb.thread_control_sched
  simp only [lift, bind_ok, tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP,
    tcb.SCHED_UPDATE_SC]
  simp
  have cur : t = L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) → t = L.curW s := fun e => e.trans ec2
  have esc : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
    rw [k.scf hct, scA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have einq : L.mem s2 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
    rw [k.inqf hct, inqA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  refine WP.spec_bind (sched.set_priority.dmK t p R.blk ht B.ly.h0 R.sys.vr R.sym hv
    (fun e => by rw [cur e, einq]; exact D.cb.nr)
    (fun e => by rw [cur e, esc]; exact hcs)
    (fun e => by rw [cur e, esc]; exact D.cb.ac hcs) R.na) fun s3 ⟨h3, d3⟩ => ?_
  exact (WP.spec_ok _).2 (DmPost.mk' (SysL.dfM R.pl R.blk.bxi hSA (R.namedT hcap ht) R.sys d3)
    h3 (DmW.trans (DmW.ofDF d2) (DmW.ofDM d3)))

set_option maxHeartbeats 2000000 in
/-- **TCB SetPriority to `DmPost`** (module docstring). -/
theorem tcb.decode.prioDM (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (hl : lbl = fl4_abi.label.TCBSetPriority) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      DmPost st H Cs OS ia ie Ac s r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 9
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neP
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_set_priority.prioDM D P B Y hSA hcap h1 d1 (by rw [hl]; simp) hmcp hcs

/-- **The Thread arm at SetPriority to `ArmQIAt ∧ TabKeep ∧ OSKeep`** (module docstring; MdbArmDm's
`ArmQIAt.ofDMK`). -/
theorem syscall.decode_invocation.prio_armQIKAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPriority) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ∧ ArmVsK st H OS Vc s s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    exact (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeep st s s ∧ OSKeep st OS s s ∧ ArmVsK st H OS Vc s s from
      ⟨ArmQIAt.refl B Y D.bxi.blk, TabKeep.refl s, OSKeep.rfl' s, ArmVsK.refl s⟩)
  · exact WP.spec_mono (tcb.decode.prioDM hA D P B Y hSA hcap hmcp hcs hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact ArmQIAt.ofDMK D P B hvr hks hSA d.w d.sys d.blk

/-- **`prio_armQIKAt` in `ArmQI` form** (`ArmQIAt.toQI`). -/
theorem syscall.decode_invocation.prio_armQIK (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt Vc' Ub Pt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (hks : HeapKsOff H (L.ksb s))
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBSetPriority) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.prio_armQIKAt hA D P B Y hvr hks hSA hcap hmcp hcs a hl len blk call
    don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2.1, h.2.2.1⟩)
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
