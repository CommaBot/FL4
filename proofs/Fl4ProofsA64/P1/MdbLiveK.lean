/-
P1 (aarch64, gen 86): **the deletion's finalisation collector and the Zombie loops on `SymL ∧ ValidReplies ∧
A64Layout`** (Architect ruling of 2026-11-28 20:48Z, item (c)), over MdbLiveF's exact-word frames `LvF` and the
finaliser tops of gens 78–85.

* **Cap-slot steps write no liveness word.** **`CwN`**: a cap-slot word (`W7.CapW`: a TCB low word or a word of
  `Ω \ Sg`) or a node word other than `DEBUG_TCBS` and `IDLE_THREAD`. **`LvF.ofCwN`**: a step whose aligned written
  words are `CwN` words is an `LvF` step with nothing written (TCB liveness words lie at offsets ≥ 224, SC /
  notification / reply liveness words in `Sg`, node words off the TCBs and `Ω`); the idle word and the debug heads
  kept. **`LvF.ofOm`** (ruling item 2): a `VsR` write set (`VrOK`: words of `Ω \ Sg`) is one. **`os_capw`**: an
  aligned `OS` slot word is a cap-slot word (MdbNH's `hw_os` argument).
* **`SVL`** (record): `SymL ∧ ValidReplies ∧ A64Layout`. **`SymL.lv0`** / **`SVL.cw`**: across a `CwN` step with a
  cap map (`UBm`), from a `BlkOK` state.
* **The collector** (ruling item 1): **`finalise_cap.svlL`** (leaf caps: the trivial kinds — no write —, Endpoint
  `fin_ep.live`, Notification `fin_ntfn.live`, Reply `fin_reply.live`; non-final: no write), **`finalise_cap.svlS`**
  (every `ZS` cap: CNode / Zombie — no write —, Thread `fin_tcb.liveV`, VCPU `fin_vcpu.live`, SC `fin_sc.live` with
  `hna` from `Cur0` and `hidle` from QueueScKeep's `scpl_of`, IrqHandler: `deleting_irq_handler`'s `delete_one` of the
  IRQ-node slot, **`cdt.delete_one.svl`**: the notification finaliser at the computed finality, then
  **`cdt.empty_slot.svl`**), **`finalise_cap.svl`** (every `ZQ` cap: the arch kinds through the deletion's `FinKT`
  class — its frame `WritesIn (VsR kb Pt)` is exported, so no shared signature widens — `LvF.ofOm` and QueueVsPool's
  `JV.vsr` for `OSKeep`). All at a `JV` state over the heap's sets (`Rp = H.replies`, `Nt = H.ntfns`).
* **The loop field** **`LoopME.svM`**: `SVL` added to any `LoopME` field whose invariant gives `MdbS` (as MdbCapI's
  `LoopMZ.ciM`): `fin` the collector, `setz` / `setd` **`obj.Slot.set_cap.svl`**, `swap`
  **`cdt.cap_swap_for_delete.svl`** (MdbVUZ's `ubF`), `pre` **`sched.preemption_point.svl`**, `emp`
  `cdt.empty_slot.svl`.
* **The six deletion tops on `SysZ ∧ SVL`**: record **`DelS`** (the tops' state-free premises, MdbSysZ's hypotheses
  in one record), **`DelS.field`** (MdbSysZ's `LoopMZ.frS2ZCF` with `SVL`), **`cdt.delete.zqIGTsysV`**,
  **`cdt.delete_deferred.zqGsysV`**, **`cdt.delete.zqETMsysV`**, **`threadQETMsysV`**, **`zqETRMsysV`**,
  **`threadQETRMsysV`** (MdbSysZ's `…sysZ` tops with `SVL` beside `SysZ`).

Not yet: `LiveNamed` (the fourth field of `SysL`) through the loops — the finaliser tops give `¬ LiveQ` of the
finalised object but no liveness-monotonicity of the other objects (handoff §90).

Named premises: none. Case facts: none new (the deletion's `JV` state facts, `IrqOK`, `IrqN`, `IrqStApart`, `FinKT`,
as the existing loop tops).
-/
import Fl4ProofsA64.P1.MdbLiveV
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## Cap-slot steps -/

/-- **The words a cap-slot step writes** (module docstring): a `W7.CapW` word, or a node word other than
`DEBUG_TCBS` (88) and `IDLE_THREAD` (8). -/
def CwN (st : machine.Store S) [L : LawfulStore st] (T Cs Ω Sg : Set U64) (kb b : U64) : Prop :=
  W7.CapW T Ω Sg b ∨
    ∃ c ∈ Cs, ∃ o : U64, o.val < 4288 ∧ o.val ≠ 88 ∧ o.val ≠ 8 ∧ ∃ s1 : S, L.ksb s1 = kb ∧ b = L.nodeAt s1 c o

/-- **A step writing only `CwN` words writes no liveness word** (module docstring). -/
theorem LvF.ofCwN {B : U64 → Prop} {s s' : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (w : WritesIn st s s' B)
    (hB : ∀ b, Aligned b → B b → CwN st T Cs Ω Sg (L.ksb s) b) : LvF st T Cs Rp Scs Nt LvX.none s s' := by
  have hT := C.tcb
  have keep : ∀ b, Aligned b → ¬ CwN st T Cs Ω Sg (L.ksb s) b → L.mem s' b = L.mem s b :=
    fun b ha hn => w.mem_eq ha fun hb => hn (hB b ha hb)
  have hS : ∀ b ∈ Sg, ¬ CwN st T Cs Ω Sg (L.ksb s) b := by
    intro b hb hv
    have ho := C.om b (C.sub b hb)
    rcases hv with (hl | ⟨-, hn⟩) | ⟨c, hc, o, oo, -, -, s1, e1, e⟩
    · exact tlow_ne_out hT ho hl
    · exact hn hb
    · rw [nodeAt_of_ksb e1] at e
      exact out_ne_node ho hc (C.nodes c hc) oo (by rw [e])
  have hN : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → (o.val = 88 ∨ o.val = 8) →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8 h88
    have hNc := C.nodes c hc
    refine keep _ (nodeAt_aligned hNc ho h8) fun hv => ?_
    rcases hv with (hl | ⟨hm, -⟩) | ⟨c', hc', o', oo, h1, h2, s1, e1, e⟩
    · exact tlow_ne_node hT hNc ho hl rfl
    · exact out_ne_node (C.om _ hm) hc hNc ho rfl
    · rw [nodeAt_of_ksb e1] at e
      exact node_ne_node hNc (C.nodes c' hc') ho oo (fun _ => by omega) (congrArg UScalar.val e)
  refine ⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK _ => ?_,
    fun c hc o hO _ => keep _ (C.al_c hc hO) (hS _ (C.sgC c hc o hO)),
    fun n hn o hO _ => keep _ (C.al_n hn hO) (hS _ (C.sgN n hn o hO)),
    fun r hr o hO _ => keep _ (C.al_r hr hO) (hS _ (C.obj.rword hr hO.lt.1 hO.lt.2))⟩
  · unfold LawfulStore.idleW
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact hN _ C.cur _ (by rw [idle8]; omega) (by rw [idle8]) (Or.inr idle8)
  · rw [nodeAt_of_ksb w.1]
    exact hN c hc _ (by rw [debug_val]; omega) (by rw [debug_val]) (Or.inl debug_val)
  · have hya := hT y hy
    have hK' := hK.lt
    have hK0 : 224 ≤ K.val := by unfold LvO at hK; omega
    refine keep _ (C.al_t hy hK) fun hv => ?_
    rcases hv with (hl | ⟨hm, -⟩) | ⟨c, hc, o, oo, -, -, s1, e1, e⟩
    · exact tlow_ne_field hT hy hK0 hK'.1 hl rfl
    · exact out_ne_field (C.om _ hm) hy hya hK'.1 rfl
    · rw [nodeAt_of_ksb e1] at e
      exact node_ne_field (C.nodes c hc) oo hy hya hK'.1 e.symm

/-- **A `VsR` write set writes no liveness word** (ruling item 2; `VrOK`: the words lie in `Ω \ Sg`). -/
theorem LvF.ofOm {kb : U64} {Pt : Set U64} {s s' : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
    (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (w : WritesIn st s s' (VsR kb Pt)) :
    LvF st T Cs Rp Scs Nt LvX.none s s' :=
  LvF.ofCwN C w fun b _ hb => Or.inl (Or.inr ⟨hR.om b hb, hR.sg b hb⟩)

/-- An aligned `OS` slot word (or a TCB low word) is a cap-slot word. -/
theorem os_capw (hO : OSOK T Ω Sg OS) {b : U64} (ha : Aligned b) (h : W7.CapW T {b | InOS OS b} ∅ b) :
    W7.CapW T Ω Sg b := by
  rcases h with hl | ⟨⟨y, hy, h1, h2⟩, -⟩
  · exact Or.inl hl
  have hf := hO.fit y hy
  have hay := hO.al0 hy
  unfold Aligned at ha hay
  have hkv : (⟨BitVec.ofNat 64 (b.val - y.val)⟩ : U64).val = b.val - y.val := by
    show (BitVec.ofNat 64 (b.val - y.val)).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have e : b = wa y ⟨BitVec.ofNat 64 (b.val - y.val)⟩ := by
    apply UScalar.eq_of_val_eq
    rw [wv hf (by rw [hkv]; omega), hkv]; omega
  rw [e]
  exact hO.cw hy (by rw [hkv]; omega) (by rw [hkv]; omega)

/-! ## The record -/

variable {ia ie : Nat}

/-- **`SymL ∧ ValidReplies ∧ A64Layout`** (module docstring). -/
structure SVL (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (s : S) :
    Prop where
  sym : SymL st H Cs s
  vr : ValidReplies st H s
  ly : A64Layout st H OS ia ie s

/-- **`SymL` and `ValidReplies` across a step writing no liveness word** (from a `BlkOK` state). -/
theorem SymL.lv0 {s s' : S} (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') (Y : SymL st H Cs s) (VR : ValidReplies st H s) :
    SymL st H Cs s' ∧ ValidReplies st H s' := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  exact ⟨⟨Y.dbg.lv hz f fun _ _ e => False.elim e,
      Y.yld.lv hX.2.2.yt f (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)⟩,
    ValidReplies.lv VR hX.2.1 f (fun _ _ e => False.elim e) (fun _ _ e => e)
      (BorK.of_lv f fun _ _ e => False.elim e)⟩

/-- **`SVL` across a `CwN` step with a cap map.** -/
theorem SVL.cw {B : U64 → Prop} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (V : SVL st H Cs OS ia ie s)
    (w : WritesIn st s s' B) (hB : ∀ b, Aligned b → B b → CwN st H.tcbs Cs H.omega H.frame (L.ksb s) b)
    (u : UBm st OS s s') : SVL st H Cs OS ia ie s' := by
  have f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s' := LvF.ofCwN (LvC.of_blk h) w hB
  obtain ⟨y, v⟩ := SymL.lv0 h f V.sym V.vr
  exact ⟨y, v, V.ly.of_ub f.ksb f.idle u⟩

/-! ## The loop's non-finalising steps -/

section steps
variable {A : Type _} {ar : machine.Arch A}

/-- **`empty_slot` with a `ClOK` cleanup keeps `SVL`**: its words are `OS` slot words and IRQ-state words (state-block
words, in `Ω \ Sg`); the slot `Null`, the other `OS` caps kept. -/
theorem cdt.empty_slot.svl (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S} {a : A} {x : U64} {cl : capability.Cap}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hcl : ClOK cl) (hap : IrqStApart OS (L.ksb s0)) (B : SVL st H Cs OS ia ie s) :
    cdt.empty_slot st ar s a x cl ⦃ r => SVL st H Cs OS ia ie r.1 ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  have hSg := hb.blk.2.2.2.2
  refine WP.spec_mono (WP.spec_and (cdt.empty_slot.fw hP hO h hx hcl) (cdt.empty_slot.zs hP hO hV h hx hcl hap)) ?_
  rintro r ⟨w, -, k, c0, -, -⟩
  refine SVL.cw hb.blk B w (fun b ha hb' => ?_) (UBm.empty (fun y hy e =>
    okinj ((capA_eq _ y).symm.trans ((k.cap hy e).trans (capA_eq s y)))) (okinj ((capA_eq _ x).symm.trans c0)))
  rcases hb' with h1 | ⟨irq, hi, o, ho, rfl⟩
  · exact Or.inl (os_capw hO ha h1)
  · have hoo : o.val < 223488 := by omega
    refine Or.inl (Or.inr ⟨hSg.ksΩ o hoo (by omega), fun hs => ?_⟩)
    have := hSg.ks _ hs
    rw [ks_val q hoo] at this
    omega

/-- **A `Zombie` written into an `OS` slot keeps `SVL`** (the slot's words; the cap map `set_cap.ubmZ`). -/
theorem obj.Slot.set_cap.svl (hO : OSOK H.tcbs H.omega H.frame OS) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) {x p t n : U64}
    (hx : x ∈ OS) (hp : Canon p) (B : SVL st H Cs OS ia ie s) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => SVL st H Cs OS ia ie s' ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  exact WP.spec_mono (WP.spec_and (W7.obj.Slot.set_cap.capw (hO.slot x hx)) (obj.Slot.set_cap.ubmZ hO hx hp))
    fun _ ⟨w, u⟩ => SVL.cw hb.blk B w (fun _ _ hb' => Or.inl hb') u

/-- **`cap_swap_for_delete` keeps `SVL`** (MdbVUZ's `ubF`: cap-slot words and the swapped cap map). -/
theorem cdt.cap_swap_for_delete.svl (hO : OSOK H.tcbs H.omega H.frame OS) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hS : MdbS st OS s)
    {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (B : SVL st H Cs OS ia ie s) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => SVL st H Cs OS ia ie s' ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  exact WP.spec_mono (cdt.cap_swap_for_delete.ubF hO hS hx1 hx2 hs1 hs2) fun _ ⟨w, u⟩ =>
    SVL.cw hb.blk B w (fun _ _ hb' => Or.inl hb') u

/-- **The preemption point keeps `SVL`** (QueueKeeps's `PPW`: `WORK_UNITS`, a state-block word of `Ω \ Sg`, and the
core's `CUR_TIME` / `CONSUMED` node words). -/
theorem sched.preemption_point.svl (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S} {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hW : WuApart OS (L.ksb s)) (B : SVL st H Cs OS ia ie s) :
    sched.preemption_point st ar s a ⦃ r => SVL st H Cs OS ia ie r.2.1 ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  obtain ⟨-, wΩ, wnS⟩ := ks_work_units hb.blk
  refine WP.spec_mono (WP.spec_and (sched.preemption_point.pp (Ac := Ac') hP s a hb.blk)
    (sched.preemption_point.jv hP hO hV h hW)) ?_
  rintro r ⟨⟨-, w⟩, -, k, -⟩
  refine SVL.cw hb.blk B w (fun b _ hb' => ?_) (UBm.keepO k)
  rcases hb' with rfl | rfl | rfl
  · exact Or.inl (Or.inr ⟨wΩ, wnS⟩)
  · unfold LawfulStore.nodeA
    exact Or.inr ⟨_, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME], by simp [layout.node.CUR_TIME],
      by simp [layout.node.CUR_TIME], s, rfl, rfl⟩
  · unfold LawfulStore.nodeA
    exact Or.inr ⟨_, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED], by simp [layout.node.CONSUMED],
      by simp [layout.node.CONSUMED], s, rfl, rfl⟩

end steps

/-! ## The collector -/

section col
variable {A : Type _} {ar : machine.Arch A} {D Fp : Set U64}

/-- **A leaf cap's finalisation keeps `SVL`** (ruling item 1, the trivial kinds and Endpoint / Notification / Reply;
any finality). -/
theorem finalise_cap.svlL (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hA : ScApart H.scs H.scBits OS) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) {x : U64}
    (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c) (hl : ZL c) (B : SVL st H Cs OS ia ie s)
    (a : A) (fin : Bool) : objects.finalise_cap st ar s a c fin false ⦃ r => SVL st H Cs OS ia ie r.2.1 ⦄ := by
  rcases hl with ht | he
  · rw [finalise_cap.triv ar s a ht fin]; exact (WP.spec_ok _).2 B
  have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
  obtain ⟨Ac', hb⟩ := h.1.parts
  have hB := hb.blk
  rcases he with ⟨ep, b0, b1, b2, b3, b4, rfl⟩ | ⟨n, b0, b1, b2, rfl⟩ | ⟨p, g, rfl⟩
  · cases fin
    · rw [finalise_cap.nonfin ar s a (by unfold NonFinK; exact Or.inl ⟨_, _, _, _, _, _, rfl⟩)]
      exact (WP.spec_ok _).2 B
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_ep.live s a ep b0 b1 b2 b3 b4 hB (hty.1.1.1 ep b0 b1 b2 b3 b4 rfl) hO hA B.sym B.vr B.ly)
      fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩
  · obtain ⟨hn, hH⟩ := hty.1.1.2.1 n b0 b1 b2 rfl
    cases fin
    · rw [finalise_cap.nonfin ar s a (by unfold NonFinK; exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))]
      exact (WP.spec_ok _).2 B
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_ntfn.live s a n b0 b1 b2 hB hn hH hO hA B.sym B.vr B.ly)
      fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩
  · cases fin
    · rw [finalise_cap.nonfin ar s a (by unfold NonFinK; exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))]
      exact (WP.spec_ok _).2 B
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_reply.live hP s a p g hB (hty.1.1.2.2 p g rfl) hO hA h.1.1.2 B.sym B.vr B.ly)
      fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **`delete_one` of an IRQ-node slot holding a notification or `Null` keeps `SVL`** (the notification finaliser at
the computed finality, then `empty_slot`). -/
theorem cdt.delete_one.svl (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hA : ScApart H.scs H.scBits OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S} {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hap : IrqStApart OS (L.ksb s0)) {isl : U64} (hisl : isl ∈ OS)
    (hN : ∀ c, obj.Slot.cap st isl s = ok c → IrqNt c) (B : SVL st H Cs OS ia ie s) :
    cdt.delete_one st ar s a isl ⦃ r => SVL st H Cs OS ia ie r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.delete_one
  obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st isl s hS)
  rw [hc, bind_ok]
  refine WP.spec_bind (P0.capability.Cap.is_null.p0 c) fun bn _ => ?_
  split
  · exact (WP.spec_ok _).2 B
  refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s isl c hS) fun fin _ => ?_
  have hl : ZL c := by
    rcases hN c hc with ⟨n, b0, b1, b2, rfl⟩ | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨n, b0, b1, b2, rfl⟩))
    · exact zl_null
  have hnI : ∀ i, c ≠ .IrqHandler i := by
    rcases hN c hc with ⟨n, b0, b1, b2, rfl⟩ | rfl <;> intro i e <;> cases e
  rw [← fc_eq_fco ar s a fin hnI]
  refine WP.spec_bind (WP.spec_and (finL hP hO hA hV h hisl hc hl a fin)
    (finalise_cap.svlL hP hO hA h hisl hc hl B a fin)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨-, h2, -⟩, B2⟩
  try simp only at h2 B2
  try dsimp only
  exact cdt.empty_slot.svl hP hO hV h2 hisl (Or.inl rfl) hap B2

set_option maxHeartbeats 4000000 in
/-- **A `ZS` cap's finalisation keeps `SVL`** (ruling item 1: one lemma dispatching on the kind; any finality). -/
theorem finalise_cap.svlS (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hA : ScApart H.scs H.scBits OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (hN : IrqN st (L.ksb s0) s) {x : U64}
    (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hz : ZS Vc D H.scs (L.idleW s) (L.mem s (scA (L.idleW s))) c) (B : SVL st H Cs OS ia ie s) (a : A)
    (fin : Bool) : objects.finalise_cap st ar s a c fin false ⦃ r => SVL st H Cs OS ia ie r.2.1 ⦄ := by
  have hty := (h.1.2 x hx).1 _ (by rw [DPF.slot_cap_dec] at hc; exact hc)
  rcases hz with ((hl | ⟨p, r, g, b, rfl, -⟩ | ⟨p, t, n, rfl, -⟩) | ⟨p, rfl, hpI, -⟩ | ⟨v, rfl, hv⟩) |
      ⟨p, b, rfl, hp, hp0, hpI⟩ | ⟨irq, rfl⟩
  · exact finalise_cap.svlL hP hO hA h hx hc hl B a fin
  · exact WP.spec_mono (fin_cnode.z ar s a p r g b fin) fun _ e => by rw [e.1]; exact B
  · rw [fin_zombie.z]; exact (WP.spec_ok _).2 B
  · cases fin
    · rw [finalise_cap.nonfin ar s a
        (by unfold NonFinK; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))]
      exact (WP.spec_ok _).2 B
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_tcb.liveV hP s a p h.1.1.1 h.1.1.2 h.2 hV (hty.1.2.2.2.2.2 p rfl) (Ne.symm hpI) hO hA
      B.sym B.vr B.ly) fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_vcpu.live hP s a v fin h.1.1.1 h.2 hV hv hO B.sym B.vr B.ly)
      fun _ e => ⟨e.1, e.2.1, e.2.2⟩
  · obtain ⟨Ac', hb⟩ := h.1.parts
    obtain ⟨-, hpl⟩ := scpl_of h hc hp hp0 hpI rfl _ hc
    obtain ⟨-, -, hid⟩ := hpl.2 p b rfl
    have hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p) := fun h0 =>
      h.1.1.1.na _ (hb.2.2.1.2.2.yt.1 p hp h0)
    cases fin
    · rw [finalise_cap.nonfin ar s a (by
        unfold NonFinK; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))]
      exact (WP.spec_ok _).2 B
    rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_sc.live hP s a p b hb.blk hp hp0 hna hid hO hA B.sym B.vr B.ly)
      fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩
  · have hi : irq.val < 5376 := hty.1.2.1 irq rfl
    cases fin
    · rw [finalise_cap.nonfin ar s a (irqH_nonfin irq), WP.spec_ok]; exact B
    unfold objects.finalise_cap
    simp only [↓reduceIte]
    unfold interrupt.deleting_irq_handler
    refine WP.spec_bind (Pₘ := fun r : S × A => SVL st H Cs OS ia ie r.1) ?_ ?_
    · refine WP.spec_bind (interrupt.irq_slot.val s irq) fun isl e => ?_
      subst e
      rw [h.ksb]
      exact cdt.delete_one.svl hP hO hA hV h hap (hIO.1 irq hi) (hN irq hi) B
    · rintro ⟨s2, a2⟩ h2
      first
      | (simp only [objects.finalise_cap_object, ↓reduceIte, WP.spec_ok]; exact h2)
      | (simp only [objects.finalise_cap_object, ↓reduceIte]; exact (WP.spec_ok _).2 h2)
      | (simp [objects.finalise_cap_object, WP.spec_ok]; exact h2)

/-- **The finalisation collector: every `ZQ` cap's finalisation keeps `SVL`** (ruling items 1 and 2; any finality):
the `ZS` caps by `finalise_cap.svlS`, the arch kinds (`K`) by the deletion's `FinKT` class (its `VsR` frame,
`LvF.ofOm`; `OSKeep` from `JV.vsr`). -/
theorem finalise_cap.svl {K : capability.Cap → Prop} {Ty : S → Prop} {Pt : Set U64} {kb : U64}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt)
    (hK : FinKT st ar kb Pt Ty K) {s0 s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (hk : L.ksb s = kb) {x : U64} (hx : x ∈ OS) {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (B : SVL st H Cs OS ia ie s) (a : A)
    (fin : Bool) : objects.finalise_cap st ar s a c fin false ⦃ r => SVL st H Cs OS ia ie r.2.1 ⦄ := by
  rcases hX with ⟨hz, -⟩ | ⟨-, hk'⟩
  · exact finalise_cap.svlS hP hO hA hV h hIO hap hN hx hc hz B a fin
  obtain ⟨Ac', hb⟩ := h.1.parts
  refine WP.spec_mono (hK s a c fin hY hk hk') ?_
  rintro r ⟨-, w, -⟩
  have f : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s r.2.1 := LvF.ofOm (LvC.of_blk hb.blk) hR w
  obtain ⟨y, v⟩ := SymL.lv0 hb.blk f B.sym B.vr
  exact ⟨y, v, B.ly.of_ub f.ksb f.idle (UBm.keepO (JV.vsr hO hV hR h w).2.1)⟩

end col

/-! ## The loop field -/

section fld
variable {A : Type _} {ar : machine.Arch A} {D Fp Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **`SVL` added to a `LoopME` field whose invariant gives `MdbS`** (module docstring; as MdbCapI's `LoopMZ.ciM`). -/
theorem LoopME.svM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hP : P0.ArchTotal ar) (hO : OSOK H.tcbs H.omega H.frame OS) (hA : ScApart H.scs H.scBits OS)
    (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S}
    (hR : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hW : WuApart OS (L.ksb s0)) (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0))
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs Fp Ty (L.ksb s0)) Zr Em M) (hMS : ∀ s, M s → MdbS st OS s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs Fp Ty (L.ksb s0)) Zr Em (fun s => M s ∧ SVL st H Cs OS ia ie s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (finalise_cap.svl hP hO hA hV hR hK hC hIO hap hX.2.2 hX.2.1 hC.ksb hx hc hX.1 m.2 a f))
    fun _ ⟨⟨m1, z1, e1⟩, b⟩ => ⟨⟨m1, b⟩, z1, e1⟩
  en := hM.en
  setz s x p t n hC m hx hp hz := WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz)
    (obj.Slot.set_cap.svl hO hC hx hp m.2)
  setd s x p t n hC m hx hp hz he := WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he)
    (obj.Slot.set_cap.svl hO hC hx hp m.2)
  swap s p y hC m hp hy hne hz := WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.svl hO hC (hMS s m.1) (hDO hp) (hDO hy) (hDC p hp) (hDC y hy) m.2)
  pre s a hC m := WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.svl hP hO hV hC (by rw [hC.ksb]; exact hW) m.2)
  emp s a x cl hC m hx hcl he := WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he)
    (cdt.empty_slot.svl hP hO hV hC hx hcl hap m.2)

end fld

/-! ## The deletion tops -/

/-- **The deletion tops' state-free premises** (module docstring; MdbSysZ's tops' hypotheses as one record): the
`Arch` totality, the heap and `OS` placement, the VCPU and VSpace words' placement at the `ks` base `kb`, the domain
`D` and the IRQ-node / IRQ-state words apart from it and from `OS`. -/
structure DelS {A : Type _} (ar : machine.Arch A) (H : Heap) (OS D Vc Ub Pt : Set U64) (kb : U64) : Prop where
  arch : P0.ArchTotal ar
  heap : HeapOK H
  os : OSOK H.tcbs H.omega H.frame OS
  sca : ScApart H.scs H.scBits OS
  vc : VcOK H.tcbs H.scs H.scBits OS Vc Ub
  dom : D ⊆ OS
  dcan : DCan D
  ub : ∀ b ∈ Ub, b ∈ H.omega
  vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt
  wu : WuApart OS kb
  irq : IrqOK OS D kb
  irqSt : IrqStApart OS kb

section del
variable {A : Type _} {ar : machine.Arch A} {D Fp : Set U64} {Pp Tb Pt Hr Te : Set U64} {Lv Re bits : U64 → Nat}
variable {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The deletion loops' field for `SysZ ∧ SVL`**: MdbSysZ's `LoopMZ.frS2ZCF` with `SVL` (`LoopME.svM`). -/
theorem DelS.field {s0 : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (s : S) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs Fp Ty (L.ksb s0))
      (fun s x p t n => (ZrA st OS s x p t ∧ ZrT st s x p t) ∧ ZrC st OS s x p t n) (EmC st OS)
      (fun s' => (((((((MdbST st OS s' ∧ UtRev st OS s') ∧ UBm st OS s s') ∧
        NHK st H.tcbs Cs H.omega H.frame H.scs H.scBits H Vc Ub s s') ∧ FrameOK st H OS s') ∧ UtRV st H OS s') ∧
        ZombiesFinal st OS s') ∧ CoverZ st OS s') ∧ SVL st H Cs OS ia ie s') :=
  LoopME.svM E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK E.wu E.irq E.irqSt
    (LoopMZ.frS2ZCF E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt s)
    fun _ m => m.1.1.1.1.1.1.1.mdbS

set_option maxHeartbeats 1000000 in
/-- **gen 41's exposed deletion keeps `SysZ ∧ SVL`** (`cdt.delete.zqIGTME`, field `DelS.field`). -/
theorem cdt.delete.zqIGTsysV {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs Fp I Is s) (hX : XQ st K Vc D H.scs Fp I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysZ st H Cs OS s) (V : SVL st H Cs OS ia ie s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        SysZ st H Cs OS r.2.1 ∧ SVL st H Cs OS ia ie r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTME (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt h hx
      hxI hD hX hI hIs hN hY (E.field hK hTy s) ⟨B.start, V⟩)
    fun _ ⟨j, y, m, v⟩ => ⟨j, y, B.fin E.heap h j E.ub m, v⟩

set_option maxHeartbeats 1000000 in
/-- **gen 39's deferred deletion keeps `SysZ ∧ SVL`** (`cdt.delete_deferred.zqGME`, field `DelS.field`). -/
theorem cdt.delete_deferred.zqGsysV {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) {a : A} {y I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hy : y ∈ D)
    (hD : DomQ st K Vc D H.scs Fp I Is s) (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is)
    (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (B : SysZ st H Cs OS s) (V : SVL st H Cs OS ia ie s) :
    cdt.delete_deferred st ar s a y ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        DomQ st K Vc D H.scs Fp I Is r.2.1 ∧ OKD st OS D (L.ksb s0) s r.2.1 ∧ L.idleW r.2.1 = I ∧
        L.mem r.2.1 (scA I) = Is ∧ Ty r.2.1 ∧ SysZ st H Cs OS r.2.1 ∧ SVL st H Cs OS ia ie r.2.1 ∧
        (r.1 = .Ok () → EndE st y r.2.1) ⦄ :=
  WP.spec_mono (cdt.delete_deferred.zqGME (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
      E.irqSt h hy hD hI hIs hN hY (E.field hK hTy s) ⟨B.start, V⟩)
    fun _ ⟨j, d, o, i, is, yy, ⟨m, v⟩, e⟩ => ⟨j, d, o, i, is, yy, B.fin E.heap h j E.ub m, v, e⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETM` keeps `SysZ ∧ SVL`** (`cdt.delete.zqETGE`, field `DelS.field` at QueueS2K's `S2Q` class). -/
theorem cdt.delete.zqETMsysV {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s) (B : SysZ st H Cs OS s)
    (V : SVL st H Cs OS ia ie s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ SysZ st H Cs OS r.2.1 ∧
        SVL st H Cs OS ia ie r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETGE E.arch hPl E.os E.sca E.vc E.dom E.dcan hPp hTb hTe E.vr hHr hS E.wu E.irq E.irqSt
      h hx hxI hD hX hN hY h2
      (E.field (finKT_s2 E.arch hPl E.vr hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS) s) ⟨B.start, V⟩)
    fun _ ⟨j, y, z, m, v⟩ => ⟨j, y, z, B.fin E.heap h j E.ub m, v⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETM` keeps `SysZ ∧ SVL`** (`cdt.delete.threadQETGE`, field `DelS.field`). -/
theorem cdt.delete.threadQETMsysV {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hN : IrqN st (L.ksb s0) s) (hY : VsTy st (L.ksb s0) Pp Tb Lv s) (h2 : S2Ty st hPl.ipa Pp Hr Te Re bits s)
    (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s) (hpF : p ∉ Fp)
    (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (B : SysZ st H Cs OS s) (V : SVL st H Cs OS ia ie s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTy st (L.ksb s0) Pp Tb Lv r.2.1 ∧ S2Ty st hPl.ipa Pp Hr Te Re bits r.2.1 ∧ SysZ st H Cs OS r.2.1 ∧
        SVL st H Cs OS ia ie r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETGE E.arch hPl E.os E.sca E.vc E.dom E.dcan hPp hTb hTe E.vr hHr hS E.wu E.irq
      E.irqSt h hx hxI hD hN hY h2 hc hid hpF hcov
      (E.field (finKT_s2 E.arch hPl E.vr hPp hTb hTe hHr hS) (tyk_s2 hPp hTb hTe hHr hS) s) ⟨B.start, V⟩)
    fun _ ⟨j, y, z, m, v⟩ => ⟨j, y, z, B.fin E.heap h j E.ub m, v⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `zqETRM` keeps `SysZ ∧ SVL`** (`cdt.delete.zqETRGE`, field `DelS.field` over the reachable
tables). -/
theorem cdt.delete.zqETRMsysV {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hX : XQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x s) (hN : IrqN st (L.ksb s0) s)
    (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s) (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s)
    (B : SysZ st H Cs OS s) (V : SVL st H Cs OS ia ie s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysZ st H Cs OS r.2.1 ∧ SVL st H Cs OS ia ie r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqETRGE E.arch hPl E.os E.sca E.vc E.dom E.dcan hPp hTb hTe E.vr hHr hS E.wu E.irq
      E.irqSt h hx hxI hD hX hN hY h2
      (E.field (finKT_s2 E.arch hPl E.vr hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
          (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
        (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
          (S2OK.sub hS S2Rt_sub)) s) ⟨B.start, V⟩)
    fun _ ⟨j, y, z, m, v⟩ => ⟨j, y, z, B.fin E.heap h j E.ub m, v⟩

set_option maxHeartbeats 1000000 in
/-- **MdbFinR's `threadQETRM` keeps `SysZ ∧ SVL`** (`cdt.delete.threadQETRGE`, field `DelS.field`). -/
theorem cdt.delete.threadQETRMsysV {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hPl : ArchPlat ar)
    (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt) (hHr : HrOK (L.ksb s0) Pp Tb Lv Hr)
    (hS : S2OK Te bits Hr) {a : A} {x p : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st S2Q Vc D H.scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) s)
    (hN : IrqN st (L.ksb s0) s) (hY : VsTyR st (L.ksb s0) Pp Hr Tb Lv s)
    (h2 : S2TyR st hPl.ipa Pp Hr Te Re bits s) (hc : obj.Slot.cap st x s = ok (.Thread p)) (hid : p ≠ L.idleW s)
    (hpF : p ∉ Fp) (hcov : ∀ i : U64, i.val < 7 → slotIdx p i ∈ D) (B : SysZ st H Cs OS s)
    (V : SVL st H Cs OS ia ie s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧
        VsTyR st (L.ksb s0) Pp Hr Tb Lv r.2.1 ∧ S2TyR st hPl.ipa Pp Hr Te Re bits r.2.1 ∧
        SysZ st H Cs OS r.2.1 ∧ SVL st H Cs OS ia ie r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.threadQETRGE E.arch hPl E.os E.sca E.vc E.dom E.dcan hPp hTb hTe E.vr hHr hS E.wu E.irq
      E.irqSt h hx hxI hD hN hY h2 hc hid hpF hcov
      (E.field (finKT_s2 E.arch hPl E.vr hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe)
          (hHr.mono VsRt_sub (hr_rt hHr.sub)) (S2OK.sub hS S2Rt_sub))
        (tyk_s2 hPp (VsRt_sub.trans hTb) ((gran_mono S2Rt_sub).trans hTe) (hHr.mono VsRt_sub (hr_rt hHr.sub))
          (S2OK.sub hS S2Rt_sub)) s) ⟨B.start, V⟩)
    fun _ ⟨j, y, z, m, v⟩ => ⟨j, y, z, B.fin E.heap h j E.ub m, v⟩

end del

end ST
end R
end W7

end

end Fl4ProofsA64.P1
