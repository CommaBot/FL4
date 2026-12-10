/-
P1 (aarch64, gen 149): **SetSchedParams' fault-handler install with the scheduling frame** (gen-149 ruling, item 1:
the old slot-3 cap is `Null` or an endpoint, the ruled hypothesis `hfh`).

`thread_control_sched` with `SCHED_UPDATE_FAULT` installs the new fault handler into TCB slot 3 (`install_tcb_cap`):
an exposed `cdt.delete` of the old cap, then the insert. MdbHiVsArm's `tcb.install_tcb_cap.delRP` gives `DelR ∧ PoolR`
for any old cap; the scheduler tail after it also needs what QueueDelete's `install_tcb_cap.cai` gives (`BlkOK` at the
same active set, QueueCaiFr's `CaiFr` frame, the action kept or `CHOOSE_NEW`) — there from the [P] `SspHyps.slot`
(the slot part writes x86-shaped `CapW` words). Here that part is proved over the seven AArch64 slots (`W7.CapW`), no
premise:

* **`CaiFr.of_capw7`**: QueueCaiFr's `CaiFr.of_capw` over `W7.blk_of_capw`.
* **`cdt.finalise_slot_immediate.ep8`**: QueueDelete's `.ep` with QueueFoot8's `K8` footprint beside (`K8.fin_endpoint.blk`).
* **`cdt.delete.ep8`**: the exposed deletion of a slot of `OS` holding `Null` or an endpoint: `BlkOK`, `CaiFr`, the
  action, and every other `OS` slot's cap kept (the finalisation writes `K8` words, off the slots by
  `OSKeep.of_kw7`; `empty_slot` by QueueZombieT's `empty_slot.cw` and MdbVUZ's `empty_slot.caps`).
* **`tcb.install_tcb_cap.delRC`**: `install_tcb_cap.delRP`'s text with `delete.ep8` and MdbStepF's
  `insert_with_cap.lrF` beside: `(DelR ∧ PoolR) ∧ BlkOK ∧ CaiFr ∧ action ∧` every `OS` cap off the slot and the
  source kept.

(A64-S1A gen 37) `insert_with_cap.poolR`'s `hpc` by `CapSrc.al` of the source slot's carry.

Named premises: none. Case facts: MdbDelIn's `DelIn`, `FinKZ`, `PoolIdx` (as `delRP`); the old slot-3 cap
`NullOrEp` (`hfh`, ruled gen 149, `ArmDecHyps.fh`).
-/
import Fl4ProofsA64.P1.MdbArmQH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-- **`CaiFr` of `W7.CapW` writes** (`CaiFr.of_capw` over `W7.blk_of_capw`). -/
theorem CaiFr.of_capw7 {x : U64} {s s' : S} {B : U64 → Prop} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hw : WritesIn st s s' B) (hB : ∀ b, B b → W7.CapW T Ω Sg b) : CaiFr st T Scs x s s' := by
  obtain ⟨-, pf, ec, -, ea, fld, -, sig⟩ := W7.blk_of_capw h hw hB
  exact CaiFr.of_fields hw.1 ec pf.idle ea pf.sc pf.st
    (fun z hz => by rw [inqA_eq]; exact fld z hz _ (by simp) (by simp) (by simp))
    (fun c hc => sig _ (h.2.2.1.1.fixW c hc).1)

/-- **`finalise_slot_immediate` of a null or endpoint cap, with the `K8` footprint** (QueueDelete's `.ep`). -/
theorem cdt.finalise_slot_immediate.ep8 {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (slot : obj.Slot)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hcap : obj.Slot.cap st slot s ⦃ c => NullOrEp H c ⦄) :
    cdt.finalise_slot_immediate st ar s a slot ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.2.1 ∧ K8.Foot st T Cs Sg Scs Z (EH H) s r.2.1 ∧
      CaiFr st T Scs 0#u64 s r.2.1 ∧ (L.actionW r.2.1 = L.actionW s ∨ L.actionW r.2.1 = 1#u64) ∧
      ∀ v, r.1 = .Ok v → v.cleanup = .Null ⦄ := by
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val) (inv := fun x => x.1 = s ∧ x.2.1 = a)
  · rintro ⟨s1, a1, f⟩ ⟨e1, e2⟩
    simp only at e1 e2
    subst e1 e2
    dsimp only
    unfold cdt.finalise_slot_immediate_loop.body
    split
    · rename_i hfuel
      step as ⟨fuel1, hf1⟩
      refine WP.spec_bind hcap fun c hc => ?_
      rcases hc with rfl | ⟨ep, b0, b1, b2, b3, b4, rfl, hH⟩
      · simp only [capability.Cap.is_null, bind_ok, if_true, WP.spec_ok]
        exact ⟨h, WritesIn.refl _ _, CaiFr.refl _ _, by first | trivial | exact Or.inl rfl | exact Or.inl trivial,
          fun v e => by cases e; rfl⟩
      · simp only [capability.Cap.is_null, bind_ok, Bool.false_eq_true, ite_false]
        refine WP.spec_bind (P0.cdt.is_final_capability_with_cap.p0 st s1 slot
          (.Endpoint ep b0 b1 b2 b3 b4) L.total) fun fin _ => ?_
        unfold objects.finalise_cap
        simp only [bind_ok]
        refine WP.spec_bind (WP.spec_and (fin_endpoint.fr (ar := ar) s1 a1 ep b0 b1 b2 b3 b4 fin h hH)
          (K8.fin_endpoint.blk (ar := ar) s1 a1 ep b0 b1 b2 b3 b4 fin h hH)) ?_
        rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨e1, -, h2, -, F2, ha2⟩, ⟨-, -, -, f2⟩⟩
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        have hm : ({ep} : Set U64) ⊆ EH H := fun x hx => by
          rw [Set.mem_singleton_iff.1 hx]; exact Or.inl hH
        simp only [uncurry_apply_pair, WP.uncurry'_pair, cdt.cap_removable, bind_ok, if_true, WP.spec_ok]
        exact ⟨h2, K8.Foot.mono f2 hm, F2, ha2, fun v e => by cases e; rfl⟩
    · simp only [WP.spec_ok]
      exact ⟨h, WritesIn.refl _ _, CaiFr.refl _ _, by first | trivial | exact Or.inl rfl | exact Or.inl trivial,
        fun v e => by cases e⟩
  · exact ⟨rfl, rfl⟩

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

set_option maxHeartbeats 2000000 in
/-- **The exposed deletion of a slot holding `Null` or an endpoint**, with every placed VSpace word kept (`ep8` is the
projection without it). -/
theorem cdt.delete.ep8G {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (s : S)
    (a : A) {x : U64} (hx : x ∈ OS) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbS st OS s) (hcap : NullOrEp H (capA st s x)) :
    cdt.delete st ar s a x true ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.2.1 ∧ CaiFr st T Scs 0#u64 s r.2.1 ∧
      (L.actionW r.2.1 = L.actionW s ∨ L.actionW r.2.1 = 1#u64) ∧
      (∀ z ∈ OS, z ≠ x → capA st r.2.1 z = capA st s z) ∧
      (∀ (Vc Ub Pt : Set U64) (kb : U64), VrOK Ω Sg Scs Z OS Vc Ub kb Pt → VsKeep st kb Pt s r.2.1) ⦄ := by
  have hTp := h.1.choose_spec.choose_spec.tcbs
  obtain ⟨Q, R, q⟩ := h.1
  unfold cdt.delete
  simp only [if_true]
  refine WP.spec_bind (cdt.finalise_slot_immediate.ep8 s a x h (by rw [capA_eq]; exact (WP.spec_ok _).2 hcap)) ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, f1, F1, ha1, hcl⟩
  have k1 : OSKeep st OS s s1 :=
    OSKeep.of_kw7 hO q h.2.2.2.2.sub hA (fun _ he => he) (WritesIn.mono f1 fun _ hb => K8.KW.to7 hb)
  have v1 : ∀ (Vc Ub Pt : Set U64) (kb : U64), VrOK Ω Sg Scs Z OS Vc Ub kb Pt → VsKeep st kb Pt s s1 :=
    fun _ _ _ _ hR => vsk_fwo h.1.choose_spec.choose_spec hR
      (WritesIn.mono f1 fun _ hb => Or.inl (FW.of8 rfl (Or.inl hb)))
  simp only [uncurry_apply_pair, WP.uncurry'_pair] at hcl ⊢
  cases r with
  | Ok v =>
    have hv := hcl v rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hv]
    refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.empty_slot.cw (ar := ar) hO (hT.keep k1) hx)
      (cdt.empty_slot.caps (ar := ar) hO (hm.keep k1) hx (Pw := fun _ => False) (fun _ h => h.elim)
        fun s2 a2 _ => by unfold objects.post_cap_deletion; exact (WP.spec_ok _).2 (WritesIn.refl _ _)))
      (cdt.empty_slot.os (ar := ar) (P := fun _ => False) hO (hT.keep k1) hx fun s2 a2 _ => by
        rw [pcd_null]; exact (WP.spec_ok _).2 (WritesIn.refl _ _))) ?_
    rintro ⟨s2, a2⟩ ⟨⟨w2, c2, -⟩, wo2⟩
    obtain ⟨-, -, -, -, ea2, -, -, -⟩ := W7.blk_of_capw h1 w2 (fun b hb => hb)
    simp only [uncurry_apply_pair, WP.uncurry'_pair, WP.spec_ok]
    exact ⟨(W7.blk_of_capw h1 w2 (fun b hb => hb)).1, F1.trans hTp (CaiFr.of_capw7 h1 w2 (fun b hb => hb)),
      by rw [ea2]; exact ha1, fun z hz hzx => (c2 z hz hzx).trans (k1.capA hz),
      fun _ _ _ _ hR => (v1 _ _ _ _ hR).trans (VsKeep.of_w hR.al wo2 fun _ hb' h' =>
        h'.elim (vsr_not_cw h.1.choose_spec.choose_spec hR hb') False.elim)⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok]
    refine WP.spec_bind (Pₘ := fun _ => True)
      (WP.spec_bind (Pₘ := fun _ => True) ((WP.spec_ok _).2 trivial) fun _ _ => (WP.spec_ok _).2 trivial) ?_
    intro _ _
    exact (WP.spec_ok _).2 ⟨h1, F1, ha1, fun z hz _ => k1.capA hz, v1⟩

set_option maxHeartbeats 2000000 in
/-- **The exposed deletion of a slot holding `Null` or an endpoint** (module docstring). -/
theorem cdt.delete.ep8 {A : Type _} {ar : machine.Arch A} (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (s : S)
    (a : A) {x : U64} (hx : x ∈ OS) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hm : MdbS st OS s) (hcap : NullOrEp H (capA st s x)) :
    cdt.delete st ar s a x true ⦃ r =>
      BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.2.1 ∧ CaiFr st T Scs 0#u64 s r.2.1 ∧
      (L.actionW r.2.1 = L.actionW s ∨ L.actionW r.2.1 = 1#u64) ∧
      (∀ z ∈ OS, z ≠ x → capA st r.2.1 z = capA st s z) ⦄ :=
  WP.spec_mono (cdt.delete.ep8G hO hA s a hx h hT hm hcap) fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩

variable {Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 4000000 in
/-- **The install with the scheduling frame at any slot index `i`** (module docstring): `delRC`'s statement with `SLOT_FAULT_HANDLER`
replaced by a thread-slot index `i` (`hi hi2 hi5`: below 7, not the buffer slot 2, not the endpoint slot 5). -/
theorem tcb.install_tcb_cap.delRI {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {a : A} {target slot src : U64}
    {nc : capability.Cap} {i : U64} (hi : i.val < 7) (hi2 : i.val ≠ 2) (hi5 : i.val ≠ 5) (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hsrc : src ≠ 0#u64 → src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hfh : NullOrEp H (capA st s (slotIdx target i))) :
    tcb.install_tcb_cap st ar s a target slot i nc src ⦃ r =>
      (DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ∧ PoolR st OS s0 r.2.1 ∧ ArmVsZ st H OS Vc s0 r.2.1 ∧
        FrC st OS s0 r.2.1) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧
      CaiFr st H.tcbs H.scs 0#u64 s r.2.1 ∧ (L.actionW r.2.1 = L.actionW s ∨ L.actionW r.2.1 = 1#u64) ∧
      (∀ z ∈ OS, z ≠ slotIdx target i → z ≠ src → capA st r.2.1 z = capA st s z) ⦄ := by
  have hx := R.slot I ht hi
  have hO := I.del.os
  have hTp := hb.1.choose_spec.choose_spec.tcbs
  unfold tcb.install_tcb_cap
  rw [tcb_slot_val]
  simp only [bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.delete.delRP I hKZ hPI R Q hx)
    (cdt.delete.armVsZ I hKZ R Z.2 Z.1 hx)) (cdt.delete.nullR I R hx))
    (cdt.delete.ep8 hO I.del.sca s a hx.1 hb R.jv.1.2 R.sys.sys.stz.1.1.mdbS hfh)) ?_
  rintro ⟨r, s1, a1⟩ ⟨⟨⟨⟨R1, Q1⟩, Z1⟩, n1⟩, h1, F1, ha1, c1⟩
  try simp only [uncurry_apply_pair] at R1 Q1 Z1 n1 h1 F1 ha1 c1 ⊢
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨⟨R1, Q1, Z1⟩, h1, F1, ha1, fun z hz h1' _ => c1 z hz h1'⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hy0 : capA st s1 (slotIdx target i) = .Null :=
    okinj ((capA_eq s1 _).symm.trans (n1 v rfl))
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 nc)) fun bn hbn => ?_
  split
  · exact (WP.spec_ok _).2 ⟨⟨R1, Q1, Z1⟩, h1, F1, ha1, fun z hz h1' _ => c1 z hz h1'⟩
  rename_i hbf
  have hnc0 : nc ≠ .Null := by
    rintro rfl
    apply hbf
    simpa [capability.Cap.is_null] using hbn.symm
  refine WP.spec_bind (tcb.still_valid.soa s1 target slot nc src) fun b hb' => ?_
  split
  swap
  · exact (WP.spec_ok _).2 ⟨⟨R1, Q1, Z1⟩, h1, F1, ha1, fun z hz h1' _ => c1 z hz h1'⟩
  rename_i hbt
  obtain ⟨hs0, hso, hst⟩ := hb' hbt
  obtain ⟨hK, hw⟩ := hnc hnc0
  have C := InsC.of_soa hK hso
  have hxy : src ≠ slotIdx target i := fun e => C.nn (by rw [e]; exact hy0)
  have hsO := hsrc hs0
  have hty := CapTy.of_soa hK hso ((R1.jv.1.2 src hsO).1 _ (by rw [← DPF.slot_cap_dec]; exact capA_eq s1 src))
  have hnsc : NoAp (capA st s1 src) := fun p b e => by
    rw [e] at hso
    obtain ⟨_, e'⟩ := soa_pool_r hso
    exact hK.noAp _ _ e'
  have hm1 : MdbS st OS s1 := R1.sys.sys.stz.1.1.mdbS
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (cdt.insert_with_cap.delR I R1 hsO hx hxy
    (I.del.dcan _ hx) rfl hy0
    (tcb_slot_notBufS I.del.heap ht hi hi2)
    ⟨slot, hslot, by rw [soa_thread hst]; exact CovZ.tcbSlot I.del.heap ht hi⟩ hw hnc0 C hty
    (tcb_slot_notEptS I.del.heap ht hi hi5))
    (cdt.insert_with_cap.poolR I.del.os I.del.vr R1.jv.ksb hm1 hsO hx.1 hxy
      (I.del.dcan _ hx) rfl C.nn hw hnsc hK.noAp
      (CapSrc.al (Or.inl C.al) C.fe (Q1.1 src hsO).2) hy0 Q1))
    (cdt.insert_with_cap.lrF hO (LR.self s1) hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw
      (hm1.lnk hO hsO).2))
    (cdt.insert_with_cap.armVsZ hO hm1 hsO hx.1 hxy (I.del.dcan _ hx) rfl C.nn hw (fun _ => FrUbP.fe C.fe) Z1))
    fun s2 h2 => ?_
  obtain ⟨⟨⟨R2, Q2⟩, w2, -, -, -, -, ek, -⟩, Z2⟩ := h2
  obtain ⟨-, -, -, -, ea2, -, -, -⟩ := W7.blk_of_capw h1 w2 (fun b hb => hb)
  exact (WP.spec_ok _).2 ⟨⟨R2, Q2, Z2⟩, (W7.blk_of_capw h1 w2 (fun b hb => hb)).1,
    F1.trans hTp (CaiFr.of_capw7 h1 w2 fun b hb => hb), by rw [ea2]; exact ha1,
    fun z hz h1' h2' => (ek z hz h2' h1').trans (c1 z hz h1')⟩

/-- **The fault-handler install with the scheduling frame** (module docstring): `delRI` at `SLOT_FAULT_HANDLER`. -/
theorem tcb.install_tcb_cap.delRC {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hPI : PoolIdx st OS s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s)
    (Z : ArmVsZ st H OS Vc s0 s ∧ FrC st OS s0 s) {a : A} {target slot src : U64}
    {nc : capability.Cap} (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (ht : target ∈ H.tcbs) (hslot : slot ∈ OS) (hsrc : src ≠ 0#u64 → src ∈ OS)
    (hnc : nc ≠ .Null → TcbK nc ∧ CapRt.EncWf nc)
    (hfh : NullOrEp H (capA st s (slotIdx target layout.tcb.SLOT_FAULT_HANDLER))) :
    tcb.install_tcb_cap st ar s a target slot layout.tcb.SLOT_FAULT_HANDLER nc src ⦃ r =>
      (DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ∧ PoolR st OS s0 r.2.1 ∧ ArmVsZ st H OS Vc s0 r.2.1 ∧
        FrC st OS s0 r.2.1) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.2.1 ∧
      CaiFr st H.tcbs H.scs 0#u64 s r.2.1 ∧ (L.actionW r.2.1 = L.actionW s ∨ L.actionW r.2.1 = 1#u64) ∧
      (∀ z ∈ OS, z ≠ slotIdx target layout.tcb.SLOT_FAULT_HANDLER → z ≠ src → capA st r.2.1 z = capA st s z) ⦄ :=
  tcb.install_tcb_cap.delRI I hKZ hPI R Q Z (by simp [layout.tcb.SLOT_FAULT_HANDLER])
    (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (by simp [layout.tcb.SLOT_FAULT_HANDLER]) hb ht hslot hsrc hnc hfh

end ST
end R
end W7

end

end Fl4ProofsA64.P1
