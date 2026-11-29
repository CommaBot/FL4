/-
P1 (aarch64, gen 114): **IRQ control on `SysL ∧ SymL`** (coordinator ruling for gen 114, item 1): the
`IRQIssueIRQHandler` / `ARMIRQIssueIRQHandlerTrigger` / `ARMIRQIssueIRQHandlerTriggerCore` arms of
`decode_irq_control` (crates/fl4-core/src/arch/aarch64/interrupt.rs 4–49) and its `GetMSI` arm
`decode_irq_control_msi` (interrupt.rs 56–90), and IRQ handler `ClearIRQHandler`.

* **`cdt.insert_with_cap.sysLI`**: `insert_with_cap` of an `IrqHandler i` cap from the `IrqControl` slot into a null
  `OS` slot (canonical, off `BufS` and `EptS`, covered by a `CovZ` cap) keeps `SysL ∧ SymL`. MdbInsL's `sysLVB` does
  not apply: its `InsC` carries MdbFrE's `FE`, whose kind conjunct (gen 102) fails for `IrqHandler` against
  `IrqControl` (kinds 8 / 7: `invoke_irq_control` is the one insert that changes the cap kind). The fields are
  proved without `FE`: the MDB steps that do not read it (MdbNz's `mdbO`, MdbTreeC's `tr`, MdbVU's `ubF`, MdbCov's
  `cov` / `covR`), the `CapInv` fields by **`CapInv.ins`** (the new cap satisfies each predicate: it is no frame,
  untyped, CNode, `Zombie`, SC, VCPU, thread or `IoPort` cap), `ZombiesFinal` by **`ZombiesFinal.insNK`** (the new
  cap is no range key: not physical), `LiveNamed` by `NamesKept.of_alike` (the destination was `Null`), `BufInv` /
  `EptSlot` by their `map` lemmas, the rest as in `sysLVB` (MdbLiveK's `SVL.cw`, MdbLiveW's `LiveAg.ofCwN`).
* **`interrupt.set_irq_state.sysL`**: the IRQ-state write (state-block word `ksb + 224 + 8·irq`, `irq < 5376`) keeps
  `SysL ∧ SymL`, `BlkOK` and every `OS` word: MdbLiveX's `SysL.dfT` with that word as the `Bw` word (an `Ω` word off
  `Sg`, no liveness word, off the `OS` slots by QueueSlotTyIrq's `IrqStApart`).
* **`interrupt.invoke_irq_control.sysL`** (the write, then `sysLI`), **`cdt.ensure_empty_slot.nullS`**.
* Arms: **`interrupt.decode_irq_control.sysL`** (every label; the target slot by MdbCovL's `lookup_tgt_cov` and
  MdbBufH's / MdbEptS's `lookup_op_inB` / `lookup_op_inE` from the extra cap held by an `OS` slot; the caller's
  restart by MdbLiveX's `sched.set_thread_state.dfR`, `SysL.df` and MdbDfM's `DF.osk`; the IRQ below 5376 by
  QueueDecIrq's `layout.irq.of.lt` under [P] `MaxSpi`, or the LPI bound), `syscall.decode_invocation.irqCtl_sysL`.

Named premises: QueueDecIrq's [P] `MaxSpi` (the arch's `max_spi ≤ 1019`, existing). Case facts: MdbDelIn's `DelIn`
(its `IrqStApart`).
-/
import Fl4ProofsA64.P1.MdbIpcBuf
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## The insert of an `IrqHandler` cap -/

theorem physA_irqH (i : U64) : physA (.IrqHandler i) = false := by
  have h := physA_eq (.IrqHandler i); simp only [objects.cap_is_physical] at h; exact (okinj h).symm

theorem physA_irqC : physA .IrqControl = false := by
  have h := physA_eq .IrqControl; simp only [objects.cap_is_physical] at h; exact (okinj h).symm

/-- One `OS` slot `y` set to a cap satisfying `P`, every other `OS` slot's cap kept: `CapInv P` kept. -/
theorem CapInv.ins {P : capability.Cap → Prop} {s s' : S} {y : U64} {nc : capability.Cap} (h : CapInv st P OS s)
    (hn : P nc) (ed : capA st s' y = nc) (hk : ∀ z ∈ OS, z ≠ y → capA st s' z = capA st s z) : CapInv st P OS s' :=
  fun z hz => by
    by_cases e : z = y
    · rw [e, ed]; exact hn
    · rw [hk z hz e]; exact h z hz

/-- One `OS` slot set to a cap that is neither a range key nor a `Zombie`, every other `OS` slot's cap kept:
`ZombiesFinal` kept. -/
theorem ZombiesFinal.insNK {s s' : S} {y : U64} {nc : capability.Cap} (h : ZombiesFinal st OS s)
    (hnk : ¬ RngKeyA nc) (hnz : NZA nc) (ed : capA st s' y = nc)
    (hk : ∀ z ∈ OS, z ≠ y → capA st s' z = capA st s z) : ZombiesFinal st OS s' := by
  intro z hz p t n hcz w hw hwz hkw
  have hzy : z ≠ y := fun e => by rw [e, ed] at hcz; exact hnz p t n hcz
  have hwy : w ≠ y := fun e => by rw [e, ed] at hkw; exact hnk hkw
  rw [hk z hz hzy] at hcz
  rw [hk w hw hwy] at hkw ⊢
  exact h z hz p t n hcz w hw hwz hkw

set_option maxHeartbeats 4000000 in
/-- **`insert_with_cap` of an `IrqHandler` cap from the `IrqControl` slot keeps `SysL ∧ SymL`** (module docstring). -/
theorem cdt.insert_with_cap.sysLI (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) {x y i : U64} (hx : x ∈ OS) (hy : y ∈ OS)
    (hyc : obj.sext48 y = ok y) (hsc : capA st s x = .IrqControl) (hy0 : capA st s y = .Null)
    (hyB : y ∉ BufS H.tcbs) (hyE : y ∉ EptS H.tcbs) (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) :
    cdt.insert_with_cap st s (.IrqHandler i) .IrqControl x y ⦃ s' =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := hb.1
  have hm := B.sys.stz.1.1
  have hS : MdbS st OS s := hm.mdbS
  have hxy : x ≠ y := fun e => by rw [e, hy0] at hsc; cases hsc
  have hsc0 : capability.Cap.IrqControl ≠ .Null := fun h => by cases h
  have hnc : capability.Cap.IrqHandler i ≠ .Null := fun h => by cases h
  have hw : CapRt.EncWf (.IrqHandler i) := trivial
  have hnk : ¬ RngKeyA (.IrqHandler i) := fun h => by have := h.1; rw [physA_irqH] at this; cases this
  have hal : AlikeA (.IrqHandler i) .IrqControl :=
    ⟨⟨fun h => absurd h hnk, fun h => by have := h.1; rw [physA_irqC] at this; cases this⟩,
      fun h => by have := h.1; rw [physA_irqC] at this; cases this⟩
  have hua : UA (.IrqHandler i) .IrqControl := by
    refine ⟨by rw [physA_irqH, physA_irqC], ?_, ?_, rfl, (fun _ _ _ _ h => by cases h)⟩
    · have e1 := ptrA_eq (.IrqHandler i); have e2 := ptrA_eq .IrqControl
      simp only [capability.Cap.ptr] at e1 e2; exact (okinj e1).symm.trans (okinj e2)
    · have e1 := sizeA_eq (.IrqHandler i); have e2 := sizeA_eq .IrqControl
      simp only [objects.cap_size_bits] at e1 e2; exact (okinj e1).symm.trans (okinj e2)
  have hnz : NZA (.IrqHandler i) := (fun _ _ _ h => by cases h)
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  have hS' := hS
  obtain ⟨G, hM, hRO, hK, hN, hC⟩ := hS'
  have hsm : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hsc]; exact hsc0⟩
  obtain ⟨G', par, hT⟩ := hm.tu
  obtain ⟨⟨-, hR, hV, hZ, hCA⟩, hz, hks⟩ := B.sys.stz
  obtain ⟨z0, hz0, hcz⟩ := hcd
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.mdbO hO hM hRO hK hN hC hsm hy hy0 hyc hsc hw hnc hal)
    (cdt.insert_with_cap.tr hO hT hR hx (by rw [hsc]; exact hsc0) hy hy0 hyc hsc hw hnc hua (fun h => by cases h)))
    (WP.spec_and (cdt.insert_with_cap.ubF hO hS hx hy hxy hyc hsc hsc0 hw (UB.of_not (fun _ _ _ h => by cases h))
      (fun _ _ _ _ h => by cases h))
      (WP.spec_and (cdt.insert_with_cap.cov hO hCA hS hx hy hxy hyc hsc hsc0 hw hy0 fun _ => ⟨z0, hz0, hcz.1⟩)
        (cdt.insert_with_cap.covR (R := CovZ) CovZ.null (fun _ _ h => h.ut) hO B.sys.cz hS hx hy hxy hyc hsc hsc0
          hw hy0 fun _ _ => ⟨z0, hz0, hcz⟩))))
    (spec_andA (cdt.insert_with_cap.lrF hO (LR.self s) hx hy hxy hyc hsc hsc0 hw nn)
      (cdt.insert_with_cap.srcU hO hx hy hxy hsc hw nn))) ?_
  rintro s' ⟨⟨⟨m1, t2⟩, ⟨hW, u⟩, c4, cz⟩, ⟨w, -, ed, -, -, ek, -⟩, hU⟩
  have hxk : capA st s' x = capA st s x := by
    rcases hU.1 with e | ⟨p, b, j, e0, j1, es, -, -⟩
    · rw [e, hsc]
    · cases es
  have hk : ∀ z ∈ OS, z ≠ y → capA st s' z = capA st s z := fun z hz e => by
    by_cases a : z = x
    · rw [a]; exact hxk
    · exact ek z hz a e
  have g : LiveAg st H Cs s s' := LiveAg.ofCwN hb.blk w fun _ _ hb' => Or.inl hb'
  obtain ⟨y', vr', ly'⟩ := SVL.cw hb.blk ⟨Y, B.vr, B.ly⟩ w (fun _ _ hb' => Or.inl hb') u
  have nk : NamesKept st OS s s' := NamesKept.of_alike fun z hz hkz => by
    have hzy : z ≠ y := fun e => by rw [e, hy0] at hkz; exact RngKeyA.not_null hkz
    exact ⟨z, hz, by rw [hk z hz hzy]; exact AlikeA.refl _⟩
  have bi : BufInv st H OS s' := (BufInv.of B.cn B.bh).map fun z hz => by
    by_cases e : z = y
    · subst e
      refine Or.inr (Or.inr ⟨hyB, fun _ _ _ _ h => ?_, fun _ _ _ h => ?_⟩) <;> (rw [ed] at h; cases h)
    · exact Or.inr (Or.inl (hk z hz e))
  have ksk : L.ksb s' = L.ksb s := hW.1
  have ep' : EptSlot st H OS s' := B.ep.map fun z hz => by
    by_cases e : z = y
    · subst e; exact Or.inr (Or.inr hyE)
    · exact Or.inr (Or.inl (hk z hz e))
  refine ⟨⟨⟨⟨⟨MdbST.of hO.nz ⟨_, m1⟩ t2.1, t2.2, (vzW hH ⟨hV, hZ⟩ hW u).1, (vzW hH ⟨hV, hZ⟩ hW u).2, c4⟩,
      hz.insNK hnk hnz ed hk, hks.of_ub ksk u⟩,
      CapInv.ins (P := FrP H) B.sys.fr (fun _ _ _ _ _ _ _ h => by cases h) ed hk, cz,
      CapInv.ins (P := UtCP H) B.sys.ur (fun _ _ _ _ h => by cases h) ed hk⟩,
    B.ln.ag g nk, vr', ly', bi.cn, bi.bh,
    (CapInv.ins B.ci ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩ ed hk).idleMv g.idle
      (g.idleSc q.idleT),
    CapInv.ins B.sc (fun _ _ h => by cases h) ed hk,
    CtOff.ks ksk (CapInv.ins B.ct (CtOffP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) ed hk),
    FrOff.ks ksk (CapInv.ins B.fo (fun _ _ _ _ _ _ _ h => by cases h) ed hk),
    ep',
    B.ipc.keep (IbK.of_w q.tcbs w fun y hy => ib_not_cw q hy)⟩, y'⟩

/-! ## The IRQ-state write -/

set_option maxHeartbeats 2000000 in
/-- **The IRQ-state write keeps `SysL ∧ SymL`, `BlkOK` and every `OS` word** (module docstring). -/
theorem interrupt.set_irq_state.sysL (hA : P0.ArchTotal ar) (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    {s : S} (a : A) (v irq : U64) (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hap : IrqStApart OS (L.ksb s)) (hi : irq.val < 5376) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    interrupt.set_irq_state st ar s a v irq ⦃ r =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ∧ OSKeep st OS s r.1 ∧
        SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ := by
  have q := h.1.choose_spec.choose_spec
  have hSg := h.2.2.2.2
  refine WP.spec_mono (WP.spec_and (interrupt.set_irq_state.blk hA s a v irq h hi) ?_) fun r ⟨h1, h2⟩ => ⟨h1, h2⟩
  unfold interrupt.set_irq_state interrupt.state_off
  simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun o : U64 => o.val = 224 + 8 * irq.val) ?_ fun o ho => ?_
  · refine WP.spec_bind P0.Consts.layout.ks.IRQ_STATE.spec fun b eb => ?_
    subst eb
    refine (WP.spec_ok _).2 ?_
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
  refine WP.spec_bind (obj.ks_set.spec s o v) fun s1 e1 => ?_
  subst e1
  have ho' : o.val < 223488 := by omega
  have h8 : o.val % 8 = 0 := by omega
  refine WP.spec_bind (hA.mask_irq a irq _) fun a1 _ => (WP.spec_ok _).2 ?_
  have w : WritesIn st s (L.wr s (wa (L.ksb s) o) v) (· = wa (L.ksb s) o) := writesIn_wr (ks_aligned q ho' h8)
  have hBw : ∀ b, b = wa (L.ksb s) o → b ∈ H.omega ∧ b ∉ H.frame := fun b e => e ▸
    ⟨hSg.ksΩ o ho' h8, fun hb' => by have := hSg.ks _ hb'; rw [ks_val q ho'] at this; omega⟩
  have hap' : ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    hap o (by omega) (by omega)
  have lvN : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s (L.wr s (wa (L.ksb s) o) v) :=
    LvF.ofCwN (LvC.of_blk h) w fun b _ hb => Or.inl (Or.inr (hBw b hb))
  obtain ⟨B', Y'⟩ := SysL.dfT (Ko := ∅) (Bw := (· = wa (L.ksb s) o)) hH hO h.bxi (Or.inr lvN)
    (fun _ h => absurd h (Set.notMem_empty _)) (fun b hb => Or.inl (hBw b hb))
    (fun x hx b h1 h2 e => hap' x hx (by rw [← e]; exact ⟨h1, h2⟩)) B Y (DFB.ofBw (LvC.of_blk h) w hBw)
    (B.ipc.keep (IbK.of_w q.tcbs w fun y hy e => ib_not_ks q hSg hy ho' h8 e))
  exact ⟨OSKeep.wr1 hO (ks_aligned q ho' h8) hap', B', Y'⟩

/-! ## `invoke_irq_control` and the decode's steps -/

set_option maxHeartbeats 2000000 in
/-- **`invoke_irq_control` keeps `SysL ∧ SymL`** (module docstring): the IRQ-state write, then `sysLI`. -/
theorem interrupt.invoke_irq_control.sysL (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) {s : S} (a : A) {irq y x : U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hap : IrqStApart OS (L.ksb s)) (hi : irq.val < 5376) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hx : x ∈ OS) (hsc : capA st s x = .IrqControl) (hy : y ∈ OS) (hy0 : capA st s y = .Null)
    (hyB : y ∉ BufS H.tcbs) (hyE : y ∉ EptS H.tcbs) (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) :
    interrupt.invoke_irq_control st ar s a irq y x ⦃ r => SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ := by
  unfold interrupt.invoke_irq_control
  refine WP.spec_bind (interrupt.set_irq_state.sysL hA hH hO a _ irq h hap hi B Y) ?_
  rintro ⟨s1, a1⟩ ⟨h1, k1, B1, Y1⟩
  try simp only [uncurry_apply_pair]
  unfold cdt.insert
  rw [capA_eq, bind_ok, k1.capA hx, hsc]
  obtain ⟨z, hz, hcz⟩ := hcd
  refine WP.spec_bind (cdt.insert_with_cap.sysLI hH hO h1.bxi B1 Y1 hx hy (OSOK.canon hO hW hy)
    (by rw [k1.capA hx]; exact hsc) (by rw [k1.capA hy]; exact hy0) hyB hyE ⟨z, hz, by rw [k1.capA hz]; exact hcz⟩)
    fun s2 h2 => (WP.spec_ok _).2 h2

/-- `ensure_empty_slot`: on success the slot is `Null`. -/
theorem cdt.ensure_empty_slot.nullS (s : S) (y : U64) :
    cdt.ensure_empty_slot st s y ⦃ r => r = .Ok () → capA st s y = .Null ⦄ := by
  unfold cdt.ensure_empty_slot
  rw [capA_eq, bind_ok]
  by_cases h : capA st s y = .Null
  · rw [h, is_null_t, bind_ok]; exact (WP.spec_ok _).2 fun _ => rfl
  · rw [is_null_f h, bind_ok]; exact (WP.spec_ok _).2 fun e => by cases e

/-- `extra0`: a returned cap is held by a nonzero extra slot. -/
theorem interrupt.extra0.held (s : S) (extra : Aeneas.Std.Array obj.Slot 3#usize) :
    interrupt.extra0 st s extra ⦃ o => ∀ c, o = some c → ∃ x ∈ extra.val, x ≠ 0#u64 ∧ capA st s x = c ⦄ := by
  unfold interrupt.extra0
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_
  have hmem : sl ∈ extra.val := hsl ▸ List.getElem_mem hl0
  simp only [obj.Slot.is_null, bind_ok]
  split
  · exact (WP.spec_ok _).2 fun _ e => by cases e
  rename_i h0
  rw [capA_eq, bind_ok]
  exact (WP.spec_ok _).2 fun c e => ⟨sl, hmem, by simpa using h0, by cases e; rfl⟩

/-- The target slot of a held root: in `OS`, a slot of a held CNode cap, off `BufS` and `EptS`. -/
theorem lookup_tgt_irq {Rp Nt : Set U64} (hH : HeapOK H) {s : S}
    (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hC : CnOmega st H OS s) (c : capability.Cap)
    (hc : RootOK OS c) (hh : Held st OS s c) (i d : U64) :
    cspace.lookup_target_slot st s c i d ⦃ r => ∀ x, r = .Ok x →
      x ∈ OS ∧ SlotCov st OS s x ∧ x ∉ BufS H.tcbs ∧ x ∉ EptS H.tcbs ⦄ :=
  WP.spec_mono (WP.spec_and (WP.spec_and (lookup_tgt_cov hT c hc hh i d) (lookup_tgt_inB hH hT hC c hc hh i d))
    (lookup_op_inE hH hT hC false c hc hh i d)) fun _ ⟨⟨h1, h2⟩, h3⟩ x e =>
      ⟨(h1 x e).1, (h1 x e).2, (h2 x e).2, (h3 x e).2⟩

/-- A slot of a held CNode cap is `CovZ`-covered (MdbCovL's `SlotCov.covC`). -/
theorem SlotCov.covZ {Rp Nt : Set U64} (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hT : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hm : MdbST st OS s) {y : U64} (hy : y ∈ OS)
    (h : SlotCov st OS s y) : ∃ z ∈ OS, CovZ (capA st s z) y := by
  obtain ⟨z, hz, p, r, g, b, hc, hcv⟩ :=
    SlotCov.covC hO hm.reg (fun z hz p r g b h => (RootOK.of_slot hT hz (capA_eq s z)).2 p r g b h) hy h
  exact ⟨z, hz, by rw [hc]; exact CovZ.cnode hcv⟩

set_option maxHeartbeats 1000000 in
/-- **The caller's restart at the decode's state** keeps `SysL ∧ SymL`, `BlkOK`, every `OS` word and the state
block's base (MdbLiveX's `dfR` / `SysL.df`, MdbDfM's `DF.osk`). -/
theorem sched.set_thread_state.restartS {Rp Nt : Set U64} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 ∧ OSKeep st OS s s1 ∧
        L.ksb s1 = L.ksb s ∧ SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1 ⦄ := by
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  refine WP.spec_mono (sched.set_thread_state.dfR s (L.curW s) D.bxi.blk hct D.run) fun s1 ⟨h1, f1, l1⟩ => ?_
  have d : DF st H Cs (L.curW s) ∅ s s1 := DF.ofKL f1 l1 (tc_le _ _)
  exact ⟨h1, DF.osk P D.bxi hKo d, d.w.1, SysL.df P D.bxi D.run hKo B Y d⟩

/-! ## The IRQ control decode -/

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errL" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      error.illegal, error.truncated, error.range, error.invalid_cap, error.invalid_arg]
     exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)))

set_option hygiene false in
/-- The target slot's lookup from the extra cap `c` (held by a nonzero extra slot, `ho`) and its empty check. -/
local macro "tgtL" : tactic => `(tactic| (
  obtain ⟨x0, hx0m, hx00, hx0c⟩ := ho _ rfl
  have hx0 : x0 ∈ OS := P.ext x0 hx0m hx00
  refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn _ (RootOK.of_slot P.ty hx0 (by rw [capA_eq, hx0c]))
    ⟨x0, hx0, hx0c⟩ _ _) fun r hr => ?_
  rcases r with v | e
  swap
  · errL
  obtain ⟨hv, hvc, hvB, hvE⟩ := hr v rfl
  obtain ⟨z, hz, hcz⟩ := SlotCov.covZ P.os P.ty B.sys.stz.1.1 hv hvc
  simp only [irq_branch_ok, bind_ok]
  refine WP.spec_bind (cdt.ensure_empty_slot.nullS s v) fun r1 hr1 => ?_
  rcases r1 with _ | e
  swap
  · errL
  have hv0 := hr1 rfl
  simp only [irq_branch_ok, bind_ok]))

set_option hygiene false in
/-- The restart (at the decode's state) and the invocation, after an arch step `a1` (`hst`: the arch step). -/
local macro "invL" : tactic => `(tactic| (
  refine WP.spec_bind (sched.set_thread_state.restartS D P B Y) fun s1 ⟨h1, k1, kb1, B1, Y1⟩ => ?_
  refine WP.spec_bind (Pₘ := fun _ => True) (by a64triv) fun a1 _ => ?_
  refine WP.spec_bind (interrupt.invoke_irq_control.sysL hA P.heap P.os P.win a1 h1 (by rw [kb1]; exact hap) hi B1
    Y1 P.src (by rw [k1.capA P.src]; exact hsc) hv (by rw [k1.capA hv]; exact hv0) hvB hvE
    ⟨z, hz, by rw [k1.capA hz]; exact hcz⟩) ?_
  rintro ⟨s2, a2⟩ h2
  exact (WP.spec_ok _).2 h2))

/-- The decode's walk (QueueDecIrq's `gicR` with the `SysL` tail). -/
syntax "gicRL" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| gicRL) => `(tactic| first
      | (refine WP.spec_bind (layout.irq.of.lt _ hmx) fun irq hi => ?_
         refine WP.spec_bind (P0.interrupt.is_irq_active.p0 st s irq hS) fun b _ => ?_
         refine spec_ite (fun _ => ?_) (fun _ => ?_)
         · errL
         tgtL
         invL)
      | (refine WP.spec_bind (hM a) fun mx hmx0 => ?_
         refine spec_ite (fun hgt => ?_) (fun hgt => ?_)
         · errL
         have hmx := le1019_of hgt hmx0
         gicRL)
      | (refine spec_ite (fun _ => ?_) (fun _ => ?_) <;> gicRL)
      | (refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun _ _ => ?_; gicRL)
      | (refine WP.spec_bind (interrupt.extra0.held s extra) fun o ho => ?_
         rcases o with _ | c <;> gicRL)
      | (refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun _ _ => ?_; gicRL)
      | (refine WP.spec_bind (Pₘ := fun _ => True) (by a64triv) fun ⟨_, _, _⟩ _ => ?_; gicRL)
      | (refine WP.spec_bind (Pₘ := fun _ => True) (by a64triv) fun _ _ => ?_; gicRL)
      | errL)

set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control_msi` keeps `SysL ∧ SymL`** (`GetMSI`: the LPI `LPI_BASE + n`, `n < 256`). -/
theorem interrupt.decode_irq_control_msi.sysL (hA : P0.ArchTotal ar) {Rp Nt : Set U64} {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hap : IrqStApart OS (L.ksb s)) (hsc : capA st s slot = .IrqControl) (a : A) (len buf : U64) :
    interrupt.decode_irq_control_msi st ar s a len slot buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold interrupt.decode_irq_control_msi
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (interrupt.extra0.held s extra) fun o ho => ?_
  rcases o with _ | c
  · errL
  try dsimp only
  split
  swap
  · errL
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun n _ => ?_
  iterate 4
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun _ _ => ?_
  try simp only [lift, bind_ok]
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun cpu _ => ?_
  split
  · step as ⟨i1, _⟩
    errL
  rename_i hn
  have hn' : n.val < 256 := by simp only [layout.irq.NUM_LPIS, ge_iff_le, not_le] at hn; scalar_tac
  refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun nn _ => ?_
  split
  · errL
  refine WP.spec_bind P0.Consts.layout.irq.LPI_BASE.spec fun i2 ei2 => ?_
  subst ei2
  step as ⟨irq, eirq⟩
  have hi : irq.val < 5376 := by scalar_tac
  refine WP.spec_bind (P0.interrupt.is_irq_active.p0 st s irq hS) fun b _ => ?_
  split
  · errL
  tgtL
  refine WP.spec_bind (hA.msi_map a _ _ _ _) ?_
  rintro ⟨i3, a1⟩ _
  try simp only [uncurry_apply_pair]
  try dsimp only
  split
  · refine WP.spec_bind (sched.set_thread_state.restartS D P B Y) fun s1 ⟨h1, k1, kb1, B1, Y1⟩ => ?_
    refine WP.spec_bind (interrupt.invoke_irq_control.sysL hA P.heap P.os P.win a1 h1 (by rw [kb1]; exact hap) hi
      B1 Y1 P.src (by rw [k1.capA P.src]; exact hsc) hv (by rw [k1.capA hv]; exact hv0) hvB hvE
      ⟨z, hz, by rw [k1.capA hz]; exact hcz⟩) ?_
    rintro ⟨s2, a2⟩ h2
    exact (WP.spec_ok _).2 h2
  all_goals errL

set_option maxHeartbeats 4000000 in
/-- **`decode_irq_control` keeps `SysL ∧ SymL`** (module docstring; [P] `MaxSpi`). -/
theorem interrupt.decode_irq_control.sysL (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {Rp Nt : Set U64} {s : S}
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hap : IrqStApart OS (L.ksb s)) (hsc : capA st s slot = .IrqControl) (a : A) (lbl len buf : U64) :
    interrupt.decode_irq_control st ar s a lbl len slot buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold interrupt.decode_irq_control
  refine spec_ite (fun _ => ?_) (fun _ => ?_)
  · exact interrupt.decode_irq_control_msi.sysL hA D P B Y hap hsc a len buf
  rw [cur_thread_ok, bind_ok]
  gicRL

/-- **The IrqControl arm of `decode_invocation` keeps `SysL ∧ SymL`** ([P] `MaxSpi`). -/
theorem syscall.decode_invocation.irqCtl_sysL (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {Rp Nt : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .IrqControl extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hap : IrqStApart OS (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok .IrqControl) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .IrqControl blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact interrupt.decode_irq_control.sysL hA hM D P B Y hap (okinj ((capA_eq s slot).symm.trans hcap)) a lbl len buf

/-! ## ClearIRQHandler -/

set_option maxHeartbeats 2000000 in
/-- (gen 117) **`delete_one` of an IRQ-node slot keeps `SysL ∧ SymL`, `JV`, `VcCap`, empties the slot and keeps every
`OS` slot off the IRQ node** (gen 114's `irqL` proof, `irqL` its corollary) (from `DelR`): `Null` exits at once; a notification
(`IrqN`) is finalised (QueueZombieQ's `finXQG`, the loop field MdbLiveW's `DelS.fieldI` at `fin`, QueueZombieV's
`finL`: removable, `(Null, Null)`) and the slot emptied (QueueZombieS's `empty_slot.zs`, the field at `emp`); `SysL` out
of the field as in MdbLiveW's `cdt.delete.zqIGTsysL`. -/
theorem cdt.delete_one.irqLK {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A) {i : U64} (hi : i.val < 5376) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => (SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1) ∧
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.1 ∧ VcCap st Vc OS r.1 ∧
      capA st r.1 (irqSlotA (L.ksb s0) i) = .Null ∧
      ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → capA st r.1 y = capA st s y ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have E := I.del
  have B := R.sys
  have h := R.jv
  have hx := E.irq.1 i hi
  have hM := E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) I.fin I.tyk I.kl s
    (L.idleW s) (L.mem s (scA (L.idleW s)))
  unfold cdt.delete_one
  obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st (irqSlotA (L.ksb s0) i) s hS)
  rw [hc, bind_ok]
  have hnt : IrqNt c := R.irq i hi c hc
  refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 c)) fun bn hbn => ?_
  split
  · rename_i hbt
    have hc0 : c = .Null := by
      rcases hnt with ⟨n, b0, b1, b2, rfl⟩ | e
      · simp_all [capability.Cap.is_null]
      · exact e
    exact (WP.spec_ok _).2 ⟨⟨R.sys, R.sym⟩, R.jv, R.vc, by rw [capA_okZ hc, hc0], fun _ _ _ => rfl⟩
  have hnI : ∀ j, c ≠ .IrqHandler j := by
    rcases hnt with ⟨n, b0, b1, b2, rfl⟩ | rfl <;> intro j e <;> cases e
  refine WP.spec_bind (spec_eqv (P0.cdt.is_final_capability_with_cap.p0 st s _ c hS)) fun fin hfe => ?_
  rw [← fc_eq_fco ar s a fin hnI]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (finXQG E.arch E.os E.sca E.vc E.vr I.fin I.tyk h E.irq R.irq R.ty
    h.ksb hx hc (zq_irqNt hnt) a fin) (hM.fin s a _ c fin h
    ⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨R.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt rfl rfl).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩ hx hc ⟨zq_irqNt hnt, R.ty, R.irq⟩ hfe.1))
    (finL E.arch E.os E.sca E.vc h hx hc (zl_irqNt hnt) a fin)) ?_
  rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨⟨-, h2, k2, -, j2, sc2, -⟩, m2, -, e2⟩, e0, -⟩
  simp only [Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  simp only at h2 k2 j2 sc2 m2 e2 ⊢
  refine WP.spec_mono (WP.spec_and (cdt.empty_slot.zs E.arch E.os E.vc h2 hx (Or.inl rfl) E.irqSt)
    (hM.emp s2 a2 _ _ h2 m2 hx (Or.inl rfl) (e2 rfl))) ?_
  rintro ⟨s3, a3⟩ ⟨⟨j3, ck3, n3, i3, k3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨m, v⟩, ln⟩, bi⟩, ci⟩, ct⟩, fo⟩, ep⟩, ia⟩⟩
  have i3' : L.idleW s3 = L.idleW s := i3.trans j2
  have hiT : L.idleW s ∈ H.tcbs := by rw [← j2]; exact h2.idleT
  have is3 : L.mem s3 (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) := (k3 _ hiT).trans sc2
  have hc3 : ∀ y ∈ OS, y ≠ irqSlotA (L.ksb s0) i → capA st s3 y = capA st s2 y := fun y hy hne =>
    capA_okZ ((ck3.cap hy hne).trans (capA_eq s2 y))
  refine ⟨⟨⟨B.sys.fin E.heap h j3 E.ub m, ln, v.vr, v.ly, bi.cn, bi.bh, ci.idP.idle i3' is3, ci.scP,
    CtOff.ks j3.ksb ct, FrOff.ks j3.ksb fo, ep, ia⟩, v.sym⟩, j3,
    (R.vc.oka (VcCapP.null Vc) (VcCapP.zombie Vc) k2).emptied (VcCapP.null Vc) hc3 (capA_okZ n3), capA_okZ n3,
    fun y hy hI => ?_⟩
  have hne : y ≠ irqSlotA (L.ksb s0) i := fun e => hI ⟨i, hi, e⟩
  rw [hc3 y hy hne]
  rcases k2 y hy with e | ⟨hI', -⟩
  · exact capA_okZ (e.trans (capA_eq s y))
  · exact absurd hI' hI

set_option maxHeartbeats 2000000 in
/-- **`delete_one` of an IRQ-node slot keeps `SysL ∧ SymL`** (from `DelR`; gen 117: `irqLK`'s corollary). -/
theorem cdt.delete_one.irqL {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A) {i : U64} (hi : i.val < 5376) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ :=
  WP.spec_mono (cdt.delete_one.irqLK I R a hi) fun _ h => h.1

set_option maxHeartbeats 2000000 in
/-- **IRQ handler `ClearIRQHandler` keeps `SysL ∧ SymL`** (`DelIn`; the handler's IRQ below 5376, `hi`): the caller's
restart (MdbDelIn's `tcb.restart_caller.delR`), then `delete_one` of the IRQ-node slot (`cdt.delete_one.irqL`). -/
theorem interrupt.decode_irq_handler.clearL {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl irq : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler)
    (hi : irq.val < 5376) :
    interrupt.decode_irq_handler st ar s a lbl irq extra ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  unfold interrupt.decode_irq_handler
  rw [cur_thread_ok, bind_ok]
  subst hl
  rw [if_neg (by simp [fl4_abi.label.IRQAckIRQ, fl4_abi.label.IRQClearIRQHandler]),
    if_neg (by simp [fl4_abi.label.IRQSetIRQHandler, fl4_abi.label.IRQClearIRQHandler]), if_pos rfl, ← er]
  refine WP.spec_bind (tcb.restart_caller.delR I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s))
    fun s1 ⟨_, R1⟩ => ?_
  refine WP.spec_bind (interrupt.irq_slot.val s1 irq) fun isl e => ?_
  rw [e, R1.jv.ksb]
  refine WP.spec_bind (cdt.delete_one.irqL I R1 a hi) ?_
  rintro ⟨s2, a2⟩ h2
  exact (WP.spec_ok _).2 h2

/-- **The IrqHandler arm of `decode_invocation` at ClearIRQHandler keeps `SysL ∧ SymL`** (`DelIn`, `hi`). -/
theorem syscall.decode_invocation.irqClear_sysL {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {irq : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.IrqHandler irq) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.IRQClearIRQHandler) (hi : irq.val < 5376)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.IrqHandler irq) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  exact WP.spec_mono (interrupt.decode_irq_handler.clearL I D P B Y a hl hi) fun r d => by
    obtain ⟨_, s', a'⟩ := r
    exact d

/-! ## The decode top -/

/-- **The `decode_invocation` arms of `armLD4`** (module docstring): `DecArmLD3`, (gen 114) IRQ control (every
label) and IRQ handler ClearIRQHandler. -/
def DecArmLD4 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD3 cap lbl ∨ cap = .IrqControl ∨ ∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQClearIRQHandler

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD4` arm** (module docstring): MdbIpcBuf's `armLD3`
on the `DecArmLD3` arms (`armLD3` byte-identical, the ruled fallback); IRQ control under QueueDecIrq's [P] `MaxSpi`
with `DelIn`'s `IrqStApart`; ClearIRQHandler over `DelIn`, its IRQ below 5376 (`hIq`, QueueDecIrq's [P]
`IrqPlace.irq` as a case fact). -/
theorem syscall.decode_invocation.armLD4 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD4 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq → lbl = fl4_abi.label.IRQClearIRQHandler → irq.val < 5376)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | rfl | ⟨irq, rfl, hl⟩
  · exact syscall.decode_invocation.armLD3 hA D P B Y hcap hfm hSA I a hc hrv hIB len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.irqCtl_sysL hA hM D P B Y I.del.irqSt hcap a lbl len blk call don
      fp buf) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩
  · exact WP.spec_mono (syscall.decode_invocation.irqClear_sysL I D P B Y a hl (hIq irq rfl hl) len blk call don fp
      buf) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
