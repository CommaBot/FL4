/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the IRQ control issue arms' spec decode** (`IRQIssueIRQHandler`,
`ARMIRQIssueIRQHandlerTrigger`, `…TriggerCore`, `…MSI`), the spec side of `InvSpecA` for `IrqScopeA`'s issue
constructors (`IrqScopeA.invSpecA` in `P3/Stage3InvSpecL1IrqA`).

* `irqOf_bvA`: FL4's `layout::irq::of` of an SPI/banked interrupt is the spec's `fl4IrqOf`.
* `extra0_exA`, `JSyscallA.irqTargetA`: the issue's extra CNode cap is the front end's first extra cap, and the spec's
  `fl4IrqTarget` (IRQ inactive, `lookupTargetSlot`, `ensureEmpty`) returns the destination slot the decode found.
* `IrqCtlArm.invSpecA`: `InvSpecA` from the spec decode's outcome.

Named premises: [P] `IrqPlatA` (the platform's `max_spi` is the spec platform's). The kernel's node count is not a
premise: it is read from the record (`JStage3A.domOK`'s `nodes`, `NdOKA.nodesGet`; record edit F1). New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecL1IrqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- **[P] The IRQ control decode's platform constant is the spec platform's**: `Arch::max_spi`. (The kernel's node
count word `NUM_NODES` is a store word, read from the record's `domOK`, not a premise: a `∀`-over-store-states
premise on a memory word is unsatisfiable, record edit F1.) -/
structure IrqPlatA {S A : Type} (st : machine.Store S) (ar : machine.Arch A) : Prop where
  maxSpi : ∀ a, ar.max_spi a ⦃ m => m.bv = fl4A64Platform.maxSpi ⦄

/-- An IRQ number word, truncated to the spec's IRQ width. -/
theorem ucast_irqA {w : U64} {v : Word} (h : w.bv = v) : ucast irqLen v = BitVec.ofNat 13 w.val := by
  subst h
  show BitVec.setWidth 13 w.bv = BitVec.ofNat 13 w.bv.toNat
  simp [BitVec.ofNat_toNat]

/-- **FL4's `irq::of` of an SPI or banked interrupt is the spec's `fl4IrqOf`.** -/
theorem layout.irq.of.bvA {id : U64} (cpu : U64) (h : id.val ≤ 1019) :
    layout.irq.of id cpu ⦃ i => i.bv = fl4IrqOf id.bv cpu.bv ⦄ := by
  unfold layout.irq.of
  have h1 : ¬ (id >= layout.irq.LPI_ID_BASE) := by
    simp only [layout.irq.LPI_ID_BASE, ge_iff_le, not_le]; scalar_tac
  rw [if_neg h1]
  have hs1 : ¬ (id.bv ≥ fl4LpiIdBase) := by
    intro hh
    have := BitVec.le_def.1 hh
    have h8 : fl4LpiIdBase.toNat = 8192 := rfl
    have : id.bv.toNat = id.val := rfl
    omega
  unfold fl4IrqOf
  rw [if_neg hs1]
  by_cases h2 : id < layout.irq.NUM_BANKED
  · rw [if_pos h2]
    have hb : id.bv < fl4NumBanked := by
      simp only [layout.irq.NUM_BANKED] at h2
      rw [BitVec.lt_def]
      have h32 : fl4NumBanked.toNat = 32 := rfl
      have : id.bv.toNat = id.val := rfl
      scalar_tac
    rw [if_pos hb]
    simp only [layout.irq.NUM_BANKED, layout.irq.BANKED_CORES, layout.irq.BANKED_BASE] at h2 ⊢
    step as ⟨q, hq⟩
    simp only [lift, bind_ok]
    refine (WP.spec_ok _).2 ?_
    have hq' : q.val = cpu.val % 128 := by scalar_tac
    apply BitVec.eq_of_toNat_eq
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    have hc : cpu.bv.toNat = cpu.val := rfl
    have hi : id.bv.toNat = id.val := rfl
    have h2' : id.val < 32 := by scalar_tac
    have hqb : q.val < 128 := by omega
    have e1 : (fl4BankedBase).toNat = 1024 := rfl
    have e2 : (fl4BankedCores).toNat = 128 := rfl
    have e3 : (fl4NumBanked).toNat = 32 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_umod, e1, e2, e3, hc, hi]
    omega
  · rw [if_neg h2]
    have hb : ¬ id.bv < fl4NumBanked := by
      intro hh
      apply h2
      simp only [layout.irq.NUM_BANKED]
      have := BitVec.lt_def.1 hh
      have h32 : fl4NumBanked.toNat = 32 := rfl
      have : id.bv.toNat = id.val := rfl
      scalar_tac
    rw [if_neg hb]
    exact (WP.spec_ok _).2 rfl

/-- **The first extra slot's cap**, from the decoder's `extra0` (the slot is non-empty). -/
theorem extra0_exA {S : Type} {st : machine.Store S} [L : LawfulStore st] {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {root : capability.Cap}
    (he : interrupt.extra0 st s extra = ok (some root)) :
    exAtA extra 0 ≠ 0#u64 ∧ root = capA st s (exAtA extra 0) := by
  unfold interrupt.extra0 at he
  obtain ⟨x, hx, he⟩ := bind_eq_ok he
  obtain ⟨b, hb, he⟩ := bind_eq_ok he
  have hx' : x = exAtA extra 0 := okinj (hx.symm.trans (exAtA_idx0 extra))
  subst hx'
  unfold obj.Slot.is_null at hb
  have hb' : b = decide (exAtA extra 0 = 0#u64) := (okinj hb).symm
  by_cases h0 : exAtA extra 0 = 0#u64
  · rw [hb', decide_eq_true h0, if_pos rfl] at he
    cases okinj he
  · rw [hb', decide_eq_false h0] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    rw [capA_eq, bind_ok] at he
    exact ⟨h0, (Option.some.inj (okinj he)).symm⟩


/-- A U64 comparison against a constant, as a bit-vector one. -/
theorem not_ge_bvA {x y : U64} {w : Word} (hw : y.bv = w) (h : ¬ x ≥ y) : ¬ x.bv ≥ w := by
  intro hh
  apply h
  subst hw
  show y ≤ x
  rw [UScalar.le_equiv]
  exact BitVec.le_def.1 hh

theorem not_gt_bvA {x m : U64} {w : Word} (hw : m.bv = w) (h : ¬ x > m) : ¬ x.bv > w := by
  intro hh
  apply h
  subst hw
  show m < x
  rw [UScalar.lt_equiv]
  exact BitVec.lt_def.1 hh

theorem bne_decideA (t : U64) : (t != 0#u64) = decide (t.bv ≠ (0 : Word)) := by
  by_cases h : t = 0#u64
  · subst h; rfl
  · have h1 : (t != 0#u64) = true := by simp [bne_iff_ne, h]
    have h2 : t.bv ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by
      have := congrArg BitVec.toNat e
      simpa using this))
    rw [h1]; exact (decide_eq_true h2).symm


/-- **The spec's MSI decode accepts** (with the `.ok` answer of the nondeterministic ITS backend). -/
theorem decMsi_memA {σ : State Unit} {n device event index d cpu : Data} (rest : List Data) {src dest : CslotPtr}
    {cap : Cap} (caps : List Cap) (hn : ¬ n ≥ fl4NumLpis) (hcpu : ¬ cpu.toNat ≥ fl4A64Platform.numNodes)
    (ht : (fl4IrqTarget (Z := Unit) (ucast irqLen (fl4LpiBase + n)) cap index (d &&& 0xff)).run σ =
      ({(.ok dest, σ)}, False)) :
    (.ok (Fl4IrqControlInvocation.msi (ucast irqLen (fl4LpiBase + n)) dest src device event cpu), σ) ∈
      ((decodeFl4IrqMsi (Z := Unit) (n :: device :: event :: index :: d :: cpu :: rest) src (cap :: caps)).run σ).1 := by
  have hl : (n :: device :: event :: index :: d :: cpu :: rest).length ≥ 6 ∧ (cap :: caps).length ≥ 1 :=
    ⟨by simp, by simp⟩
  unfold decodeFl4IrqMsi
  rw [if_pos hl]
  simp only [the, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Fl4Spec.NonDetE.whenE,
    hn, hcpu, ↓reduceIte, ndE_pure_bindD]
  rw [run_bind_okD ht]
  rw [ExceptT.run_bind]
  exact mem_bindA.2 ⟨(.ok Fl4MsiAnswer.ok, σ), (by
      unfold Fl4Spec.NonDetE.liftE
      rw [ExceptT.run_lift]
      exact ⟨(Fl4MsiAnswer.ok, σ), ⟨Set.mem_univ _, rfl⟩, rfl⟩), Set.mem_singleton _⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The issue's spec target** (module docstring). -/
theorem JSyscallA.irqTargetA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {excaps : List (Cap × CslotPtr)}
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {root : capability.Cap} {dest index depth irq : U64}
    (he : interrupt.extra0 st s extra = ok (some root))
    (hslot : cspace.lookup_target_slot st s root index depth = ok (.Ok dest))
    (hempty : cdt.ensure_empty_slot st s dest = ok (.Ok ()))
    (hactive : interrupt.is_irq_active st s irq = ok false) (hirq : irq.val < 5376)
    {sd : CslotPtr} (hAd : AbsSlotA Z.th sd) (hsd : cslotAddrA sd = dest) :
    ∃ cp sl0 erest, excaps = (cp, sl0) :: erest ∧
      (fl4IrqTarget (Z := Unit) (BitVec.ofNat 13 irq.val) cp index.bv depth.bv).run σ = ({(.ok sd, σ)}, False) := by
  obtain ⟨hn0, hroot⟩ := extra0_exA he
  obtain ⟨cp, sl0, erest, hexc, hsl0, hab0, hrel0⟩ := exCap0A hx (exAtA_idx0 extra) hn0
  refine ⟨cp, sl0, erest, hexc, ?_⟩
  have hrelR : CapRelA root cp := by rw [hroot]; rw [capAtA_eq] at hrel0; exact hrel0
  have hv : CapValidA Z.th root := by
    have h := J.j.1.cv (exAtA extra 0) (by rw [← hsl0]; exact hab0.isSlot J.j.1.place)
    rw [capAtA_eq] at h
    rw [hroot]; exact h
  unfold cspace.lookup_target_slot at hslot
  have hl := lookup_slot_for_cnode_op_refinesA (L := L) Z.th s σ J.j.1.st J.j.1.cv false root cp hrelR hv index depth
  obtain ⟨e1, he1, hrel⟩ := post_of_okA hl hslot
  cases e1 with
  | error _ => exact hrel.elim
  | ok dsl =>
    obtain ⟨hd, pd, hpd1, hpd, -⟩ := hrel
    have edsl : dsl = sd := cslotAddrA_inj J.j.1.place ⟨pd, hpd1, Or.inl hpd⟩ hAd (hd.symm.trans hsd.symm)
    subst edsl
    obtain ⟨sd', pd', d1, d2, d3, hdn, -⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have hdn' : capA st s (cslotAddrA dsl) = .Null := by rw [← hd]; exact hdn
    obtain ⟨ad, hcad, hgd⟩ := J.j.1.st.slot_capA hpd1 hpd
    replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
    have hadn : ad = .nullCap := by
      have h := hcad.2; rw [hdn'] at h; exact h.symm
    have hee := ensureEmpty_runA dsl σ hgd
    rw [if_pos hadn] at hee
    have hact : isIrqActive (Z := Unit) (BitVec.ofNat 13 irq.val) σ = ({(false, σ)}, False) :=
      (post_of_okA (irqActive_refinesA (st := st) (s := s) (irq := irq) J.j.1.irq hirq) hactive :)
    have hlt : (lookupTargetSlot (Z := Unit) cp (dataToCptr index.bv) (unat depth.bv)).run σ =
        ({(.ok dsl, σ)}, False) := he1
    unfold fl4IrqTarget
    rw [run_bind_okD (run_liftEA hact)]
    simp only [Fl4Spec.NonDetE.whenE, Bool.false_eq_true, ↓reduceIte, ndE_pure_bindD]
    rw [run_bind_okD hlt, run_bind_okD hee]
    rfl

/-- **An IRQ control issue arm's `InvSpecA`**, from the spec decode's outcome `ii` (module docstring). -/
theorem IrqCtlArm.invSpecA {call blk don : Bool} {ii : Fl4IrqControlInvocation} {σ σ1 σ' : State Unit}
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} {cptr : CapRef} (hc : c = .irqControlCap)
    (hdec : (.ok (Fl4Invocation.invokeIRQControl ii), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hper : (.ok (), σ') ∈ ((invokeFl4IrqControl (Z := Unit) ii).run σ1).1) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  refine ⟨.invokeIRQControl ii, σ1, ?_, hset, ?_, fun h => by first | cases h | simp_all⟩
  · exact hdec
  · unfold PerfSpecA
    rw [if_pos rfl]
    refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
    have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeIRQControl ii) =
        (do invokeFl4IrqControl (Z := Unit) ii
            Fl4Spec.NonDetE.returnOk ([] : List Data) : PMonad Unit (List Data)) := by
      cases blk <;> cases call <;> cases don <;> rfl
    rw [run]
    exact perform_thenNilA hper

/-- The spec's IRQ control decode does not read the `CapRef`, the buffer, `calling`, or the extra caps' slots. -/
theorem dec_irqCtl_eqA (call : Bool) (lab : Data) (args : List Data) (cptr : CapRef) (sl : CslotPtr)
    (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) :
    fl4DecodeInvocation (Z := Unit) call false lab args cptr sl .irqControlCap excaps buffer =
    fl4DecodeInvocation (Z := Unit) false false lab args [] sl .irqControlCap (excaps.map fun p => (p.1, sl)) none := by
  unfold fl4DecodeInvocation
  dsimp only
  rw [List.map_map]
  rfl

end

end

end Fl4ProofsA64.P3
