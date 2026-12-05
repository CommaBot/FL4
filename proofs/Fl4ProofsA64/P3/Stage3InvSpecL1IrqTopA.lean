/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the IRQ group's `InvSpecA`** (`IrqScopeA.invSpecA`: the handler arms of
`P3/Stage3InvSpecL1IrqA` and the four IRQ control issue arms), and **`DispScopeA.invSpecA`**: the assembly over every
dispatch group (`DispScope4A.invSpecA` for Plan B's four, the Lift 1 groups' for the five).

Each issue arm: the front end's args are FL4's `syscall_arg`s (`ArgsLabA`), the first extra cap is the root CNode
(`JSyscallA.irqTargetA`), the spec's IRQ is `fl4IrqOf` of the id (`layout.irq.of.bvA`), and the spec decoder's checks
are FL4's (`IrqPlatA`: `max_spi`; the node count is the record's `domOK.nodes`).

Named premises: those of the arms (`IrqScopeA.sound`), [P] `IrqPlatA`. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecL1CtlA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **The IRQ group's `InvSpecA`** (module docstring). -/
theorem IrqScopeA.invSpecA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hP : IrqPlatA st ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : IrqScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ lbl len slot blk call don fp buf
      extra Out)
    {info : msginfo.MessageInfo} (hlI : lbl = info.label) (hlnI : len = msgLenA info buf)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  by_cases hH : lbl = fl4_abi.label.IRQAckIRQ ∨ lbl = fl4_abi.label.IRQClearIRQHandler ∨
      lbl = fl4_abi.label.IRQSetIRQHandler
  · exact IrqScopeA.handlerInvSpecA (hCnt := hCnt) hA hM hPl J hfm h hH hlI hd hOut hdone F hc hx B cptr
  have hdn : r = .Ok () → done = true := fun e => by
    rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
    · exact h2
    · rw [e] at h2; cases h2
  have hlab := B.1
  obtain ⟨-, argsU, hae, hlenA, hargs⟩ := B
  subst hae
  cases h with
  | issuePlain hv hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root id index depth max irq dest he hlen h0
      h1 h2 hm hi hnum hactive hslot hempty ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn0, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨s3, a3, σ1, σ3, hd', -, -, -, -⟩ := J.irqIssuePlainA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOf_ltA hM hm hi hnum)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn0 hpdn
      (irqIssuePlain_acceptA he hlen h0 h1 h2 hm hi hnum hactive hslot hempty)
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hd'))).1
    have hdt := hdn hr
    subst hdt
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA .IrqControl c := by rw [← hcap]; exact hc.2
    have ec : c = .irqControlCap := (show absCapA .IrqControl = c from hc2).symm
    subst ec
    have hss' : ss = sl := cslotAddrA_inj J.j.1.place hAs F.habs (hss.trans F.hslot)
    subst hss'
    have h3 : 3 ≤ argsU.length := by
      have h3' : (3#u64 : U64).val ≤ len.val := by scalar_tac
      rw [hlnI, hlenA] at h3'
      simpa using h3'
    obtain ⟨y0, y1, y2, rest, rfl⟩ : ∃ y0 y1 y2 rest, argsU = y0 :: y1 :: y2 :: rest := by
      match argsU, h3 with
      | y0 :: y1 :: y2 :: rest, _ => exact ⟨y0, y1, y2, rest, rfl⟩
    have e0 : id = y0 := (okinj ((hargs 0#u64 y0 rfl).symm.trans h0)).symm
    have e1' : index = y1 := (okinj ((hargs 1#u64 y1 rfl).symm.trans h1)).symm
    have e2' : depth = y2 := (okinj ((hargs 2#u64 y2 rfl).symm.trans h2)).symm
    subst e0 e1' e2'
    obtain ⟨cp, sl0, erest, hexc, ht⟩ := J.irqTargetA hx hext he hslot hempty hactive (irqOf_ltA hM hm hi hnum) hAd hsd
    subst hexc
    have hmx : max.bv = fl4A64Platform.maxSpi := post_of_okA (P := fun m : U64 => m.bv = fl4A64Platform.maxSpi) (hP.maxSpi a) hm
    have hmax : ¬ id.bv > fl4A64Platform.maxSpi := not_gt_bvA hmx hi
    have hle : id.val ≤ 1019 := le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm)
    have hirqbv : irq.bv = fl4IrqOf id.bv 0 := post_of_okA (P := fun i : U64 => i.bv = fl4IrqOf id.bv (0#u64).bv) (layout.irq.of.bvA 0#u64 hle) hnum
    have hu := ucast_irqA hirqbv
    have hlabB : mi.miLabel = (fl4_abi.label.IRQIssueIRQHandler).bv := by rw [hlab, ← hlI]
    have hdecr := irqIssuePlain_specA (σ := σ) (src := ss) (dest := sd) (cap := cp) (id := id.bv)
      (index := index.bv) (depth := depth.bv) (rest.map UScalar.bv) (erest.map fun p => (p.1, ss)) hmax
      (by rw [hu]; exact ht)
    rw [hu] at hdecr
    refine IrqCtlArm.invSpecA (ii := .spec (.irqControl (BitVec.ofNat 13 irq.val) sd ss)) rfl ?_ e1 e2
    rw [dec_irqCtl_eqA, hlabB]
    have hdecr' : (fl4DecodeInvocation (Z := Unit) false false (fl4_abi.label.IRQIssueIRQHandler).bv
        (((id :: index :: depth :: rest).map UScalar.bv)) [] ss .irqControlCap
        (((cp, sl0) :: erest).map fun p => (p.1, ss)) none).run σ =
        ({(.ok (Fl4Invocation.invokeIRQControl (.spec (.irqControl (BitVec.ofNat 13 irq.val) sd ss))), σ)}, False) :=
      hdecr
    rw [hdecr']
    exact rfl
  | issueTrigger hv hK hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root id trigger index depth max irq dest
      he hlen h0 h1 h2 h3 hm hi hspi hnum hactive hslot hempty ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn0, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨a1, hcfg, -⟩ := spec_existsA (hA.configure_irq a irq (trigger != 0#u64) 0#u64)
    obtain ⟨s3, a3, σ1, σ3, hd', -, -, -, -⟩ := J.irqIssueRoutedA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOf_ltA hM hm hi hnum)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn0 hpdn hK hcfg
      (irqTrigger_acceptA he hlen h0 h1 h2 h3 hm hi hspi hnum hactive hslot hempty)
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hd'))).1
    have hdt := hdn hr
    subst hdt
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA .IrqControl c := by rw [← hcap]; exact hc.2
    have ec : c = .irqControlCap := (show absCapA .IrqControl = c from hc2).symm
    subst ec
    have hss' : ss = sl := cslotAddrA_inj J.j.1.place hAs F.habs (hss.trans F.hslot)
    subst hss'
    have h4 : 4 ≤ argsU.length := by
      have h4' : (4#u64 : U64).val ≤ len.val := by scalar_tac
      rw [hlnI, hlenA] at h4'
      simpa using h4'
    obtain ⟨y0, y1, y2, y3, rest, rfl⟩ : ∃ y0 y1 y2 y3 rest, argsU = y0 :: y1 :: y2 :: y3 :: rest := by
      match argsU, h4 with
      | y0 :: y1 :: y2 :: y3 :: rest, _ => exact ⟨y0, y1, y2, y3, rest, rfl⟩
    have e0 : id = y0 := (okinj ((hargs 0#u64 y0 rfl).symm.trans h0)).symm
    have e1' : trigger = y1 := (okinj ((hargs 1#u64 y1 rfl).symm.trans h1)).symm
    have e2' : index = y2 := (okinj ((hargs 2#u64 y2 rfl).symm.trans h2)).symm
    have e3' : depth = y3 := (okinj ((hargs 3#u64 y3 rfl).symm.trans h3)).symm
    subst e0 e1' e2' e3'
    obtain ⟨cp, sl0, erest, hexc, ht⟩ := J.irqTargetA hx hext he hslot hempty hactive (irqOf_ltA hM hm hi hnum) hAd hsd
    subst hexc
    have hmx : max.bv = fl4A64Platform.maxSpi := post_of_okA (P := fun m : U64 => m.bv = fl4A64Platform.maxSpi) (hP.maxSpi a) hm
    have hmax : ¬ id.bv > fl4A64Platform.maxSpi := not_gt_bvA hmx hi
    have hspi' : ¬ id.bv < 32 := by
      intro hh
      apply hspi
      show id < layout.irq.SPI_MIN
      rw [UScalar.lt_equiv]
      have := BitVec.lt_def.1 hh
      simp only [layout.irq.SPI_MIN]
      have e32 : (32 : Word).toNat = 32 := rfl
      have : id.bv.toNat = id.val := rfl
      scalar_tac
    have hle : id.val ≤ 1019 := le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm)
    have hirqbv : irq.bv = fl4IrqOf id.bv 0 := post_of_okA (P := fun i : U64 => i.bv = fl4IrqOf id.bv (0#u64).bv) (layout.irq.of.bvA 0#u64 hle) hnum
    have hu := ucast_irqA hirqbv
    have hlabB : mi.miLabel = (fl4_abi.label.ARMIRQIssueIRQHandlerTrigger).bv := by rw [hlab, ← hlI]
    have hdecr := irqTrigger_specA (σ := σ) (src := ss) (dest := sd) (cap := cp) (id := id.bv)
      (trigger := trigger.bv) (index := index.bv) (depth := depth.bv) (rest.map UScalar.bv)
      (erest.map fun p => (p.1, ss)) hmax hspi' (by rw [hu]; exact ht)
    rw [hu] at hdecr
    refine IrqCtlArm.invSpecA (ii := .triggerCore (BitVec.ofNat 13 irq.val) sd ss (trigger != 0#u64)
      (0#u64 : U64).bv) rfl ?_ e1 e2
    rw [dec_irqCtl_eqA, hlabB, bne_decideA]
    have hdecr' : (fl4DecodeInvocation (Z := Unit) false false (fl4_abi.label.ARMIRQIssueIRQHandlerTrigger).bv
        (((id :: trigger :: index :: depth :: rest).map UScalar.bv)) [] ss .irqControlCap
        (((cp, sl0) :: erest).map fun p => (p.1, ss)) none).run σ =
        ({(.ok (Fl4Invocation.invokeIRQControl (.triggerCore (BitVec.ofNat 13 irq.val) sd ss
          (decide (trigger.bv ≠ (0 : Word))) (0#u64 : U64).bv)), σ)}, False) := hdecr
    rw [hdecr']
    exact rfl
  | issueTriggerCore hv hK hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root id trigger index depth cpu max
      nodes irq dest he hlen h0 h1 h2 h3 h4 hm hi hnodes hcpu hnum hactive hslot hempty ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn0, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨a1, hcfg, -⟩ := spec_existsA (hA.configure_irq a irq (trigger != 0#u64) cpu)
    obtain ⟨s3, a3, σ1, σ3, hd', -, -, -, -⟩ := J.irqIssueRoutedA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOf_ltA hM hm hi hnum)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn0 hpdn hK hcfg
      (irqTriggerCore_acceptA he hlen h0 h1 h2 h3 h4 hm hi hnodes hcpu hnum hactive hslot hempty)
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hd'))).1
    have hdt := hdn hr
    subst hdt
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA .IrqControl c := by rw [← hcap]; exact hc.2
    have ec : c = .irqControlCap := (show absCapA .IrqControl = c from hc2).symm
    subst ec
    have hss' : ss = sl := cslotAddrA_inj J.j.1.place hAs F.habs (hss.trans F.hslot)
    subst hss'
    have h5 : 5 ≤ argsU.length := by
      have h5' : (5#u64 : U64).val ≤ len.val := by scalar_tac
      rw [hlnI, hlenA] at h5'
      simpa using h5'
    obtain ⟨y0, y1, y2, y3, y4, rest, rfl⟩ : ∃ y0 y1 y2 y3 y4 rest,
        argsU = y0 :: y1 :: y2 :: y3 :: y4 :: rest := by
      match argsU, h5 with
      | y0 :: y1 :: y2 :: y3 :: y4 :: rest, _ => exact ⟨y0, y1, y2, y3, y4, rest, rfl⟩
    have e0 : id = y0 := (okinj ((hargs 0#u64 y0 rfl).symm.trans h0)).symm
    have e1' : trigger = y1 := (okinj ((hargs 1#u64 y1 rfl).symm.trans h1)).symm
    have e2' : index = y2 := (okinj ((hargs 2#u64 y2 rfl).symm.trans h2)).symm
    have e3' : depth = y3 := (okinj ((hargs 3#u64 y3 rfl).symm.trans h3)).symm
    have e4' : cpu = y4 := (okinj ((hargs 4#u64 y4 rfl).symm.trans h4)).symm
    subst e0 e1' e2' e3' e4'
    obtain ⟨cp, sl0, erest, hexc, ht⟩ := J.irqTargetA hx hext he hslot hempty hactive (irqOf_ltA hM hm hi hnum) hAd hsd
    subst hexc
    have hmx : max.bv = fl4A64Platform.maxSpi := post_of_okA (P := fun m : U64 => m.bv = fl4A64Platform.maxSpi) (hP.maxSpi a) hm
    have hmax : ¬ id.bv > fl4A64Platform.maxSpi := not_gt_bvA hmx hi
    have hnn := J.toJStage3A.domOK.nodesGet hnodes
    have hcpu' : ¬ cpu.bv.toNat ≥ fl4A64Platform.numNodes := by
      intro hh
      apply hcpu
      show nodes ≤ cpu
      rw [UScalar.le_equiv]
      have : cpu.bv.toNat = cpu.val := rfl
      omega
    have hle : id.val ≤ 1019 := le1019_of hi (post_of_okA (P := fun m : U64 => m.val ≤ 1019) (hM a) hm)
    have hirqbv : irq.bv = fl4IrqOf id.bv cpu.bv := post_of_okA (P := fun i : U64 => i.bv = fl4IrqOf id.bv cpu.bv) (layout.irq.of.bvA cpu hle) hnum
    have hu := ucast_irqA hirqbv
    have hlabB : mi.miLabel = (fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore).bv := by rw [hlab, ← hlI]
    have hdecr := irqTriggerCore_specA (σ := σ) (src := ss) (dest := sd) (cap := cp) (id := id.bv)
      (trigger := trigger.bv) (index := index.bv) (depth := depth.bv) (cpu := cpu.bv) (rest.map UScalar.bv)
      (erest.map fun p => (p.1, ss)) hmax hcpu' (by rw [hu]; exact ht)
    rw [hu] at hdecr
    refine IrqCtlArm.invSpecA (ii := .triggerCore (BitVec.ofNat 13 irq.val) sd ss (trigger != 0#u64) cpu.bv)
      rfl ?_ e1 e2
    rw [dec_irqCtl_eqA, hlabB, bne_decideA]
    have hdecr' : (fl4DecodeInvocation (Z := Unit) false false (fl4_abi.label.ARMIRQIssueIRQHandlerTriggerCore).bv
        (((id :: trigger :: index :: depth :: cpu :: rest).map UScalar.bv)) [] ss .irqControlCap
        (((cp, sl0) :: erest).map fun p => (p.1, ss)) none).run σ =
        ({(.ok (Fl4Invocation.invokeIRQControl (.triggerCore (BitVec.ofNat 13 irq.val) sd ss
          (decide (trigger.bv ≠ (0 : Word))) cpu.bv)), σ)}, False) := hdecr
    rw [hdecr']
    exact rfl
  | issueMsi hv hK hvs hvc site _ hsl hcov hcap _ _ _ _ _ _ _ hext hSC root nid device event index d cpu nodes base
      irq dest a1 he hlen h0 h1 h2 h3 h4 h5 hn hnodes hcpu hbase hirq hactive hslot hempty hmsi ss sd hAs hss hAd hsd =>
    obtain ⟨ps, hCs, -⟩ := J.toJStage3A.cnAbs_ofA hcov hAs hss
    obtain ⟨sd', pd, d1, d2, d3, hdn0, hpdn⟩ := J.toJStage3A.irqDest_ofA hext he hslot hempty
    have e : sd = sd' := cslotAddrA_inj J.j.1.place hAd ⟨pd, d1, Or.inl d2⟩ (hsd.trans d3.symm)
    subst e
    obtain ⟨s3, a3, σ1, σ3, hd', -, -, -, -⟩ := J.irqIssueMsiA (hCnt := hCnt) hA hM hPl hfm (irq := irq)
      (fun a hw h => hv.mask_irq a hw irq false h) hsl hcov hcap hext hSC hvs hvc site (irqOfLpi_ltA hn hbase hirq)
      (irqInactive_ofRunA hactive) ss sd hCs ⟨d1, d2⟩ hss hsd hdn0 hpdn hK hmsi
      (irqMsi_acceptA he hlen h0 h1 h2 h3 h4 h5 hn hnodes hcpu hbase hirq hactive hslot hempty hmsi)
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hd'))).1
    have hdt := hdn hr
    subst hdt
    obtain ⟨σ1', e1, e2⟩ := hOut
    have hc2 : CapEqA .IrqControl c := by rw [← hcap]; exact hc.2
    have ec : c = .irqControlCap := (show absCapA .IrqControl = c from hc2).symm
    subst ec
    have hss' : ss = sl := cslotAddrA_inj J.j.1.place hAs F.habs (hss.trans F.hslot)
    subst hss'
    have h6 : 6 ≤ argsU.length := by
      have h6' : (6#u64 : U64).val ≤ len.val := by scalar_tac
      rw [hlnI, hlenA] at h6'
      simpa using h6'
    obtain ⟨y0, y1, y2, y3, y4, y5, rest, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5 rest,
        argsU = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest := by
      match argsU, h6 with
      | y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: rest, _ => exact ⟨y0, y1, y2, y3, y4, y5, rest, rfl⟩
    have e0 : nid = y0 := (okinj ((hargs 0#u64 y0 rfl).symm.trans h0)).symm
    have e1' : device = y1 := (okinj ((hargs 1#u64 y1 rfl).symm.trans h1)).symm
    have e2' : event = y2 := (okinj ((hargs 2#u64 y2 rfl).symm.trans h2)).symm
    have e3' : index = y3 := (okinj ((hargs 3#u64 y3 rfl).symm.trans h3)).symm
    have e4' : d = y4 := (okinj ((hargs 4#u64 y4 rfl).symm.trans h4)).symm
    have e5' : cpu = y5 := (okinj ((hargs 5#u64 y5 rfl).symm.trans h5)).symm
    subst e0 e1' e2' e3' e4' e5'
    obtain ⟨cp, sl0, erest, hexc, ht⟩ := J.irqTargetA hx hext he hslot hempty hactive (irqOfLpi_ltA hn hbase hirq)
      hAd hsd
    subst hexc
    have hn' : ¬ nid.bv ≥ fl4NumLpis := not_ge_bvA (by simp only [layout.irq.NUM_LPIS]; rfl) hn
    have hnn := J.toJStage3A.domOK.nodesGet hnodes
    have hcpu' : ¬ cpu.bv.toNat ≥ fl4A64Platform.numNodes := by
      intro hh
      apply hcpu
      show nodes ≤ cpu
      rw [UScalar.le_equiv]
      have : cpu.bv.toNat = cpu.val := rfl
      omega
    have eb : base = 5120#u64 := post_of_okA (P := fun v : U64 => v = 5120#u64)
      Fl4ProofsA64.P0.Consts.layout.irq.LPI_BASE.spec hbase
    have hn256 : nid.val < 256 := by
      simp only [layout.irq.NUM_LPIS, ge_iff_le, not_le] at hn; scalar_tac
    subst eb
    have hv5 := post_of_okA (P := fun v : U64 => v.val = (5120#u64 : U64).val + nid.val)
      (U64.add_spec (x := 5120#u64) (y := nid) (by scalar_tac)) hirq
    have hirqbv : irq.bv = fl4LpiBase + nid.bv := by
      apply BitVec.eq_of_toNat_eq
      have e1 : irq.bv.toNat = irq.val := rfl
      have e2 : (fl4LpiBase + nid.bv).toNat = (fl4LpiBase.toNat + nid.bv.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
      have e3 : fl4LpiBase.toNat = 5120 := rfl
      have e4 : nid.bv.toNat = nid.val := rfl
      have e5 : (5120#u64 : U64).val = 5120 := rfl
      omega
    have hu := ucast_irqA hirqbv
    have hlabB : mi.miLabel = (fl4_abi.label.ARMIRQIssueIRQHandlerMSI).bv := by rw [hlab, ← hlI]
    have hlabL : fl4LabelOf (fl4_abi.label.ARMIRQIssueIRQHandlerMSI).bv = .ext .armIRQIssueIRQHandlerMSI := by
      rw [fl4_abi.label.ARMIRQIssueIRQHandlerMSI]; rfl
    have hmsiMem := decMsi_memA (σ := σ) (src := ss) (dest := sd) (cap := cp) (n := nid.bv) (device := device.bv)
      (event := event.bv) (index := index.bv) (d := d.bv) (cpu := cpu.bv) (rest.map UScalar.bv)
      (erest.map Prod.fst) hn' hcpu' (by rw [hu]; exact ht)
    rw [hu] at hmsiMem
    refine IrqCtlArm.invSpecA (ii := .msi (BitVec.ofNat 13 irq.val) sd ss device.bv event.bv cpu.bv) rfl ?_ e1 e2
    rw [hlabB]
    show (.ok (Fl4Invocation.invokeIRQControl _), σ) ∈ ((Fl4Spec.NonDetE.liftME Fl4Invocation.invokeIRQControl
      (decodeFl4IrqControl (fl4LabelOf (fl4_abi.label.ARMIRQIssueIRQHandlerMSI).bv) _ ss _)).run σ).1
    rw [hlabL]
    exact mem_liftME_okPinA hmsiMem
  | _ => exact absurd (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hH

end

end

end Fl4ProofsA64.P3
