/-
P3 (aarch64, A64-P3 Lift 1b): **`IRQSetIRQHandler` at record level**.

FL4's arm is the caller's Restart, `deleting_irq_handler` (`irq_slot`, `delete_one`: `Stage3LiftIrqClearA`'s deletion at the
restarted state), then `cdt::insert` of the Notification cap read at the decode site from `extra[0]`, into the IRQ's node
slot. The record returns to `JStage3A` after the deletion (`DelXA6G.toStage3A`; `SysL` / `SymL` there come from
`decodeFinA` on the Clear label, whose program is the prefix of Set's), then crosses the insertion by
`JStage3A.capInsertA` (`Stage3ArmCnCopyA`, the Copy arm's body without its Restart), with the final-state `SysL` / `SymL` /
J7 from `decodeFinA` on the Set label.

* `JSyscallA.irqSetA`: the arm, at the entry's `McState` `m` (as `irqClearA`).

Named premises: those of `irqClearA` ([P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`;
[S] `h1`; [J] `hvs`, `hvc`, `DelSiteA`), and for the extra cap: [J] `hCsS` / `hss` (the spec slot of `extra[0]` is a CNode
slot at its address), `hpn` (that CNode is not an IRQ node; `noIrq_of_cnRefA` at the lookup, as the Copy decode's
`hpdn`). New module.
-/
import Fl4ProofsA64.P3.Stage3LiftIrqClearA
import Fl4ProofsA64.P3.Stage3ArmCnCopyA
import Fl4ProofsA64.P3.Stage3DelBodyA
import Fl4ProofsA64.P3.Stage3DelBodyLoopA
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`IRQSetIRQHandler` at a syscall entry** (module docstring). -/
theorem JSyscallA.irqSetA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot irq len buf : U64} {blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .IrqHandler irq)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (site : DelSiteA st Z.th OS s σ Z.G.chains)
    {x0 pn bg : U64} {recv : Bool} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (hx : x0 ≠ 0#u64)
    (hnc : capA st s x0 = .Notification pn bg true recv)
    (ss : Fl4SpecA64.CslotPtr) {ps : U64} (hCsS : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hss : cslotAddrA ss = x0) (hpn : ¬ IrqNodeA (L.ksb s) ps) :
    ∃ s3 a3 σ1 σ3,
      syscall.decode_invocation st ar s a fl4_abi.label.IRQSetIRQHandler len slot (capA st s slot) blk call don fp
        buf extra = ok (.Ok (), s3, a3) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ3) ∈ (fl4InvokeIrqHandler (Z := Unit) (.setIRQHandler (BitVec.ofNat 13 irq.val)
        (absCapA (.Notification pn bg true recv)) ss) σ1).1 ∧
      σ3.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s3 a3 σ3 m := by
  have hi : irq.val < 5376 := (J.toJStage3A.slotCapTy hsl).1.2.1 irq hcap
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hT : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  obtain ⟨xt, heq, hset, D1, W1⟩ := decDel_restartA J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL J.running
    RS.cur hvs hvc hT J.j5.2.1 J.j5.2.2 site
    (X := DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa (fun _ _ => True) s)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext trivial hCnt x hkx)
  obtain ⟨-, -, -, -, -, -, hOK, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL J.running
    RS.cur hvs hvc
  have hcore := W1.2.2.1.1
  have X6 := W1.2.2.1.2.1
  have sv := W1.2.2.1.2.2
  obtain ⟨Q1, R1, hw1, Ac1, Bf1, stack1, J1, -⟩ := X6.1
  have sv2 : ∀ y ∈ (deletingIrqHandler (Z := Unit) (BitVec.ofNat 13 irq.val)
      (stUpdA σ σ.curThread xt .restart)).1, SchedValidA y.2 :=
    deletingIrqHandler_schedValidA J1 D1 sv hi
  obtain ⟨⟨s2, a2⟩, e2, σ2, G', y, hy, hstep, -, ⟨-, X2⟩, hnull, hoth, -⟩ := spec_existsA
    (deletingIrqHandler_recA (ar := ar) (ipa := hPl.ipa) s (fun _ _ _ _ _ => True) (DelFootA.of_entA J.toJEntA) hCs hmb
      hmax htu h1 hi D1 ⟨hcore, X6⟩)
  have e2' : (do
      let isl ← interrupt.irq_slot st (L.wr s (stA (L.curW s)) sched.TS_RESTART) irq
      cdt.delete_one st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a isl) = ok (s2, a2) := e2
  obtain ⟨isl, hisl, hdel⟩ := bind_eq_ok e2'
  -- the IRQ slot, as the spec names it
  have place1 : PlaceA Z.th (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) := J1.j.1.place
  obtain ⟨hAisl, hesl, hislot⟩ := irqSlot_relatedA (st := st) J1.j.1.irq place1 hi
  have hislA : isl = irqSlotA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) irq := okinj (hisl.symm.trans hislot)
  set sd : Fl4SpecA64.CslotPtr := ((stUpdA σ σ.curThread xt .restart).interruptIrqNode (BitVec.ofNat 13 irq.val), [])
    with hsd_def
  have hsd : cslotAddrA sd = isl := hesl.trans hislA.symm
  have hAss : AbsSlotA Z.th ss := ⟨ps, hCsS.1, Or.inl hCsS.2⟩
  have hx0O : x0 ∈ OS := hss ▸ J.j5.2.1 _ (hAss.isSlot J.j.1.place)
  -- the source slot is not the IRQ's own slot
  have hne : x0 ≠ y := by
    intro e
    have e1 : cslotAddrA ss = cslotAddrA sd := by rw [hss, hsd, hislA, e, hy]
    have e2s : ss = sd := cslotAddrA_inj place1 hAss hAisl e1
    have e3 : specPtr ps = specPtr (irqSlotA (L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART)) irq) := by
      rw [← hCsS.1, e2s]; exact J1.j.1.irq.node irq hi
    exact hpn (by rw [← L.ksb_wr s (stA (L.curW s)) sched.TS_RESTART]; exact ⟨irq, hi, specPtr_inj e3⟩)
  have hcs2 : capA st s2 (cslotAddrA ss) = .Notification pn bg true recv := by
    rw [hss]; exact (hoth x0 hx0O hne).trans ((hOK.capA hx0O).trans hnc)
  -- `SysL` / `SymL` at the state after the deletion: the Clear label's program ends there
  have hdecC : syscall.decode_invocation st ar s a fl4_abi.label.IRQClearIRQHandler len slot (.IrqHandler irq) blk call
      don fp buf extra = ok (.Ok (), s2, a2) := by
    rw [decodeIrqHandler_programA, irqClear_programA, heq, bind_ok, hisl, bind_ok, hdel, bind_ok]
    rfl
  obtain ⟨-, -, sysl2, symL2, -, -, -⟩ := J.decodeFinA hA hM hPl hfm hsl hcov hcap hext hSC
    (lbl := fl4_abi.label.IRQClearIRQHandler)
    (by simp [DecArmS1aEnt, DecArmQH, DecArmDelQ])
    (fun i h _ => by cases h; exact hi) (fun _ h => by cases h) (len := len) (blk := blk) (call := call) (don := don)
    (fp := fp) (buf := buf) (r := .Ok ()) (s3 := s2) (a3 := a2) hdecC σ2 m
  obtain ⟨Q2, R2, hw2, Ac2, Bf2, stack2, J2⟩ := X2.toStage3A sysl2 symL2 (sv2 _ hstep)
  -- the insertion
  have place2 : PlaceA Z.th (L.ksb s2) := J2.j.1.place
  have hAd : AbsSlotA Z.th sd := hAisl
  have hyO : cslotAddrA sd ∈ OS := J2.j5.2.1 _ (hAd.isSlot J2.j.1.place)
  have hc0 : obj.Slot.cap st x0 s = ok (.Notification pn bg true recv) := (capA_eq s x0).trans (by rw [hnc])
  have hdecS : ∀ s3, cdt.insert st s2 (.Notification pn bg true recv) (cslotAddrA ss) (cslotAddrA sd) = ok s3 →
      syscall.decode_invocation st ar s a fl4_abi.label.IRQSetIRQHandler len slot (.IrqHandler irq) blk call don fp buf
        extra = ok (.Ok (), s3, a2) := fun s3 hs3 => by
    rw [hss, hsd] at hs3
    rw [decodeIrqHandler_programA, irqSet_programA hx0 hx hc0, heq, bind_ok, hisl, bind_ok, hdel, bind_ok]
    change (do
      let s3' ← cdt.insert st s2 (capability.Cap.Notification pn bg true recv) x0 isl
      ok (core.result.Result.Ok (), s3', a2)) = _
    rw [hs3]
    exact bind_ok _ _
  have F : ∀ s3, cdt.insert st s2 (.Notification pn bg true recv) (cslotAddrA ss) (cslotAddrA sd) = ok s3 →
      ∀ σX mX, ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
        J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σX mX := fun s3 hs3 σX mX =>
    (J.decodeFinA hA hM hPl hfm hsl hcov hcap hext hSC (lbl := fl4_abi.label.IRQSetIRQHandler)
      (by simp [DecArmS1aEnt, DecArmQH, DecArmDelQ]) (fun i h _ => by cases h; exact hi) (fun _ h => by cases h)
      (len := len) (blk := blk) (call := call) (don := don) (fp := fp) (buf := buf) (r := .Ok ()) (s3 := s3)
      (a3 := a2) (hdecS s3 hs3) σX mX).2
  have hbd : ∀ r b rs, (absCapA (capA st s2 (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s2 (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA (.Notification pn bg true recv)) = b := by
    intro r b rs hb _
    rw [hcs2] at hb
    rcases hb with hb | hb
    · cases hb
    · exact (Cap.notificationCap.inj hb).2.1
  have Hder_ := JStage3A.capInsertA (J := J2) (nc := .Notification pn bg true recv)
    (anc := absCapA (.Notification pn bg true recv)) ss sd (hCs := hCsS)
    (hCd := ⟨J1.j.1.irq.node irq hi, place1.irq irq hi⟩) (hsn := by rw [hcs2]; simp)
    (hdn := by rw [hesl, ← hy]; exact hnull)
    (hdc := OSOK.canon J2.sys.ent.os J2.winOK hyO) (hwf := trivial) (hanc := CapEqA.of_abs rfl)
    (hw := by rw [← hnc]; exact CapRt.decodeF_encWf _ _) (hn := by simp)
    (hD := by rw [hcs2]; exact DerivA.refl _) (hal := by rw [hcs2]; exact UA.refl _) (hk := by rw [hcs2]; trivial)
    (hsh := by rw [hcs2]) (hsh1 := by rw [hcs2]) (hbd1 := Or.inl (by rw [hcs2])) (hbd := hbd)
    (hirqB := fun i h => hcs2.symm.trans h) (hirqN := fun i h => Or.inl (hcs2.trans h))
    (hirqA := fun i h => Or.inl (hcs2.trans h)) (hz := fun p t k => by rw [hcs2]; simp)
    (hut := fun h => by rw [hcs2] at h; simp [isUtA] at h) (hdo := Or.inr (Or.inr ⟨_, _, _, rfl⟩))
    (hcv := by rw [hcs2]; exact id) (hsci := ⟨fun c _ => by simp [absCapA], fun b => by simp [absCapA], fun _ _ _ h => by simp [absCapA] at h⟩)
    (symL := fun s3 hs3 => (F s3 hs3 σ2 m).choose_spec.2.1)
    (sysl := fun s3 hs3 => (F s3 hs3 σ2 m).choose_spec.1)
    (j7 := fun s3 σ3 hs3 _ => (F s3 hs3 σ3 m).choose_spec.2.2.2.2)
  obtain ⟨s3, σ3, hs3, hm3, hbk3, scF3, J3⟩ := Hder_ (RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h)))
  have hdec3 := hdecS s3 hs3
  obtain ⟨ac0, hg, hac⟩ := irqSlot_ntfnOrNullA J1 D1 hi
  have hbody := deletingIrqHandler_bodyA hg hac (irqSlot_qneA J1 D1 hi hg) hstep
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hsl hcov hext
  have e1 : stUpdA σ σ.curThread xt .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  rw [e1] at hbody
  have hbody3 : DSkA (stUpdA σ σ.curThread x' .restart) σ3 ∨
      (DWkA (stUpdA σ σ.curThread x' .restart) σ3 ∧ σ3.schedulerAction = .chooseNewThread) := by
    rcases hbody with K | ⟨K, act⟩
    · exact Or.inl (PreO.trans (R := DSkA) K (capInsert_skA _ _ _ σ2 _ hm3))
    · exact Or.inr ⟨PreO.trans (R := DWkA) K (capInsert_skA _ _ _ σ2 _ hm3).toDWkA, hbk3.act.trans act⟩
  obtain ⟨B, hcur⟩ := Sched.BodyOKA.ofDel J hx' hbody3
  refine ⟨s3, a2, _, σ3, by rw [hcap]; exact hdec3, hset, ?_, hcur, A64RelS3.ofJ J3 B⟩
  show ((), σ3) ∈ (invokeIrqHandler (Z := Unit) (.setIRQHandler (BitVec.ofNat 13 irq.val)
    (absCapA (.Notification pn bg true recv)) ss) (stUpdA σ σ.curThread xt .restart)).1
  unfold invokeIrqHandler
  unfold deletingIrqHandler at hstep
  obtain ⟨q, hq, hy2⟩ := mem_bindA.1 hstep
  have hq' := hq
  obtain rfl : q = ((((stUpdA σ σ.curThread xt .restart).interruptIrqNode (BitVec.ofNat 13 irq.val), []) : CslotPtr),
    stUpdA σ σ.curThread xt .restart) := hq'
  exact mem_bindA.2 ⟨_, hq, mem_bindA.2 ⟨((), σ2), hy2, hm3⟩⟩

end

end

end Fl4ProofsA64.P3
