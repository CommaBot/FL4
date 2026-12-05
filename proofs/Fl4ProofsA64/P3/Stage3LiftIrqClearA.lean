/-
P3 (aarch64, A64-P3 Lift 1b): **`IRQClearIRQHandler` at record level**.

FL4's arm is the caller's Restart and then `deleting_irq_handler` (`irq_slot`, `delete_one`), which is delete-hooks'
`deletingIrqHandler_recA` at the restarted state (`decDel_restartA`, `JSyscallA.delRestartWA`). The record returns to
`JStage3A` by `DelXA6G.toStage3A`, with `SysL` / `SymL` at the final state from `decodeFinA`.

* `deletingIrqHandler_schedValidA`: `SchedValidA` across the spec's `deleting_irq_handler` (the argument of
  `finHookIrqSvA`, at the node slot itself).
* `JSyscallA.irqClearA`: the arm. The record at the end is at the entry's `McState` `m` (the deletion loop's records carry
  it, delete-hooks `ba9ddb574`), so the arm enters the dispatch (`IrqScopeA.clear`).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`); [J] decode-site facts of the deletion (`hvs`, `hvc`, `DelSiteA`), as the CNode Delete tops.
New module.
-/
import Fl4ProofsA64.P3.Stage3DelAsmA
import Fl4ProofsA64.P3.Stage3DelSvReplyA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.Stage3DelBodyA
import Fl4ProofsA64.P3.Stage3DelFinIpcA
import Fl4ProofsA64.P3.Stage3LiftBodyA
import Fl4ProofsA64.P3.Stage3LiftMachA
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

/-- **`SchedValidA` across `deleting_irq_handler`** (module docstring). -/
theorem deletingIrqHandler_schedValidA {J5 J7 : JSlotA S} {G : MdbGhostA} {irq : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (D : DStateA st Z.th OS s σ G)
    (sv : SchedValidA σ) (hi : irq.val < 5376) :
    ∀ y ∈ (deletingIrqHandler (Z := Unit) (BitVec.ofNat 13 irq.val) σ).1, SchedValidA y.2 := by
  intro y hy
  have irqRel : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
  have place : PlaceA Z.th (L.ksb s) := J.j.1.place
  obtain ⟨hA, he, -⟩ := irqSlot_relatedA (st := st) irqRel place hi
  unfold deletingIrqHandler at hy
  obtain ⟨q, hq, hy⟩ := mem_bindA.1 hy
  obtain rfl : q = ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []), σ) := hq
  dsimp only at hy
  generalize esl : ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) : CslotPtr) = isl at hA he hy
  obtain ⟨ac0, hg, hace⟩ := getCapOne_eqA (st := st) D.rel hA
  have hxO := D.mem_slot hA
  unfold capDeleteOne at hy
  obtain ⟨c0, hc0, hy⟩ := mem_bindA.1 hy
  rw [hg] at hc0
  obtain rfl : c0 = (ac0, σ) := hc0
  dsimp only at hy
  by_cases hnull : ac0 = .nullCap
  · have ey : y = ((), σ) := by
      simp only [NonDet.unless, hnull, not_true_eq_false, ↓reduceIte] at hy
      exact hy
    rw [ey]; exact sv
  have hy2 : y ∈ ((isFinalCap (Z := Unit) ac0 >>= fun final => fastFinalise ac0 final >>= fun _ =>
      emptySlot isl .nullCap) σ).1 := by
    simpa only [NonDet.unless, hnull, not_false_eq_true, ↓reduceIte] using hy
  obtain ⟨fin, hfin, hy3⟩ := mem_bindA.1 hy2
  have efin : fin.2 = σ := (PresR.gets (R := @Eq (State Unit)) _ σ fin hfin).symm
  rw [efin] at hy3
  obtain ⟨w, hw', hy4⟩ := mem_bindA.1 hy3
  have svw : SchedValidA w.2 := by
    have hirqc : IrqCapA ac0 := irqSlot_capA D.rel irqRel place J.sinv.irqN hi (by rw [esl]; exact hg)
    rcases hirqc with h | ⟨r, bd, rs, h⟩
    · exact absurd h hnull
    have eabs : absCapA (capA st s (cslotAddrA isl)) = .notificationCap r bd rs := by
      rcases hace.eq_or_pt with e | ⟨_, _, _, e⟩
      · rw [← e]; exact h
      · rw [h] at e; cases e
    obtain ⟨p, b0, b1, b2, hcp, er⟩ : ∃ p b0 b1 b2, capA st s (cslotAddrA isl) = .Notification p b0 b1 b2 ∧
        r = specPtr p := by
      generalize capA st s (cslotAddrA isl) = c at eabs ⊢
      cases c <;> simp [absCapA] at eabs
      exact ⟨_, _, _, _, rfl, eabs.1.symm⟩
    have hp : p ∈ N := J.ipcHeapCov.ntfn p ((J.capTy _ hxO).2.1 p b0 b1 b2 hcp)
    rw [h, er] at hw'
    unfold fastFinalise at hw'
    cases hf : fin.1
    · rw [hf] at hw'
      have ew : w = ((), σ) := hw'
      rw [ew]; exact sv
    · rw [hf] at hw'
      exact ntfnFin_schedValidA J.ntfn hp sv w hw'
  exact ((FIA.ofValid svw).ofTKeep (emptySlot_tkeepA _ _ _ hy4)).toValid

/-- **The IRQ slot holds a notification cap or nothing** (the argument of `deletingIrqHandler_bodyA`). -/
theorem irqSlot_ntfnOrNullA {J5 J7 : JSlotA S} {G : MdbGhostA} {irq : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (D : DStateA st Z.th OS s σ G) (hi : irq.val < 5376) :
    ∃ ac0, getCap (Z := Unit) (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) σ = ({(ac0, σ)}, False) ∧
      (ac0 = .nullCap ∨ ∃ r b rs, ac0 = .notificationCap r b rs) := by
  have irqRel : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
  have place : PlaceA Z.th (L.ksb s) := J.j.1.place
  obtain ⟨hA, he, -⟩ := irqSlot_relatedA (st := st) irqRel place hi
  generalize esl : ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) : CslotPtr) = isl at hA he
  obtain ⟨ac0, hg, hace⟩ := getCapOne_eqA (st := st) D.rel hA
  have hirqc : IrqCapA ac0 := irqSlot_capA D.rel irqRel place J.sinv.irqN hi (by rw [esl]; exact hg)
  subst esl
  refine ⟨ac0, hg, ?_⟩
  rcases hirqc with h | ⟨r, bd, rs, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, bd, rs, h⟩

/-- **The IRQ slot's notification has no queue member that is the current thread, and its waiters are blocked.** -/
theorem irqSlot_qneBA {J5 J7 : JSlotA S} {G : MdbGhostA} {irq : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (D : DStateA st Z.th OS s σ G) (hi : irq.val < 5376) {ac0 : Fl4SpecA64.Cap}
    (hg : getCap (Z := Unit) (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) σ = ({(ac0, σ)}, False)) :
    ∀ r b rs, ac0 = .notificationCap r b rs → NtfnQNeA r σ ∧
      ∀ y q, σ.kheap r = some (.notification y) → y.ntfnObj = .waitingNtfn q → ∀ t ∈ q, NtfnBlockedA σ t := by
  intro r bd rs h
  have irqRel : IrqRelA (L.mem s) (L.ksb s) σ := J.j.1.irq
  have place : PlaceA Z.th (L.ksb s) := J.j.1.place
  obtain ⟨hA, he, -⟩ := irqSlot_relatedA (st := st) irqRel place hi
  generalize esl : ((σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) : CslotPtr) = isl at hA he
  obtain ⟨ac1, hg1, hace⟩ := getCapOne_eqA (st := st) D.rel hA
  rw [esl, hg1] at hg
  have eac : ac1 = ac0 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hg))).1
  rw [eac] at hace
  have hxO := D.mem_slot hA
  have eabs : absCapA (capA st s (cslotAddrA isl)) = .notificationCap r bd rs := by
    rcases hace.eq_or_pt with e | ⟨_, _, _, e⟩
    · rw [← e]; exact h
    · rw [h] at e; cases e
  obtain ⟨p, b0, b1, b2, hcp, er⟩ : ∃ p b0 b1 b2, capA st s (cslotAddrA isl) = .Notification p b0 b1 b2 ∧
      r = specPtr p := by
    generalize capA st s (cslotAddrA isl) = c at eabs ⊢
    cases c <;> simp [absCapA] at eabs
    exact ⟨_, _, _, _, rfl, eabs.1.symm⟩
  subst er
  have hn := J.ipcHeapCov.ntfn p ((J.capTy _ hxO).2.1 p b0 b1 b2 hcp)
  exact ⟨ntfnQNe_ofRecA J.ntfn J.sact hn, fun y q hk hq t hm => (ntfnQueue_blockedA J.ntfn hn hk q hq).2 t hm⟩

theorem irqSlot_qneA {J5 J7 : JSlotA S} {G : MdbGhostA} {irq : U64}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (D : DStateA st Z.th OS s σ G) (hi : irq.val < 5376) {ac0 : Fl4SpecA64.Cap}
    (hg : getCap (Z := Unit) (σ.interruptIrqNode (BitVec.ofNat 13 irq.val), []) σ = ({(ac0, σ)}, False)) :
    ∀ r b rs, ac0 = .notificationCap r b rs → NtfnQNeA r σ :=
  fun r b rs h => (irqSlot_qneBA J D hi hg r b rs h).1

set_option maxHeartbeats 4000000 in
/-- **`IRQClearIRQHandler` at a syscall entry** (module docstring). -/
theorem JSyscallA.irqClearA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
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
    (site : DelSiteA st Z.th OS s σ Z.G.chains) :
    ∃ s2 a2 σ1 σ2,
      syscall.decode_invocation st ar s a fl4_abi.label.IRQClearIRQHandler len slot (capA st s slot) blk call don fp
        buf extra = ok (.Ok (), s2, a2) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4InvokeIrqHandler (Z := Unit) (.clearIRQHandler (BitVec.ofNat 13 irq.val)) σ1).1 ∧
      σ2.curThread = σ.curThread ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s2 a2 σ2 m := by
  have hi : irq.val < 5376 := (J.toJStage3A.slotCapTy hsl).1.2.1 irq hcap
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hT : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  obtain ⟨x, heq, hset, D1, W1⟩ := decDel_restartA J.toJEntA (J.toJStage3A.sysPlace hext hsl hcov) J.symL J.running
    RS.cur hvs hvc hT J.j5.2.1 J.j5.2.2 site
    (X := DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa (fun _ _ => True) s)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext trivial hCnt x hkx)
  have hcore := W1.2.2.1.1
  have X6 := W1.2.2.1.2.1
  have sv := W1.2.2.1.2.2
  have sv2 : ∀ y ∈ (deletingIrqHandler (Z := Unit) (BitVec.ofNat 13 irq.val)
      (stUpdA σ σ.curThread x .restart)).1, SchedValidA y.2 := by
    obtain ⟨Q, R, hw, Ac', Bf', stack', J1, -⟩ := X6.1
    exact deletingIrqHandler_schedValidA J1 D1 sv hi
  obtain ⟨⟨s2, a2⟩, e2, σ2, G', y, -, hstep, -, ⟨-, X2⟩, -⟩ := spec_existsA
    (deletingIrqHandler_recA (ar := ar) (ipa := hPl.ipa) s (fun _ _ _ _ _ => True) (DelFootA.of_entA J.toJEntA) hCs hmb
      hmax htu h1 hi D1 ⟨hcore, X6⟩)
  have hdec : syscall.decode_invocation st ar s a fl4_abi.label.IRQClearIRQHandler len slot (capA st s slot) blk call
      don fp buf extra = ok (.Ok (), s2, a2) := by
    have e2' : (do
        let isl ← interrupt.irq_slot st (L.wr s (stA (L.curW s)) sched.TS_RESTART) irq
        cdt.delete_one st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a isl) = ok (s2, a2) := e2
    obtain ⟨isl, hisl, hdel⟩ := bind_eq_ok e2'
    rw [hcap, decodeIrqHandler_programA, irqClear_programA, heq, bind_ok, hisl, bind_ok, hdel, bind_ok]
    rfl
  obtain ⟨-, -, sysl, symL, -, -, -⟩ := J.decodeFinA hA hM hPl hfm hsl hcov hcap hext hSC
    (lbl := fl4_abi.label.IRQClearIRQHandler)
    (by simp [DecArmS1aEnt, DecArmQH, DecArmDelQ])
    (fun i h _ => by cases h; exact hi) (fun _ h => by cases h) (len := len) (blk := blk) (call := call) (don := don) (fp := fp) (buf := buf)
    (r := .Ok ()) (s3 := s2) (a3 := a2) (by rw [hcap] at hdec; exact hdec) σ2 m
  obtain ⟨Q, R, hw, Ac2, Bf2, stack2, J2⟩ := X2.toStage3A sysl symL (sv2 _ hstep)
  obtain ⟨Q0, R0, hw0, Ac0', Bf0', stack0', J1', -⟩ := X6.1
  obtain ⟨ac0, hg, hac⟩ := irqSlot_ntfnOrNullA J1' D1 hi
  have hbody := deletingIrqHandler_bodyA hg hac (irqSlot_qneA J1' D1 hi hg) hstep
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hsl hcov hext
  have e1 : stUpdA σ σ.curThread x .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  rw [e1] at hbody
  obtain ⟨B, hcur⟩ := Sched.BodyOKA.ofDel J hx' hbody
  exact ⟨s2, a2, _, σ2, hdec, hset, hstep, hcur, A64RelS3.ofJ J2 B⟩

end

end

end Fl4ProofsA64.P3
