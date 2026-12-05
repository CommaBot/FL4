/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB CopyRegisters with the suspend bit (`flags & 1`), at a syscall entry**.

CopyRegisters first suspends the *source* thread (`sched.suspend src`), then restarts the destination (bit 1), then
transfers registers. The suspend prefix is `JSyscallA.suspendMidA` (tcbregr) on the source's Thread cap (the extra
capability slot): it returns the exact record at the state after the source's suspension, so the register transfer
(`copyRegs_stepA`) continues from it and only the final facts come from `decodeFinA`.

* **`JSyscallA.copyRegsSuspA`**: `decode_invocation` on a Thread cap with the CopyRegisters label, `flags & 1 ≠ 0`,
  `flags & 2 = 0`, a source other than the caller and a destination other than the caller. The body-end facts are
  `BodyOKA.stepOwn` from the suspend prefix's, across the destination's architecture-only update.

Named premises: those of `copyRegsA`, plus [P] `hmb/hmax/htu` (the suspend's budget contracts) and [S] `hcovS`
(the source slot is covered, as `hSC` for the extra capabilities). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegCopyRsA
import Fl4ProofsA64.P3.Stage3TcbSuspendArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64
open Fl4Spec (NonDet)

noncomputable section

/-- The spec's CopyRegisters with the suspend bit (no restart) of a destination other than the current thread. -/
theorem copyRegsSusp_specA {σ1 σm : State Unit} {t src : ObjRef} {y : Tcb} {g : ArchTcb} {guest : Bool} {flags : U64}
    (hsusp : ((), σm) ∈ (NonDet.when true (do fl4CancelRun (Z := Unit) src; Fl4SpecA64.suspend (Z := Unit) src) σ1).1)
    (hy : σm.kheap t = some (.tcb y)) (hOther : t ≠ σm.curThread)
    (hg : decide (y.tcbArch.tcbVcpu ≠ none) = guest)
    (hbits : (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧ (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3)
    (hmem : ((), updKSc σm t (.tcb { y with tcbArch := g })) ∈ ((do
        NonDet.when (flags &&& 4#u64 != 0#u64) (do
          NonDet.mapMx (tcbCopyRegisterA t src guest) frameRegisters
          let pc ← asUser t getRestartPC
          asUser t (setNextPC pc))
        NonDet.when (flags &&& 8#u64 != 0#u64) (NonDet.mapMx (tcbCopyRegisterA t src guest) gpRegisters)) σm).1) :
    (.ok [], updKSc σm t (.tcb { y with tcbArch := g })) ∈ ((fl4InvokeTcb (.copyRegisters t src true false
      (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1 := by
  rw [hbits.1, hbits.2] at hmem
  refine tcbCopyRegisters_specA (σSuspend := σm) (σRestart := σm)
    (σTransfer := updKSc σm t (.tcb { y with tcbArch := g })) (guest := guest) hsusp ?_ ?_ hmem ?_
  · unfold NonDet.when
    rw [if_neg Bool.false_ne_true]
    exact Set.mem_singleton _
  · rw [tcbCopyRegisters_guestA hy, hg]
  · unfold NonDet.when
    have hn : ¬ t = (updKSc σm t (.tcb { y with tcbArch := g })).curThread := hOther
    rw [if_neg hn]
    exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **TCB CopyRegisters with the suspend bit at a syscall entry** (module docstring). -/
theorem JSyscallA.copyRegsSuspA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (harg : srcSlot ∈ OS) (hcovS : SlotCov st OS s srcSlot) (hsc : capA st s srcSlot = .Thread src)
    (hself : t ≠ L.curW s) (hsrcne : src ≠ L.curW s)
    (hres1 : flags &&& 1#u64 ≠ 0#u64) (hres2 : flags &&& 2#u64 = 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) true false
        (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  obtain ⟨xc, σ1, σm, sm, am, hkc, e1, hsp, hspecM, -, ea, Q, Rl, stk', JM, BM, hsus, ⟨σx, hcx, hsx⟩, hcall⟩ :=
    J.suspendMidA hA hM hPl hfm hCs h1 hmb hmax htu (slot := srcSlot) (lbl := fl4_abi.label.TCBSuspend) (len := len)
      (buf := buf) (blk := blk) (call := call) (don := don) (extra := extra) harg hcovS hsc hext hSC rfl
  have ea' := ea.symm
  subst ea'
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hsT : src ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 src hsc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have hstallS : smp.remote_tcb_stall st ar s a src = ok (s, a) := T0.stall_singleA hCs h1 hsT
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok]
    have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
    obtain ⟨xc', hkc', hst', -⟩ := J.toJStage3A.of_restartCurA
      RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run J.toJStage3EntryA.curNotVmA RS.cur RS.vs RS.vc
    exact hst'
  have hsus' : sched.suspend st ar s1 a src = ok (sm, a) := hsus
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hcurM : L.curW sm = L.curW s :=
    specPtr_inj ((JM.j.1.sch.curThread).symm.trans (BM.2.trans hcur0))
  have hne_m : t ≠ L.curW sm := by rw [hcurM]; exact hself
  obtain ⟨y, hy, -⟩ := JM.mcp t ht
  obtain ⟨xs, hxs, -⟩ := JM.mcp src hsT
  have hbound : vcpu.bound st sm t = ok (L.mem sm (tVcpuA t)) := eq_of_spec_fd (vcpu.bound.spec (L := L) sm t)
  have hg : decide (y.tcbArch.tcbVcpu ≠ none) = (L.mem sm (tVcpuA t) != 0#u64) := by
    obtain ⟨z, hz, h, -⟩ := JM.j.2.1.tcb t ht
    rw [hy] at hz
    cases hz
    have h' : y.tcbArch.tcbVcpu = optRefA (L.mem sm (tVcpuA t)) := h
    rw [h']
    unfold optRefA
    by_cases e : L.mem sm (tVcpuA t) = 0#u64 <;> simp [e]
  have hbits := tcbCopyRegisters_flagBitsA flags
  have K := JM.copyRegs_stepA (dest := t) (src := src) (p := L.mem sm (tVcpuA t)) (flags &&& 4#u64 != 0#u64)
    (flags &&& 8#u64 != 0#u64) ht hsT hy hxs hbound
  obtain ⟨sG, hrun, σ', hmem, ⟨g, hv, hσ'⟩, w2, hcw2, blk2, KJ⟩ := spec_existsA K
  subst hσ'
  have hcsrc : obj.Slot.cap st srcSlot s = ok (.Thread src) := by rw [← hsc]; exact capA_eq s srcSlot
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), sG, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbCopyRegisters_acceptedA hstall he hf hcsrc hstallS hr, tcbCopyRegisters_effectsA]
    have hb1 : (flags &&& 1#u64 != 0#u64) = true := by simp [hres1]
    have hb2 : (flags &&& 2#u64 != 0#u64) = false := by simp [hres2]
    have hne2 : ¬ t = L.curW sG := fun e => hself (e.trans (hcw2.trans hcurM))
    simp only [hb1, hb2, Bool.false_eq_true, ite_false, ite_true, bind_ok, uncurry_apply_pair, hsus']
    rw [← Std.bind_assoc, hrun, bind_ok]
    simp only [if_neg hne2]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })) m
  have J2 := KJ sysl symL userOK j7
  -- the spec
  have hsusp : ((), σm) ∈ (NonDet.when true (do fl4CancelRun (Z := Unit) (specPtr src); Fl4SpecA64.suspend (Z := Unit) (specPtr src)) σ1).1 := by
    unfold NonDet.when
    rw [if_pos rfl]
    refine mem_bind_ndD (x := ((), σx)) (by rw [hcx]; exact Set.mem_singleton _) ?_
    show ((), σm) ∈ (Fl4SpecA64.suspend (Z := Unit) (specPtr src) σx).1
    rw [hsx]
    exact Set.mem_singleton _
  have hbits' : (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧ (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3 :=
    ⟨hbits.2.2.1, hbits.2.2.2⟩
  have hcm : σm.curThread = specPtr (L.curW sm) := JM.j.1.sch.curThread
  have hspec := copyRegsSusp_specA (σ1 := σ1) (σm := σm) (t := specPtr t) (src := specPtr src) hsusp hy
    (fun e => hne_m (specPtr_inj (e.trans hcm))) (guest := (L.mem sm (tVcpuA t) != 0#u64)) hg hbits' hmem
  -- the end of the body
  have hcr : (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })).kheap σm.curThread =
      σm.kheap σm.curThread := by
    simp only [updKSc, Function.update_of_ne (show σm.curThread ≠ specPtr t from fun e =>
      hne_m (specPtr_inj (e.symm.trans hcm)))]
  have hB : BodyOKA (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })) m := by
    refine BM.1.stepOwn (swa_archA hy g BM.1.sw) rfl rfl rfl rfl rfl (fun y' k h => ?_) (fun y' k h act hni hpos o ho => ?_)
      (fun hrs x hx => ?_)
    · have hne : σm.curSc ≠ specPtr t := fun e => by
        have h' : (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })).kheap σm.curSc = _ := h
        rw [e] at h'
        simp [updKSc] at h'
      refine ⟨y', ?_, rfl, rfl⟩
      have h' : (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })).kheap σm.curSc = _ := h
      simpa [updKSc, Function.update_of_ne hne] using h'
    · have hne : σm.curSc ≠ specPtr t := fun e => by
        have h' : (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })).kheap σm.curSc = _ := h
        rw [e] at h'
        simp [updKSc] at h'
      have h' : (updKSc σm (specPtr t) (.tcb { y with tcbArch := g })).kheap σm.curSc = _ := h
      have h'' : σm.kheap σm.curSc = some (.schedContext y' k) := by
        simpa [updKSc, Function.update_of_ne hne] using h'
      exact BM.1.owner y' k h'' act hni hpos o ho
    · have hsc' := (hcall hsrcne).tcb
      have hx' : σm.kheap σm.curThread = some (.tcb x) := by rw [← hcr]; exact hx
      rw [hcm, hcurM] at hx'
      rw [hsc'] at hx'
      cases hx'
      exact Or.inr rfl
  exact ⟨xc, σ1, _, sG, hkc, e1, hsp, hspec, hdec, Q, Rl, stk', J2, ⟨hB, BM.2⟩⟩

end

end

end Fl4ProofsA64.P3
