/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB CopyRegisters with the restart bit (`flags & 2`), at a syscall entry**.

CopyRegisters restarts the destination *before* the register transfer, so the facts `SysL/SymL/UserOK/J7A` at the restart's
end state (which `restartStopped_stepA` needs) cannot come from the final `decodeFinA`; they come from P1's own step on the
restart (`sched.restart.dm`, a `K8` footprint ⊆ `SusW`, through `p1StepSusA`).

* `JStage3A.restartMidA`: the five P1 facts and `OSKeep` after `sched.restart t`.
* `schedulable_archA` / `swa_archA`: an architecture-only TCB update keeps `SwA`.
* `copyRegsRestart_specA`: the spec's CopyRegisters with the restart bit on a stopped thread other than the current one.
* **`JSyscallA.copyRegsRestartA`**: `decode_invocation` on a Thread cap with the CopyRegisters label, `flags & 1 = 0`,
  `flags & 2 ≠ 0`, a stopped destination other than the caller.

Named premises: those of `copyRegsA`, plus [P] `hmb/hmbF/hmax/htu`, [S] `hsl`, `hstop` (as `writeRegsResumeA`). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegCopyArmA
import Fl4ProofsA64.P3.Stage3TcbRegMidA
import Fl4ProofsA64.P3.Stage3TcbSchedMidA
import Fl4ProofsA64.P3.Stage3TcbResumeRqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64
open Fl4Spec (NonDet)

noncomputable section

/-- An architecture-only TCB update keeps `TKeepA`. -/
theorem tkeep_archA {σ : State Unit} {p : ObjRef} {y : Tcb} (hy : σ.kheap p = some (.tcb y)) (g : ArchTcb) :
    TKeepA σ (updKSc σ p (.tcb { y with tcbArch := g })) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun t x' h => ?_, fun t x h => ?_, fun q z k h => ?_, rfl⟩
  · by_cases e : t = p
    · subst e
      simp only [updKSc, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq] at h
      subst h
      exact ⟨y, hy, rfl, rfl⟩
    · exact ⟨x', by simpa [updKSc, Function.update_of_ne e] using h, rfl, rfl⟩
  · by_cases e : t = p
    · subst e
      rw [hy] at h
      cases h
      exact ⟨{ y with tcbArch := g }, by simp [updKSc], rfl⟩
    · exact ⟨x, by simpa [updKSc, Function.update_of_ne e] using h, rfl⟩
  · by_cases e : q = p
    · subst e
      rw [hy] at h
      cases h
    · exact ⟨z, by simpa [updKSc, Function.update_of_ne e] using h, rfl⟩

theorem swa_archA {σ : State Unit} {p : ObjRef} {y : Tcb} (hy : σ.kheap p = some (.tcb y)) (g : ArchTcb)
    (h : SwA σ) : SwA (updKSc σ p (.tcb { y with tcbArch := g })) :=
  SwA.tkeep (tkeep_archA hy g) h

/-- The spec's CopyRegisters with the restart bit of a thread other than the current one. -/
theorem copyRegsRestart_specA {σ1 σr : State Unit} {t src : ObjRef} {yr : Tcb} {g : ArchTcb} {guest : Bool}
    {flags : U64}
    (hy : σr.kheap t = some (.tcb yr)) (hOther : t ≠ σr.curThread)
    (hg : decide (yr.tcbArch.tcbVcpu ≠ none) = guest)
    (hbits : (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧ (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3)
    (hr : fl4TcbRestart (Z := Unit) t σ1 = ({((), σr)}, False))
    (hmem : ((), updKSc σr t (.tcb { yr with tcbArch := g })) ∈ ((do
        NonDet.when (flags &&& 4#u64 != 0#u64) (do
          NonDet.mapMx (tcbCopyRegisterA t src guest) frameRegisters
          let pc ← asUser t getRestartPC
          asUser t (setNextPC pc))
        NonDet.when (flags &&& 8#u64 != 0#u64) (NonDet.mapMx (tcbCopyRegisterA t src guest) gpRegisters)) σr).1) :
    (.ok [], updKSc σr t (.tcb { yr with tcbArch := g })) ∈
      ((fl4InvokeTcb (.copyRegisters t src false true (testBit flags.bv 2) (testBit flags.bv 3)
        ArchDefaultExtraRegisters)).run σ1).1 := by
  rw [hbits.1, hbits.2] at hmem
  refine tcbCopyRegisters_specA (σSuspend := σ1) (σRestart := σr)
    (σTransfer := updKSc σr t (.tcb { yr with tcbArch := g })) (guest := guest) ?_ ?_ ?_ hmem ?_
  · unfold NonDet.when
    rw [if_neg Bool.false_ne_true]
    exact Set.mem_singleton _
  · unfold NonDet.when
    rw [if_pos rfl]
    show ((), σr) ∈ (fl4TcbRestart (Z := Unit) t σ1).1
    rw [hr]
    exact Set.mem_singleton _
  · rw [tcbCopyRegisters_guestA hy, hg]
  · unfold NonDet.when
    have hn : ¬ t = (updKSc σr t (.tcb { yr with tcbArch := g })).curThread := hOther
    rw [if_neg hn]
    exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The P1 facts after `sched.restart t`, from the record state before it** (module docstring). -/
theorem JStage3A.restartMidA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {t : U64} (ht : t ∈ H.tcbs) (hcap : ∃ x ∈ OS, capA st s x = .Thread t) :
    sched.restart st ar s a t ⦃ out =>
      SysL st H Z.Cs OS ia ie out.1 ∧ SymL st H Z.Cs out.1 ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U out.1 ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac out.1 ∧
        (∀ σ' m', J7A st (J7R2A st ar hPl.ipa) Z H OS out.1 σ' m') ∧ OSKeep st OS s out.1 ⦄ := by
  have hb : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x, sg, sc⟩ := J.sys.ent.bxi
    exact ⟨q, b, x, sc, sg⟩
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  refine WP.spec_mono (sched.restart.dm hA a t hb ht J.sys.sysl.ly.h0 J.sys.sysl.vr J.symL) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨b', foot, dm⟩ := hh
  have w : WritesIn st s s' (SusW st H Z.Cs Z.V s) :=
    (SspW.ofD (K8.Foot.d foot)).mono fun _ hb => Or.inl hb
  have hp : ∀ k, H t = some k → ∃ x ∈ OS, NamesA (capA st s x) t k := by
    intro k hk
    have e : H t = some .tcb := ht
    rw [e] at hk
    cases hk
    obtain ⟨x, hx, hc⟩ := hcap
    exact ⟨x, hx, by rw [hc]; exact names_thread⟩
  obtain ⟨sysl, symL, userOK, bxi, j7⟩ := J.p1StepSusA hA hPl w (DM.toDMD dm) hp b'
  obtain ⟨-, -, osk⟩ := armVsK_ofSusW0A I J.ko J.sys.ent.ksw J.core0 (BXI.blk J.sys.ent.bxi) w
  exact ⟨sysl, symL, userOK, bxi, j7, osk⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **TCB CopyRegisters with the restart bit at a syscall entry** (module docstring). -/
theorem JSyscallA.copyRegsRestartA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (harg : srcSlot ∈ OS) (hsc : capA st s srcSlot = .Thread src) (hself : t ≠ L.curW s)
    (hres1 : flags &&& 1#u64 = 0#u64) (hres2 : flags &&& 2#u64 ≠ 0#u64)
    {sl : CslotPtr} (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hstop : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) false true
        (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, hosk, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hsT : src ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 src hsc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have hstallS : smp.remote_tcb_stall st ar s a src = ok (s, a) := T0.stall_singleA hCs h1 hsT
  have hni := T0.notIdle_of_capA J.sinv.mc.curCore_lt hsl
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have hcur1 : σ1.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have eq1 : L.curW s1 = L.curW s := specPtr_inj (hcur1.symm.trans hcur0)
  have hne1 : t ≠ L.curW s1 := by rw [eq1]; exact hself
  have htc : specPtr t ≠ σ.curThread := fun e => hself (specPtr_inj (e.trans hcur0))
  have far : ∀ q, q ≠ σ.curThread → σ1.kheap q = σ.kheap q := fun q hq => by
    rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne hq]
  have hy1 : σ1.kheap (specPtr t) = some (.tcb y) := (far _ htc).trans hy
  have hcap1 : ∃ x ∈ OS, capA st s1 x = .Thread t := ⟨slot, hslot, by rw [hosk.capA hslot]; exact hcap⟩
  have hkc1 : σ1.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
    simp [hσ1, stUpdA, setObjA]
  have sact1 : SActA σ1 := ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, hkc1, Or.inr (Or.inl rfl)⟩⟩
  have R := J1.restartStopped_stepA sact1 (fun u h => J.noSwitch u h) hA hCs h1 hmb hmbF hmax htu ht hy1 hstop
    htc hni.1 hni.2 ⟨{ xc with tcbState := .restart }, hkc1,
      by obtain ⟨t0, ht0, hs0, -⟩ := J.toJStage3EntryA.curInv.tcb; rw [hkc] at ht0; cases ht0; exact hs0⟩
  have M := J1.restartMidA hA hPl htH hcap1
  obtain ⟨⟨sr, a2⟩, hrs, ⟨ha, hcwr, σr, stk', Q, Rl, hspecR, hsw, KB, fin⟩, sysl, symL, userOK, bxi, j7, oskr⟩ :=
    Fl4ProofsA64.P1.W7.R.ST.ok_of_spec (WP.spec_and R M)
  simp only at ha hcwr sysl symL userOK bxi j7 oskr
  subst a2
  have J1r := fin sysl symL userOK (j7 _ _)
  have hne_r : t ≠ L.curW sr := by rw [hcwr, eq1]; exact hself
  obtain ⟨yr, hyr, -⟩ := J1r.mcp t ht
  obtain ⟨xs, hxs, -⟩ := J1r.mcp src hsT
  have hbound : vcpu.bound st sr t = ok (L.mem sr (tVcpuA t)) := eq_of_spec_fd (vcpu.bound.spec (L := L) sr t)
  have hg : decide (yr.tcbArch.tcbVcpu ≠ none) = (L.mem sr (tVcpuA t) != 0#u64) := by
    obtain ⟨z, hz, h, -⟩ := J1r.j.2.1.tcb t ht
    rw [hyr] at hz
    cases hz
    have h' : yr.tcbArch.tcbVcpu = optRefA (L.mem sr (tVcpuA t)) := h
    rw [h']
    unfold optRefA
    by_cases e : L.mem sr (tVcpuA t) = 0#u64 <;> simp [e]
  have hbits := tcbCopyRegisters_flagBitsA flags
  have K := J1r.copyRegs_stepA (dest := t) (src := src) (p := L.mem sr (tVcpuA t)) (flags &&& 4#u64 != 0#u64)
    (flags &&& 8#u64 != 0#u64) ht hsT hyr hxs hbound
  obtain ⟨sG, hrun, σ', hmem, ⟨g, hv, hσ'⟩, w2, hcw2, blk2, KJ⟩ := spec_existsA K
  subst hσ'
  have hcsrc : obj.Slot.cap st srcSlot s = ok (.Thread src) := by rw [← hsc]; exact capA_eq s srcSlot
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), sG, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbCopyRegisters_acceptedA hstall he hf hcsrc hstallS hr, tcbCopyRegisters_effectsA]
    have hb1 : (flags &&& 1#u64 != 0#u64) = false := by simp [hres1]
    have hb2 : (flags &&& 2#u64 != 0#u64) = true := by simp [hres2]
    have hne2 : ¬ t = L.curW sG := fun e => hself (e.trans (hcw2.trans (hcwr.trans eq1)))
    simp only [hb1, hb2, Bool.false_eq_true, ite_false, ite_true, bind_ok, uncurry_apply_pair, hrs]
    rw [← Std.bind_assoc, hrun, bind_ok]
    simp only [if_neg hne2]
  obtain ⟨-, -, sysl2, symL2, -, userOK2, j72⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updKSc σr (specPtr t) (.tcb { yr with tcbArch := g })) m
  have J2 := KJ sysl2 symL2 userOK2 j72
  have hcr : σr.curThread = specPtr (L.curW sr) := J1r.j.1.sch.curThread
  have hspec := copyRegsRestart_specA (σ1 := σ1) (σr := σr) (t := specPtr t) (src := specPtr src) hyr
    (fun e => hne_r (specPtr_inj (e.trans hcr))) (guest := (L.mem sr (tVcpuA t) != 0#u64)) hg
    ⟨hbits.2.2.1, hbits.2.2.2⟩ hspecR hmem
  -- the end of the body
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hkc] at h0; cases h0
  have e1 : σ1.kheap σ.curSc = σ.kheap σ.curSc := by
    simp [hσ1, stUpdA, setObjA, Function.update_of_ne ne]
  have hm1 : ((), σr) ∈ (fl4TcbRestart (Z := Unit) (specPtr t) σ1).1 := by rw [hspecR]; exact Set.mem_singleton _
  have B := Sched.BodyEndA.ofRestartFromA (σW := σ1) J ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩ hkc htc hkc1 e1 hy1 hstop hm1 KB
    (updKSc σr (specPtr t) (.tcb { yr with tcbArch := g })).kheap
    (fun q hq => by simp [updKSc, Function.update_of_ne hq])
    (swa_archA hyr g hsw) J2.sr.inv J2.sinv.zc
  exact ⟨xc, σ1, _, sG, hkc, rfl, hsp, hspec, hdec, Q, Rl, stk', J2, B⟩

end

end

end Fl4ProofsA64.P3
