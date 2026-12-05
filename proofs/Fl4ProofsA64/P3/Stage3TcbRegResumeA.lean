/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB WriteRegisters with `resume`, at a syscall entry**.

* `writeRegsResume_specA`: the spec's WriteRegisters with resume of a stopped thread other than the current one writes the
  loops' register prefix and `NextIP`, then `fl4TcbRestart`s the target (no reschedule).
* **`JSyscallA.writeRegsResumeA`**: `decode_invocation` on a Thread cap with the WriteRegisters label, `flags & 1 ≠ 0`,
  a stopped target other than the caller. The record is carried over the register block by `writeRegs_stepA`; its
  `SysL/SymL/UserOK/J7A` at the mid state come from `midFactsA` (the register writes' Reply-walk run), which lets
  `restartStopped_stepA` run at the mid state; the final facts come from `decodeFinA` at the end (the tail test
  `dest = cur_thread` is decided by `restartStopped_stepA`'s `curW` frame).

Named premises: those of `writeRegsA`, plus [P] `hmb/hmbF/hmax/htu` (the min-budget and tick conversion contracts, as
`resumeStoppedA`), [S] `hsl` (the target's cap is a Thread cap at a spec slot, so it is not an idle thread), [S] `hstop`
(the target is stopped). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegWriteArmA
import Fl4ProofsA64.P3.Stage3TcbRegMidA
import Fl4ProofsA64.P3.Stage3TcbResumeRqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- The spec's WriteRegisters with resume of a thread other than the current one, from the restart's outcome. -/
theorem writeRegsResume_specA {σ σ3 : State Unit} {t : ObjRef} {y : Tcb} (hk : σ.kheap t = some (.tcb y))
    (hOther : t ≠ σ.curThread) {g : Bool} (hg : decide (y.tcbArch.tcbVcpu ≠ none) = g) (args : Nat → Word)
    (c c' : Nat) (h1 : min 17 c' = min 17 c) (h2 : min 19 (c' - 17) = min 19 (c - 17))
    (hr : fl4TcbRestart (Z := Unit) t (updKSc σ t (.tcb (writeRegsTcbA g args y c'))) = ({((), σ3)}, False)) :
    (.ok [], σ3) ∈
      ((fl4InvokeTcb (Z := Unit) (.writeRegisters t true ((List.range c).map fun i => args (i + 2))
        ArchDefaultExtraRegisters)).run σ).1 := by
  have hW := tcbWriteRegisters_userA hk g ((List.range c).map fun i => args (i + 2))
  set X := updKSc σ t (.tcb (writeRegsTcbA g args y c')) with hX
  refine tcbWriteRegisters_specOutcomeA (σIp := X) (σRestart := σ3) (σFinal := σ3) hk hg
    (by rw [hX, writeRegsTcbA_eq g args y c c' h1 h2]; exact hW) ?_ ?_
  · unfold Fl4Spec.NonDet.when
    rw [if_pos rfl]
    show ((), σ3) ∈ (fl4TcbRestart (Z := Unit) t X).1
    rw [hr]
    exact Set.mem_singleton _
  · unfold Fl4Spec.NonDet.when
    rw [if_neg hOther]
    exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
/-- **TCB WriteRegisters with resume at a syscall entry** (module docstring). -/
theorem JSyscallA.writeRegsResumeA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t flags count tl : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBWriteRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
    (htail : len - 2#u64 = ok tl) (henough : ¬ tl < count) (hself : t ≠ L.curW s)
    (hres : flags &&& 1#u64 ≠ 0#u64) {sbo : Option ObjRef}
    (hBN : sbo = none → buf = 0#u64)
    (hBS : ∀ sb, sbo = some sb → (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    {sl : CslotPtr} (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hstop : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) :
    ∃ xc σ1 σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ3) ∈ ((fl4InvokeTcb (.writeRegisters (specPtr t) true
        ((List.range count.val).map fun i =>
          specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2))
        ArchDefaultExtraRegisters)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, a) ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have hBuf := bufMatchA hBN hBS
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, hosk, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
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
  have hsrc : σ1.kheap (specPtr (L.curW s1)) = some (.tcb { xc with tcbState := .restart }) := by
    rw [← hcur1]
    simp [hσ1, stUpdA, setObjA]
  have hbound : vcpu.bound st s1 t = ok (L.mem s1 (tVcpuA t)) := eq_of_spec_fd (vcpu.bound.spec (L := L) s1 t)
  have hg : decide (y.tcbArch.tcbVcpu ≠ none) = (L.mem s1 (tVcpuA t) != 0#u64) := by
    obtain ⟨z, hz, h, -⟩ := J1.j.2.1.tcb t ht
    rw [hy1] at hz
    cases hz
    have h' : y.tcbArch.tcbVcpu = optRefA (L.mem s1 (tVcpuA t)) := h
    rw [h']
    unfold optRefA
    by_cases e : L.mem s1 (tVcpuA t) = 0#u64 <;> simp [e]
  -- the loops
  have hT : TcbPlaced Z.T := J1.iplaced.e.tcb
  set c' : U64 := if 36#u64 < count then 36#u64 else count with hc'
  have hcv : c'.val = min 36 count.val := by
    by_cases h : 36#u64 < count
    · have h' : (36#u64 : U64).val < count.val := h
      have e36 : (36#u64 : U64).val = 36 := by simp
      rw [hc', if_pos h]
      omega
    · have h' : ¬ (36#u64 : U64).val < count.val := h
      have e36 : (36#u64 : U64).val = 36 := by simp
      rw [hc', if_neg h]
      omega
  obtain ⟨sFrame, hF, -⟩ := spec_existsA (tcb.write_registers_loop0.plainA (st := st) (T := Z.T) (s0 := s1) (s := s1)
    (dest := t) (buf := buf) (ct := L.curW s1) (n := c') (i := 0#u64) hT ht (WritesIn.refl _ _))
  obtain ⟨sGp, hG, -⟩ := spec_existsA (tcb.write_registers_loop1.plainA (st := st) (T := Z.T) (s0 := sFrame)
    (s := sFrame) (dest := t) (buf := buf) (ct := L.curW s1) (n := c') (i := 0#u64) hT ht (WritesIn.refl _ _))
  have K := J1.writeRegs_stepA (dest := t) (buf := buf) (count := c') (p := L.mem s1 (tVcpuA t)) (sbo := sbo) ht hne1
    hy1 hsrc hBuf hbound
  have Rpf := J1.writeRegsRpA hA hPl (dest := t) (buf := buf) (count := c') (caller := L.curW s1) htH
  rw [hF, bind_ok, hG, bind_ok, WP.spec_ok] at K Rpf
  set s2 := L.wr sGp (Endp.regA t layout.reg.NEXT_IP) (L.mem sGp (Endp.regA t layout.reg.FAULT_IP)) with hs2
  obtain ⟨w2, hcw2, blk2, KJ⟩ := K
  obtain ⟨hRp, hcaps⟩ := Rpf
  have hcap2 : ∃ x ∈ OS, capA st s2 x = .Thread t :=
    ⟨slot, hslot, by rw [hcaps slot hslot, hosk.capA hslot]; exact hcap⟩
  obtain ⟨sysl2, symL2, userOK2, -, j72⟩ := J1.midFactsA hA hPl htH hRp hcap2
  set args := specArgA ({ xc with tcbState := .restart } : Tcb).tcbArch.tcbContext.userRegs sbo
    σ1.machineState.underlyingMemory with hargs
  set y' := writeRegsTcbA (L.mem s1 (tVcpuA t) != 0#u64) args y c'.val with hy'
  have J2 := KJ sysl2 symL2 userOK2 (j72 _ _)
  have hst' : y'.tcbState = y.tcbState := writeRegsTcbA_state _ _ _ _
  -- the restart at the mid state
  have hkm : (updKSc σ1 (specPtr t) (.tcb y')).kheap (specPtr t) = some (.tcb y') := by simp [updKSc]
  have hcm : ∀ q, q ≠ specPtr t → (updKSc σ1 (specPtr t) (.tcb y')).kheap q = σ1.kheap q := fun q hq => by
    simp [updKSc, Function.update_of_ne hq]
  have hkcm : (updKSc σ1 (specPtr t) (.tcb y')).kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
    rw [hcm _ htc.symm]
    simp [hσ1, stUpdA, setObjA]
  have sact1 : SActA (updKSc σ1 (specPtr t) (.tcb y')) :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, hkcm, Or.inr (Or.inl rfl)⟩⟩
  have hsm : ¬ runnable y'.tcbState = true ∧ ¬ idle y'.tcbState := by rw [hst']; exact hstop
  have R := J2.restartStopped_stepA sact1 (fun u h => J.noSwitch u h) hA hCs h1 hmb hmbF hmax htu ht hkm hsm
    htc hni.1 hni.2
    ⟨{ xc with tcbState := .restart }, hkcm,
      by obtain ⟨t0, ht0, hs0, -⟩ := J.toJStage3EntryA.curInv.tcb; rw [hkc] at ht0; cases ht0; exact hs0⟩
  obtain ⟨⟨s3, a3⟩, hrs, ha, hcw3, σ3, stk', Q, Rl, hspec3, hsw, KB, fin⟩ := Fl4ProofsA64.P1.W7.R.ST.ok_of_spec R
  simp only at ha hcw3
  subst a3
  have hne3 : ¬ t = L.curW s3 := fun e => hself (e.trans (hcw3.trans (hcw2.trans eq1)))
  have hwr := tcbWriteRegisters_afterLoopsA (ar := ar) (a := a) (s := s1) (sFrame := sFrame) (sGp := sGp)
    (dest := t) (count := count) (buf := buf) true hF hG
  have hrs' : sched.restart st ar (L.wr sGp (Endp.regA t layout.reg.NEXT_IP)
      (L.mem sGp (Endp.regA t layout.reg.FAULT_IP))) a t = ok (s3, a) := hrs
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s3, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbWriteRegisters_acceptedA hstall hlen hf hn htail henough hself hr]
    have hres' : (flags &&& 1#u64 != 0#u64) = true := by simp [hres]
    dsimp only
    rw [hres', hwr]
    simp only [ite_true, bind_ok, uncurry_apply_pair, hrs', if_neg hne3]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ3 m
  have J3 := fin sysl symL userOK j7
  have hcnt1 : min 17 c'.val = min 17 count.val := by rw [hcv]; omega
  have hcnt2 : min 19 (c'.val - 17) = min 19 (count.val - 17) := by rw [hcv]; omega
  have hspec := writeRegsResume_specA (σ := σ1) (t := specPtr t) hy1
    (by rw [hcur1]; exact fun e => hne1 (specPtr_inj e)) hg args count.val c'.val hcnt1 hcnt2 hspec3
  -- the end of the body
  have ne : σ.curSc ≠ specPtr t := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hy] at h0; cases h0
  have e1 : (updKSc σ1 (specPtr t) (.tcb y')).kheap σ.curSc = σ.kheap σ.curSc := by
    have ne2 : σ.curSc ≠ σ.curThread := fun e => by
      obtain ⟨y0, j, h0⟩ := J.curInv.sc
      rw [e, hkc] at h0; cases h0
    rw [hcm _ ne]
    simp [hσ1, stUpdA, setObjA, Function.update_of_ne ne2]
  have hm3 : ((), σ3) ∈ (fl4TcbRestart (Z := Unit) (specPtr t) (updKSc σ1 (specPtr t) (.tcb y'))).1 := by
    rw [hspec3]; exact Set.mem_singleton _
  have B := Sched.BodyEndA.ofRestartFromA (σW := updKSc σ1 (specPtr t) (.tcb y')) J ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩ hkc htc hkcm e1 hkm hsm hm3 KB σ3.kheap (fun _ _ => rfl) hsw J3.sr.inv J3.sinv.zc
  exact ⟨xc, σ1, σ3, s3, hkc, rfl, hsp, hspec, hdec, Q, Rl, stk', J3, B⟩

end

end

end Fl4ProofsA64.P3
