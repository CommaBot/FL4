/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB WriteRegisters without resume, at a syscall entry**.

* `writeRegsNoResume_specA`: the spec's WriteRegisters (no resume) of a thread other than the current one writes the
  loops' exact register prefix and `NextIP`.
* **`JSyscallA.writeRegsA`**: `decode_invocation` on a Thread cap with the WriteRegisters label, `flags & 1 = 0`, a
  target other than the caller, and the argument count within the message: the caller's `Restart`, both loops, the
  `NextIP` copy. The spec `values` are the argument words `2 ..` read from the caller's registers and IPC buffer.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall); [S] `hBuf` (the caller's IPC buffer word is 0, or tracked in `Bf` with its spec buffer `sbo`). The decode
succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegWriteA
import Fl4ProofsA64.P3.Stage3TcbTlsA
import Fl4ProofsA64.P3.TcbWriteContA
import Fl4ProofsA64.P3.TcbInvokeRegOrderA
import Fl4ProofsA64.P3.EpFaultReplyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- The two-implication buffer premise as the `match` the loop lemmas take. -/
theorem bufMatchA {Bf : Set (U64 × Word)} {buf : U64} {sbo : Option ObjRef} (hN : sbo = none → buf = 0#u64)
    (hS : ∀ sb, sbo = some sb → (buf, sb) ∈ Bf ∧ buf ≠ 0#u64) :
    match sbo with | none => buf = 0#u64 | some sb => (buf, sb) ∈ Bf ∧ buf ≠ 0#u64 := by
  cases sbo with
  | none => exact hN rfl
  | some sb => exact hS sb rfl

/-- The spec's WriteRegisters without resume, of a thread other than the current one. -/
theorem writeRegsNoResume_specA {σ : State Unit} {t : ObjRef} {y : Tcb} (hk : σ.kheap t = some (.tcb y))
    (hOther : t ≠ σ.curThread) {g : Bool} (hg : decide (y.tcbArch.tcbVcpu ≠ none) = g) (args : Nat → Word)
    (c c' : Nat) (h1 : min 17 c' = min 17 c) (h2 : min 19 (c' - 17) = min 19 (c - 17)) :
    (.ok [], updKSc σ t (.tcb (writeRegsTcbA g args y c'))) ∈
      ((fl4InvokeTcb (Z := Unit) (.writeRegisters t false ((List.range c).map fun i => args (i + 2))
        ArchDefaultExtraRegisters)).run σ).1 := by
  have hW := tcbWriteRegisters_userA hk g ((List.range c).map fun i => args (i + 2))
  set X := updKSc σ t (.tcb (writeRegsTcbA g args y c')) with hX
  refine tcbWriteRegisters_specOutcomeA (σIp := X) (σRestart := X) (σFinal := X) hk hg
    (by rw [hX, writeRegsTcbA_eq g args y c c' h1 h2]; exact hW) ?_ ?_
  · unfold Fl4Spec.NonDet.when
    rw [if_neg Bool.false_ne_true]
    exact Set.mem_singleton _
  · unfold Fl4Spec.NonDet.when
    rw [if_neg hOther]
    exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **TCB WriteRegisters without resume at a syscall entry** (module docstring). -/
theorem JSyscallA.writeRegsA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t flags count tl : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBWriteRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
    (htail : len - 2#u64 = ok tl) (henough : ¬ tl < count) (hself : t ≠ L.curW s)
    (hres : flags &&& 1#u64 = 0#u64) {sbo : Option ObjRef}
    (hBN : sbo = none → buf = 0#u64)
    (hBS : ∀ sb, sbo = some sb → (buf, sb) ∈ Bf ∧ buf ≠ 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.writeRegisters (specPtr t) false
        ((List.range count.val).map fun i =>
          specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2))
        ArchDefaultExtraRegisters)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have hBuf := bufMatchA hBN hBS
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have hcur1 : σ1.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have eq1 : L.curW s1 = L.curW s := specPtr_inj (hcur1.symm.trans hcur0)
  have hne1 : t ≠ L.curW s1 := by rw [eq1]; exact hself
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have hsrc : σ1.kheap (specPtr (L.curW s1)) = some (.tcb { xc with tcbState := .restart }) := by
    rw [← hcur1]
    simp [hσ1, stUpdA, setObjA]
  -- the bound-VCPU link and the guest bit
  have hbound : vcpu.bound st s1 t = ok (L.mem s1 (tVcpuA t)) := eq_of_spec_fd (vcpu.bound.spec (L := L) s1 t)
  have hg : decide (y.tcbArch.tcbVcpu ≠ none) = (L.mem s1 (tVcpuA t) != 0#u64) := by
    obtain ⟨z, hz, h, -⟩ := J1.j.2.1.tcb t ht
    rw [hy] at hz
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
  obtain ⟨sFrame, hF, -⟩ := spec_existsA (tcb.write_registers_loop0.plainA (st := st) (T := Z.T) (s0 := s1) (s := s1) (dest := t)
    (buf := buf) (ct := L.curW s1) (n := c') (i := 0#u64) hT ht (WritesIn.refl _ _))
  obtain ⟨sGp, hG, -⟩ := spec_existsA (tcb.write_registers_loop1.plainA (st := st) (T := Z.T) (s0 := sFrame) (s := sFrame) (dest := t)
    (buf := buf) (ct := L.curW s1) (n := c') (i := 0#u64) hT ht (WritesIn.refl _ _))
  have K := J1.writeRegs_stepA (dest := t) (buf := buf) (count := c') (p := L.mem s1 (tVcpuA t)) (sbo := sbo) ht hne1
    hy hsrc hBuf hbound
  rw [hF, bind_ok, hG, bind_ok, WP.spec_ok] at K
  set s2 := L.wr sGp (Endp.regA t layout.reg.NEXT_IP) (L.mem sGp (Endp.regA t layout.reg.FAULT_IP)) with hs2
  obtain ⟨w2, hcw2, blk2, KJ⟩ := K
  have hwr := tcbWriteRegisters_afterLoopsA (ar := ar) (a := a) (s := s1) (sFrame := sFrame) (sGp := sGp)
    (dest := t) (count := count) (buf := buf) false hF hG
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbWriteRegisters_acceptedA hstall hlen hf hn htail henough hself hr]
    have hres' : (flags &&& 1#u64 != 0#u64) = false := by simp [hres]
    dsimp only
    rw [hres', hwr]
    have hne2 : ¬ t = L.curW (L.wr sGp (Endp.regA t layout.reg.NEXT_IP)
        (L.mem sGp (Endp.regA t layout.reg.FAULT_IP))) := fun e => hself (e.trans (hcw2.trans eq1))
    simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair, if_neg hne2]
    rfl
  set args := specArgA ({ xc with tcbState := .restart } : Tcb).tcbArch.tcbContext.userRegs sbo
    σ1.machineState.underlyingMemory with hargs
  set y' := writeRegsTcbA (L.mem s1 (tVcpuA t) != 0#u64) args y c'.val with hy'
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updKSc σ1 (specPtr t) (.tcb y')) m
  have J2 := KJ sysl symL userOK j7
  have hcnt1 : min 17 c'.val = min 17 count.val := by rw [hcv]; omega
  have hcnt2 : min 19 (c'.val - 17) = min 19 (count.val - 17) := by rw [hcv]; omega
  have hspec := writeRegsNoResume_specA (σ := σ1) (t := specPtr t) hy
    (by rw [hcur1]; exact fun e => hne1 (specPtr_inj e)) hg args count.val c'.val hcnt1 hcnt2
  refine ⟨xc, σ1, _, s2, hkc, rfl, hsp, ?_, hdec, Z.Q, Z.R, J2, ?_⟩
  · exact hspec
  · exact Sched.BodyEndA.ofTcbUpd J hkc (y := y) (y' := y') hy (writeRegsTcbA_state _ _ _ _)

end

end

end Fl4ProofsA64.P3
