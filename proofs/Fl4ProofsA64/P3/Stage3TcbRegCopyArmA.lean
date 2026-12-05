/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB CopyRegisters (register transfer only) at a syscall entry**.

* **`JSyscallA.copyRegsA`**: `decode_invocation` on a Thread cap with the CopyRegisters label, an extra Thread cap as the source,
  `flags & 3 = 0` (no source suspension, no destination restart), a destination other than the caller; the frame (bit 2, with the
  `FaultIP -> NextIP` copy) and GP (bit 3) transfers are the spec's `copyRegisters`.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote stalls).
The source may be any thread (the caller included). The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegCopyA
import Fl4ProofsA64.P3.Stage3TcbRegWriteArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64
open Fl4Spec (NonDet)

noncomputable section

/-- The spec's CopyRegisters (no suspend, no restart) of a thread other than the current one. -/
theorem copyRegs_specA {σ1 : State Unit} {t src : ObjRef} {y : Tcb} {g : ArchTcb} {guest : Bool} {flags : U64}
    (hy : σ1.kheap t = some (.tcb y)) (hOther : t ≠ σ1.curThread)
    (hg : decide (y.tcbArch.tcbVcpu ≠ none) = guest)
    (hbits : (flags &&& 1#u64 != 0#u64) = testBit flags.bv 0 ∧ (flags &&& 2#u64 != 0#u64) = testBit flags.bv 1 ∧
      (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧ (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3)
    (hmem : ((), updKSc σ1 t (.tcb { y with tcbArch := g })) ∈ ((do
        NonDet.when (flags &&& 4#u64 != 0#u64) (do
          NonDet.mapMx (tcbCopyRegisterA t src guest) frameRegisters
          let pc ← asUser t getRestartPC
          asUser t (setNextPC pc))
        NonDet.when (flags &&& 8#u64 != 0#u64) (NonDet.mapMx (tcbCopyRegisterA t src guest) gpRegisters)) σ1).1) :
    (.ok [], updKSc σ1 t (.tcb { y with tcbArch := g })) ∈
      ((fl4InvokeTcb (.copyRegisters t src false false (testBit flags.bv 2) (testBit flags.bv 3)
        ArchDefaultExtraRegisters)).run σ1).1 := by
  rw [hbits.2.2.1, hbits.2.2.2] at hmem
  refine tcbCopyRegisters_specA (σSuspend := σ1) (σRestart := σ1)
    (σTransfer := updKSc σ1 t (.tcb { y with tcbArch := g })) (guest := guest) ?_ ?_ ?_ hmem ?_
  · unfold NonDet.when
    rw [if_neg Bool.false_ne_true]
    exact Set.mem_singleton _
  · unfold NonDet.when
    rw [if_neg Bool.false_ne_true]
    exact Set.mem_singleton _
  · rw [tcbCopyRegisters_guestA hy, hg]
  · unfold NonDet.when
    have hn : ¬ t = (updKSc σ1 t (.tcb { y with tcbArch := g })).curThread := hOther
    rw [if_neg hn]
    exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **TCB CopyRegisters (register transfer only) at a syscall entry** (module docstring). -/
theorem JSyscallA.copyRegsA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t src srcSlot flags : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (harg : srcSlot ∈ OS) (hsc : capA st s srcSlot = .Thread src) (hself : t ≠ L.curW s)
    (hres1 : flags &&& 1#u64 = 0#u64) (hres2 : flags &&& 2#u64 = 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) false false
        (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hsT : src ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 src hsc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have hstallS : smp.remote_tcb_stall st ar s a src = ok (s, a) := T0.stall_singleA hCs h1 hsT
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
  obtain ⟨xs, hxs, -⟩ := J1.mcp src hsT
  have hbound : vcpu.bound st s1 t = ok (L.mem s1 (tVcpuA t)) := eq_of_spec_fd (vcpu.bound.spec (L := L) s1 t)
  have hg : decide (y.tcbArch.tcbVcpu ≠ none) = (L.mem s1 (tVcpuA t) != 0#u64) := by
    obtain ⟨z, hz, h, -⟩ := J1.j.2.1.tcb t ht
    rw [hy] at hz
    cases hz
    have h' : y.tcbArch.tcbVcpu = optRefA (L.mem s1 (tVcpuA t)) := h
    rw [h']
    unfold optRefA
    by_cases e : L.mem s1 (tVcpuA t) = 0#u64 <;> simp [e]
  have hbits := tcbCopyRegisters_flagBitsA flags
  have K := J1.copyRegs_stepA (dest := t) (src := src) (p := L.mem s1 (tVcpuA t)) (flags &&& 4#u64 != 0#u64)
    (flags &&& 8#u64 != 0#u64) ht hsT hne1 hy hxs hbound
  obtain ⟨sG, hrun, σ', hmem, ⟨g, hv, hσ'⟩, w2, hcw2, blk2, KJ⟩ := spec_existsA K
  subst hσ'
  have hcsrc : obj.Slot.cap st srcSlot s = ok (.Thread src) := by rw [← hsc]; exact capA_eq s srcSlot
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), sG, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbCopyRegisters_acceptedA hstall he hf hcsrc hstallS hr, tcbCopyRegisters_effectsA]
    have hb1 : (flags &&& 1#u64 != 0#u64) = false := by simp [hres1]
    have hb2 : (flags &&& 2#u64 != 0#u64) = false := by simp [hres2]
    have hne2 : ¬ t = L.curW sG := fun e => hself (e.trans (hcw2.trans eq1))
    simp only [hb1, hb2, Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair]
    rw [← Std.bind_assoc, hrun, bind_ok]
    simp only [if_neg hne2]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (updKSc σ1 (specPtr t) (.tcb { y with tcbArch := g })) m
  have J2 := KJ sysl symL userOK j7
  have hspec := copyRegs_specA (σ1 := σ1) (t := specPtr t) (src := specPtr src) hy
    (by rw [hcur1]; exact fun e => hne1 (specPtr_inj e)) (guest := (L.mem s1 (tVcpuA t) != 0#u64)) hg
    (flags := flags) hbits hmem
  exact ⟨xc, σ1, _, sG, hkc, rfl, hsp, hspec, hdec, Z.Q, Z.R, J2,
    Sched.BodyEndA.ofTcbUpd J hkc (y := y) (y' := { y with tcbArch := g }) hy rfl⟩

end

end

end Fl4ProofsA64.P3
