/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **TCB CopyRegisters into the caller itself (reschedule), at a syscall entry**.

CopyRegisters of the current thread ends with `reschedule_required`, so the record is needed at the state after the register
loops (a mid state): its P1 facts come from the loops' Reply-walk run (`copyRegsRpA`, as `writeRegsRpA`), and
`reschedSelf_stepA` carries the record over the reschedule.

* `JStage3A.copyRegsRpA`: the optional frame loop + `NextIP` copy and the optional GP loop as a Reply-walk run.
* `copyRegsSelf_specA` is inlined: the spec's transfer, then `rescheduleRequired` (the destination is the current thread).
* **`JSyscallA.copyRegsSelfA`**: `decode_invocation` on a Thread cap with the CopyRegisters label, `flags & 3 = 0`, the
  destination the caller itself.

Named premises: those of `copyRegsA` (without `hself`). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbRegCopyArmA
import Fl4ProofsA64.P3.Stage3TcbRegMidA
import Fl4ProofsA64.P3.Stage3TcbReschedA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64
open Fl4Spec (NonDet)

noncomputable section

/-- The spec's CopyRegisters (no suspend, no restart) into the current thread: the transfer, then the reschedule. -/
theorem copyRegsSelf_specA {σ1 σ3 : State Unit} {t src : ObjRef} {y : Tcb} {g : ArchTcb} {guest : Bool} {flags : U64}
    (hy : σ1.kheap t = some (.tcb y)) (hcur : t = σ1.curThread)
    (hg : decide (y.tcbArch.tcbVcpu ≠ none) = guest)
    (hbits : (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧ (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3)
    (hmem : ((), updKSc σ1 t (.tcb { y with tcbArch := g })) ∈ ((do
        NonDet.when (flags &&& 4#u64 != 0#u64) (do
          NonDet.mapMx (tcbCopyRegisterA t src guest) frameRegisters
          let pc ← asUser t getRestartPC
          asUser t (setNextPC pc))
        NonDet.when (flags &&& 8#u64 != 0#u64) (NonDet.mapMx (tcbCopyRegisterA t src guest) gpRegisters)) σ1).1)
    (hres : rescheduleRequired (Z := Unit) (updKSc σ1 t (.tcb { y with tcbArch := g })) = ({((), σ3)}, False)) :
    (.ok [], σ3) ∈ ((fl4InvokeTcb (.copyRegisters t src false false (testBit flags.bv 2) (testBit flags.bv 3)
      ArchDefaultExtraRegisters)).run σ1).1 := by
  rw [hbits.1, hbits.2] at hmem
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
    have hn : t = (updKSc σ1 t (.tcb { y with tcbArch := g })).curThread := hcur
    rw [if_pos hn]
    show ((), σ3) ∈ (rescheduleRequired (Z := Unit) _).1
    rw [hres]
    exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **CopyRegisters' register block as a Reply-walk run** (module docstring). -/
theorem JStage3A.copyRegsRpA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {dest src : U64} (frame gp : Bool) (ht : dest ∈ H.tcbs) :
    (do
      let sFrame ← if frame then do
        let s' ← tcb.copy_registers_loop0 st s dest src 0#u64
        let pc := L.mem s' (Endp.regA dest layout.reg.FAULT_IP)
        ok (L.wr s' (Endp.regA dest layout.reg.NEXT_IP) pc)
        else ok s
      if gp then tcb.copy_registers_loop1 st sFrame dest src 0#u64 else ok sFrame) ⦃ s2 =>
      RpPost st H Z.Cs OS Z.V ia ie Ac s s2 ∧ ∀ z ∈ OS, capA st s2 z = capA st s z ⦄ := by
  have hR := J.regClosureA hA hPl ht
  refine WP.spec_bind (Pₘ := fun sF => XKoQ st H Z.Cs OS ia ie Ac ∅ s sF ∧ XV st H OS Z.V s sF) ?_ fun sF hF => ?_
  · by_cases hf : frame = true
    · rw [if_pos hf]
      refine WP.spec_bind (Pₘ := fun sF => XKoQ st H Z.Cs OS ia ie Ac ∅ s sF ∧ XV st H OS Z.V s sF)
        (tcb.copy_registers_loop0.invA _ hR J.regStartA) fun s' hs' => ?_
      rw [← Endp.set_reg_eqA]
      exact hR s' _ (L.mem s' (Endp.regA dest layout.reg.FAULT_IP)) hs' (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])
    · rw [if_neg hf]
      exact (WP.spec_ok _).2 J.regStartA
  · by_cases hg : gp = true
    · rw [if_pos hg]
      exact WP.spec_mono (tcb.copy_registers_loop1.invA _ hR hF) fun s2 hf => J.regEndA hf
    · rw [if_neg hg]
      exact (WP.spec_ok _).2 (J.regEndA hF)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **TCB CopyRegisters into the caller at a syscall entry** (module docstring). -/
theorem JSyscallA.copyRegsSelfA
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
    (harg : srcSlot ∈ OS) (hsc : capA st s srcSlot = .Thread src) (hself : t = L.curW s)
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
  obtain ⟨xc, hkc, hst, hsp, J1, -, hosk, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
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
  have hts1 : t = L.curW s1 := by rw [eq1]; exact hself
  have hy1 : σ1.kheap (specPtr t) = some (.tcb { xc with tcbState := .restart }) := by
    rw [hself, ← hcur0]
    simp [hσ1, stUpdA, setObjA]
  obtain ⟨xs, hxs, -⟩ := J1.mcp src hsT
  have hbound : vcpu.bound st s1 t = ok (L.mem s1 (tVcpuA t)) := eq_of_spec_fd (vcpu.bound.spec (L := L) s1 t)
  have hg : decide (({ xc with tcbState := .restart } : Tcb).tcbArch.tcbVcpu ≠ none) =
      (L.mem s1 (tVcpuA t) != 0#u64) := by
    obtain ⟨z, hz, h, -⟩ := J1.j.2.1.tcb t ht
    rw [hy1] at hz
    cases hz
    have h' : ({ xc with tcbState := .restart } : Tcb).tcbArch.tcbVcpu = optRefA (L.mem s1 (tVcpuA t)) := h
    rw [h']
    unfold optRefA
    by_cases e : L.mem s1 (tVcpuA t) = 0#u64 <;> simp [e]
  have hbits := tcbCopyRegisters_flagBitsA flags
  have K := J1.copyRegs_stepA (dest := t) (src := src) (p := L.mem s1 (tVcpuA t)) (flags &&& 4#u64 != 0#u64)
    (flags &&& 8#u64 != 0#u64) ht hsT hy1 hxs hbound
  have Rpf := J1.copyRegsRpA hA hPl (dest := t) (src := src) (flags &&& 4#u64 != 0#u64) (flags &&& 8#u64 != 0#u64) htH
  obtain ⟨sG, hrun, σ', hmem, ⟨g, hv, hσ'⟩, w2, hcw2, blk2, KJ⟩ := spec_existsA K
  subst hσ'
  rw [hrun, WP.spec_ok] at Rpf
  obtain ⟨hRp, hcaps⟩ := Rpf
  have hcap2 : ∃ x ∈ OS, capA st sG x = .Thread t :=
    ⟨slot, hslot, by rw [hcaps slot hslot, hosk.capA hslot]; exact hcap⟩
  obtain ⟨sysl2, symL2, userOK2, -, j72⟩ := J1.midFactsA hA hPl htH hRp hcap2
  have J2 := KJ sysl2 symL2 userOK2 (j72 _ _)
  -- the reschedule at the mid state
  have hkcm : (updKSc σ1 (specPtr t) (.tcb { ({ xc with tcbState := .restart } : Tcb) with tcbArch := g })).kheap
      σ.curThread = some (.tcb { ({ xc with tcbState := .restart } : Tcb) with tcbArch := g }) := by
    rw [hself, ← hcur0]
    simp [updKSc, hσ1, stUpdA, setObjA]
  have sact2 : SActA (updKSc σ1 (specPtr t) (.tcb { ({ xc with tcbState := .restart } : Tcb) with tcbArch := g })) :=
    ⟨fun u h => J.sact.f1 u h, ⟨_, hkcm, Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨s3, σ3, hrs, hcw3, hresc, eσ3, W3, K3⟩ := J2.reschedSelf_stepA sact2 (fun u h => J.noSwitch u h)
  have hcsrc : obj.Slot.cap st srcSlot s = ok (.Thread src) := by rw [← hsc]; exact capA_eq s srcSlot
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s3, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbCopyRegisters_acceptedA hstall he hf hcsrc hstallS hr, tcbCopyRegisters_effectsA]
    have hb1 : (flags &&& 1#u64 != 0#u64) = false := by simp [hres1]
    have hb2 : (flags &&& 2#u64 != 0#u64) = false := by simp [hres2]
    have hdest : t = L.curW sG := hts1.trans hcw2.symm
    simp only [hb1, hb2, Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair]
    rw [← Std.bind_assoc, hrun, bind_ok]
    simp only [if_pos hdest, hrs, bind_ok]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ3 m
  have J3 := K3 sysl symL userOK j7
  -- the spec
  have hbits' : (flags &&& 4#u64 != 0#u64) = testBit flags.bv 2 ∧ (flags &&& 8#u64 != 0#u64) = testBit flags.bv 3 :=
    ⟨hbits.2.2.1, hbits.2.2.2⟩
  have hspec := copyRegsSelf_specA (σ1 := σ1) (σ3 := σ3) (t := specPtr t) (src := specPtr src) hy1
    (by rw [hts1]; exact hcur1.symm) (guest := (L.mem s1 (tVcpuA t) != 0#u64)) hg hbits' hmem hresc
  -- the end of the body
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hkc] at h0; cases h0
  have hne2 : σ.curSc ≠ specPtr t := by rw [hself, ← hcur0]; exact ne
  have e1 : σ3.kheap σ.curSc = σ1.kheap σ.curSc := by
    rw [eσ3]
    simp [updKSc, Function.update_of_ne hne2]
  refine ⟨xc, σ1, σ3, s3, hkc, rfl, hsp, hspec, hdec, Z.Q, Z.R, J3, ?_⟩
  refine Sched.BodyEndA.ofRestartSw J hkc (swa_of_choose (by rw [eσ3])) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl)
    (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; rfl) (by rw [eσ3]; exact J.curInv.notRel)
    (fun y' k h => ⟨y', by rw [← e1]; exact h, rfl, rfl, rfl⟩) (fun h => by rw [eσ3] at h; cases h)

end

end

end Fl4ProofsA64.P3
