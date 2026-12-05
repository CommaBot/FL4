/-
P3 (aarch64, A64-P3 Stage 3, contract §94): **TCB Suspend at the record**, live VCPU run allowed.

* **`JSyscallA.tcbSuspendA`**: `decode_invocation` on a Thread cap with the Suspend label at a syscall entry: the
  stall, the caller's `Restart`, then `sched.suspend` (`JStage3TA.suspend_liveRecA`). The spec step is
  `fl4InvokeTcb (.suspend t)` at the restarted state. The whole record `JStage3A` holds at the end: the decode-level
  facts (`SysL`, `SymL`, `J7A`) are `JSyscallA.decodeFinA`'s (its Suspend arm is P1's `suspendQAt`, which allows a live
  run), the loop facts `Std6A` and `SchedValidA` are `suspend_liveRecA`'s.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`, the remote stall).
New module.
-/
import Fl4ProofsA64.P3.DelSuspendLiveA
import Fl4ProofsA64.P3.DelSuspendA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.DelRecA
import Fl4ProofsA64.P3.DelJ7LA
import Fl4ProofsA64.P3.DelSpecA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3DelAsmA
import Fl4ProofsA64.P3.Stage3DelAsmTopA
import Fl4ProofsA64.P3.TcbInvokeDispatchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **TCB Suspend at a syscall entry** (module docstring). -/
theorem JSyscallA.tcbSuspendA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSuspend) :
    ∃ xc σ1 σ2 s2 a2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.suspend (specPtr t))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a2) ∧ a2 = a ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, osk0, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have sact : SActA σ1 :=
    { f1 := fun u h => by
        have : σ1.schedulerAction = σ.schedulerAction := rfl
        rw [this, J.act] at h; cases h
      f2 := ⟨{ xc with tcbState := .restart }, by rw [hσ1]; simp [stUpdA, setObjA], Or.inr (Or.inl rfl)⟩ }
  have noSw : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => J.noSwitch u
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  -- the record at the restarted state, in the loop form
  have JT := J1.toTA sact noSw
  have JL : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      s1 a σ1 m := { JT with j7 := J7A.toLA JT.j7 }
  have R6 : VcpuRec6A st Z OS Bf s1 σ1 :=
    ⟨J1.vcSnap, J1.vcSym1, J1.vcSym2, J1.vcBack, J1.runBack, J1.vcOS, J1.sys.sysl.fo, J1.userFr, J1.frTh, J1.bfSpec⟩
  -- the target is no core's idle thread
  have hcap1 : capA st s1 slot = .Thread t := (osk0.capA hslot).trans hcap
  have hy : IsSlotA Z.th slot := by
    by_contra h
    have e := J1.j5.2.2 slot hslot h
    rw [hcap1] at e
    cases e
  obtain ⟨sl, hsl, esl⟩ := hy.absA J1.j.1.place
  obtain ⟨c, hg, hrel⟩ := J1.j.1.st.getAbsA hsl
  rw [esl, capAtA_eq, hcap1] at hrel
  have ec : c = .threadCap (specPtr t) := by
    have h := hrel.2
    cases c <;> simp_all [CapEqA, absCapA]
  have hspec : specCapAtA σ1 sl = some (.threadCap (specPtr t)) := by
    rw [← ec]
    exact (getCap_outA (c := c) (σ' := σ1) hg).2
  obtain ⟨hti, hidles⟩ := JL.notIdle_of_capA JL.sinv.mc.curCore_lt hspec
  have key := JL.suspend_liveRecA (ar := ar) J1.schedValid R6 hCs h1 hmb hmax htu ht (fun _ _ => rfl) hti hidles
  obtain ⟨⟨s2, a2⟩, hsus, ea, sc, σc, σ2, stk', Q, Rl, sp, -, -, -, F, osk, -, J2, sv2, k6⟩ := exists_of_specA key
  simp only at ea hsus osk J2 k6
  subst a2
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSuspend_programA (ctx := ⟨len, buf, call, slot, extra⟩) hstall, hr, bind_ok, hsus]
    simp only [bind_ok, uncurry_apply_pair]
  have hm : ((), σ2) ∈ ((fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ1).1 := by
    rw [sp]; rfl
  -- the body-end facts: the cancel and the suspension are an `RsA` step, a `DelStepA` step
  have hBody : BodyEndA σ σ2 m := by
    obtain ⟨⟨_, σx⟩, hc, hs⟩ := hm
    have R1 : RsA σ1 σx := (fl4CancelRun_dlA (specPtr t) σ1 _ hc).rs
    have R2 : RsA σx σ2 := suspend_rsA (specPtr t) σx _ hs
    have K : DelStepA σ1 σ2 := (PreO.trans R1 R2).step JL.sinv.curSc
    obtain ⟨hB, hcur, -⟩ := BodyOKA.stepA (J.delRestartBodyA xc hkc).1 K
    exact ⟨hB, hcur⟩
  have hspecI : (.ok [], σ2) ∈ ((fl4InvokeTcb (.suspend (specPtr t))).run σ1).1 := by
    obtain ⟨⟨_, σx⟩, hc, hs⟩ := hm
    simp only [fl4InvokeTcb, invokeTcb]
    exact mem_bindE_okD (mem_liftED hc) (mem_liftED (mem_bind_ndD hs rfl))
  obtain ⟨-, -, sysl, symL, -, -, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  have X := (k6 _ rfl J1.j5.2.1 (Std6A.ofJA J1)).ghostA Z.G Q Rl Z.hw
  have fx : DelCapFxA st Z H s1 :=
    { fhSlot := fun t ht => isSlot_fhA ((J1.sr.thT t).2 ht)
      fhOK := J1.fhOK
      ptCapIn := J1.ptCapIn }
  have fx2 : DelCapFxA st Z H s2 := fx.keepA st J1.j5.2.1 fun y hy => osk.capA hy
  have J3 : JStage3TA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stk' κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := { J2 with j7 := j7 }
  exact ⟨xc, σ1, σ2, s2, a, hkc, rfl, hsp, hspecI, hdec, rfl, Q, Rl, stk',
    J3.toJA sysl X.vcSym1 X.vcSym2 X.heapWin X.coresAll fx2.ptCapIn symL fx2.fhOK X.zwf sv2 X.utWin X.devWin X.vcBack
      X.runBack X.vcSnap X.vcOS X.userFr X.frTh X.bfSpec, hBody⟩

end

end

end Fl4ProofsA64.P3
