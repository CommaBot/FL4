/-
P3 (aarch64, A64-P3 Lift 3b labels): **TCB SetTimeoutEndpoint with a null handler on another thread, at the record**.

* **`setTimeoutNull_invokeA`** / **`setTimeoutNull_invokeErrA`**: the spec's `fl4InvokeTcb (.threadControlCaps ..)` with only
  the timeout part (slot 4, a null cap: delete and no insert) from its `fl4CapDelete` outcome.
* **`JSyscallA.setTimeoutNullA`**: `decode_invocation` on a Thread cap with the SetTimeoutEndpoint label whose extra
  slot holds a null cap: `restartDelA`, the delete of slot 4, `still_valid` skipped (`new_cap.is_null`). No word is
  written, so the record is the deletion loop's (`DelXA6.toStage3A`), the body frame is the delete's.

Named premises: those of `JSyscallA.restartDelA` and [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; [S] `h1`.
The non-null handler (a `cdt::insert` after the delete) and the `Err` returns before the delete are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbBufA
import Fl4ProofsA64.P3.TcbInvokeTimeoutA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem setTimeoutNull_invokeA {σ1 σd : Fl4SpecA64.State Unit} {t : U64} (κs κsrc : CslotPtr)
    (hdel : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 4)).run σ1).1) :
    (.ok [], σd) ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none (some (.nullCap, κsrc)) none none none)).run σ1).1 := by
  refine tcbSetTimeoutEndpoint_specPostA ?_
  simp only [fl4InstallTcbCap]
  refine mem_bindE_okD (a := ()) (s' := σd) hdel ?_
  simp [Fl4Spec.NonDetE.unlessE, run_returnOkD]

theorem setTimeoutNull_invokeErrA {σ1 σd : Fl4SpecA64.State Unit} {t : U64} (κs κsrc : CslotPtr)
    (hdel : (.error (), σd) ∈ ((fl4CapDelete (Z := Unit) (specPtr t, tcbCnodeIndex 4)).run σ1).1) :
    (.error (), σd) ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none (some (.nullCap, κsrc)) none none none)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) (specPtr t) κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  have hrk : (.ok (), σ1) ∈ ((NonDetE.returnOk (ε := Unit) ()).run σ1).1 := by rw [run_returnOkD]; simp
  simp only [fl4InvokeTcb, hSkip]
  refine mem_bindE_okD (a := ()) (s' := σ1) hrk ?_
  simp only [fl4InstallTcbCap]
  exact mem_bindE_errD (mem_bindE_errD hdel)

section
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **TCB SetTimeoutEndpoint with a null handler on another thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setTimeoutNullA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hFrSc : FinBodySpecA Fl4SpecA64.fl4FinaliseCap .schedContext σ.curThread m (DelPrA m n))
    (hFrThr : FinBodySpecA Fl4SpecA64.fl4FinaliseCap .thread σ.curThread m (DelPrA m n))
    {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hlbl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 0#u64 = ok (.Ok src))
    (hnullh : capA st s src = .Null) (κsrc : CslotPtr) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun κs => .threadControlCaps (specPtr t) κs none (some (.nullCap, κsrc)) none none none) r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 4) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 4, by decide, rfl⟩⟩
  have hslotIdx : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = cslotAddrA sl := by
    have h4 : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
    rw [slotIdx_addrA, h4]
    unfold cslotAddrA
    show _ = slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 4))
    rw [ofBl_tcbIdx 4 (by decide)]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok (cslotAddrA sl) := by
    rw [← hslotIdx]; exact tcb_slot_val _ _
  obtain ⟨xr, heq, hset, D1, hdelWP⟩ := J.restartDelA s a σ m hPl hCnt hslot hcov hext P hCl hCs hFrSc hFrThr sl hAd
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hslot hcov hext
  have e1 : stUpdA σ σ.curThread xr .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, heq]
  obtain ⟨⟨r, sd, ad⟩, hdel0, σd, Gd, Dd, hres, hW⟩ := spec_existsA hdelWP
  have sysd := J.sysDelSlotA hA hPl hslot hcov hext hcap layout.tcb.SLOT_TIMEOUT_HANDLER
    (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) hstall hr (r := r) (sd := sd) (ad := ad)
    (by rw [hslotIdx]; exact hdel0)
  have hCap : obj.Slot.cap st src s = ok .Null := by rw [capA_eq, hnullh]
  have hValid : faults.valid_fault_handler .Null = ok true := rfl
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      (do
        let (r, sFinal, aFinal) ← tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t
          slot layout.tcb.SLOT_TIMEOUT_HANDLER .Null src
        ok (r, sFinal, aFinal)) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetTimeoutEndpoint_selectedA hstall he hCap hValid hr]
  rcases hres with ⟨hr1, hnull, hspec⟩ | ⟨hr1, hspec⟩
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, -⟩, Binv, Own⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), sd, ad) := by
      rw [hdecBase]
      simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, cap_is_null_nullA, if_true]
    refine ⟨.Ok (), sd, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw, Ac', Bf',
      stack', Jd, Or.inl ⟨rfl, fun κs => ?_, Binv.1, Binv.2.1⟩⟩
    rw [e1] at hspec
    exact setTimeoutNull_invokeA κs κsrc hspec
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, -⟩, hpre⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    have hdecP : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Err .Preempted, sd, ad) := by
      rw [hdecBase]
      simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
    refine ⟨.Err .Preempted, sd, ad, hdecP, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw,
      Ac', Bf', stack', Jd, Or.inr ⟨rfl, fun κs => ?_, hpre.1, hpre.2⟩⟩
    rw [e1] at hspec
    exact setTimeoutNull_invokeErrA κs κsrc hspec

end

end

end

end Fl4ProofsA64.P3
