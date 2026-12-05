/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **the SetPriority decode arm for an endpoint-blocked target**.

* **`tcbPriority_specOfA`**: `invokeTcb` of the priority update, given `setPriority`'s result.
* **`JSyscallA.setPrioEpA`**: `decode_invocation` at a syscall entry (record step `JStage3A.prioEp_stepA`).

Named premises: as `JSyscallA.setPrioPlainA`, plus [P] `hmb`, `hmax`, `htu`. The `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioEpA
import Fl4ProofsA64.P3.Stage3TcbBodyA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem tcbPriority_specOfA {σ σ' : State Unit} {t auth : ObjRef} {slot : CslotPtr} {prio : Priority}
    (hSet : setPriority (Z := Unit) t prio σ = ({((), σ')}, False)) :
    (fl4InvokeTcb (.threadControlSched t slot none none (some (prio, auth)) none)).run σ =
      ({(.ok [], σ')}, False) := by
  simp only [fl4InvokeTcb, fl4InstallTcbCap, Fl4Spec.NonDet.maybeM]
  rw [run_bind_okD (run_returnOkD () σ),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl),
    run_bind_okD (run_liftE_stD hSet),
    run_bind_okD (run_liftE_stD (m := Fl4Spec.NonDet.pure ()) rfl)]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **TCB SetPriority of an endpoint-blocked thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setPrioEpA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t p auth argSlot : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (htc : specPtr t ≠ σ.curThread)
    {p0 : ObjRef} (hb : epBlocked y.tcbState = some p0) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (∀ κs : CslotPtr, (.ok [], σ2) ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
        (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have ha : tcb.thread_arg st s argSlot 1#u64 = ok (.Ok auth) := by
    unfold tcb.thread_arg
    rw [capA_eq, bind_ok, hac]
  have hy1 : σ1.kheap (specPtr t) = some (.tcb y) := by
    rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne htc]; exact hy
  have hSt : StEqA Z.T (L.mem s1) σ1 := fun u hu z hz => (J1.ep.at_tcb hu hz).st
  have hWidth : p.val < 256 := by
    obtain ⟨x, -, hw⟩ := J.mcp auth haT
    have hv : p.val ≤ (L.mem s (mcpA auth)).val := Nat.le_of_not_lt hle
    rw [hw.1] at hv
    exact Nat.lt_of_le_of_lt hv x.tcbMcpriority.isLt
  have hbst : (∃ e r d, y.tcbState = .blockedOnReceive e r d) ∨ ∃ e d, y.tcbState = .blockedOnSend e d := by
    revert hb
    cases y.tcbState <;> simp [epBlocked]
  have hnr : ¬ runnable y.tcbState = true := by
    rcases hbst with ⟨e', r, d, h⟩ | ⟨e', d, h⟩ <;> rw [h] <;> simp [runnable]
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    have x := hCs _ (J1.sr.core.aff t ht)
    have y := hCs _ J1.sr.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hnq : ∀ d q, specPtr t ∉ σ1.readyQueues d q := fun d q hm => by
    obtain ⟨z, hz, hr⟩ := J1.sr.run.1 d q _ hm
    rw [hy1] at hz; cases hz
    exact hnr hr
  have hq0 : (L.mem s1 (inqA t) &&& sched.Q_QUEUED) = 0#u64 := J1.sr.toSchedSRN.qBit0 ht hon1 hnq
  have hcurNe : t ≠ L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) := fun e => htc (by
    rw [show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.curW s1 from rfl] at e
    rw [e, ← J1.sr.sch.curThread]
    rfl)
  have hc : m.curCore < fl4A64Platform.numNodes := by rw [J1.sr.sch.core]; exact hCs _ J1.sr.sch.cpuCs
  have hns1 : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => J.noSwitch u
  obtain ⟨s3, σ3, hsp1, hSpec, hK, hJ⟩ := J1.prioEp_stepA (st := st) (ar := ar) hc hmb hmax htu hns1 ht hWidth hy1 hq0 hb
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s3, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl, tcbSetPriority_postA hstall he hp ha hle hr,
      hsp1, bind_ok]
  have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
  have blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3 := by
    have h := sched.set_priority.blk (st := st) s1 t p (BXI.blk J1.sys.ent.bxi) htH hWidth
      (fun e => absurd e hcurNe) (fun e => absurd e hcurNe) (fun e => absurd e hcurNe)
    rw [hsp1, WP.spec_ok] at h
    exact h.1
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    σ3 m
  obtain ⟨Q, Rl, J2⟩ := hJ (BlkOK.bxi blk) sysl symL userOK j7
  refine ⟨xc, σ1, σ3, s3, hkc, rfl, hsp, fun κs => ?_, hdec, Q, Rl, J2, Sched.BodyEndA.ofKeep J hkc hK⟩
  rw [tcbPriority_specOfA hSpec]
  rfl

end

end

end Fl4ProofsA64.P3
