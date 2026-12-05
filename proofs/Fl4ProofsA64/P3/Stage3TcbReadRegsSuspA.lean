/-
P3 (aarch64, A64-P3 Stage 4, line tcbregr): **TCB ReadRegisters (Send) with source suspension at the record**.

* **`JSyscallA.readRegsSendSuspA`**: `decode_invocation` on a Thread cap with the ReadRegisters label, `Call` flag clear,
  suspension bit set, target not the caller, at a syscall entry: the caller's `Restart`, the suspension of the source
  (`JSyscallA.suspendMidA`: cancel the VCPU run, then `sched.suspend`), then the caller's `Running`
  (`JStage3A.replyOneA` at the mid state, whose caller facts are `SuspCallerA`'s).
* `BodyEndA.ofReplyMid`: the body-end facts across a one-word reply from a mid state with the body-end facts.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`
(`numNodes = 1`, the remote stall); decode-site facts `hlen`, `hf`, `hn`, `hlo`, `hhi`, `hself`. The `Err` returns are
not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbReadRegsA
import Fl4ProofsA64.P3.Stage3TcbSuspendArmA
import Fl4ProofsA64.P3.Stage3RecvPreA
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

/-- **`BodyEndA` across a one-word reply from a mid state** (module docstring). -/
theorem Sched.BodyEndA.ofReplyMid {σ2 σ3 : State Unit} {x : Tcb} (hB : BodyEndA σ σ2 m)
    (hns : ∀ u, σ2.schedulerAction ≠ .switchThread u) (hsc : ∃ y k, σ2.kheap σ2.curSc = some (.schedContext y k))
    (hk : σ2.kheap σ2.curThread = some (.tcb x)) (hS : ReplyShapeA σ2 σ3 x) : BodyEndA σ σ3 m := by
  obtain ⟨uc, e3⟩ := hS
  subst e3
  obtain ⟨y0, j, h0⟩ := hsc
  have ne : σ2.curSc ≠ σ2.curThread := fun e => by rw [e, hk] at h0; cases h0
  refine ⟨hB.1.stepEq (fun u h => absurd h (hns u)) rfl rfl rfl rfl rfl rfl (fun y' k' h => ?_) (fun _ x' hx' => ?_), hB.2⟩
  · simp only [setObjA, Function.update_of_ne ne] at h
    exact ⟨y', h, rfl, rfl, rfl⟩
  · simp only [setObjA, Function.update_self, Option.some.injEq, KernelObject.tcb.injEq, replyTcbA] at hx'
    subst hx'
    exact Or.inl rfl

/-- **The spec's Send ReadRegisters with suspension** from the state after the caller's `Restart`. -/
theorem readRegsSend_performSuspA {σ1 σx σ2 σ3 : State Unit} {t : ObjRef} {src : Tcb} {count : Word} {blk don : Bool}
    {words : List Data} (hc : fl4CancelRun (Z := Unit) t σ1 = ({((), σx)}, False))
    (hs : Fl4SpecA64.suspend (Z := Unit) t σx = ({((), σ2)}, False)) (hsrc : σ2.kheap t = some (.tcb src))
    (h : ((), σ3) ∈ ((do
      Fl4Spec.NonDet.when false (Fl4SpecA64.replyFromKernel (Z := Unit) σ2.curThread (0, words))
      Fl4SpecA64.setThreadState (Z := Unit) σ2.curThread .running) σ2).1) :
    (.ok [], σ3) ∈ ((fl4PerformInvocation blk false don
      (.invokeTCB (.readRegisters t true count ArchDefaultExtraRegisters))).run σ1).1 := by
  unfold fl4PerformInvocation
  rw [run_bind_okD (tcbReadRegisters_specA true count hc hs hsrc)]
  refine mem_bindE_okD (a := ()) (s' := σ3) (mem_liftED ?_) ?_
  · unfold fl4FinishTcbReply
    exact mem_bind_ndD (x := (σ2.curThread, σ2)) (by rfl) h
  · rw [run_returnOkD]; exact Set.mem_singleton _

set_option maxHeartbeats 4000000 in
/-- **TCB ReadRegisters (Send, source suspended) at a syscall entry** (module docstring). -/
theorem JSyscallA.readRegsSendSuspA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 1#u64 = ok count)
    (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s) (hsuspend : (flags &&& 1#u64) ≠ 0#u64) :
    ∃ xc σ1 σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ3) ∈ ((fl4PerformInvocation blk false don
        (.invokeTCB (.readRegisters (specPtr t) true count.bv ArchDefaultExtraRegisters))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false don false buf extra =
        ok (.Ok (), s3, a) ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hcur1 : L.curW (L.wr s (stA (L.curW s)) sched.TS_RESTART) = L.curW s :=
    specPtr_inj (J1.j.1.sch.curThread.symm.trans ct)
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have hb : ((flags &&& 1#u64) != 0#u64) = true := bne_iff_ne.2 hsuspend
  obtain ⟨xc', σ1, σ2, s2, a2, hkc', e1, hsp', -, -, -, Q, Rl, stk', Jm, hB, hsus, ⟨σx, hdetx, hsuspx⟩, hcal⟩ :=
    J.suspendMidA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC (lbl := fl4_abi.label.TCBSuspend) rfl
      (blk := blk) (call := false) (don := don) (len := len) (buf := buf)
  have hxx : xc = xc' := by rw [hkc] at hkc'; exact KernelObject.tcb.inj (Option.some.inj hkc')
  subst hxx
  obtain ⟨hx2, hsc2, hiq2, hrq2, hns2, -, -⟩ := hcal hself
  have hcur2 : L.curW s2 = L.curW s := Sched.curW_keptA J.toJStage3A Jm hB.2
  have hct2 : σ2.curThread = specPtr (L.curW s) := hB.2.trans ct
  have hprog : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false don false buf extra =
      (do let s4 ← vspace.reply1 st s2 (L.curW s) false 0#u64; ok (core.result.Result.Ok (), s4, a)) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbReadRegisters_acceptedA hstall hlen hf hn hlo hhi hself hr]
    have hcall : (⟨len, buf, false, slot, extra⟩ : tcb.Ctx).call = false := rfl
    rw [hcall, hb]
    simp only [tcbReadRegisters_sendA, ↓reduceIte, bind_ok, hsus, uncurry_apply_pair, Std.bind_assoc, hcur1]
    simp only [vspace.reply1, Bool.false_eq_true, ite_false, bind_ok]
  have hkx : σ2.kheap σ2.curThread = some (.tcb { xc with tcbState := .restart }) := by rw [hct2]; exact hx2
  have R := Jm.replyOneA (x := { xc with tcbState := .restart }) hkx (Or.inl rfl)
    (by rw [hcur2, hsc2]; exact RS.cur.2.1) (by rw [hcur2, hsc2]; exact RS.cur.2.2)
    (by rw [hcur2]; exact hiq2) (by rw [hct2]; exact hrq2) false 0#u64
    (fun s' h2 σX => by
      have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false don false buf extra =
          ok (core.result.Result.Ok (), s', a) := by rw [hprog, ← hcur2, h2, bind_ok]
      obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  rw [hcur2] at R
  obtain ⟨s3, e3, σ3, hrun, hsh, Q', Rl', J3⟩ := exists_of_specA R
  obtain ⟨y, hy, -⟩ := Jm.mcp t ht
  refine ⟨xc, σ1, σ3, s3, hkc, e1, hsp', readRegsSend_performSuspA hdetx hsuspx hy hrun, ?_, Q', Rl', stk', J3,
    Sched.BodyEndA.ofReplyMid hB hns2 Jm.sinv.curSc hkx hsh⟩
  rw [hprog, e3, bind_ok]

end

end

end Fl4ProofsA64.P3
