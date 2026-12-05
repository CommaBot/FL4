/-
P3 (aarch64, A64-P3 Stage 4, line tcbregr): **TCB ReadRegisters (Send, no source suspension) at the record**.

* **`JSyscallA.readRegsSendA`**: `decode_invocation` on a Thread cap with the ReadRegisters label, `Call` flag clear,
  suspension bit clear, at a syscall entry: the caller's `Restart`, no further write (the spec's source read is the
  identity on the state), then the caller's `Running` (`vspace.reply1 … false`, i.e. `replyOneMidA` with an empty body
  between `Restart` and `Running`; the shape SetFlags uses).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall); decode-site facts `hlen`, `hf`, `hn`, `hlo`, `hhi`, `hself` (the target is not the caller). The decode
succeeds; the `Err` returns are not lifted (`Stage3DecErrTcbRegsA`). New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3ReplyMidA
import Fl4ProofsA64.P3.Stage3TcbBodyA
import Fl4ProofsA64.P3.TcbReadJointA
import Fl4ProofsA64.P3.TcbInvokeReadPostA
import Fl4ProofsA64.P3.TcbInvokeRegisterSelectA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.Stage3SignalIdleA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The spec's Send ReadRegisters** from the state after the caller's `Restart`: the source read does not change
the state and the finish sets the caller `Running`; `σ3` is any state the finish (`Call` clear) reaches. -/
theorem readRegsSend_performA {σ1 σ3 : State Unit} {t : ObjRef} {src : Tcb} {count : Word} {blk don : Bool}
    {words : List Data} (hsrc : σ1.kheap t = some (.tcb src))
    (h : ((), σ3) ∈ ((do
      Fl4Spec.NonDet.when false (Fl4SpecA64.replyFromKernel (Z := Unit) σ1.curThread (0, words))
      Fl4SpecA64.setThreadState (Z := Unit) σ1.curThread .running) σ1).1) :
    (.ok [], σ3) ∈ ((fl4PerformInvocation blk false don
      (.invokeTCB (.readRegisters t false count ArchDefaultExtraRegisters))).run σ1).1 := by
  unfold fl4PerformInvocation
  rw [run_bind_okD (readRegsSpec_noSuspendA hsrc count)]
  refine mem_bindE_okD (a := ()) (s' := σ3) (mem_liftED ?_) ?_
  · unfold fl4FinishTcbReply
    exact mem_bind_ndD (x := (σ1.curThread, σ1)) (by rfl) h
  · rw [run_returnOkD]; exact Set.mem_singleton _

set_option maxHeartbeats 4000000 in
/-- **TCB ReadRegisters (Send, no suspension) at a syscall entry** (module docstring). -/
theorem JSyscallA.readRegsSendA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, false, slot, extra⟩ 1#u64 = ok count)
    (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s) (hsuspend : (flags &&& 1#u64) = 0#u64) :
    ∃ xc σ1 σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ3) ∈ ((fl4PerformInvocation blk false don
        (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false don false buf extra =
        ok (.Ok (), s3, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  set c0 := L.curW s with hc0
  have hcZ : c0 ∈ Z.T := J.sr.curT
  have hcur1 : L.curW s1 = c0 := specPtr_inj (J1.j.1.sch.curThread.symm.trans ct)
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  -- the current thread's facts at the state after the Restart
  have hscx1 : L.mem s (scA c0) ≠ 0#u64 := RS.cur.2.1
  set w := L.mem s (scA c0) with hw
  have hwC : w ∈ Z.C := J.j.1.rest.scMem c0 hcZ hscx1
  have farA : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem s1 (wa c0 K) = L.mem s (wa c0 K) := by
    have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
    have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
    intro K k1 k2 k3
    exact mem_wr_ne' sA (field_aligned hca k1 k2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hca hca (by simp) k1 (fun _ => by simpa using Ne.symm k3))
  have hscU : L.mem s1 (scA c0) = w := farA 3464#u64 (by simp) (by simp) (by simp)
  have hiqU : L.mem s1 (inqA c0) = L.mem s (inqA c0) := farA 3592#u64 (by simp) (by simp) (by simp)
  have hscx : xc.tcbSchedContext = some (scRenA m w) := by
    obtain ⟨z, hz, -, hsx⟩ := J.j.1.sch.tcb c0 hcZ
    rw [← ct, hkc] at hz; cases hz
    rw [hsx]; unfold optScA; rw [← hw, if_neg hscx1]
  have hpos : ∃ z k, σ1.kheap (scRenA m w) = some (.schedContext z k) ∧ 0 < z.scRefillMax := by
    have hbx := J.sys.ent.bxi
    obtain ⟨-, -, -, -, hS⟩ := hbx
    have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
    have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 RS.cur.2.2
    obtain ⟨z, k, ez, ezr⟩ := J.j.1.rest.refillMax w hwC
    have e3 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e3] at hrm
    have hp0 : 0 < z.scRefillMax := by
      rw [ezr]; exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
    refine ⟨z, k, ?_, hp0⟩
    simp only [hσ1, stUpdA, setObjA]
    rw [Function.update_of_ne (fun e => by rw [e, hkc] at ez; cases ez)]; exact ez
  have hrq : σ1.curThread ∉ σ1.releaseQueue := by
    show σ.curThread ∉ σ.releaseQueue
    rw [ct, J.j.1.rest.rel]; intro hm
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
    have e' : q = c0 := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact hcZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  have h10 : σ1.kheap σ1.curThread = some (.tcb { xc with tcbState := .restart }) := by
    simp only [hσ1, stUpdA, setObjA, Function.update_self]
  -- the program
  have hprog : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false don false buf extra =
      (do let s4 ← vspace.reply1 st s1 c0 false 0#u64; ok (core.result.Result.Ok (), s4, a)) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbReadRegisters_acceptedA hstall hlen hf hn hlo hhi hself hr]
    have hcall : (⟨len, buf, false, slot, extra⟩ : tcb.Ctx).call = false := rfl
    rw [hcall, hsuspend]
    simp only [bne_self_eq_false, tcbReadRegisters_sendA, Bool.false_eq_true, ite_false, bind_ok,
      uncurry_apply_pair, Std.bind_assoc, hcur1]
    simp only [vspace.reply1, Bool.false_eq_true, ite_false, bind_ok]
  have R := J1.replyOneMidA (Q0 := Z.Q) (R0 := Z.R) (WritesIn.refl _ _) (PreO.refl σ1)
    ⟨fun p x h => ⟨x, h, rfl, rfl, rfl, rfl, rfl⟩, fun p z k h => ⟨z, k, h, rfl⟩, fun p z k h => ⟨z, k, h, rfl⟩⟩
    (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ _ => rfl)
    J1.sr J1.ep J1.ntfn J1.reply J1.mcp J1.yieldRel J1.sinv J1.sidle J1.runVcpu J1.blkQ J1.schedValid
    (BXI.blk J1.sys.ent.bxi)
    J1.sr.sch.curThread h10 rfl (by rw [hcur1, hscU]; exact hscx1) (by rw [hcur1, hscU]; exact RS.cur.2.2)
    (by rw [hcur1, hiqU]; exact RS.cur.1) hrq (by rw [hcur1, hscU]; exact hwC)
    (by rw [hcur1, hscU]; exact hscx) (by rw [hcur1, hscU]; exact hpos) false 0#u64
    (fun s' h2 σX => by
      have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk false don false buf extra =
          ok (core.result.Result.Ok (), s', a) := by rw [hprog, ← hcur1, h2, bind_ok]
      obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
        (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
        (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
          DecArmS1aC, capFam])
        (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σX m
      exact ⟨sysl, symL, userOK, j7⟩)
  rw [hcur1] at R
  obtain ⟨s3, e3, σ3, hrun, hsh, Q, Rl, J2⟩ := exists_of_specA R
  have hsrc : σ1.kheap (specPtr t) = some (.tcb y) := hy
  have same : updKSc σ1 (specPtr t) (.tcb y) = σ1 := by
    unfold updKSc; rw [← hy, Function.update_eq_self]
  refine ⟨xc, σ1, σ3, s3, hkc, rfl, hsp, readRegsSend_performA hsrc hrun, ?_, Q, Rl, J2,
    Sched.BodyEndA.ofTcbReply J hkc hy same.symm hsh⟩
  rw [hprog, e3, bind_ok]

end

end

end Fl4ProofsA64.P3
