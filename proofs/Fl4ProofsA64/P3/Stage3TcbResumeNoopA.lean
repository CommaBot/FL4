/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB Resume of a runnable thread at the record**.

`sched.restart` and the spec's `restart` do nothing on a thread that is not stopped, so the record after the caller's
`Restart` is the record of the whole invocation.

* **`JSyscallA.resumeRunnableA`**: `decode_invocation` on a Thread cap with the Resume label at a syscall entry, the
  target running or restarting.

Named premises: [P] `ArchPlat`, `hCs`; [S] `h1` (`numNodes = 1`, the remote stall). Resume of a stopped thread
(inactive or blocked) is `P3/Stage3TcbResumeRqA`.
New module.
-/
import Fl4ProofsA64.P3.Stage3TcbMcpA
import Fl4ProofsA64.P3.TcbInvokeDispatchA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

/-- The spec's Resume of a runnable thread changes nothing. -/
theorem resumeRunnable_specA {σ : State Unit} {t : ObjRef} {y : Tcb} (hk : σ.kheap t = some (.tcb y))
    (hr : runnable y.tcbState = true) :
    (.ok [], σ) ∈ ((fl4InvokeTcb (.resume t)).run σ).1 := by
  have h1 : getThreadState (Z := Unit) t σ = ({(y.tcbState, σ)}, False) := threadGet_eqSc _ hk
  have h : fl4TcbRestart (Z := Unit) t σ = ({((), σ)}, False) := by
    unfold fl4TcbRestart
    rw [nd_bind_oneD h1, Fl4Spec.NonDet.when, if_neg (by simp [hr])]
    rfl
  simp only [fl4InvokeTcb]
  apply mem_liftED
  refine mem_bind_ndD (show ((), σ) ∈ (fl4TcbRestart (Z := Unit) t σ).1 by rw [h]; rfl) ?_
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- A running or restarting thread is not stopped. -/
theorem isStopped_runnableA {s : S} {t : U64} (h : L.mem s (stA t) = sched.TS_RUNNING ∨
    L.mem s (stA t) = sched.TS_RESTART) : sched.is_stopped st s t = ok false := by
  have e : obj.Tcb.state st t s = ok (L.mem s (stA t)) := eq_of_spec_fd (obj.Tcb.state.spec s t)
  unfold sched.is_stopped sched.is_blocked
  rw [e, bind_ok, bind_ok]
  rcases h with h | h <;> rw [h] <;>
    simp [sched.TS_INACTIVE, sched.TS_RUNNING, sched.TS_RESTART, sched.TS_BLOCKED_ON_RECV,
      sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_NTFN, sched.TS_BLOCKED_ON_REPLY]

set_option maxHeartbeats 2000000 in
/-- **TCB Resume of a runnable thread at a syscall entry** (module docstring). -/
theorem JSyscallA.resumeRunnableA
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hlbl : lbl = fl4_abi.label.TCBResume)
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (hrun : y.tcbState = .running ∨ y.tcbState = .restart) :
    ∃ xc σ1 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ1) ∈ ((fl4InvokeTcb (.resume (specPtr t))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ1 m ∧ Sched.BodyEndA σ σ1 m := by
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
  have h1t : ∃ y1, σ1.kheap (specPtr t) = some (.tcb y1) ∧ (y1.tcbState = .running ∨ y1.tcbState = .restart) := by
    by_cases e : specPtr t = σ.curThread
    · exact ⟨{ xc with tcbState := .restart }, by rw [e, hσ1]; simp [stUpdA, setObjA], Or.inr rfl⟩
    · exact ⟨y, by rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne e, hy], hrun⟩
  obtain ⟨y1, hy1, hrun1⟩ := h1t
  have hcode : L.mem s1 (stA t) = sched.TS_RUNNING ∨ L.mem s1 (stA t) = sched.TS_RESTART := by
    have h := (J1.ep.at_tcb ht hy1).st
    rcases hrun1 with e | e <;> rw [e] at h
    · left
      apply UScalar.eq_of_val_eq
      rw [ts_vals.1]; exact h
    · right
      apply UScalar.eq_of_val_eq
      rw [ts_vals.2.1]; exact h
  have hr1 : runnable y1.tcbState = true := by rcases hrun1 with e | e <;> rw [e] <;> rfl
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s1, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbResume_programA (ctx := ⟨len, buf, call, slot, extra⟩) hstall, hr, bind_ok]
    unfold sched.restart
    rw [isStopped_runnableA hcode, bind_ok]
    simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair]
  exact ⟨xc, σ1, s1, hkc, rfl, hsp, resumeRunnable_specA hy1 hr1, hdec, Z.Q, Z.R, J1, Sched.BodyEndA.ofKeep J hkc (Sched.BodyKeepA.refl _)⟩

end

end

end Fl4ProofsA64.P3
