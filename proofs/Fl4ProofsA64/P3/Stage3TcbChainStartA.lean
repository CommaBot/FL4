/-
P3 (aarch64, A64-P4 `tcbcfg`, CP2): **the start of a TCB install chain at a syscall entry**: the (quiet) remote stall, the
caller's restart, and the chain's records at the restarted state.

* **`JSyscallA.tcbChainStartA`**: from the entry record and the entry agreement `hag` of the frame words `Ag`:
  `tcb::restart_caller` and the spec's `setThreadState cur .restart` (the same step `restartDelGA` takes), the chain record
  `TcbMidA` at the restarted state, and P1's `DelIn` (at the entry state `s`) with `DelR s s1` (`tcb.restart_caller.delR`
  after the stall), the inputs `TcbMidA.chainStepA` carries along the chain.

Named premises: those of `JSyscallA.restartDelGA` (`hCl`, `hCnt`, `hag` [S]), [P] `ArchTotal`, `ArchPlat`; [S] the stall
`hstall` (`numNodes = 1`). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbChainA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64}

set_option maxHeartbeats 8000000 in
/-- **The start of a chain** (module docstring). -/
theorem JSyscallA.tcbChainStartA [PlainStore st] (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ) (hCl : Clock a σ.machineState) (hag : FrAgA st OS Ag s σ)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {t : U64} (hcap : capA st s slot = .Thread t) (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    ∃ (x : Fl4SpecA64.Tcb),
      σ.kheap σ.curThread = some (.tcb x) ∧
      tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      (∀ y ∈ OS, capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = capA st s y) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      TcbMidA st AR Clock σ.curThread Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa Ag
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) m ∧
      ∃ (Vc Ub Pt Ac1 : Set U64) (K0 : capability.Cap → Prop) (Ty : S → Prop)
        (I : DelIn st ar H Z.Cs OS Vc Ub Pt K0 Ty s),
        DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨x, hkx, -, -, J', -, hOK, -⟩ := J.toJStage3A.of_restartCurA (J.toJStage3A.sysPlace hext hsl hcov)
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  obtain ⟨x2, hkx2, heq, hset, -, -, -, -, -⟩ := J.toJEntA.restartA (J.toJStage3A.sysPlace hext hsl hcov) J.symL
    J.running RS.cur RS.vs RS.vc
  obtain rfl : x = x2 := by
    rw [hkx] at hkx2
    cases hkx2
    rfl
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, heq]
  have noSw : ∀ u, (stUpdA σ σ.curThread x .restart).schedulerAction ≠ .switchThread u := fun u h => by
    have h' : σ.schedulerAction = .switchThread u := h
    rw [J.act] at h'
    cases h'
  have sact : SActA (stUpdA σ σ.curThread x .restart) :=
    { f1 := fun u h => absurd h (noSw u)
      f2 := ⟨{ x with tcbState := .restart }, by simp [stUpdA, setObjA], Or.inr (Or.inl rfl)⟩ }
  have V : ValidMachineTimeA (stUpdA σ σ.curThread x .restart) := J.validTime
  have CE : CurEntryGA (stUpdA σ σ.curThread x .restart) :=
    (CurEntryGA.of_cur J.toJStage3EntryA.curInv J.toJStage3EntryA.offReady J.sr.inv).keepA
      (tcbW_tmA (x' := { x with tcbState := .restart }) hkx (fun _ h => h)).2.2.2 (BitVec.le_refl _)
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  have hta : TcbAddr (L.curW s) := J.sr.core.tcbs _ htZ
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have JT0 := J.toJStage3A.toTA J.sact J.noSwitch
  have JL0 : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      s a σ m := { JT0 with j7 := J7A.toLA JT0.j7 }
  have fa : FrAgA st OS Ag (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stUpdA σ σ.curThread x .restart) :=
    FrAgA.stepA hag (fun b lv => FrameWordLive.keepA (fun u hu => hOK.capA hu) lv)
      (fun b al lv => mem_wr_ne' sA al fun e =>
        JL0.frw_offStepNA J.sys.sysl.fo al lv
          (e ▸ Or.inl (Or.inr (stA_tcbStepWA (fun t ht => J.sr.core.tcbs t ht) htZ)))) rfl
  have B := J.delRestartBodyA x hkx
  refine ⟨x, hkx, hr, fun y hy => hOK.capA hy, hset,
    { J := J', sact := sact, nsw := noSw, body := B.1, own := B.2, time := ⟨V, hCl, hCnt, CE⟩, fr := fa }, ?_⟩
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra := by
    have := J.decPreA hsl hext
    rwa [hcap] at this
  have P := J.toJStage3A.sysPlace hext hsl hcov
  have st1 := (WP.spec_ok _).1 (hstall ▸ smp.remote_tcb_stall.delS hA D I a t)
  have R1 := (WP.spec_ok _).1 (hr ▸ tcb.restart_caller.delR I D P J.sys.sysl J.symL st1.1.1 st1.1.2 st1.2.1 st1.2.2)
  exact ⟨_, _, _, _, _, _, I, R1.2⟩

end

end

end Fl4ProofsA64.P3
