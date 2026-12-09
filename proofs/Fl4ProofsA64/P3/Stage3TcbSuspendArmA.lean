/-
P3 (aarch64, A64-P3 Stage 3, contract §94): **TCB Suspend at the record**, live VCPU run allowed.

* **`JSyscallA.tcbSuspendA`**: `decode_invocation` on a Thread cap with the Suspend label at a syscall entry: the
  stall, the caller's `Restart`, then `sched.suspend` (`JStage3TA.suspend_liveRecA`). The spec step is
  `fl4InvokeTcb (.suspend t)` at the restarted state. The whole record `JStage3A` holds at the end: the decode-level
  facts (`SysL`, `SymL`, `J7A`) are `JSyscallA.decodeFinA`'s (its Suspend arm is P1's `suspendQAt`, which allows a live
  run), the loop facts `Std6A` and `SchedValidA` are `suspend_liveRecA`'s.

**tcbregr refactor**: the proof is `JSyscallA.suspendMidA`, which also exports the decode program's `hsus`, the spec
membership of the cancel+suspend and, when the target is not the caller, `SuspCallerA` (the caller's facts at the mid
state: its TCB still `Restart`, its SC word, its release flag and queue). `tcbSuspendA` is its corollary (statement
unchanged), the mid state starts the Send / Call tails of ReadRegisters with the suspension bit.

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
import Fl4ProofsA64.P3.Stage3SuspOffQA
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

/-- **The caller's facts after `Restart` and the suspension of another thread** (module docstring). -/
structure SuspCallerA (st : machine.Store S) [L : LawfulStore st] (σ σ2 : State Unit) (s s2 : S) (c0 : U64)
    (xc : Fl4SpecA64.Tcb) : Prop where
  tcb : σ2.kheap (specPtr c0) = some (.tcb { xc with tcbState := .restart })
  sc : L.mem s2 (scA c0) = L.mem s (scA c0)
  iq : (L.mem s2 (inqA c0) &&& sched.Q_RELEASE) = 0#u64
  rq : specPtr c0 ∉ σ2.releaseQueue
  noSw : ∀ u, σ2.schedulerAction ≠ .switchThread u
  offq : OffQ0A (specPtr c0) σ2
  frames : ∀ p b sz, σ.kheap p = some (.archObj (.dataPage b sz)) → σ2.kheap p = some (.archObj (.dataPage b sz))

set_option maxHeartbeats 4000000 in
/-- **TCB Suspend at a syscall entry, with the mid-state facts** (module docstring). -/
theorem JSyscallA.suspendMidA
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
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ BodyEndA σ σ2 m ∧
      sched.suspend st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t = ok (s2, a) ∧
      (∃ σx, fl4CancelRun (Z := Unit) (specPtr t) σ1 = ({((), σx)}, False) ∧
        Fl4SpecA64.suspend (Z := Unit) (specPtr t) σx = ({((), σ2)}, False)) ∧
      (t ≠ L.curW s → SuspCallerA st σ σ2 s s2 (L.curW s) xc) := by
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
  have R6 : VcpuRec6A st Z H OS Bf s1 σ1 :=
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
  obtain ⟨⟨s2, a2⟩, hsus, ea, sc, σc, σ2, stk', Q, Rl, sp, hcan, -, -, F, osk, -, J2, sv2, k6, KB⟩ := exists_of_specA key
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
  obtain ⟨⟨_, σx⟩, hcx, hsx⟩ := id hm
  have K : DelStepA σ1 σ2 := by
    have R1 : RsA σ1 σx := (fl4CancelRun_dlA (specPtr t) σ1 _ hcx).rs
    have R2 : RsA σx σ2 := suspend_rsA (specPtr t) σx _ hsx
    exact ((PreO.trans R1 R2).step JL.sinv.curSc).toDelStepA
  have hdetx : fl4CancelRun (Z := Unit) (specPtr t) σ1 = ({((), σx)}, False) := (fl4CancelRun_detA JL ht hcx).1
  have eσ : σc = σx := congrArg Prod.snd (Set.mem_singleton_iff.1 (by rw [hdetx] at hcan; exact hcan))
  have hsuspx : Fl4SpecA64.suspend (Z := Unit) (specPtr t) σx = ({((), σ2)}, False) := by
    rw [nd_bind_oneSc hdetx] at sp; exact sp
  have hBody : BodyEndA σ σ2 m := by
    obtain ⟨hB, hcur, -⟩ := BodyOKA.stepA (J.delRestartBodyA xc hkc).1 K
    exact ⟨hB, hcur⟩
  have hspecI : (.ok [], σ2) ∈ ((fl4InvokeTcb (.suspend (specPtr t))).run σ1).1 := by
    simp only [fl4InvokeTcb, invokeTcb]
    exact mem_bindE_okD (mem_liftED hcx) (mem_liftED (mem_bind_ndD hsx rfl))
  obtain ⟨-, -, sysl, symL, -, -, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  have X := (k6 _ rfl J1.j5.2.1 (Std6A.ofJA J1)).ghostA Z.G Q Rl Z.hw
  have fx : DelCapFxA st Z H s1 :=
    { fhSlot := fun t ht => isSlot_fhA ((J1.sr.thT t).2 ht)
      tmoSlot := fun t ht => isSlot_tmoA ((J1.sr.thT t).2 ht)
      fhOK := J1.fhOK
      vfh := J1.vfh
      ptCapIn := J1.ptCapIn }
  have fx2 : DelCapFxA st Z H s2 := fx.keepA st J1.j5.2.1 fun y hy => osk.capA hy
  have J3 : JStage3TA st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stk' κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := { J2 with j7 := j7 }
  have Jmid : JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stk' κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m :=
    J3.toJA sysl X.vcSym1 X.vcSym2 X.heapWin X.coresAll fx2.ptCapIn symL fx2.fhOK fx2.vfh X.zwf sv2 X.utWin X.devWin X.vcBack
      X.runBack X.vcSnap X.vcOS X.userFr X.frTh X.bfSpec
  refine ⟨xc, σ1, σ2, s2, a, hkc, rfl, hsp, hspecI, hdec, rfl, Q, Rl, stk', Jmid, hBody, hsus, ⟨σx, hdetx, hsuspx⟩, fun hself => ?_⟩
  -- the caller's facts at the mid state
  set c0 := L.curW s with hc0
  have ct : σ.curThread = specPtr c0 := J.j.1.sch.curThread
  have hcZ : c0 ∈ Z.T := J.sr.curT
  have hct : c0 ∈ H.tcbs := by rw [J.tcbs]; exact hcZ
  have hne : specPtr t ≠ σ.curThread := fun e => hself (specPtr_inj (e.trans ct))
  have h10 : σ1.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) := by
    simp only [hσ1, stUpdA, setObjA, Function.update_self]
  have hx2 : σ2.kheap (specPtr c0) = some (.tcb { xc with tcbState := .restart }) := by
    rw [← ct]; exact KB.tcbEq _ _ hne.symm h10
  have hrq1 : specPtr c0 ∉ σ1.releaseQueue := by
    show specPtr c0 ∉ σ.releaseQueue
    rw [J.j.1.rest.rel]; intro hm'
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm'
    have e' : q = c0 := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact hcZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  have hrq2 : specPtr c0 ∉ σ2.releaseQueue := fun h => hrq1 (K.rel _ h)
  have hscx : xc.tcbSchedContext = optScA m (L.mem s (scA c0)) := by
    obtain ⟨z, hz, -, hsx0⟩ := J.j.1.sch.tcb c0 hcZ
    rw [← ct, hkc] at hz; cases hz
    exact hsx0
  have hsc2 : L.mem s2 (scA c0) = L.mem s (scA c0) := by
    obtain ⟨z, hz, -, hsx2⟩ := Jmid.j.1.sch.tcb c0 hcZ
    rw [hx2] at hz; cases hz
    have hw0 := RS.cur.2.1
    have e : optScA m (L.mem s2 (scA c0)) = optScA m (L.mem s (scA c0)) := by
      rw [← hsx2]; exact hscx
    have hw20 : L.mem s2 (scA c0) ≠ 0#u64 := fun h0 => by
      rw [h0] at e; unfold optScA at e; rw [if_pos rfl, if_neg hw0] at e; cases e
    unfold optScA at e
    rw [if_neg hw20, if_neg hw0] at e
    have hC := J.j.1.rest.scMem c0 hcZ hw0
    have hC2 := Jmid.j.1.rest.scMem c0 hcZ hw20
    exact scRenA_inj m (J.j.1.sch.scOff _ hC2) (J.j.1.sch.scOff _ hC) (Option.some.inj e)
  have hiq2 : (L.mem s2 (inqA c0) &&& sched.Q_RELEASE) = 0#u64 := by
    by_contra hne0
    have hm' := (Jmid.sq.released c0 (by rw [Jmid.tcbs]; exact hcZ)).1 hne0
    have haf : L.mem s2 (affA c0) = L.cpu s2 := by
      have a1 := hCs _ (Jmid.sq.aff c0 (by rw [Jmid.tcbs]; exact hcZ))
      have b1 := hCs _ Jmid.sq.cur
      rw [h1] at a1 b1
      exact UScalar.eq_of_val_eq (by simp at a1 b1; omega)
    rw [haf] at hm'
    apply hrq2
    rw [Jmid.j.1.rest.rel]
    exact List.mem_map_of_mem hm'
  have noSw2 : ∀ u, σ2.schedulerAction ≠ .switchThread u := fun u e => by
    rcases K.act with h | h
    · exact noSw u (h.symm.trans e)
    · rw [h] at e; cases e
  have offq1 : OffQ0A (specPtr c0) σ1 :=
    ⟨fun d p => by rw [← ct]; exact J1.sinv.ctQ J.act d p, hrq1,
      fun u e => absurd e (noSw u)⟩
  have hq1 := fl4CancelRun_sameQ JL ht hcx
  have offqx : OffQ0A (specPtr c0) σx := offq1.congr hq1.1 hq1.2.1 hq1.2.2.1
  have offq2 : OffQ0A (specPtr c0) σ2 :=
    suspend_off0 (specPtr c0) (specPtr t) σx offqx ((), σ2) (by rw [hsuspx]; exact Set.mem_singleton _)
  have hfr : ∀ p b sz, σ.kheap p = some (.archObj (.dataPage b sz)) → σ2.kheap p = some (.archObj (.dataPage b sz)) := by
    intro p b sz hp
    have hpc : p ≠ σ.curThread := fun c => by rw [c, hkc] at hp; cases hp
    have h1 : σ1.kheap p = some (.archObj (.dataPage b sz)) := by
      simp only [hσ1, stUpdA, setObjA, Function.update_of_ne hpc]; exact hp
    have h2 := hq1.2.2.2 p b sz h1
    rcases (eσ ▸ F : SchedFrameA σx σ2).1.kh p with e | ⟨x, x', e1, -⟩ | ⟨o, o', e1, e2, hs⟩
    · rw [e]; exact h2
    · rw [h2] at e1; cases e1
    · rw [h2] at e1; cases e1
      rcases hs with ⟨_, _, _, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> cases e
  exact ⟨hx2, hsc2, hiq2, hrq2, noSw2, offq2, hfr⟩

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
  obtain ⟨xc, σ1, σ2, s2, a2, h1', h2', h3', h4', h5', h6', Q, Rl, stk', Jm, hB, -⟩ :=
    J.suspendMidA hA hM hPl hfm hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl (blk := blk) (call := call)
      (don := don) (len := len) (buf := buf)
  exact ⟨xc, σ1, σ2, s2, a2, h1', h2', h3', h4', h5', h6', Q, Rl, stk', Jm, hB⟩

end

end

end Fl4ProofsA64.P3
