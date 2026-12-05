/-
P3 (aarch64, A64-P3 Stage 3, scbind): **SchedContext Bind and UnbindObject of a TCB at a syscall entry**.

* `refillCheckTest_bkA`: the active-SC test variant of the sporadic unblock (`if_sporadic_active_cur_sc_test_…`) keeps
  the current SC's budget (`BKeepA`): it runs only off the current SC.
* `Sched.BodyEndA.ofScTcbA`: the caller's `Restart` then a `BKeepA` step that keeps the current thread's TCB ends in
  `BodyEndA` (`ofCurBA`).
* `JSyscallA.scTcbEntryA`: the entry facts shared by the arms (the caller's Restart, the SC, the quiet stall, `CurBA`).
* **`JSyscallA.scBindTcbArmA`**: `decode_invocation` on a SchedContext cap with the Bind label and a thread cap
  (`JStage3A.scBindTcbA`).
* **`JSyscallA.scUnbindTcbArmA`**: the same with the UnbindObject label and the SC's own thread
  (`JStage3A.scUnbindTcbA`).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, Bind's `hmb`; [S] `h1` (`numNodes = 1`:
the remote stalls, same core). Decode-site case hypotheses: the decoder's checks (`hn`, `ht0`, `hbl`/`hrel` for Bind;
`htw`, `hne` for UnbindObject) and `hsl` (the spec cap at a slot naming the target thread, so it is no core's idle
thread, as `JSyscallA.resumeStoppedA`). The `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3ScBindTcbA
import Fl4ProofsA64.P3.Stage3ScNtfnA
import Fl4ProofsA64.P3.Stage3RecvSendCscA
import Fl4ProofsA64.P3.Stage3BodyCurA
import Fl4ProofsA64.P3.ScUnbComposeA
import Fl4ProofsA64.P3.DelSuspendA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

theorem refillCheckTest_bkA (o : Option ObjRef) :
    KPresB (ifCondRefillUnblockCheck (Z := Unit) o (some true) (some false)) := by
  unfold ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    intro σ r hr
    simp only [NonDet.maybeM] at hr
    obtain ⟨⟨sc, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
    have e1 : σ1 = σ := (getSchedContext_mem h1).1
    rw [e1] at hr
    dsimp only at hr
    rw [nd_gets_bindSc, nd_pure_bindSc] at hr
    try dsimp only at hr
    unfold NonDet.when at hr
    split at hr
    · rename_i c
      have ne : p ≠ σ.curSc := c.2 rfl
      split at hr
      · exact (refillUnblockCheck_onlyA σ r hr).bkeep ne
      · have : r = ((), σ) := hr
        rw [this]; exact PreO.refl _
    · have : r = ((), σ) := hr
      rw [this]; exact PreO.refl _

instance (o : Option ObjRef) : KPresBInst (ifCondRefillUnblockCheck (Z := Unit) o (some true) (some false)) :=
  ⟨refillCheckTest_bkA o⟩
instance (p t : ObjRef) : KPresBInst (schedContextBindTcb (Z := Unit) p t) :=
  ⟨by unfold schedContextBindTcb setTcbObjRef setScObjRef; kbres⟩
instance (p : ObjRef) : KPresBInst (schedContextUnbindTcb (Z := Unit) p) :=
  ⟨by unfold schedContextUnbindTcb setTcbObjRef setScObjRef; kbres⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ σ2 : State Unit} {m : McState}

/-- **`BodyEndA` after the caller's `Restart` and an SC–TCB link step** (module docstring). -/
theorem Sched.BodyEndA.ofScTcbA {J5 J7 : JSlotA S}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {xc : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb xc))
    (BK : BKeepA (stUpdA σ σ.curThread xc .restart) σ2)
    (hoth : σ2.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }))
    (hsw : NoSwA σ2) (hinv : ScInvA m σ2) (hzc : ZeroConsA σ2) : BodyEndA σ σ2 m := by
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hkc] at h0; cases h0
  have e1 : (stUpdA σ σ.curThread xc .restart).kheap σ.curSc = σ.kheap σ.curSc := by
    simp [stUpdA, setObjA, Function.update_of_ne ne]
  obtain ⟨t0, ht0, hts, -⟩ := J.curInv.tcb
  rw [hkc] at ht0
  obtain rfl := KernelObject.tcb.inj (Option.some.inj ht0)
  have CB : CurBA σ2 := ⟨{ xc with tcbState := .restart }, by rw [BK.ct]; exact hoth, by rw [BK.csc]; exact hts⟩
  refine BodyEndA.ofCurBA J hinv hzc (fun u e => absurd e (hsw u)) BK.time (by rw [BK.ms]; rfl) BK.ct BK.csc BK.used
    (fun y' k h => ?_) CB (fun _ x hx => ?_)
  · obtain ⟨y, hy, h1, h2⟩ := BK.sc y' k h
    exact ⟨y, by rw [← e1]; exact hy, h1, h2⟩
  · rw [hoth] at hx
    cases hx
    exact Or.inr rfl

set_option maxHeartbeats 2000000 in
/-- The entry facts shared by the SC–TCB arms (module docstring). -/
theorem JSyscallA.scTcbEntryA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot sc sz : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) :
    ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread xc .restart)}, False) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
        (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread xc .restart) m ∧
      SActA (stUpdA σ σ.curThread xc .restart) ∧ NoSwA (stUpdA σ σ.curThread xc .restart) ∧
      CurBA (stUpdA σ σ.curThread xc .restart) ∧
      sc ∈ Z.C ∧ scNameA m sc = specPtr sc ∧ NotIdleScA m (scNameA m sc) ∧
      (∀ q, q ≠ σ.curThread → (stUpdA σ σ.curThread xc .restart).kheap q = σ.kheap q) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
  have hcH : sc ∈ H.scs := ⟨_, hH⟩
  have hc : sc ∈ Z.C := by rw [← J.scs]; exact hcH
  have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
  have hname : scNameA m sc = specPtr sc := by unfold scNameA; rw [if_neg hci]
  have hni : NotIdleScA m (scNameA m sc) := by
    rw [hname]
    refine ⟨J.sr.sch.scOff sc hc hci, fun c hcN => ?_⟩
    have hcc : m.curCore = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq (T0.curCore_lt hCs) h1)
    have hc1 : c = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hcN h1)
    have e : c = m.curCore := hc1.trans hcc.symm
    rw [e]
    exact hci
  have sact1 : SActA (stUpdA σ σ.curThread xc .restart) :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, by simp only [stUpdA, setObjA, Function.update_self],
      Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨t0, ht0, hts, -⟩ := J.curInv.tcb
  rw [hkc] at ht0
  obtain rfl := KernelObject.tcb.inj (Option.some.inj ht0)
  refine ⟨xc, hkc, hst, hsp, J1, sact1, fun u h => J.noSwitch u h,
    ⟨{ xc with tcbState := .restart }, by simp only [stUpdA, setObjA, Function.update_self], hts⟩, hc, hname, hni,
    fun q hq => ?_⟩
  simp [stUpdA, setObjA, Function.update_of_ne hq]

set_option maxHeartbeats 4000000 in
/-- **SchedContext Bind of a thread at a syscall entry** (module docstring). -/
theorem JSyscallA.scBindTcbArmA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    {slot lbl len buf sc sz t : U64} {blk call don b : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextBind)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
    {sl : CslotPtr} (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
    (hn : obj.Sc.tcb st sc s = ok 0#u64) (ht0 : obj.Tcb.sc st t s = ok 0#u64)
    (hbl : sched.is_blocked st s t = ok b) (hrel : b = true → sporadic.sc_released st s sc = ok true) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextBind (specPtr sc) (.threadCap (specPtr t))) σ1 =
        ({([], σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl Ac', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  obtain ⟨xc, hkc, hst, hsp, J1, sact1, nsw1, cb1, hc, hname, hni, far⟩ := J.scTcbEntryA hCs h1 hslot hcov hcap hext
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have ht : t ∈ Z.T := by
    have q := schedcontext.extra_cap.slot (J.decPreA hslot hext) (WritesIn.refl s _)
    rw [he, WP.spec_ok] at q
    obtain ⟨x, hx, hx0, hxc, -⟩ := q _ rfl
    exact J.tcbs ▸ (J.toJStage3A.slotCapTy (hext x hx hx0)).1.2.2.2.2.2 t hxc
  have hstallT : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  obtain ⟨hti, hidles⟩ := T0.notIdle_of_capA J.sinv.mc.curCore_lt hsl
  have w0 : L.mem s (scTcbA sc) = 0#u64 := by
    have h := eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc)
    rw [hn] at h
    exact (ok_inj_ff h).symm
  have wt0 : L.mem s (scA t) = 0#u64 := by
    have h := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
    rw [ht0] at h
    exact (ok_inj_ff h).symm
  obtain ⟨xt, hkt, hxo⟩ := J.sr.sch.tcb t ht
  have hxn : xt.tcbSchedContext = none := by rw [hxo, wt0, optScA, if_pos rfl]
  have htc : specPtr t ≠ σ.curThread := fun e => by
    obtain ⟨t0, ht0', hts, -⟩ := J.curInv.tcb
    rw [← e, hkt] at ht0'
    cases ht0'
    rw [hxn] at hts; cases hts
  obtain ⟨y, k, hky, hy⟩ := J.sr.scr.sc sc hc
  have hscur : scNameA m sc ≠ σ.curThread := fun e => by
    rw [e, hkc] at hky; cases hky
  -- the decoder's release check in the spec
  have hbx : b = ipcQueuedThreadState xt.tcbState := by
    have e := bind_isBlockedA (st := st) (J.stEqA t ht xt hkt)
    rw [hbl] at e
    exact ok_inj_ff e
  have hbS : ∀ x y k, (stUpdA σ σ.curThread xc .restart).kheap (specPtr t) = some (.tcb x) →
      (stUpdA σ σ.curThread xc .restart).kheap (scNameA m sc) = some (.schedContext y k) →
      ipcQueuedThreadState x.tcbState = true → scReleased (stUpdA σ σ.curThread xc .restart).curTime y = true := by
    intro x y' k' hx hy' hq
    rw [far _ htc, hkt] at hx
    cases hx
    rw [far _ hscur] at hy'
    have hr := hrel (hbx.trans hq)
    rw [bind_scReleasedA J.sr.toSchedSRN hc hy'] at hr
    exact ok_inj_ff hr
  -- the link words after the caller's Restart
  have hkt1 : (stUpdA σ σ.curThread xc .restart).kheap (specPtr t) = some (.tcb xt) := (far _ htc).trans hkt
  have hky1 : (stUpdA σ σ.curThread xc .restart).kheap (scNameA m sc) = some (.schedContext y k) :=
    (far _ hscur).trans hky
  have ws1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scA t) = 0#u64 := by
    obtain ⟨z, hz, hopt⟩ := J1.sr.sch.tcb t ht
    rw [hkt1] at hz; cases hz
    unfold optScA at hopt
    by_contra hh
    rw [if_neg hh, hxn] at hopt
    cases hopt
  have hs1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scTcbA sc) = 0#u64 := by
    obtain ⟨z, j, hz, hzR⟩ := J1.sr.scr.sc sc hc
    rw [hky1] at hz; cases hz
    have e1 := hzR.tcb
    rw [hy.tcb, ← scTcbA_eqSc, w0, optRefS_zero] at e1
    by_contra hnon
    rw [optRefS_ne hnon] at e1
    cases e1
  have R := J1.scBindTcbA sact1 nsw1 hCs h1 (hmb a) hc ht hni hti hidles ws1 hs1 cb1 hbS
  obtain ⟨⟨s2, a2⟩, prog, ea, σ2, Q, Rl, hspec, LI, NS, SV, RY, OT, K⟩ := exists_of_specA R
  simp only at ea
  subst a2
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      bind_decode_bodyA hn (cur_thread_ok s) he ht0 hbl hrel hstallT, hst, bind_ok, prog, bind_ok]
    simp only [uncurry_apply_pair]
  obtain ⟨-, Ac', sysl, symL, bxi, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  have J2 := K Ac' bxi sysl symL userOK j7
  have hm : ((), σ2) ∈ (schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t)
      (stUpdA σ σ.curThread xc .restart)).1 := by rw [hspec]; exact rfl
  have BK : BKeepA (stUpdA σ σ.curThread xc .restart) σ2 :=
    (inferInstance : KPresBInst (schedContextBindTcb (Z := Unit) (scNameA m sc) (specPtr t))).pres _ _ hm
  have hoth : σ2.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) :=
    OT _ _ (Ne.symm htc) (by simp only [stUpdA, setObjA, Function.update_self])
  rw [hname] at hspec
  refine ⟨xc, _, σ2, s2, hkc, rfl, hsp, ?_, hdec, Q, Rl, Ac', J2,
    Sched.BodyEndA.ofScTcbA J hkc BK hoth NS J2.sr.inv J2.sinv.zc⟩
  change (do schedContextBindTcb (Z := Unit) (specPtr sc) (specPtr t); pure ([] : List Data)) _ = _
  rw [nd_bind_oneSc hspec]
  rfl

set_option maxHeartbeats 4000000 in
/-- **SchedContext UnbindObject of its thread at a syscall entry** (module docstring). -/
theorem JSyscallA.scUnbindTcbArmA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf sc sz t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextUnbindObject)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
    (htw : obj.Sc.tcb st sc s = ok t) (hne : t ≠ L.curW s) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (specPtr sc) (.threadCap (specPtr t))) σ1 =
        ({([], σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl Ac', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  obtain ⟨xc, hkc, hst, hsp, J1, sact1, nsw1, -, hc, hname, hni, far⟩ := J.scTcbEntryA hCs h1 hslot hcov hcap hext
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have ht : t ∈ Z.T := by
    have q := schedcontext.extra_cap.slot (J.decPreA hslot hext) (WritesIn.refl s _)
    rw [he, WP.spec_ok] at q
    obtain ⟨x, hx, hx0, hxc, -⟩ := q _ rfl
    exact J.tcbs ▸ (J.toJStage3A.slotCapTy (hext x hx hx0)).1.2.2.2.2.2 t hxc
  have t0 : t ≠ 0#u64 := (tcb_ne01Sc (J.sr.core.tcbs t ht)).1
  have hstall : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s, a) := by
    rw [if_pos (bne_iff_ne.2 t0)]
    exact T0.stall_singleA hCs h1 ht
  have w0 : L.mem s (scTcbA sc) = t := by
    have h := eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s sc)
    rw [htw] at h
    exact (ok_inj_ff h).symm
  have htc : specPtr t ≠ σ.curThread := fun e => hne (specPtr_inj (e.trans J.sr.sch.curThread))
  obtain ⟨y, k, hky, hy⟩ := J.sr.scr.sc sc hc
  have hscur : scNameA m sc ≠ σ.curThread := fun e => by
    rw [e, hkc] at hky; cases hky
  have hs1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (scTcbA sc) = t := by
    obtain ⟨z, j, hz, hzR⟩ := J1.sr.scr.sc sc hc
    rw [far _ hscur, hky] at hz
    cases hz
    have e1 := hzR.tcb
    rw [hy.tcb, ← scTcbA_eqSc] at e1
    exact (scOpt_injA e1).symm.trans w0
  have R := J1.scUnbindTcbA sact1 nsw1 hCs h1 hc hni (by rw [hs1]; exact t0)
  obtain ⟨s2, prog, σ2, Q, Rl, hspec, LI, NS, SV, hcur, OT, K⟩ := exists_of_specA R
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      sc_decode_unbind_object_thread_eqA htw hstall (cur_thread_ok s) he htw hne, hst, bind_ok, prog, bind_ok]
  obtain ⟨-, Ac', sysl, symL, bxi, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ, DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  have J2 := K Ac' bxi sysl symL userOK j7
  have hm : ((), σ2) ∈ (schedContextUnbindTcb (Z := Unit) (scNameA m sc) (stUpdA σ σ.curThread xc .restart)).1 := by
    rw [hspec]; exact rfl
  have BK : BKeepA (stUpdA σ σ.curThread xc .restart) σ2 :=
    (inferInstance : KPresBInst (schedContextUnbindTcb (Z := Unit) (scNameA m sc))).pres _ _ hm
  have hoth : σ2.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }) :=
    OT _ _ (by rw [hs1]; exact Ne.symm htc) (by simp only [stUpdA, setObjA, Function.update_self])
  rw [hname] at hspec
  refine ⟨xc, _, σ2, s2, hkc, rfl, hsp, ?_, hdec, Q, Rl, Ac', J2,
    Sched.BodyEndA.ofScTcbA J hkc BK hoth NS J2.sr.inv J2.sinv.zc⟩
  change (do schedContextUnbindTcb (Z := Unit) (specPtr sc); pure ([] : List Data)) _ = _
  rw [nd_bind_oneSc hspec]
  rfl

end

end

end Fl4ProofsA64.P3
