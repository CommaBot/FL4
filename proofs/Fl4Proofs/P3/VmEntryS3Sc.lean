/-
Selected SchedContext dispatch from the actual successful lookup. The first
phase and unsupported labels give a paired decoder error. The ordinary Unbind
branch uses the three shared SC unlink refinements and carries their VM frames.

Bind and UnbindObject use a scoped scheduler footprint. Consumed and YieldTo
use the paired eager-reply state when the decoder has already replied.
-/
import Fl4Proofs.P3.VmEntryS3Decode
import Fl4Proofs.P3.FrontEndLabel
import Fl4Proofs.P3.ScJointConsumed
import Fl4Proofs.P3.ScJointYield
import Fl4Proofs.P3.VmEntryS3Yield
import Fl4Proofs.P3.ScRestJ
import Fl4Proofs.P3.XTopJointKEntryU30
import Fl4Proofs.P3.VmEntryS3XferAll

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched
open Fl4Proofs.P1

noncomputable section
section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D V X : Set U64} {Lst : U64 → List U64}
variable {XL : U64 → Nat} {s : S} {a : A} {σ : Fl4Spec.State Unit}
variable {MR : A → Fl4Spec.MachineState → Prop}

private theorem JAtZB.selectedScBack
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {sl : Fl4Spec.CslotPtr} {sc sb : U64} (hs : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.SchedContext sc sb)) :
    sc ∈ Z.C ∧ sc.bv ≠ σ.idleSc ∧
      (L.mem s (scW sc 24#u64) ≠ 0#u64 →
        L.mem s (scW sc 24#u64) ∈ Z.T ∧ L.mem s (P1.scA (L.mem s (scW sc 24#u64))) = sc ∧
        (L.mem s (scW sc 24#u64)).bv ≠ σ.idleThread) ∧
      (∀ y n, σ.kheap sc.bv = some (.schedContext y n) → ∀ m : U64, y.scNtfn = some m.bv → m ∈ Z.N) := by
  obtain ⟨⟨y, n, hk, hn⟩, hpi⟩ := B.scCap arI hs hc
  obtain ⟨p, hp, e⟩ := B.obj.sc _ y n hk
  have hpC : sc ∈ Z.C := by rw [← P1.eq_of_bv e]; exact hp
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hH : sc ∈ P1.Heap.scs H := ⟨_, (hJ.sc sc y n (B.c0 sc hpC) hk).2⟩
  have hp0 := B.c0 sc hpC
  refine ⟨hpC, hpi, fun h0 => ?_, fun y n hk m hm => ?_⟩
  · have hX := B.blk.2.2.1
    have h0' : L.mem s (P1.scTcbA sc) ≠ 0#u64 := by rw [scTcbA_eq]; exact h0
    have huT : L.mem s (P1.scTcbA sc) ∈ Z.T := by
      rw [B.tcbs_eq.1]; exact hX.2.2.yt.1 sc hH h0'
    have htsc : L.mem s (P1.scA (L.mem s (P1.scTcbA sc))) = sc := hX.2.2.tsc sc hH hp0 h0'
    rw [scTcbA_eq] at huT htsc
    refine ⟨huT, htsc, fun e => ?_⟩
    obtain ⟨Q, R, hc', hS⟩ := B.xtop.fin.1.1.1.lists
    obtain ⟨xu, hku, -, -, hsu, -⟩ := hS.tcb _ huT
    obtain ⟨xi, hki, hsi, -⟩ := B.act.2
    rw [e, hki] at hku
    cases hku
    rw [hsu, htsc, Notif.optRef_ne hp0] at hsi
    exact hpi (Option.some.inj hsi)
  · obtain ⟨xn, hxn⟩ := B.sv.scNtfn _ y n _ hk hm
    obtain ⟨m', hm', hmm⟩ := B.obj.ntfn _ xn hxn
    rw [← P1.eq_of_bv hmm]; exact hm'

private theorem JAtZB.scWordsResume
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {p : U64} (hpC : p ∈ Z.C) (hp0 : p ≠ 0#u64)
    (hpi : p.bv ≠ σ.idleSc) (hni : Entered σ) :
    (L.mem s (P1.scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (P1.scTcbA p)) ∧
      (L.mem s (P1.scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (P1.scTcbA p)) := by
  have hw : L.mem s (P1.scTcbA p) ≠ 0#u64 →
      L.actionW s ≠ L.mem s (P1.scTcbA p) ∧ L.idleW s ≠ L.mem s (P1.scTcbA p) := by
    intro h0
    obtain ⟨Q, R, hc', hs⟩ := B.xtop.fin.1.1.1.lists
    obtain ⟨y, n, hk, hx⟩ := hs.scs p hpC
    obtain ⟨Tr, Cq, hJ⟩ := B.jpl
    have hpS : p ∈ P1.Heap.scs H := ⟨_, (hJ.sc p y n hp0 hk).2⟩
    have hf : y.scTcb = some (L.mem s (P1.scTcbA p)).bv := by
      rw [hx.tcb, ← scTcbA_eq, Notif.optRef_ne h0]
    obtain ⟨u, huT, hu, x, hkx, hxs⟩ := scBack_of B.xtop.fin.1.1.1
      B.blk.2.2.1 B.tcbs_eq.1.symm hpC hpS hp0 hk hf
    have hu' : u = L.mem s (P1.scTcbA p) := P1.eq_of_bv hu
    subst hu'
    refine B.words_of_spec huT (by simp [hni.2]) fun e => ?_
    obtain ⟨xi, hki, hsci, -⟩ := B.act.2
    rw [← e, hkx] at hki
    cases hki
    rw [hxs] at hsci
    exact hpi (Option.some.inj hsci)
  exact ⟨fun h => (hw h).1, fun h => (hw h).2⟩

private theorem scSpecDecV
    (lbl d : Fl4Spec.Data) (sc sb : U64)
    (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef)
    (h : ∀ p xs, Fl4Spec.decodeSchedContextInvocation (Z := Unit) lbl p xs =
      Fl4Spec.decodeSchedContextInvocation d p xs) :
    specDecV false lbl args ci sl (.SchedContext sc sb) exs buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeSchedContext
          (Fl4Spec.decodeSchedContextInvocation (Z := Unit) d sc.bv (exs.map Prod.fst))) := by
  unfold specDecV
  rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
  simp only [Fl4Spec.fl4DecodeInvocation, absCap, Bool.false_eq_true, ↓reduceIte, h]

private theorem scStallLocal
    (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (sc : U64)
    (hback : L.mem s (scW sc 24#u64) ≠ 0#u64 → L.mem s (scW sc 24#u64) ∈ Z.T) :
    (if (L.mem s (scW sc 24#u64) != 0#u64) = true then
        smp.remote_tcb_stall st arI s a (L.mem s (scW sc 24#u64))
      else ok (s, a)) ⦃ r => r = (s, a) ⦄ := by
  by_cases h0 : L.mem s (scW sc 24#u64) = 0#u64
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  · have hne : (L.mem s (scW sc 24#u64) != 0#u64) = true := by simp [h0]
    simp only [hne, ↓reduceIte]
    exact remote_tcb_stall_id (ar := arI) a B.xtop.fin.1.1.1 (hback h0)

set_option maxHeartbeats 8000000 in
private theorem VmEptState.scUnbindInvokeS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {sc : U64} (hsc : sc ∈ Z.C) (hpi : sc.bv ≠ σ.idleSc) :
    (do
      let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
      let (s2, a2) ← schedcontext.unbind_all_tcbs st arI s1 a sc
      let s3 ← schedcontext.unbind_ntfn st s2 sc
      let s4 ← schedcontext.unbind_reply st s3 sc
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s4, a2)) ⦃ res =>
      res.1 = .Ok () ∧ ∃ σ1 σ',
        Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        Fl4Spec.invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind sc.bv) σ1 = ({([], σ')}, False) ∧
        VEAnyX (L := L) arI AR res.2.1 res.2.2 σ' ⦄ := by
  have hcw : ct = L.curW s := by
    have h := P1.sched.cur_thread.spec (st := st) s
    rw [hct, WP.spec_ok] at h
    exact h
  subst ct
  obtain ⟨s1, σ1, Lst1, x, -, -, hs1, he1, J1, -, -, -, hni1⟩ := J.restartK hni
  rw [hs1]; simp only [bind_ok]
  have B1 := J1.1.1
  have hp0 : sc ≠ 0#u64 := B1.c0 sc hsc
  have hpi1 : sc.bv ≠ σ1.idleSc := by
    rw [((pres_setThreadState (f := (true, true)) _ _).of_eq he1).isc]
    exact hpi
  obtain ⟨hna, hidle⟩ := B1.scWordsResume hsc hp0 hpi1 hni1
  refine WP.spec_bind (B1.unbindAllJD arI hsc hp0 hpi1 hna hidle) ?_
  rintro ⟨s2, a2⟩ ⟨σ2, he2, V2, Ac2, Lst2, B2, F2⟩
  have J2 := J1.ofNat B2 F2
  refine WP.spec_bind (B2.unbindNtfnJD arI hsc hp0) ?_
  rintro s3 ⟨σ3, he3, V3, Ac3, Lst3, B3, F3⟩
  have J3 := J2.ofNat B3 F3
  refine WP.spec_bind (B3.unbindReplyJD arI hsc hp0) ?_
  rintro s4 ⟨σ4, he4, V4, Ac4, Lst4, B4, F4⟩
  rw [WP.spec_ok]
  refine ⟨rfl, σ1, σ4, he1, ?_, (J3.ofNat B4 F4).anyX arI⟩
  show (Fl4Spec.schedContextUnbindAllTcbs sc.bv >>= _) σ1 = _
  rw [nd_bind_one he2, nd_bind_one he3, nd_bind_one he4]
  rfl

set_option maxHeartbeats 8000000 in
/-- Selected SchedContext first-phase rejection and ordinary Unbind. The
ordinary invalid label follows the same reached local-stall prefix. -/
theorem VmEptState.selectedSchedContextUnbindS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ)
    {ct cptr len buf lbl sc sb : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedContext sc sb) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool)
    (blk call don fp : Bool)
    (hl : fp = true ∨ lbl = fl4_abi.label.SchedContextUnbind ∨
      scLabelOf lbl = .invalidInvocation) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf ex
      ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.SchedContext sc sb) exs buffer) s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases fp
  case true =>
    simp only [↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
    exact run_liftME_err rfl
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d, hd, -, hcanon⟩ := sc_canon lbl
    rw [scSpecDecV lbl.bv d sc sb args (Fl4Spec.toBl cptr.bv) sl exs buffer hcanon]
    have B := J.1.1
    have hs : AbsSlot Z.th sl := by
      obtain ⟨p, ep, hp⟩ := q.slot
      exact ⟨p, ep, Or.inl hp⟩
    obtain ⟨hsc, hpi, hback, -⟩ := B.selectedScBack hs q.capAt
    have hS := B.xtop.fin.1.1.1
    obtain ⟨Q, R', hc, hs'⟩ := hS.lists
    obtain ⟨hcur, -⟩ := B.curEq q.current
    have hct' : ct = Sched.nodeW st s Z.c layout.node.CUR_THREAD := by
      have h := sched.cur_thread.spec' (L := L) s
      rw [q.current, WP.spec_ok, hc.cur] at h; exact h
    have hctT : ct ∈ Z.T := hct' ▸ hc.curT
    have hct0 : ct ≠ 0#u64 := fun e => (hc.tcbs ct hctT).ne0 (by rw [e]; rfl)
    unfold schedcontext.decode
    step with P1.obj.Sc.tcb.spec as ⟨i, hi⟩
    rw [scTcbA_eq] at hi
    subst hi
    refine WP.spec_bind (scStallLocal B sc (fun h => (hback h).1)) ?_
    intro r hr
    subst hr
    show (sched.cur_thread st s >>= _) ⦃ _ ⦄
    rw [q.current, bind_tc_ok]
    have hcase : lbl = fl4_abi.label.SchedContextUnbind ∨ scLabelOf lbl = .invalidInvocation := by
      simpa using hl
    rcases hcase with l42 | hg
    · obtain ⟨y, n, hk, hx⟩ := hs'.scs sc hsc
      have hg : Fl4Spec.genInvocationType d = .schedContextUnbind := by
        rw [hd, l42]; unfold scLabelOf; simp
      have hpre : (Fl4Spec.decodeSchedContextInvocation (Z := Unit) d sc.bv (exs.map Prod.fst)).run σ = (do
          let scx ← Fl4Spec.NonDetE.liftE <| Fl4Spec.getSchedContext sc.bv
          let t ← Fl4Spec.NonDetE.liftE <| Fl4Spec.NonDet.gets fun s : Fl4Spec.State Unit => s.curThread
          Fl4Spec.NonDetE.whenE (scx.scTcb = some t) <| Fl4Spec.NonDetE.throwError .illegalOperation
          Fl4Spec.NonDetE.returnOk <| .invokeSchedContextUnbind sc.bv :
            Fl4Spec.SEMonad Unit Fl4Spec.SchedContextInvocation).run σ := by
        unfold Fl4Spec.decodeSchedContextInvocation; rw [hg]
      rw [lE_bind (getSchedContext_eq hk), lE_bind (show Fl4Spec.NonDet.gets
        (fun s : Fl4Spec.State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) from rfl), hcur] at hpre
      have l44 : lbl ≠ fl4_abi.label.SchedContextConsumed := lbl_ne l42 (by simp)
      have l41 : lbl ≠ fl4_abi.label.SchedContextBind := lbl_ne l42 (by simp)
      have l43 : lbl ≠ fl4_abi.label.SchedContextUnbindObject := lbl_ne l42 (by simp)
      rw [ite_eq_right l44, ite_eq_right l41, ite_eq_right l43, ite_eq_left l42]
      step with P1.obj.Sc.tcb.spec as ⟨k, hkw⟩
      rw [scTcbA_eq] at hkw
      subst hkw
      by_cases he : L.mem s (scW sc 24#u64) = ct
      · rw [ite_eq_left he]
        refine illegal_ok s a _ (Or.inl ⟨_, rfl, rfl, ⟨.illegalOperation, ?_, Or.inl trivial⟩, J.anyX arI⟩)
        exact run_liftME_err (run_liftME_err (by
          rw [hpre]; exact wE_pos (by rw [hx.tcb]; exact (bv_optRef_some hct0).2 he) _ _ σ))
      rw [ite_eq_right he]
      have hrun : (Fl4Spec.decodeSchedContextInvocation (Z := Unit) d sc.bv (exs.map Prod.fst)).run σ =
          ({(.ok (.invokeSchedContextUnbind sc.bv), σ)}, False) := by
        rw [hpre, wE_neg (fun h => he ((bv_optRef_some hct0).1 (hx.tcb ▸ h)))]; rfl
      refine WP.spec_mono (J.scUnbindInvokeS3 hni q.current hsc hpi) ?_
      rintro r ⟨hr, σ1, σ2, h1, h2, J'⟩
      refine Or.inr ⟨.base (.invokeSchedContext (.invokeSchedContextUnbind sc.bv)),
        (DecOut.of_eq hrun).liftME.liftME, σ1, h1, (.ok [], σ2), ?_, Or.inl ⟨hr, rfl, J'⟩⟩
      change ((.ok [], σ2) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.NonDetE.liftE (Fl4Spec.invokeSchedContext (Z := Unit)
          (.invokeSchedContextUnbind sc.bv))).run σ1).1
      exact mem_liftE (x := ([], σ2)) (by rw [h2]; exact Set.mem_singleton _)
    · have dInvalid : Fl4Spec.genInvocationType d = .invalidInvocation := hd.trans hg
      have l44 : lbl ≠ fl4_abi.label.SchedContextConsumed := fun e => by rw [e] at hg; simp [scLabelOf] at hg
      have l41 : lbl ≠ fl4_abi.label.SchedContextBind := fun e => by rw [e] at hg; simp [scLabelOf] at hg
      have l43 : lbl ≠ fl4_abi.label.SchedContextUnbindObject := fun e => by rw [e] at hg; simp [scLabelOf] at hg
      have l42 : lbl ≠ fl4_abi.label.SchedContextUnbind := fun e => by rw [e] at hg; simp [scLabelOf] at hg
      have l45 : lbl ≠ fl4_abi.label.SchedContextYieldTo := fun e => by rw [e] at hg; simp [scLabelOf] at hg
      rw [ite_eq_right l44, ite_eq_right l41, ite_eq_right l43, ite_eq_right l42, ite_eq_right l45]
      refine illegal_ok s a _ (Or.inl ⟨_, rfl, rfl, ⟨.illegalOperation, ?_, Or.inl trivial⟩, J.anyX arI⟩)
      apply run_liftME_err
      apply run_liftME_err
      unfold Fl4Spec.decodeSchedContextInvocation
      rw [dInvalid]
      rfl


set_option maxHeartbeats 4000000 in
/-- Paired decoder, invocation and eager-reply outcomes for the selected SC.
The scheduler footprint is retained at the actual matched state. This
producer uses the native scheduler refinement over the common base relations. -/
theorem VmEptState.selectedSchedContextReceiptS3
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hT : TimeAgree arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {ct cptr len buf lbl sc sb : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedContext sc sb) ex args exs)
    (blk call don : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedContext sc sb) blk call don false buf ex
      ⦃ res => Sched.CPost σ (Fl4Spec.decodeSchedContextInvocation (Z := Unit) lbl.bv sc.bv (exs.map Prod.fst)) s a
        (ScQ (fun s' σ' =>
          ScAll (st := st) Z.N Z.T Z.C Z.R Z.c s σ s' σ' ∧
          ScFine (st := st) Z.N Z.T Z.C Z.c lbl sc ct s σ s' σ') σ ct call) res ⦄ := by
  have B := J.1.1
  have hs : AbsSlot Z.th sl := by
    obtain ⟨p, ep, hp⟩ := q.slot
    exact ⟨p, ep, Or.inl hp⟩
  obtain ⟨hpC, hpi, hback, hbn⟩ := B.selectedScBack hs q.capAt
  have hX := B.xtop
  have hS := hX.fin.1.1.1
  have hR := hX.fin.1.1.2.2.1
  obtain ⟨hcur, xc, hkc, hrun⟩ := B.curRunnable hni q.current
  have hcs := ct_schedulable (B.curInv (by rw [hni.2]; simp)) B.act B.inv (hcur ▸ hkc) hrun
  rw [hcur] at hcs
  have hex := ExtraOK.rel1 hX.rel.1 q.extra
  have hcapT : exAt ex 0 ≠ 0#u64 → ∀ p, capAt (L.mem s) (exAt ex 0) = ok (.Thread p) → p ∈ Z.T := by
    intro hx p hc
    rcases hex with ⟨h0, -⟩ | ⟨-, -, c, a', rest, hc', -, hv, -⟩
    · exact absurd h0 hx
    · rw [hc] at hc'; cases eq_of_ok_eq hc'
      exact B.thT p hv
  have hcapN : exAt ex 0 ≠ 0#u64 → ∀ p b w r,
      capAt (L.mem s) (exAt ex 0) = ok (.Notification p b w r) → p ∈ Z.N ∧ p ≠ 0#u64 := by
    intro hx p b w r hc
    rcases hex with ⟨h0, -⟩ | ⟨-, hS, -⟩
    · exact absurd h0 hx
    · obtain ⟨Tr, Cq, hJ⟩ := B.jpl
      have hH : H p = some .ntfn := ((hJ.typed (exAt ex 0) hS).2.1 p b w r (capV_of_capAt hc)).2
      refine ⟨B.hset.2.1 p hH, fun e => ?_⟩
      rw [e, B.kern.h0] at hH; cases hH
  obtain ⟨d, hd, -, hcanon⟩ := sc_canon lbl
  rw [syscall.decode_invocation, q.current, bind_ok, hcanon]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact sc_decode_refines hT Z.th s a σ hS hR B.nsc B.inv B.yld B.act B.mcp B.c0 B.call B.rp B.rfree
    lbl d hd hpC hpi hback hbn q.current hcs call ex (exAt ex 0) (exAt_idx0 ex) _ hex
    hcapT hcapN (hT.mb a) hmax htu Ipc.msgOK_holds

private theorem JAtZB.selectedScStepP1OfFoot {s s' : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {Ac' : Set U64}
    (hb : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac' s')
    (hf : P1.Foot st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) ∅ s s') :
    ScStepP1 (L := L) Z H Cs s s' := by
  have hw : P1.WritesIn st s s' (P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H)
      (P1.EH H) s) := P1.WritesIn.mono hf fun _ h => P1.KW.mono h (Set.empty_subset _)
  exact ⟨Ac', J.kw_dbg hw, J.kw_dbgKeep hw, hb⟩

/-- A word of the current node is no slot word. -/
private theorem JAtZB.selectedScNodeNotSlot {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {b : U64} (hb : P1.NodeW st s b) : ¬ SlotW Z.th b := by
  obtain ⟨o, ho, -, rfl⟩ := hb
  rintro ⟨x, hx, e⟩
  have hfit := hx.fit J.xtop.rel.1
  have hsn := J.slot_node hx J.kern.cpuCs
  have hN : P1.NodePlaced st (P1.Heap.tcbs H) s (L.cpu s) := P1.TInv.nodes J.blk _ J.kern.cpuCs
  have hv := P1.nodeAt_val hN ho
  rcases e with e | e
  · have := congrArg UScalar.val e
    omega
  · have := congrArg UScalar.val e
    have h8 : (core.num.U64.wrapping_add x 8#u64).val = x.val + 8 := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    omega

/-- The current thread's FL4 facts at an `Entered` dispatch state: it is
`L.curW s`, one of the TCBs, runnable, and the action word is 0. -/
private theorem JAtZB.selectedScCurFacts {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) :
    ct = L.curW s ∧ ct ∈ Z.T ∧ P1.Runnable (L.mem s (P1.stA (L.curW s))) ∧ L.actionW s = 0#u64 := by
  have hS := J.xtop.fin.1.1.1
  have hR := J.xtop.fin.1.1.2.2.1
  obtain ⟨Q, R, hcq, hs⟩ := hS.lists
  have hct' : ct = Sched.nodeW st s Z.c layout.node.CUR_THREAD := by
    have h := sched.cur_thread.spec' (L := L) s
    rw [hct, WP.spec_ok, hcq.cur] at h; exact h
  have ht : ct ∈ Z.T := by rw [hct']; exact hcq.curT
  have hcw : ct = L.curW s := by
    have h := P1.sched.cur_thread.spec (st := st) s
    rw [hct, WP.spec_ok] at h; exact h
  obtain ⟨hcur, xc, hkc, hrun⟩ := J.curRunnable hni hct
  have hcs := ct_schedulable (J.curInv (by rw [hni.2]; simp)) J.act J.inv (hcur ▸ hkc) hrun
  rw [hcur] at hcs
  obtain ⟨hrw, -, -, -⟩ := of_decide_eq_true ((schedulable_eq hR hS ht).trans hcs)
  have ha0 : L.actionW s = 0#u64 := by
    have h := hS.act
    rw [hni.2] at h
    unfold P1.LawfulStore.actionW; rw [hcq.cur]; exact h
  refine ⟨hcw, ht, ?_, ha0⟩
  rw [← hcw, stA_tStA]; exact hrw

set_option maxHeartbeats 4000000 in
/-- **C9: `ScStepP1` after the SchedContext decode** (Consumed, Bind,
UnbindObject) at an `Entered` `JAtZ` state (module docstring). -/
private theorem JAtZB.selectedScStepP1 (hA : P0.ArchTotal arI) {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) {lbl length sc sb : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (sl : Fl4Spec.CslotPtr) (hslotA : AbsSlot Z.th sl)
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.SchedContext sc sb)) (hl : ScJLabel s lbl sc)
    {excaps : List Fl4Spec.Cap} (hex : ExtraRel Z.th (L.mem s) (exAt extra 0) excaps) :
    syscall.decode_invocation st arI s ar lbl length (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf extra
      ⦃ r => ScStepP1 (L := L) Z H Cs s r.2.1 ⦄ := by
  obtain ⟨hcw, hctT, hrun, hact⟩ := J.selectedScCurFacts hni hct
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R, hcq, hs⟩ := hS.lists
  have hTe : Z.T = P1.Heap.tcbs H := J.tcbs_eq.1
  obtain ⟨hpC, -, hback, -⟩ := J.selectedScBack hslotA hc
  have hslot := hslotA.isSlot
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hO := hJ.cobj _ hslot
  rw [capV_of_capAt hc] at hO
  have hpS : sc ∈ P1.Heap.scs H := ⟨_, hO.1⟩
  have hp0 : sc ≠ 0#u64 := J.c0 sc hpC
  have hidle : L.mem s (P1.scTcbA sc) ≠ 0#u64 → L.mem s (P1.scTcbA sc) ≠ L.idleW s := fun h0 e => by
    rw [scTcbA_eq] at h0 e
    exact (hback h0).2.2 (by rw [e, ← J.idleThread_bv])
  have haff : ∀ t ∈ P1.Heap.tcbs H, L.mem s (P1.affA t) = L.mem s (P1.scCoreA sc) := fun t ht => by
    rw [hcq.aff t (hTe ▸ ht), scCoreA_eq, hS.core sc hpC]
  have hx : ∀ s', P1.WritesIn st s s' (P1.NodeW st s) → ∀ sl, Aeneas.Std.Array.index_usize extra 0#usize = ok sl →
      sl ≠ 0#u64 → obj.Slot.cap st sl s' ⦃ c => P1.ScExtraOK (P1.Heap.tcbs H) (P1.Heap.ntfns H) c ⦄ := by
    intro s' hw sl hsl h0
    obtain rfl : exAt extra 0 = sl := eq_of_ok_eq ((exAt_idx0 extra).symm.trans hsl)
    rcases hex with ⟨e, -⟩ | ⟨-, hxs, c, a, rest, hcx, -, hcv, -⟩
    · exact absurd e h0
    rw [slot_cap_eq, capAt_of_writes J.xtop.rel.1 hw (fun b hb => J.selectedScNodeNotSlot hb) _ hxs, hcx, WP.spec_ok]
    refine ⟨fun p x y z e => ?_, fun p e => ?_⟩
    · subst e
      exact J.zH.2.2.2 p (J.capN ⟨_, x, y, z, hxs, capV_of_capAt hcx⟩).1
    · subst e
      exact J.zH.1 p (J.thT p hcv)
  rw [syscall.decode_invocation, hct, bind_ok]
  cases fp
  case true =>
    simp only [↓reduceIte, WP.spec_ok]
    exact ⟨Ac, rfl, P1.DbgKeep.refl _, J.blk⟩
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_mono (P1.schedcontext.decode.footK hA s ar lbl sc call extra J.blk hl hpS hp0 hidle hrun hact
      hx haff) fun r hr => ?_
    obtain ⟨r1, s', a'⟩ := r
    obtain ⟨⟨Ac', hb⟩, hf⟩ := hr
    exact J.selectedScStepP1OfFoot hb hf

private theorem JAtZB.selectedScNotZtcb (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {x : U64} (hx : IsSlot Z.th x)
    (hnz : ∀ p zt n, capV (L.mem s) x ≠ .Zombie p zt n) {p : U64}
    (hp : p.bv ∈ Fl4Spec.objRefs (absCap (capV (L.mem s) x))) : p ∉ ZTcb (L := L) Z.th s := by
  rintro ⟨y, hy, zt, n, hz, -⟩
  have hne : x ≠ y := fun e => hnz p zt n (by rw [e, hz])
  exact FinInv.zombie_alone J.xtop.rel.2.2.1 J.mdbL hy hz x hx hne hp

set_option maxHeartbeats 6000000 in
private theorem schedContextBindLikeStepS3 {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} (s : S) (a : A) (σ : Fl4Spec.State Unit)
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hA : P0.ArchTotal arI)
    (htm : TimeAgree arI) (hmb : sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) (hmsg : MsgOK st Z.N Z.T Z.C Z.c)
    (lbl : U64) (slbl : Fl4Spec.Data) (hlbl : Fl4Spec.genInvocationType slbl = scLabelOf lbl)
    {sc : U64} (sb : U64) (hsc : sc ∈ Z.C) (hpi : sc.bv ≠ σ.idleSc)
    (hl : lbl = fl4_abi.label.SchedContextBind ∨
      lbl = fl4_abi.label.SchedContextUnbindObject)
    (hback : L.mem s (scW sc 24#u64) ≠ 0#u64 →
      L.mem s (scW sc 24#u64) ∈ Z.T ∧ L.mem s (P1.scA (L.mem s (scW sc 24#u64))) = sc ∧
      (L.mem s (scW sc 24#u64)).bv ≠ σ.idleThread)
    (hbn : ∀ y n, σ.kheap sc.bv = some (.schedContext y n) → ∀ m : U64, y.scNtfn = some m.bv → m ∈ Z.N)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hcs : Fl4Spec.schedulable ct.bv σ = true)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraRel Z.th (L.mem s) x0 (excaps.map Prod.fst))
    (length buf : U64) (blk call don fp : Bool) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (sl : Fl4Spec.CslotPtr) (buffer : Option Fl4Spec.ObjRef)
    (hslot : capAt (L.mem s) (cslotAddr sl) = ok (.SchedContext sc sb)) (hslotA : AbsSlot Z.th sl) (hsb : sb.val < 64)
    (hssz : ∀ y n, σ.kheap sc.bv = some (.schedContext y n) → n + Fl4Spec.minSchedContextBits = sb.val)
    (hx0S : x0 ≠ 0#u64 → IsSlot Z.th x0)
    (hArch : syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf extra
      ⦃ r => ∀ c, AR a c → AR r.2.2 c ⦄)
    :
    syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf extra
      ⦃ r => (∃ e e', r = (.Err e, s, a) ∧
        (specDecV fp slbl args ci sl (.SchedContext sc sb) excaps buffer).run σ = ({(.error e', σ)}, False) ∧
        ErrRel e e') ∨
        (r.1 = .Ok () ∧ fp = false ∧ ∃ inv σ0 σ2,
          (Fl4Spec.decodeSchedContextInvocation (Z := Unit) slbl sc.bv (excaps.map Prod.fst)).run σ =
            ({(.ok inv, σ)}, False) ∧
          Fl4Spec.setThreadState (Z := Unit) ct.bv .restart σ = ({((), σ0)}, False) ∧
          Fl4Spec.invokeSchedContext (Z := Unit) inv σ0 = ({([], σ2)}, False) ∧
          ∃ Ac' Lst' D', JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' r.2.1 r.2.2 σ2 ∧
            NatFoot (L := L) Z s σ r.2.1 σ2) ⦄ := by
  have hres := hni.2
  have hslotS := hslotA.isSlot
  have hex0 : ExtraRel Z.th (L.mem s) (exAt extra 0) (excaps.map Prod.fst) := by
    have e : x0 = exAt extra 0 := ok_inj (hx0.symm.trans (exAt_idx0 extra))
    rwa [← e]
  have hRest := J.selectedScStepP1 hA hni hct (lbl := lbl) (length := length) (blk := blk)
    (call := call) (don := don) (fp := fp) (buf := buf) sl hslotA hslot (Or.inr hl) hex0
  have hcapT : x0 ≠ 0#u64 → ∀ p, capAt (L.mem s) x0 = ok (.Thread p) → p ∈ Z.T := by
    intro hx p hc
    rcases hex with ⟨h0, -⟩ | ⟨-, -, c, a', rest, hc', -, hv, -⟩
    · exact absurd h0 hx
    · rw [hc] at hc'; cases eq_of_ok_eq hc'
      exact J.thT p hv
  have hcapN : x0 ≠ 0#u64 → ∀ p b w r, capAt (L.mem s) x0 = ok (.Notification p b w r) → p ∈ Z.N ∧ p ≠ 0#u64 := by
    intro hx p b w r hc
    rcases hex with ⟨h0, -⟩ | ⟨-, hS, -⟩
    · exact absurd h0 hx
    · obtain ⟨Tr, Cq, hJ⟩ := J.jpl
      have hH : H p = some .ntfn := ((hJ.typed x0 hS).2.1 p b w r (capV_of_capAt hc)).2
      refine ⟨J.hset.2.1 p hH, fun e => ?_⟩
      rw [e, J.kern.h0] at hH; cases hH
  have hX := J.xtop
  have hS := hX.fin.1.1.1
  have hR := hX.fin.1.1.2.2.1
  obtain ⟨Q, R', hc, hs⟩ := hS.lists
  have hct' : ct = Sched.nodeW st s Z.c layout.node.CUR_THREAD := by
    have h := sched.cur_thread.spec' (L := L) s
    rw [hct, WP.spec_ok, hc.cur] at h; exact h
  have hcur : σ.curThread = ct.bv := by rw [hs.curThread, hct']
  obtain ⟨xc, -, -, -, hkc, -, hrunc, -⟩ := schedulable_inv hcs
  have hctT : ct ∈ Z.T := hct' ▸ hc.curT
  have key : syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf extra
      ⦃ res => (fp = true ∧ res = (.Err (.Sys (.InvalidCapability 0#u64)), s, a)) ∨
        (fp = false ∧ Sched.CPost σ (Fl4Spec.decodeSchedContextInvocation (Z := Unit) slbl sc.bv (excaps.map Prod.fst)) s a
          (ScQ (fun s' σ' => ScAll (st := st) Z.N Z.T Z.C Z.R Z.c s σ s' σ' ∧
            ScFine (st := st) Z.N Z.T Z.C Z.c lbl sc ct s σ s' σ') σ ct call) res) ⦄ := by
    unfold syscall.decode_invocation
    rw [hct]; simp only [bind_ok]
    cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact WP.spec_mono (sc_decode_refines htm Z.th s a σ hS hR J.nsc J.inv J.yld J.act J.mcp J.c0 J.call J.rp
        J.rfree lbl slbl hlbl hsc hpi hback hbn hct hcs call extra x0 hx0 _ hex hcapT hcapN hmb hmax htu hmsg)
        fun r h => Or.inr ⟨by trivial, h⟩
    · simp only [↓reduceIte, WP.spec_ok]
      exact Or.inl ⟨by trivial, by trivial⟩
  refine WP.spec_mono (WP.spec_and hArch (WP.spec_and key hRest)) ?_
  rintro ⟨r0, s', a'⟩ ⟨hA2, hq, hRst⟩
  rcases hq with ⟨rfl, he⟩ | ⟨rfl, hq⟩
  · cases he
    refine Or.inl ⟨_, .invalidCapability 0, rfl, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
    exact run_liftME_err rfl
  rcases hq with ⟨e, e', he, hrun, herr⟩ | ⟨inv, hrun, hr1, σ0, data, σ1, σ2, he0, he1, hcase, hall, hfine⟩
  · exact Or.inl ⟨e, e', he, by
      rw [scSpecDecV slbl slbl sc sb args ci sl excaps buffer (fun _ _ => rfl)]
      exact run_liftME_err (run_liftME_err hrun), herr⟩
  have hshape2 : ((∃ q cap, inv = .invokeSchedContextBind q cap) ∨
      (∃ q cap, inv = .invokeSchedContextUnbindObject q cap)) ∧
      ∀ q t, inv = .invokeSchedContextBind q (.threadCap t) → ScBindOK q t σ := by
    rcases hl with l | l
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextBind := by rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      obtain ⟨cap, rfl⟩ := (retP_bindDec _ _).of_run hrun
      refine ⟨Or.inl ⟨_, _, rfl⟩, fun q t e => ?_⟩
      have := ((rdp_decodeBind _ _ σ _ (by rw [hrun]; exact Set.mem_singleton _)).2 _ rfl) t
      cases e; exact this rfl
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextUnbindObject := by
        rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      obtain ⟨cap, rfl⟩ := (retP_unbindObjDec _ _).of_run hrun
      exact ⟨Or.inr ⟨_, _, rfl⟩, fun q t e => by cases e⟩
  have hnil := invokeSc_data_nil hshape2.1 he1
  rcases hcase with ⟨hd, hσ⟩ | ⟨hdn, -⟩
  swap
  · exact (hdn hnil).elim
  subst hd
  subst hσ
  have hm0 : ((), σ0) ∈ (Fl4Spec.setThreadState (Z := Unit) ct.bv .restart σ).1 := by rw [he0]; exact Set.mem_singleton _
  have hm1 : (([] : List Fl4Spec.Data), σ2) ∈ (Fl4Spec.invokeSchedContext (Z := Unit) inv σ0).1 := by
    rw [he1]; exact Set.mem_singleton _
  have hσ0 := the_result (Fl4Proofs.P3.Notif.setThreadState_eq .restart hkc) he0
  have hko : ∀ q, q ≠ ct.bv → σ0.kheap q = σ.kheap q := fun q hq => by
    rw [hσ0, stsAct_kheap]; simp [updK, hq]
  have hkc0 : σ0.kheap ct.bv = some (.tcb { xc with tcbState := .restart }) := by
    rw [hσ0, stsAct_kheap]; simp [updK]
  have hK0 : ScTKw (fun p => p = ct.bv) σ σ0 := tk_setThreadState hkc (ipcFree_of_runnable hrunc) ipcFree_restart _ hm0
  have hshape : ((∃ q cap, inv = .invokeSchedContextBind q cap) ∨ (∃ q cap, inv = .invokeSchedContextUnbindObject q cap) ∨
      (∃ q x n, inv = .invokeSchedContextYieldTo q ∧ σ0.kheap q = some (.schedContext x n) ∧ x.scYieldFrom = none)) ∧
      ∀ q t, inv = .invokeSchedContextBind q (.threadCap t) → ScBindOK q t σ :=
    ⟨hshape2.1.imp id Or.inl, hshape2.2⟩
  have hnY : ∀ p, inv ≠ .invokeSchedContextYieldTo p := by
    rcases hshape2.1 with ⟨q, cap, rfl⟩ | ⟨q, cap, rfl⟩ <;> intro p h <;> cases h
  obtain ⟨hshape, hbind⟩ := hshape
  have hK1 : ScTKw (fun _ => False) σ0 σ2 := tk_invokeSchedContext hshape _ hm1
  -- FL4's writes
  have hW : P1.WritesIn st s s' (TFoot st Z.T Z.N Z.C Z.c s σ) := by
    rcases hl with l | l
    · exact hfine.1 (Or.inl l)
    · exact hfine.1 (Or.inr l)
  have hX' : XTopAt (L := L) AR Z s' a' σ2 :=
    xtop_sc_step hX J.ip J.nk hW (hK0.trans (hK1.mono fun _ h => h.elim)) hall.1.1 hall.1.2.1 fun h => hA2 _ h
  obtain ⟨⟨-, -, hN', hI'⟩, hY', hM', ⟨Lst', hCR', hRF'⟩, hRP', -⟩ := hall
  -- `BlockedScActive`
  have hKb0 := bk_restart (hcur ▸ hkc) hrunc (hcur ▸ hm0)
  have hB0 := J.bsa.bk hKb0 (f1 := true) (pres_setThreadState (f := (true, true)) _ _ σ _ hm0)
  have hinv : (∃ q cap, inv = .invokeSchedContextBind q cap) ∨ (∃ q cap, inv = .invokeSchedContextUnbindObject q cap) ∨
      (∃ q, inv = .invokeSchedContextYieldTo q) := by
    rcases hshape with h | h | ⟨q, -, -, e, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨q, e⟩)
  have hB' : BlockedScActive σ2 := by
    have hu : decide (∀ p, inv ≠ .invokeSchedContextUnbind p) = true := by
      rcases hinv with ⟨q, cap, rfl⟩ | ⟨q, cap, rfl⟩ | ⟨q, rfl⟩ <;> simp
    exact hB0.bk (bk_invokeSchedContext hm1 hK1 hinv fun q t e => (hbind q t e).bk hKb0)
      (f1 := decide (∀ p, inv ≠ .invokeSchedContextYieldTo p))
      ((pres_invokeSchedContext inv σ0 _ hm1).weaken (f' := (decide (∀ p, inv ≠ .invokeSchedContextYieldTo p), true))
        id (fun _ => hu))
  obtain ⟨Ac', hDbg, hKd, hBlk'⟩ := hRst
  -- the mid-entry facts: the restart keeps them, the invocation is a `MidK` step
  have hC := J.curInv (by rw [hres]; simp)
  obtain ⟨hres0, hC0, hO0, hA0, hI0⟩ := restart_mid hcur hkc hcs hres hC J.off J.act J.inv
  rw [← hσ0] at hres0 hC0 hO0 hA0 hI0
  have hf0 := stsAct_fields (Fl4Proofs.P3.Notif.updK σ ct.bv (.tcb { xc with tcbState := .restart })) ct.bv
  have hct0 : σ0.curThread = ct.bv := by rw [hσ0, hf0.2.1]; exact hcur
  have hcs0 : σ0.curSc = σ.curSc := by rw [hσ0, hf0.2.2.1]; rfl
  have hid0 : σ0.idleThread = σ.idleThread := by
    rw [hσ0]; unfold Fl4Proofs.P3.Notif.stsAct; split_ifs <;> rfl
  -- the current SC's thread is the current thread
  obtain ⟨xt, hkt, hxs, -⟩ := hC.tcb
  obtain ⟨ycs, ncs, hkcs, hycs⟩ := J.inv.back _ xt σ.curSc hkt hxs
  -- the SC's bound thread (if any) is not idle (`hback`)
  have hnid : ∀ y n t, σ.kheap sc.bv = some (.schedContext y n) → y.scTcb = some t → t ≠ σ.idleThread := by
    intro y n t hy ht
    obtain ⟨x, n', hk, hx⟩ := hs.scs sc hsc
    rw [hk] at hy; cases hy
    rw [hx.tcb] at ht
    obtain ⟨h0, rfl⟩ := Sched.optRef_some ht
    exact (hback h0).2.2
  have hpc : sc.bv ≠ ct.bv := fun e => by
    obtain ⟨x, n', hk, -⟩ := hs.scs sc hsc; rw [e, hkc] at hk; cases hk
  have hMid : MidK σ0 σ2 := by
    rcases hl with l | l
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextBind := by rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      have hpre := (rdp_decodeBindPre _ _ σ _ (by rw [hrun]; exact Set.mem_singleton _)).2 _ rfl
      obtain ⟨cap, rfl⟩ := (retP_bindDec _ _).of_run hrun
      cases cap
      case threadCap t =>
        obtain ⟨⟨y, n, hy, hyt⟩, xt0, hkt0, hxt0⟩ := hpre t rfl
        have hP : BindPre sc.bv t σ0 := by
          refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
          · rw [hcs0] at e; rw [e, hkcs] at hy; cases hy; rw [hycs] at hyt; cases hyt
          · rw [hct0, ← hcur] at e; rw [e, hkt] at hkt0; cases hkt0; rw [hxs] at hxt0; cases hxt0
          · rw [hid0] at e
            obtain ⟨xi, hki, hsi, -⟩ := J.act.2
            rw [e, hki] at hkt0; cases hkt0; rw [hsi] at hxt0; cases hxt0
        exact (mka_bind_ret (mka_schedContextBindTcb _ _) _) σ0 hP _ hm1
      case notificationCap n b r =>
        exact (mka_bind_ret (mka_schedContextBindNtfn _ _) _) σ0 trivial _ hm1
      all_goals exact (mka_fail (P := fun _ => True)) σ0 trivial _ hm1
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextUnbindObject := by
        rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      have hpre := (rdp_decodeUnbindObjPre _ _ σ _ (by rw [hrun]; exact Set.mem_singleton _)).2 _ rfl
      obtain ⟨cap, rfl⟩ := (retP_unbindObjDec _ _).of_run hrun
      cases cap
      case threadCap t =>
        obtain ⟨⟨y, n, hy, hyt⟩, htc⟩ := hpre t rfl
        have hP : sc.bv ≠ σ0.curSc ∧ ∀ y' n' t', σ0.kheap sc.bv = some (.schedContext y' n') → y'.scTcb = some t' →
            t' ≠ σ0.curThread ∧ t' ≠ σ0.idleThread := by
          refine ⟨fun e => ?_, fun y' n' t' hy' ht' => ?_⟩
          · rw [hcs0] at e; rw [e, hkcs] at hy; cases hy; rw [hycs] at hyt; cases hyt; exact htc rfl
          · rw [hko _ hpc, hy] at hy'; cases hy'; rw [hyt] at ht'; cases ht'
            rw [hct0, ← hcur, hid0]; exact ⟨htc, hnid y n t hy hyt⟩
        exact (mka_bind_ret (mka_schedContextUnbindTcb _) _) σ0 hP _ hm1
      case notificationCap n b r =>
        exact (mka_bind_ret (mka_schedContextUnbindNtfn _) _) σ0 trivial _ hm1
      all_goals exact (mka_fail (P := fun _ => True)) σ0 trivial _ hm1
  obtain ⟨hC', hOw', hO', hAI'⟩ := hMid.mid (T := Z.T) hres0 hC0 hO0 hA0 hI0 ⟨ct, hctT, hct0.symm⟩
  have hF : FK σ σ2 := ((fk_setThreadState _ _).of_eq he0).trans (fk_invokeSchedContext hshape _ hm1)
  have hCR'' : CurRun σ2 := curRun_sc_step hkc hcur he0 hK1
  have hKt := hK0.trans (hK1.mono fun _ h => h.elim)
  -- the dead set: the step cuts links only outside Bind's pair, which is covered (its caps)
  have hL : LK (invLinkW inv) σ σ2 := (lkm_setThreadState _ _ σ _ hm0).trans (lk_invokeSchedContext hshape _ hm1)
  have hP : ∀ p x, p = ct.bv → σ.kheap p = some (.tcb x) → Fl4Spec.runnable x.tcbState = true := by
    rintro p x rfl hk; rw [hkc] at hk; cases hk; exact hrunc
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hH := J.kern.heap
  have scCov : (∀ k, Z.th sc = some k → Covered (L.mem s') Z.G sc.val (sc.val + max (objSize k) 1)) ∧
      (∀ k, H sc = some k → Covered (L.mem s') Z.G sc.val (sc.val + 2 ^ k.bits)) := by
    obtain ⟨x, n, hk, -⟩ := hs.scs sc hsc
    have hHs := (hJ.sc sc x n (J.c0 sc hsc) hk).2
    have hsz := hssz x n hk
    have hfit := hH.fits sc _ hHs
    simp only [P1.HKind.bits] at hfit
    rw [hsz] at hfit
    refine J.cover_cap hW hslotS hslot (fun h => by cases h) (ok_inj (phys_eq _).symm) rfl
      (range_sc sc sb hsb hfit) fun k hk' => ?_
    rw [hHs] at hk'; cases hk'
    exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
  have hcovW : ∀ q ∈ D, invLinkW inv q.bv →
      (∀ k, Z.th q = some k → Covered (L.mem s') Z.G q.val (q.val + max (objSize k) 1)) ∧
      (∀ k, H q = some k → Covered (L.mem s') Z.G q.val (q.val + 2 ^ k.bits)) := by
    intro q _ hqW
    rcases hl with l | l
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextBind := by rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      obtain ⟨a0, rest, hex', rfl⟩ := (retP_bindHead _ _).of_run hrun
      rcases hex with ⟨-, he⟩ | ⟨hx0n, -, c, a1, rest', hc, hCR, hCV, he⟩
      · rw [he] at hex'; cases hex'
      rw [he] at hex'
      injection hex' with ha
      subst ha
      have hCa := hCR.abs
      have hxS := hx0S hx0n
      have hqsc : q.bv = sc.bv → q = sc := fun e => bv_inj e
      cases a1 with
      | threadCap t =>
        rcases hqW with e | e
        · rw [hqsc e]; exact scCov
        · cases c <;> simp only [absCap, reduceCtorEq, Fl4Spec.Cap.threadCap.injEq] at hCa
          rename_i p
          have hq : q = p := bv_inj (e.trans hCa)
          subst hq
          have hHp : H q = some .tcb := (hJ.tcb q).1 hCV
          have hfit := hH.fits q _ hHp
          simp only [P1.HKind.bits] at hfit
          refine J.cover_cap hW hxS hc (fun h => by cases h) (ok_inj (phys_eq _).symm) rfl (range_thread q hfit)
            fun k hk' => ?_
          rw [hHp] at hk'; cases hk'
          exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
      | notificationCap n b r =>
        rcases hqW with e | e
        · rw [hqsc e]; exact scCov
        · cases c <;> simp only [absCap, reduceCtorEq, Fl4Spec.Cap.notificationCap.injEq] at hCa
          rename_i p b' x1 x2
          have hq : q = p := bv_inj (e.trans hCa.1)
          subst hq
          have hty := hJ.typed x0 hxS
          rw [capV_of_capAt hc] at hty
          have hHp : H q = some .ntfn := (hty.2.1 q b' x1 x2 rfl).2
          have hfit := hH.fits q _ hHp
          simp only [P1.HKind.bits] at hfit
          refine J.cover_cap hW hxS hc (fun h => by cases h) (ok_inj (phys_eq _).symm) rfl
            (range_ntfn q b' x1 x2 hfit) fun k hk' => ?_
          rw [hHp] at hk'; cases hk'
          exact ⟨by simp only [P1.HKind.bits]; omega, fun z h => by cases h⟩
      | _ => exact hqW.elim
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextUnbindObject := by
        rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      obtain ⟨cap, rfl⟩ := (retP_unbindObjDec _ _).of_run hrun
      exact hqW.elim
  -- the yield fields kept (no YieldTo here)
  have hYK2 : YKeep σ σ2 :=
    (((pres_setThreadState (f := (true, true)) _ _ σ _ hm0).weaken (f' := (true, false)) (fun _ => rfl)
        (fun h => absurd h (by decide))).trans
      ((pres_invokeSchedContext inv σ0 _ hm1).weaken (f' := (true, false)) (fun _ => decide_eq_true hnY)
        (fun h => absurd h (by decide)))).ykeep rfl
  have hDead : ∀ q ∈ {q | q ∈ D ∧ ¬ invLinkW inv q.bv}, DeadP (L := L) H s' q := fun q hq =>
    J.deadP_sc_step hX' hW hKt hP hL hF hAI'.1 hY' (hYK2.dk q.bv) hq.2 (J.jcov.dead q hq.1)
  have hCov : ∀ q ∈ D, q ∉ {q | q ∈ D ∧ ¬ invLinkW inv q.bv} →
      (∀ k, Z.th q = some k → Covered (L.mem s') Z.G q.val (q.val + max (objSize k) 1)) ∧
      (∀ k, H q = some k → Covered (L.mem s') Z.G q.val (q.val + 2 ^ k.bits)) := fun q hq hn =>
    hcovW q hq (by_contra fun h => hn ⟨hq, h⟩)
  -- the TCB zombies' TCBs stay in the dead set: Bind's pair is named by the SC cap and the extra cap
  have hzW : ∀ p ∈ ZTcb (L := L) Z.th s, ¬ invLinkW inv p.bv := by
    intro p hp hqW
    have hqsc : p.bv = sc.bv → p = sc := fun e => bv_inj e
    rcases hl with l | l
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextBind := by rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      obtain ⟨a0, rest, hex', rfl⟩ := (retP_bindHead _ _).of_run hrun
      rcases hex with ⟨-, he⟩ | ⟨hx0n, -, c, a1, rest', hc, hCR, hCV, he⟩
      · rw [he] at hex'; cases hex'
      rw [he] at hex'
      injection hex' with ha
      subst ha
      have hCa := hCR.abs
      have hxS := hx0S hx0n
      have hscN : p = sc → False := fun e => J.selectedScNotZtcb hslotS
        (fun _ _ _ h => by rw [capV_of_capAt hslot] at h; cases h)
        (by rw [capV_of_capAt hslot, e]; simp [absCap, Fl4Spec.objRefs]) hp
      cases a1 with
      | threadCap t =>
        rcases hqW with e | e
        · exact hscN (hqsc e)
        · cases c <;> simp only [absCap, reduceCtorEq, Fl4Spec.Cap.threadCap.injEq] at hCa
          rename_i p'
          exact J.selectedScNotZtcb hxS (fun _ _ _ h => by rw [capV_of_capAt hc] at h; cases h)
            (by rw [capV_of_capAt hc]; show p.bv ∈ Fl4Spec.objRefs (absCap (.Thread p')); rw [e, hCa]
                simp [absCap, Fl4Spec.objRefs]) hp
      | notificationCap n b r =>
        rcases hqW with e | e
        · exact hscN (hqsc e)
        · cases c <;> simp only [absCap, reduceCtorEq, Fl4Spec.Cap.notificationCap.injEq] at hCa
          rename_i p' b' x1 x2
          exact J.selectedScNotZtcb hxS (fun _ _ _ h => by rw [capV_of_capAt hc] at h; cases h)
            (by rw [capV_of_capAt hc]; show p.bv ∈ Fl4Spec.objRefs (absCap (.Notification p' b' x1 x2))
                rw [e, hCa.1]; simp [absCap, Fl4Spec.objRefs]) hp
      | _ => exact hqW.elim
    · have hg : Fl4Spec.genInvocationType slbl = .schedContextUnbindObject := by
        rw [hlbl, l]; unfold scLabelOf; simp
      simp only [Fl4Spec.decodeSchedContextInvocation, hg] at hrun
      obtain ⟨cap, rfl⟩ := (retP_unbindObjDec _ _).of_run hrun
      exact hqW.elim
  have B' := J.sc_frame hW hKt hX' hCR' hRF' hY' hM' (J.sc_buf hW hKt) hRP' (J.sc_apart hW hKt)
    (J.sc_jpl hW hKt (J.idleW_keep hX'.fin.1.1.1 hF.2.1 hF.2.2).2)
    (J.sc_jcov hW hDead hCov (J.idleW_keep hX'.fin.1.1.1 hF.2.1 hF.2.2) hKd (fun q hq => hq.1))
    (J.sc_kern hW hKt hF hX' hDbg fun _ h => h.1)
    (J.sc_utc hW hKt hDbg) hN' hI' hC' (Or.inl (hC'.elim hOw' (curOwn_of_curInv hX'.fin.1.1.1 hI')))
    hO' hAI' hB' (Or.inr (Or.inl hCR'')) hBlk' hKd (J.idleW_keep hX'.fin.1.1.1 hF.2.1 hF.2.2).1
    (fun p hp => ⟨J.zD p hp, hzW p hp⟩)
  have F0 : NatK σ σ0 := natK_tkw hK0 (by
    intro p e y hy
    subst p
    rw [hkc0] at hy
    cases hy
    simp)
  have F := NatFoot.ofT hX hW (fun _ hb => J.tfoot_nh hb) (F0.trans (natK_tk hK1))
  exact Or.inr ⟨hr1, rfl, inv, σ0, σ2, hrun, he0, he1, Ac', Lst', _, B', F⟩


set_option maxHeartbeats 8000000 in
/-- Bind and UnbindObject at the selected cap. Either first phase rejects
the cap before writing, or the native decoder's scoped scheduler frame
carries the exact paired state to the VM relation. -/
theorem VmEptState.selectedSchedContextBindLikeS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hA : P0.ArchTotal arI) (hK : ARKeep arI AR) (hT : TimeAgree arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {ct cptr len buf lbl sc sb : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedContext sc sb) ex args exs)
    (hl : lbl = fl4_abi.label.SchedContextBind ∨ lbl = fl4_abi.label.SchedContextUnbindObject)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf ex
      ⦃ res => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.SchedContext sc sb) exs buffer) s res ⦄ := by
  have B := J.1.1
  have hs : AbsSlot Z.th sl := by
    obtain ⟨p, ep, hp⟩ := q.slot
    exact ⟨p, ep, Or.inl hp⟩
  obtain ⟨hsc, hpi, hback, hbn⟩ := B.selectedScBack hs q.capAt
  obtain ⟨⟨y, n, hk, hn⟩, -⟩ := B.scCap arI hs q.capAt
  have hsc0 := B.c0 sc hsc
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hHb := (hJ.sc sc y n hsc0 hk).2
  rw [hn] at hHb
  have hfit := B.kern.heap.fits sc _ hHb
  have hp1 : 1 ≤ sc.val := by
    rcases Nat.eq_zero_or_pos sc.val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hsc0
    · exact h
  have hsb : sb.val < 64 := by
    simp only [P1.HKind.bits] at hfit
    by_contra hge
    have : 2 ^ 64 ≤ 2 ^ sb.val := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hssz : ∀ y n, σ.kheap sc.bv = some (.schedContext y n) →
      n + Fl4Spec.minSchedContextBits = sb.val := by
    intro y' n' h'
    rw [hk] at h'
    cases h'
    exact hn
  obtain ⟨hcur, xc, hkc, hrun⟩ := B.curRunnable hni q.current
  have hcs := ct_schedulable (B.curInv (by rw [hni.2]; simp)) B.act B.inv (hcur ▸ hkc) hrun
  rw [hcur] at hcs
  have hex := ExtraOK.rel1 B.xtop.rel.1 q.extra
  have hxs : exAt ex 0 ≠ 0#u64 → IsSlot Z.th (exAt ex 0) := by
    intro hnz
    rcases hex with ⟨e, -⟩ | ⟨-, hS, -⟩
    · exact (hnz e).elim
    · exact hS
  obtain ⟨d, hd, hsame, _⟩ := sc_canon lbl
  have ed : d = lbl.bv := hsame (by rcases hl with e | e <;> rw [e] <;> simp)
  subst d
  refine WP.spec_mono (schedContextBindLikeStepS3 s a σ B hni hA hT (hT.mb a) hmax htu
    Ipc.msgOK_holds lbl lbl.bv hd sb hsc hpi hl hback hbn q.current hcs ex _ (exAt_idx0 ex) exs hex
    len buf blk call don fp args (Fl4Spec.toBl cptr.bv) sl buffer q.capAt hs hsb hssz hxs
    (decode_sched_context_keepAR L.total hA hK)) ?_
  intro r hr
  rcases hr with ⟨e, e', hr, he, hErr⟩ | ⟨hr, rfl, inv, σ1, σ2, he, hs1, hp, Ac2, Lst2, D2, B2, F2⟩
  · subst r
    exact Or.inl ⟨e, rfl, rfl, ⟨e', he, hErr⟩, J.anyX arI⟩
  · rw [scSpecDecV lbl.bv lbl.bv sc sb args (Fl4Spec.toBl cptr.bv) sl exs buffer (fun _ _ => rfl)]
    refine Or.inr ⟨.base (.invokeSchedContext inv), (DecOut.of_eq he).liftME.liftME, σ1,
      by rw [hcur]; exact hs1, (.ok [], σ2), ?_,
      Or.inl ⟨hr, rfl, (J.ofNat (V' := Z.vs) B2 F2).anyX arI⟩⟩
    change ((.ok [], σ2) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
      ((Fl4Spec.NonDetE.liftE (Fl4Spec.invokeSchedContext (Z := Unit) inv)).run σ1).1
    exact mem_liftE (x := ([], σ2)) (by rw [hp]; exact Set.mem_singleton _)


set_option maxHeartbeats 16000000 in
/-- Consumed at the selected SC cap. The returned time words and the
conditional eager reply are taken from the actual matched execution. -/
theorem VmEptState.selectedSchedContextConsumedS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {ct cptr len buf lbl sc sb : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedContext sc sb) ex args exs)
    (h44 : lbl = fl4_abi.label.SchedContextConsumed)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf ex
      ⦃ res => VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don
        (specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.SchedContext sc sb) exs buffer) ct s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases fp
  case true =>
    simp only [↓reduceIte, WP.spec_ok]
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
    exact run_liftME_err rfl
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d, hd, -, hcanon⟩ := sc_canon lbl
    rw [scSpecDecV lbl.bv d sc sb args (Fl4Spec.toBl cptr.bv) sl exs buffer hcanon]
    have B := J.1.1
    have hs : AbsSlot Z.th sl := by
      obtain ⟨p, ep, hp⟩ := q.slot
      exact ⟨p, ep, Or.inl hp⟩
    obtain ⟨hsc, -, hback, -⟩ := B.selectedScBack hs q.capAt
    have hS := B.xtop.fin.1.1.1
    obtain ⟨Q, R', hc, hs'⟩ := hS.lists
    have hct' : ct = nodeW st s Z.c layout.node.CUR_THREAD := by
      have h := sched.cur_thread.spec' (L := L) s
      rw [q.current, WP.spec_ok, hc.cur] at h; exact h
    have hctT : ct ∈ Z.T := hct' ▸ hc.curT
    have hcW : ct = L.curW s := by
      have h := P1.sched.cur_thread.spec (st := st) s
      rw [q.current, WP.spec_ok] at h
      exact h
    have hg : Fl4Spec.genInvocationType d = .schedContextConsumed := by
      rw [hd, h44]; unfold scLabelOf; simp
    have hdec :
        (Fl4Spec.decodeSchedContextInvocation (Z := Unit) d sc.bv (exs.map Prod.fst)).run σ =
          ({(.ok (.invokeSchedContextConsumed sc.bv), σ)}, False) := by
      unfold Fl4Spec.decodeSchedContextInvocation
      rw [hg]
      rfl
    obtain ⟨s1, σ1, Lst1, x, _, _, hs1, he0, J1, eσ1, _, _, _⟩ := J.restartK hni
    have hs1' : sched.set_thread_state st s ct sched.TS_RESTART = ok s1 := hcW.symm ▸ hs1
    have hk1 : σ1.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
      rw [eσ1, ← hcW, stsAct_kheap]
      simp [updK]
    have B1 := J1.1.1
    have hS1 := B1.xtop.fin.1.1.1
    obtain ⟨Q1, R1, hc1, hs1S⟩ := hS1.lists
    obtain ⟨z, n, hkz, -⟩ := hs1S.scs sc hsc
    obtain ⟨c, v, hv⟩ := updConsumed_one hkz
    let σu := updSc σ1 sc.bv (Fl4Spec.scConsumedUpdate (fun _ => v) z) n
    have hsct : ct.bv ≠ sc.bv := fun e => by rw [e, hkz] at hk1; cases hk1
    have hku : σu.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
      simp only [σu, updSc, updK, Function.update_of_ne hsct]
      exact hk1
    have hrc : Fl4Spec.returnConsumed (Z := Unit) sc.bv σ1 = ({(Fl4Spec.wordsFromTime c, σu)}, False) := by
      unfold Fl4Spec.returnConsumed
      rw [nd_bind_one hv]
      rfl
    have hsetc : Fl4Spec.setConsumed (Z := Unit) sc.bv ct.bv σ1 =
        Fl4Spec.replyFromKernel (Z := Unit) ct.bv (0, Fl4Spec.wordsFromTime c) σu := by
      unfold Fl4Spec.setConsumed
      rw [nd_bind_one hv]
    have hSC : schedcontext.set_consumed st arI s1 a sc ct call ⦃ s3 => ∃ σ2,
        Fl4Spec.NonDet.when (call = true) (Fl4Spec.replyFromKernel (Z := Unit) ct.bv (0, Fl4Spec.wordsFromTime c)) σu =
          ({((), σ2)}, False) ∧
        ∃ y, σ2.kheap ct.bv = some (.tcb y) ∧ y.tcbState = .restart ∧
        ∃ (W : XVs), VmEptState (L := L) arI V X XL AR (Z.mv Z.G W) H Cs Ac Lst1 D s3 a σ2 ⦄ := by
      cases call
      case false =>
        unfold schedcontext.set_consumed
        refine WP.spec_bind (B1.updConsumedN hAT hmax htu hsc hctT) ?_
        rintro ⟨cv, s3⟩ ⟨σ2, c', he2, W, B2, F2⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hv] at he2
        obtain ⟨-, e⟩ := Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst he2))
        have e' : σu = σ2 := e
        subst σ2
        refine (WP.spec_ok _).2 ⟨σu, ?_, _, hku, rfl, W, J1.ofNat B2 F2⟩
        unfold Fl4Spec.NonDet.when
        rw [ite_eq_right (by simp)]
        rfl
      case true =>
        refine WP.spec_mono (B1.setConsumedJV hAT hmax htu hsc hctT) ?_
        rintro s3 ⟨σ2, he2, hy, hQ, hw, B2⟩
        have F2 := NatFoot.ofW B1.xtop hw (fun _ h => Ipc.FinW.oobj hS1 h)
          (fun _ h => Ipc.FinW.nv hS1 h) (fun _ h => B1.finW_nh h) (natK_qky hQ)
        obtain ⟨v', w', hshape⟩ := Sched.setConsumed_shape hkz hk1
        have eσ2 := the_result hshape he2
        refine ⟨σ2, ?_, Endp.replyTcb { x with tcbState := .restart } w',
          by rw [eσ2]; simp [updK], rfl, Z.vs, J1.ofNat (V' := Z.vs) B2 F2⟩
        unfold Fl4Spec.NonDet.when
        rw [ite_eq_left rfl, ← hsetc]
        exact he2
    unfold schedcontext.decode
    step with P1.obj.Sc.tcb.spec as ⟨i, hi⟩
    rw [scTcbA_eq] at hi
    subst hi
    refine WP.spec_bind (scStallLocal B sc (fun h => (hback h).1)) ?_
    intro r hr
    subst hr
    show (sched.cur_thread st s >>= _) ⦃ _ ⦄
    rw [q.current, bind_tc_ok, ite_eq_left h44, hs1']
    simp only [bind_ok]
    refine WP.spec_bind hSC ?_
    rintro s3 ⟨σ2, hrf, y, hk2, hrs2, W, J2⟩
    refine WP.spec_bind (J2.1.1.runJ hctT hk2 hrs2) ?_
    rintro s4 ⟨Lst4, B4, F4⟩
    rw [WP.spec_ok]
    let σ4 := stsAct (updK σ2 ct.bv (.tcb { y with tcbState := .running })) ct.bv
    have hk4 : σ4.kheap ct.bv = some (.tcb { y with tcbState := .running }) := by
      simp [σ4, stsAct_kheap, updK]
    have hNR := B4.notRestart hctT hk4 (by intro h; cases h)
    have J4 := J2.ofNat (V' := (Z.mv Z.G W).vs) B4 F4
    refine Or.inr ⟨rfl, hNR, .base (.invokeSchedContext (.invokeSchedContextConsumed sc.bv)),
      (DecOut.of_eq hdec).liftME.liftME, σ1, he0, Fl4Spec.wordsFromTime c, σu, ?_,
      ((), σ4), ?_, B4.xtop.relTop, J4.anyX arI⟩
    · change ((.ok (Fl4Spec.wordsFromTime c), σu) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.NonDetE.liftE (Fl4Spec.returnConsumed (Z := Unit) sc.bv)).run σ1).1
      exact mem_liftE (x := (Fl4Spec.wordsFromTime c, σu)) (by rw [hrc]; exact Set.mem_singleton _)
    · rw [specTail_of_restart hku rfl, nd_bind_one hrf, Notif.setThreadState_eq .running hk2]
      exact Set.mem_singleton _


private theorem JAtZB.selectedScSchedHead {Ac D : Set U64} {Lst : U64 → List U64}
    {s : S} {σ : Fl4Spec.State Unit} (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {b : U64} (hw : SchW (L := L) Z.T Z.c s b) : b ≠ P1.vHeadA st s := by
  intro e
  subst b
  have hhead : (P1.vHeadA st s).val = (L.ksb s).val + 80 := vHead_val B.kern.ksbFit
  rcases hw with ⟨t, ht, hw⟩ | ⟨hb, -, -⟩ | ⟨k, hk, hv⟩
  · have hd := B.kern.hks t _ (B.zH.1 t ht) (fun _ h => by cases h)
    simp only [P1.HKind.bits, Nat.reducePow] at hd
    have hf := tfield3_val (B.ip.e.tcb t ht) hw
    rw [hhead] at hf
    rcases hf with h | h | h <;> omega
  · have hbase : L.nodeBase s Z.c = (L.ksb s).val + 13568 + Z.c.val * 4288 := rfl
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem JAtZB.selectedScSchedStep
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {s' : S} {σ' : Fl4Spec.State Unit}
    (h : SchedStep (L := L) Z.th s σ s' σ') :
    ∃ Ac' Lst' D', JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a σ' ∧ NatFoot (L := L) Z s σ s' σ' := by
  have hX := J.xtop
  have hw := (h.2.1 Z.N Z.T Z.C Z.c J.thT hX.fin.1.1.1 hX.fin.1.1.2.2.1).2.1
  obtain ⟨Ac', Lst', D', B'⟩ := J.schedJ h
  exact ⟨Ac', Lst', D', B', NatFoot.ofW hX hw
    (fun _ hb => schW_oobj hX.fin.1.1.1.placed.tcb hb)
    (fun _ hb => J.schW_nv hb) (fun _ hb => J.selectedScSchedHead hb) (NatK.of_kheap h.1.kh)⟩

set_option maxHeartbeats 4000000 in
/-- **`dequeue` at `J`** (DomSched's `dequeue_schedStep`, a scheduler step:
`JAtZ.schedJ`). -/
private theorem JAtZB.scDequeueS3 (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T) :
    sched.dequeue st s t ⦃ s' => ∃ σ', Fl4Spec.tcbSchedAction (Z := Unit) Fl4Spec.tcbSchedDequeue t.bv σ =
      ({((), σ')}, False) ∧
      ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a σ' ∧ NatFoot (L := L) Z s σ s' σ' ⦄ := by
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc, hs⟩ := hS.lists
  obtain ⟨x, hk, -⟩ := hs.tcb t ht
  refine WP.spec_mono (dequeue_schedStep (J.thTcb ht) hk hS ht) ?_
  rintro s' ⟨-, -, -, hSS⟩
  exact ⟨_, tcbSchedAction_gen hk _, J.selectedScSchedStep hSS⟩

set_option maxHeartbeats 4000000 in
/-- **`enqueue` of a schedulable thread at `J`** (DomSched's
`enqueue_schedStep`; `JAtZ.schedJ`). -/
private theorem JAtZB.scEnqueueS3 (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : t ∈ Z.T)
    (hsch : Fl4Spec.schedulable t.bv σ = true) :
    sched.enqueue st s t ⦃ s' => ∃ σ', Fl4Spec.tcbSchedAction (Z := Unit) Fl4Spec.tcbSchedEnqueue t.bv σ =
      ({((), σ')}, False) ∧
      ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a σ' ∧ NatFoot (L := L) Z s σ s' σ' ⦄ := by
  have hS := J.xtop.fin.1.1.1
  have hR := J.xtop.fin.1.1.2.2.1
  obtain ⟨Q, R0, hc, hs⟩ := hS.lists
  obtain ⟨x, hk, -⟩ := hs.tcb t ht
  have hd := (schedulable_eq hR hS ht).trans hsch
  obtain ⟨hrw, hbd, hmx, hrl⟩ := of_decide_eq_true hd
  have hrun : P1.Runnable (L.mem s (P1.stA t)) := by rw [stA_tStA]; exact hrw
  refine WP.spec_mono (enqueue_schedStep (J.thTcb ht) hk hS ht (fun _ => hrl) hsch hrun hbd hrl
    (fun e => by rw [e] at hmx; simp at hmx)) ?_
  rintro s' ⟨-, -, -, hSS⟩
  exact ⟨_, tcbSchedAction_gen hk _, J.selectedScSchedStep hSS⟩

set_option maxHeartbeats 8000000 in
/-- **The yield links at `J`** (`yield_switches`' `set_yield_to` and
`set_yield_from` of a switching YieldTo; as `JAtZ.cancelYieldJ` with the
links set: `YieldRel.pair`, P1's `yield_link.blk`). -/
private theorem JAtZB.scLinkYieldS3 (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {ct sc : U64} (hct : ct ∈ Z.T)
    (hsc : sc ∈ Z.C) (hy0 : L.mem s (yieldA ct) = 0#u64) {xc : Fl4Spec.Tcb}
    (hkc : σ.kheap ct.bv = some (.tcb xc)) {y : Fl4Spec.SchedContext} {n : Nat}
    (hks : σ.kheap sc.bv = some (.schedContext y n)) (hyf : y.scYieldFrom = none)
    (hrun : P1.Runnable (L.mem s (P1.stA ct))) (htw : L.mem s (P1.scTcbA sc) ≠ 0#u64) :
    let s' := L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct
    let σ' := updSc (updK σ ct.bv (.tcb { xc with tcbYieldTo := some sc.bv })) sc.bv
      { y with scYieldFrom := some ct.bv } n
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D'
      s' a σ' ∧ NatFoot (L := L) Z s σ s' σ' := by
  have hS := J.xtop.fin.1.1.1
  have hR := J.xtop.fin.1.1.2.2.1
  obtain ⟨Q, R, hc, hs⟩ := hS.lists
  have hT := hc.tcbs
  have hct0 : ct ≠ 0#u64 := fun e => (hc.tcbs ct hct).ne0 (by rw [e]; rfl)
  have hsc0 : sc ≠ 0#u64 := J.c0 sc hsc
  obtain ⟨x', n', hk', hx⟩ := hs.scs sc hsc
  rw [hks] at hk'; cases hk'
  have hsw56 := sw_hdr hS hsc (K := 56#u64) (by simp) (by simp) (by decide)
  have hal56 : Aligned (scW sc 56#u64) := (hx.hdr (K := 56#u64) (by simp) (by simp)).1
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hscS : sc ∈ P1.Heap.scs H := ⟨_, (hJ.sc sc y n hsc0 hks).2⟩
  have hctH : ct ∈ P1.Heap.tcbs H := J.zH.1 ct hct
  have hblk := (P1.yield_link.blk J.blk hctH hscS).1
  -- the spec side
  obtain ⟨hS1, hf1, hK1⟩ := hS.set_yt hct hkc sc
  rw [Notif.optRef_ne hsc0] at hS1 hK1
  have hpc' : sc.bv ≠ ct.bv := fun e => by rw [e, hkc] at hks; cases hks
  have hka : (updK σ ct.bv (.tcb { xc with tcbYieldTo := some sc.bv })).kheap sc.bv =
      some (.schedContext y n) := by simp [updK, hpc', hks]
  obtain ⟨hS2, hf2, hK2, hw2⟩ := hS1.set_sc_yf hsc hka ct
  rw [Notif.optRef_ne hct0] at hS2 hK2
  have hR2 := (hR.frame hS.placed hf1 hK1).frame hS1.placed hf2 hK2
  have hN2 := (J.nsc.updTcb (t := ct.bv) (x := { xc with tcbYieldTo := some sc.bv })).updSc
    (p := sc.bv) (y := { y with scYieldFrom := some ct.bv }) (n := n)
  have hI2 := (J.inv.ytUpd hkc (some sc.bv)).scFields (y' := { y with scYieldFrom := some ct.bv }) hka rfl rfl rfl rfl
  have hY2 := J.yld.pair J.c0 hct hsc hy0 hkc hks hyf
    (m' := L.mem (L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct))
    (fun u hu hne => by
      rw [WritesIn.yield_keep hT hw2 u hu, L.mem_wr_ne (yieldA_aligned hT hct) (yieldA_aligned hT hu)
        (fun e => hne (yieldA_inj hT hct hu (UScalar.eq_of_val_eq e).symm))])
    (by rw [WritesIn.yield_keep hT hw2 ct hct]; exact L.mem_wr_same (yieldA_aligned hT hct))
  set σ' := updSc (updK σ ct.bv (.tcb { xc with tcbYieldTo := some sc.bv })) sc.bv
    { y with scYieldFrom := some ct.bv } n with hσ'
  have hm : ((), σ') ∈ (yieldLink ct.bv sc.bv σ).1 := by
    rw [yieldLink_eq hkc hks hpc']; exact Set.mem_singleton _
  have hK : ScTKw (fun _ => False) σ σ' := nkt_yieldLink ct.bv sc.bv σ _ hm
  have hsok : SOK (false, true) σ σ' := pres_yieldLink ct.bv sc.bv σ _ hm
  have hA : QKY σ σ' := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q => ?_⟩
    by_cases e1 : q = ct.bv
    · subst e1; exact Or.inr (Or.inl ⟨xc, { xc with tcbYieldTo := some sc.bv }, hkc, by simp [σ', updK, Ne.symm hpc'], rfl⟩)
    by_cases e2 : q = sc.bv
    · subst e2; exact Or.inr (Or.inr ⟨y, { y with scYieldFrom := some ct.bv }, n, hks, by simp [σ', updK], rfl⟩)
    · exact Or.inl (by simp [σ', updK, e1, e2])
  -- FL4's writes
  have hal' : Aligned (scYieldFromA sc) := by rw [scYieldFromA_eq]; exact hal56
  have hW : P1.WritesIn st s (L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct) (TFoot st Z.T Z.N Z.C Z.c s σ) :=
    ((writesIn_wr (st := st) (s := s) (v := sc) (yieldA_aligned hT hct)).trans
      (writesIn_wr (st := st) (s := L.wr s (yieldA ct) sc) (v := ct) hal')).mono fun b hb => by
      rcases hb with rfl | rfl
      · exact Or.inr ⟨ct, hct, rfl⟩
      · exact Or.inl (KFoot.of_sw (by rw [scYieldFromA_eq]; exact hsw56))
  have hKW : P1.WritesIn st s (L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct)
      (P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) s) :=
    ((writesIn_wr (st := st) (s := s) (v := sc) (yieldA_aligned hT hct)).trans
      (writesIn_wr (st := st) (s := L.wr s (yieldA ct) sc) (v := ct) hal')).mono fun b hb => by
      rcases hb with rfl | rfl
      · exact P1.kw_field (K := 3472#u64) hctH (by simp) (by simp) (by simp)
      · obtain ⟨h128, -, -, -, -, -, -, e56⟩ := P1.sc_facts J.blk.2.2.1.1 hscS
        have e : (scYieldFromA sc).val = sc.val + 56 := e56
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sc, hscS, by rw [e]; omega, by rw [e]; omega⟩)))
  have hDbg := J.kw_dbg hKW
  have hKd := J.kw_dbgKeep hKW
  have hX' : XTopAt (L := L) AR Z _ a σ' :=
    xtop_sc_step (ct := σ.curThread) J.xtop J.ip J.nk hW (hK.mono fun _ h => h.elim) hS2 hR2 id
  have hall := ScAll.of_tr hS J.rp J.mcp J.call J.rfree ⟨hS2, hR2, hN2, hI2⟩ hY2 (hW.mono fun b hb => Or.inl hb)
    hsok rfl
  obtain ⟨-, -, hM', ⟨Lst', hCR', hRF'⟩, hRP', -⟩ := hall
  have hAI := hA.actIdle J.act
  -- the dead stay dead: the caller (runnable) and the SC (with a thread) are not dead
  have hdead : ∀ q ∈ D, DeadP (L := L) H (L.wr (L.wr s (yieldA ct) sc) (scYieldFromA sc) ct) q := fun q hq => by
    have hd := J.jcov.dead q hq
    have hqc : q.bv ≠ ct.bv := fun e => by
      rw [P1.eq_of_bv e] at hd
      exact P1.runnable_ne_inactive hrun (hd.1 (J.zH.1 ct hct)).1
    have hqs : q.bv ≠ sc.bv := fun e => by
      rw [P1.eq_of_bv e] at hd
      exact htw (hd.2.2.2.2 _ (hJ.sc sc y n hsc0 hks).2).1
    exact J.deadP_sc_step hX' hW hK (fun _ _ h => h.elim) (hA.lk (W := fun _ => False)) hA.fk hAI.1 hY2
      (YDeadKeep.of_at (by simp [σ', updK, hqc, hqs])) (fun h => h) hd
  refine ⟨Ac, Lst', D, J.sc_frame hW hK hX' hCR' hRF' hY2 hM' (J.sc_buf hW hK) hRP' (J.sc_apart hW hK)
    (J.sc_jpl hW hK (J.idleW_keep hX'.fin.1.1.1 hA.fk.2.1 hA.fk.2.2).2) (J.sc_jcov hW hdead (fun q hq hn => absurd hq hn) (J.idleW_keep hX'.fin.1.1.1 hA.fk.2.1 hA.fk.2.2) hKd subset_rfl)
    (J.sc_kern hW hK hA.fk hX' hDbg fun _ h => h)
    (J.sc_utc hW hK hDbg) hN2 hI2 (hA.cur J.cur) (hA.own J.own) (hA.off J.off) hAI (hA.bsa J.bsa)
    (hA.curRunM J.curRun) hblk hKd (J.idleW_keep hX'.fin.1.1.1 hA.fk.2.1 hA.fk.2.2).1 J.zD, ?_⟩
  exact NatFoot.ofT J.xtop hW (fun _ h => J.tfoot_nh h) (natK_tk hK)

set_option maxHeartbeats 16000000 in
/-- **`yield_switches` at `J`** (ScYieldTo's `yield_switches_refines` with
`JAtZ` carried): the SC's thread not schedulable (nothing), of lower
priority than the caller (requeued: `JAtZ.scDequeueS3`, `JAtZ.scEnqueueS3`), or
else the yield links (`JAtZ.scLinkYieldS3`), the requeues and the reschedule
(`JAtZ.reschedJ`); the spec's `return_now` computation (`yieldSwitch`)
returns the negation. Without a switch the heap is kept. -/
private theorem JAtZB.scYieldSwitchesS3 (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {sc : U64} (hsc : sc ∈ Z.C) {x : Fl4Spec.SchedContext} {n : Nat} (hk : σ.kheap sc.bv = some (.schedContext x n))
    (hyf : x.scYieldFrom = none) {t : U64} (ht : t ∈ Z.T) (htc : x.scTcb = some t.bv)
    {ct : U64} (hct : ct ∈ Z.T) (hcur : σ.curThread = ct.bv) (hyc : L.mem s (yieldA ct) = 0#u64)
    (hcs : Fl4Spec.schedulable ct.bv σ = true) :
    schedcontext.yield_switches st s sc ct ⦃ r => ∃ σ', yieldSwitch sc.bv σ = ({(!r.1, σ')}, False) ∧
      (r.1 = false → σ'.kheap = σ.kheap) ∧
      ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64), JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' r.2 a σ' ∧ NatFoot (L := L) Z s σ r.2 σ' ⦄ := by
  have hS := J.xtop.fin.1.1.1
  have hR := J.xtop.fin.1.1.2.2.1
  obtain ⟨Q, R, hc, hs⟩ := hS.lists
  obtain ⟨x', n', hk', hx⟩ := hs.scs sc hsc
  rw [hk] at hk'; cases hk'
  obtain ⟨xt, hkt, -, -, -, hpt⟩ := hs.tcb t ht
  obtain ⟨xc, hkc, -, -, -, hpc⟩ := hs.tcb ct hct
  have htw := word24_of hS hsc hk htc
  have hpre : ∀ (k : Fl4Spec.ObjRef → Bool → Fl4Spec.SMonad Unit Bool),
      (Fl4Spec.getScObjRef Fl4Spec.SchedContext.scTcb sc.bv >>= fun scTcbOpt =>
        Fl4Spec.NonDet.assertOpt scTcbOpt >>= fun tcbPtr =>
          Fl4Spec.NonDet.gets (Fl4Spec.schedulable tcbPtr) >>= fun b => k tcbPtr b) σ =
        k t.bv (Fl4Spec.schedulable t.bv σ) σ := by
    intro k
    rw [nd_bind_one (getScObjRef_eq hk _), htc,
      nd_bind_one (show Fl4Spec.NonDet.assertOpt (σ := Fl4Spec.State Unit) (some t.bv) σ = ({(t.bv, σ)}, False)
        from rfl), nd_gets_bind]
  unfold schedcontext.yield_switches
  step with obj.Sc.tcb.spec as ⟨i, hi⟩
  rw [scTcbA_eq, htw] at hi
  subst hi
  step with Sched.sched.is_schedulable.spec' as ⟨b, hb⟩
  rw [schedulable_eq hR hS ht] at hb
  subst hb
  by_cases hsb : Fl4Spec.schedulable i.bv σ = true
  swap
  · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
    refine (WP.spec_ok _).mpr ⟨σ, ?_, fun _ => rfl, Ac, Lst, D, J, NatFoot.refl Z s σ⟩
    unfold yieldSwitch
    rw [hpre]
    simp only [hsb, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [hsb, ↓reduceIte]
  step with obj.Sc.cpu.spec as ⟨i1, hi1⟩
  have hi1' : i1 = Z.c := by rw [hi1, scCoreA_eq]; exact hS.core sc hsc
  subst hi1'
  step with LawfulStore.cur_cpu_spec as ⟨i2, hi2⟩
  rw [hc.cur] at hi2
  subst hi2
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.prio.spec as ⟨i3, hi3⟩
  step with obj.Tcb.prio.spec as ⟨i4, hi4⟩
  subst hi3 hi4
  by_cases hlt : L.mem s (prioA i) < L.mem s (prioA ct)
  · simp only [hlt, ↓reduceIte]
    refine WP.spec_bind (J.scDequeueS3 ht) ?_
    rintro s1 ⟨σ1, he1, Ac1, Lst1, D1, J1, F1⟩
    obtain ⟨hk1, hr1, -⟩ := tsa_keep hkt he1
    have hsb1 : Fl4Spec.schedulable i.bv σ1 = true := by rw [schedulable_heap hk1 hr1]; exact hsb
    refine WP.spec_bind (J1.scEnqueueS3 ht hsb1) ?_
    rintro s2 ⟨σ2, he2, Ac2, Lst2, D2, J2, F2⟩
    obtain ⟨hk2, -, -⟩ := tsa_keep (show σ1.kheap i.bv = some (.tcb xt) by rw [hk1]; exact hkt) he2
    refine (WP.spec_ok _).mpr ⟨σ2, ?_, fun _ => hk2.trans hk1, Ac2, Lst2, D2, J2, J.natTrans F1 F2⟩
    unfold yieldSwitch
    rw [hpre]
    simp only [hsb, ↓reduceIte]
    rw [nd_gets_bind, hcur, nd_bind_one (threadGet_eq _ hkt), nd_bind_one (threadGet_eq _ hkc),
      ite_eq_left ((prio_lt_iff hpt hpc).1 hlt), nd_bind_one he1, nd_bind_one he2]; rfl
  · simp only [hlt, ↓reduceIte]
    refine WP.spec_bind (obj.Tcb.set_yield_to.spec s ct sc) ?_
    rintro s1 rfl
    refine WP.spec_bind (obj.Sc.set_yield_from.spec _ sc ct) ?_
    rintro s2 rfl
    have hpc' : sc.bv ≠ ct.bv := fun e => by rw [e, hkc] at hk; cases hk
    have hka : (updK σ ct.bv (.tcb { xc with tcbYieldTo := some sc.bv })).kheap sc.bv =
        some (.schedContext x n) := by simp [updK, hpc', hk]
    have hsf := (SFrame.ytUpd hkc (some sc.bv)).trans
      (SFrame.updSc (x' := { x with scYieldFrom := some ct.bv }) hka rfl rfl)
    have hrunc : P1.Runnable (L.mem s (P1.stA ct)) := by
      obtain ⟨hrw, -, -, -⟩ := of_decide_eq_true ((schedulable_eq hR hS hct).trans hcs)
      rw [stA_tStA]; exact hrw
    obtain ⟨AcL, LstL, DL, JL, FL⟩ := J.scLinkYieldS3 hct hsc hyc hkc hk hyf hrunc
      (by rw [scTcbA_eq, htw]; exact fun e => (hc.tcbs i ht).ne0 (by rw [e]; rfl))
    obtain ⟨xtL, hktL, -⟩ := hsf.tcb _ xt hkt
    obtain ⟨xcL, hkcL, -⟩ := hsf.tcb _ xc hkc
    refine WP.spec_bind (JL.scDequeueS3 ht) ?_
    rintro s3 ⟨σ3, he3, Ac3, Lst3, D3, J3, F3⟩
    obtain ⟨hk3, hr3, -⟩ := tsa_keep hktL he3
    have hcs3 : Fl4Spec.schedulable ct.bv σ3 = true := by
      rw [schedulable_heap hk3 hr3]; exact hsf.schedulable hcs
    refine WP.spec_bind (J3.scEnqueueS3 hct hcs3) ?_
    rintro s4 ⟨σ4, he4, Ac4, Lst4, D4, J4, F4⟩
    obtain ⟨hk4, hr4, -⟩ := tsa_keep (show σ3.kheap ct.bv = some (.tcb xcL) by rw [hk3]; exact hkcL) he4
    have hsb4 : Fl4Spec.schedulable i.bv σ4 = true := by
      rw [schedulable_heap hk4 hr4, schedulable_heap hk3 hr3]; exact hsf.schedulable hsb
    refine WP.spec_bind (J4.scEnqueueS3 ht hsb4) ?_
    rintro s5 ⟨σ5, he5, Ac5, Lst5, D5, J5, F5⟩
    obtain ⟨s6, hr6, σ6, he6, Ac6, Lst6, D6, J6, F6⟩ := J5.reschedJ
    rw [hr6, bind_ok]
    refine (WP.spec_ok _).mpr ⟨σ6, ?_, fun h => absurd h (by simp), Ac6, Lst6, D6, J6, J.natTrans FL (JL.natTrans F3 (J3.natTrans F4 (J4.natTrans F5 F6)))⟩
    unfold yieldSwitch
    rw [hpre]
    simp only [hsb, ↓reduceIte]
    rw [nd_gets_bind, hcur, nd_bind_one (threadGet_eq _ hkt), nd_bind_one (threadGet_eq _ hkc),
      ite_eq_right (fun h => hlt ((prio_lt_iff hpt hpc).2 h))]
    show (Fl4Spec.threadSet _ ct.bv >>= _) σ = _
    rw [nd_bind_one (threadSet_eq _ hkc)]
    show (Fl4Spec.updateSchedContext sc.bv _ >>= _) (updK σ ct.bv (.tcb { xc with tcbYieldTo := some sc.bv })) = _
    rw [nd_bind_one (updateSchedContext_eq hka _)]
    show (Fl4Spec.tcbSchedAction (Z := Unit) Fl4Spec.tcbSchedDequeue i.bv >>= _)
      (updSc (updK σ ct.bv (.tcb { xc with tcbYieldTo := some sc.bv })) sc.bv
      { x with scYieldFrom := some ct.bv } n) = _
    rw [nd_bind_one he3, nd_bind_one he4, nd_bind_one he5, nd_bind_one he6]; rfl

/-- Completing an existing yield leaves the architecture state unchanged. -/
private theorem scYieldCompletionArch (s : S) (a : A) (hAT : P0.ArchTotal arI) (y : U64) :
    schedcontext.complete_yield_to st arI s a y ⦃ r => r.2 = a ⦄ := by
  unfold schedcontext.complete_yield_to
  refine WP.spec_bind (P0.obj.Tcb.is_null.p0 y) ?_
  intro b _
  split
  · exact (WP.spec_ok _).mpr rfl
  · refine WP.spec_bind (P0.obj.Tcb.yield_to.p0 st y s L.total) ?_
    intro i _
    split
    · refine WP.spec_bind (P0.schedcontext.set_consumed.p0 st arI s a i y true L.total hAT) ?_
      intro s1 _
      refine WP.spec_bind (P0.schedcontext.cancel_yield_to.p0 st s1 y L.total) ?_
      intro s2 _
      exact (WP.spec_ok _).mpr rfl
    · exact (WP.spec_ok _).mpr rfl


set_option maxHeartbeats 16000000 in
private theorem VmEptState.scYieldToS3 [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hAT : P0.ArchTotal arI)
    (hmb : sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {sc : U64} (hsc : sc ∈ Z.C) {t : U64} (ht : t ∈ Z.T)
    {x : Fl4Spec.SchedContext} {n : Nat} (hk : σ.kheap sc.bv = some (.schedContext x n)) (htc : x.scTcb = some t.bv)
    {ct : U64} (hct : ct ∈ Z.T) (hcur : σ.curThread = ct.bv)
    {xc : Fl4Spec.Tcb} (hkc : σ.kheap ct.bv = some (.tcb xc)) (hrs : xc.tcbState = .restart)
    (hycn : xc.tcbYieldTo = none) (hcs : Fl4Spec.schedulable ct.bv σ = true) (call : Bool) :
    schedcontext.yield_to st arI s a sc call ⦃ r => r.2 = a ∧ ∃ data σy,
      Fl4Spec.schedContextYieldTo (Z := Unit) sc.bv σ = ({(data, σy)}, False) ∧
      ((data = [] ∧ VEAnyX (L := L) arI AR r.1 r.2 σy) ∨
        (L.mem r.1 (stA ct) ≠ sched.TS_RESTART ∧ ∃ σ2, ((), σ2) ∈ (specTail call ct.bv data σy).1 ∧
          RelTopM (L := L) r.1 σ2 ∧ VEAnyX (L := L) arI AR r.1 r.2 σ2)) ⦄ := by
  have B := J.1.1
  have hS := B.xtop.fin.1.1.1
  obtain ⟨Q, R, hc, hs⟩ := hS.lists
  obtain ⟨x0, n0, hk0, hx⟩ := hs.scs sc hsc
  rw [hk] at hk0; cases hk0
  have hsc0 := B.c0 sc hsc
  have hyfw : x.scYieldFrom = Notif.optRef (L.mem s (scYieldFromA sc)) := by
    rw [scYieldFromA_eq]; exact hx.yieldFrom
  have hyc : L.mem s (yieldA ct) = 0#u64 := by
    obtain ⟨y0, hy0, e0⟩ := B.yld.tcb ct hct
    rw [hkc] at hy0; cases hy0
    exact optRef_eq_none (by rw [← e0]; exact hycn)
  -- the SC's thread holds the SC
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hscS : sc ∈ P1.Heap.scs H := ⟨_, (hJ.sc sc x n hsc0 hk).2⟩
  obtain ⟨-, -, -, xt, hkt, hxt⟩ := scBack_of hS B.blk.2.2.1 B.tcbs_eq.1.symm hsc hscS hsc0 hk htc
  unfold schedcontext.yield_to
  step with obj.Sc.yield_from.spec' as ⟨yf, hyf⟩
  subst hyf
  step with obj.Tcb.is_null.spec as ⟨b, hb⟩
  subst hb
  refine WP.spec_bind (show _ ⦃ r => r.2 = a ∧ ∃ σc, (Fl4Spec.NonDet.when (x.scYieldFrom ≠ none) (do
        Fl4Spec.completeYieldTo (Z := Unit) (Fl4Spec.the x.scYieldFrom)
        let o ← Fl4Spec.getScObjRef (Z := Unit) Fl4Spec.SchedContext.scYieldFrom sc.bv
        Fl4Spec.NonDet.assert (o = none)) : Fl4Spec.SMonad Unit Unit) σ = ({((), σc)}, False) ∧
      SFrame σ σc ∧ (∃ x1, σc.kheap sc.bv = some (.schedContext x1 n) ∧ x1.scYieldFrom = none) ∧
      (∃ xc1, σc.kheap ct.bv = some (.tcb xc1) ∧ xc1.tcbYieldTo = none) ∧
      ∃ (V1 : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V1) H Cs Ac' Lst' D' r.1 r.2 σc ⦄ from ?_) ?_
  · by_cases h0 : L.mem s (scYieldFromA sc) = 0#u64
    · simp only [h0, decide_true, ↓reduceIte]
      have hxn : x.scYieldFrom = none := by rw [hyfw, h0, Notif.optRef_zero]
      refine (WP.spec_ok _).mpr ⟨rfl, σ, ?_, SFrame.refl σ, ⟨x, hk, hxn⟩, ⟨xc, hkc, hycn⟩, Z.vs, Ac, Lst, D, J⟩
      rw [nd_when_false_y (by rw [hxn]; simp)]; rfl
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hxf : x.scYieldFrom = some (L.mem s (scYieldFromA sc)).bv := by rw [hyfw, Notif.optRef_ne h0]
      obtain ⟨u, hu, hub, hum⟩ := B.yld.frm sc hsc x n hk _ hxf
      have hue := eq_of_bv hub
      rw [← hue] at hxf ⊢
      obtain ⟨xu, hku, hyu⟩ := B.yld.tcb u hu
      have hyu' : xu.tcbYieldTo = some sc.bv := by rw [hyu, hum, Notif.optRef_ne hsc0]
      have hcu : ct ≠ u := fun e => by rw [e, hum] at hyc; exact hsc0 hyc
      refine WP.spec_mono (WP.spec_and (scYieldCompletionArch s a hAT u)
        (B.completeYieldJDN hAT hmax htu hu)) ?_
      rintro ⟨s1, a1⟩ ⟨ha1, σc, hcy, V1, Ac1, Lst1, B1, F1⟩
      have J1 := J.ofNat B1 F1
      obtain ⟨hsf, ⟨x1, hk1, hyf1⟩, hyk⟩ := completeYieldTo_sframe hku hyu' hk hcy
      obtain ⟨xc1, hkc1, hyc1⟩ := hyk _ xc (bv_ne hcu) hkc
      refine ⟨ha1, σc, ?_, hsf, ⟨x1, hk1, hyf1⟩, ⟨xc1, hkc1, hyc1.trans hycn⟩, V1, Ac1, Lst1, D, J1⟩
      unfold Fl4Spec.NonDet.when
      rw [ite_eq_left (by rw [hxf]; simp), hxf]
      show (Fl4Spec.completeYieldTo u.bv >>= _) σ = _
      rw [nd_bind_one hcy, nd_bind_one (getScObjRef_eq hk1 _), hyf1]
      show (({x | (none : Option Fl4Spec.ObjRef) = none ∧ x = ((), σc)}, ¬ (none : Option Fl4Spec.ObjRef) = none) :
        Set (Unit × Fl4Spec.State Unit) × Prop) = _
      simp
  rintro ⟨s1, a1⟩ ⟨ha1, σc, hw1, hsf, ⟨x1, hk1, hyf1⟩, ⟨xc1, hkc1, hyc1⟩, V1, Ac1, Lst1, D1, J1⟩
  change a1 = a at ha1
  subst a1
  have B1 := J1.1.1
  -- the objects after the yielder's completion
  obtain ⟨x1', hk1', htc1', -⟩ := hsf.sc _ x n hk
  rw [hk1] at hk1'; cases hk1'
  have htc1 : x1.scTcb = some t.bv := htc1'.trans htc
  obtain ⟨xt1, hkt1, -, hxt1', -, -⟩ := hsf.tcb _ xt hkt
  have hxt1 : xt1.tcbSchedContext = some sc.bv := hxt1'.trans hxt
  obtain ⟨xc1', hkc1', hst1, -⟩ := hsf.tcb _ xc hkc
  rw [hkc1] at hkc1'; cases hkc1'
  have hrs1 : xc1.tcbState = .restart := hst1.trans hrs
  have hcur1 : σc.curThread = ct.bv := hsf.cur.trans hcur
  have hcs1 : Fl4Spec.schedulable ct.bv σc = true := hsf.schedulable hcs
  have hyc1' : L.mem s1 (yieldA ct) = 0#u64 := by
    obtain ⟨y1, hy1, e1⟩ := B1.yld.tcb ct hct
    rw [hkc1] at hy1; cases hy1
    exact optRef_eq_none (by rw [← e1]; exact hyc1)
  have hS1 := B1.xtop.fin.1.1.1
  have hR1 := B1.xtop.fin.1.1.2.2.1
  obtain ⟨Q1, R1, hc1, hs1⟩ := hS1.lists
  obtain ⟨hrun1, hrel1⟩ := B1.inv.yieldRes hk1 hkt1 hxt1
  have hne1 := B1.inv.ne _ _ _ hk1
  have hres : Fl4Spec.schedContextResume (Z := Unit) sc.bv σc = ({((), σc)}, False) :=
    resume_spec_noop hk1 htc1 hkt1 hne1 hrun1 hrel1
  refine WP.spec_bind (resume_noop (ar := arI) s1 a σc hR1 hS1 hmb hsc hsc0 ht (word24_of hS1 hsc hk1 htc1)
    (scA_of hS1 ht hkt1 hxt1) hk1 hrel1) ?_
  rintro r rfl
  step with sched.cur_thread.spec' as ⟨ct', hct'⟩
  have hct'' : ct' = ct := by
    rw [hct', hc1.cur]; exact eq_of_bv (hs1.curThread.symm.trans hcur1)
  clear hct'
  subst ct'
  refine WP.spec_bind (B1.scYieldSwitchesS3 hsc hk1 hyf1 ht htc1 hct hcur1 hyc1' hcs1) ?_
  rintro ⟨b1, s3⟩ ⟨σ3, hsw, hk3, Ac3, Lst3, D3, B3, F3⟩
  have J3 := J1.ofNat (V' := (Z.mv Z.G V1).vs) B3 F3
  have hsw' := hsw
  unfold yieldSwitch at hsw'
  have hpre : Fl4Spec.schedContextYieldTo (Z := Unit) sc.bv σ =
      (if (!b1) = true then Fl4Spec.returnConsumed (Z := Unit) sc.bv else pure []) σ3 := by
    unfold Fl4Spec.schedContextYieldTo
    rw [nd_bind_one (getScObjRef_eq hk _), nd_bind_one hw1, nd_bind_one hres, nd_bind_one hsw']
  cases b1
  swap
  · show (if true = true then _ else _) ⦃ _ ⦄
    rw [ite_eq_left rfl]
    exact (WP.spec_ok _).mpr ⟨rfl, [], σ3, by rw [hpre]; rfl, Or.inl ⟨rfl, J3.anyX arI⟩⟩
  -- the call returns at once: the consumed time
  show (if false = true then _ else _) ⦃ _ ⦄
  rw [ite_eq_right (fun h => Bool.false_ne_true h)]
  have hk3' : σ3.kheap = σc.kheap := hk3 rfl
  have hkc3 : σ3.kheap ct.bv = some (.tcb xc1) := by rw [hk3']; exact hkc1
  have hks3 : σ3.kheap sc.bv = some (.schedContext x1 n) := by rw [hk3']; exact hk1
  obtain ⟨c, v, hv⟩ := updConsumed_one hks3
  set σu := updSc σ3 sc.bv (Fl4Spec.scConsumedUpdate (fun _ => v) x1) n with hσu
  have hsct : ct.bv ≠ sc.bv := fun e => by rw [e, hks3] at hkc3; cases hkc3
  have hku : σu.kheap ct.bv = some (.tcb xc1) := by
    simp only [hσu, updSc, updK, Function.update_of_ne hsct]; exact hkc3
  have hrc : Fl4Spec.returnConsumed (Z := Unit) sc.bv σ3 = ({(Fl4Spec.wordsFromTime c, σu)}, False) := by
    unfold Fl4Spec.returnConsumed; rw [nd_bind_one hv]; rfl
  have hsetc : Fl4Spec.setConsumed (Z := Unit) sc.bv ct.bv σ3 =
      Fl4Spec.replyFromKernel (Z := Unit) ct.bv (0, Fl4Spec.wordsFromTime c) σu := by
    unfold Fl4Spec.setConsumed; rw [nd_bind_one hv]

  have hS3 := B3.xtop.fin.1.1.1
  have hSC : schedcontext.set_consumed st arI s3 a sc ct call ⦃ s4 => ∃ σ4,
      Fl4Spec.NonDet.when (call = true) (Fl4Spec.replyFromKernel (Z := Unit) ct.bv (0, Fl4Spec.wordsFromTime c)) σu =
        ({((), σ4)}, False) ∧ ∃ y, σ4.kheap ct.bv = some (.tcb y) ∧ y.tcbState = .restart ∧
      ∃ W, VmEptState (L := L) arI V X XL AR ((Z.mv Z.G V1).mv Z.G W)
        H Cs Ac3 Lst3 D3 s4 a σ4 ⦄ := by
    cases call
    · unfold schedcontext.set_consumed
      refine WP.spec_bind (B3.updConsumedN hAT hmax htu hsc hct) ?_
      rintro ⟨cv, s4⟩ ⟨σ4, c', he4, W, B4, F4⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hv] at he4
      have e : σu = σ4 :=
        (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst he4))).2
      subst σ4
      refine (WP.spec_ok _).2 ⟨σu, ?_, _, hku, hrs1, W, J3.ofNat B4 F4⟩
      unfold Fl4Spec.NonDet.when
      rw [ite_eq_right (by simp)]
      rfl
    · refine WP.spec_mono (B3.setConsumedJV hAT hmax htu hsc hct) ?_
      rintro s4 ⟨σ4, he4, -, hQ, hw4, B4⟩
      have F4 := NatFoot.ofW B3.xtop hw4 (fun _ h => Ipc.FinW.oobj hS3 h)
        (fun _ h => Ipc.FinW.nv hS3 h) (fun _ h => B3.finW_nh h) (natK_qky hQ)
      obtain ⟨v', w', he4'⟩ := Sched.setConsumed_shape hks3 hkc3
      have eσ4 := the_result he4' he4
      refine ⟨σ4, ?_, Endp.replyTcb xc1 w', by rw [eσ4]; simp [updK], hrs1,
        (Z.mv Z.G V1).vs, J3.ofNat (V' := (Z.mv Z.G V1).vs) B4 F4⟩
      unfold Fl4Spec.NonDet.when
      rw [ite_eq_left rfl, ← hsetc]
      exact he4
  refine WP.spec_bind hSC ?_
  rintro s4 ⟨σ4, hrf, y, hk4, hrs4, W, J4⟩
  refine WP.spec_bind (J4.1.1.runJ hct hk4 hrs4) ?_
  rintro s5 ⟨Lst5, B5, F5⟩
  let σ5 := stsAct (updK σ4 ct.bv (.tcb { y with tcbState := .running })) ct.bv
  have hk5 : σ5.kheap ct.bv = some (.tcb { y with tcbState := .running }) := by
    simp [σ5, stsAct_kheap, updK]
  have hne := B5.notRestart hct hk5 (by intro e; cases e)
  have J5 := J4.ofNat (V' := ((Z.mv Z.G V1).mv Z.G W).vs) B5 F5
  refine (WP.spec_ok _).mpr ⟨rfl, Fl4Spec.wordsFromTime c, σu,
    by rw [hpre]; exact hrc, Or.inr ⟨hne, σ5, ?_, B5.xtop.relTop, J5.anyX arI⟩⟩
  rw [specTail_of_restart hku hrs1, nd_bind_one hrf, Notif.setThreadState_eq .running hk4]
  exact Set.mem_singleton _

set_option maxHeartbeats 16000000 in
/-- YieldTo at the selected cap and its bound thread. A switch returns no
data. An at-once return carries its own eager reply completion. -/
theorem VmEptState.selectedSchedContextYieldS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hT : TimeAgree arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {ct cptr len buf lbl sc sb : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedContext sc sb) ex args exs)
    (l45 : lbl = fl4_abi.label.SchedContextYieldTo)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf ex
      ⦃ res => let m := specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.SchedContext sc sb) exs buffer
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don m s res ∨
        VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don m ct s res ⦄ := by
  rw [syscall.decode_invocation, q.current, bind_ok]
  cases fp
  case true =>
    simp only [↓reduceIte, WP.spec_ok]
    refine Or.inl (Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.anyX arI⟩)
    unfold specDecV
    rw [Fl4Spec.fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ (by simp [absCap, Fl4Spec.VirtRoute])]
    exact run_liftME_err rfl
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d, hd, -, hcanon⟩ := sc_canon lbl
    rw [scSpecDecV lbl.bv d sc sb args (Fl4Spec.toBl cptr.bv) sl exs buffer hcanon]
    have B := J.1.1
    have hs : AbsSlot Z.th sl := by
      obtain ⟨p, ep, hp⟩ := q.slot
      exact ⟨p, ep, Or.inl hp⟩
    obtain ⟨hsc, -, hback, -⟩ := B.selectedScBack hs q.capAt
    have hS := B.xtop.fin.1.1.1
    obtain ⟨Q, R', hc, hs⟩ := hS.lists
    obtain ⟨hcur, xc, hkc, hrunc⟩ := B.curRunnable hni q.current
    have hct' : ct = nodeW st s Z.c layout.node.CUR_THREAD := by
      have h := sched.cur_thread.spec' (L := L) s
      rw [q.current, WP.spec_ok, hc.cur] at h; exact h
    have hctT : ct ∈ Z.T := hct' ▸ hc.curT
    have hcs : Fl4Spec.schedulable ct.bv σ = true := by
      have h := ct_schedulable (B.curInv (by rw [hni.2]; simp)) B.act B.inv (hcur ▸ hkc) hrunc
      rw [hcur] at h; exact h
    obtain ⟨x, n, hk, hx⟩ := hs.scs sc hsc
    have hsc0 := B.c0 sc hsc
    have hg : Fl4Spec.genInvocationType d = .schedContextYieldTo := by
      rw [hd, l45]; unfold scLabelOf; simp
    have hdec : (Fl4Spec.decodeSchedContextInvocation (Z := Unit) d sc.bv (exs.map Prod.fst)).run σ =
        (Fl4Spec.decodeSchedContextYieldTo (Z := Unit) sc.bv).run σ := by
      unfold Fl4Spec.decodeSchedContextInvocation; rw [hg]
    have hill : ∀ (P : Prop) [Decidable P], P → ∀ f : Unit → Fl4Spec.SEMonad Unit Fl4Spec.SchedContextInvocation,
        (Fl4Spec.NonDetE.whenE P (Fl4Spec.NonDetE.throwError .illegalOperation) >>= f).run σ =
          ({(.error .illegalOperation, σ)}, False) := fun P _ h f => wE_pos h _ f σ
    have hxtw : x.scTcb = Notif.optRef (L.mem s (scW sc 24#u64)) := hx.tcb
    unfold schedcontext.decode
    step with P1.obj.Sc.tcb.spec as ⟨i, hi⟩
    rw [scTcbA_eq] at hi
    subst hi
    refine WP.spec_bind (scStallLocal B sc (fun h => (hback h).1)) ?_
    intro r hr
    subst hr
    show (sched.cur_thread st s >>= _) ⦃ _ ⦄
    rw [q.current, bind_tc_ok]
    have l44 : lbl ≠ fl4_abi.label.SchedContextConsumed := lbl_ne l45 (by simp)
    have l41 : lbl ≠ fl4_abi.label.SchedContextBind := lbl_ne l45 (by simp)
    have l43 : lbl ≠ fl4_abi.label.SchedContextUnbindObject := lbl_ne l45 (by simp)
    have l42 : lbl ≠ fl4_abi.label.SchedContextUnbind := lbl_ne l45 (by simp)
    rw [ite_eq_right l44, ite_eq_right l41, ite_eq_right l43, ite_eq_right l42, ite_eq_left l45]
    -- `decode_sched_context_yield_to`'s checks
    step with P1.obj.Sc.tcb.spec as ⟨i1, hi1⟩
    rw [scTcbA_eq] at hi1
    subst hi1
    step with obj.Tcb.is_null.spec as ⟨b, hb⟩
    subst hb
    by_cases h0 : L.mem s (scW sc 24#u64) = 0#u64
    · simp only [h0, decide_true, ↓reduceIte]
      refine illegal_ok s a _ (Or.inl (Or.inl ⟨_, rfl, rfl,
        ⟨.illegalOperation, run_liftME_err (run_liftME_err ?_), Or.inl trivial⟩, J.anyX arI⟩))
      rw [hdec]
      unfold Fl4Spec.decodeSchedContextYieldTo
      rw [lE_bind (getScObjRef_eq hk _), hxtw, h0, Notif.optRef_zero]
      exact hill _ rfl _
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ht, -, -⟩ := hback h0
    set t := L.mem s (scW sc 24#u64) with htdef
    have htc : x.scTcb = some t.bv := by rw [hxtw, Notif.optRef_ne h0]
    obtain ⟨xt, hkt, -, -, hxts, hpt⟩ := hs.tcb t ht
    have hpre : ∀ f : Option Fl4Spec.ObjRef → Fl4Spec.SEMonad Unit Fl4Spec.SchedContextInvocation,
        (Fl4Spec.NonDetE.liftE (Fl4Spec.getScObjRef (Z := Unit) Fl4Spec.SchedContext.scTcb sc.bv) >>= f).run σ =
          (f (some t.bv)).run σ := fun f => by rw [lE_bind (getScObjRef_eq hk _), htc]
    step as ⟨b1, hb1⟩
    by_cases hte : t = ct
    · have : b1 = true := hb1.2 hte
      simp only [this, ↓reduceIte]
      refine illegal_ok s a _ (Or.inl (Or.inl ⟨_, rfl, rfl,
        ⟨.illegalOperation, run_liftME_err (run_liftME_err ?_), Or.inl trivial⟩, J.anyX arI⟩))
      rw [hdec]
      unfold Fl4Spec.decodeSchedContextYieldTo
      rw [hpre, wE_neg (by simp), lE_bind (show Fl4Spec.NonDet.gets (fun s : Fl4Spec.State Unit => s.curThread) σ =
        ({(σ.curThread, σ)}, False) from rfl), hcur, ← hte]
      exact hill _ rfl _
    have : b1 = false := Bool.eq_false_iff.2 (fun h => hte (hb1.1 h))
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hne' : t.bv ≠ ct.bv := bv_ne hte
    obtain ⟨xm, hkm, hmc, -⟩ := B.mcp ct hctT
    rw [hkc] at hkm; cases hkm
    obtain ⟨xy, hky, hyc⟩ := B.yld.tcb ct hctT
    rw [hkc] at hky; cases hky
    have hpre2 : (Fl4Spec.decodeSchedContextYieldTo (Z := Unit) sc.bv).run σ =
        (Fl4Spec.NonDetE.whenE (xt.tcbPriority > xc.tcbMcpriority)
          (Fl4Spec.NonDetE.throwError .illegalOperation) >>= fun _ => do
          let ytPtr ← Fl4Spec.NonDetE.liftE <| Fl4Spec.threadGet (Z := Unit) Fl4Spec.Tcb.tcbYieldTo ct.bv
          Fl4Spec.NonDetE.whenE (ytPtr ≠ none) <| Fl4Spec.NonDetE.throwError .illegalOperation
          Fl4Spec.NonDetE.returnOk <| .invokeSchedContextYieldTo sc.bv).run σ := by
      unfold Fl4Spec.decodeSchedContextYieldTo
      rw [hpre, wE_neg (by simp), lE_bind (show Fl4Spec.NonDet.gets (fun s : Fl4Spec.State Unit => s.curThread) σ =
        ({(σ.curThread, σ)}, False) from rfl), hcur, wE_neg (by simpa using hne'),
        show Fl4Spec.the (some t.bv) = t.bv from rfl, lE_bind (threadGet_eq _ hkt), lE_bind (threadGet_eq _ hkc)]
    step with obj.Tcb.prio.spec as ⟨i2, hi2⟩
    step with Sched.obj.Tcb.mcp.spec' as ⟨i3, hi3⟩
    subst hi2 hi3
    by_cases hgt : L.mem s (prioA t) > L.mem s (mcpA ct)
    · simp only [hgt, ↓reduceIte]
      refine illegal_ok s a _ (Or.inl (Or.inl ⟨_, rfl, rfl,
        ⟨.illegalOperation, run_liftME_err (run_liftME_err ?_), Or.inl trivial⟩, J.anyX arI⟩))
      rw [hdec, hpre2]
      exact hill _ ((w8_gt_iff hpt hmc).1 hgt) _
    simp only [hgt, ↓reduceIte]
    have hpre3 := hpre2
    rw [wE_neg (fun h => hgt ((w8_gt_iff hpt hmc).2 h)), lE_bind (threadGet_eq _ hkc)] at hpre3
    step with obj.Tcb.yield_to.spec as ⟨i4, hi4⟩
    subst hi4
    by_cases hy0 : L.mem s (yieldA ct) = 0#u64
    swap
    · have : (L.mem s (yieldA ct) != 0#u64) = true := by simp [hy0]
      simp only [this, ↓reduceIte]
      refine illegal_ok s a _ (Or.inl (Or.inl ⟨_, rfl, rfl,
        ⟨.illegalOperation, run_liftME_err (run_liftME_err ?_), Or.inl trivial⟩, J.anyX arI⟩))
      rw [hdec, hpre3]
      exact hill _ (by rw [hyc, Notif.optRef_ne hy0]; simp) _
    have : (L.mem s (yieldA ct) != 0#u64) = false := by simp [hy0]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hyn : xc.tcbYieldTo = none := by rw [hyc, hy0, Notif.optRef_zero]
    rw [wE_neg (by simp [hyn])] at hpre3
    have hrun : (Fl4Spec.decodeSchedContextInvocation (Z := Unit) d sc.bv (exs.map Prod.fst)).run σ =
        ({(.ok (.invokeSchedContextYieldTo sc.bv), σ)}, False) := by
      rw [hdec, hpre3]; rfl
    obtain ⟨s1, σ1, Lst1, x1, hcur0, hkx1, hs1, he0, J1, eσ1, _, _, _⟩ := J.restartK hni
    have hcW := P1.eq_of_bv (hcur.symm.trans hcur0)
    rw [← hcW, hkc] at hkx1
    cases hkx1
    rw [← hcW] at hs1 eσ1
    rw [hs1]; simp only [bind_ok]
    have hpcs : sc.bv ≠ ct.bv := fun e => by rw [e, hkc] at hk; cases hk
    have hf := stsAct_fields (Notif.updK σ ct.bv (.tcb { xc with tcbState := .restart })) ct.bv
    have hk1 : σ1.kheap sc.bv = some (.schedContext x n) := by
      rw [eσ1, hf.1]; simp [updK, hpcs, hk]
    have hkc1 : σ1.kheap ct.bv = some (.tcb { xc with tcbState := .restart }) := by
      rw [eσ1, hf.1]; simp [updK]
    have hcur1 : σ1.curThread = ct.bv := by
      rw [eσ1, hf.2.1]
      exact hcur
    have hcs1 : Fl4Spec.schedulable ct.bv σ1 = true := by
      obtain ⟨xq, scp, yq, nq, hq1, hq2, -, hq4, hq5, hq6⟩ := schedulable_inv hcs
      rw [hkc] at hq1; cases hq1
      have hscp : scp ≠ ct.bv := fun e => by rw [e, hkc] at hq4; cases hq4
      refine schedulable_of (y := yq) (n := nq) hkc1 hq2 rfl ?_ hq5 ?_
      · rw [eσ1, hf.1]; simp [updK, hscp, hq4]
      · rw [eσ1, hf.2.2.2]; exact hq6
    refine WP.spec_bind (J1.scYieldToS3 hAT (hT.mb a) hmax htu hsc ht hk1 htc hctT hcur1 hkc1 rfl hyn hcs1 call) ?_
    rintro ⟨s3, a2⟩ ⟨-, data, σy, hyt, hcase⟩
    show (ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s3, a2)) ⦃ _ ⦄
    rw [WP.spec_ok]
    have hp : ((.ok data, σy) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.fl4PerformInvocationVF (Z := Unit) on rc blk call don
          (.base (.invokeSchedContext (.invokeSchedContextYieldTo sc.bv)))).run σ1).1 := by
      change ((.ok data, σy) : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
        ((Fl4Spec.NonDetE.liftE (Fl4Spec.schedContextYieldTo (Z := Unit) sc.bv)).run σ1).1
      exact mem_liftE (x := (data, σy)) (by rw [hyt]; exact Set.mem_singleton _)
    rcases hcase with ⟨rfl, hJ⟩ | ⟨hne, σ2, htail, hRel, hJ⟩
    · exact Or.inl (Or.inr ⟨.base (.invokeSchedContext (.invokeSchedContextYieldTo sc.bv)),
        (DecOut.of_eq hrun).liftME.liftME, σ1, he0, (.ok [], σy), hp, Or.inl ⟨rfl, rfl, hJ⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl, hne, .base (.invokeSchedContext (.invokeSchedContextYieldTo sc.bv)),
        (DecOut.of_eq hrun).liftME.liftME, σ1, he0, data, σy, hp, ((), σ2), htail, hRel, hJ⟩)


/-- Dispatch every SchedContext label from the same actual selected cap
and first-phase bit. The eager outcomes carry their matched reply state. -/
theorem VmEptState.selectedSchedContextS3
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hK : ARKeep arI AR) (hT : TimeAgree arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {ct cptr len buf lbl sc sb : U64} {sl : Fl4Spec.CslotPtr}
    {ex : Array obj.Slot 3#usize} {args : List Fl4Spec.Data}
    {exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)}
    (q : VSelectedDecode st Z s σ ct cptr len buf sl (.SchedContext sc sb) ex args exs)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.SchedContext sc sb) blk call don fp buf ex
      ⦃ res => let m := specDecV fp lbl.bv args (Fl4Spec.toBl cptr.bv) sl (.SchedContext sc sb) exs buffer
        VDispPostVEX (L := L) arI AR MR on rc σ blk call don m s res ∨
        VDispReplyVEX (L := L) arI (AR := AR) on rc σ blk call don m ct s res ⦄ := by
  by_cases hf : fp = true
  · exact WP.spec_mono (J.selectedSchedContextUnbindS3 (MR := MR) hni q buffer on rc blk call don fp
      (Or.inl hf)) fun _ h => Or.inl h
  by_cases h42 : lbl = fl4_abi.label.SchedContextUnbind
  · exact WP.spec_mono (J.selectedSchedContextUnbindS3 (MR := MR) hni q buffer on rc blk call don fp
      (Or.inr (Or.inl h42))) fun _ h => Or.inl h
  by_cases hl : lbl = fl4_abi.label.SchedContextBind ∨ lbl = fl4_abi.label.SchedContextUnbindObject
  · exact WP.spec_mono (J.selectedSchedContextBindLikeS3 (MR := MR) hni hAT hK hT hmax htu q hl
      buffer on rc blk call don fp) fun _ h => Or.inl h
  by_cases h44 : lbl = fl4_abi.label.SchedContextConsumed
  · exact WP.spec_mono (J.selectedSchedContextConsumedS3 hni hAT hmax htu q h44 buffer on rc blk call don fp)
      fun _ h => Or.inr h
  by_cases h45 : lbl = fl4_abi.label.SchedContextYieldTo
  · exact J.selectedSchedContextYieldS3 (MR := MR) hni hAT hT hmax htu q h45 buffer on rc blk call don fp
  have h41' : lbl.val ≠ 41 := fun e => hl (Or.inl (UScalar.eq_of_val_eq (by simp [e])))
  have h42' : lbl.val ≠ 42 := fun e => h42 (UScalar.eq_of_val_eq (by simp [e]))
  have h43' : lbl.val ≠ 43 := fun e => hl (Or.inr (UScalar.eq_of_val_eq (by simp [e])))
  have h44' : lbl.val ≠ 44 := fun e => h44 (UScalar.eq_of_val_eq (by simp [e]))
  have h45' : lbl.val ≠ 45 := fun e => h45 (UScalar.eq_of_val_eq (by simp [e]))
  have he : scLabelOf lbl = .invalidInvocation := by
    simp [scLabelOf, h41', h42', h43', h44', h45']
  exact WP.spec_mono (J.selectedSchedContextUnbindS3 (MR := MR) hni q buffer on rc blk call don fp
    (Or.inr (Or.inr he))) fun _ h => Or.inl h

end
end
end Fl4Proofs.P3
