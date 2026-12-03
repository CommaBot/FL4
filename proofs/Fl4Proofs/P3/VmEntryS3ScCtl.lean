/-
SchedControl ConfigureFlags at a VM dispatch state. [S] The actually selected
SchedControl cap names the executing core. The concrete extra-cap read supplies
the SC and any bound TCB. Locality of that TCB follows from SchedCore.aff and
no affinity write is reached.
[P] The existing architecture-totality, AR preservation and time agreement
predicates at the reached decoder.
-/
import Fl4Proofs.P3.VmDispX
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.ScRestJ
import Fl4Proofs.P3.XTopJointKEntryU30
import Fl4Proofs.P3.FrontEndLabel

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

private theorem JAtZB.scCtlExtra {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {x p sb : U64} (hx : IsSlot Z.th x)
    (hc : capAt (L.mem s) x = ok (.SchedContext p sb)) :
    sb.val < 64 ∧
      (p ∈ Z.C ∧ p ≠ 0#u64 ∧
        ∃ y, σ.kheap p.bv = some (.schedContext y (sb.val - Fl4Spec.minSchedContextBits)) ∧
          ∀ t : U64, y.scTcb = some t.bv →
            t ∈ Z.T ∧ ∃ xt, σ.kheap t.bv = some (.tcb xt) ∧ xt.tcbSchedContext = some p.bv) ∧
      p.bv ≠ σ.idleSc := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hO := hJ.cobj _ hx
  rw [capV_of_capAt hc] at hO
  obtain ⟨hH, hpi0⟩ := hO
  have hpi := J.xtop.fin.1.1.1.ne_idleSc hpi0
  have hpC : p ∈ Z.C := J.hscC p _ hH
  have hp0 : p ≠ 0#u64 := J.c0 p hpC
  obtain ⟨Q, R, hc', hs⟩ := J.xtop.fin.1.1.1.lists
  obtain ⟨y, n, hk, -⟩ := hs.scs p hpC
  have hH' := (hJ.sc p y n hp0 hk).2
  rw [hH] at hH'
  have hn : sb.val = n + Fl4Spec.minSchedContextBits := HKind.sc.inj (Option.some.inj hH')
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := by
    have := J.kern.heap.fits p _ hH
    simpa only [P1.HKind.bits] using this
  have hp1 : 1 ≤ p.val := by
    rcases Nat.eq_zero_or_pos p.val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hp0
    · exact h
  have hsb : sb.val < 64 := by
    by_contra hge
    have : 2 ^ 64 ≤ 2 ^ sb.val := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpS : p ∈ P1.Heap.scs H := ⟨_, hH⟩
  refine ⟨hsb, ⟨hpC, hp0, y, by rw [hn, Nat.add_sub_cancel]; exact hk, fun t ht => ?_⟩, hpi⟩
  obtain ⟨u, huT, hu, xt, hkt, hxt⟩ :=
    scBack_of J.xtop.fin.1.1.1 J.blk.2.2.1 J.tcbs_eq.1.symm hpC hpS hp0 hk ht
  have e := P1.eq_of_bv hu
  subst e
  exact ⟨huT, xt, hkt, hxt⟩

private theorem JAtZB.stepP1_of_foot {s s' : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {Ac' : Set U64}
    (hb : P1.BlkOK st (P1.Heap.tcbs H) Cs (P1.Heap.omega H) H (P1.Heap.frame H) (P1.Heap.replies H)
      (P1.Heap.scs H) (P1.Heap.ntfns H) (P1.Heap.scBits H) Ac' s')
    (hf : P1.Foot st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) ∅ s s') :
    ScStepP1 (L := L) Z H Cs s s' := by
  have hw : P1.WritesIn st s s' (P1.KW st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H)
      (P1.EH H) s) := P1.WritesIn.mono hf fun _ h => P1.KW.mono h (Set.empty_subset _)
  exact ⟨Ac', J.kw_dbg hw, J.kw_dbgKeep hw, hb⟩

private theorem JAtZB.curFacts {s : S} {a : A} {σ : Fl4Spec.State Unit}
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
theorem JAtZB.scCtlStepP1 (hA : P0.ArchTotal arI) {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) {lbl length cpu : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (hcpu : cpu = Z.c)
    {excaps : List Fl4Spec.Cap} (hex : ExtraRel Z.th (L.mem s) (exAt extra 0) excaps) :
    syscall.decode_invocation st arI s ar lbl length slot (.SchedControl cpu) blk call don fp buf extra
      ⦃ r => ScStepP1 (L := L) Z H Cs s r.2.1 ⦄ := by
  obtain ⟨hcw, hctT, hrun, hact⟩ := J.curFacts hni hct
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R, hcq, hs⟩ := hS.lists
  have hcC : cpu ∈ Cs := by rw [hcpu, ← hcq.cur]; exact J.kern.cpuCs
  have hx : ∀ sl, Aeneas.Std.Array.index_usize extra 0#usize = ok sl → sl ≠ 0#u64 →
      obj.Slot.cap st sl s ⦃ c => ∀ ptr sz, c = .SchedContext ptr sz →
        ptr ∈ P1.Heap.scs H ∧ ptr ≠ 0#u64 ∧ sz.val = P1.Heap.scBits H ptr ∧
        (L.mem s (P1.scTcbA ptr) ≠ 0#u64 → L.mem s (P1.affA (L.mem s (P1.scTcbA ptr))) = cpu) ⦄ := by
    intro sl hsl h0
    obtain rfl : exAt extra 0 = sl := eq_of_ok_eq ((exAt_idx0 extra).symm.trans hsl)
    rcases hex with ⟨e, -⟩ | ⟨-, hxs, c, a, rest, hcx, -, -, -⟩
    · exact absurd e h0
    rw [slot_cap_eq, hcx, WP.spec_ok]
    rintro ptr sz rfl
    obtain ⟨hpC, hp0, z, hk, hbnd⟩ := (J.scCtlExtra hxs hcx).2.1
    obtain ⟨z', n', hk', hz⟩ := hs.scs ptr hpC
    rw [hk] at hk'; cases hk'
    have hback : ∀ t : U64, t = L.mem s (P1.scTcbA ptr) → t ≠ 0#u64 → t ∈ Z.T := by
      rintro t rfl hne
      exact (hbnd _ (by rw [hz.tcb, ← scTcbA_eq, Notif.optRef_ne hne])).1
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have hO := hJ.cobj _ hxs
    rw [capV_of_capAt hcx] at hO
    refine ⟨⟨_, hO.1⟩, J.c0 ptr hpC, (P1.Heap.scBits_eq hO.1).symm, fun h0' => ?_⟩
    rw [hcq.aff _ (hback _ rfl h0'), hcpu]
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec' as ⟨ct', _⟩
  try dsimp only
  split
  · exact (WP.spec_ok _).2 ⟨Ac, rfl, P1.DbgKeep.refl _, J.blk⟩
  · refine WP.spec_mono (P1.schedcontext.decode_sched_control.footK hA J.blk hcC hrun hact hx) fun r hr => ?_
    obtain ⟨r1, s', a'⟩ := r
    obtain ⟨⟨Ac', hb⟩, hf⟩ := hr
    exact J.stepP1_of_foot hb hf


set_option maxHeartbeats 8000000 in
private theorem sched_controlVmStep {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D V X : Set U64} {XL : U64 → Nat} (s : S) (a : A) (σ : Fl4Spec.State Unit)
    [VxE Z] (J0 : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (htm : TimeAgree arI)
    (lbl : U64) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = .schedControlConfigureFlags ↔
      lbl = fl4_abi.label.SchedControlConfigureFlags)
    (cpu length buf ct : U64) (hcpu : cpu = Z.c) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraRel Z.th (L.mem s) x0 (excaps.map Prod.fst))
    (hsb : x0 ≠ 0#u64 → ∀ p sb, capAt (L.mem s) x0 = ok (.SchedContext p sb) → sb.val < 64)
    (hsc : x0 ≠ 0#u64 → ∀ p sb, capAt (L.mem s) x0 = ok (.SchedContext p sb) → p ∈ Z.C ∧ p ≠ 0#u64 ∧
      ∃ x, σ.kheap p.bv = some (.schedContext x (sb.val - Fl4Spec.minSchedContextBits)) ∧
        ∀ t : U64, x.scTcb = some t.bv →
          t ∈ Z.T ∧ ∃ xt, σ.kheap t.bv = some (.tcb xt) ∧ xt.tcbSchedContext = some p.bv)
    (hpi : x0 ≠ 0#u64 → ∀ p sb, capAt (L.mem s) x0 = ok (.SchedContext p sb) → p.bv ≠ σ.idleSc)
    (slot : U64) (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (buffer : Option Fl4Spec.ObjRef)
    (hArch : syscall.decode_invocation st arI s a lbl length slot (.SchedControl cpu) blk call don fp buf extra
      ⦃ r => ∀ c, AR a c → AR r.2.2 c ⦄)
    (hRest : syscall.decode_invocation st arI s a lbl length slot (.SchedControl cpu) blk call don fp buf extra
      ⦃ r => ScStepP1 (L := L) Z H Cs s r.2.1 ⦄)
    {MR : A → Fl4Spec.MachineState → Prop} (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a lbl length slot (.SchedControl cpu) blk call don fp buf extra
      ⦃ r => VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp slbl (args.map UScalar.bv) ci sl (.SchedControl cpu) excaps buffer) s r ⦄ := by
  have J := J0.1.1
  have hres := hni.2
  have hX := J.xtop
  have hS := hX.fin.1.1.1
  have hR := hX.fin.1.1.2.2.1
  obtain ⟨hcur, xc, hkc, hrun⟩ := J.curRunnable hni hct
  have hC := J.curInv (by rw [hres]; simp)
  have key : syscall.decode_invocation st arI s a lbl length slot (.SchedControl cpu) blk call don fp buf extra
      ⦃ res => (fp = true ∧ res = (.Err (.Sys (.InvalidCapability 0#u64)), s, a)) ∨
        (fp = false ∧ Sched.CPost σ (Fl4Spec.decodeSchedControlInvocationFlags (Z := Unit) slbl (args.map UScalar.bv)
          (excaps.map Prod.fst)) s a
        (fun inv res => ∃ σ1 σ', Fl4Spec.setThreadState (Z := Unit) ct.bv .restart σ = ({((), σ1)}, False) ∧
          Fl4Spec.invokeSchedControlConfigureFlags (Z := Unit) inv σ1 = ({((), σ')}, False) ∧
          res.1 = .Ok () ∧ SchedRel st Z.N Z.T Z.C Z.c res.2.1 σ' ∧ NtfnStateRel Z.N Z.T (L.mem res.2.1) σ' ∧
          NSC Z.N Z.C σ' ∧ Inv σ' ∧ P1.WritesIn st s res.2.1 (KFoot st Z.T Z.N Z.C Z.c s σ) ∧
          (σ1.schedulerAction = .resumeCurThread → IdleOK σ1 →
            (x0 ≠ 0#u64 → ∀ p sb, capAt (L.mem s) x0 = ok (.SchedContext p sb) → p.bv ≠ σ.idleSc) → ActIdle σ')) res) ⦄ := by
    unfold syscall.decode_invocation
    rw [hct]; simp only [bind_ok]
    cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact WP.spec_mono (decode_configure_refinesA htm Z.th s a σ hS hR J.nsc J.inv hC J.off lbl slbl hlbl cpu
        length buf ct hcpu hct args hlen hargs extra x0 hx0 _ hex hsb hsc hkc hrun) fun r h => Or.inr ⟨by trivial, h⟩
    · simp only [↓reduceIte, WP.spec_ok]
      exact Or.inl ⟨by trivial, by trivial⟩
  refine WP.spec_mono (WP.spec_and hArch (WP.spec_and key hRest)) ?_
  rintro ⟨r0, s', a'⟩ ⟨hA, hq, hRst⟩
  rcases hq with ⟨rfl, he⟩ | ⟨rfl, hq⟩
  · cases he
    refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J0.anyX arI⟩
    change (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
      (Fl4Spec.NonDetE.throwError (Fl4Spec.SyscallError.invalidCapability 0))).run σ = _
    exact run_liftME_err (run_throwError _ σ)
  rcases hq with ⟨e, e', he, hrun', herr⟩ | ⟨inv, hdec, σ1, σ', he1, he2, hr1, hS', hR', hN', hI', hw, hAc⟩
  · cases he
    exact Or.inl ⟨_, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err hrun'), herr⟩,
      J0.anyX arI⟩
  have hm1 : ((), σ1) ∈ (Fl4Spec.setThreadState (Z := Unit) ct.bv .restart σ).1 := by rw [he1]; exact Set.mem_singleton _
  have hm2 : ((), σ') ∈ (Fl4Spec.invokeSchedControlConfigureFlags (Z := Unit) inv σ1).1 := by
    rw [he2]; exact Set.mem_singleton _
  have hK : ScTKw (fun p => p = ct.bv) σ σ' :=
    (tk_setThreadState hkc (ipcFree_of_runnable hrun) ipcFree_restart _ hm1).trans
      ((nkt_invokeSchedControlConfigureFlags inv σ1 ((), σ') hm2).mono fun _ h => h.elim)
  have hX' : XTopAt (L := L) AR Z s' a' σ' :=
    xtop_sc_step hX J.ip J.nk (WritesIn.tfoot_of_kfoot hw) hK hS' hR' fun h => hA _ h
  have hSOK : SOK (true, true) σ σ' :=
    (pres_setThreadState (f := (true, true)) _ _ σ _ hm1).trans
      (pres_invokeSchedControlConfigureFlags (true, true) _ σ1 _ hm2)
  obtain ⟨-, hY', hM', ⟨Lst', hCR', hRF'⟩, hRP', -⟩ :=
    ScAll.of_k hS J.rp J.yld J.mcp J.call J.rfree ⟨⟨hS', hR', hN', hI'⟩, hw, hSOK⟩
  obtain ⟨Ac', hDbg, hKd, hBlk'⟩ := hRst
  obtain ⟨a0, rest, hex', q, sz, rfl, b, per, k, badge, flag, rfl⟩ :=
    (rdp_decodeCfgHead slbl (args.map UScalar.bv) (excaps.map Prod.fst) σ _ (by rw [hdec]; exact Set.mem_singleton _)).2
      _ rfl
  have hB' : BlockedScActive σ' := bsa_configure J.bsa (hcur ▸ hkc) hrun (hcur ▸ hm1) hm2
  -- the configured SC is the extra cap's
  obtain ⟨p, sb, hx0n, hcap, hpq⟩ : ∃ p sb, x0 ≠ 0#u64 ∧ capAt (L.mem s) x0 = ok (.SchedContext p sb) ∧ p.bv = q := by
    rcases hex with ⟨-, he⟩ | ⟨hx0n, -, c, a1, rest', hc, hCR, -, he⟩
    · rw [he] at hex'; cases hex'
    rw [he] at hex'
    injection hex' with ha
    have hCa := hCR.abs
    rw [ha] at hCa
    cases c <;> simp only [absCap, reduceCtorEq, Fl4Spec.Cap.schedContextCap.injEq] at hCa
    exact ⟨_, _, hx0n, hc, hCa.1.symm⟩
  -- the mid-entry facts: the restart keeps them; Configure of another SC is `MidKn`
  have hcs : Fl4Spec.schedulable σ.curThread σ = true := ct_schedulable hC J.act J.inv (hcur ▸ hkc) hrun
  obtain ⟨hres1, hC1, hO1, hA1, hI1⟩ := restart_mid hcur hkc (hcur ▸ hcs) hres hC J.off J.act J.inv
  have hσ1 := the_result (Fl4Proofs.P3.Notif.setThreadState_eq .restart hkc) he1
  rw [← hσ1] at hres1 hC1 hO1 hA1 hI1
  have hAI' : ActIdle σ' := hAc hres1 hA1.2 hpi
  have hctT : ct ∈ Z.T := J.thT ct (J.kern.curT ▸ by rw [show L.curW s = ct from P1.eq_of_bv (by rw [← J.kern.cur, hcur])])
  have hf1 := stsAct_fields (Fl4Proofs.P3.Notif.updK σ ct.bv (.tcb { xc with tcbState := .restart })) ct.bv
  have hct1 : σ1.curThread = ct.bv := by rw [hσ1, hf1.2.1]; exact hcur
  have hcs1 : σ1.curSc = σ.curSc := by rw [hσ1, hf1.2.2.1]; rfl
  have hid1 : σ1.idleThread = σ.idleThread := by
    rw [hσ1]; unfold Fl4Proofs.P3.Notif.stsAct; split_ifs <;> rfl
  obtain ⟨hC', hOw', hO'⟩ : MidA Z.T σ' := by
    obtain ⟨hpC, -, x, hkx, hbnd⟩ := hsc hx0n p sb hcap
    have hpc : p.bv ≠ ct.bv := fun e => by rw [e, hkc] at hkx; cases hkx
    have hkx1 : σ1.kheap p.bv = some (.schedContext x (sb.val - Fl4Spec.minSchedContextBits)) := by
      rw [hσ1, (stsAct_fields _ _).1]; simp [Fl4Proofs.P3.Notif.updK, hpc, hkx]
    obtain ⟨xt, hkt, hxs, -⟩ := hC.tcb
    by_cases hq : q = σ.curSc
    · -- the current SC, bound to the current thread: `commit_time`, a reschedule
      obtain ⟨y1, n1, hy1, hy1t⟩ := J.inv.back _ xt σ.curSc hkt hxs
      rw [← hq, ← hpq, hkx] at hy1; cases hy1
      have hci : σ1.curThread ≠ σ1.idleThread := by
        rw [hct1, hid1, ← hcur]; intro e
        obtain ⟨xi, hki, -, hti, -⟩ := J.act.2
        rw [← e, hkt] at hki; cases hki
        rw [hcur, hkc] at hkt; cases hkt; rw [hti] at hrun; cases hrun
      obtain ⟨kW, h0, hcn⟩ := mkw_configureCur (b := b) (per := per) (mr := k + Fl4Spec.MIN_REFILLS) (badge := badge)
        (flag := flag) (hpq ▸ hkx1) (by rw [hcs1]; exact hq) (by rw [hy1t, hct1, hcur]) hci
        (by simp [Fl4Spec.activeSc, Fl4Spec.MIN_REFILLS]) _ hm2
      exact kW.midA h0 hcn hC1 hI1 ⟨ct, hctT, hct1.symm⟩
    have ht : ∀ t, x.scTcb = some t → t ≠ σ1.idleThread ∧ t ≠ σ1.curThread := by
      intro t ht
      obtain ⟨-, xt', hkt', hxt'⟩ := hbnd ⟨t⟩ ht
      have hkt2 : σ.kheap t = some (.tcb xt') := hkt'
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [hid1] at e
        obtain ⟨xi, hki, hsi, -⟩ := J.act.2
        rw [e, hki] at hkt2; cases hkt2; rw [hsi] at hxt'
        exact hpi hx0n p sb hcap (Option.some.inj hxt').symm
      · rw [hct1, ← hcur] at e
        rw [e, hkt] at hkt2; cases hkt2; rw [hxs] at hxt'
        exact hq (by rw [← hpq]; exact (Option.some.inj hxt').symm)
    have hK1 := mkn_configure (b := b) (per := per) (mr := k + Fl4Spec.MIN_REFILLS) (badge := badge) (flag := flag)
      (hpq ▸ hkx1) (by rw [hcs1]; exact hq) ht (by simp [Fl4Spec.activeSc, Fl4Spec.MIN_REFILLS])
      _ hm2
    exact hK1.mid3 hC1 hO1 hI1 ⟨ct, hctT, hct1.symm⟩
  have hF : FK σ σ' := ((fk_setThreadState _ _).of_eq he1).trans ((fk_invokeSchedControlConfigureFlags _).of_eq he2)
  have hwT := WritesIn.tfoot_of_kfoot hw
  -- the dead set: Configure cuts links only
  have hL : LK (fun _ => False) σ σ' := (lkm_setThreadState _ _ σ _ hm1).trans (lkm_configure _ σ1 _ hm2)
  have hP : ∀ p x, p = ct.bv → σ.kheap p = some (.tcb x) → Fl4Spec.runnable x.tcbState = true := by
    rintro p x rfl hk; rw [hkc] at hk; cases hk; exact hrun
  have hDead : ∀ q ∈ D, DeadP (L := L) H s' q := fun q hq =>
    J.deadP_sc_step hX' hwT hK hP hL hF hAI'.1 hY' ((hSOK.ykeep rfl).dk q.bv) (fun h => h) (J.jcov.dead q hq)
  have hCR'' : CurRun σ' := curRun_sc_step hkc hcur he1 (NKT.of_eq (nkt_invokeSchedControlConfigureFlags _) he2)
  have J' := J.sc_frame hwT hK hX' hCR' hRF' hY' hM' (J.sc_buf hwT hK) hRP' (J.sc_apart hwT hK)
    (J.sc_jpl hwT hK (J.idleW_keep hX'.fin.1.1.1 hF.2.1 hF.2.2).2) (J.sc_jcov hwT hDead (fun q hq hn => absurd hq hn) (J.idleW_keep hX'.fin.1.1.1 hF.2.1 hF.2.2) hKd subset_rfl) (J.sc_kern hwT hK hF hX' hDbg fun _ h => h)
    (J.sc_utc hwT hK hDbg) hN' hI' hC' (Or.inl (hC'.elim hOw' (curOwn_of_curInv hX'.fin.1.1.1 hI'))) hO' hAI' hB' (Or.inr (Or.inl hCR'')) hBlk'
    hKd (J.idleW_keep hX'.fin.1.1.1 hF.2.1 hF.2.2).1 J.zD
  have k1 := NKT.of_eq (nkt_invokeSchedControlConfigureFlags _) he2
  have hctHeap : σ1.kheap ct.bv = some (.tcb { xc with tcbState := .restart }) := by
    rw [hσ1, stsAct_kheap]
    simp [updK]
  have hNatK : NatK σ σ' := natK_tkw hK (by
    rintro p rfl y hy hvm
    obtain ⟨y', hk', _, hState⟩ := k1.tcb hctHeap
    rw [hk'] at hy
    cases hy
    rcases hState with he | ⟨hfalse, -⟩
    · rw [he] at hvm
      cases hvm
    · exact hfalse)
  have F : NatFoot (L := L) Z s σ s' σ' :=
    NatFoot.ofT J.xtop hwT (fun _ h => J.tfoot_nh h) hNatK
  have JV := J0.ofNat (V' := Z.vs) J' F
  refine Or.inr ⟨.base (.invokeSchedControl _), DecOut.of_eq (run_liftME_ok (run_liftME_ok hdec)),
    σ1, by rw [hcur]; exact he1, (.ok [], σ'), ?_, Or.inl ⟨hr1, rfl, JV.anyX arI⟩⟩
  change (Except.ok [], σ') ∈ ((do
    Fl4Spec.NonDetE.liftE (ε := Unit) (Fl4Spec.invokeSchedControlConfigureFlags (Z := Unit)
      (.invokeSchedControlConfigureFlags q b per (k + Fl4Spec.MIN_REFILLS) badge flag))
    Fl4Spec.NonDetE.returnOk ([] : List Fl4Spec.Data)).run σ1).1
  refine mem_bindE_ok (a := ()) (s' := σ') ?_ ?_
  · rw [run_liftE' he2]; exact Set.mem_singleton _
  · rw [run_returnOk]; exact Set.mem_singleton _


/-- ConfigureFlags on the selected SchedControl route. Its first-phase
rejection and other decoder errors keep the VM state. [S] The reached cap's
core is the local core for the native Configure proof. -/
theorem VmEptState.schedControlDecode
    {MR : A → Fl4Spec.MachineState → Prop}
    [VxE Z] (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) (hAT : P0.ArchTotal arI) (hAK : ARKeep arI AR) (hT : TimeAgree arI)
    (lbl cpu len slot buf ct : U64) (hcpu : cpu = Z.c)
    (hct : sched.cur_thread st s = ok ct)
    (args : List Fl4Spec.Data) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) v, (args.map fun d => (⟨d⟩ : U64))[i.val]? = some v →
      msg.syscall_arg st s ct buf i = ok v)
    (ex : Array obj.Slot 3#usize)
    (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (he : ExtraRel Z.th (L.mem s) (exAt ex 0) (exs.map Prod.fst))
    (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr) (buffer : Option Fl4Spec.ObjRef)
    (on rc : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) :
    syscall.decode_invocation st arI s a lbl len slot (.SchedControl cpu) blk call don fp buf ex ⦃ r =>
      VDispPostVEX (L := L) arI AR MR on rc σ blk call don
        (specDecV fp lbl.bv args ci sl (.SchedControl cpu) exs buffer) s r ⦄ := by
  have B := J.1.1
  have hSlot : exAt ex 0 ≠ 0#u64 → IsSlot Z.th (exAt ex 0) := by
    intro h
    rcases he with ⟨e, -⟩ | ⟨-, hx, -⟩
    · exact (h e).elim
    · exact hx
  have hRest := B.scCtlStepP1 hAT hni hct (lbl := lbl) (length := len) (blk := blk)
    (call := call) (don := don) (fp := fp) (buf := buf) (slot := slot) hcpu he
  rw [← zv_map_mk args]
  exact sched_controlVmStep s a σ J hni hT lbl lbl.bv (schedControl_label lbl) cpu len buf ct hcpu hct
    (args.map fun d => (⟨d⟩ : U64)) (by simpa using hlen) hargs ex (exAt ex 0) (exAt_idx0 ex) exs he
    (fun hn _ _ hc => (B.scCtlExtra (hSlot hn) hc).1)
    (fun hn _ _ hc => (B.scCtlExtra (hSlot hn) hc).2.1)
    (fun hn _ _ hc => (B.scCtlExtra (hSlot hn) hc).2.2)
    slot blk call don fp ci sl buffer (decode_sched_control_keepAR L.total hAT hAK) hRest on rc

end
end
end Fl4Proofs.P3
