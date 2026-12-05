/-
P3 (aarch64, A64-P3 Stage 3, Lift 3c): **TCB Resume of a stopped thread at the record**.

* **`JStage3A.of_stepStkA`**: `of_stepFinA` for a body that also shrinks the reply stacks (`stack'`).
* `JStage3A.restartStopped_stepA`: `sched.restart` of a stopped thread (`cancel_ipc`, `Restart`, the sporadic
  unblock, `schedcontext::resume`, `possible_switch_to`) keeps the record and refines `fl4TcbRestart`, given the
  record at the final state's `SysL` / `SymL` / `UserOK` / `J7A` (the syscall's `decodeFinA`).
* **`JSyscallA.resumeStoppedA`**: `decode_invocation` on a Thread cap with the Resume label at a syscall entry.

`restart_refinesA`'s `tailS` is quantified over every related post state, which no entry fact discharges (the record
has no "bound SC is active" clause), so this uses the siblings `restart_refinesAtA` / `restart_footAtA`, whose
`tailS` also receives the two spec steps that reach that state.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`, `hmbF`, `hmax`, `htu`;
[S] `h1` (`numNodes = 1`); `hsl` pins the spec cap at a slot to the target's thread cap (so the target is no core's
idle thread). No [J]: a bound SC that is inactive (`SchedContextBind` may bind one to an inactive thread) leaves the
target unschedulable, and the resume and switch do nothing (`restartTailAnyA`, `restart_validIA`). The decode
succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbResumeSpecA
import Fl4ProofsA64.P3.Stage3TcbResumeNoopA
import Fl4ProofsA64.P3.Stage3TcbSuspResA
import Fl4ProofsA64.P3.Stage3KEntryBudgetA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P1.S1aCRestart
import Fl4ProofsA64.P3.Stage3BodyCurA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

instance (p : ObjRef) : QInst (fl4SchedContextResume (Z := Unit) p) :=
  ⟨by unfold fl4SchedContextResume fl4GetScRefillSufficient; qpres⟩
instance (t : ObjRef) : QInst (testPossibleSwitchTo (Z := Unit) t) := ⟨by unfold testPossibleSwitchTo; qpres⟩
instance (t : ObjRef) : QInst (fl4TcbRestart (Z := Unit) t) := ⟨by unfold fl4TcbRestart; qpres⟩
instance (p : ObjRef) : KPresBInst (fl4SchedContextResume (Z := Unit) p) :=
  ⟨by unfold fl4SchedContextResume; kbres⟩
instance (t : ObjRef) : KPresBInst (testPossibleSwitchTo (Z := Unit) t) := ⟨by unfold testPossibleSwitchTo; kbres⟩

/-- **`BodyEndA` after a restart of a stopped thread from a state `σW` that agrees with the caller-`Restart` state on the caller's TCB and SC** (generalizes `ofRestartCurA`): the budget
frame from `KPresB`, the current thread's binding from `SvKA` (`cancel_ipc`, `Restart`) and `TailSA` (the tail keeps
every non-SC object), its state from `BlkOthA`; `SwA` and `BlkOthA` are `restartStopped_stepA`'s. -/
theorem Sched.BodyEndA.ofRestartFromA {S A : Type} {st : machine.Store S} [L : LawfulStore st]
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ2 : State Unit} {m : McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {σW : State Unit} (hB : BScalA σ σW) {xc : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb xc)) {t : ObjRef} (htc : t ≠ σ.curThread) {y : Tcb}
    (hk1 : σW.kheap σ.curThread = some (.tcb { xc with tcbState := .restart }))
    (e1 : σW.kheap σ.curSc = σ.kheap σ.curSc)
    (hy : σW.kheap t = some (.tcb y))
    (hs : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState)
    (hm : ((), σ2) ∈ (fl4TcbRestart (Z := Unit) t σW).1)
    (KB : BlkOthA t σW σ2)
    (k3 : ObjRef → Option KernelObject) (hF : ∀ q, q ≠ t → k3 q = σ2.kheap q)
    (hsw : SwA ({ σ2 with kheap := k3 } : State Unit)) (hinv : ScInvA m ({ σ2 with kheap := k3 } : State Unit))
    (hzc : ZeroConsA ({ σ2 with kheap := k3 } : State Unit)) : BodyEndA σ ({ σ2 with kheap := k3 } : State Unit) m := by
  obtain ⟨t0, ht0, hts, -⟩ := J.curInv.tcb
  rw [hkc] at ht0
  obtain rfl := KernelObject.tcb.inj (Option.some.inj ht0)
  obtain ⟨σa, σb, h1, h2, h3⟩ := restart_partsA hy hs hm
  have T3 : KPresB (do
      let sc ← getTcbObjRef Tcb.tcbSchedContext t
      ifSporadicCurScTestRefillUnblockCheck sc
      NonDet.maybeM fl4SchedContextResume sc
      testPossibleSwitchTo (Z := Unit) t : SMonad Unit Unit) :=
    PresR.bind KPresBInst.pres fun _ => PresR.bind KPresBInst.pres fun _ => PresR.bind KPresBInst.pres
      fun _ => KPresBInst.pres
  have T2 : KPresB (setThreadState (Z := Unit) t .restart) := by unfold setThreadState setThreadStateAct; kbres
  have BK : BKeepA σW σ2 :=
    PreO.trans ((inferInstance : KPresBInst (cancelIpc (Z := Unit) t)).pres _ _ h1)
      (PreO.trans (T2 _ _ h2) (T3 _ _ h3))
  have SV : SvKA σW σb :=
    PreO.trans (cancelIpc_svkA t _ _ h1) (setThreadState_svkA t .restart rfl _ _ h2)
  obtain ⟨yb, hyb, esb, -⟩ := SV.tcb _ _ hk1
  have hk2 : σ2.kheap σ.curThread = some (.tcb yb) :=
    (restartTail_tailSA t _ _ h3).obj _ _ hyb (fun _ _ e => by cases e)
  have hne : σ.curSc ≠ t := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e] at h0 e1
    rw [hy, h0] at e1
    cases e1
  have BK3 : BKeepA σW ({ σ2 with kheap := k3 } : State Unit) :=
    PreO.trans BK ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩, fun y' n h => ⟨y', by
      have e2 : σ2.curSc ≠ t := fun e => hne (hB.csc.symm.trans (BK.csc.symm.trans e))
      have h' : k3 σ2.curSc = some (.schedContext y' n) := h
      rw [hF _ e2] at h'
      exact h', rfl, rfl⟩⟩
  have hk3 : k3 σ.curThread = some (.tcb yb) := by rw [hF _ htc.symm]; exact hk2
  refine BodyEndA.ofCurBA J hinv hzc hsw (BK3.time.trans hB.time) (by rw [BK3.ms, hB.ms]) (BK3.ct.trans hB.ct) (BK3.csc.trans hB.csc)
    (BK3.used.trans hB.used) (fun y' k h => ?_)
    ⟨yb, by rw [BK3.ct, hB.ct]; exact hk3, by rw [esb, BK3.csc, hB.csc]; exact hts⟩ (fun _ x hx => ?_)
  · obtain ⟨y, hy, h1, h2⟩ := BK3.sc y' k (by rw [hB.csc]; exact h)
    exact ⟨y, by rw [← e1, ← hB.csc]; exact hy, h1, h2⟩
  · obtain ⟨z, hz, ez⟩ := KB.tcb _ _ htc.symm hk1
    have hx' : k3 σ.curThread = some (.tcb x) := hx
    rw [hF _ htc.symm, hz] at hx'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
    exact Or.inr ez

/-- **`BodyEndA` after the caller's `Restart` and the Resume of a stopped thread** (dispatch restore). -/
theorem Sched.BodyEndA.ofRestartCurA {S A : Type} {st : machine.Store S} [L : LawfulStore st]
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ2 : State Unit} {m : McState}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {xc : Tcb} (hkc : σ.kheap σ.curThread = some (.tcb xc)) {t : ObjRef} (htc : t ≠ σ.curThread) {y : Tcb}
    (hy : (stUpdA σ σ.curThread xc .restart).kheap t = some (.tcb y))
    (hs : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState)
    (hm : ((), σ2) ∈ (fl4TcbRestart (Z := Unit) t (stUpdA σ σ.curThread xc .restart)).1)
    (hsw : SwA σ2) (KB : BlkOthA t (stUpdA σ σ.curThread xc .restart) σ2)
    (hinv : ScInvA m σ2) (hzc : ZeroConsA σ2) : BodyEndA σ σ2 m := by
  have ne : σ.curSc ≠ σ.curThread := fun e => by
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [e, hkc] at h0; cases h0
  exact Sched.BodyEndA.ofRestartFromA (σW := stUpdA σ σ.curThread xc .restart) J ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩ hkc htc (by simp [stUpdA, setObjA])
    (by simp [stUpdA, setObjA, Function.update_of_ne ne]) hy hs hm KB σ2.kheap (fun _ _ => rfl) hsw hinv hzc

/-- The budget-and-time frame (`BKeepA`) across a restart of a stopped thread. -/
theorem restart_bkeepA {σ σ2 : State Unit} {t : ObjRef} {y : Tcb} (hy : σ.kheap t = some (.tcb y))
    (hs : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) (hm : ((), σ2) ∈ (fl4TcbRestart (Z := Unit) t σ).1) :
    BKeepA σ σ2 := by
  obtain ⟨σa, σb, h1, h2, h3⟩ := restart_partsA hy hs hm
  have T3 : KPresB (do
      let sc ← getTcbObjRef Tcb.tcbSchedContext t
      ifSporadicCurScTestRefillUnblockCheck sc
      NonDet.maybeM fl4SchedContextResume sc
      testPossibleSwitchTo (Z := Unit) t : SMonad Unit Unit) :=
    PresR.bind KPresBInst.pres fun _ => PresR.bind KPresBInst.pres fun _ => PresR.bind KPresBInst.pres
      fun _ => KPresBInst.pres
  have T2 : KPresB (setThreadState (Z := Unit) t .restart) := by unfold setThreadState setThreadStateAct; kbres
  exact PreO.trans ((inferInstance : KPresBInst (cancelIpc (Z := Unit) t)).pres _ _ h1)
      (PreO.trans (T2 _ _ h2) (T3 _ _ h3))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack stack' : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {Q : U64 → U64 → List U64}
  {Rl : U64 → List U64} {curOf curScOf : CoreId → ObjRef}

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across an operation body that may shrink the reply stacks** (module docstring). -/
theorem JStage3A.of_stepStkA {Ac' : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ')
    (Qk : QKeepA σ σ') (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (bufCover : BufCover st Z.T Bf s' σ') (bufAl : UtBufAlA Z.T σ')
    (idleNoFault : IdleNoFaultA m σ') (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m := by
  have kb : L.ksb s' = L.ksb s := w.1
  have osk : OSKeep st OS s s' := J.osKeep_stepNA w
  have vsr : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine w.mem_eq (J.vsOk.al b hb) ?_
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA J.vsOk hb h
  have sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s' :=
    ⟨⟨J.sys.ent.heap, bxi, J.sys.ent.os, userOK, (utVsPt_keepA J.sys.ent.vs kb vsr).1,
      by rw [kb]; exact J.sys.ent.ksw⟩, sysl⟩
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl := by
    obtain ⟨Q0, R0, h0⟩ := bxi.1
    exact SchedQueuesInv.reCoreA h0 (by rw [J.tcbs]; exact sr.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have scCov : ScCovA Z.C m σ' := fun q x k h => by
    obtain ⟨y, hy⟩ := SSz q x k h
    exact J.scCov q y k hy
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5 : J5A st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        have hv := irqWordA_val J.sr.ksFit hi
        have hal : Aligned (irqWordA (L.ksb s) i) := by
          have := J.sr.toSchedSRN.ksb_al
          show _ % 8 = 0
          omega
        rw [eI]
        exact w.mem_eq hal (J.irq_offStepNA hi))⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  exact JStage3A.of_schedWrXS J (Q := Q) (Rl := Rl) (curOf := curOf) (curScOf := curScOf) (a' := a)
    (X := fun _ => False)
    ⟨fun _ h => h.elim, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    (fun _ _ h => h) bufAl (w.mono fun _ h => Or.inl h) HS SSz Qk.toSend (fun x _ => by rw [hum]) J.j.1.ar hcurOf
    sys sq poolOff sr scCov ep ntfn reply hdr bufCover idleNoFault mcp yieldRel sinv sidle runVcpu blkQ symL
    schedValid (fun _ _ _ _ _ h => h) j5 j7

/-- A `SchedStepNWA` step keeps every TCB's `RUN_VCPU` word. -/
theorem JStage3TA.stepNW_runA {J5 J7 : JSlotA S} [J7PpA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) {u : U64} (hu : u ∈ Z.T) :
    L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
  have huH : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u 3672#u64).val = u.val + 3672 := by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
  show L.mem s' (wa u 3672#u64) = L.mem s (wa u 3672#u64)
  refine w.mem_eq (field_aligned (J.sr.core.tcbs u hu) (by simp) (by simp)) (fun h => ?_)
  rcases h with (hm | ⟨v, hv', h1, h2, -, h4⟩) | hipc
  · exact J.tcbWord_offMA hu (by simp) (by simp) hm
  · by_cases e : v = u
    · subst e; exact h4 rfl
    · have := J.sr.place.apart v u .tcb .tcb ((J.sr.thT v).2 hv') ((J.sr.thT u).2 hu) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  · exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp)
      ⟨by omega, by simp only [HKind.bits]; omega⟩ hipc

/-- **`BlkQueuedA` after `restart`**. -/
theorem JStage3A.blkQ_restartA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (hy : ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart)
    (K : BlkOthA (specPtr t) σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (rn : NtfnStateRel N Z.T (L.mem s') σ') : BlkQueuedA Z.T E N (L.mem s') σ' where
  ep := fun u hu x' hk e hb => by
    have ne : specPtr u ≠ specPtr t := fun h => by
      obtain ⟨y, h1, h2⟩ := hy
      rw [h, h1] at hk; cases hk
      rw [h2] at hb; cases hb
    obtain ⟨x, hx, rel⟩ := J.ep.tcb u hu
    obtain ⟨z, hz, es⟩ := K.tcb _ _ ne hx
    rw [hk] at hz; cases hz
    have hb0 : Fl4SpecA64.epBlocked x.tcbState = some e := es ▸ hb
    obtain ⟨mE, y, h1, h2⟩ := J.blkQ.ep u hu x hx e hb0
    obtain ⟨y', h1', h2'⟩ := K.ep _ _ _ ne h1 h2
    obtain ⟨x2, hx2, rel'⟩ := E'.tcb u hu
    rw [hk] at hx2; cases hx2
    have em : L.mem s' (tBlockA u) = L.mem s (tBlockA u) :=
      specPtr_inj ((rel'.blk e hb).trans (rel.blk e hb0).symm)
    refine ⟨?_, y', h1', h2'⟩
    show L.mem s' (tBlockA u) ∈ E
    rw [em]; exact mE
  ntfn := fun u hu x' hk p hb => by
    have ne : specPtr u ≠ specPtr t := fun h => by
      obtain ⟨y, h1, h2⟩ := hy
      rw [h, h1] at hk; cases hk
      rw [h2] at hb; cases hb
    obtain ⟨x, hx, rel⟩ := J.ntfn.tcb u hu
    obtain ⟨z, hz, es⟩ := K.tcb _ _ ne hx
    rw [hk] at hz; cases hz
    have hb0 : x.tcbState = .blockedOnNotification p := es.symm.trans hb
    obtain ⟨mN, y, q, h1, h2, h3⟩ := J.blkQ.ntfn u hu x hx p hb0
    obtain ⟨y', q', h1', h2', h3'⟩ := K.ntfn _ _ _ _ ne h1 h2 h3
    obtain ⟨x2, hx2, rel'⟩ := rn.tcb u hu
    rw [hk] at hx2; cases hx2
    have em : L.mem s' (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) :=
      specPtr_inj ((rel'.blk p hb).trans (rel.blk p hb0).symm)
    exact ⟨by rw [em]; exact mN, y', q', h1', h2', h3'⟩

/-- **`SchedValidA` across `fl4TcbRestart` of a stopped thread, any bound SC** (`restart_validA` without `hact`):
when the bound SC is inactive after the sporadic unblock, the thread is not schedulable and the resume and the
switch test do nothing. -/
theorem restart_validIA {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (h : SchedValidA σ) (D : RqDomPrio σ)
    (hk : σ.kheap t = some (.tcb x)) (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState) (htc : t ≠ σ.curThread)
    (hlink : ∀ p, x.tcbSchedContext = some p → ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some t)
    (hr : ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1) : SchedValidA σ' := by
  obtain ⟨σ1, σ2, h1, h2, h3⟩ := restart_partsA hk hs hr
  have S2 : SvKA σ σ2 := PreO.trans (cancelIpc_svkA t _ _ h1) (setThreadState_svkA t .restart rfl _ _ h2)
  have V2 := h.svkA S2
  have D2 : RqDomPrio σ2 := RqDomPrio.svkA D S2
  obtain ⟨y, hy, ysc, -⟩ := S2.tcb _ _ hk
  obtain ⟨sc, hsc, h3⟩ := eqPres_mem (by unfold getTcbObjRef; exact threadGet_eqPres _ t) h3
  have esc : sc = x.tcbSchedContext := by
    have e : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t σ2 = ({(y.tcbSchedContext, σ2)}, False) :=
      threadGet_eqSc _ hy
    rw [e] at hsc
    exact (congrArg Prod.fst (show (sc, σ2) = (y.tcbSchedContext, σ2) from hsc)).trans ysc
  obtain ⟨⟨⟨⟩, σ3⟩, h4, h3⟩ := mem_bindA.1 h3
  have R3 : RefK σ2 σ3 := ifCondRefillUnblockCheck_refK _ _ _ _ _ h4
  have T3 : TailSA σ2 σ3 := ifCondRefillUnblockCheck_tailSA _ _ _ _ _ h4
  have V3 := V2.refKA R3
  have D3 : RqDomPrio σ3 := fun f d p z hz hm => by
    rw [show σ3.readyQueues = σ2.readyQueues by rw [R3.1]] at hm
    obtain ⟨w, hw, -⟩ := (R3.2.1 f).tcbB hz
    have e := T3.obj f _ hw (fun _ _ c => by cases c)
    rw [hz] at e; cases e
    exact D2 f d p z hw hm
  have link3 : ∀ p, x.tcbSchedContext = some p → ∃ w k, σ3.kheap p = some (.schedContext w k) ∧
      w.scTcb = some t := fun p ex => by
    obtain ⟨w, k, hw, l⟩ := hlink p ex
    obtain ⟨w2, hw2, -, l2⟩ := S2.sc p w k hw
    obtain ⟨w3, hw3, -, -, l3⟩ := T3.sc p w2 k hw2
    exact ⟨w3, k, hw3, l3.trans (l2.trans l)⟩
  have hy3 : σ3.kheap t = some (.tcb y) := T3.obj t _ hy (fun _ _ c => by cases c)
  obtain ⟨⟨⟨⟩, σ4⟩, h5, h6⟩ := mem_bindA.1 h3
  by_cases B3 : BoundActive t σ3
  · have F4 : FIA σ4 ∧ BoundActive t σ4 := by
      cases sc with
      | none =>
        have e : ((), σ4) = ((), σ3) := h5
        cases e; exact ⟨Sched.FIA.ofValid V3, B3⟩
      | some p =>
        refine fl4SchedContextResume_fiaA p t (Sched.FIA.ofValid V3) D3 B3 (fun w k t' hw ht' => Or.inl ?_) h5
        obtain ⟨v, kv, hv, l⟩ := link3 p esc.symm
        rw [hv] at hw; cases hw
        rw [l] at ht'
        rw [← Option.some.inj ht', show σ3.curThread = σ2.curThread by rw [R3.1], S2.cur]
        exact htc.symm
    unfold testPossibleSwitchTo at h6
    obtain ⟨b, -, h6⟩ := eqPres_mem (PresR.gets _) h6
    unfold NonDet.when at h6
    split_ifs at h6
    · exact (possibleSwitchTo_fia' t (fun _ => True) (fun _ _ h => h) (fun _ _ h => h) σ4
        ⟨F4.1, F4.2, trivial⟩ _ h6).1.toValid
    · have e : ((), σ') = ((), σ4) := h6
      cases e; exact F4.1.toValid
  · -- the bound SC is inactive: `t` is not schedulable, so the resume and the switch test do nothing
    have hns : ¬ schedulable t σ3 = true := fun hb => B3 fun _ _ _ _ => (schedulable_actA hb).1
    have e4 : σ4 = σ3 := by
      cases sc with
      | none =>
        have e : ((), σ4) = ((), σ3) := h5
        cases e; rfl
      | some p =>
        obtain ⟨w, k, hw, l⟩ := link3 p esc.symm
        have eR : fl4SchedContextResume (Z := Unit) p σ3 = ({((), σ3)}, False) := by
          unfold fl4SchedContextResume fl4GetScRefillSufficient
          rw [nd_bind_oneSc (Sched.getSchedContext_eqA hw), l,
            nd_bind_oneSc (show NonDet.assertOpt (σ := State Unit) (some t) σ3 = ({(t, σ3)}, False) from rfl),
            nd_gets_bindSc]
          unfold NonDet.when
          rw [if_neg hns]
          rfl
        have h5' : ((), σ4) ∈ (fl4SchedContextResume (Z := Unit) p σ3).1 := h5
        rw [eR] at h5'
        exact congrArg Prod.snd h5'
    subst e4
    unfold testPossibleSwitchTo at h6
    rw [nd_gets_bindSc] at h6
    unfold NonDet.when at h6
    rw [if_neg hns] at h6
    have e : ((), σ') = ((), σ4) := h6
    cases e; exact V3

set_option maxHeartbeats 4000000 in
/-- **`sched.restart` of a stopped thread at the record** (module docstring). -/
theorem JStage3A.restartStopped_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (ns : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hs : ¬ runnable x.tcbState = true ∧ ¬ idle x.tcbState) (htc : specPtr t ≠ σ.curThread)
    (hti : specPtr t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (hcsc : ∃ xc, σ.kheap σ.curThread = some (.tcb xc) ∧ xc.tcbSchedContext = some σ.curSc) :
    sched.restart st ar s a t ⦃ out => out.2 = a ∧ L.curW out.1 = L.curW s ∧ ∃ σ' stack' Q Rl,
      fl4TcbRestart (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧ SwA σ' ∧ BlkOthA (specPtr t) σ σ' ∧
      (SysL st H Z.Cs OS ia ie out.1 → SymL st H Z.Cs out.1 →
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U out.1 →
        J7A st (J7R2A st ar nA) Z H OS out.1 σ' m →
        JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
          (J7A st (J7R2A st ar nA)) out.1 a σ' m) ⦄ := by
  have T := J.toTA sact ns
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hc : m.curCore < fl4A64Platform.numNodes := T.curCore_lt hCs
  have hidleN : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c := fun c hc' e => by
    have ec : c = m.curCore := by
      have a1 := hc
      rw [h1] at a1 hc'
      exact (Nat.lt_one_iff.1 hc').trans (Nat.lt_one_iff.1 a1).symm
    refine hti ?_
    rw [e, ec, J.sr.sch.idle, J.sr.sch.core, J.sr.sch.idleOf _ J.sr.sch.cpuCs]
    rfl
  have hon := T.onCore_single hCs h1 ht
  have hrep := T.repOKA ht
  obtain ⟨x0, hx0, hrel⟩ := J.ep.tcb t ht
  have ex : x0 = x := by rw [hk] at hx0; cases hx0; rfl
  subst ex
  have hReply : ∀ r', x0.tcbState = .blockedOnReply r' → ∃ r ∈ Rp, specPtr r = r' ∧
      ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r' := by
    intro r' hb
    have e1 : L.mem s (Fl4ProofsA64.P1.stA t) = sched.TS_BLOCKED_ON_REPLY := by
      apply UScalar.eq_of_val_eq
      show (L.mem s (Fl4ProofsA64.P1.stA t)).val = _
      rw [hrel.st, hb]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
    obtain ⟨hin, back⟩ := T.blkA.2.2.1.2.1.reply t htH e1
    have hiR : L.mem s (tReplyA t) ∈ Rp := J.ipcHeapCov.reply _ hin
    obtain ⟨xr, hkr, hb'⟩ := J.ep.reply _ hiR
    have er : specPtr (L.mem s (tReplyA t)) = r' := hrel.reply r' hb
    have t0 : t ≠ 0#u64 := J.sr.place.nz t _ ((J.sr.thT t).2 ht)
    have back' : L.mem s (Endp.rTcbA (L.mem s (tReplyA t))) = t := back
    exact ⟨_, hiR, er, xr, by rw [← er]; exact hkr, by rw [hb', back', optRef_ne t0], J.scCov.reply _⟩
  have hE : ∀ e', epBlocked x0.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue := fun e' he => J.blkQ.ep t ht x0 hk e' he
  have hN : ∀ n', x0.tcbState = .blockedOnNotification n' → L.mem s (Notif.tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue := fun n' hn => by
    obtain ⟨a1, y, q, hy, hq, hm⟩ := J.blkQ.ntfn t ht x0 hk n' hn
    refine ⟨a1, y, hy, ?_⟩
    rw [hq]
    simpa only [Fl4SpecA64.Ntfn.ntfnQueue] using hm
  have tailS : ∀ (s2 : S) (σ2 : State Unit) (Q : U64 → U64 → List U64) (RR : U64 → List U64) (σc : State Unit),
      SchedSRB st { Z with Q := Q, R := RR } m κ s2 σ2 (specPtr t) →
      (∃ y, σ2.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .restart) →
      cancelIpc (Z := Unit) (specPtr t) σ = ({((), σc)}, False) →
      setThreadState (Z := Unit) (specPtr t) .restart σc = ({((), σ2)}, False) →
      (L.mem s2 (scA t) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA t))) = L.cpu s2) := by
    intro s2 σ2 Q RR σc H2 _ _ _ h0
    have hC := H2.rest.scMem t ht h0
    rw [H2.scCore _ hC]
    have a1 := J.scCpu _ hC
    have a2 := hCs _ H2.sch.cpuCs
    rw [h1] at a1 a2
    exact UScalar.eq_of_val_eq (by omega)
  have PE0 : EPlaced Z.T E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    { J.iplaced.e with
      balign := fun _ ⟨_, h, _⟩ => h.elim
      bt := fun _ ⟨_, h, _⟩ => h.elim
      be := fun _ ⟨_, h, _⟩ => h.elim
      br := fun _ ⟨_, h, _⟩ => h.elim
      binj := fun _ h => h.elim }
  have hP0 : IPlacedA N Z.T E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    ⟨J.iplaced.n, PE0, J.iplaced.ne, J.iplaced.nr, fun _ _ _ ⟨_, h, _⟩ => h.elim⟩
  have P0' : IpcSchedPlacementA Z.th N E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) :=
    ⟨J.ipcPlace.notification, J.ipcPlace.endpoint, J.ipcPlace.reply, fun _ ⟨_, h, _⟩ => h.elim⟩
  have HE0 : EpStateRel Z.T E Rp (∅ : Set (U64 × Fl4SpecA64.Word)) (L.mem s) σ :=
    ⟨J.ep.ep, J.ep.reply, J.ep.tcb, fun _ h => h.elim⟩
  refine WP.spec_mono (WP.spec_and
    (restart_refinesAtA (st := st) (ar := ar) (κ := κ) J.iplaced J.ipcPlace hc hmb hmbF hmax htu s a σ
      ⟨Z.Q, Z.R, J.sr⟩ J.ntfn J.ep J.reply J.mcp J.yieldRel J.scNZ ht hk hReply hE hN hrep hon hidleN tailS)
    (WP.spec_and
      (restart_footAtA (st := st) (ar := ar) (κ := κ) hP0 P0' hc hmb hmbF hmax htu s a σ ⟨Z.Q, Z.R, J.sr⟩ J.ntfn HE0
        J.reply J.mcp J.yieldRel J.scNZ ht hk hReply hE hN hrep hon hidleN tailS)
      (sched.restart.dm (st := st) (ar := ar) hA a t T.blkA htH J.sys.sysl.ly.h0 J.sys.sysl.vr J.symL))) ?_
  rintro ⟨s', a'⟩ ⟨⟨ha, σ', stk', hspec, rn, rel, ep, rs, mcp, yr, -, hy⟩, ⟨σ2, hspec2, w, F⟩, blk, foot, -⟩
  have e2 : σ2 = σ' :=
    congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hspec2.symm.trans hspec)))
  subst e2
  simp only at ha
  subst a'
  have w' : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    w.mono fun _ h => h.resolve_right fun ⟨_, h, _⟩ => h.elim
  have hmem : ((), σ2) ∈ (fl4TcbRestart (Z := Unit) (specPtr t) σ).1 := by rw [hspec]; exact rfl
  have K : SStepA σ σ2 := restart_sstepA hk hs hmem
  have KB : BlkOthA (specPtr t) σ σ2 := restart_blkOthA hk hs (fun e' he => (hE e' he).2)
    (fun n' he => (hN n' he).2.imp fun _ h => h.1) hmem
  have hlink : ∀ p, x0.tcbSchedContext = some p → ∃ y k, σ.kheap p = some (.schedContext y k) ∧
      y.scTcb = some (specPtr t) := fun p ep => J.sr.inv.back _ _ _ hk ep
  have hzc : x0.tcbSchedContext = some σ.curSc → σ.consumedTime = 0 := fun e => by
    exfalso
    obtain ⟨y, k, hy, l⟩ := hlink _ e
    obtain ⟨ct, hct, hsc⟩ := hcsc
    obtain ⟨y2, n2, hy2, l2⟩ := J.sr.inv.back _ _ _ hct hsc
    rw [hy] at hy2
    obtain ⟨e1, -⟩ := KernelObject.schedContext.inj (Option.some.inj hy2)
    subst e1
    exact htc (Option.some.inj (l.symm.trans l2))
  obtain ⟨I, Isw⟩ := restart_invA (m := m) (n := n) ⟨J.sinv, J.sidle, sact⟩ ns hk hs (fun e' he => (hE e' he).2)
    (fun n' he => (hN n' he).2.imp fun _ h => h.1) hrep htc hti hidles hlink hzc hmem
  have V := restart_validIA J.schedValid (Sched.JStage3A.rqDomPrioA J) hk hs htc
    (fun p ep => J.sr.inv.back _ _ _ hk ep) hmem
  obtain ⟨y', hy', hys⟩ := hy hs
  obtain ⟨Q, Rl, sr⟩ := rel
  obtain ⟨HS, SSz, hum⟩ := F
  have rv : RunVcpuInv st Z.T s' := fun u hu hne => by
    rw [T.stepNW_runA w' hu] at hne
    by_cases eu : u = t
    · subst eu
      refine absurd (RunVcpuInv.zero J.runVcpu hu fun e => ?_) hne
      have h := hrel.st
      rw [e] at h
      revert h hs
      cases x0.tcbState with
      | ext q => cases q; simp [Notif.tsCode, sched.TS_RUNNING_VM, runnable, idle, ExtThreadState.runnable]
      | _ => simp [Notif.tsCode, sched.TS_RUNNING_VM, runnable, idle]
    · obtain ⟨z, hz, r0⟩ := J.ep.tcb u hu
      obtain ⟨z', hz', es⟩ := KB.tcb _ _ (fun h => eu (specPtr_inj h)) hz
      obtain ⟨z2, hz2, r1⟩ := ep.tcb u hu
      rw [hz'] at hz2; cases hz2
      have e : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
        apply UScalar.eq_of_val_eq
        exact (r1.st.trans (by rw [es])).trans r0.st.symm
      exact e.trans (J.runVcpu u hu hne)
  have bq : BlkQueuedA Z.T E N (L.mem s') σ2 := J.blkQ_restartA ⟨y', hy', hys⟩ KB ep rn
  have bufAl : UtBufAlA Z.T σ2 := K.utBufAlA J.bufAl fun u hu => by
    obtain ⟨z, hz, -⟩ := J.ntfn.tcb u hu
    exact ⟨z, hz⟩
  have idl : IdleNoFaultA m σ2 := K.idleNoFaultA J.idleNoFault
  have buf : BufCover st Z.T Bf s' σ2 := T.toBA.bufCover_susA w' (Fl4ProofsA64.P1.K8.Foot.d foot) K
  have hcw : L.curW s' = L.curW s :=
    specPtr_inj (sr.sch.curThread.symm.trans ((restart_bkeepA hk hs hmem).ct.trans J.sr.sch.curThread))
  refine ⟨rfl, hcw, σ2, stk', Q, Rl, hspec, Isw, KB, fun sysl symL userOK j7 => ?_⟩
  exact J.of_stepStkA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) w' HS SSz (Sched.qk_of hmem) hum
    (fun _ _ => rfl) (BlkOK.bxi blk) sysl symL userOK j7 sr ep rn rs
    (fun r hr hd c hc' h => J.deadExt.reply r hr hd c hc' (K.stackSubA J.reply rs c hc' r h)) buf bufAl idl mcp yr
    I.sinv I.sidle rv bq V

/-- The spec's Resume is `fl4TcbRestart`. -/
theorem resumeStopped_specA {σ σ' : State Unit} {t : ObjRef}
    (h : fl4TcbRestart (Z := Unit) t σ = ({((), σ')}, False)) :
    (.ok [], σ') ∈ ((fl4InvokeTcb (.resume t)).run σ).1 := by
  simp only [fl4InvokeTcb]
  apply mem_liftED
  refine mem_bind_ndD (show ((), σ') ∈ (fl4TcbRestart (Z := Unit) t σ).1 by rw [h]; rfl) ?_
  rfl

set_option maxHeartbeats 4000000 in
/-- **TCB Resume of a stopped thread at a syscall entry** (module docstring). -/
theorem JSyscallA.resumeStoppedA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmbF : ∀ a, Fl4MinBudgetAgreeA ar a)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBResume)
    {sl : CslotPtr} (hsl : specCapAtA σ sl = some (.threadCap (specPtr t)))
    {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hstop : ¬ runnable y.tcbState = true ∧ ¬ idle y.tcbState) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.resume (specPtr t))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      (((), σ2) ∈ (fl4TcbRestart (Z := Unit) (specPtr t) σ1).1 ∧ SwA σ2 ∧ BlkOthA (specPtr t) σ1 σ2 ∧
        specPtr t ≠ σ.curThread) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have hni := T0.notIdle_of_capA J.sinv.mc.curCore_lt hsl
  have htc : specPtr t ≠ σ.curThread := fun e => by
    have ec : t = L.curW s := specPtr_inj (e.trans J.sr.sch.curThread)
    obtain ⟨z, hz, r0⟩ := J.ep.tcb t ht
    rw [hy] at hz; cases hz
    have h := J.running
    rw [← ec] at h
    have c := r0.st
    unfold Fl4ProofsA64.P1.Runnable at h
    revert c hstop
    rcases h with h | h | h <;> rw [show Fl4ProofsA64.P1.stA t = stA t from rfl] at * <;>
      cases y.tcbState <;> simp_all [Notif.tsCode, runnable, idle, sched.TS_RUNNING, sched.TS_RESTART,
        sched.TS_RUNNING_VM]
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have far : ∀ q, q ≠ σ.curThread → σ1.kheap q = σ.kheap q := fun q hq => by
    rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne hq]
  have sact1 : SActA σ1 :=
    ⟨fun u h => J.sact.f1 u h, ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA,
      Function.update_self], Or.inr (Or.inl rfl)⟩⟩
  have hy1 : σ1.kheap (specPtr t) = some (.tcb y) := (far _ htc).trans hy
  have R := J1.restartStopped_stepA sact1 (fun u h => J.noSwitch u h) hA hCs h1 hmb hmbF hmax htu ht hy1 hstop
    htc hni.1 hni.2 ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA, Function.update_self],
      by obtain ⟨t0, ht0, hs0, -⟩ := J.toJStage3EntryA.curInv.tcb; rw [hkc] at ht0; cases ht0; exact hs0⟩
  obtain ⟨⟨s2, a2⟩, hrs, ha, -, σ2, stk', Q, Rl, hspec, hsw, KB, fin⟩ := Fl4ProofsA64.P1.W7.R.ST.ok_of_spec R
  simp only at ha
  subst a2
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbResume_programA (ctx := ⟨len, buf, call, slot, extra⟩) hstall, hr, bind_ok, hrs, bind_ok]
    simp only [uncurry_apply_pair]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  have J2 := fin sysl symL userOK j7
  have hm2 : ((), σ2) ∈ (fl4TcbRestart (Z := Unit) (specPtr t) σ1).1 := by rw [hspec]; exact Set.mem_singleton _
  exact ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, resumeStopped_specA hspec, hdec, Q, Rl, stk', J2, hm2, hsw, KB, htc⟩

end

end

end Fl4ProofsA64.P3
