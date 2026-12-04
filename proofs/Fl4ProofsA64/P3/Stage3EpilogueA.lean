/-
P3 (aarch64, A64-P3 Stage 3, Plan B step 3): **the success epilogue of `handle_invocation` at the record**.

A call still `Restart` after `decode_invocation` gets the empty reply (`reply_success_empty`; spec
`reply_from_kernel (0, [])`), and every invocation still `Restart` is set `Running`.

* `JStage3A.runRestartA`: the record across caller register writes (any `s2` with the IPC views at the spec's new user
  context) followed by `set_thread_state Running`. The caller's scheduling context is read from `SchedValidA` when
  resuming; with a switch pending the state write alone is `set_thread_state`.
* `BodyOKA.runA`: the body-end facts across that step.
* `JStage3A.epilogueA`: both forms of the epilogue (call and not).

The record walk of `runRestartA` is lift 3's `replyOneA` made generic in the register writes
(`handoff/tools/gen_planb_epilogue.py`).

Named premises: [P1] `fin` (`SysL`, `SymL`, `BXI`, `UserOK`, `J7A` at the final state).

New module.
-/
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.FrReplyA
import Fl4ProofsA64.P3.TcbRegViewA
import Fl4ProofsA64.P3.RestartA
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.UtTcbCreateA
import Fl4ProofsA64.P1.MdbVsMapA
import Fl4ProofsA64.P1.MdbVsGaQ
import Fl4ProofsA64.P1.QueueDecDel
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3BodyOKA
import Fl4ProofsA64.P1.QueueCallers
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The caller's user context after the empty reply. -/
def emptyUcA (x : Fl4SpecA64.Tcb) : Fl4SpecA64.UserContext :=
  ⟨x.tcbArch.tcbContext.userFpuState,
    Function.update (Function.update x.tcbArch.tcbContext.userRegs Fl4SpecA64.badge_register 0)
      Fl4SpecA64.msg_info_register (messageInfoToData ⟨natToLen 0, 0, 0, 0⟩)⟩

/-- Spec `reply_from_kernel (0, [])`. -/
theorem replyFromKernel_emptyA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    replyFromKernel (Z := Unit) t (0, []) σ = ({((), ctxUpdA σ t x (emptyUcA x))}, False) := by
  obtain ⟨buf, hbuf⟩ : ∃ buf, lookupIpcBuffer (Z := Unit) true t σ = ({(buf, σ)}, False) :=
    ⟨_, lookupIpcBuffer_oneA hk⟩
  have h1 := asUser_setReg_oneA hk badge_register 0
  set uc1 : UserContext := ⟨x.tcbArch.tcbContext.userFpuState,
    Function.update x.tcbArch.tcbContext.userRegs badge_register 0⟩ with huc1
  set x1 : Tcb := { x with tcbArch := { x.tcbArch with tcbContext := uc1 } } with hx1
  have hk1 : (ctxUpdA σ t x uc1).kheap t = some (.tcb x1) := by simp [ctxUpdA, setObjA, x1]
  have h2 : setMrs (Z := Unit) t buf [] (ctxUpdA σ t x uc1) = ({(natToLen 0, ctxUpdA σ t x uc1)}, False) := by
    have hg : NonDet.getsThe (getTcb (Z := Unit) t) (ctxUpdA σ t x uc1) = ({(x1, ctxUpdA σ t x uc1)}, False) := by
      simp [NonDet.getsThe, getTcb, readObject, hk1, NonDet.assertOpt]; rfl
    have ho : getObject (Z := Unit) t (ctxUpdA σ t x uc1) = ({(.tcb x1, ctxUpdA σ t x uc1)}, False) := by
      simp [getObject, NonDet.getsThe, readObject, hk1, NonDet.assertOpt]; rfl
    set newRegs : Register → Word := fun reg =>
      if reg ∈ msg_registers.take ([] : List Message).length then the ([] : List Message)[theIndex msg_registers reg]?
      else archTcbGetRegisters x1.tcbArch reg with hn
    have en : archTcbSetRegisters newRegs x1.tcbArch = x1.tcbArch := by
      have : newRegs = archTcbGetRegisters x1.tcbArch := by
        funext r; simp [hn]
      rw [this]; rfl
    have hso : setObject (Z := Unit) t (.tcb { x1 with tcbArch := archTcbSetRegisters newRegs x1.tcbArch })
        (ctxUpdA σ t x uc1) = ({((), ctxUpdA σ t x uc1)}, False) := by
      rw [en]
      exact setObject_selfA hk1
    unfold setMrs
    rw [nd_bind_oneA hg, nd_bind_oneA (show (pure (archTcbGetRegisters x1.tcbArch) : SMonad Unit _) _ = _ from rfl),
      nd_bind_oneA (show (pure newRegs : SMonad Unit _) _ = _ from rfl), nd_bind_oneA hso,
      nd_bind_oneA (show (pure (([] : List Message).drop msg_registers.length) : SMonad Unit _) _ = _ from rfl)]
    cases buf with
    | none =>
      have : min msg_registers.length ([] : List Message).length = 0 := by simp
      rw [this]; rfl
    | some pptr =>
      dsimp only
      have hz : NonDet.zipWithMx (fun x => storeWordOffs (Z := Unit) pptr x)
          (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1)))
          (([] : List Message).drop msg_registers.length) (ctxUpdA σ t x uc1) =
            ({((), ctxUpdA σ t x uc1)}, False) := by
        simp [NonDet.zipWithMx]; rfl
      rw [nd_bind_oneA hz]
      have : min ([] : List Message).length msgMaxLength = 0 := by simp
      rw [this]; rfl
  have h3 := asUser_setReg_oneA hk1 msg_info_register (messageInfoToData ⟨natToLen 0, 0, 0, 0⟩)
  have heq : ctxUpdA (ctxUpdA σ t x uc1) t x1
      ⟨x1.tcbArch.tcbContext.userFpuState,
        Function.update x1.tcbArch.tcbContext.userRegs msg_info_register (messageInfoToData ⟨natToLen 0, 0, 0, 0⟩)⟩ =
      ctxUpdA σ t x (emptyUcA x) := by
    simp only [ctxUpdA, setObjA, Function.update_idem, emptyUcA, x1, uc1]
  unfold replyFromKernel setMessageInfo
  have hp : (pure ((0 : Data), ([] : List Data)) : SMonad Unit (Data × List Data)) σ =
      ({(((0 : Data), []), σ)}, False) := rfl
  rw [nd_bind_oneA hp]
  dsimp only
  rw [nd_bind_oneA hbuf, nd_bind_oneA h1, nd_bind_oneA h2, h3, heq]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- With a switch pending (`SCHED_ACTION` not `resume`) `schedule_tcb` does nothing. -/
theorem schedule_tcb_pendingA (s : S) (t : U64) (h : L.actionW s ≠ 0#u64) : sched.schedule_tcb st s t = ok s := by
  unfold sched.schedule_tcb
  rw [eq_of_spec_fd (sched.cur_thread.spec (L := L) s)]; simp only [bind_ok]
  rw [eq_of_spec_fd (obj.Tcb.eq.spec _ _)]; simp only [bind_ok]
  split
  · rw [eq_of_spec_fd (Fl4ProofsA64.P1.sched.action.spec (L := L) s)]; simp only [bind_ok]
    rw [if_neg (show ¬ L.actionW s = sched.ACTION_RESUME_CURRENT by unfold sched.ACTION_RESUME_CURRENT; exact h)]
  · rfl

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The record across caller register writes and `set_thread_state Running`** (module docstring). -/
theorem JStage3A.runRestartA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : L.curW s = t) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hr : x.tcbState = .restart) (uc : Fl4SpecA64.UserContext) {s2 : S}
    (V2 : TcbIpcViewsA st Z m κ N E Rp Bf stack s2
      (setObjA σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } })))
    (w2 : WritesIn st s s2 (ScConsumedRegsA t))
    (fin : ∀ σX : Fl4SpecA64.State Unit,
      let s' := L.wr s2 (stA t) sched.TS_RUNNING
      sched.set_thread_state st s2 t sched.TS_RUNNING = ok s' →
      SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' ∧
        BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧ J7A st (J7R2A st ar nA) Z H OS s' σX m) :
    sched.set_thread_state st s2 t sched.TS_RUNNING = ok (L.wr s2 (stA t) sched.TS_RUNNING) ∧
      ∃ σ', setThreadState (Z := Unit) (specPtr t) .running
          (setObjA σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } })) =
          ({((), σ')}, False) ∧
        σ' = setObjA σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc }, tcbState := .running }) ∧
        ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) (L.wr s2 (stA t) sched.TS_RUNNING) a σ' m := by
  have ct : σ.curThread = specPtr t := ht ▸ J.j.1.sch.curThread
  have htZ : t ∈ Z.T := ht ▸ J.sr.curT
  have hta : TcbAddr t := J.sr.core.tcbs t htZ
  have hct : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have q := J.sq
  have hbx := J.sys.ent.bxi
  obtain ⟨-, -, hX, -, hS⟩ := hbx
  set x1 : Fl4SpecA64.Tcb := { x with tcbArch := { x.tcbArch with tcbContext := uc } } with hx1
  set σ1 := setObjA σ (specPtr t) (.tcb x1) with hσ1
  set x3 : Fl4SpecA64.Tcb := { x1 with tcbState := .running } with hx3
  set σ' := stUpdA σ1 (specPtr t) x1 .running with hσ'
  have hk1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1, setObjA]
  have e' : σ' = setObjA σ (specPtr t) (.tcb x3) := by
    simp only [σ', σ1, stUpdA, setObjA, Function.update_idem, x3]
  have far : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 256 → K.val ≠ 264 → K.val ≠ 272 →
      L.mem s2 (wa t K) = L.mem s (wa t K) := by
    intro K h1 h2 h3 h4 h5
    refine w2.mem_eq (field_aligned hta h1 h2) fun h => ?_
    rcases h with h | h | h
    · exact field_ne hta hta h1 (by simp) (fun _ => by simpa using h3) h
    · exact field_ne hta hta h1 (by simp) (fun _ => by simpa using h4) h
    · exact field_ne hta hta h1 (by simp) (fun _ => by simpa using h5) h
  have T2 : StEqA Z.T (L.mem s2) σ1 := fun u hu y hy => (V2.ep.at_tcb hu hy).st
  obtain ⟨Q2, R2, H2⟩ := id V2.rel
  have hni : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    rw [← e, hk] at hy; cases hy
    rw [hr] at hs; cases hs
  -- the state write and the spec's, resuming or not
  have key : sched.set_thread_state st s2 t sched.TS_RUNNING = ok (L.wr s2 (stA t) sched.TS_RUNNING) ∧
      (specPtr t = σ1.curThread → σ1.schedulerAction = .resumeCurThread →
        schedulable (specPtr t) (setObjA σ1 (specPtr t) (.tcb x3)) = true) := by
    by_cases res : σ.schedulerAction = .resumeCurThread
    · have hne : σ.curThread ≠ σ.idleThread := by rw [ct]; exact hni
      obtain ⟨⟨y, p, ey, es, ysc, nsc, hysc, hact⟩, hnr⟩ := J.schedValid.act res hne
      rw [ct, hk] at ey; cases ey
      rw [ct] at hnr
      obtain ⟨y, hy, -, hsx⟩ := J.j.1.sch.tcb t htZ
      rw [hk] at hy; cases hy
      have hsc : L.mem s (scA t) ≠ 0#u64 := fun e => by
        rw [hsx] at es; unfold optScA at es; rw [if_pos e] at es; cases es
      set w := L.mem s (scA t) with hw
      have ep : p = scRenA m w := by
        rw [hsx] at es; unfold optScA at es; rw [if_neg hsc] at es; exact (Option.some.inj es).symm
      subst ep
      have hwC : w ∈ Z.C := J.j.1.rest.scMem t htZ hsc
      have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
      have hrm : L.rmax s w ≠ 0#u64 := by
        obtain ⟨y', k', ey, eyr⟩ := J.j.1.rest.refillMax w hwC
        rw [hysc] at ey; cases ey
        have e3 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
        intro e
        rw [e3] at e
        have : ysc.scRefillMax = 0 := by rw [eyr, e]; rfl
        simp [scActive, activeSc, this] at hact
      have hmΩ : maxA w ∈ H.omega := hS.sub _ (hS.all _ hwH).2.1
      have hma : Aligned (maxA w) := (q.omega _ hmΩ).1
      have hsc2 : L.mem s2 (scA t) = w := far 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
      have hiq : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64 :=
        (J.sr.toSchedSRN.relOn htZ (ht ▸ J.sr.curOn)).2 hnr
      have hiq2 : (L.mem s2 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
        show (L.mem s2 (wa t 3592#u64) &&& sched.Q_RELEASE) = 0#u64
        rw [far 3592#u64 (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hiq
      have hrm2 : L.rmax s2 w ≠ 0#u64 := by
        show L.mem s2 (maxA w) ≠ 0#u64
        rw [w2.mem_eq hma fun h => ?_]
        · exact hrm
        rcases h with h | h | h <;>
          exact out_ne_field (q.omega _ hmΩ) hct hta (by simp) (congrArg UScalar.val h.symm)
      have hmx : stA t ≠ maxA w := fun h =>
        out_ne_field (q.omega _ hmΩ) hct hta (K := 3328#u64) (by simp) (by rw [← stA_eq]; exact congrArg UScalar.val h)
      refine ⟨set_thread_state_run_wrA hta (by rw [hsc2]; exact hsc) (by rw [hsc2]; exact hrm2) hiq2
        (by rw [hsc2]; exact hma) (by rw [hsc2]; exact hmx), fun _ _ => ?_⟩
      have hscx : x.tcbSchedContext = some (scRenA m w) := by
        rw [hsx]; unfold optScA; rw [if_neg hsc]
      have ne : scRenA m w ≠ specPtr t := fun e => by rw [e, hk] at hysc; cases hysc
      refine schedulable_ofA (x := x3) (n := nsc) (by simp [setObjA]) rfl hscx (y := ysc) ?_ ?_ hnr
      · simpa [σ1, setObjA, Function.update_of_ne ne] using hysc
      · have := hact; simp [scActive, activeSc] at this; omega
    · have res1 : σ1.schedulerAction ≠ .resumeCurThread := res
      have a2 : L.actionW s2 ≠ 0#u64 := fun e => by
        have h := H2.sch.act
        rw [e] at h
        exact res1 (h.trans (by unfold actOfA; rfl))
      refine ⟨?_, fun _ h => absurd h res1⟩
      unfold sched.set_thread_state
      rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s2 t _)]
      simp only [bind_ok]
      refine schedule_tcb_pendingA _ _ ?_
      have hN : NodePlaced st H.tcbs s2 (L.cpu s2) := by
        have h := q.nodes _ q.cur
        have hnb : ∀ c, L.nodeBase s2 c = L.nodeBase s c := fun c => by simp [LawfulStore.nodeBase, w2.1]
        rw [w2.2.1]
        exact ⟨by rw [hnb]; exact h.align, by rw [hnb]; exact h.fits, fun u hu => by rw [hnb]; exact h.disj u hu⟩
      rw [act_wr_field (K := 3328#u64) hN hct hta (stA_eq t) (by simp) (by simp)]
      exact a2
  obtain ⟨eRun, hschd⟩ := key
  set s' := L.wr s2 (stA t) sched.TS_RUNNING with hs'
  have hset : setThreadState (Z := Unit) (specPtr t) .running σ1 = ({((), σ')}, False) :=
    setThreadState_eqA σ1 (specPtr t) x1 hk1 .running hschd
  -- the record
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have wAll : WritesIn st s s' (fun b => ScConsumedRegsA t b ∨ b = stA t) :=
    (w2.trans (writesIn_wr sA (v := sched.TS_RUNNING))).mono fun _ h => h
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := by
    refine wAll.mono fun b h => ?_
    rcases h with h | h
    · exact consumedRegs_stepNA J.sr.core.tcbs htZ h
    · rw [h]; exact stA_stepNA J.sr.core.tcbs htZ
  have tcbW : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 256 → K.val ≠ 264 → K.val ≠ 272 →
      K.val ≠ 3328 → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K h1 h2 h3 h4 h5 h6
    have hua := J.sr.core.tcbs u hu
    refine wAll.mem_eq (field_aligned hua h1 h2) fun h => ?_
    rcases h with (h | h | h) | h
    · exact field_ne hua hta h1 (by simp) (fun _ => by simpa using h3) h
    · exact field_ne hua hta h1 (by simp) (fun _ => by simpa using h4) h
    · exact field_ne hua hta h1 (by simp) (fun _ => by simpa using h5) h
    · rw [stA_eq] at h
      exact field_ne hua hta h1 (by simp) (fun _ => by simpa using h6) h
  have same : ∀ p, p ≠ specPtr t → σ'.kheap p = σ.kheap p := fun p e => by
    rw [e']; simp [setObjA, Function.update_of_ne e]
  have atT : σ'.kheap (specPtr t) = some (.tcb x3) := by rw [e']; simp [setObjA]
  have keepK : ∀ p ob, σ.kheap p = some ob → (∀ y, ob ≠ .tcb y) → σ'.kheap p = some ob := fun p ob h ho => by
    have e : p ≠ specPtr t := fun e => by rw [e, hk] at h; exact ho x (Option.some.inj h).symm
    rw [same p e]; exact h
  have backK : ∀ p ob, σ'.kheap p = some ob → (∀ y, ob ≠ .tcb y) → σ.kheap p = some ob := fun p ob h ho => by
    by_cases e : p = specPtr t
    · rw [e, atT] at h; exact absurd (Option.some.inj h).symm (ho x3)
    · rw [← same p e]; exact h
  have tcbK : ∀ p y, σ.kheap p = some (.tcb y) → ∃ y', σ'.kheap p = some (.tcb y') ∧
      y'.tcbSchedContext = y.tcbSchedContext ∧ y'.tcbFault = y.tcbFault ∧ y'.tcbIpcframe = y.tcbIpcframe ∧
      y'.tcbIpcBuffer = y.tcbIpcBuffer ∧ y'.tcbMcpriority = y.tcbMcpriority ∧ y'.tcbYieldTo = y.tcbYieldTo ∧ y'.tcbFlags = y.tcbFlags ∧
      (p ≠ specPtr t → y' = y) ∧ (p = specPtr t → y'.tcbState = .running) := by
    intro p y hy
    by_cases e : p = specPtr t
    · rw [e, hk] at hy; cases hy
      exact ⟨x3, e ▸ atT, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd e h, fun _ => rfl⟩
    · exact ⟨y, by rw [same p e]; exact hy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => absurd h e⟩
  have HS : SpecSchedA σ σ' :=
    { kh := fun p => by
        by_cases e : p = specPtr t
        · refine Or.inr (Or.inl ⟨x, x3, e ▸ hk, e ▸ atT, ⟨rfl, rfl, rfl⟩⟩)
        · exact Or.inl (same p e)
      irqS := by rw [e']; rfl
      irqN := by rw [e']; rfl
      asid := by rw [e']; rfl
      vcur := by rw [e']; rfl
      cdt := by rw [e']; rfl
      orig := by rw [e']; rfl }
  have SSz : SSzA σ σ' := fun p y k h => ⟨y, backK p _ h (fun _ e => by cases e)⟩
  have K : IpcKeepA σ σ' :=
    ⟨fun p y h => by
        obtain ⟨y', h', -, f, g1, g2, g3, g4, g5, -⟩ := tcbK p y h
        exact ⟨y', h', f, g1, g2, g3, ⟨g4, g5⟩⟩,
      fun p y k h => ⟨y, k, keepK p _ h (fun _ e => by cases e), rfl⟩,
      fun p y k h => ⟨y, k, backK p _ h (fun _ e => by cases e), rfl⟩⟩
  obtain ⟨sysl, symL, bxi', userOK, j7⟩ := fin σ' eRun
  have T2 : StEqA Z.T (L.mem s2) σ1 := fun u hu y hy => (V2.ep.at_tcb hu hy).st
  obtain ⟨Q2, R2, H2⟩ := id V2.rel
  have sr : SchedSRA st { Z with Q := Q2, R := R2 } m κ s' σ' := by
    have hvn : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
    have h := sc_set_runnable_stateA (Z := { Z with Q := Q2, R := R2 }) H2 T2 htZ hk1
      (show runnable x1.tcbState = true by simp [x1, hr, runnable]) (ts := .running) rfl hvn
    rw [eRun, WP.spec_ok] at h
    obtain ⟨τ, hτ, Hs, -, -, -⟩ := h
    have e : τ = σ' := by
      rw [hset] at hτ
      exact ((Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hτ))).2).symm
    rw [e] at Hs
    exact Hs
  have V2ep := V2.ep
  have views : EpStateRel Z.T E Rp Bf (L.mem s') σ' ∧ NtfnStateRel N Z.T (L.mem s') σ' := by
    have notQ : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
      intro e he z hz hq
      obtain ⟨z', hz', rel⟩ := V2.ep.ep e he
      rw [hz] at hz'
      obtain rfl := KernelObject.endpoint.inj (Option.some.inj hz')
      obtain ⟨qs, _, hqs, members⟩ := rel.queue
      rw [hqs, List.mem_map] at hq
      obtain ⟨u, hu, hEq⟩ := hq
      have eu : u = t := specPtr_inj hEq
      subst u
      have state := (members t hu).2
      rw [(V2.ep.at_tcb htZ hk1).st] at state
      simp [x1, hr] at state
      exact absurd state (by decide)
    have code : sched.TS_RUNNING.val = Notif.tsCode .running := by rw [ts_vals.1]; rfl
    have eσ : Notif.updK σ1 (specPtr t) (.tcb { x1 with tcbState := .running }) = σ' := rfl
    refine ⟨?_, ?_⟩
    · have h := (Endp.write_state_rel J.iplaced.e s2 σ1 V2.ep htZ hk1 notQ .running (by decide) _ code).1
      rw [eσ] at h; exact h
    · obtain ⟨writes, kept⟩ := Notif.twr_wr (st := st) J.iplaced.n htZ (K := 3328#u64) (Or.inl rfl) s2
        sched.TS_RUNNING
      rw [← stA_eq] at writes kept
      have nt := V2.ntfn.at_tcb htZ hk1
      have h : NtfnStateRel N Z.T (L.mem s') (Notif.updK σ1 (specPtr t) (.tcb { x1 with tcbState := .running })) := by
        refine V2.ntfn.upd_tcb htZ _ writes.ntfn writes.tcb writes.links (Or.inl ?_) ?_
        · intro q hq z hz hm
          obtain ⟨z', hz', rel⟩ := V2.ntfn.ntfn q hq
          rw [hz] at hz'
          obtain rfl := KernelObject.notification.inj (Option.some.inj hz')
          have blocked := (rel.obj.blocked hm).2.1
          rw [nt.st] at blocked
          simp [x1, hr] at blocked
          exact absurd blocked (by decide)
        · refine ⟨?_, (fun _ h => by cases h), ?_, ?_⟩
          · rw [L.mem_wr_same (Notif.foot_st J.iplaced.n htZ).1]; exact code
          · show (L.mem s' (Notif.badgeRegA t)).bv = Notif.badgeOf x1
            rw [Notif.badgeRegA_eq, kept _ (by simp) (by simp) (by simp), ← Notif.badgeRegA_eq]
            exact nt.badge
          · show (L.mem s' (prioA t)).val = x1.tcbPriority.toNat
            rw [Notif.prioA_eq', kept _ (by simp) (by simp) (by simp), ← Notif.prioA_eq']
            exact nt.prio
      exact h
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine V2.stk.frame (fun r hr' => ?_) (fun c _ y k h => ⟨y, k, ?_, rfl⟩) (fun r _ x' h => ⟨x', ?_, rfl⟩)
    · have hr3 := J.iplaced.e.rep r hr'
      have hdis := J.iplaced.e.rt r hr' t htZ
      have key : ∀ o : U64, o.val = 8 ∨ o.val = 16 → L.mem s' (wa r o) = L.mem s2 (wa r o) := by
        intro o ho
        have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine mem_wr_ne' sA (by unfold Aligned; rw [hv]; omega) ?_
        intro e
        have ev := congrArg UScalar.val e
        rw [stA_eq, Notif.tfield_val hta (by decide : (3328#u64 : U64).val < 4096), hv] at ev
        simp at ev
        omega
      exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
    · have e : scNameA m c ≠ specPtr t := fun e => by rw [e, hk1] at h; cases h
      rw [same _ e]
      simpa [σ1, setObjA, Function.update_of_ne e] using h
    · have e : specPtr r ≠ specPtr t := fun e => by
        rw [show σ'.kheap (specPtr r) = some (.tcb x3) by rw [e]; exact atT] at h; cases h
      rw [same _ e] at h
      simpa [σ1, setObjA, Function.update_of_ne e] using h
  have hni : specPtr t ≠ σ.idleThread := fun e => by
    obtain ⟨y, hy, hs⟩ := J.sinv.idleTcb
    rw [← e, hk] at hy; cases hy
    rw [hr] at hs; cases hs
  have sinv : SInvXA σ' m n := by
    have h1 : SInvXA σ1 m n := by
      have same1 : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p e => by
        simp [σ1, setObjA, Function.update_of_ne e]
      refine J.sinv.of_fr
        { tcb := fun p y h => ?_, tcb' := fun p y h => ?_, sc := fun p y k => ?_, cur := rfl, idle := rfl, csc := rfl,
          rq := rfl, rls := rfl, act := rfl, time := rfl, cons := rfl } (J.sinv.irqN.updTcbA hk rfl)
      · by_cases e : p = specPtr t
        · rw [e, hk] at h; cases h
          exact ⟨x1, e ▸ hk1, rfl, rfl, rfl⟩
        · exact ⟨y, by rw [same1 p e]; exact h, rfl, rfl, rfl⟩
      · by_cases e : p = specPtr t
        · rw [e, hk1] at h; cases h
          exact ⟨x, e ▸ hk, rfl, rfl, rfl⟩
        · exact ⟨y, by rw [← same1 p e]; exact h, rfl, rfl, rfl⟩
      · by_cases e : p = specPtr t
        · rw [e, hk1, hk]
          constructor <;> intro h <;> cases h
        · rw [same1 p e]
    exact h1.restartA hk1 hni (ts := .running) rfl (fun h => by cases h) (by by_contra hf; have := J.sinv.faultSt.faultNotRun _ x hk hf; rw [hr] at this; exact absurd this (by decide))
  have sidle : SIdleA σ' m n := by
    have hidle : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
      obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc
      rw [e, hk] at hy; cases hy
      rw [hr] at hs; cases hs
    refine
      { f3 := fun c hc => by
          obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc
          exact ⟨y, by rw [same _ (hidle c hc)]; exact hy, hs⟩
        f4 := fun y k h => J.sidle.f4 y k (backK _ _ h (fun _ e => by cases e))
        f5 := fun p y k h he => J.sidle.f5 p y k (backK _ _ h (fun _ e => by cases e)) (by rw [e'] at he; exact he)
        f6 := J.sidle.f6.of_eq fun sl => by
          unfold specCapAtA
          by_cases e : sl.1 = specPtr t
          · rw [e, atT, hk]
            try rfl
          · rw [same _ e]
        f7 := fun y k h => J.sidle.f7 y k (backK _ _ h (fun _ e => by cases e))
        idleSlot := fun c hc => by
          have h0 := J.sidle.idleSlot c hc
          unfold vtCapA at h0 ⊢
          rw [same _ (hidle c hc)]; exact h0
        idleBound := fun c hc => by
          have h0 := J.sidle.idleBound c hc
          unfold vcpuOfA at h0 ⊢
          rw [same _ (hidle c hc)]; exact h0 }
  have runVcpu : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have rvw : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) :=
      tcbW u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [rvw] at h0
    have ne : u ≠ t := fun e => by
      have h1 := J.runVcpu u hu h0
      have code := (J.ep.at_tcb htZ hk).st
      rw [hr] at code
      rw [e] at h1
      rw [h1] at code
      simp [sched.TS_RUNNING_VM] at code
      exact absurd code (by decide)
    have hs : L.mem s' (stA u) = L.mem s (stA u) := by
      have hua := J.sr.core.tcbs u hu
      rw [stA_eq]
      refine wAll.mem_eq (field_aligned hua (by simp) (by simp)) fun h => ?_
      rcases h with (h | h | h) | h
      · exact field_ne hua hta (by simp) (by simp) (fun e => absurd e ne) h
      · exact field_ne hua hta (by simp) (by simp) (fun e => absurd e ne) h
      · exact field_ne hua hta (by simp) (by simp) (fun e => absurd e ne) h
      · rw [stA_eq] at h
        exact field_ne hua hta (by simp) (by simp) (fun e => absurd e ne) h
    rw [hs]
    exact J.runVcpu u hu h0
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    have tb : ∀ u ∈ Z.T, L.mem s' (tBlockA u) = L.mem s (tBlockA u) := fun u hu =>
      tcbW u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have old : ∀ u, ∀ y, σ'.kheap (specPtr u) = some (.tcb y) → y.tcbState ≠ .running →
        σ.kheap (specPtr u) = some (.tcb y) := fun u y h hn => by
      by_cases e : specPtr u = specPtr t
      · rw [e, atT] at h; cases h; exact absurd rfl hn
      · rw [← same _ e]; exact h
    refine ⟨fun u hu y h e hb => ?_, fun u hu y h p hb => ?_⟩
    · have hn : y.tcbState ≠ .running := fun h' => by rw [h'] at hb; cases hb
      obtain ⟨c, z, hz, hm⟩ := J.blkQ.ep u hu y (old u y h hn) e hb
      exact ⟨by rw [tb u hu]; exact c, z, keepK _ _ hz (fun _ e => by cases e), hm⟩
    · have hn : y.tcbState ≠ .running := fun h' => by rw [h'] at hb; cases hb
      obtain ⟨c, z, l, hz, hl, hm⟩ := J.blkQ.ntfn u hu y (old u y h hn) p hb
      exact ⟨by rw [tb u hu]; exact c, z, l, keepK _ _ hz (fun _ e => by cases e), hl, hm⟩
  have sv : SchedValidA σ' := by
    have sc : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, act⟩ =>
      ⟨y, k, keepK p _ e (fun _ h => by cases h), act⟩
    have tcbAct : ∀ u, (∃ y c, σ.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ c) →
        ∃ y c, σ'.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ' c :=
      fun u ⟨y, c, h, es, act⟩ => by
        obtain ⟨y', h', es', -⟩ := tcbK u y h
        exact ⟨y', c, h', es'.trans es, sc _ act⟩
    have hq : σ'.readyQueues = σ.readyQueues := by rw [e']; rfl
    have hrl : σ'.releaseQueue = σ.releaseQueue := by rw [e']; rfl
    have hact : σ'.schedulerAction = σ.schedulerAction := by rw [e']; rfl
    have hc : σ'.curThread = σ.curThread := by rw [e']; rfl
    have hi : σ'.idleThread = σ.idleThread := by rw [e']; rfl
    refine ⟨fun d p u hm => ?_, fun e1 e2 => ?_, fun u y c e1 e2 e3 => ?_, fun u hu => ?_⟩
    · rw [hq] at hm
      obtain ⟨act, nr⟩ := J.schedValid.rq d p u hm
      exact ⟨tcbAct u act, by rw [hrl]; exact nr⟩
    · rw [hact] at e1
      rw [hc, hi] at e2
      obtain ⟨act, nr⟩ := J.schedValid.act e1 e2
      rw [hc, hrl]
      exact ⟨tcbAct _ act, nr⟩
    · by_cases h : u = specPtr t
      · rw [h, atT] at e1; cases e1; simp [x3, BlockedTsA] at e2
      · rw [same u h] at e1
        exact sc _ (J.schedValid.blk u y c e1 e2 e3)
    · rw [hrl] at hu
      exact tcbAct u (J.schedValid.rls u hu)
  refine ⟨eRun, σ', hset, e', Q2, R2, ?_⟩
  exact J.of_ipcStepA (Q := Q2) (Rl := R2) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz
    (by rw [e']; exact QKeepA.upd hk (QObjA.ofTcb rfl))
    (by rw [e']; rfl) (fun _ _ => rfl) bxi' sysl symL userOK
    j7 sr views.1 views.2 reply K
    (fun u hu O h h8 => tcbW u hu O (by omega) h8 (by omega) (by omega) (by omega) (by omega))
    sinv sidle runVcpu blkQ sv

end

section
variable {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **The body-end facts across the success epilogue**: the current thread goes from `Restart` to `Running` (its
register context free), nothing else changes. -/
theorem Sched.BodyOKA.runA (B : BodyOKA σ m) {x : Fl4SpecA64.Tcb} (hk : σ.kheap σ.curThread = some (.tcb x))
    (hr : x.tcbState = .restart) {uc : Fl4SpecA64.UserContext}
    (e : σ' = setObjA σ σ.curThread
      (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc }, tcbState := .running })) : BodyOKA σ' m := by
  set y : Fl4SpecA64.Tcb := { x with tcbArch := { x.tcbArch with tcbContext := uc }, tcbState := .running } with hy
  subst e
  have sc : ∀ p y' k, (setObjA σ σ.curThread (.tcb y)).kheap p = some (.schedContext y' k) ↔
      σ.kheap p = some (.schedContext y' k) := fun p y' k => by
    by_cases h : p = σ.curThread
    · subst h; simp [setObjA, hk]
    · simp [setObjA, Function.update_of_ne h]
  have sched : ∀ u, schedulable u (setObjA σ σ.curThread (.tcb y)) = schedulable u σ := fun u => by
    have a : Fl4Spec.optMap (tcbsOf (setObjA σ σ.curThread (.tcb y))) Fl4SpecA64.Tcb.tcbSchedContext =
        Fl4Spec.optMap (tcbsOf σ) Fl4SpecA64.Tcb.tcbSchedContext := by
      funext p
      by_cases h : p = σ.curThread
      · subst h; simp [tcbsOf, tcbsOfKh, Fl4Spec.optMap, setObjA, hk, tcbOf, y]
      · simp [tcbsOf, tcbsOfKh, Fl4Spec.optMap, setObjA, Function.update_of_ne h]
    have b : scsOf (setObjA σ σ.curThread (.tcb y)) = scsOf σ := by
      funext p
      by_cases h : p = σ.curThread
      · subst h; simp [scsOf, scsOfKh, Fl4Spec.optMap, setObjA, hk, scOf]
      · simp [scsOf, scsOfKh, Fl4Spec.optMap, setObjA, Function.update_of_ne h]
    have c : Fl4Spec.optPred (fun q => Fl4SpecA64.runnable q = true)
          (Fl4Spec.optMapSome (tcbsOf (setObjA σ σ.curThread (.tcb y))) Fl4SpecA64.Tcb.tcbState) u =
        Fl4Spec.optPred (fun q => Fl4SpecA64.runnable q = true)
          (Fl4Spec.optMapSome (tcbsOf σ) Fl4SpecA64.Tcb.tcbState) u := by
      by_cases h : u = σ.curThread
      · subst h
        simp [Fl4Spec.optPred, Fl4Spec.optMapSome, tcbsOf, tcbsOfKh, Fl4Spec.optMap, setObjA, hk, tcbOf, y, hr,
          Fl4SpecA64.runnable]
      · simp [Fl4Spec.optPred, Fl4Spec.optMapSome, tcbsOf, tcbsOfKh, Fl4Spec.optMap, setObjA, Function.update_of_ne h]
    unfold schedulable
    rw [a, b]
    exact decide_eq_decide.2 (and_congr (Iff.of_eq c) Iff.rfl)
  refine ⟨⟨B.validTime, fun y' k h c g => ?_, fun _ z hz => ?_⟩, fun u h => ?_, B.scNotIdle,
    fun y' k h => B.owner y' k ((sc _ _ _).1 h)⟩
  · have h0 := (sc _ _ _).1 h
    obtain ⟨r, o⟩ := B.budget y' k h0 c g
    constructor
    · intro z j hz; exact r z j ((sc _ _ _).1 hz)
    · intro hp z j hz; exact o hp z j ((sc _ _ _).1 hz)
  · have : (setObjA σ σ.curThread (.tcb y)).kheap σ.curThread = some (.tcb y) := by simp [setObjA]
    change (setObjA σ σ.curThread (.tcb y)).kheap σ.curThread = some (.tcb z) at hz
    rw [this] at hz
    cases hz
    exact Or.inl rfl
  · rw [sched]; exact B.sw u h

end

end

end Fl4ProofsA64.P3
