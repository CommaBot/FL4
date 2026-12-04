/-
P3 (aarch64, A64-P3 Lift 1a): **the one-word reply at record level** (reusable: `ARMPageGetAddress`,
`ARMPageTestAndClearAccessed`, and every other one-result reply such as SC `Consumed` and the TCB reads).

`vspace.reply1` on the current thread, runnable (restarted, or still running as in
`ARMPageTestAndClearAccessed`): for a call, the three register words (badge `x0 := 0`,
`MR0 := v`, the message info), then `set_thread_state Running`. **`JStage3A.replyOneA`**: the spec's
`when call (replyFromKernel ct (0, [v]))` then `set_thread_state ct Running` has that outcome and `JStage3A` holds at
it. The caller supplies the facts the heap-keeping decode arms get from `decodeFinA` at the final state (`SysL`,
`SymL`, `UserOK`, `J7A`); `BXI` comes from `vcpu.reply1.dfKn`.

Named premises: none (those of `fin`'s producer).
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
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
import Fl4ProofsA64.P3.Stage3LiftBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- The caller's user context after the (possible) one-word reply. -/
def replyUcA (call : Bool) (x : Fl4SpecA64.Tcb) (v : U64) : Fl4SpecA64.UserContext :=
  if call then replyCtxA x v.bv else x.tcbArch.tcbContext

/-- The register writes of `vspace.reply1`: a call writes `x0`, `x2` (MR0) and `x1` (message info) and keeps the
merged views, with the caller's context the spec reply's. -/
theorem reply1_regs_viewsA {s : S} {σ : Fl4SpecA64.State Unit}
    (hP : IPlacedA N Z.T E Rp Bf) (P : IpcSchedPlacementA Z.th N E Rp Bf)
    (V : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ) {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (call : Bool) (v : U64) :
    ∃ s2, (if call then do
        let buf ← msg.lookup_ipc_buffer st s true t
        let s2 ← obj.Tcb.set_reg st t s layout.reg.BADGE 0#u64
        let (n, s3) ← msg.set_mr st s2 t buf 0#u64 v
        let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 n
        msg.set_msg_info st s3 t mi
      else ok s) = ok s2 ∧
      TcbIpcViewsA st Z m κ N E Rp Bf stack s2
        (setObjA σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := replyUcA call x v } })) ∧
      WritesIn st s s2 (ScConsumedRegsA t) := by
  have hta := hP.n.tcb t ht
  cases call with
  | false =>
    refine ⟨s, rfl, ?_, WritesIn.refl _ _⟩
    have e : setObjA σ (specPtr t) (.tcb { x with tcbArch := { x.tcbArch with tcbContext := replyUcA false x v } }) =
        σ := by
      show { σ with kheap := Function.update σ.kheap (specPtr t) (some (.tcb x)) } = σ
      rw [← hk, Function.update_eq_self]
    rw [e]; exact V
  | true =>
    obtain ⟨buf, hbuf, -⟩ := spec_existsA (P0.msg.lookup_ipc_buffer.p0 st s true t L.total)
    obtain ⟨mi, hmi, hmiv⟩ := spec_existsA (to_word_specA 0#u64 1#u64 (by simp))
    have eB : layout.reg.BADGE = regIdxA .x0 := by simp [layout.reg.BADGE, layout.reg.X0, regIdxA]
    have eX2 : layout.reg.X2 = regIdxA .x2 := by simp [layout.reg.X2, regIdxA]
    have V1 := tcbRegWrite_viewsA hP P V ht hk .x0 0#u64
    set x1 := Notif.setReg x .x0 (0#u64 : U64).bv with hx1
    have h1 : (Notif.updK σ (specPtr t) (.tcb x1)).kheap (specPtr t) = some (.tcb x1) := by
      simp [Notif.updK]
    have V2 := tcbRegWrite_viewsA hP P V1 ht h1 .x2 v
    set x2 := Notif.setReg x1 .x2 v.bv with hx2
    have h2 : (Notif.updK (Notif.updK σ (specPtr t) (.tcb x1)) (specPtr t) (.tcb x2)).kheap (specPtr t) =
        some (.tcb x2) := by simp [Notif.updK]
    have V3 := tcbRegWrite_viewsA hP P V2 ht h2 Fl4SpecA64.msg_info_register mi
    set x3 := Notif.setReg x2 Fl4SpecA64.msg_info_register mi.bv with hx3
    have ex : x3 = { x with tcbArch := { x.tcbArch with tcbContext := replyUcA true x v } } := by
      have hmi' : mi.bv = messageInfoToData ⟨natToLen 1, 0, 0, 0⟩ := by
        have z : (U64.bv 0#u64 &&& mask msgLabelBits) = 0 := by
          have z0 : U64.bv 0#u64 = 0#64 := rfl
          rw [z0]; simp
        rw [hmiv, z]; rfl
      have hl : natToLen (min msg_registers.length [v.bv].length) = natToLen 1 ∧
          natToLen (min [v.bv].length msgMaxLength) = natToLen 1 := by constructor <;> rfl
      have htake : msg_registers.take [v.bv].length = [Register.x2] := by rfl
      have regs : Function.update (Function.update (Function.update x.tcbArch.tcbContext.userRegs .x0
            (0#u64 : U64).bv) .x2 v.bv) Fl4SpecA64.msg_info_register mi.bv =
          (replyCtxA x v.bv).userRegs := by
        unfold replyCtxA
        dsimp only
        refine congrArg₂ (fun f b => Function.update f Fl4SpecA64.msg_info_register b) ?_ ?_
        · funext r
          rw [htake]
          by_cases e : r = .x2
          · subst e; simp [theIndex, msg_registers, msgRegisters, Register.x2ToX5]; rfl
          · rw [Function.update_of_ne e, if_neg (by simpa using e)]
            rfl
        · rw [hmi']
          split <;> (try split) <;> first | rw [hl.1] | rw [hl.2]
      have fpu : (replyCtxA x v.bv).userFpuState = x.tcbArch.tcbContext.userFpuState := rfl
      have uc : replyCtxA x v.bv = ⟨x.tcbArch.tcbContext.userFpuState, (replyCtxA x v.bv).userRegs⟩ := by
        rw [← fpu]
      unfold replyUcA
      rw [if_pos rfl, uc, ← regs]
      rfl
    have eσ : Notif.updK (Notif.updK (Notif.updK σ (specPtr t) (.tcb x1)) (specPtr t) (.tcb x2)) (specPtr t)
        (.tcb x3) = setObjA σ (specPtr t)
          (.tcb { x with tcbArch := { x.tcbArch with tcbContext := replyUcA true x v } }) := by
      rw [← ex]
      unfold Notif.updK setObjA
      simp only [Function.update_idem]
    rw [eσ] at V3
    refine ⟨_, ?_, V3, ?_⟩
    · simp only [↓reduceIte, hbuf, bind_ok, eB, ut_set_regA]
      unfold msg.set_mr
      rw [if_pos (show (0#u64 : U64) < msg.N_MSG_REGISTERS by simp [msg.N_MSG_REGISTERS])]
      simp only [msg.msg_register, ↓reduceIte, bind_ok, eX2, ut_set_regA, lift]
      unfold msginfo.MessageInfo.new msg.set_msg_info
      have e1 : core.num.U64.wrapping_add 0#u64 1#u64 = 1#u64 := by
        apply UScalar.eq_of_val_eq
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
      simp only [bind_ok, e1]
      rw [← regIdxA_msgInfo]
      change (msginfo.MessageInfo.to_word
          { label := 0#u64, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := 1#u64 } >>= fun i =>
        obj.Tcb.set_reg st t (L.wr (L.wr s (Endp.regA t (regIdxA .x0)) 0#u64) (Endp.regA t (regIdxA .x2)) v)
          (regIdxA Fl4SpecA64.msg_info_register) i) = _
      rw [hmi, bind_tc_ok]
      exact ut_set_regA _ _ _ _
    · have w : ∀ (s0 : S) (r : Fl4SpecA64.Register) (w : U64) (K : U64), (regIdxA r).val < 37 →
          K.val = 256 + 8 * (regIdxA r).val → WritesIn st s0 (L.wr s0 (Endp.regA t (regIdxA r)) w) (· = wa t K) := by
        intro s0 r w K hr hK
        have e : Endp.regA t (regIdxA r) = wa t K := by
          apply UScalar.eq_of_val_eq
          rw [regA_val hta hr, field_val hta (by omega)]
          omega
        rw [e]
        exact writesIn_wr (field_aligned hta (by omega) (by omega))
      have w0 := w s .x0 0#u64 256#u64 (regIdxA_lt _) (by simp [regIdxA])
      have w2 := w (L.wr s (Endp.regA t (regIdxA .x0)) 0#u64) .x2 v 272#u64 (regIdxA_lt _) (by simp [regIdxA])
      have w1 := w (L.wr (L.wr s (Endp.regA t (regIdxA .x0)) 0#u64) (Endp.regA t (regIdxA .x2)) v)
        Fl4SpecA64.msg_info_register mi 264#u64 (regIdxA_lt _)
        (by rw [regIdxA_msgInfo]; simp [layout.reg.MSG_INFO, layout.reg.X1])
      refine (w0.trans (w2.trans w1)).mono fun b h => ?_
      rcases h with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)

/-- **The one-word reply at record level** (module docstring). -/
theorem JStage3A.replyOneA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {x : Fl4SpecA64.Tcb} (hx : σ.kheap σ.curThread = some (.tcb x)) (hxs : x.tcbState = .restart ∨ x.tcbState = .running)
    (hsc : L.mem s (scA (L.curW s)) ≠ 0#u64) (hac : L.mem s (scA (L.curW s)) ∈ Ac)
    (hiq : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64)
    (hrq : σ.curThread ∉ σ.releaseQueue)
    (call : Bool) (v : U64)
    (fin : ∀ s', vspace.reply1 st s (L.curW s) call v = ok s' → ∀ σX : Fl4SpecA64.State Unit,
      SysL st H Z.Cs OS ia ie s' ∧ SymL st H Z.Cs s' ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' ∧
        J7A st (J7R2A st ar nA) Z H OS s' σX m) :
    vspace.reply1 st s (L.curW s) call v ⦃ s' => ∃ σ',
      ((), σ') ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [v.bv]))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ).1 ∧ ReplyShapeA σ σ' x ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s' a σ' m ⦄ := by
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  generalize ht : L.curW s = t at *
  have htZ : t ∈ Z.T := ht ▸ J.sr.curT
  have hta : TcbAddr t := J.sr.core.tcbs t htZ
  have hk : σ.kheap (specPtr t) = some (.tcb x) := ct ▸ hx
  have PE := J.iplaced
  have hr : runnable x.tcbState = true := by rcases hxs with e0 | e0 <;> rw [e0] <;> rfl
  have hrun0 : Runnable (L.mem s (stA t)) :=
    (runnable_iffA (show (L.mem s (stA t)).val = tsCodeA x.tcbState from (J.ep.at_tcb htZ hk).st)).2 hr
  have hbx := J.sys.ent.bxi
  obtain ⟨-, -, hX, -, hS⟩ := hbx
  have q := J.sq
  have hct : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  set w := L.mem s (scA t) with hw
  have hwC : w ∈ Z.C := J.j.1.rest.scMem t htZ hsc
  have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
  have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 hac
  have hmΩ : maxA w ∈ H.omega := hS.sub _ (hS.all _ hwH).2.1
  have hma : Aligned (maxA w) := (q.omega _ hmΩ).1
  -- the register writes
  have V : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ :=
    ⟨⟨Z.Q, Z.R, J.sr⟩, J.ntfn, J.ep, J.reply, J.mcp, J.yieldRel⟩
  obtain ⟨s2, e2, V2, w2⟩ := reply1_regs_viewsA J.iplaced J.ipcPlace V htZ hk call v
  set uc := replyUcA call x v with huc
  set x1 : Fl4SpecA64.Tcb := { x with tcbArch := { x.tcbArch with tcbContext := uc } } with hx1
  set σ1 := setObjA σ (specPtr t) (.tcb x1) with hσ1
  set x3 : Fl4SpecA64.Tcb := { x1 with tcbState := .running } with hx3
  set σ' := stUpdA σ1 (specPtr t) x1 .running with hσ'
  have hk1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1, setObjA]
  have e' : σ' = setObjA σ (specPtr t) (.tcb x3) := by
    simp only [σ', σ1, stUpdA, setObjA, Function.update_idem, x3]
  -- the thread's words after the register writes
  have far : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 256 → K.val ≠ 264 → K.val ≠ 272 →
      L.mem s2 (wa t K) = L.mem s (wa t K) := by
    intro K h1 h2 h3 h4 h5
    refine w2.mem_eq (field_aligned hta h1 h2) fun h => ?_
    rcases h with h | h | h
    · exact field_ne hta hta h1 (by simp) (fun _ => by simpa using h3) h
    · exact field_ne hta hta h1 (by simp) (fun _ => by simpa using h4) h
    · exact field_ne hta hta h1 (by simp) (fun _ => by simpa using h5) h
  have hsc2 : L.mem s2 (scA t) = w := far 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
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
  -- the state write
  have eRun : sched.set_thread_state st s2 t sched.TS_RUNNING = ok (L.wr s2 (stA t) sched.TS_RUNNING) :=
    set_thread_state_run_wrA hta (by rw [hsc2]; exact hsc) (by rw [hsc2]; exact hrm2) hiq2
      (by rw [hsc2]; exact hma) (by rw [hsc2]; exact hmx)
  set s' := L.wr s2 (stA t) sched.TS_RUNNING with hs'
  have eProg : vspace.reply1 st s t call v = ok s' := by
    unfold vspace.reply1
    rw [e2, bind_ok, eRun]
  rw [eProg, WP.spec_ok]
  -- the spec run
  have hscx : x.tcbSchedContext = some (scRenA m w) := by
    obtain ⟨y, hy, -, hsx⟩ := J.j.1.sch.tcb t htZ
    rw [hk] at hy; cases hy
    rw [hsx]; unfold optScA; rw [← hw, if_neg hsc]
  obtain ⟨ysc, nsc, hysc, hpos⟩ : ∃ y k, σ.kheap (scRenA m w) = some (.schedContext y k) ∧ 0 < y.scRefillMax := by
    obtain ⟨y, k, ey, eyr⟩ := J.j.1.rest.refillMax w hwC
    refine ⟨y, k, ey, ?_⟩
    rw [eyr]
    have e3 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e3] at hrm
    exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
  have hne : scRenA m w ≠ specPtr t := fun e => by rw [e, hk] at hysc; cases hysc
  have sched1 : schedulable (specPtr t) (setObjA σ1 (specPtr t) (.tcb x3)) = true := by
    refine schedulable_ofA (x := x3) (n := nsc) (by simp [setObjA]) rfl hscx (y := ysc) ?_ hpos (ct ▸ hrq)
    simpa [σ1, setObjA, Function.update_of_ne hne] using hysc
  have hsch : ∀ uc', specPtr t = σ.curThread → σ.schedulerAction = .resumeCurThread →
      schedulable (specPtr t) (setObjA σ (specPtr t)
        (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })) = true := fun uc' _ _ => by
    refine schedulable_ofA (x := { x with tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })
      (n := nsc) (by simp [setObjA]) rfl hscx (y := ysc) ?_ hpos (ct ▸ hrq)
    simpa [setObjA, Function.update_of_ne hne] using hysc
  have hrun := replyRun_oneA (σ := σ) hk call v.bv hsch
  have hset : setThreadState (Z := Unit) (specPtr t) .running σ1 = ({((), σ')}, False) :=
    setThreadState_eqA σ1 (specPtr t) x1 hk1 .running (fun _ _ => sched1)
  have hmem : ((), σ') ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [v.bv]))
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ).1 := by
    rw [ct, hrun]
    refine Set.mem_singleton_iff.2 (Prod.ext rfl ?_)
    rw [e']
    cases call <;>
      simp only [stUpdA, setObjA, ctxUpdA, Function.update_idem, x3, x1, uc, replyUcA, Bool.false_eq_true,
        ↓reduceIte]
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
  have hbx2 : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have hnb : ¬ BlockedR (L.mem s (stA t)) := nbr_runnable hrun0
    have h0 := Fl4ProofsA64.P1.W7.R.ST.vcpu.reply1.dfKn (Ko := ∅) (BXI.blk J.sys.ent.bxi) hct hnb call v
    rw [← vspace.reply1_eq, eProg, WP.spec_ok] at h0
    exact h0.2
  obtain ⟨sysl, symL, userOK, j7⟩ := fin s' eProg σ'
  have T2 : StEqA Z.T (L.mem s2) σ1 := fun u hu y hy => (V2.ep.at_tcb hu hy).st
  obtain ⟨Q2, R2, H2⟩ := id V2.rel
  have sr : SchedSRA st { Z with Q := Q2, R := R2 } m κ s' σ' := by
    have hvn : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
    have h := sc_set_runnable_stateA (Z := { Z with Q := Q2, R := R2 }) H2 T2 htZ hk1
      (show runnable x1.tcbState = true from hr) (ts := .running) rfl hvn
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
      rcases hxs with e0 | e0 <;> simp [x1, e0] at state <;> exact absurd state (by decide)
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
          rcases hxs with e0 | e0 <;> simp [x1, e0] at blocked <;> exact absurd blocked (by decide)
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
    rcases hxs with e0 | e0 <;> rw [e0] at hs <;> cases hs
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
    exact h1.restartA hk1 hni (ts := .running) rfl (fun h => by cases h) (by by_contra hf; have := J.sinv.faultSt.faultNotRun _ x hk hf; rw [this] at hr; cases hr)
  have sidle : SIdleA σ' m n := by
    have hidle : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
      obtain ⟨y, hy, hs⟩ := J.sidle.f3 c hc
      rw [e, hk] at hy; cases hy
      rcases hxs with e0 | e0 <;> rw [e0] at hs <;> cases hs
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
      rw [e] at h1
      rw [h1] at code
      have h8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
      rw [h8] at code
      rcases hxs with e0 | e0 <;> rw [e0] at code <;> exact absurd code (by decide)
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
  have Qk : QKeepA σ σ' := by
    rw [e']; exact QKeepA.upd hk (QObjA.ofTcb rfl)
  refine ⟨σ', hmem, ⟨replyUcA call x v, by rw [ct]; exact e'⟩, Q2, R2, ?_⟩
  exact J.of_ipcStepA (Q := Q2) (Rl := R2) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qk
    (by rw [e']; rfl) (fun _ _ => rfl) (BlkOK.bxi hbx2) sysl symL userOK
    j7 sr views.1 views.2 reply K
    (fun u hu O h h8 => tcbW u hu O (by omega) h8 (by omega) (by omega) (by omega) (by omega))
    sinv sidle runVcpu blkQ sv

end

end

end Fl4ProofsA64.P3
