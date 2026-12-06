/-
P3 (aarch64, A64-P3 S3 gen 40, Architect 10:07Z Step 3a): **unified `ArchTopPostA` and the reply-aware frame
invocations** — `ARMPageGetAddress` (label 57) and `ARMPageTestAndClearAccessed` (label 56).

* **`ArchTopPostA`**: unified arch top postcondition covering all three outcome shapes:
  - error (`VsErrRelA`, unchanged state),
  - fixed-`Z` or CDT/pool-extending no-reply (`∃ Z', JAtZAX AR Z' s' a' σ2 m ∧ TreeA ... ∧ CarryA`),
  - fixed-`Z` reply-aware (`∃ σ3, ((), σ3) ∈ (NonDet.when calling (replyFromKernel ...) >>= setThreadState .running) σ2 ∧ ...`).
  **`ArchTopPostA.of_vsTopA`** embeds `VsTopPostA`.
* **`reply1_jA`**: FL4's `vspace.reply1 st s t call v` (writing `BADGE`, `X2`, `MSG_INFO` registers when `call = true`,
  then `set_thread_state t TS_RUNNING`) refines `NonDet.when call (replyFromKernel σ.curThread (0, [v.bv])) >>=
  setThreadState σ.curThread .running`, preserving `JAtZAX`, `TreeA` and `CarryA`.
* **`page_get_addr_jA`** (label 57, `ARMPageGetAddress`): FL4's `decode_frame` at `ARMPageGetAddress` refines
  `fl4ArchDecodeInvocation` (both plain and Stage-2 frames) on `ArchTopPostA`.
* **`pteRelA_clearAF`** / **`jat_clearAF`**: atomic `fetch_and` with `~~~vspace.D_AF` on a Stage-1 or high-window L1
  descriptor preserves `PteRelA`, `VsRelA`, `ExtVsRelA`, `JAtZAX`, `TreeA` and `CarryA` with unchanged spec state `σ`.
* **`test_clear_accessed_jA`** (label 56, `ARMPageTestAndClearAccessed`): FL4's `vspace.decode_test_and_clear_accessed`
  refines `fl4ArchDecodeInvocation` (`decodeTestAndClearAccessed` / `decodeExtTestAndClearAccessed`, using
  `ArchKeepsA.hwAccessFlag` [P]) on `ArchTopPostA`.

Named premises: `ArchKeepsA` [P]. Decode-site hypotheses: `RsSiteA`, `TabOffA`, `ExtTabOffA`, `hvcR` (VCPUs disjoint
from the current thread's register words, vacuous at `w0`/`w1`). No new named premise. No existing statement changed.
-/
import Fl4ProofsA64.P3.VsLeafShrA
import Fl4ProofsA64.P3.FrFlushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Unified `ArchTopPostA` -/

section post
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **Unified outcome of an arch cap-kind top** (module docstring): covers error, no-reply (fixed-`Z` or
CDT/pool-extending), and reply-aware (`ARMPageGetAddress`, `ARMPageTestAndClearAccessed`). -/
def ArchTopPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState)
    (calling : Bool) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => ∃ inv, ((.ok inv, σ) ∈ D.1 ∧ ¬ D.2) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ (σ2 : Fl4SpecA64.State Unit) (rv : List Fl4SpecA64.Data),
        (.ok rv, σ2) ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) inv).run σ1).1 ∧
        ((∃ Z' : XSetsA,
            JAtZAX (L := L) AR Z' s' a' σ2 m ∧
            TreeA st OS Z'.G.chains Z'.G.par s' ∧
            (CarryA Z (L.mem s) σ → CarryA Z' (L.mem s') σ2)) ∨
         (∃ σ3 : Fl4SpecA64.State Unit,
            ((), σ3) ∈ ((do
              Fl4Spec.NonDet.when calling (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, rv))
              Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
            JAtZAX (L := L) AR Z s' a' σ3 m ∧
            TreeA st OS Z.G.chains Z.G.par s' ∧
            (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ3)))

/-- `VsTopPostA` embeds into `ArchTopPostA` (no-reply branch). -/
theorem ArchTopPostA.of_vsTopA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64} {m : Fl4SpecA64.McState}
    {calling : Bool} {σ : Fl4SpecA64.State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop}
    {s : S} {a : A} :
    ∀ {res}, VsTopPostA (L := L) AR Z OS m σ D s a res → ArchTopPostA (L := L) AR Z OS m calling σ D s a res
  | (.Err _, _, _), h => h
  | (.Ok (), _, _), ⟨inv, hD, σ1, h1, σ', rv, hp, Z', _, hG, hJ, hT, hC⟩ =>
    ⟨inv, hD, σ1, h1, σ', rv, hp, Or.inl ⟨Z', hJ, by rw [hG]; exact hT, hC⟩⟩

end post

/-! ## Spec side: `replyFromKernel` + `setThreadState .running` -/

section spec_reply
open Fl4Spec Fl4SpecA64

/-- Spec TCB context update (keeps `tcbVcpu`, `tcbState`, slots, SC, priority, domain unchanged). -/
abbrev ctxUpdA (σ : State Unit) (t : ObjRef) (x : Tcb) (uc : UserContext) : State Unit :=
  setObjA σ t (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } })

/-- Explicit user context after `replyFromKernel` with `(0, [v])` (depends only on `tcbArch`, `tcbIpcBuffer`,
`tcbIpcframe`, never on `tcbState`). -/
def replyCtxA (x : Tcb) (v : Word) : UserContext :=
  let uc1 : UserContext :=
    ⟨x.tcbArch.tcbContext.userFpuState, Function.update x.tcbArch.tcbContext.userRegs badge_register 0⟩
  let newRegs : Register → Word := fun reg =>
    if reg ∈ msg_registers.take [v].length then the [v][theIndex msg_registers reg]?
    else uc1.userRegs reg
  let uc2 : UserContext := ⟨uc1.userFpuState, newRegs⟩
  let len : LengthType := match x.tcbIpcframe with
    | .archObjectCap (.frameCap _ R _ false _) =>
      if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
      then natToLen (min [v].length msgMaxLength)
      else natToLen (min msg_registers.length [v].length)
    | _ => natToLen (min msg_registers.length [v].length)
  ⟨uc2.userFpuState, Function.update uc2.userRegs msg_info_register (messageInfoToData ⟨len, 0, 0, 0⟩)⟩

theorem lookupIpcBuffer_oneA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) :
    lookupIpcBuffer (Z := Unit) true t σ =
      ({((match x.tcbIpcframe with
        | .archObjectCap (.frameCap p R vms false _) =>
          if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
          then some (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize vms)))
          else none
        | _ => none), σ)}, False) := by
  have htg : threadGet (Z := Unit) Tcb.tcbIpcBuffer t σ = ({(x.tcbIpcBuffer, σ)}, False) := by
    unfold threadGet
    have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
      simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
    rw [nd_bind_oneA hg]; rfl
  have hgc : getCap (Z := Unit) (t, tcbCnodeIndex 2) σ = ({(x.tcbIpcframe, σ)}, False) := by
    unfold getCap
    have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
      simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
    dsimp only
    rw [nd_bind_oneA ho]
    have hcm : tcbCnodeMap x (tcbCnodeIndex 2) = some x.tcbIpcframe := by
      have n3 : tcbCnodeIndex 2 ≠ tcbCnodeIndex 3 := by decide
      have n4 : tcbCnodeIndex 2 ≠ tcbCnodeIndex 4 := by decide
      have n5 : tcbCnodeIndex 2 ≠ tcbCnodeIndex tcbStage2Slot := by decide
      have n6 : tcbCnodeIndex 2 ≠ tcbCnodeIndex tcbHighVSpaceSlot := by decide
      simp [tcbCnodeMap, Function.update_of_ne n6, Function.update_of_ne n5,
        Function.update_of_ne n4, Function.update_of_ne n3]
    simp [NonDet.assertOpt, hcm]; rfl
  unfold lookupIpcBuffer
  rw [nd_bind_oneA htg, nd_bind_oneA (show (pure (t, tcbCnodeIndex 2) : SMonad Unit CslotPtr) σ = _ from rfl),
    nd_bind_oneA hgc]
  cases x.tcbIpcframe with
  | archObjectCap ac =>
    cases ac with
    | frameCap p R vms dev mp =>
      cases dev with
      | false => by_cases h : vmReadWrite ⊆ R <;> simp [h] <;> rfl
      | true => rfl
    | _ => rfl
  | _ => rfl

theorem asUser_setReg_oneA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (r : Register) (v : Word) :
    asUser (Z := Unit) t (setRegister r v) σ =
      ({((), ctxUpdA σ t x ⟨x.tcbArch.tcbContext.userFpuState,
        Function.update x.tcbArch.tcbContext.userRegs r v⟩)}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  set uc' : UserContext := ⟨x.tcbArch.tcbContext.userFpuState, Function.update x.tcbArch.tcbContext.userRegs r v⟩
  have hsel : NonDet.selectF (setRegister r v (archTcbContextGet x.tcbArch)) σ = ({(((), uc'), σ)}, False) := by
    have h1 : setRegister r v (archTcbContextGet x.tcbArch) = ({((), uc')}, False) := rfl
    rw [h1]
    simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨Set.ext fun x => ?_, trivial⟩
    simp [Prod.ext_iff]
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) σ =
      ({((), ctxUpdA σ t x uc')}, False) := by
    unfold setObject
    rw [nd_bind_singleA ho, nd_bind_singleA (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_singleA (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    rfl
  unfold asUser
  rw [nd_bind_oneA hg, nd_bind_oneA (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
    nd_bind_oneA hsel]
  dsimp only
  rw [nd_bind_oneA (show (pure _ : SMonad Unit Tcb) σ = _ from rfl), nd_bind_oneA hso]
  rfl

theorem setMrs_oneA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (buf : Option ObjRef) (v : Word) :
    setMrs (Z := Unit) t buf [v] σ =
      ({((match buf with
          | none => natToLen (min msg_registers.length [v].length)
          | some _ => natToLen (min [v].length msgMaxLength)),
        ctxUpdA σ t x ⟨x.tcbArch.tcbContext.userFpuState, fun reg =>
          if reg ∈ msg_registers.take [v].length then the [v][theIndex msg_registers reg]?
          else x.tcbArch.tcbContext.userRegs reg⟩)}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  set newRegs : Register → Word := fun reg =>
    if reg ∈ msg_registers.take [v].length then the [v][theIndex msg_registers reg]?
    else archTcbGetRegisters x.tcbArch reg
  set uc' : UserContext := ⟨x.tcbArch.tcbContext.userFpuState, newRegs⟩
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbSetRegisters newRegs x.tcbArch }) σ =
      ({((), ctxUpdA σ t x uc')}, False) := by
    unfold setObject
    rw [nd_bind_singleA ho, nd_bind_singleA (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_singleA (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    rfl
  have hdrop : [v].drop msg_registers.length = [] := by
    have hlen : msg_registers.length = 4 := by decide
    rw [hlen]; rfl
  unfold setMrs
  rw [nd_bind_oneA hg, nd_bind_oneA (show (pure (archTcbGetRegisters x.tcbArch) : SMonad Unit _) σ = _ from rfl),
    nd_bind_oneA (show (pure newRegs : SMonad Unit _) σ = _ from rfl), nd_bind_oneA hso,
    nd_bind_oneA (show (pure ([v].drop msg_registers.length) : SMonad Unit _) _ = _ from rfl), hdrop]
  cases buf with
  | none => rfl
  | some pptr =>
    dsimp only
    have hz : NonDet.zipWithMx (fun x => storeWordOffs (Z := Unit) pptr x)
        (List.range' (msg_registers.length + 1) (msgMaxLength + 1 - (msg_registers.length + 1))) []
        (ctxUpdA σ t x uc') = ({((), ctxUpdA σ t x uc')}, False) := by
      simp [NonDet.zipWithMx]; rfl
    rw [nd_bind_oneA hz]; rfl

private theorem reply_len_eqA (f : Cap) (ib : Word) (v : Word) :
    (match (match f with
      | .archObjectCap (.frameCap p R vms false _) =>
        if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
        then some (p + (ib &&& mask (pageBitsForSize vms))) else none
      | _ => none) with
      | none => natToLen (min msg_registers.length [v].length)
      | some _ => natToLen (min [v].length msgMaxLength)) =
    (match f with
      | .archObjectCap (.frameCap _ R _ false _) =>
        if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
        then natToLen (min [v].length msgMaxLength)
        else natToLen (min msg_registers.length [v].length)
      | _ => natToLen (min msg_registers.length [v].length)) := by
  cases f with
  | archObjectCap ac =>
    cases ac with
    | frameCap p R vms dev mp =>
      cases dev with
      | false => by_cases h : vmReadWrite ⊆ R <;> simp [h]
      | true => rfl
    | _ => rfl
  | _ => rfl

theorem replyFromKernel_oneA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (v : Word) :
    replyFromKernel (Z := Unit) t (0, [v]) σ = ({((), ctxUpdA σ t x (replyCtxA x v))}, False) := by
  let buf : Option ObjRef := match x.tcbIpcframe with
    | .archObjectCap (.frameCap p R vms false _) =>
      if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
      then some (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize vms))) else none
    | _ => none
  let len : LengthType := match buf with
    | none => natToLen (min msg_registers.length [v].length)
    | some _ => natToLen (min [v].length msgMaxLength)
  have hbuf : lookupIpcBuffer (Z := Unit) true t σ = ({(buf, σ)}, False) := lookupIpcBuffer_oneA hk
  have h1 := asUser_setReg_oneA hk badge_register 0
  let uc1 : UserContext := ⟨x.tcbArch.tcbContext.userFpuState,
    Function.update x.tcbArch.tcbContext.userRegs badge_register 0⟩
  have hk1 : (ctxUpdA σ t x uc1).kheap t = some (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc1 } }) := by
    simp [ctxUpdA, setObjA]
  have h2 := setMrs_oneA hk1 buf v
  let uc2 : UserContext := ⟨uc1.userFpuState, fun reg =>
    if reg ∈ msg_registers.take [v].length then the [v][theIndex msg_registers reg]? else uc1.userRegs reg⟩
  have hk2 : (ctxUpdA (ctxUpdA σ t x uc1) t { x with tcbArch := { x.tcbArch with tcbContext := uc1 } } uc2).kheap t =
      some (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc2 } }) := by
    simp [ctxUpdA, setObjA]
  have h2' : setMrs (Z := Unit) t buf [v] (ctxUpdA σ t x uc1) =
      ({(len, ctxUpdA (ctxUpdA σ t x uc1) t { x with tcbArch := { x.tcbArch with tcbContext := uc1 } } uc2)}, False) := h2
  have h3 := asUser_setReg_oneA hk2 msg_info_register (messageInfoToData ⟨len, 0, 0, 0⟩)
  have hlen : len = (match x.tcbIpcframe with
    | .archObjectCap (.frameCap _ R _ false _) =>
      if vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬true = true
      then natToLen (min [v].length msgMaxLength)
      else natToLen (min msg_registers.length [v].length)
    | _ => natToLen (min msg_registers.length [v].length)) := reply_len_eqA x.tcbIpcframe x.tcbIpcBuffer v
  have heq : ctxUpdA (ctxUpdA (ctxUpdA σ t x uc1) t { x with tcbArch := { x.tcbArch with tcbContext := uc1 } } uc2)
      t { x with tcbArch := { x.tcbArch with tcbContext := uc2 } }
      ⟨uc2.userFpuState, Function.update uc2.userRegs msg_info_register (messageInfoToData ⟨len, 0, 0, 0⟩)⟩ =
      ctxUpdA σ t x (replyCtxA x v) := by
    simp only [ctxUpdA, setObjA, Function.update_idem, replyCtxA, hlen, uc1, uc2]
  unfold replyFromKernel setMessageInfo
  have hp : (pure ((0 : Data), [v]) : SMonad Unit (Data × List Data)) σ = ({(((0 : Data), [v]), σ)}, False) := rfl
  rw [nd_bind_oneA hp]
  dsimp only
  rw [nd_bind_oneA hbuf, nd_bind_oneA h1, nd_bind_oneA h2', h3, heq]

/-- Spec `NonDet.when call (replyFromKernel t (0, [v])) >>= setThreadState t .running` from a TCB `x`. -/
theorem replyRun_oneA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (call : Bool) (v : Word)
    (hsch : ∀ uc', t = σ.curThread → σ.schedulerAction = .resumeCurThread →
      schedulable t (setObjA σ t (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })) = true) :
    ((do
      NonDet.when call (replyFromKernel (Z := Unit) t (0, [v]))
      setThreadState (Z := Unit) t .running) σ) =
      ({((), stUpdA (ctxUpdA σ t x (if call then replyCtxA x v else x.tcbArch.tcbContext)) t
        { x with tcbArch := { x.tcbArch with tcbContext := if call then replyCtxA x v else x.tcbArch.tcbContext } }
        .running)}, False) := by
  cases call with
  | false =>
    have hs := setThreadState_eqA σ t x hk .running (hsch x.tcbArch.tcbContext)
    unfold NonDet.when
    rw [if_neg Bool.false_ne_true, nd_bind_oneA (show (NonDet.pure () : SMonad Unit Unit) σ = _ from rfl), hs]
    congr 2; simp [ctxUpdA, stUpdA, setObjA, Function.update_idem]
  | true =>
    have hrep := replyFromKernel_oneA hk v
    have hk' : (ctxUpdA σ t x (replyCtxA x v)).kheap t =
        some (.tcb { x with tcbArch := { x.tcbArch with tcbContext := replyCtxA x v } }) := by
      simp [ctxUpdA, setObjA]
    have hs := setThreadState_eqA (ctxUpdA σ t x (replyCtxA x v)) t
      { x with tcbArch := { x.tcbArch with tcbContext := replyCtxA x v } } hk' .running (fun h1 h2 => by
        have h3 := hsch (replyCtxA x v) h1 h2
        simpa [ctxUpdA, stUpdA, setObjA, Function.update_idem] using h3)
    unfold NonDet.when
    rw [if_pos rfl, nd_bind_oneA hrep]
    exact hs

end spec_reply

/-! ## `JAtZAX` and `CarryA` across TCB context update and register writes -/

section reply_frame
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- Replacing only `tcbContext` on a TCB in `σ` keeps `JAtZAX` at the same `s`, `a`, `Z`. -/
theorem JAtZAX.of_tcbCtxA (J : JAtZAX (L := L) AR Z s a σ m) {t : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (uc : Fl4SpecA64.UserContext) :
    JAtZAX (L := L) AR Z s a (ctxUpdA σ (specPtr t) x uc) m := by
  obtain ⟨J, V, X, Y⟩ := J
  set σ1 := ctxUpdA σ (specPtr t) x uc
  set x1 : Fl4SpecA64.Tcb := { x with tcbArch := { x.tcbArch with tcbContext := uc } }
  have hkt : σ1.kheap (specPtr t) = some (.tcb x1) := by
    show Function.update σ.kheap (specPtr t) (some (.tcb x1)) (specPtr t) = some (.tcb x1)
    exact Function.update_self _ _ _
  have hkn : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p hp =>
    Function.update_of_ne hp _ _
  have hkeep : ∀ p o, σ.kheap p = some o → (∀ y, o ≠ .tcb y) → σ1.kheap p = some o := fun p o hp ho => by
    have e : p ≠ specPtr t := fun e => by subst e; rw [hk] at hp; exact ho x (Option.some.inj hp).symm
    rw [hkn p e, hp]
  have hback : ∀ p o, σ1.kheap p = some o → (∀ y, o ≠ .tcb y) → σ.kheap p = some o := fun p o hp ho => by
    by_cases e : p = specPtr t
    · subst e; rw [hkt] at hp; exact absurd (Option.some.inj hp).symm (ho x1)
    · rw [hkn p e] at hp; exact hp
  have hTk : ∀ p y, σ.kheap p = some (.tcb y) →
      ∃ y', σ1.kheap p = some (.tcb y') ∧ y'.tcbState = y.tcbState ∧ y'.tcbSchedContext = y.tcbSchedContext ∧
        y'.tcbPriority = y.tcbPriority ∧ y'.tcbDomain = y.tcbDomain ∧ y'.tcbArch.tcbVcpu = y.tcbArch.tcbVcpu ∧
        y'.tcbExt = y.tcbExt ∧ Fl4SpecA64.tcbCnodeMap y' = Fl4SpecA64.tcbCnodeMap y := by
    intro p y hy
    by_cases e : p = specPtr t
    · subst e; rw [hk] at hy; cases hy
      exact ⟨x1, hkt, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨y, by rw [hkn p e, hy], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hst : StateRelA Z.th (L.mem s) σ1 := by
    refine ⟨fun p r hr => ?_, fun p ht => ?_⟩
    · obtain ⟨cs, e, h2, h3⟩ := J.st.cnode p r hr
      exact ⟨cs, hkeep _ _ e (fun _ h => by cases h), h2, h3⟩
    · obtain ⟨y, e, hc⟩ := J.st.tcb p ht
      obtain ⟨y', e', -, -, -, -, -, -, hcm⟩ := hTk _ y e
      refine ⟨y', e', fun j hj => ?_⟩
      rw [hcm]; exact hc j hj
  have hcdt : CdtRelA st Z.th s σ1 Z.G :=
    CdtRelA.mkA J.cdt.tree J.cdt.cdt J.cdt.cdt_slot J.cdt.orig J.cdt.par_slot J.cdt.po
  have hirq : IrqRelA (L.mem s) (L.ksb s) σ1 := ⟨J.irq.st, J.irq.node, J.irq.nodeHi⟩
  have hsch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s σ1 m :=
    { core := J.sch.core, cpuCs := J.sch.cpuCs, curOfW := J.sch.curOfW, curScOfW := J.sch.curScOfW,
      cur := J.sch.cur, csc := J.sch.csc, idle := J.sch.idle, idleOf := J.sch.idleOf, idleScOf := J.sch.idleScOf,
      act := J.sch.act, time := J.sch.time, aff := J.sch.aff, affT := J.sch.affT,
      tcb := fun y hy => by
        obtain ⟨y0, e, h1, h2⟩ := J.sch.tcb y hy
        obtain ⟨y', e', hs, hsc, -⟩ := hTk _ y0 e
        exact ⟨y', e', by rw [hs]; exact h1, by rw [hsc]; exact h2⟩,
      sc := fun c hc => by
        have := J.sch.sc c hc
        by_cases ep : scRenA m c = specPtr t
        · rw [ep, hk] at this; rcases this with ⟨_, _, h, -⟩; cases h
        · rw [hkn _ ep]; exact this,
      scOff := J.sch.scOff }
  have hrest : SchedRestA (L := L) Z s σ1 m :=
    { rq := J.rest.rq, rqDom := J.rest.rqDom, rel := J.rest.rel, consumed := J.rest.consumed,
      repr := J.rest.repr, curDom := J.rest.curDom, domTime := J.rest.domTime,
      prio := fun y hy => by
        obtain ⟨y0, e, h1, h2, h3⟩ := J.rest.prio y hy
        obtain ⟨y', e', -, -, hp, hd, -⟩ := hTk _ y0 e
        exact ⟨y', e', by rw [hd]; exact h1, h2, by rw [hp]; exact h3⟩,
      scMem := J.rest.scMem,
      refillMax := fun c hc => by
        obtain ⟨sc, n, e, hr⟩ := J.rest.refillMax c hc
        exact ⟨sc, n, hkeep _ _ e (fun _ h => by cases h), hr⟩ }
  have J' : JAtZA (L := L) AR Z s a σ1 m :=
    { st := hst, cdt := hcdt, sch := hsch, ar := J.ar, place := J.place, irq := hirq, rest := hrest,
      thT := J.thT, csN := J.csN, idleT := J.idleT, idleC := J.idleC, curT := J.curT, cscC := J.cscC,
      ksFit := J.ksFit, scOffD := J.scOffD, cv := J.cv, pml := J.pml,
      vs := J.vs.of_spec rfl fun p hp => by
        by_cases ep : p = specPtr t
        · subst ep; exact absurd hk (J.vs.not_tcb hp)
        · exact hkn p ep,
      ext := J.ext.of_spec rfl fun q hq => by
        by_cases ep : specPtr q = specPtr t
        · rcases hq with hqP | hqXT
          · exact absurd (ep ▸ hk) (J.vs.not_tcb (Or.inl ⟨q, hqP, rfl⟩))
          · exact absurd (ep ▸ hk) (J.ext.not_tcb hqXT x)
        · exact hkn _ ep,
      vsu := J.vsu.of_frame J.ext.xal (fun _ _ => rfl) ⟨rfl, fun p hp => by
        by_cases ep : specPtr p = specPtr t
        · exact absurd (ep ▸ hk) (J.vs.not_tcb (Or.inl ⟨p, hp, rfl⟩))
        · exact hkn _ ep⟩ (PtClosedA.refl _ _ _ _) }
  refine ⟨J', ⟨fun w hw => ?_, fun p y e => V.back p y (hback _ _ e (fun _ h => by cases h)), fun y hy => ?_, V.cap⟩,
    ⟨fun r hr => ?_, fun p es e => X.back p es (hback _ _ e (fun _ h => by cases h)), X.cap⟩,
    ⟨fun r hr => ?_, fun p l1 e => Y.back p l1 (hback _ _ e (fun _ h => by cases h)), Y.cap⟩⟩
  · obtain ⟨vx, e, h2⟩ := V.obj w hw
    exact ⟨vx, hkeep _ _ e (fun _ h => by cases h), h2⟩
  · obtain ⟨y0, e, h1, h2⟩ := V.tcb y hy
    obtain ⟨y', e', -, -, -, -, hv, hext, -⟩ := hTk _ y0 e
    exact ⟨y', e', by rw [hv]; exact h1, by rw [hext]; exact h2⟩
  · obtain ⟨es, e⟩ := X.obj r hr
    exact ⟨es, hkeep _ _ e (fun _ h => by cases h)⟩
  · obtain ⟨l1, e⟩ := Y.obj r hr
    exact ⟨l1, hkeep _ _ e (fun _ h => by cases h)⟩

theorem TyKeepA.ctxUpdA {σ : Fl4SpecA64.State Unit} {t : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap t = some (.tcb x)) (uc : Fl4SpecA64.UserContext) : TyKeepA σ (ctxUpdA σ t x uc) :=
  TyKeepA.upd hk (fun _ _ e => by cases e) fun _ _ => ⟨x, rfl⟩

/-- A TCB register word (`256 ≤ K.val < 3328`) of the current thread is off `FootA Z s`. -/
theorem tcbReg_offFootA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    {K : U64} (hK1 : 256 ≤ K.val) (hK2 : K.val < 3328) :
    ¬ FootA (L := L) Z s (wa (L.curW s) K) := by
  have q := E.sq
  obtain ⟨-, -, hX, -, hS⟩ := E.sys.ent.bxi
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hta : TcbAddr (L.curW s) := q.tcbs _ hct
  have hT : ∀ y, y ∈ Z.T → y ∈ H.tcbs := fun y hy => by rw [E.tcbs]; exact hy
  have hΩ : ∀ b ∈ H.omega, b ≠ wa (L.curW s) K := fun b hb e => by
    have := out_ne_field (q.omega b hb) hct hta (K := K) (by omega)
    rw [e] at this; exact this rfl
  have hks : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 → wa (L.ksb s) o ≠ wa (L.curW s) K :=
    fun o h1 h2 => hΩ _ (hS.ksΩ o h1 h2)
  intro hf
  generalize hb : wa (L.curW s) K = b at hf
  cases hf with
  | slot y _ hy hw =>
    obtain ⟨p, k, j, hp, hj, hyv, hk7⟩ := slotW_valA E.j.1.place hy
    have hfit := E.j.1.place.fit p k hp
    have ht : Z.th (L.curW s) = some .tcb := (E.j.1.thT _).2 (by rw [← E.tcbs]; exact hct)
    have hK' : ∃ jw : U64, jw.val < 32 ∧ wa (L.curW s) K = wa y jw := by
      rcases hw with he | he | he | he
      · exact ⟨0#u64, by simp, hb.trans (he.trans (by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp))⟩
      · exact ⟨8#u64, by simp, hb.trans he⟩
      · exact ⟨16#u64, by simp, hb.trans he⟩
      · exact ⟨24#u64, by simp, hb.trans he⟩
    obtain ⟨jw, hjw, heq⟩ := hK'
    have ev := congrArg UScalar.val heq
    rw [tcb_wadd_val hta (by omega), wa_valm, Nat.mod_eq_of_lt (by omega)] at ev
    by_cases ep : p = L.curW s
    · subst ep; rw [ht] at hp; cases hp; have := hk7 rfl; omega
    · have hsz : (ObjKindA.tcb).size = 4096 := rfl
      rcases E.j.1.place.apart p (L.curW s) k .tcb hp ht ep with h | h <;> omega
  | nslot _ hn =>
    cases hn with
    | node c _ hc ho =>
      rcases ho with he | he | he | he
      · exact node_ne_field (q.nodes c hc) (by simp [layout.node.CUR_THREAD]) hct hta (by omega) (hb.trans he).symm
      · exact node_ne_field (q.nodes c hc) (by simp [layout.node.IDLE_THREAD]) hct hta (by omega) (hb.trans he).symm
      · exact node_ne_field (q.nodes c hc) (by simp [layout.node.CUR_SC]) hct hta (by omega) (hb.trans he).symm
      · exact node_ne_field (q.nodes c hc) (by simp [layout.node.IDLE_SC]) hct hta (by omega) (hb.trans he).symm
    | cur _ ho =>
      rcases ho with he | he
      · exact node_ne_field (q.nodes _ E.j.1.sch.cpuCs) (by simp [layout.node.SCHED_ACTION]) hct hta (by omega) (hb.trans he).symm
      · exact node_ne_field (q.nodes _ E.j.1.sch.cpuCs) (by simp [layout.node.CUR_TIME]) hct hta (by omega) (hb.trans he).symm
    | cur2 _ ho =>
      rcases ho with he | he
      · exact node_ne_field (q.nodes _ E.j.1.sch.cpuCs) (by simp [layout.node.CONSUMED]) hct hta (by omega) (hb.trans he).symm
      · exact node_ne_field (q.nodes _ E.j.1.sch.cpuCs) (by simp [layout.node.REPROGRAM]) hct hta (by omega) (hb.trans he).symm
    | tcb y _ hy ho =>
      have hne : ∀ (o' : U64), o'.val ≥ 3328 → o'.val < 4096 → wa y o' ≠ wa (L.curW s) K := fun o' h1 h2 =>
        field_ne (q.tcbs _ (hT y hy)) hta h2 (by omega) (fun _ e => by omega)
      rcases ho with he | he | he | he | he
      · exact hne 3328#u64 (by simp) (by simp) (by rw [← stA_eq]; exact (hb.trans he).symm)
      · exact hne 3464#u64 (by simp) (by simp) (hb.trans he).symm
      · exact hne 3520#u64 (by simp) (by simp) (hb.trans he).symm
      · exact hne 3664#u64 (by simp) (by simp) (hb.trans he).symm
      · exact hne 3672#u64 (by simp) (by simp) (hb.trans he).symm
    | tcb2 y _ hy ho =>
      have hne : ∀ (o' : U64), o'.val ≥ 3328 → o'.val < 4096 → wa y o' ≠ wa (L.curW s) K := fun o' h1 h2 =>
        field_ne (q.tcbs _ (hT y hy)) hta h2 (by omega) (fun _ e => by omega)
      rcases ho with he | he
      · exact hne 3448#u64 (by simp) (by simp) (hb.trans he).symm
      · exact hne 3432#u64 (by simp) (by simp) (hb.trans he).symm
    | sc c hc =>
      rw [← E.scs] at hc
      have e : scTcbA c = wa c 24#u64 := by unfold scTcbA layout.sc.TCB; rfl
      exact hΩ _ (hS.sub _ (hX.1.fixW _ hc).1) (e.trans hb.symm)
    | sc2 c hc =>
      rw [← E.scs] at hc
      exact hΩ _ (hS.sub _ (hS.all _ hc).2.1) ((maxA_eqA c).trans hb.symm)
    | irq i hi =>
      exact hks (irqOffA i) (by rw [irqOffA_val hi]; omega) (by rw [irqOffA_val hi]; omega) hb.symm
    | glob _ ho =>
      rcases ho with he | he
      · exact hks _ (by simp) (by simp) (hb.trans he).symm
      · exact hks _ (by simp) (by simp) (hb.trans he).symm
    | vcpu v _ hv hw =>
      rcases hw with he | he
      · exact (hvcR v hv K hK1 hK2).1 (hb.trans he)
      · exact (hvcR v hv K hK1 hK2).2 (hb.trans he)
    | vs _ hb' =>
      have ev := tcb_wadd_val hta (o := K) (by omega)
      rw [hb] at ev
      rcases (E.ap.vs _ hb').2 _ hct with h | h <;> omega
    | ext _ hb' =>
      have ev := tcb_wadd_val hta (o := K) (by omega)
      rw [hb] at ev
      rcases (E.ap.ext _ hb').2 _ hct with h | h <;> omega

/-- A TCB field word (`256 ≤ K.val < 4096`) of the current thread is no W7 cap-slot word (`W7.CapW`). -/
theorem tcbFld_notCapWA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {K : U64} (hK1 : 256 ≤ K.val) (hK2 : K.val < 4096) :
    ¬ W7.CapW H.tcbs H.omega H.frame (wa (L.curW s) K) := by
  have hct : L.curW s ∈ H.tcbs := E.sq.curT
  have hta : TcbAddr (L.curW s) := E.sq.tcbs _ hct
  rintro (⟨t', ht', K', hK', he⟩ | ⟨hOm, -⟩)
  · exact field_ne (E.sq.tcbs _ ht') hta (by omega) hK2 (fun _ e => by omega) he.symm
  · exact out_ne_field (E.sq.omega _ hOm) hct hta hK2 rfl

/-- Single aligned write outside `InOS OS` keeps all `OS` slots (`OSKeep`). -/
theorem osKeep_of_wr_notInOS {OS : Set U64} (hO : OSOK H.tcbs H.omega H.frame OS)
    {s0 : S} {sl v : U64} (hsl : Aligned sl) (hoff : ¬ InOS OS sl) :
    OSKeep st OS s0 (L.wr s0 sl v) := by
  intro y hy
  have hfit := hO.fit y hy
  have hal := (hO.slot y hy).1
  have hw : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem (L.wr s0 sl v) (wa y o) = L.mem s0 (wa y o) := by
    intro o ho1 ho2
    have hval : (wa y o).val = y.val + o.val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hwa : Aligned (wa y o) := by
      unfold Aligned at hal ⊢; rw [hval]; omega
    refine mem_wr_ne' hsl hwa fun e => hoff ⟨y, hy, ?_, ?_⟩
    · rw [e, hval]; omega
    · rw [e, hval]; omega
  have h0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  refine ⟨by have := hw 0#u64 (by simp) (by simp); rwa [h0] at this,
    hw 8#u64 (by simp) (by simp), hw 16#u64 (by simp) (by simp), hw 24#u64 (by simp) (by simp)⟩

/-- FL4's `sched.set_thread_state ... TS_RUNNING` of a bound thread with an active SC out of the release queue. -/
theorem set_thread_state_run_wrA {s : S} {t : U64} (hta : TcbAddr t)
    (hsc : L.mem s (scA t) ≠ 0#u64) (hrm : L.rmax s (L.mem s (scA t)) ≠ 0#u64)
    (hiq : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hma : Aligned (maxA (L.mem s (scA t)))) (hmx : stA t ≠ maxA (L.mem s (scA t))) :
    sched.set_thread_state st s t sched.TS_RUNNING = ok (L.wr s (stA t) sched.TS_RUNNING) := by
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have aS : Aligned (scA t) := field_aligned (K := 3464#u64) hta (by simp) (by simp)
  have aQ : Aligned (inqA t) := field_aligned (K := 3592#u64) hta (by simp) (by simp)
  have nsc : stA t ≠ scA t := by
    rw [stA_eq]; exact field_ne (K2 := 3464#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have niq : stA t ≠ inqA t := by
    rw [stA_eq]; exact field_ne (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp)
  have hs : sched.is_schedulable st (L.wr s (stA t) sched.TS_RUNNING) t = ok true := by
    apply is_schedA
    · rw [L.mem_wr_same sA]; exact Or.inl rfl
    · rw [mem_wr_ne' sA aS nsc]; exact hsc
    · rw [mem_wr_ne' sA aQ niq]; exact hiq
    · rw [mem_wr_ne' sA aS nsc]
      show L.mem _ (maxA _) ≠ 0#u64
      rw [mem_wr_ne' sA hma hmx]; exact hrm
  unfold sched.set_thread_state
  rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s t _)]
  simp only [bind_ok]
  exact schedule_tcb_sch _ _ hs

/-- The register-write prefix of `vspace.reply1`: writes only TCB register words (`256 ≤ K < 3328`) of `t`. -/
theorem reply1_regs_wrA {s : S} {t v : U64} (hta : TcbAddr t) (call : Bool) :
    (if call then do
      let buf ← msg.lookup_ipc_buffer st s true t
      let s2 ← obj.Tcb.set_reg st t s layout.reg.BADGE 0#u64
      let (n, s3) ← msg.set_mr st s2 t buf 0#u64 v
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 n
      msg.set_msg_info st s3 t mi
    else ok s) ⦃ s1 => WritesIn st s s1 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) ⦄ := by
  cases call with
  | false => exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  | true =>
    have hreg : ∀ (s0 : S) (r val : U64), r.val < 384 →
        obj.Tcb.set_reg st t s0 r val ⦃ s' =>
          WritesIn st s0 s' (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) ⦄ := fun s0 r val hr =>
      WP.spec_mono (obj.Tcb.set_reg.wrK s0 t r val hta hr) fun s' ⟨K, hK, e⟩ => by
        subst e
        have hA : Aligned (wa t K) := field_aligned hta (by omega) (by omega)
        exact (writesIn_wr hA).mono fun b hb => ⟨K, by omega, by omega, hb⟩
    have htr : ∀ {s0 s1 s2 : S},
        WritesIn st s0 s1 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) →
        WritesIn st s1 s2 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) →
        WritesIn st s0 s2 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) :=
      fun h1 h2 => (h1.trans h2).mono fun _ h => h.elim id id
    refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s true t L.total) fun buf _ => ?_
    refine WP.spec_bind (hreg s layout.reg.BADGE 0#u64 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s2 w2 => ?_
    unfold msg.set_mr
    simp only [show (0#u64 < msg.N_MSG_REGISTERS) = True from by simp [msg.N_MSG_REGISTERS], if_true,
      msg.msg_register, Aeneas.Std.bind_ok]
    refine WP.spec_bind (Pₘ := fun r : U64 × S =>
        WritesIn st s2 r.2 (fun b => ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K)) ?_ ?_
    · refine WP.spec_bind (hreg s2 layout.reg.X2 v (by simp [layout.reg.X2])) fun s3 w3 => ?_
      simp only [lift, Aeneas.Std.bind_ok, WP.spec_ok]; exact w3
    rintro ⟨n, s3⟩ w3
    simp only at w3
    try simp only [WP.uncurry'_pair]
    unfold msginfo.MessageInfo.new msg.set_msg_info
    simp only [Aeneas.Std.bind_ok]
    refine WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun mi _ => ?_
    exact WP.spec_mono (hreg s3 layout.reg.MSG_INFO mi (by simp [layout.reg.MSG_INFO, layout.reg.X1]))
      fun s4 w4 => htr w2 (htr w3 w4)

/-- **`vspace.reply1` refines `NonDet.when call (replyFromKernel …) >>= setThreadState .running`**, preserving
`JAtZAX`, `TreeA`, `CarryA` from any state `s1` that has `JAtZAX` at `σ2` (e.g. after restart or after `fetch_and`). -/
theorem reply1_jA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    {s1 : S} {σ2 : Fl4SpecA64.State Unit} {x2 : Fl4SpecA64.Tcb}
    (J1 : JAtZAX (L := L) AR Z s1 a σ2 m)
    (hTr1 : TreeA st OS Z.G.chains Z.G.par s1)
    (hks1 : L.ksb s1 = L.ksb s) (hcpu1 : L.cpu s1 = L.cpu s) (hcur1 : L.curW s1 = L.curW s)
    (hsc1 : L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)))
    (hiq1 : L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)))
    (hrm1 : L.rmax s1 (L.mem s (scA (L.curW s))) = L.rmax s (L.mem s (scA (L.curW s))))
    (hk2 : σ2.kheap σ.curThread = some (.tcb x2))
    (hct2 : σ2.curThread = σ.curThread)
    (hrq2 : σ.curThread ∉ σ2.releaseQueue)
    (hsc2 : x2.tcbSchedContext = some (scRenA m (L.mem s (scA (L.curW s)))))
    (hy2 : ∃ y n, σ2.kheap (scRenA m (L.mem s (scA (L.curW s)))) = some (.schedContext y n) ∧ 0 < y.scRefillMax)
    (call : Bool) (v : U64) :
    vspace.reply1 st s1 (L.curW s) call v ⦃ s' =>
      ∃ σ3, ((), σ3) ∈ ((do
        Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [v.bv]))
        Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
      JAtZAX (L := L) AR Z s' a σ3 m ∧
      TreeA st OS Z.G.chains Z.G.par s' ∧
      (CarryA Z (L.mem s1) σ2 → CarryA Z (L.mem s') σ3) ⦄ := by
  have q := E.sq
  obtain ⟨-, -, hX, -, hS⟩ := E.sys.ent.bxi
  set t := L.curW s
  have hct : t ∈ H.tcbs := q.curT
  have hta : TcbAddr t := q.tcbs t hct
  have htZ : t ∈ Z.T := by rw [← E.tcbs]; exact hct
  have hcT : σ.curThread = specPtr t := E.j.1.sch.curThread
  have O0 := E.stOffA RS.vc
  have O1 : StOffA (L := L) Z s1 t := by
    refine ⟨fun c hc o ho => by rw [nodeAt_ksb hks1]; exact O0.node c hc o ho,
      O0.fld, fun b hb => by rw [hks1] at hb; exact O0.om b hb,
      O0.slot, O0.vc, fun b hb => by rw [hks1] at hb; exact O0.vs b hb, O0.ext⟩
  have sA : Aligned (stA t) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  set w := L.mem s (scA t)
  have hw0 : w ≠ 0#u64 := RS.cur.2.1
  have hwC : w ∈ Z.C := E.j.1.rest.scMem t htZ hw0
  have hwH : w ∈ H.scs := by rw [E.scs]; exact hwC
  have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 RS.cur.2.2
  have hmΩ : maxA w ∈ H.omega := hS.sub _ (hS.all _ hwH).2.1
  have hma : Aligned (maxA w) := (q.omega _ hmΩ).1
  have hmx : stA t ≠ maxA w := fun e => O0.om _ (Or.inr (Or.inr (Or.inr ⟨w, hwC, Or.inr (maxA_eqA w)⟩))) e.symm
  -- Spec side
  obtain ⟨ysc, nsc, hysc, hpos⟩ := hy2
  set uc' := if call then replyCtxA x2 v.bv else x2.tcbArch.tcbContext
  have hspec := replyRun_oneA hk2 call v.bv fun uc'' _ _ => by
    refine schedulable_ofA (x := { x2 with tcbArch := { x2.tcbArch with tcbContext := uc'' }, tcbState := .running })
      (n := nsc) (by simp [setObjA]) rfl hsc2 ?_ hpos hrq2
    have hne : scRenA m w ≠ σ.curThread := fun e => by rw [e, hk2] at hysc; cases hysc
    simpa [setObjA, Function.update_of_ne hne] using hysc
  -- FL4 side
  unfold vspace.reply1
  refine WP.spec_bind (reply1_regs_wrA (s := s1) hta call) fun s2 hw2 => ?_
  have hks2 : L.ksb s2 = L.ksb s := hw2.1.trans hks1
  have hcpu2 : L.cpu s2 = L.cpu s := hw2.2.1.trans hcpu1
  have hWoff : ∀ b, (∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = wa t K) → ¬ FootA (L := L) Z s1 b := by
    rintro b ⟨K, hK1, hK2, rfl⟩ hf
    have hF : ∀ bb, FootA (L := L) Z s1 bb → FootA (L := L) Z s bb := by
      have hna := nodeAt_ksb hks1
      intro bb hbb
      cases hbb with
      | slot y _ hy hw => exact .slot y _ hy hw
      | nslot _ hn =>
        refine .nslot _ ?_
        cases hn with
        | node c _ hc ho => simp only [hna] at ho; exact .node c _ hc ho
        | cur _ ho => simp only [hcpu1, hna] at ho; exact .cur _ ho
        | cur2 _ ho => simp only [hcpu1, hna] at ho; exact .cur2 _ ho
        | tcb y _ hy ho => exact .tcb y _ hy ho
        | tcb2 y _ hy ho => exact .tcb2 y _ hy ho
        | sc c hc => exact .sc c hc
        | sc2 c hc => exact .sc2 c hc
        | irq i hi => rw [hks1] at *; exact .irq i hi
        | glob _ ho => rw [hks1] at ho; exact .glob _ ho
        | vcpu v _ hv hw => exact .vcpu v _ hv hw
        | vs _ hb => rw [hks1] at hb; exact .vs _ hb
        | ext _ hb => exact .ext _ hb
    exact tcbReg_offFootA E hvcR hK1 hK2 (hF _ hf)
  have hal1 : ∀ b, FootA (L := L) Z s1 b → Aligned b :=
    FootA.aligned J1.1 (fun c hc o ho => by rw [nodeAt_ksb hks1]; exact bxi_nodes E.sys.ent.bxi c hc o ho)
      E.scAl E.ap.vcAl
  have J2 : JAtZAX (L := L) AR Z s2 a σ2 m := J1.of_writesIn hw2 hWoff hal1
  have hOS2 : OSKeep st OS s1 s2 :=
    OSKeep.of_writes E.sys.ent.os hw2 fun b hb ⟨K, hK1, hK2, he⟩ =>
      tcbFld_notCapWA E hK1 (by omega) (he ▸ hb)
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := treeA_of_mem hTr1 hOS2
  -- `scA`, `inqA`, `maxA` preserved across `hw2`
  have hsc2f : L.mem s2 (scA t) = w := by
    have h3464 : (3464#u64 : U64).val = 3464 := by simp
    have h1 : L.mem s2 (wa t 3464#u64) = L.mem s1 (wa t 3464#u64) :=
      hw2.2.2 _ (field_aligned (K := 3464#u64) hta (by simp) (by simp))
        fun ⟨K, _, hK2, he⟩ => field_ne (K1 := 3464#u64) hta hta (by simp) (by omega) (fun _ e => by omega) he
    exact h1.trans hsc1
  have hiq2f : (L.mem s2 (inqA t) &&& sched.Q_RELEASE) = 0#u64 := by
    have h3592 : (3592#u64 : U64).val = 3592 := by simp
    have h1 : L.mem s2 (wa t 3592#u64) = L.mem s1 (wa t 3592#u64) :=
      hw2.2.2 _ (field_aligned (K := 3592#u64) hta (by simp) (by simp))
        fun ⟨K, _, hK2, he⟩ => field_ne (K1 := 3592#u64) hta hta (by simp) (by omega) (fun _ e => by omega) he
    show (L.mem s2 (wa t 3592#u64) &&& sched.Q_RELEASE) = 0#u64
    rw [h1]; exact hiq1 ▸ RS.cur.1
  have hrm2f : L.rmax s2 (L.mem s2 (scA t)) ≠ 0#u64 := by
    rw [hsc2f]
    show L.mem s2 (maxA w) ≠ 0#u64
    rw [hw2.2.2 _ hma (fun ⟨K, _, hK2, he⟩ =>
      out_ne_field (q.omega _ hmΩ) hct hta (K := K) (by omega) (congrArg UScalar.val he.symm))]
    show L.rmax s1 w ≠ 0#u64
    rw [hrm1]; exact hrm
  rw [set_thread_state_run_wrA hta (by rw [hsc2f]; exact hw0) hrm2f hiq2f (by rw [hsc2f]; exact hma)
    (by rw [hsc2f]; exact hmx)]
  have hOS3' : OSKeep st OS s2 (L.wr s2 (stA t) sched.TS_RUNNING) :=
    OSKeep.of_writes E.sys.ent.os (writesIn_wr sA) fun b hb he => by
      rw [he, stA_eq] at hb
      exact tcbFld_notCapWA E (by simp) (by simp) hb
  refine (WP.spec_ok _).2 ⟨_, by rw [hspec]; exact Set.mem_singleton _, ?_, treeA_of_mem hTr2 hOS3', ?_⟩
  · have J2c : JAtZAX (L := L) AR Z s2 a (ctxUpdA σ2 (specPtr t) x2 uc') m :=
      J2.of_tcbCtxA (hcT ▸ hk2) uc'
    have O2 : StOffA (L := L) Z s2 t := by
      refine ⟨fun c hc o ho => by rw [nodeAt_ksb hks2]; exact O0.node c hc o ho,
        O0.fld, fun b hb => by rw [hks2] at hb; exact O0.om b hb,
        O0.slot, O0.vc, fun b hb => by rw [hks2] at hb; exact O0.vs b hb, O0.ext⟩
    have hal2 : ∀ b, FootA (L := L) Z s2 b → Aligned b :=
      FootA.aligned J2c.1 (fun c hc o ho => by rw [nodeAt_ksb hks2]; exact bxi_nodes E.sys.ent.bxi c hc o ho)
        E.scAl E.ap.vcAl
    have hk2c : (ctxUpdA σ2 (specPtr t) x2 uc').kheap (specPtr t) =
        some (.tcb { x2 with tcbArch := { x2.tcbArch with tcbContext := uc' } }) := by
      simp [ctxUpdA, setObjA]
    simpa [hcT] using J2c.of_stA O2 htZ hk2c (ts := .running) (v := sched.TS_RUNNING)
      (by simp [sched.TS_RUNNING, tsCodeA]) hal2 sA
  · intro hC
    have hOS3 : OSKeep st OS s1 (L.wr s2 (stA t) sched.TS_RUNNING) := fun y hy =>
      ⟨(hOS3' y hy).1.trans (hOS2 y hy).1, (hOS3' y hy).2.1.trans (hOS2 y hy).2.1,
       (hOS3' y hy).2.2.1.trans (hOS2 y hy).2.2.1, (hOS3' y hy).2.2.2.trans (hOS2 y hy).2.2.2⟩
    have hty : TyKeepA σ2 (stUpdA (ctxUpdA σ2 σ.curThread x2 uc') σ.curThread
        { x2 with tcbArch := { x2.tcbArch with tcbContext := uc' } } .running) :=
      (TyKeepA.ctxUpdA hk2 uc').trans (TyKeepA.stUpdA (by simp [ctxUpdA, setObjA]) .running)
    exact ⟨hC.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (by
        have h' := hOS3 y (RS.sub y hy); unfold capAtA; rw [h'.1, h'.2.1])),
      hC.2.of_keepA hty.1 hty.2 (fun y hy => by
        have h' := hOS3 y ((hTr1.lk.members y).1 hy).1; unfold capAtA; rw [h'.1, h'.2.1]; exact CapFinEqA.refl _)⟩

end reply_frame

/-! ## Label 57: `ARMPageGetAddress` -/

section getaddr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- Spec `fl4ArchDecodeInvocation` at `ARMPageGetAddress` (plain or Stage-2 frame). -/
theorem dec_pageGetAddrA (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (cte : Fl4SpecA64.CslotPtr) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (e : Bool) (p : Fl4SpecA64.ObjRef) (R : Fl4SpecA64.CapRights) (sz : Fl4SpecA64.VMPageSize) (dev : Bool)
    (mp : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef)) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (Fl4SpecA64.archL .armPageGetAddress) args xSlot cte
      (absFrameE e p R sz dev mp) exs).run σ =
      ({(.ok (.spec (.invokePage (.pageGetAddr p))), σ)}, False) := by
  have h57 : Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord (Fl4SpecA64.archL .armPageGetAddress)) =
      .archInvocationLabel .armPageGetAddress := invType_specA _
  have hfl : Fl4SpecA64.isPageFlushLabel (Fl4SpecA64.invocationType (Fl4SpecA64.specLabelWord
      (Fl4SpecA64.archL .armPageGetAddress))) = false := by rw [h57]; rfl
  cases e <;>
    simp only [absFrameE, Fl4SpecA64.fl4ArchDecodeInvocation, hfl, Bool.false_eq_true, ↓reduceIte,
      Fl4SpecA64.archDecodeInvocation, Fl4SpecA64.decodeFrameInvocation, h57, Fl4SpecA64.ArchCap.acapObj] <;>
    exact run_liftME_okA rfl

/-- FL4's `decode_frame` at `ARMPageGetAddress` (label 57). -/
theorem decode_frame_getAddrA (ar : machine.Arch A) (length : U64) (slot : obj.Slot)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageGetAddress length slot
      (.Frame fp sz rt dev mp e asid va) call buf ex =
      (do
        let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let i ← layout.paddr fp
        let s2 ← vspace.reply1 st s1 (L.curW s) call i
        ok (core.result.Result.Ok (), s2, a)) := by
  have hne : fl4_abi.label.ARMPageGetAddress ≠ fl4_abi.label.ARMPageMap ∧
      fl4_abi.label.ARMPageGetAddress ≠ fl4_abi.label.ARMPageUnmap ∧
      vspace.is_cache_label fl4_abi.label.ARMPageGetAddress = ok false := by
    refine ⟨fun h => by have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageGetAddress,
        fl4_abi.label.ARMPageMap] at this,
      fun h => by have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageGetAddress,
        fl4_abi.label.ARMPageUnmap] at this, ?_⟩
    unfold vspace.is_cache_label
    simp [fl4_abi.label.ARMPageGetAddress, fl4_abi.label.ARMPageClean_Data,
      fl4_abi.label.ARMPageInvalidate_Data, fl4_abi.label.ARMPageCleanInvalidate_Data,
      fl4_abi.label.ARMPageUnify_Instruction]
  unfold vspace.decode_frame vspace.as_frame
  simp only [cur_thread_ok, bind_ok, hne.1, hne.2.1, hne.2.2, Bool.false_eq_true, ↓reduceIte]

/-- **Label 57 (`ARMPageGetAddress`) on `ArchTopPostA`** (module docstring): both plain and Stage-2 frames. -/
theorem page_get_addr_jA {ar : machine.Arch A}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (cte : Fl4SpecA64.CslotPtr) (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (length buf : U64) (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageGetAddress length (cslotAddrA cte)
      (.Frame fp sz rt dev mp e asid va) call buf ex ⦃ res =>
        ArchTopPostA (L := L) AR Z OS m call σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call
          (Fl4SpecA64.archL .armPageGetAddress) (args.map UScalar.bv) xSlot cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  rw [decode_frame_getAddrA, dec_pageGetAddrA]
  obtain ⟨Rp, Nt, extra, sp, hP⟩ := RS.pl
  obtain ⟨x, hk, hst, hset, E1, -, hOS1, -, -⟩ := E.restartA hP RS.sym RS.run RS.cur RS.vs RS.vc
  rw [hst, bind_ok]
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART
  set σ1 := stUpdA σ σ.curThread x .restart
  set pa := core.num.U64.wrapping_sub fp layout.PPTR_BASE
  rw [show layout.paddr fp = ok pa from rfl, bind_ok]
  have hpaSpec : pa.bv = Fl4SpecA64.addrFromPPtr (specPtr fp) := by
    rw [addrFromPPtr_specPtr]
    apply BitVec.eq_of_toNat_eq
    have h1 : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv.toNat =
        (fp.val + (2 ^ 64 - layout.PPTR_BASE.val)) % 2 ^ 64 := by
      change (core.num.U64.wrapping_sub fp layout.PPTR_BASE).val = _
      simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size_UScalarTyU64, U64.size_def, U64.numBits,
        UScalarTy.U64_numBits_eq]
    have h2 : layout.PPTR_BASE.val = fl4PptrBaseA.toNat := by
      unfold layout.PPTR_BASE fl4PptrBaseA; decide
    change (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv.toNat = (fp.bv - fl4PptrBaseA).toNat
    rw [h1, BitVec.toNat_sub, ← h2]
    exact congrArg (· % 2 ^ 64) (Nat.add_comm _ _)
  have hct : L.curW s ∈ H.tcbs := E.sq.curT
  have hta : TcbAddr (L.curW s) := E.sq.tcbs _ hct
  have sA : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
  have hks1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
  have O0 := E.stOffA RS.vc
  have hcur1 : L.curW s1 = L.curW s := by
    show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)
    rw [hcpu1, nodeAt_ksb hks1]
    exact mem_wr_ne' sA (bxi_nodes E.sys.ent.bxi _ E.j.1.sch.cpuCs layout.node.CUR_THREAD
        (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))
      (Ne.symm (O0.node _ E.j.1.sch.cpuCs layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])))
  have hsc1 : L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    mem_wr_ne' sA (field_aligned (K := 3464#u64) hta (by simp) (by simp))
      (by rw [stA_eq]; exact field_ne (K2 := 3464#u64) hta hta (by simp) (by simp) (fun _ => by simp))
  have hiq1 : L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) :=
    mem_wr_ne' sA (field_aligned (K := 3592#u64) hta (by simp) (by simp))
      (by rw [stA_eq]; exact field_ne (K2 := 3592#u64) hta hta (by simp) (by simp) (fun _ => by simp))
  set w := L.mem s (scA (L.curW s))
  have hwC : w ∈ Z.C := E.j.1.rest.scMem (L.curW s) (by rw [← E.tcbs]; exact hct) RS.cur.2.1
  have hwH : w ∈ H.scs := by rw [E.scs]; exact hwC
  have hmΩ : maxA w ∈ H.omega := E.sys.ent.bxi.2.2.2.2.sub _ (E.sys.ent.bxi.2.2.2.2.all _ hwH).2.1
  have hrm1 : L.rmax s1 w = L.rmax s w :=
    mem_wr_ne' sA (E.sq.omega _ hmΩ).1
      (fun e => O0.om _ (Or.inr (Or.inr (Or.inr ⟨w, hwC, Or.inr (maxA_eqA w)⟩))) e.symm)
  have hTr1 : TreeA st OS Z.G.chains Z.G.par s1 := treeA_of_mem hTr hOS1
  have hk1 : σ1.kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by simp [σ1, stUpdA, setObjA]
  have hrq1 : σ.curThread ∉ σ1.releaseQueue := by
    have hq : specPtr (L.curW s) ∉ σ.releaseQueue := by
      rw [E.j.1.rest.rel]; intro hm
      obtain ⟨r, hr, er⟩ := List.mem_map.1 hm
      have e' : r = L.curW s := specPtr_inj er; subst e'
      have haf := E.sq.inR _ E.sq.cur _ hr
      exact ((E.sq.released _ hct).2 (by rw [haf]; exact hr)) RS.cur.1
    simpa [σ1, stUpdA, setObjA, E.j.1.sch.curThread] using hq
  have hscx : x.tcbSchedContext = some (scRenA m w) := by
    obtain ⟨x', hk', -, hsx⟩ := E.j.1.sch.tcb (L.curW s) (by rw [← E.tcbs]; exact hct)
    rw [E.j.1.sch.curThread] at hk; rw [hk'] at hk; cases hk
    rw [hsx]; unfold optScA; simp [w, RS.cur.2.1]
  have hy1 : ∃ y n, σ1.kheap (scRenA m w) = some (.schedContext y n) ∧ 0 < y.scRefillMax := by
    obtain ⟨y, n, ey, eyr⟩ := E.j.1.rest.refillMax w hwC
    have hrm : L.rmax s w ≠ 0#u64 := (E.sys.ent.bxi.2.2.2.2.act w hwH).1 RS.cur.2.2
    refine ⟨y, n, stUpd_keep hk ey (fun _ h => by cases h), ?_⟩
    rw [eyr]
    have e2 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e2] at hrm
    exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
  refine WP.spec_bind (reply1_jA E RS hvcR E1.j hTr1 hks1 hcpu1 hcur1 hsc1 hiq1 hrm1 hk1 rfl hrq1 hscx hy1 call pa)
    fun s2 ⟨σ3, hrep, J3, T3, C3⟩ => ?_
  refine (WP.spec_ok _).2 ⟨.spec (.invokePage (.pageGetAddr (specPtr fp))), okD_memA rfl, σ1, hset,
    σ1, [Fl4SpecA64.addrFromPPtr (specPtr fp)], ?_, Or.inr ⟨σ3, ?_, J3, T3, ?_⟩⟩
  · exact mem_archPgA (by unfold Fl4SpecA64.performPageInvocation; exact Set.mem_singleton _)
  · rw [← hpaSpec]; exact hrep
  · intro hC
    have hty := TyKeepA.stUpdA hk .restart
    exact C3 ⟨hC.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (by
        have h' := hOS1 y (RS.sub y hy); unfold capAtA; rw [h'.1, h'.2.1])),
      hC.2.of_keepA hty.1 hty.2 (fun y hy => by
        have h' := hOS1 y ((hTr.lk.members y).1 hy).1; unfold capAtA; rw [h'.1, h'.2.1]; exact CapFinEqA.refl _)⟩

end getaddr

/-! ## Clearing `D_AF` (bit 10) keeps `PteRelA`, `VsRelA`, `ExtVsRelA`, `JAtZAX` -/

section clear_af
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem d_af_valA : vspace.D_AF = ok 1024#u64 := by
  unfold vspace.D_AF
  have h : (1#u64 <<< 10#i32) ⦃ r => r = 1024#u64 ⦄ := by
    step as ⟨r, hr⟩
    apply UScalar.eq_of_val_eq
    simpa [U64.size, U64.numBits] using hr
  exact eq_of_spec_fd h

private theorem clearAF_bitA (w : U64) (i : Nat) (hi : i ≠ 10) (h64 : i < 64) :
    dBitA (w &&& ~~~1024#u64) i = dBitA w i := by
  unfold dBitA
  change (w.bv &&& ~~~(1024#64)).getLsbD i = w.bv.getLsbD i
  rw [BitVec.getLsbD_and]
  have h10 : (~~~(1024#64 : BitVec 64)).getLsbD i = true := by
    rw [BitVec.getLsbD_not, decide_eq_true h64, Bool.true_and]
    have : (1024#64 : BitVec 64).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      rw [show (1024 % 2 ^ 64) = 2 ^ 10 from rfl, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm hi)
    rw [this]; rfl
  rw [h10, Bool.and_true]

private theorem clearAF_dAddrA (w : U64) : dAddrA (w &&& ~~~1024#u64) = dAddrA w := by
  unfold dAddrA
  apply UScalar.eq_of_val_eq
  have hbv : (w &&& ~~~1024#u64 &&& 281474976706560#u64).bv = (w &&& 281474976706560#u64).bv := by
    ext i hi
    change ((w.bv &&& ~~~(1024#64)) &&& 281474976706560#64)[i] = (w.bv &&& 281474976706560#64)[i]
    rw [BitVec.getElem_and, BitVec.getElem_and, BitVec.getElem_and]
    by_cases h10 : i = 10
    · subst h10
      have h0 : (281474976706560#64 : BitVec 64)[10] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]; rfl
      simp [h0]
    · have hnot : (~~~(1024#64 : BitVec 64))[i] = true := by
        rw [BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        rw [show (1024 % 2 ^ 64) = 2 ^ 10 from rfl, Nat.testBit_two_pow, decide_eq_false (Ne.symm h10)]; rfl
      rw [hnot, Bool.and_true]
  exact congrArg BitVec.toNat hbv

private theorem clearAF_mod1024 (w : U64) : (w &&& ~~~1024#u64).val % 1024 = w.val % 1024 := by
  have hbv : (w &&& ~~~1024#u64 &&& 1023#u64).bv = (w &&& 1023#u64).bv := by
    ext i hi
    change ((w.bv &&& ~~~(1024#64)) &&& 1023#64)[i] = (w.bv &&& 1023#64)[i]
    rw [BitVec.getElem_and, BitVec.getElem_and, BitVec.getElem_and]
    by_cases h10 : i = 10
    · subst h10
      have h0 : (1023#64 : BitVec 64)[10] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]; rfl
      simp [h0]
    · have hnot : (~~~(1024#64 : BitVec 64))[i] = true := by
        rw [BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        rw [show (1024 % 2 ^ 64) = 2 ^ 10 from rfl, Nat.testBit_two_pow, decide_eq_false (Ne.symm h10)]; rfl
      rw [hnot, Bool.and_true]
  have h1 := congrArg BitVec.toNat hbv
  have hL : (w &&& ~~~1024#u64 &&& 1023#u64).val = (w &&& ~~~1024#u64).val % 1024 :=
    and_maskA _ 10 _ rfl
  have hR : (w &&& 1023#u64).val = w.val % 1024 := and_maskA _ 10 _ rfl
  rw [← hL, ← hR]; exact h1

/-- Clearing `D_AF` (bit 10) keeps `PteRelA` at every depth. -/
theorem pteRelA_clearAF {Tb : Set U64} {Lv : U64 → Nat} {k : Nat} {w : U64} {pte : Fl4SpecA64.PTE}
    (h : PteRelA Tb Lv k w pte) : PteRelA Tb Lv k (w &&& ~~~1024#u64) pte := by
  have hm := clearAF_mod1024 w
  have hap : apA (w &&& ~~~1024#u64) = apA w := by unfold apA; omega
  have hat : attrIdxA (w &&& ~~~1024#u64) = attrIdxA w := by unfold attrIdxA; omega
  cases pte with
  | invalidPTE => rw [PteRelA, clearAF_bitA w 0 (by decide) (by decide)]; exact h
  | pageTablePTE ppn =>
    obtain ⟨hk, h0, h1, h44, hp, hT, hL⟩ := h
    refine ⟨hk, by rw [clearAF_bitA w 0 (by decide) (by decide)]; exact h0,
      by rw [clearAF_bitA w 1 (by decide) (by decide)]; exact h1,
      by rw [clearAF_dAddrA]; exact h44,
      by unfold ppnA; rw [clearAF_dAddrA]; exact hp,
      by unfold dTabA; rw [clearAF_dAddrA]; exact hT,
      by unfold dTabA; rw [clearAF_dAddrA]; exact hL⟩
  | pagePTE pa sm at' rt =>
    obtain ⟨hk1, hk3, h0, h1, hsm, hpa, h44, hrt, ⟨hex, hdv, hgl⟩⟩ := h
    refine ⟨hk1, hk3, by rw [clearAF_bitA w 0 (by decide) (by decide)]; exact h0,
      by rw [clearAF_bitA w 1 (by decide) (by decide)]; exact h1, hsm,
      by unfold pageBaseA; rw [clearAF_dAddrA]; exact hpa,
      by rw [clearAF_dAddrA]; exact h44,
      by unfold pteRightsA; rw [hap]; exact hrt,
      ⟨by rw [clearAF_bitA w 54 (by decide) (by decide)]; exact hex,
       by rw [hat]; exact hdv, hgl⟩⟩

/-- Clearing `D_AF` on a Stage-1 table word or high-window L1 word keeps `VsRelA`, `ExtVsRelA`, `JAtZAX`, `TreeA`,
and `CarryA` with unchanged spec state `σ`. -/
theorem jat_clearAF (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    {P j : U64} (hP : P ∈ Z.S1 ∨ ∃ y ∈ Z.Y, P = wa y 4096#u64) (hj : j.val < 512) :
    let sl := peAF P j
    let s1 := L.wr s sl (L.mem s sl &&& ~~~1024#u64)
    JAtZAX (L := L) AR Z s1 a σ m ∧
    TreeA st OS Z.G.chains Z.G.par s1 ∧
    (CarryA Z (L.mem s) σ → CarryA Z (L.mem s1) σ) ∧
    L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧ L.curW s1 = L.curW s ∧
    L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) ∧
    L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) ∧
    L.rmax s1 (L.mem s (scA (L.curW s))) = L.rmax s (L.mem s (scA (L.curW s))) := by
  intro sl s1
  have R := E.j.1.vs
  have hPa : 4096 ∣ P.val := by
    rcases hP with h | ⟨y, hy, rfl⟩
    · exact R.al P h
    · exact Nat.dvd_of_mod_eq_zero (waWin_modA (R.yal y hy))
  have hPvs : P ∈ VsPtA Z.Pp Z.S1 Z.Y := by
    rcases hP with h | ⟨y, hy, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have hslAl : Aligned sl := peAF_alignedA (Nat.mod_eq_zero_of_dvd hPa) hj
  have hslFoot : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) sl := by
    rcases hP with h | ⟨y, hy, rfl⟩
    · exact .pt P j h hj
    · exact .high y j hy hj
  have hks1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
  have hm : ∀ w, Aligned w → w ≠ sl → L.mem s1 w = L.mem s w := fun w hw hne =>
    mem_wr_ne' hslAl hw hne.symm
  have hnotF : ¬ FootA (L := L) (extZA Z) s sl := by
    rcases hP with h | ⟨y, hy, rfl⟩
    · intro hf
      have hF : ∀ bb, FootA (L := L) (extZA Z) s bb → FootA (L := L) { Z with S1 := ∅ } s bb := by
        intro bb hbb
        cases hbb with
        | slot y _ hy hw => exact .slot y _ hy hw
        | nslot _ hn =>
          refine .nslot _ ?_
          cases hn with
          | node c _ hc ho => exact .node c _ hc ho
          | cur _ ho => exact .cur _ ho
          | cur2 _ ho => exact .cur2 _ ho
          | tcb y _ hy ho => exact .tcb y _ hy ho
          | tcb2 y _ hy ho => exact .tcb2 y _ hy ho
          | sc c hc => exact .sc c hc
          | sc2 c hc => exact .sc2 c hc
          | irq i hi => exact .irq i hi
          | glob _ ho => exact .glob _ ho
          | vcpu v _ hv hw => exact .vcpu v _ hv hw
          | vs _ hb =>
            cases hb with
            | asid hi hh => exact .vs _ (.asid hi hh)
            | pool p lo hp hl => exact .vs _ (.pool p lo hp hl)
            | pt _ _ hp _ => exact absurd hp (Set.notMem_empty _)
            | high _ _ hy _ => exact absurd hy (Set.notMem_empty _)
          | ext _ hb =>
            cases hb with
            | s2lo _ _ hr _ => exact absurd hr (Set.notMem_empty _)
            | s2hi _ _ hr _ => exact absurd hr (Set.notMem_empty _)
            | s2pt _ _ ht _ => exact absurd ht (Set.notMem_empty _)
            | wl0 _ hy => exact absurd hy (Set.notMem_empty _)
            | wlo _ _ hy _ => exact absurd hy (Set.notMem_empty _)
      exact (hTO P h).1 j hj (hF _ hf)
    · exact hEO.mem _ (Or.inr ⟨y, hy, rfl⟩) j hj
  -- `VsRelA` preserved
  have hK : Aligned (L.ksb s) := by unfold Aligned; have := E.j.1.ksbAl; omega
  have R1 : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s1) (L.ksb s) σ := by
    have hnotAt : ∀ hi : U64, hi.val < 128 → atAF (L.ksb s) hi ≠ sl := fun hi hhi e =>
      hnotF (e ▸ .nslot _ (.vs _ (.asid hi hhi)))
    have hnotPp : ∀ p ∈ Z.Pp, ∀ lo : U64, lo.val < 512 → peAF p lo ≠ sl := fun p hp lo hlo e =>
      hnotF (e ▸ .nslot _ (.vs _ (.pool p lo hp hlo)))
    have hActP : ∀ {p}, ActivePoolA (L.mem s1) (L.ksb s) p → ActivePoolA (L.mem s) (L.ksb s) p := by
      rintro p ⟨hpne, hi, hhi, htab⟩
      rw [hm _ (R.foot_alignedA hK _ (.asid hi hhi)) (hnotAt hi hhi)] at htab
      exact ⟨hpne, hi, hhi, htab⟩
    have hActR : ∀ {asid raw}, ActiveAsidRootA (L.mem s1) (L.ksb s) Z.Pp asid raw →
        ActiveAsidRootA (L.mem s) (L.ksb s) Z.Pp asid raw := by
      rintro asid raw ⟨hi, lo, hhi, hlo, ha', pool, hp, hpne, htab, hw, hrne⟩
      rw [hm _ (R.foot_alignedA hK _ (.asid hi hhi)) (hnotAt hi hhi)] at htab
      rw [hm _ (peAF_alignedA (Nat.mod_eq_zero_of_dvd (R.pal pool hp)) hlo) (hnotPp pool hp lo hlo)] at hw
      exact ⟨hi, lo, hhi, hlo, ha', pool, hp, hpne, htab, hw, hrne⟩
    have hActH : ∀ {y}, ActiveHighRootA (L.mem s1) (L.ksb s) Z.Pp y → ActiveHighRootA (L.mem s) (L.ksb s) Z.Pp y := by
      rintro y ⟨asid, raw, ha', htag, hy⟩
      exact ⟨asid, raw, hActR ha', htag, hy⟩
    have hClear3 : ∀ w : U64, ((w &&& ~~~1024#u64) &&& 3#u64) = (w &&& 3#u64) := by
      intro w
      apply UScalar.eq_of_val_eq
      rw [and3_valA, and3_valA, ← Nat.mod_mod_of_dvd (w &&& ~~~1024#u64).val (by decide : 4 ∣ 1024),
        clearAF_mod1024, Nat.mod_mod_of_dvd w.val (by decide : 4 ∣ 1024)]
    have hClearTab : ∀ w : U64, dTabA (w &&& ~~~1024#u64) = dTabA w := by
      intro w; unfold dTabA; rw [clearAF_dAddrA]
    have hPath : ∀ {tag sh q}, VsPathA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s) tag sh q →
        VsPathA Z.Pp Z.S1 Z.Y (L.mem s) (L.ksb s) tag sh q := by
      intro tag sh q hpth
      induction hpth with
      | native ha' htag htb => exact .native (hActR ha') htag htb
      | high ha' htag hy => exact .high (hActR ha') htag hy
      | @child tag tb i sh _ htY h12 hi h3 ih =>
        have hpeAl : Aligned (peAF tb i) := by
          rcases htY with htb | ⟨y, hy, rfl⟩
          · exact peAF_alignedA (R.al_mod htb) hi
          · exact peAF_alignedA (waWin_modA (R.yal y hy)) hi
        by_cases e : peAF tb i = sl
        · rw [e, L.mem_wr_same hslAl, hClear3, ← e] at h3
          rw [e, L.mem_wr_same hslAl, hClearTab, ← e]
          exact .child ih htY h12 hi h3
        · rw [hm _ hpeAl e] at h3 ⊢
          exact .child ih htY h12 hi h3
    have hReach : ∀ {q}, VsReachA Z.Pp Z.S1 Z.Y (L.mem s1) (L.ksb s) q →
        VsReachA Z.Pp Z.S1 Z.Y (L.mem s) (L.ksb s) q := by
      rintro q ⟨tag, sh, htag, hpth⟩
      exact ⟨tag, sh, htag, hPath hpth⟩
    refine ⟨fun hi hhi => by rw [hm _ (R.foot_alignedA hK _ (.asid hi hhi)) (hnotAt hi hhi)]; exact R.table hi hhi,
      fun hi hhi => by rw [hm _ (R.foot_alignedA hK _ (.asid hi hhi)) (hnotAt hi hhi)]; exact R.tmem hi hhi,
      fun p hp => by
        obtain ⟨f, hf, hfe⟩ := R.pool p hp
        exact ⟨f, hf, fun ha lo hlo => by
          rw [hm _ (peAF_alignedA (Nat.mod_eq_zero_of_dvd (R.pal p hp)) hlo) (hnotPp p hp lo hlo)]
          exact hfe (hActP ha) lo hlo⟩,
      fun p hp ha lo hlo => by
        rw [hm _ (peAF_alignedA (Nat.mod_eq_zero_of_dvd (R.pal p hp)) hlo) (hnotPp p hp lo hlo)]
        exact R.kind p hp (hActP ha) lo hlo,
      fun h0 => by
        have e0 := hm _ (R.foot_alignedA hK _ (.asid 0#u64 (by simp))) (hnotAt 0#u64 (by simp))
        rw [e0] at h0 ⊢
        have hp0 := R.tmem 0#u64 (by simp) h0
        rw [hm _ (peAF_alignedA (Nat.mod_eq_zero_of_dvd (R.pal _ hp0)) (by simp)) (hnotPp _ hp0 0#u64 (by simp))]
        exact R.asid0 h0,
      fun p hp => by
        obtain ⟨pt, hpt, hty, hpe⟩ := R.pt p hp
        refine ⟨pt, hpt, hty, fun hrc i hi => ?_⟩
        by_cases e : peAF p i = sl
        · rw [e, L.mem_wr_same hslAl, ← e]; exact pteRelA_clearAF (hpe (hReach hrc) i hi)
        · rw [hm _ (peAF_alignedA (Nat.mod_eq_zero_of_dvd (R.al p hp)) hi) e]; exact hpe (hReach hrc) i hi,
      fun y hy => by
        obtain ⟨l1, hl1, hle⟩ := R.high y hy
        refine ⟨l1, hl1, fun ha i hi => ?_⟩
        by_cases e : peAF (wa y 4096#u64) i = sl
        · rw [e, L.mem_wr_same hslAl, ← e]; exact pteRelA_clearAF (hle (hActH ha) i hi)
        · rw [hm _ (peAF_alignedA (waWin_modA (R.yal y hy)) hi) e]; exact hle (hActH ha) i hi,
      R.lv, R.al, R.pal, R.yal, R.ytb⟩
  -- `ExtVsRelA` preserved
  have E1 : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s1) σ :=
    E.j.1.ext.of_mem fun b hb => hm b (E.j.1.ext.foot_alignedE R.yal b hb) (by
      obtain ⟨q', j', hj', rfl, hq', hc⟩ := ExtFootE.pgE E.j.1.ext R.yal hb
      refine pgNeE hq' hPa hj' hj fun e => ?_
      subst e
      rcases hc with h | h
      · exact (E.j.1.ext.pgd _ h).1 hPvs
      · exact E.j.1.ext.ypg _ h hPvs)
  -- `JAtZAX` via `JAtZAX.of_extPageA`
  have hal : ∀ w, FootA (L := L) Z s w → Aligned w :=
    FootA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl
  have hq : P ∈ S2PgE Z.X Z.T2 ∨ (∃ y ∈ Z.Y, P = wa y 4096#u64) ∨ P ∈ Z.S1 := by
    rcases hP with h | ⟨y, hy, rfl⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
  have hp0 : ∃ p0, (p0 ∈ Z.X ∨ p0 ∈ Z.Y ∨ p0 ∈ Z.T2 ∨ p0 ∈ Z.S1) := by
    rcases hP with h | ⟨y, hy, _⟩
    · exact ⟨P, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨y, Or.inr (Or.inl hy)⟩
  obtain ⟨p0, hp0⟩ := hp0
  have J1 : JAtZAX (L := L) AR Z s1 a σ m :=
    E.j.of_extPageVUA hal hTO hEO hq hks1 hcpu1 (fun w hw hne => hm w hw (hne j hj))
      hp0 (kh := σ.kheap) (fun _ _ => rfl) (by rw [hks1]; exact R1) E1 (fun hA hP => by
        have hD : ∀ w, Aligned w → DescEqA (L.mem s1 w) (L.mem s w) := fun w hw => by
          by_cases e : w = sl
          · rw [e, L.mem_wr_same hslAl]
            refine ⟨?_, by unfold dTabA; rw [clearAF_dAddrA]⟩
            apply UScalar.eq_of_val_eq
            rw [and3_valA, and3_valA, ← Nat.mod_mod_of_dvd (L.mem s sl &&& ~~~1024#u64).val (by decide : 4 ∣ 1024),
              clearAF_mod1024, Nat.mod_mod_of_dvd (L.mem s sl).val (by decide : 4 ∣ 1024)]
          · rw [hm w hw e]; exact ⟨rfl, rfl⟩
        rw [hks1]
        refine E.j.1.vsu.of_descEqA R (σ' := σ) (by exact R1) ?_ hA hP (PtClosedA.of_cap fun y hy => Or.inl ?_)
        · exact
            { s2r := fun r hr i hi => hD _ (E.j.1.ext.foot_alignedE R.yal _ (rootFootE hr (E.j.1.ext.xal r hr) hi))
              s2t := fun t ht i hi => hD _ (peAF_alignedA (Nat.mod_eq_zero_of_dvd (E.j.1.ext.tal t ht)) hi)
              s1 := fun t ht i hi => hD _ (peAF_alignedA (S1TabA.mod4k R ht) hi) }
        · rw [capAtA_eq (st := st), capAtA_eq (st := st)]
          exact (osKeep_of_wr_notInOS E.sys.ent.os hslAl (E.ap.vs sl hslFoot).1).capA (RS.sub y hy))
  -- `OSKeep` (since `sl` is in `VsFootA`, which is off `OS` by `E.ap.vs`)
  have hOS : OSKeep st OS s s1 := osKeep_of_wr_notInOS E.sys.ent.os hslAl (E.ap.vs sl hslFoot).1
  have hTr1 : TreeA st OS Z.G.chains Z.G.par s1 := treeA_of_mem hTr hOS
  have hC : CarryA Z (L.mem s) σ → CarryA Z (L.mem s1) σ := fun hc =>
    ⟨hc.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (by
        have h' := hOS y (RS.sub y hy); unfold capAtA; rw [h'.1, h'.2.1])),
     hc.2.of_keepA (TyKeepA.refl σ).1 (TyKeepA.refl σ).2 (fun y hy => by
        have h' := hOS y ((hTr.lk.members y).1 hy).1; unfold capAtA; rw [h'.1, h'.2.1]; exact CapFinEqA.refl _)⟩
  have hct : L.curW s ∈ H.tcbs := E.sq.curT
  have hta : TcbAddr (L.curW s) := E.sq.tcbs _ hct
  have htZ : L.curW s ∈ Z.T := by rw [← E.tcbs]; exact hct
  have hcur1 : L.curW s1 = L.curW s := by
    show L.mem s1 (L.nodeAt s1 (L.cpu s1) layout.node.CUR_THREAD) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD)
    rw [hcpu1, nodeAt_ksb hks1]
    exact hm _ (bxi_nodes E.sys.ent.bxi _ E.j.1.sch.cpuCs layout.node.CUR_THREAD
        (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))
      (fun e => hnotF (e ▸ .nslot _ (.node _ _ E.j.1.sch.cpuCs (Or.inl rfl))))
  have hsc1 : L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    hm _ (field_aligned (K := 3464#u64) hta (by simp) (by simp))
      (fun e => hnotF (e ▸ .nslot _ (.tcb _ _ htZ (Or.inr (Or.inl rfl)))))
  have hiq1 : L.mem s1 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
    refine hm _ (field_aligned (K := 3592#u64) hta (by simp) (by simp)) fun e => ?_
    have ev := tcb_wadd_val hta (o := 3592#u64) (by simp)
    rw [show inqA (L.curW s) = wa (L.curW s) 3592#u64 from rfl] at e
    rw [e] at ev
    have h3592 : (3592#u64 : U64).val = 3592 := by simp
    rw [h3592] at ev
    rcases (E.ap.vs sl hslFoot).2 _ hct with h | h <;> omega
  have hrm1 : L.rmax s1 (L.mem s (scA (L.curW s))) = L.rmax s (L.mem s (scA (L.curW s))) := by
    have hwC : L.mem s (scA (L.curW s)) ∈ Z.C := E.j.1.rest.scMem _ htZ RS.cur.2.1
    have hwH : L.mem s (scA (L.curW s)) ∈ H.scs := by rw [E.scs]; exact hwC
    have hmΩ : maxA (L.mem s (scA (L.curW s))) ∈ H.omega :=
      E.sys.ent.bxi.2.2.2.2.sub _ (E.sys.ent.bxi.2.2.2.2.all _ hwH).2.1
    show L.mem s1 (maxA _) = L.mem s (maxA _)
    rw [maxA_eqA]
    exact hm _ (by rw [← maxA_eqA]; exact (E.sq.omega _ hmΩ).1) (fun e => hnotF (e ▸ .nslot _ (.sc2 _ hwC)))
  exact ⟨J1, hTr1, hC, hks1, hcpu1, hcur1, hsc1, hiq1, hrm1⟩

end clear_af

/-! ## Label 56: `ARMPageTestAndClearAccessed` -/

section test_clear
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

theorem lookupFrame_of_pteA (vs : Fl4SpecA64.ObjRef) (va : Fl4SpecA64.VSpaceRef) (ps : Fl4SpecA64.PtesOf) :
    Fl4SpecA64.lookupFrame vs va ps =
      (Fl4SpecA64.lookupFramePte vs va ps).map fun x => (x.1, Fl4SpecA64.pteBaseAddr x.2) := by
  unfold Fl4SpecA64.lookupFrame Fl4SpecA64.lookupFramePte
  simp only [Bind.bind, ReaderT.bind, Option.bind]
  cases Fl4SpecA64.ptLookupSlot vs va ps with
  | none => rfl
  | some p =>
    dsimp only
    cases Fl4SpecA64.oapply2 (Fl4SpecA64.levelType p.1) p.2 ps with
    | none => rfl
    | some pte =>
      dsimp only
      unfold Fl4Spec.Lookup.oassert Fl4Spec.Lookup.oreturn
      by_cases h1 : pte.isPagePTE = true <;> by_cases h2 : p.1 ≤ 2 <;>
        simp [h1, h2, Fl4Spec.Lookup.ofail]

private theorem mapped_entry_eq_lu {f : vspace.FrameCap} {root : U64} {lu0 lu : vspace.PtSlot}
    (hlu : vspace.lookup_pt_slot st s root f.vaddr = ok lu0)
    (h : vspace.mapped_entry st s f root = ok (some lu)) : lu = lu0 := by
  unfold vspace.mapped_entry at h
  rw [hlu, bind_ok, L.read_eq, bind_ok, page_shift_eqA, bind_ok] at h
  by_cases h1 : (lu0.shift != psA f.size) = true
  · rw [if_pos h1] at h; exact absurd (okinj h) (by simp)
  rw [if_neg h1] at h
  have hsh : lu0.shift = psA f.size := by
    by_contra hne; exact h1 (bne_iff_ne.2 hne)
  have hk : ∃ k : Nat, 1 ≤ k ∧ k ≤ 3 ∧ lu0.shift.val = 39 - 9 * k := by
    rw [hsh]; rcases f.size with _ | _ | _
    · exact ⟨3, by decide, by decide, by simp [psA]⟩
    · exact ⟨2, by decide, by decide, by simp [psA]⟩
    · exact ⟨1, by decide, by decide, by simp [psA]⟩
  obtain ⟨k, hk1, hk3, hkv⟩ := hk
  rw [is_page_shA (k := k) (by omega) (by omega), bind_ok] at h
  by_cases hb : isPageA (L.mem s lu0.slot) k = true
  · rw [if_pos hb, page_base_shA (k := k) (by unfold shiftA; omega), bind_ok,
      show layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) from rfl, bind_ok] at h
    by_cases h4 : ((⟨pageBaseA (L.mem s lu0.slot) k⟩ : U64) != core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) = true
    · rw [if_pos h4] at h; exact absurd (okinj h) (by simp)
    rw [if_neg h4] at h
    exact (Option.some.inj (okinj h)).symm
  · rw [if_neg hb] at h; exact absurd (okinj h) (by simp)

/-- Slot location of `vspace.mapped_entry` in Stage-1 tables. -/
theorem mapped_entry_s1_slotA {Pp Tb X Y : Set U64} {Lv : U64 → Nat}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {w : U64} (hw : w ∈ Tb) (h0 : Lv w = 0)
    (hreach : VsReachA Pp Tb Y (L.mem s) (L.ksb s) w)
    (f : vspace.FrameCap) {lu : vspace.PtSlot} (h : vspace.mapped_entry st s f w = ok (some lu)) :
    ∃ P j, P ∈ Tb ∧ j.val < 512 ∧ lu.slot = peAF P j := by
  obtain ⟨lu0, hlu, p, hp, -, -, -, -, hsl, -, -⟩ := spec_ex_fd (lookup_pt_slotA R hw h0 hreach f.vaddr)
  rw [mapped_entry_eq_lu hlu h]
  exact ⟨p, idxA f.vaddr lu0.shift, hp, idxA_lt _ _, hsl⟩

/-- Slot location of `vspace.mapped_entry` in a high window `y ∈ Y`. -/
theorem mapped_entry_hi_slotE {Pp Tb X Y T2 : Set U64} {Lv : U64 → Nat} {Sh2 : U64 → Nat}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (EX : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    {y : U64} (hy : y ∈ Y) (hact : ActiveHighRootA (L.mem s) (L.ksb s) Pp y)
    (f : vspace.FrameCap) (hva : VaOkE f.vaddr) {lu : vspace.PtSlot}
    (h : vspace.mapped_entry st s f y = ok (some lu)) :
    ∃ P j, (P ∈ Tb ∨ ∃ y' ∈ Y, P = wa y' 4096#u64) ∧ j.val < 512 ∧ lu.slot = peAF P j := by
  rcases vaIdxE hva with hlo | hhi
  · unfold vspace.mapped_entry at h
    have hne : (39#u64 : U64) ≠ psA f.size := fun e => by
      have h39 : (psA f.size).val = 39 := by rw [← e]; rfl
      rcases psA_valA f.size with h' | h' | h' <;> omega
    rw [lookup_l0_zeroE (EX.wlo _ hy _ hlo), bind_ok, L.read_eq, bind_ok, page_shift_eqA, bind_ok] at h
    dsimp only at h
    rw [if_pos (bne_iff_ne.2 hne)] at h
    exact absurd (okinj h) (by simp)
  · obtain ⟨hb0, hb1, htab⟩ := EX.wl0 _ hy
    have hP0 : True → (L.mem s (peAF y (idxA f.vaddr 39#u64)) &&& 3#u64) = 3#u64 ∧
        ∀ s1 l1 : U64, s1.val = 30 → l1.val = 2 →
          WkE (G1ReachE Pp Tb Y Lv (L.mem s) (L.ksb s)) (TopHiReachE Pp Y (L.mem s) (L.ksb s)) σ f.vaddr
          (Fl4SpecA64.extLookupSlot σ Fl4SpecA64.ExtRootKind.high.geom (specPtr y) f.vaddr.bv)
          (s1, peAF (dTabA (L.mem s (peAF y (idxA f.vaddr 39#u64)))) (idxA f.vaddr s1), l1) := fun _ => by
      rw [hhi]
      refine ⟨(and3_bitsA _).2 ⟨hb0, hb1⟩, fun s1 l1 hs1 hl1 => ⟨Fl4SpecA64.extTopPos Fl4SpecA64.ExtRootKind.high.geom
        (specPtr y) f.vaddr.bv, by rw [hl1]; rfl, hs1.symm, Or.inr ⟨y, idxA f.vaddr s1, hy, hact, idxA_lt _ _,
          by rw [htab], ?_, rfl⟩⟩⟩
      show Fl4SpecA64.ExtSlot.root _ ((f.vaddr.bv.toNat >>> 30) % (511 + 1)) = _
      rw [idxA_val, hs1, Nat.shiftRight_eq_div_pow]
      rfl
    obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) R.goodE (topOkHiE R) f.vaddr _ True _ hP0
      39#u64 _ 3#u64 (Or.inr ⟨trivial, rfl⟩))
    have hlk : vspace.lookup_pt_slot st s y f.vaddr = ok { slot := lsl, shift := lsh } := by
      unfold vspace.lookup_pt_slot
      rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl, entry_addr_eqA _ _ _ (by simp),
        bind_ok, hlu, bind_ok]
      all_goals rfl
    rw [mapped_entry_eq_lu hlk h]
    rcases hpost.2 with ⟨t, j, ⟨⟨ht, -⟩, -⟩, hj, hslot, -⟩ | ⟨y', j, hy', -, hj, hslot, -, -⟩
    · exact ⟨t, j, Or.inl ht, hj, hslot⟩
    · exact ⟨wa y' 4096#u64, j, Or.inr ⟨y', hy', rfl⟩, hj, hslot⟩

/-- FL4's `decode_frame` at `ARMPageTestAndClearAccessed` (label 56). -/
theorem decode_frame_testClearA (ar : machine.Arch A) (length : U64) (slot : obj.Slot)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageTestAndClearAccessed length slot
      (.Frame fp sz rt dev mp e asid va) call buf ex =
      vspace.decode_test_and_clear_accessed st ar s a (frCapA fp sz rt dev mp e asid va) call := by
  have hne : fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageMap ∧
      fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageUnmap ∧
      fl4_abi.label.ARMPageTestAndClearAccessed ≠ fl4_abi.label.ARMPageGetAddress ∧
      vspace.is_cache_label fl4_abi.label.ARMPageTestAndClearAccessed = ok false := by
    refine ⟨fun h => by have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageTestAndClearAccessed,
        fl4_abi.label.ARMPageMap] at this,
      fun h => by have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageTestAndClearAccessed,
        fl4_abi.label.ARMPageUnmap] at this,
      fun h => by have := congrArg UScalar.val h; simp [fl4_abi.label.ARMPageTestAndClearAccessed,
        fl4_abi.label.ARMPageGetAddress] at this, ?_⟩
    unfold vspace.is_cache_label
    simp [fl4_abi.label.ARMPageTestAndClearAccessed, fl4_abi.label.ARMPageClean_Data,
      fl4_abi.label.ARMPageInvalidate_Data, fl4_abi.label.ARMPageCleanInvalidate_Data,
      fl4_abi.label.ARMPageUnify_Instruction]
  unfold vspace.decode_frame vspace.as_frame frCapA
  simp [cur_thread_ok, bind_ok, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

/-- Spec `fl4ArchDecodeInvocation` at `ARMPageTestAndClearAccessed` on a Stage-2 frame cap. -/
theorem dec_testClearS2A (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (cte : Fl4SpecA64.CslotPtr) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (p : Fl4SpecA64.ObjRef) (R : Fl4SpecA64.CapRights) (sz : Fl4SpecA64.VMPageSize) (dev : Bool)
    (mp : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef)) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args xSlot cte
      (.ext (.stage2FrameCap p R sz dev mp)) exs).run σ =
      ({(.error .illegalOperation, σ)}, False) := by
  simp only [Fl4SpecA64.fl4ArchDecodeInvocation, show (.ext .armPageTestAndClearAccessed : Fl4SpecA64.Fl4Label) ≠
    .ext .armPageDeriveSubframe by decide, ↓reduceIte]
  exact run_liftME_errA (show (Fl4SpecA64.decodeExtTestAndClearAccessed (Z := Unit)
    (.ext (.stage2FrameCap p R sz dev mp))).run σ = ({(.error .illegalOperation, σ)}, False) from rfl)

/-- Spec `fl4ArchDecodeInvocation` at `ARMPageTestAndClearAccessed` on a plain frame cap with Stage-1 / no root. -/
theorem dec_testClearS1A (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (cte : Fl4SpecA64.CslotPtr) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (p : Fl4SpecA64.ObjRef) (R : Fl4SpecA64.CapRights) (sz : Fl4SpecA64.VMPageSize) (dev : Bool)
    (mp : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef))
    (hk : ∀ asid va, mp = some (asid, va) → Fl4SpecA64.asidRootKind σ asid = none ∨
      Fl4SpecA64.asidRootKind σ asid = some .stage1) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args xSlot cte
      (.frameCap p R sz dev mp) exs).run σ =
      (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
        (Fl4SpecA64.decodeTestAndClearAccessed (Z := Unit) (.frameCap p R sz dev mp))).run σ := by
  simp only [Fl4SpecA64.fl4ArchDecodeInvocation, show (.ext .armPageTestAndClearAccessed : Fl4SpecA64.Fl4Label) ≠
    .ext .armPageDeriveSubframe by decide, ↓reduceIte]
  cases mp with
  | none =>
    rw [run_bind_okD (show (Fl4Spec.NonDetE.returnOk none : Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok none, σ)}, False) from rfl)]
  | some av =>
    obtain ⟨asid, va⟩ := av
    exact (run_bind_okD (run_liftE_stD (extKindOfAsid_noneA (hk asid va rfl))) _).trans rfl

/-- Spec `fl4ArchDecodeInvocation` at `ARMPageTestAndClearAccessed` on a plain frame cap with an Ext root. -/
theorem dec_testClearExtA (calling : Bool) (args : List Fl4SpecA64.Data) (xSlot : Fl4SpecA64.CapRef)
    (cte : Fl4SpecA64.CslotPtr) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (p : Fl4SpecA64.ObjRef) (R : Fl4SpecA64.CapRights) (sz : Fl4SpecA64.VMPageSize) (dev : Bool)
    (asid : Fl4SpecA64.Asid) (va : Fl4SpecA64.VSpaceRef) (k : Fl4SpecA64.ExtRootKind)
    (hk : Fl4SpecA64.asidRootKind σ asid = some k) (h1 : k ≠ .stage1) :
    (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args xSlot cte
      (.frameCap p R sz dev (some (asid, va))) exs).run σ =
      (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
        (Fl4SpecA64.decodeExtTestAndClearAccessed (Z := Unit) (.frameCap p R sz dev (some (asid, va))))).run σ := by
  simp only [Fl4SpecA64.fl4ArchDecodeInvocation, show (.ext .armPageTestAndClearAccessed : Fl4SpecA64.Fl4Label) ≠
    .ext .armPageDeriveSubframe by decide, ↓reduceIte]
  exact (run_bind_okD (run_liftE_stD (extKindOfAsid_someA hk h1)) _).trans rfl

private theorem dec_tca_slA {S A : Type} {st : machine.Store S} (ar : machine.Arch A) (s : S) (a : A)
    (fp rt asid va : U64) (sz : capability.FrameSize) (hsz : sz = .Small ∨ sz = .Large) (dev call : Bool) :
    vspace.decode_test_and_clear_accessed st ar s a (frCapA fp sz rt dev true false asid va) call =
      (if asid = 0#u64 then do let r ← error.illegal Unit; ok (r, s, a)
      else do
        let b1 ← ar.hw_access_flag a
        if b1 = true then do
          let r ← vspace.frame_root st s asid
          match r with
          | core.result.Result.Ok p =>
            let (r1, _) := p
            let o ← vspace.mapped_entry st s (frCapA fp sz rt dev true false asid va) r1
            match o with
            | none => do let r2 ← error.invalid_cap Unit 0#u64; ok (r2, s, a)
            | some x => do
              let ct ← sched.cur_thread st s
              let i ← vspace.D_AF
              let i1 ← lift (~~~i)
              let (old, s1) ← st.fetch_and s x.slot i1
              let i2 ← lift (old &&& i)
              if i2 != 0#u64 then do
                let s2 ← vspace.reply1 st s1 ct call 1#u64
                ok (core.result.Result.Ok (), s2, a)
              else do
                let s2 ← vspace.reply1 st s1 ct call 0#u64
                ok (core.result.Result.Ok (), s2, a)
          | core.result.Result.Err _ => do let r1 ← error.invalid_cap Unit 0#u64; ok (r1, s, a)
        else do let r ← error.illegal Unit; ok (r, s, a)) := by
  rcases hsz with rfl | rfl <;>
    (unfold vspace.decode_test_and_clear_accessed frCapA; simp only [bind_ok]; rfl)

private theorem dec_tca_body_okA {S A : Type} {st : machine.Store S} (s : S) (a : A)
    (f : vspace.FrameCap) (call : Bool) (r1 r2 : U64) :
    (do
       match (core.result.Result.Ok (r1, r2) : core.result.Result (U64 × U64) error.Exc) with
       | core.result.Result.Ok p =>
         let (r1, _) := p
         let o ← vspace.mapped_entry st s f r1
         match o with
         | none => do let r2 ← error.invalid_cap Unit 0#u64; ok (r2, s, a)
         | some x => do
           let ct ← sched.cur_thread st s
           let i ← vspace.D_AF
           let i1 ← lift (~~~i)
           let (old, s1) ← st.fetch_and s x.slot i1
           let i2 ← lift (old &&& i)
           if i2 != 0#u64 then do
             let s2 ← vspace.reply1 st s1 ct call 1#u64
             ok (core.result.Result.Ok (), s2, a)
           else do
             let s2 ← vspace.reply1 st s1 ct call 0#u64
             ok (core.result.Result.Ok (), s2, a)
       | core.result.Result.Err _ => do let r1 ← error.invalid_cap Unit 0#u64; ok (r1, s, a)) =
    (do
       let o ← vspace.mapped_entry st s f r1
       match o with
       | none => do let r2 ← error.invalid_cap Unit 0#u64; ok (r2, s, a)
       | some x => do
         let ct ← sched.cur_thread st s
         let i ← vspace.D_AF
         let i1 ← lift (~~~i)
         let (old, s1) ← st.fetch_and s x.slot i1
         let i2 ← lift (old &&& i)
         if i2 != 0#u64 then do
           let s2 ← vspace.reply1 st s1 ct call 1#u64
           ok (core.result.Result.Ok (), s2, a)
         else do
           let s2 ← vspace.reply1 st s1 ct call 0#u64
           ok (core.result.Result.Ok (), s2, a)) := rfl

private theorem dec_tca_errA {S A : Type} {st : machine.Store S} (ar : machine.Arch A) (s : S) (a : A)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp call : Bool)
    (h : mp = false ∨ sz = .Huge) :
    vspace.decode_test_and_clear_accessed st ar s a (frCapA fp sz rt dev mp false asid va) call =
      ok (.Err (.Sys .IllegalOperation), s, a) := by
  rcases h with rfl | rfl
  · cases sz <;> (unfold vspace.decode_test_and_clear_accessed frCapA; simp only [bind_ok, error.illegal]; rfl)
  · unfold vspace.decode_test_and_clear_accessed frCapA; simp only [bind_ok, error.illegal]; rfl

set_option maxHeartbeats 4000000 in
/-- **Label 56 (`ARMPageTestAndClearAccessed`) on `ArchTopPostA`** (module docstring). -/
theorem test_clear_accessed_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (call : Bool) (args : List U64) (xSlot : Fl4SpecA64.CapRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    vspace.decode_test_and_clear_accessed st ar s a (frCapA fp sz rt dev mp e asid va) call ⦃ res =>
      ArchTopPostA (L := L) AR Z OS m call σ ((Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call
        (.ext .armPageTestAndClearAccessed) (args.map UScalar.bv) xSlot cte
        (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨-, -, ⟨h16a, hmz, _, _⟩, -⟩, -⟩ := hrel0
  have h16 : asid.val < 65536 := lt_of_lt_of_eq h16a (by norm_num)
  -- 1. `is_ept`
  cases e with
  | true =>
    unfold vspace.decode_test_and_clear_accessed
    rw [show absFrameE true (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
      .ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) from rfl,
      dec_testClearS2A]
    simp only [frCapA, ↓reduceIte, error.illegal, bind_ok, WP.spec_ok]
    exact ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩
  | false =>
    rw [show absFrameE false (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
      .frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) from rfl]
    -- Helper to finish the success arm (`fetch_and` + `reply1`) once we have `P`, `j`, and `D = ok (.testAndClearAccessed (specPtr fp))`
    have hsucc : ∀ (P j : U64) (hP : P ∈ Z.S1 ∨ ∃ y ∈ Z.Y, P = wa y 4096#u64) (hj : j.val < 512)
        (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × Fl4SpecA64.State Unit) × Prop),
        D = ({(.ok (.testAndClearAccessed (specPtr fp)), σ)}, False) →
        (do
          let ct ← sched.cur_thread st s
          let i ← vspace.D_AF
          let i1 ← lift (~~~i)
          let (old, s1) ← st.fetch_and s (peAF P j) i1
          let i2 ← lift (old &&& i)
          if i2 != 0#u64 then do
            let s2 ← vspace.reply1 st s1 ct call 1#u64
            ok (core.result.Result.Ok (), s2, a)
          else do
            let s2 ← vspace.reply1 st s1 ct call 0#u64
            ok (core.result.Result.Ok (), s2, a)) ⦃ res => ArchTopPostA (L := L) AR Z OS m call σ D s a res ⦄ := by
      intro P j hP hj D hD
      rw [cur_thread_ok, bind_ok, d_af_valA, bind_ok]
      simp only [lift, bind_ok, L.fetch_and_eq]
      obtain ⟨J1, T1, C1, hks1, hcpu1, hcur1, hsc1, hiq1, hrm1⟩ := jat_clearAF E RS hTO hEO hTr hP hj
      obtain ⟨Rp, Nt, extra, sp, hPpl⟩ := RS.pl
      obtain ⟨x, hk, -, hset, -, -, -, -, -⟩ := E.restartA hPpl RS.sym RS.run RS.cur RS.vs RS.vc
      set σ1 := stUpdA σ σ.curThread x .restart
      have hk1 : σ1.kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by simp [σ1, stUpdA, setObjA]
      have hct : L.curW s ∈ H.tcbs := E.sq.curT
      have hrq1 : σ.curThread ∉ σ1.releaseQueue := by
        have hq : specPtr (L.curW s) ∉ σ.releaseQueue := by
          rw [E.j.1.rest.rel]; intro hm
          obtain ⟨r, hr, er⟩ := List.mem_map.1 hm
          have e' : r = L.curW s := specPtr_inj er; subst e'
          have haf := E.sq.inR _ E.sq.cur _ hr
          exact ((E.sq.released _ hct).2 (by rw [haf]; exact hr)) RS.cur.1
        simpa [σ1, stUpdA, setObjA, E.j.1.sch.curThread] using hq
      set w := L.mem s (scA (L.curW s))
      have hwC : w ∈ Z.C := E.j.1.rest.scMem (L.curW s) (by rw [← E.tcbs]; exact hct) RS.cur.2.1
      have hwH : w ∈ H.scs := by rw [E.scs]; exact hwC
      have hscx : x.tcbSchedContext = some (scRenA m w) := by
        obtain ⟨x', hk', -, hsx⟩ := E.j.1.sch.tcb (L.curW s) (by rw [← E.tcbs]; exact hct)
        rw [E.j.1.sch.curThread] at hk; rw [hk'] at hk; cases hk
        rw [hsx]; unfold optScA; simp [w, RS.cur.2.1]
      have hy1 : ∃ y n, σ1.kheap (scRenA m w) = some (.schedContext y n) ∧ 0 < y.scRefillMax := by
        obtain ⟨y, n, ey, eyr⟩ := E.j.1.rest.refillMax w hwC
        have hrm : L.rmax s w ≠ 0#u64 := (E.sys.ent.bxi.2.2.2.2.act w hwH).1 RS.cur.2.2
        refine ⟨y, n, stUpd_keep hk ey (fun _ h => by cases h), ?_⟩
        rw [eyr]
        have e2 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
        rw [e2] at hrm
        exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
      -- Notice: `J1` holds at `σ`, while `reply1_jA` starts from `σ1`?
      -- Wait: `reply1` on FL4 runs from `s1` (which has `J1` at `σ`), and `stUpdA` on `σ1` sets `tcbState := .running`
      -- which produces the EXACT SAME state as `stUpdA` on `σ`!
      -- Even better: `reply1_jA` only needs `J1` at `σ`, and `σ3` from `σ` equals `σ3` from `σ1` because
      -- `replyRun_oneA` on `σ1` gives `stUpdA (ctxUpdA σ1 t x1 uc') t _ .running = stUpdA (ctxUpdA σ t x uc') t _ .running`!
      have hrq0 : σ.curThread ∉ σ.releaseQueue := hrq1
      have hy0 : ∃ y n, σ.kheap (scRenA m w) = some (.schedContext y n) ∧ 0 < y.scRefillMax := by
        obtain ⟨y, n, ey, eyr⟩ := E.j.1.rest.refillMax w hwC
        have hrm : L.rmax s w ≠ 0#u64 := (E.sys.ent.bxi.2.2.2.2.act w hwH).1 RS.cur.2.2
        refine ⟨y, n, ey, ?_⟩
        rw [eyr]
        have e2 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
        rw [e2] at hrm
        exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
      have hrepEq : ∀ (v : U64) (σ3 : Fl4SpecA64.State Unit),
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [v.bv]))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ).1 →
          ((), σ3) ∈ ((do
            Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, [v.bv]))
            Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ1).1 := by
        intro v σ3 h3
        have h0 := replyRun_oneA hk call v.bv fun uc' _ _ => by
          obtain ⟨y, n, ey, hpos⟩ := hy0
          refine schedulable_ofA (x := { x with tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })
            (n := n) (by simp [setObjA]) rfl hscx ?_ hpos hrq0
          have hne : scRenA m w ≠ σ.curThread := fun e => by rw [e, hk] at ey; cases ey
          simpa [setObjA, Function.update_of_ne hne] using ey
        have h1 := replyRun_oneA hk1 call v.bv fun uc' _ _ => by
          obtain ⟨y, n, ey, hpos⟩ := hy1
          refine schedulable_ofA (x := { { x with tcbState := .restart } with
              tcbArch := { x.tcbArch with tcbContext := uc' }, tcbState := .running })
            (n := n) (by simp [setObjA]) rfl hscx ?_ hpos hrq1
          have hne : scRenA m w ≠ σ.curThread := fun e => by rw [e, hk1] at ey; cases ey
          simpa [setObjA, Function.update_of_ne hne] using ey
        rw [h0] at h3; simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at h3
        rw [h1]; simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
        rw [h3]
        simp only [σ1, stUpdA, ctxUpdA, setObjA, Function.update_idem, replyCtxA]
      change (if ((L.mem s (peAF P j) &&& 1024#u64) != 0#u64) = true then do
          let s2 ← vspace.reply1 st (L.wr s (peAF P j) (L.mem s (peAF P j) &&& ~~~1024#u64)) (L.curW s) call 1#u64
          ok (core.result.Result.Ok (), s2, a)
        else do
          let s2 ← vspace.reply1 st (L.wr s (peAF P j) (L.mem s (peAF P j) &&& ~~~1024#u64)) (L.curW s) call 0#u64
          ok (core.result.Result.Ok (), s2, a)) ⦃ res => ArchTopPostA (L := L) AR Z OS m call σ D s a res ⦄
      by_cases hbit : ((L.mem s (peAF P j) &&& 1024#u64) != 0#u64) = true
      · rw [if_pos hbit]
        refine WP.spec_bind (reply1_jA E RS hvcR J1 T1 hks1 hcpu1 hcur1 hsc1 hiq1 hrm1 hk rfl hrq0 hscx hy0 call 1#u64)
          fun s2 ⟨σ3, hrep, J3, T3, C3⟩ => ?_
        refine (WP.spec_ok _).2 ⟨.testAndClearAccessed (specPtr fp), okD_memA hD, σ1, hset,
          σ1, [1], mem_liftED (by simp [Fl4SpecA64.performTestAndClearAccessed, Fl4Spec.NonDet.select]),
          Or.inr ⟨σ3, hrepEq 1#u64 σ3 hrep, J3, T3, fun hC => C3 (C1 hC)⟩⟩
      · rw [if_neg hbit]
        refine WP.spec_bind (reply1_jA E RS hvcR J1 T1 hks1 hcpu1 hcur1 hsc1 hiq1 hrm1 hk rfl hrq0 hscx hy0 call 0#u64)
          fun s2 ⟨σ3, hrep, J3, T3, C3⟩ => ?_
        refine (WP.spec_ok _).2 ⟨.testAndClearAccessed (specPtr fp), okD_memA hD, σ1, hset,
          σ1, [0], mem_liftED (by simp [Fl4SpecA64.performTestAndClearAccessed, Fl4Spec.NonDet.select]),
          Or.inr ⟨σ3, hrepEq 0#u64 σ3 hrep, J3, T3, fun hC => C3 (C1 hC)⟩⟩
    -- 2. Split `mp` first so we know whether `mapDataA mp asid va` is `none` or `some`
    cases mp with
    | false =>
      rw [dec_tca_errA ar s a fp rt asid va sz dev false call (Or.inl rfl),
        show mapDataA false asid va = none from rfl,
        dec_testClearS1A call _ xSlot cte exs _ _ _ _ none (fun _ _ h => by cases h)]
      have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
          (Fl4SpecA64.decodeTestAndClearAccessed (Z := Unit)
            (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none))).run σ =
          ({(.error .illegalOperation, σ)}, False) := run_liftME_errA rfl
      rw [hD, WP.spec_ok]
      exact ⟨rfl, rfl, .illegalOperation, rfl, Or.inl trivial⟩
    | true =>
      have hmd : mapDataA true asid va = some (asidOfA asid, va.bv) := rfl
      rw [hmd]
      -- Case split on `sz = .Huge`
      by_cases hH : sz = .Huge
      · subst hH
        rw [dec_tca_errA ar s a fp rt asid va .Huge dev true call (Or.inr rfl), WP.spec_ok]
        have hD : (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageTestAndClearAccessed)
            (args.map UScalar.bv) xSlot cte (.frameCap (specPtr fp) (vmRightsOfA rt) .armHugePage dev
              (some (asidOfA asid, va.bv))) exs).run σ = ({(.error .illegalOperation, σ)}, False) := by
          rcases hk : Fl4SpecA64.asidRootKind σ (asidOfA asid) with _ | k
          · rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inl hk)]
            exact run_liftME_errA (by unfold Fl4SpecA64.decodeTestAndClearAccessed; simp)
          · cases k with
            | stage1 =>
              rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inr hk)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeTestAndClearAccessed; simp)
            | stage2 =>
              rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .stage2 hk (by decide)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeExtTestAndClearAccessed; simp)
            | high =>
              rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .high hk (by decide)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeExtTestAndClearAccessed; simp)
        exact ⟨rfl, rfl, .illegalOperation, hD, Or.inl trivial⟩
      · have hsz : sz = .Small ∨ sz = .Large := by cases sz <;> simp_all
        rw [dec_tca_slA ar s a fp rt asid va sz hsz dev call]
        -- 3. `asid = 0`
        by_cases h0 : asid = 0#u64
        · rw [if_pos h0]
          simp only [error.illegal, bind_ok, WP.spec_ok]
          have ha0 : asidOfA asid = 0 := by subst h0; rfl
          refine ⟨rfl, rfl, .illegalOperation, ?_, Or.inl trivial⟩
          rcases hk : Fl4SpecA64.asidRootKind σ (asidOfA asid) with _ | k
          · rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inl hk)]
            exact run_liftME_errA (by unfold Fl4SpecA64.decodeTestAndClearAccessed; simp [ha0])
          · cases k with
            | stage1 =>
              rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inr hk)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeTestAndClearAccessed; simp [ha0])
            | stage2 =>
              rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .stage2 hk (by decide)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeExtTestAndClearAccessed; simp [ha0])
            | high =>
              rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .high hk (by decide)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeExtTestAndClearAccessed; simp [ha0])
        rw [if_neg h0]
        have ha0 : asidOfA asid ≠ 0 := asidOf_ne0A h16 h0
        -- 4. `hw_access_flag`
        rw [K.hwAccessFlag a, bind_ok]
        cases hhw : Fl4SpecA64.fl4A64Platform.hwAccessFlag with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, error.illegal, bind_ok, WP.spec_ok]
          refine ⟨rfl, rfl, .illegalOperation, ?_, Or.inl trivial⟩
          rcases hk : Fl4SpecA64.asidRootKind σ (asidOfA asid) with _ | k
          · rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inl hk)]
            exact run_liftME_errA (by unfold Fl4SpecA64.decodeTestAndClearAccessed; simp [hhw])
          · cases k with
            | stage1 =>
              rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inr hk)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeTestAndClearAccessed; simp [hhw])
            | stage2 =>
              rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .stage2 hk (by decide)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeExtTestAndClearAccessed; simp [hhw])
            | high =>
              rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .high hk (by decide)]
              exact run_liftME_errA (by unfold Fl4SpecA64.decodeExtTestAndClearAccessed; simp [hhw])
        | true =>
          simp only [↓reduceIte]
          -- 5. Split on `asidRootKind σ (asidOfA asid)`
          have hcond : ¬ (frameSizeOfA sz = .armHugePage ∨ asidOfA asid = 0 ∨ Fl4SpecA64.fl4A64Platform.hwAccessFlag = false) := by
            rintro (h | h | h)
            · rcases hsz with rfl | rfl <;> cases h
            · exact ha0 h
            · rw [hhw] at h; cases h
          rcases hk : Fl4SpecA64.asidRootKind σ (asidOfA asid) with _ | k
          · -- No root for `asid`
            rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inl hk)]
            obtain ⟨r, hfind, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) E.j.1.vs h16)
            rcases r with w | lf
            · obtain ⟨hv, -⟩ := rawKindE E.j.1.vs E.j.2.2.1.obj hrel
              have hne : Fl4SpecA64.asidRootKind σ (asidOfA asid) ≠ none := by
                unfold Fl4SpecA64.asidRootKind asidOfA; rw [hv]; simp
              exact absurd hk hne
            · rw [frame_root_errA hfind, bind_ok]
              simp only [error.invalid_cap, bind_ok, WP.spec_ok]
              have hspecF : (Fl4SpecA64.findVspaceForAsid (Z := Unit) (asidOfA asid)).run σ =
                  ({(.error .invalidRoot, σ)}, False) := by
                have hn : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = none := hrel
                exact findVs_noneA hn
              have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
                  (Fl4SpecA64.decodeTestAndClearAccessed (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
                    (some (asidOfA asid, va.bv))))).run σ = ({(.error (.invalidCapability 0), σ)}, False) := by
                refine run_liftME_errA ?_
                unfold Fl4SpecA64.decodeTestAndClearAccessed
                dsimp only
                rw [if_neg hcond]
                rw [run_bind_errorD ((run_handleE_errA hspecF).trans rfl)]
              exact ⟨rfl, rfl, .invalidCapability 0, hD, Or.inr ⟨0#u64, rfl, rfl⟩⟩
          cases k with
          | stage1 =>
            rw [dec_testClearS1A call _ xSlot cte exs _ _ _ _ _ (fun _ _ h => by cases h; exact Or.inr hk)]
            have hS1 : ∀ r, Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some r →
                Fl4SpecA64.rootKindAt σ r = .stage1 := fun r hr => by
              obtain ⟨r', hr', hk'⟩ := asidRootKind_someX hk
              rw [hr] at hr'; cases hr'; exact hk'
            obtain ⟨r, hfind, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) E.j.1.vs h16)
            rcases r with w | lf
            swap
            · obtain ⟨r', hr', -⟩ := asidRootKind_someX hk
              have hn : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = none := hrel
              rw [hn] at hr'; cases hr'
            obtain ⟨htag, hwS1, hw0, hv⟩ := raw_s1A E.j.1.vs E.j.2.2.1.obj hS1 hrel
            have hspecF : (Fl4SpecA64.findVspaceForAsid (Z := Unit) (asidOfA asid)).run σ =
                ({(.ok (specPtr w), σ)}, False) := findVs_runA hv (hS1 _ hv)
            rw [frame_root_s1A hfind htag, bind_ok]
            have hreachW := vsReachA_of_vspaceForAsid E.j.1.vs E.j.2.2.1.obj hwS1 hv
            have hme := mapped_entry_s1A E.j.1.vs hwS1 hw0 hreachW (frCapA fp sz rt dev true false asid va)
            obtain ⟨o, ho, hmeo⟩ := spec_ex_fd hme
            refine WP.spec_bind (Pₘ := fun o' => o' = o) (by rw [ho]; exact (WP.spec_ok _).2 rfl) fun o' ho' => ?_
            subst o'
            cases o with
            | none =>
              simp only [error.invalid_cap, bind_ok, WP.spec_ok]
              have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
                  (Fl4SpecA64.decodeTestAndClearAccessed (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
                    (some (asidOfA asid, va.bv))))).run σ = ({(.error (.invalidCapability 0), σ)}, False) := by
                refine run_liftME_errA ?_
                unfold Fl4SpecA64.decodeTestAndClearAccessed
                dsimp only
                rw [if_neg hcond, run_bind_okD (run_handleE_okA hspecF),
                  run_bind_okD (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl)]
                rw [lookupFrame_of_pteA]
                cases hlf : Fl4SpecA64.lookupFramePte (specPtr w) va.bv (Fl4SpecA64.ptesOf σ) with
                | none => rfl
                | some x =>
                  dsimp only [Option.map]
                  rw [if_neg (hmeo x.1 x.2 hlf)]; rfl
              exact ⟨rfl, rfl, .invalidCapability 0, hD, Or.inr ⟨0#u64, rfl, rfl⟩⟩
            | some lu =>
              dsimp only
              obtain ⟨pte, hlf, hbase, -⟩ := hmeo
              obtain ⟨P, j, hPS1, hj, hsl⟩ := mapped_entry_s1_slotA E.j.1.vs hwS1 hw0 hreachW _ ho
              rw [hsl]
              have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
                  (Fl4SpecA64.decodeTestAndClearAccessed (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
                    (some (asidOfA asid, va.bv))))).run σ =
                  ({(.ok (.testAndClearAccessed (specPtr fp)), σ)}, False) := by
                refine run_liftME_okA ?_
                unfold Fl4SpecA64.decodeTestAndClearAccessed
                dsimp only
                rw [if_neg hcond, run_bind_okD (run_handleE_okA hspecF),
                  run_bind_okD (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl),
                  lookupFrame_of_pteA, hlf]
                dsimp only [Option.map]
                rw [if_pos ⟨rfl, hbase⟩]; rfl
              exact hsucc P j (Or.inl hPS1) hj _ hD
          | stage2 =>
            rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .stage2 hk (by decide)]
            obtain ⟨r, hfind, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) E.j.1.vs h16)
            obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
            rcases r with w | lf
            swap
            · have hn : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = none := hrel
              rw [hn] at hv0; cases hv0
            obtain ⟨hv, hkind⟩ := rawKindE E.j.1.vs E.j.2.2.1.obj hrel
            have hv' : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some (specPtr (untagA w)) := hv
            rw [hv'] at hv0; cases hv0
            rcases hkind with ⟨-, h⟩ | ⟨ht1, -, -⟩ | ⟨-, -, h⟩
            · rw [h] at hk0; cases hk0
            · rw [frame_root_s2A hfind ht1, bind_ok]
              simp only [error.invalid_cap, bind_ok, WP.spec_ok]
              have hferr : (Fl4SpecA64.findExtRoot (Z := Unit) .high (asidOfA asid)).run σ =
                  ({(.error .invalidRoot, σ)}, False) := by
                rw [findExtRoot_runX]; simp [extRootResX, hv', hk0]
              have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
                  (Fl4SpecA64.decodeExtTestAndClearAccessed (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
                    (some (asidOfA asid, va.bv))))).run σ = ({(.error (.invalidCapability 0), σ)}, False) := by
                refine run_liftME_errA ?_
                unfold Fl4SpecA64.decodeExtTestAndClearAccessed
                dsimp only
                rw [if_neg hcond, run_bind_errorD ((run_handleE_errA hferr).trans rfl)]
              exact ⟨rfl, rfl, .invalidCapability 0, hD, Or.inr ⟨0#u64, rfl, rfl⟩⟩
            · rw [h] at hk0; cases hk0
          | high =>
            have hva : VaOkE va := E.j.1.vaOkE (hab.isSlot E.j.1.place) hcap
            rw [dec_testClearExtA call _ xSlot cte exs _ _ _ _ _ _ .high hk (by decide)]
            obtain ⟨r, hfind, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) E.j.1.vs h16)
            obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
            rcases r with w | lf
            swap
            · have hn : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = none := hrel
              rw [hn] at hv0; cases hv0
            obtain ⟨hv, hkind⟩ := rawKindE E.j.1.vs E.j.2.2.1.obj hrel
            have hv' : Fl4SpecA64.vspaceForAsid (asidOfA asid) σ = some (specPtr (untagA w)) := hv
            rw [hv'] at hv0; cases hv0
            rcases hkind with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ht2, hyY, -⟩
            · rw [h] at hk0; cases hk0
            · rw [h] at hk0; cases hk0
            · rw [frame_root_hiA hfind ht2, bind_ok]
              have hspecF : (Fl4SpecA64.findExtRoot (Z := Unit) .high (asidOfA asid)).run σ =
                  ({(.ok (specPtr (untagA w)), σ)}, False) := by
                rw [findExtRoot_runX]; simp [extRootResX, hv', hk0]
              have hactY := activeHighRootA_of_vspaceForAsid E.j.1.vs E.j.2.2.1.obj hyY hv'
              have hme := mapped_entry_hiE E.j.1.vs E.j.1.ext hyY hactY (frCapA fp sz rt dev true false asid va) hva
              obtain ⟨o, ho, hmeo⟩ := spec_ex_fd hme
              refine WP.spec_bind (Pₘ := fun o' => o' = o) (by rw [ho]; exact (WP.spec_ok _).2 rfl) fun o' ho' => ?_
              subst o'
              cases o with
              | none =>
                simp only [error.invalid_cap, bind_ok, WP.spec_ok]
                have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
                    (Fl4SpecA64.decodeExtTestAndClearAccessed (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
                      (some (asidOfA asid, va.bv))))).run σ = ({(.error (.invalidCapability 0), σ)}, False) := by
                  refine run_liftME_errA ?_
                  unfold Fl4SpecA64.decodeExtTestAndClearAccessed
                  dsimp only
                  rw [if_neg hcond, run_bind_okD (run_handleE_okA hspecF),
                    run_bind_okD (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl)]
                  rw [hmeo]; rfl
                exact ⟨rfl, rfl, .invalidCapability 0, hD, Or.inr ⟨0#u64, rfl, rfl⟩⟩
              | some lu =>
                dsimp only
                obtain ⟨pos, pte, hlf, -⟩ := hmeo
                obtain ⟨P, j, hPY, hj, hsl⟩ := mapped_entry_hi_slotE E.j.1.vs E.j.1.ext hyY hactY _ hva ho
                rw [hsl]
                have hD : (Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4ArchInvocation.testAndClearAccessed
                    (Fl4SpecA64.decodeExtTestAndClearAccessed (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
                      (some (asidOfA asid, va.bv))))).run σ =
                    ({(.ok (.testAndClearAccessed (specPtr fp)), σ)}, False) := by
                  refine run_liftME_okA ?_
                  unfold Fl4SpecA64.decodeExtTestAndClearAccessed
                  dsimp only
                  rw [if_neg hcond, run_bind_okD (run_handleE_okA hspecF),
                    run_bind_okD (liftE_runA (m := Fl4Spec.NonDet.gets _) rfl), hlf]
                  rfl
                exact hsucc P j hPY hj _ hD

end test_clear

end

end Fl4ProofsA64.P3
