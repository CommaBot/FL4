/-
P3 (line mmuAD, Wave 3 step (c)): **decode facts of the VM decoders** (spec only). Every successful outcome of
`decodeEptInvocation`, `decodePageMapEpt`, `decodeEptAsidPoolAssign`, `decodeVcpuInvocation` and `decodeSetEptRoot`
names the invoked slot / cap / extra caps it will write; `fl4DecodeInvocationV_vmDec` collects them for the extended
decoder, and `fl4DecodeInvocationV_base` says its `.base` outcomes are outcomes of the native decoder. No named premise.
-/
import Fl4Spec.Ext.VirtDispatch
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec

noncomputable section

set_option maxHeartbeats 1000000

/-- Every `.ok` outcome of `m`, from any state, satisfies `P`. -/
def OkR {ε α : Type} (P : α → Prop) (m : NonDetE (State Unit) ε α) : Prop :=
  ∀ σ a s, ((.ok a, s) : Except ε α × State Unit) ∈ (m.run σ).1 → P a

section
variable {ε α β : Type}

theorem okr_bind' {P : β → Prop} {Q : α → Prop} {m : NonDetE (State Unit) ε α} {g : α → NonDetE (State Unit) ε β}
    (hm : OkR Q m) (hg : ∀ a, Q a → OkR P (g a)) : OkR P (m >>= g) := by
  intro σ b s hb
  rw [ExceptT.run_bind] at hb
  obtain ⟨⟨r, s'⟩, hz, hb⟩ := hb
  cases r with
  | error e =>
    dsimp only at hb
    have h := Set.mem_singleton_iff.1 hb; simp at h
  | ok a => exact hg a (hm σ a s' hz) s' b s hb

theorem okr_bind {P : β → Prop} {m : NonDetE (State Unit) ε α} {g : α → NonDetE (State Unit) ε β}
    (hg : ∀ a, OkR P (g a)) : OkR P (m >>= g) :=
  okr_bind' (Q := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => hg a

theorem okr_returnOk {P : α → Prop} {a : α} (h : P a) : OkR P (NonDetE.returnOk a : NonDetE (State Unit) ε α) := by
  intro σ b s hb
  have e := Set.mem_singleton_iff.1 hb
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  obtain ⟨rfl, -⟩ := e; exact h

theorem okr_throw {P : α → Prop} (e : ε) : OkR P (NonDetE.throwError e : NonDetE (State Unit) ε α) := by
  intro σ _ s hb
  have e := Set.mem_singleton_iff.1 hb; simp at e

theorem okr_ite {P : α → Prop} {c : Prop} [Decidable c] {m1 m2 : NonDetE (State Unit) ε α}
    (h1 : c → OkR P m1) (h2 : ¬ c → OkR P m2) : OkR P (if c then m1 else m2) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem okr_liftME {P : β → Prop} {f : α → β} {m : NonDetE (State Unit) ε α} (h : OkR (fun a => P (f a)) m) :
    OkR P (NonDetE.liftME f m) := by
  unfold NonDetE.liftME
  exact okr_bind' h fun _ ha => okr_returnOk ha

end

/-! ## The VM decoders -/

/-- What a decoded guest page-table invocation writes, in terms of the invoked cap, its slot and the extra caps. -/
def EptDec (cap : Cap) (slot : CslotPtr) (ex : List (Cap × CslotPtr)) : EptInvocation → Prop
  | .tableMap p l sl _ _ _ _ => sl = slot ∧ cap = .archObjectCap (.eptCap p l none) ∧ l ≠ 0
  | .tableUnmap p l m sl => sl = slot ∧ cap = .archObjectCap (.eptCap p l m) ∧ l ≠ 0
  | .frameMap newCap sl _ _ _ => sl = slot ∧ ∃ dev p R mt sz mt' m',
      cap = .archObjectCap (.pageCap dev p R mt sz none) ∧ newCap = .pageCap dev p R mt' sz m'
  | .frameUnmap c sl => sl = slot ∧ cap = .archObjectCap c ∧ ∃ dev p R sz m, c = .pageCap dev p R .vmEptMap sz m
  | .poolAssign _ pool sl => (∃ b, cap = .archObjectCap (.asidPoolCap pool b)) ∧
      ∃ r rest, ex = (.archObjectCap (.eptCap r 0 none), sl) :: rest

/-- What a decoded VCPU invocation names. -/
def VcpuDec (v : ObjRef) (ex : List (Cap × CslotPtr)) : VcpuInvocation → Prop
  | .setTcb v' t => v' = v ∧ ∃ s rest, ex = (.threadCap t, s) :: rest
  | .enableIoPort v' _ _ c sl => v' = v ∧ (∃ f l o, c = .ioPortCap f l o) ∧ ∃ rest, ex = (.archObjectCap c, sl) :: rest
  | .writeRegisters v' _ => v' = v
  | .flushTlb v' => v' = v
  | .readVmcs v' _ => v' = v
  | .writeVmcs v' _ _ => v' = v
  | .readVmcb v' _ _ => v' = v
  | .writeVmcb v' _ _ => v' = v
  | .readMsr v' _ => v' = v
  | .readVmxMisc => True
  | .writeMsr v' _ _ => v' = v
  | .disableIoPort v' _ _ => v' = v

/-- What a decoded TCBSetEPTRoot names: the derived cap is the mapped level-0 EPT cap in the source slot. -/
def SetEptDec (t : ObjRef) (ex : List (Cap × CslotPtr)) (i : SetEptRootInvocation) : Prop :=
  i.target = t ∧ ∃ r m rest, ex = (.archObjectCap (.eptCap r 0 (some m)), i.srcSlot) :: rest ∧
    i.newCap = .archObjectCap (.eptCap r 0 (some m))

theorem okr_decodeEptInvocation (label : Data) (args : List Data) (slot : CslotPtr) (p : ObjRef) (l : Nat)
    (m : Option (Asid × VSpaceRef)) (ex : List (Cap × CslotPtr)) :
    OkR (EptDec (.archObjectCap (.eptCap p l m)) slot ex)
      (decodeEptInvocation (Z := Unit) label args slot (.eptCap p l m) ex) := by
  unfold decodeEptInvocation
  dsimp only
  refine okr_ite (fun _ => okr_throw _) fun hl => ?_
  refine okr_ite (fun _ => ?_) fun _ => ?_
  · exact okr_bind fun _ => okr_bind fun _ => okr_returnOk ⟨rfl, rfl, hl⟩
  refine okr_ite (fun _ => ?_) fun _ => okr_throw _
  cases ex with
  | nil => exact okr_throw _
  | cons a rest =>
    obtain ⟨rootCap, s⟩ := a
    dsimp only
    refine okr_ite (fun _ => okr_throw _) fun _ => ?_
    refine okr_ite (fun _ => okr_throw _) fun hm => ?_
    have e : m = none := by simpa using hm
    subst e
    refine okr_bind fun _ => okr_bind fun ⟨_, _⟩ => okr_bind fun _ => okr_bind fun ⟨_, _⟩ => okr_bind fun _ => ?_
    exact okr_returnOk ⟨rfl, rfl, hl⟩

theorem pageCap_ite (c : Prop) [Decidable c] (dev : Bool) (p : ObjRef) (R : VMRights) (sz : VMPageSize)
    (a b : VMMapType) (x y : Option (Asid × VSpaceRef)) :
    (if c then ArchCap.pageCap dev p R a sz x else .pageCap dev p R b sz y) =
      .pageCap dev p R (if c then a else b) sz (if c then x else y) := by
  split <;> rfl

theorem okr_decodePageMapEpt (args : List Data) (slot : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) :
    OkR (EptDec (.archObjectCap cap) slot ex) (decodePageMapEpt (Z := Unit) args slot cap ex) := by
  unfold decodePageMapEpt
  refine okr_ite (fun _ => okr_throw _) fun _ => ?_
  refine okr_bind fun _ => ?_
  dsimp only
  split
  · refine okr_bind fun ⟨_, _⟩ => okr_bind fun _ => okr_bind fun _ => okr_bind fun _ => okr_bind fun ⟨_, _⟩ =>
      okr_bind fun _ => okr_returnOk ?_
    exact ⟨rfl, _, _, _, _, _, _, _, rfl, pageCap_ite _ _ _ _ _ _ _ _ _⟩
  · exact okr_throw _

theorem okr_decodeEptAsidPoolAssign (p : ObjRef) (base : Asid) (r : ObjRef) (sl slot : CslotPtr)
    (rest : List (Cap × CslotPtr)) :
    OkR (EptDec (.archObjectCap (.asidPoolCap p base)) slot ((.archObjectCap (.eptCap r 0 none), sl) :: rest))
      (decodeEptAsidPoolAssign (Z := Unit) p base sl) := by
  unfold decodeEptAsidPoolAssign
  refine okr_bind fun _ => okr_bind fun _ => okr_bind fun _ => okr_bind fun _ => okr_bind fun _ =>
    okr_bind fun _ => okr_bind fun _ => okr_bind fun _ => okr_returnOk ?_
  exact ⟨⟨_, rfl⟩, _, _, rfl⟩

theorem okr_decodeVcpuInvocation (label : Data) (args : List Data) (v : ObjRef) (ex : List (Cap × CslotPtr)) :
    OkR (VcpuDec v ex) (decodeVcpuInvocation (Z := Unit) label args v ex) := by
  unfold decodeVcpuInvocation
  dsimp only
  repeat' (first
    | exact okr_throw _
    | (refine okr_returnOk ?_; first
        | exact rfl
        | exact trivial
        | exact ⟨rfl, _, _, rfl⟩
        | exact ⟨rfl, ⟨_, _, _, rfl⟩, _, rfl⟩)
    | refine okr_bind fun _ => ?_
    | split)

theorem okr_decodeSetEptRoot (t : ObjRef) (ex : List (Cap × CslotPtr)) :
    OkR (SetEptDec t ex) (decodeSetEptRoot (Z := Unit) t ex) := by
  unfold decodeSetEptRoot
  split
  · exact okr_throw _
  · split
    · refine okr_bind' (Q := fun d => d = _) (m := deriveCap _ _) ?_ fun d hd => okr_returnOk ⟨rfl, _, _, _, rfl, hd⟩
      unfold deriveCap archDeriveCap
      exact okr_returnOk rfl
    · exact okr_throw _

/-! ## The extended decoder -/

/-- The decode facts of the VM invocations (nothing is said of `.base`; see `fl4DecodeInvocationV_base`). -/
def VmDec (cap : Cap) (slot : CslotPtr) (ex : List (Cap × CslotPtr)) : Fl4InvocationV → Prop
  | .base _ => True
  | .vcpu i => ∃ v, cap = .archObjectCap (.vcpuCap v) ∧ VcpuDec v ex i
  | .ept i => EptDec cap slot ex i
  | .setEptRoot i => ∃ t, cap = .threadCap t ∧ SetEptDec t ex i

theorem fl4DecodeInvocationV_vmDec (fp : Bool) (label : Data) (args : List Data) (ci : CapRef) (slot : CslotPtr)
    (cap : Cap) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) :
    OkR (VmDec cap slot ex) (fl4DecodeInvocationV (Z := Unit) fp label args ci slot cap ex buf) := by
  have base : ∀ m : SEMonad Unit Fl4Invocation, OkR (VmDec cap slot ex) (NonDetE.liftME Fl4InvocationV.base m) :=
    fun _ => okr_liftME fun _ _ _ _ => trivial
  unfold fl4DecodeInvocationV
  dsimp only
  split
  · exact okr_liftME fun σ a s h => ⟨_, rfl, okr_decodeVcpuInvocation _ _ _ _ σ a s h⟩
  · exact okr_liftME (okr_decodeEptInvocation _ _ _ _ _ _ _)
  · refine okr_ite (fun _ => okr_liftME (okr_decodePageMapEpt _ _ _ _)) fun _ => ?_
    refine okr_ite (fun _ => okr_throw _) fun _ => ?_
    refine okr_ite (fun h => okr_returnOk ?_) fun _ => base _
    obtain ⟨rfl, hm, -⟩ := h
    exact ⟨rfl, rfl, _, _, _, _, _, rfl⟩
  · refine okr_ite (fun h => okr_liftME ?_) fun _ => base _
    obtain ⟨-, h⟩ := h
    cases ex with
    | nil => simp [startsWithEptRoot] at h
    | cons a rest =>
      obtain ⟨c, sl⟩ := a
      unfold startsWithEptRoot at h
      split at h
      · rename_i heq
        cases heq
        exact okr_decodeEptAsidPoolAssign _ _ _ _ _ _
      · simp at h
  · refine okr_ite (fun _ => okr_liftME ?_) fun _ => base _
    exact fun σ a s h => ⟨_, rfl, okr_decodeSetEptRoot _ _ σ a s h⟩
  · exact okr_ite (fun _ => okr_throw _) fun _ => base _
  · exact base _

/-- A `.base` outcome of the extended decoder is an outcome of the native one, from the same state to the same state. -/
theorem fl4DecodeInvocationV_base (fp : Bool) (label : Data) (args : List Data) (ci : CapRef) (slot : CslotPtr)
    (cap : Cap) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) (σ s : State Unit) (b : Fl4Invocation)
    (h : ((.ok (.base b), s) : Except SyscallError Fl4InvocationV × State Unit) ∈
      ((fl4DecodeInvocationV (Z := Unit) fp label args ci slot cap ex buf).run σ).1) :
    (Except.ok b, s) ∈ ((fl4DecodeInvocation (Z := Unit) fp label args ci slot cap ex buf).run σ).1 := by
  -- an outcome of a VM branch is never `.base`
  have vm : ∀ {α : Type} (f : α → Fl4InvocationV) (_ : ∀ a, f a ≠ .base b) (m : SEMonad Unit α),
      ((.ok (.base b), s) : Except SyscallError Fl4InvocationV × State Unit) ∉ ((NonDetE.liftME f m).run σ).1 :=
    fun f hf m hm => (okr_liftME (P := fun x => x ≠ .base b) (m := m) fun _ a _ _ => hf a) σ _ s hm rfl
  have base : ((.ok (.base b), s) : Except SyscallError Fl4InvocationV × State Unit) ∈
        ((NonDetE.liftME Fl4InvocationV.base (fl4DecodeInvocation (Z := Unit) fp label args ci slot cap ex buf)).run σ).1 →
      (Except.ok b, s) ∈ ((fl4DecodeInvocation (Z := Unit) fp label args ci slot cap ex buf).run σ).1 := by
    intro hm
    unfold NonDetE.liftME at hm
    rw [ExceptT.run_bind] at hm
    obtain ⟨⟨r, s'⟩, hz, hm⟩ := hm
    cases r with
    | error e =>
      dsimp only at hm
      have h := Set.mem_singleton_iff.1 hm; simp at h
    | ok a =>
      have e := Set.mem_singleton_iff.1 hm
      simp only [Prod.mk.injEq, Except.ok.injEq, Fl4InvocationV.base.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hz
  have thr : ∀ e : SyscallError, ((.ok (.base b), s) : Except SyscallError Fl4InvocationV × State Unit) ∉
      ((NonDetE.throwError e : SEMonad Unit Fl4InvocationV).run σ).1 :=
    fun e hm => (okr_throw (P := fun _ => False) e) σ _ s hm
  unfold fl4DecodeInvocationV at h
  dsimp only at h
  split at h
  · exact absurd h (vm _ (fun _ => by simp) _)
  · exact absurd h (vm _ (fun _ => by simp) _)
  · split at h
    · exact absurd h (vm _ (fun _ => by simp) _)
    split at h
    · exact absurd h (thr _)
    split at h
    · have e := Set.mem_singleton_iff.1 h; simp at e
    · exact base h
  · split at h
    · exact absurd h (vm _ (fun _ => by simp) _)
    · exact base h
  · split at h
    · exact absurd h (vm _ (fun _ => by simp) _)
    · exact base h
  · split at h
    · exact absurd h (thr _)
    · exact base h
  · exact base h

end

end Fl4Proofs.P3.VmFin
