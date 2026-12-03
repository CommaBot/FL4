/-
P3 (line mmuAD, gen 42b82, the Architect's ruling item 2): **the error (preemption) outcomes of the extended
invocation handler leave the current thread not `runningVM`** (spec only; `hiVF_err_nrvm`).

`fl4HandleInvocationVF` (HandleTopG's `hiG` at `fl4DecodeInvocationV` / `fl4PerformInvocationVF`) has an `error`
outcome only from its dispatcher, which starts after `setThreadState thread .restart` of the thread read at the entry;
the lookup and decode phases keep the current thread (P3/SpecInvNtfnQC's `CTK` frame), so the dispatcher starts from a
state whose current thread is `restart`, and P3/VmPerfRvm's `perfCtNVmVF` keeps that thread not `runningVM`.

* The `CTK` leaves of the VCPU / EPT decoders (read-only: P3/VmDelFinSpec's `KeepSt` lookups `getVcpu`, `getEpt`,
  `findGuestRoot`, `guestLookupSlot`), `ct_decodeVcpuInvocationV`, `ct_decodeEptInvocationV`, `ct_decodePageMapEptV`,
  `ct_decodeEptAsidPoolAssignV`, `ct_decodeSetEptRootV`, **`ct_fl4DecodeInvocationV`** (as P3/VirtNoRunStep's
  `ns_fl4DecodeInvocationV`).
* `ErrK P Q m`: every `error` outcome of `m` from a `P` state satisfies `Q`; `errK_liftE`, `errK_bind`.
* `sts_restart_nrvm`: `setThreadState t .restart` of the current thread leaves it not `runningVM`.
* **`hiG_err_nrvm`** (any decoder keeping the current thread, any dispatcher keeping `¬ RunningVM`), its instance
  **`hiVF_err_nrvm`**: every `error` outcome `y` of `fl4HandleInvocationVF onCore remoteCur rep …` has
  `¬ RunningVM y.2` (no hypothesis on the start state).

No named premise. New file (spec only).
-/
import Fl4Proofs.P3.VmPerfRvm
import Fl4Proofs.P3.SpecInvNtfnQC4
import Fl4Proofs.P3.SpecInvNtfnQ
import Fl4Proofs.P3.SpecInvFaultTcbsH2
import Fl4Proofs.P3.VmDelFinSpec
import Fl4Proofs.P3.VirtR7e
import Fl4Proofs.P3.HandleTopG
import Fl4Proofs.P3.ResetFin
import Fl4Proofs.P3.XTopJointMidRunS
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec

noncomputable section

set_option maxHeartbeats 1000000

variable {cq : ObjRef}

/-! ## The current-thread frame of the extended decoder -/

theorem ct_getVcpuV (v : ObjRef) : CTK cq (getVcpu (Z := Unit) v) := ik_of_keepSt (keepSt_getVcpu v) _
macro_rules | `(tactic| ct_leaf) => `(tactic| with_reducible exact ct_getVcpuV _)

theorem ct_getEptV (p : ObjRef) : CTK cq (getEpt (Z := Unit) p) := ik_of_keepSt (keepSt_getEpt p) _
macro_rules | `(tactic| ct_leaf) => `(tactic| with_reducible exact ct_getEptV _)

theorem ct_findGuestRootV (asid : Asid) : CTKE cq (findGuestRoot (Z := Unit) asid) :=
  ik_of_keepSt (keepSt_findGuestRoot asid) _
macro_rules | `(tactic| ct_leaf) => `(tactic| with_reducible exact ct_findGuestRootV _)

theorem ct_guestLookupSlotV (root : ObjRef) (gpa : Word) (level : Nat) :
    CTKE cq (guestLookupSlot (Z := Unit) root gpa level) :=
  ik_of_keepSt (keepSt_guestLookupSlot root gpa level) _
macro_rules | `(tactic| ct_leaf) => `(tactic| with_reducible exact ct_guestLookupSlotV _ _ _)

theorem ct_decodeVcpuInvocationV (label : Data) (args : List Data) (v : ObjRef) (ex : List (Cap × CslotPtr)) :
    CTKE cq (decodeVcpuInvocation (Z := Unit) label args v ex) := by
  unfold decodeVcpuInvocation; ct_auto

theorem ct_decodeEptInvocationV (label : Data) (args : List Data) (slot : CslotPtr) (c : ArchCap)
    (ex : List (Cap × CslotPtr)) : CTKE cq (decodeEptInvocation (Z := Unit) label args slot c ex) := by
  unfold decodeEptInvocation eptCapRoot guestSlot; ct_auto

theorem ct_decodePageMapEptV (args : List Data) (slot : CslotPtr) (c : ArchCap) (ex : List (Cap × CslotPtr)) :
    CTKE cq (decodePageMapEpt (Z := Unit) args slot c ex) := by
  unfold decodePageMapEpt eptCapRoot guestSlot; ct_auto

theorem ct_decodeEptAsidPoolAssignV (p : ObjRef) (b : Asid) (x : CslotPtr) :
    CTKE cq (decodeEptAsidPoolAssign (Z := Unit) p b x) := by
  unfold decodeEptAsidPoolAssign; ct_auto

theorem ct_decodeSetEptRootV (t : ObjRef) (ex : List (Cap × CslotPtr)) :
    CTKE cq (decodeSetEptRoot (Z := Unit) t ex) := by
  unfold decodeSetEptRoot; ct_auto

/-- **The extended decode keeps the current thread** (as `ns_fl4DecodeInvocationV`). -/
theorem ct_fl4DecodeInvocationV (fp : Bool) (label : Data) (args : List Data) (ci : CapRef) (slot : CslotPtr)
    (cap : Cap) (ex : List (Cap × CslotPtr)) (buf : Option ObjRef) :
    CTKE cq (fl4DecodeInvocationV (Z := Unit) fp label args ci slot cap ex buf) := by
  have hb : CTKE cq (NonDetE.liftME Fl4InvocationV.base
      (fl4DecodeInvocation (Z := Unit) fp label args ci slot cap ex buf)) :=
    ike_liftME _ (ct_fl4DecodeInvocation _ _ _ _ _ _ _ _)
  unfold fl4DecodeInvocationV
  split
  · exact ike_liftME _ (ct_decodeVcpuInvocationV _ _ _ _)
  · exact ike_liftME _ (ct_decodeEptInvocationV _ _ _ _ _)
  · split
    · exact ike_liftME _ (ct_decodePageMapEptV _ _ _ _)
    · split
      · exact ike_throw _
      · split
        · exact ike_returnOk _
        · exact hb
  · split
    · exact ike_liftME _ (ct_decodeEptAsidPoolAssignV _ _ _)
    · exact hb
  · split
    · exact ike_liftME _ (ct_decodeSetEptRootV _ _)
    · exact hb
  · split
    · exact ike_throw _
    · exact hb
  · exact hb

end

end Fl4Proofs.P3.SInv

namespace Fl4Proofs.P3
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

/-- Every `error` outcome of `m` from a `P` state satisfies `Q`. -/
def ErrK (P Q : State Unit → Prop) {α : Type} (m : NonDetE (State Unit) Unit α) : Prop :=
  ∀ σ, P σ → ∀ y ∈ (m.run σ).1, y.1 = .error () → Q y.2

theorem errK_liftE {P Q : State Unit → Prop} {α : Type} (m : NonDet (State Unit) α) :
    ErrK P Q (NonDetE.liftE (ε := Unit) m) := by
  intro σ _ y hy he
  obtain ⟨x, -, rfl⟩ := MidRun.mem_liftE_inv' hy
  cases he

theorem errK_bind {P Q : State Unit → Prop} {α β : Type} {m : NonDetE (State Unit) Unit α}
    {f : α → NonDetE (State Unit) Unit β} (hm : IKE P m) (hm' : ErrK P Q m) (hf : ∀ a, ErrK P Q (f a)) :
    ErrK P Q (m >>= f) := by
  intro σ hP y hy he
  obtain ⟨z, hz, ⟨a, hza, hy'⟩ | ⟨e, hze, rfl⟩⟩ := mem_bindE_inv hy
  · exact hf a z.2 (hm σ hP z hz) y hy' he
  · cases e; exact hm' σ hP z hz hze

/-- `setThreadState t .restart` of the current thread leaves it not `runningVM`. -/
theorem sts_restart_nrvm {t : ObjRef} {σ : State Unit} (hc : σ.curThread = t) {x : Unit × State Unit}
    (hx : x ∈ (setThreadState (Z := Unit) t .restart σ).1) : ¬ RunningVM x.2 := by
  unfold setThreadState at hx
  obtain ⟨u, hu, hx'⟩ := mem_bind_elim hx
  obtain ⟨x0, -, hu2⟩ := SInv.mem_threadSet hu
  have hk : x.2.kheap t = some (.tcb { x0 with tcbState := .restart }) :=
    SInv.setThreadStateAct_kheap t (P := fun k => k t = some (.tcb { x0 with tcbState := .restart })) u.2
      (by rw [hu2]; simp) x hx'
  have hct : x.2.curThread = t :=
    SInv.ct_setThreadStateAct (cq := t) t u.2 (by rw [hu2]; exact hc) x hx'
  rintro ⟨xt, hk', hr⟩
  rw [hct, hk] at hk'
  cases hk'
  cases hr

section
variable {ι : Type}

/-- **An `error` outcome of `hiG` leaves the current thread not `runningVM`** (module docstring): for a decoder
keeping the current thread and a dispatcher keeping `¬ RunningVM`. -/
theorem hiG_err_nrvm
    {dec : Bool → Data → List Data → CapRef → CslotPtr → Cap → List (Cap × CslotPtr) → Option ObjRef →
      SEMonad Unit ι}
    {perf : Bool → Bool → Bool → ι → PMonad Unit (List Data)}
    (hdec : ∀ c fp l args cptr sl cap ex buf, CTKE c (dec fp l args cptr sl cap ex buf))
    (hperf : ∀ blk call don inv σ1 y, y ∈ ((perf blk call don inv).run σ1).1 → ¬ RunningVM σ1 → ¬ RunningVM y.2)
    {rep calling blocking canDonate firstPhase : Bool} {cptr : CapRef} {σ : State Unit}
    {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((hiG (Z := Unit) dec perf rep calling blocking canDonate firstPhase cptr).run σ).1)
    (he : y.1 = .error ()) : ¬ RunningVM y.2 := by
  unfold hiG at hy
  obtain ⟨z, hz, ⟨t, hzt, hy'⟩ | ⟨e, hze, rfl⟩⟩ := mem_bindE_inv hy
  swap
  · obtain ⟨x, -, rfl⟩ := MidRun.mem_liftE_inv' hz; cases hze
  obtain ⟨x, hx, rfl⟩ := MidRun.mem_liftE_inv' hz
  have hx1 : x = (σ.curThread, σ) := hx
  subst hx1
  cases hzt
  refine (?_ : ErrK (fun s => s.curThread = σ.curThread) (fun s => ¬ RunningVM s) _) σ rfl y hy' he
  unfold syscall withoutPreemption
  refine errK_bind (ike_liftE (ct_getMessageInfo _)) (errK_liftE _) fun info => ?_
  refine errK_bind (ike_liftE (VirtR7e.ik_lookupPart _ _ info (ct_capFaultOnFailure _ _ _ (ct_lookupCapAndSlot _ _))
    (ct_lookupIpcBuffer _ _) fun _ => ct_lookupExtraCaps _ _ _)) (errK_liftE _) fun r => ?_
  rcases r with f | ⟨slot, cap, ex, buf⟩
  · exact errK_liftE _
  refine errK_bind (ike_liftE (ike_bind (ike_liftE (ct_getMrs _ _ _)) fun args => hdec _ _ _ _ _ _ _ _ _))
    (errK_liftE _) fun r2 => ?_
  rcases r2 with e | oper
  · exact errK_liftE _
  intro σ' hP' y hy he
  obtain ⟨z, hz, ⟨u, -, hy2⟩ | ⟨e, hze, -⟩⟩ := mem_bindE_inv hy
  · obtain ⟨x, hx, rfl⟩ := MidRun.mem_liftE_inv' hz
    have hnr := sts_restart_nrvm hP' hx
    obtain ⟨w, hw, ⟨r, -, hy3⟩ | ⟨e, hwe, rfl⟩⟩ := mem_bindE_inv hy2
    · obtain ⟨_, -, rfl⟩ := MidRun.mem_liftE_inv' hy3; cases he
    · exact hperf _ _ _ _ _ _ hw hnr
  · obtain ⟨_, -, rfl⟩ := MidRun.mem_liftE_inv' hz; cases hze

end

/-- **The error outcomes of `fl4HandleInvocationVF` keep the current thread out of `runningVM`** (module
docstring; ruling item 2). -/
theorem hiVF_err_nrvm (onCore remoteCur : ObjRef → Bool) {rep calling blocking canDonate firstPhase : Bool}
    {cptr : CapRef} {σ : State Unit} {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((fl4HandleInvocationVF (Z := Unit) onCore remoteCur rep calling blocking canDonate firstPhase
      cptr).run σ).1)
    (he : y.1 = .error ()) : ¬ RunningVM y.2 := by
  rw [fl4HandleInvocationVF_hiG] at hy
  exact hiG_err_nrvm (fun c _ _ _ _ _ _ _ _ => ct_fl4DecodeInvocationV (cq := c) _ _ _ _ _ _ _ _)
    (fun blk call don inv σ1 y hy h => perfCtNVmVF onCore remoteCur blk call don inv σ1 y hy h) hy he

end

end Fl4Proofs.P3
