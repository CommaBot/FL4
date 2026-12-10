/-
P3x for virtualization (line w10-s3, Stage A): **`NR` is kept by the extended kernel step with NO route scope**
(`nr_fl4CallKernelV_free`, `nr_fl4CallKernelVF_free`, `nr_fl4KernelEntrySyscallVF_free`), at `virtKind = none`.

Every earlier `NR`-preservation theorem (`VirtNvK2.nr_fl4CallKernel`, `VirtScope8.nr_fl4CallKernel8`) is about the
*ported* step and asks the route scope `OffRouteS8` / `ScopeE8` [S], because the ported decoder at the three
routes that exist without a virtualization object (label 60 on a frame cap, label 88 on a thread cap in the second
phase, the VT-x retype gate) may return invocations (a VCPU retype, an EPT-root install) that break `NR`. The
**extended** decoder (`fl4DecodeInvocationV`) answers exactly those inputs itself. Here:

* `ErrAt σ m`: every outcome of `m` at `σ` is an error and the state is unchanged (`errAt_throw`, `errAt_bind`,
  `errAt_left`); `eptCapRoot_err`, `decodePageMapEpt_err`, `decodeSetEptRoot_err`.
* **`decodeV_route3`**: on a non-virtualization invoked cap and extra caps, at a `Route3` input the extended
  decoder only throws, at every state. **`decodeV_off`**: off `Route3` it is `liftME base` of the ported decoder
  (`fl4DecodeInvocationV_base`, `route3_of_virtRoute`).
* **`nr_handleInvocationV`**: `fl4HandleInvocationV` keeps `NR` from an `NR` state, shell as `nr_handleInvocationR`;
  the decode point is split on `Route3` (error: the handler's error arm; otherwise the ported decoder's `InvNV` /
  `InvOK` carry and `fl4PerformInvocationV_eqNR`).
* The syscalls, events and kernel step (`nr_fl4HandleSyscallV`, `nr_fl4HandleEventV`, `nr_fl4CallKernelV_free`),
  then FL4's step (`fl4CallKernelVF_eq_nr`, `fl4KernelEntrySyscallVF_eq_nr`).

Named premises: `hvk : virtKind = .none` [S]; the state fact `NR σ` [J] (boot: `VirtNvK2.nr_boot`). Nothing else:
no [P], no free hook, no route scope. New file only; no existing statement changed.
-/
import Fl4Proofs.P3.VirtScope8
import Fl4Proofs.P3.VirtNoRunStep
import Fl4Proofs.P3.VirtV3FNoRun
open Classical

namespace Fl4Proofs.P3.VirtNrS3Step
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvV Fl4Proofs.P3.SInvL Fl4Proofs.P3.SInvDom
  Fl4Proofs.P3.SInvTY Fl4Proofs.P3.VirtR7b Fl4Proofs.P3.VirtR7d Fl4Proofs.P3.VirtR7e Fl4Proofs.P3.VirtR7eK
  Fl4Proofs.P3.VirtNvTcb Fl4Proofs.P3.VirtNvcW Fl4Proofs.P3.VirtOffNv Fl4Proofs.P3.VirtInvOK
  Fl4Proofs.P3.VirtTcbOK Fl4Proofs.P3.VirtNvInv Fl4Proofs.P3.VirtNvK1 Fl4Proofs.P3.VirtTyK7 Fl4Proofs.P3.VirtNvK2
  Fl4Proofs.P3.VirtScope8 Fl4Proofs.P3.VirtAwaken Fl4Proofs.P3.VirtNoRunStep

noncomputable section

set_option maxHeartbeats 4000000
set_option maxErrors 2000

/-! ## Error-only monads -/

section
variable {ε α β : Type} {σ : State Unit}

/-- Every outcome of `m` at `σ` is an error and leaves the state unchanged. -/
def ErrAt (σ : State Unit) (m : NonDetE (State Unit) ε α) : Prop :=
  ∀ y ∈ (m.run σ).1, y.2 = σ ∧ ∃ e, y.1 = .error e

theorem errAt_throw (e : ε) : ErrAt σ (NonDetE.throwError e : NonDetE (State Unit) ε α) := by
  intro y hy
  rw [run_throwError] at hy
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨rfl, e, rfl⟩

theorem errAt_bind {m : NonDetE (State Unit) ε α} {k : α → NonDetE (State Unit) ε β}
    (hm : ∀ y ∈ (m.run σ).1, y.2 = σ) (hk : ∀ a, ((.ok a, σ) : Except ε α × State Unit) ∈ (m.run σ).1 →
      ErrAt σ (k a)) : ErrAt σ (m >>= k) := by
  intro x hx
  obtain ⟨⟨r, s⟩, hz, ⟨a, ha, hxa⟩ | ⟨e, he, rfl⟩⟩ := mem_bindE_inv' hx
  · have hs : s = σ := hm _ hz
    subst hs
    simp only at ha
    subst ha
    exact hk a hz x hxa
  · simp only at he
    exact ⟨hm _ hz, e, rfl⟩

theorem errAt_left {m : NonDetE (State Unit) ε α} {k : α → NonDetE (State Unit) ε β} (h : ErrAt σ m) :
    ErrAt σ (m >>= k) := by
  intro x hx
  obtain ⟨⟨r, s⟩, hz, ⟨a, ha, hxa⟩ | ⟨e, he, rfl⟩⟩ := mem_bindE_inv' hx
  · obtain ⟨-, e, he⟩ := h _ hz
    simp only at ha he
    rw [he] at ha
    cases ha
  · exact ⟨(h _ hz).1, e, rfl⟩

theorem stay_whenE_throw (P : Prop) [Decidable P] (e : ε) :
    ∀ y ∈ ((NonDetE.whenE P (NonDetE.throwError e) : NonDetE (State Unit) ε Unit).run σ).1, y.2 = σ := by
  intro y hy
  unfold NonDetE.whenE at hy
  by_cases hP : P
  · rw [if_pos hP, run_throwError] at hy
    obtain rfl := Set.mem_singleton_iff.1 hy
    rfl
  · rw [if_neg hP] at hy
    obtain rfl := Set.mem_singleton_iff.1 (show y ∈ ({(Except.ok (), σ)} : Set (Except ε Unit × State Unit)) from hy)
    rfl

theorem errAt_liftME {γ : Type} (f : γ → α) {m : NonDetE (State Unit) ε γ} (h : ErrAt σ m) :
    ErrAt σ (NonDetE.liftME f m) := by
  unfold NonDetE.liftME
  exact errAt_left h

end

/-! ## The three routes' decoders only throw on non-virtualization caps -/

theorem eptCapRoot_err {c : Cap} (hc : ¬ IsVirtCap c) (σ : State Unit) : ErrAt σ (eptCapRoot (Z := Unit) c) := by
  unfold eptCapRoot
  split
  · exact absurd trivial hc
  · exact errAt_throw _

theorem decodePageMapEpt_err (args : List Data) (slot : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr))
    (hex : ∀ c ∈ ex, ¬ IsVirtCap c.1) (σ : State Unit) : ErrAt σ (decodePageMapEpt (Z := Unit) args slot cap ex) := by
  unfold decodePageMapEpt
  split
  · exact errAt_throw _
  · rename_i hne
    refine errAt_bind (stay_whenE_throw _ _) fun _ _ => ?_
    cases cap with
    | pageCap dev p R mt sz m =>
      cases m with
      | none =>
        cases ex with
        | nil => exact (hne (Or.inr rfl)).elim
        | cons h t => exact errAt_left (eptCapRoot_err (hex h (List.mem_cons_self ..)) σ)
      | some _ => exact errAt_throw _
    | _ => exact errAt_throw _

theorem decodeSetEptRoot_err (t : ObjRef) (ex : List (Cap × CslotPtr)) (hex : ∀ c ∈ ex, ¬ IsVirtCap c.1)
    (σ : State Unit) : ErrAt σ (decodeSetEptRoot (Z := Unit) t ex) := by
  cases ex with
  | nil => unfold decodeSetEptRoot; exact errAt_throw _
  | cons h t =>
    obtain ⟨c, src⟩ := h
    have hc := hex (c, src) (List.mem_cons_self ..)
    unfold decodeSetEptRoot
    cases c with
    | archObjectCap a =>
      cases a with
      | eptCap p l m => exact absurd trivial hc
      | _ => exact errAt_throw _
    | _ => exact errAt_throw _

/-! ## The extended decoder -/

/-- **At a `Route3` input the extended decoder only throws** (non-virtualization invoked cap and extra caps). -/
theorem decodeV_route3 (fp : Bool) (label : Data) (args : List Data) (ci : CapRef) (sl : CslotPtr) (cap : Cap)
    (ex : List (Cap × CslotPtr)) (b : Option ObjRef) (hc : ¬ IsVirtCap cap) (hex : ∀ c ∈ ex, ¬ IsVirtCap c.1)
    (h3 : Route3 fp label args cap ex) (σ : State Unit) :
    ErrAt σ (fl4DecodeInvocationV (Z := Unit) fp label args ci sl cap ex b) := by
  unfold fl4DecodeInvocationV
  cases cap with
  | archObjectCap a =>
    cases a with
    | pageCap dev p R mt sz m =>
      have h3' : dataToNat label = fl4PageMapEptLabel := h3
      dsimp only
      rw [if_pos h3']
      exact errAt_liftME _ (decodePageMapEpt_err _ _ _ _ hex σ)
    | _ => exact (h3 : False).elim
  | threadCap t =>
    have h3' : ¬ fp ∧ dataToNat label = fl4SetEptRootLabel := h3
    dsimp only
    rw [if_pos h3']
    exact errAt_liftME _ (decodeSetEptRoot_err _ _ hex σ)
  | untypedCap d p n f =>
    have h3' : untypedVtxGate label args (ex.map Prod.fst) := h3
    dsimp only
    rw [if_pos h3']
    exact errAt_throw _
  | _ => exact (h3 : False).elim

/-- **Off `Route3` the extended decoder is the ported one** (`liftME base`). -/
theorem decodeV_off (fp : Bool) (label : Data) (args : List Data) (ci : CapRef) (sl : CslotPtr) (cap : Cap)
    (ex : List (Cap × CslotPtr)) (b : Option ObjRef) (hc : ¬ IsVirtCap cap) (hex : ∀ c ∈ ex, ¬ IsVirtCap c.1)
    (h3 : ¬ Route3 fp label args cap ex) :
    fl4DecodeInvocationV (Z := Unit) fp label args ci sl cap ex b =
      NonDetE.liftME Fl4InvocationV.base (fl4DecodeInvocation fp label args ci sl cap ex b) :=
  fl4DecodeInvocationV_base _ _ _ _ _ _ _ _ fun hv => h3 (route3_of_virtRoute hc hex hv)

/-- An ok outcome of `liftME f m` is `f` of an ok outcome of `m`. -/
theorem mem_liftME_ok {ε α γ : Type} (f : α → γ) {m : NonDetE (State Unit) ε α} {σ s : State Unit} {b : γ}
    (h : ((.ok b, s) : Except ε γ × State Unit) ∈ ((NonDetE.liftME f m).run σ).1) :
    ∃ a, b = f a ∧ ((.ok a, s) : Except ε α × State Unit) ∈ (m.run σ).1 := by
  unfold NonDetE.liftME at h
  obtain ⟨⟨r, t⟩, hz, ⟨a, ha, hxa⟩ | ⟨e, he, hx⟩⟩ := mem_bindE_inv' h
  · simp only at ha
    subst ha
    have e : ((.ok b, s) : Except ε γ × State Unit) = (.ok (f a), t) := Set.mem_singleton_iff.1 hxa
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨hb, rfl⟩ := e
    exact ⟨a, hb, hz⟩
  · cases hx

/-! ## The extended invocation keeps `NR` -/

set_option maxHeartbeats 8000000 in
/-- **The extended invocation keeps `NR`** from an `NR` state, with no route scope (module docstring). -/
theorem nr_handleInvocationV (hvk : virtKind = .none) (onCore : ObjRef → Bool) (rep calling blocking don fp : Bool)
    (cptr : CapRef) (σ : State Unit) (hs : NR σ) :
    ∀ y ∈ (ExceptT.run (fl4HandleInvocationV (Z := Unit) onCore rep calling blocking don fp cptr) σ).1, NR y.2 := by
  unfold fl4HandleInvocationV
  refine post_bindE (fun th s0 h0 => ?_) (fun e s h => (liftE_no_err h).elim)
  have h0' := mem_run_liftE' h0
  simp only [NonDet.gets, Set.mem_singleton_iff, Prod.mk.injEq] at h0'
  obtain ⟨e1, e2⟩ := h0'
  subst s0; subst th
  refine post_bindE (fun info s1 h1 => ?_) (fun e s h => (liftE_no_err h).elim)
  have h1' := mem_run_liftE' h1
  have n1 : NR s1 := nr_getMessageInfo _ _ hs _ h1'
  refine syscall_post' (I := NR) (Q := NR) (fun w hw => nr_lookupPart _ cptr info s1 n1 w hw) ?_ ?_ ?_ ?_
  · intro f s hs' v hv
    exact SInv.ik_when _ (nr_of (nvc_handleFault _ _) (ty_handleFault _ _) (ns_handleFault _ _)) s hs' v hv
  · intro a s has w hw
    obtain ⟨sl, cap, ex, buf⟩ := a
    have nt : NR s := nr_lookupPart _ cptr info s1 n1 _ has
    obtain ⟨-, hcn, hen⟩ := okn_lookupPart n1.1.1 σ.curThread cptr info s1 rfl _ s has
    have key : ∀ args, SInv.IKE NR (fl4DecodeInvocationV (Z := Unit) fp info.miLabel args cptr sl cap ex buf) := by
      intro args
      by_cases h3 : Route3 fp info.miLabel args cap ex
      · intro t ht y hy
        rw [(decodeV_route3 fp info.miLabel args cptr sl cap ex buf hcn hen h3 t y hy).1]
        exact ht
      · rw [decodeV_off fp info.miLabel args cptr sl cap ex buf hcn hen h3]
        exact SInv.ike_liftME _ (nr_fl4Decode _ _ _ _ _ _ _ _)
    exact (SInv.ike_bind (SInv.ike_liftE (nr_getMrs _ _ _)) key) s nt w hw
  · intro e s hs' v hv
    exact SInv.ik_when _ (nr_of (SInvV.hv_fl4ReplyFromKernelError _ _ _) (ty_fl4ReplyFromKernelError _ _ _)
      (ns_fl4ReplyFromKernelError _ _ _)) s hs' v hv
  · intro a s b s' has hbs hI
    obtain ⟨sl, cap, ex, buf⟩ := a
    have nt : NR s := nr_lookupPart _ cptr info s1 n1 _ has
    obtain ⟨-, hcn, hen⟩ := okn_lookupPart n1.1.1 σ.curThread cptr info s1 rfl _ s has
    have hcap : capOpt (s.kheap sl.1) sl.2 = some cap := okCap_front σ.curThread cptr info s1 _ s has
    rw [ExceptT.run_bind] at hbs
    obtain ⟨⟨r1, t2⟩, hr1, hb'⟩ := hbs
    cases r1 with
    | error e =>
      exfalso
      simp only [ExceptT.bindCont] at hb'
      cases Set.mem_singleton_iff.1 hb'
    | ok args =>
      simp only [ExceptT.bindCont] at hb'
      have hr1' := mem_run_liftE' hr1
      have n2 : NR t2 := nr_getMrs _ _ _ s nt _ hr1'
      by_cases h3 : Route3 fp info.miLabel args cap ex
      · exfalso
        obtain ⟨-, e, he⟩ := decodeV_route3 fp info.miLabel args cptr sl cap ex buf hcn hen h3 t2 _ hb'
        cases he
      rw [decodeV_off fp info.miLabel args cptr sl cap ex buf hcn hen h3] at hb'
      obtain ⟨i, rfl, hi⟩ := mem_liftME_ok _ hb'
      have hg : ∀ d p n f, cap = .untypedCap d p n f → ¬ untypedVtxGate info.miLabel args (ex.map Prod.fst) :=
        fun d p n f e hgate => h3 (by subst e; exact hgate)
      have hInv : InvNV i := okd_fl4Decode_invNV hvk fp _ args cptr sl cap ex buf t2 n2.1.1 hg i s' hi
      have hK := okd_fl4Decode_nvK1 fp info.miLabel args cptr sl cap ex buf t2 i s' hi
      have hO : InvOK i := okd_fl4Decode_invOK hvk fp _ args cptr sl cap ex buf t2 hg
        (fun p _ => okd_fl4DecodeTcb_invOK _ _ _ _ _ _ t2) i s' hi
      have eS : hV t2 = hV s := (SInvV.hv_getMrs (P := fun x => hV x = hV s) σ.curThread buf info) s rfl _ hr1'
      have eD : hV s' = hV t2 := ((by hv_auto : IKHE (ε := SyscallError) (fun x => hV x = hV t2)
        (fl4DecodeInvocation (Z := Unit) fp info.miLabel args cptr sl cap ex buf)) t2 rfl _ hi)
      refine post_bindE (fun _ s2 h2 => ?_) (fun e s2 h2 => (liftE_no_err h2).elim)
      have h2' := mem_run_liftE' h2
      have n3 : NR s2 := nr_setRestart _ s' hI _ h2'
      have e3 : hV s2 = hV s' :=
        (SInvV.hv_setThreadState (P := fun x => hV x = hV s') _ _) s' rfl _ h2'
      have hU : UnmapOK s2 i := unmapOK_of_hV (e3.trans (eD.trans eS)) (unmapOK_of hK.2 hcap)
      have hP : ∀ x ∈ (ExceptT.run (fl4PerformInvocation (Z := Unit) blocking calling don i) s2).1, NR x.2 :=
        fun x hx => ⟨⟨nvc_fl4Perform blocking calling don i s2 n3.1.1 hInv hK.1 hU x hx,
          ty_fl4Perform blocking calling don i hInv s2 n3.1.2 x hx⟩,
          ns_fl4PerformInvocation blocking calling don i s2 n3.2 x hx⟩
      have hP' : ∀ x ∈ (ExceptT.run (fl4PerformInvocationV (Z := Unit) onCore blocking calling don (.base i)) s2).1,
          NR x.2 := by
        rw [fl4PerformInvocationV_eqNR onCore blocking calling don i n3 hO]
        exact hP
      refine post_bindE (fun rp s3 h3 => ?_) (fun e s3 h3 => hP' _ h3)
      exact (nr_ofE (by hv_auto) (by ty_auto)
        (SInv.ike_liftE (SInv.ik_bind (ns_getThreadState _) fun st => by
          split
          · exact SInv.ik_bind (SInv.ik_when _ (ns_replyFromKernel _ _)) fun _ =>
              ns_setThreadState _ _ (by decide)
          · exact SInv.ik_pure _)) : SInv.IKE NR (withoutPreemption (do
        let state ← getThreadState (Z := Unit) σ.curThread
        match state with
        | .restart => do
          NonDet.when calling <| replyFromKernel σ.curThread (0, rp)
          setThreadState σ.curThread .running
        | _ => return ()))) s3 (hP' _ h3)

/-! ## Syscalls, events, the kernel step -/

theorem nr_invokeV (hvk : virtKind = .none) (onCore : ObjRef → Bool) (rep calling blocking don fp : Bool)
    (reg : Register) {k : Unit → PMonad Unit Unit} (hk : ∀ u, SInv.IKE NR (k u)) {t : State Unit} (ht : NR t) :
    ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) reg) >>= fun cptr =>
        fl4HandleInvocationV onCore rep calling blocking don fp cptr >>= k) t).1, NR y.2 := by
  refine post_bindE (fun cptr t' h => ?_) (fun e s h => (liftE_no_err h).elim)
  have h' := mem_run_liftE' h
  have nt' := nr_getCapReg reg t ht _ h'
  exact post_bindE (fun _ u hu => hk _ u (nr_handleInvocationV hvk onCore rep calling blocking don fp cptr t' nt' _ hu))
    (fun e u hu => nr_handleInvocationV hvk onCore rep calling blocking don fp cptr t' nt' _ hu)

theorem nr_invokeV0 (hvk : virtKind = .none) (onCore : ObjRef → Bool) (rep calling blocking don fp : Bool)
    (reg : Register) {t : State Unit} (ht : NR t) :
    ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) reg) >>= fun cptr =>
        fl4HandleInvocationV onCore rep calling blocking don fp cptr) t).1, NR y.2 := by
  refine post_bindE (fun cptr t' h => ?_) (fun e s h => (liftE_no_err h).elim)
  have h' := mem_run_liftE' h
  exact nr_handleInvocationV hvk onCore rep calling blocking don fp cptr t' (nr_getCapReg reg t ht _ h')

set_option maxHeartbeats 8000000 in
/-- **Every syscall of the extended kernel keeps `NR`**, no scope. -/
theorem nr_fl4HandleSyscallV (hvk : virtKind = .none) (onCore : ObjRef → Bool) (rep : Bool) (c : Syscall)
    {t : State Unit} (ht : NR t) :
    ∀ y ∈ (ExceptT.run (fl4HandleSyscallV (Z := Unit) onCore rep c) t).1, NR y.2 := by
  cases c with
  | sysSend =>
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) cap_register) >>= fun cptr =>
        fl4HandleInvocationV onCore rep false true false false cptr) t).1, NR y.2
    exact nr_invokeV0 hvk onCore rep false true false false cap_register ht
  | sysNBSend =>
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) cap_register) >>= fun cptr =>
        fl4HandleInvocationV onCore rep false false false false cptr) t).1, NR y.2
    exact nr_invokeV0 hvk onCore rep false false false false cap_register ht
  | sysCall =>
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) cap_register) >>= fun cptr =>
        fl4HandleInvocationV onCore rep true true true false cptr) t).1, NR y.2
    exact nr_invokeV0 hvk onCore rep true true true false cap_register ht
  | sysReplyRecv =>
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) replyRegister) >>= fun cptr =>
        fl4HandleInvocationV onCore rep false false true true cptr >>= fun _ =>
          withoutPreemption (handleRecv (Z := Unit) true true)) t).1, NR y.2
    exact nr_invokeV hvk onCore rep false false true true replyRegister (nr_recvK true) ht
  | sysNBSendRecv =>
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) nbsendRecvDest) >>= fun cptr =>
        fl4HandleInvocationV onCore rep false false true true cptr >>= fun _ =>
          withoutPreemption (handleRecv (Z := Unit) true true)) t).1, NR y.2
    exact nr_invokeV hvk onCore rep false false true true nbsendRecvDest (nr_recvK true) ht
  | sysNBSendWait =>
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE (getCapReg (Z := Unit) replyRegister) >>= fun cptr =>
        fl4HandleInvocationV onCore rep false false true true cptr >>= fun _ =>
          withoutPreemption (handleRecv (Z := Unit) true false)) t).1, NR y.2
    exact nr_invokeV hvk onCore rep false false true true replyRegister (nr_recvK false) ht
  | sysRecv => exact nr_recv true true t ht
  | sysWait => exact nr_recv true false t ht
  | sysNBWait => exact nr_recv false false t ht
  | sysNBRecv => exact nr_recv false true t ht
  | sysYield => exact SInv.ike_liftE (nr_of nvc_handleYield ty_handleYield ns_handleYield) t ht

set_option maxHeartbeats 4000000 in
/-- **Every event of the extended kernel keeps `NR`**, no scope. -/
theorem nr_fl4HandleEventV (hvk : virtKind = .none) (onCore : ObjRef → Bool) (rep : Bool) (ev : Event)
    {σ : State Unit} (hs : NR σ) :
    ∀ y ∈ (ExceptT.run (fl4HandleEventV (Z := Unit) onCore rep ev) σ).1, NR y.2 := by
  by_cases h : ∃ c, ev = .syscallEvent c
  · obtain ⟨c, rfl⟩ := h
    show ∀ y ∈ (ExceptT.run (NonDetE.liftE updateTimeStamp >>= fun _ => NonDetE.liftE checkBudgetRestart >>=
      fun restart => NonDetE.whenE restart (fl4HandleSyscallV (Z := Unit) onCore rep c)) σ).1, NR y.2
    refine post_bindE (fun _ t1 h1 => ?_) (fun e s h => (liftE_no_err h).elim)
    have h1' := mem_run_liftE' h1
    refine post_bindE (fun restart t h2 => ?_) (fun e s h => (liftE_no_err h).elim)
    have h2' := mem_run_liftE' h2
    have nt : NR t := nr_checkBudgetRestart t1 (nr_updateTimeStamp σ hs _ h1') _ h2'
    unfold NonDetE.whenE
    cases restart with
    | false => rw [if_neg Bool.false_ne_true]; exact (SInv.ike_returnOk (P := NR) ()) t nt
    | true =>
      rw [if_pos rfl]
      exact nr_fl4HandleSyscallV hvk onCore rep c nt
  · have h' : ∀ c, ev ≠ .syscallEvent c := fun c e => h ⟨c, e⟩
    intro y hy
    rw [fl4HandleEventV_eqNR8 hvk onCore rep ev hs (fun c e => (h' c e).elim)] at hy
    exact nr_fl4HandleEvent8 hvk rep ev hs (fun c e => (h' c e).elim) y hy

/-- **The extended kernel step keeps `NR`** at `virtKind = none`, no route scope (module docstring). -/
theorem nr_fl4CallKernelV_free (hvk : virtKind = .none) (onCore : ObjRef → Bool) (rep : Bool) (ev : Event)
    {σ : State Unit} (hs : NR σ) : ∀ y ∈ (fl4CallKernelV (Z := Unit) onCore rep ev σ).1, NR y.2 := by
  unfold fl4CallKernelV
  intro y ⟨z, hz, hy⟩
  have nz : NR z.2 := by
    unfold NonDetE.handleE at hz
    rw [ExceptT.run_mk] at hz
    obtain ⟨⟨r, u⟩, hw, hz⟩ := hz
    have nu : NR u := nr_fl4HandleEventV hvk onCore rep ev hs _ hw
    cases r with
    | ok a =>
      obtain rfl := Set.mem_singleton_iff.1 hz
      exact nu
    | error e =>
      refine (SInv.ike_liftE (P := NR) (fun s hs' z' hz' => ?_)) u nu z hz
      rw [preemptionPathV_eq onCore hs'.2] at hz'
      exact nr_preemptionPath s hs' z' hz'
  dsimp only at hy
  rw [fl4KernelExitV_eq' onCore nz.2] at hy
  exact nr_kernelExit z.2 nz y hy

/-! ## FL4's step -/

/-- **FL4's kernel step keeps `NR`**, for every `onCore` / `remoteCur`, no route scope. -/
theorem nr_fl4CallKernelVF_free (hvk : virtKind = .none) (onCore remoteCur : ObjRef → Bool) (rep : Bool)
    (ev : Event) {σ : State Unit} (hs : NR σ) :
    ∀ y ∈ (fl4CallKernelVF (Z := Unit) onCore remoteCur rep ev σ).1, NR y.2 := by
  rw [fl4CallKernelVF_eq_nr onCore remoteCur rep ev hs.2 (VirtV3FNoRun.notVmEnter_of_nvv hs.1.2 ev)]
  exact nr_fl4CallKernelV_free hvk onCore rep ev hs

/-- **FL4's syscall entry keeps `NR`** (the `FaultIP` write, then the step), no route scope. -/
theorem nr_fl4KernelEntrySyscallVF_free (hvk : virtKind = .none) (onCore remoteCur : ObjRef → Bool) (rep : Bool)
    (c : Syscall) {σ σ' : State Unit} (hs : NR σ)
    (h : ((), σ') ∈ (fl4KernelEntrySyscallVF (Z := Unit) onCore remoteCur rep c σ).1) : NR σ' := by
  rw [fl4KernelEntrySyscallVF_eq_nr onCore remoteCur rep c hs.2] at h
  unfold fl4KernelEntrySyscallV at h
  obtain ⟨y, hy, w, hw, hx⟩ := h
  simp only [NonDet.gets, Set.mem_singleton_iff] at hy
  subst hy
  exact nr_fl4CallKernelV_free hvk onCore rep _ (VirtExtTop.nr_fl4SyscallFaultIP _ σ hs w hw) _ hx

end

end Fl4Proofs.P3.VirtNrS3Step
