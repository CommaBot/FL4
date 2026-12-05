/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **the spec side of `send_ipc` from a faulted sender to a waiting
receiver** (the fault message replaces the message registers), the siblings of `sendIpc_recv_sikA` /
`sendIpc_recv_ufrA` that kernel entry needs for `handle_fault` and `handle_timeout`.

* `setMrs_genA`, `makeFaultMsg_genA`, **`doFaultTransfer_genA`**: `do_fault_transfer` of every fault kind along any
  frame `R` that contains the receiver's register-context write, the buffer's word stores (words below 128) and
  `sched_context_update_consumed` (the timeout message of a sender with an SC).
* **`XferCaseA`**: the sender has no fault and no extra caps (`do_ipc_transfer`'s old case), or has a fault.
  **`doIpcTransfer_any_ufrA`** / **`_sikA`**: both cases.
* **`sendIpc_recv_ufrFA`** / **`sendIpc_recv_sikFA`**: every outcome of `send_ipc` to a waiting receiver is `UFrA` of
  the receiver's buffer, and `SIKA`; without donation (`don = false`) only needs `cd = false`, a reply push then
  changing no SC.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcKeepSA
import Fl4ProofsA64.P3.Stage3McsFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

theorem PresR.zipWithMx_memA {σ α β γ : Type} {R : σ → σ → Prop} [PreO R] {f : α → β → NonDet σ γ} :
    ∀ (l : List α) (l' : List β), (∀ a ∈ l, ∀ b, PresR R (f a b)) → PresR R (NonDet.zipWithMx f l l')
  | [], _, _ => by unfold NonDet.zipWithMx; exact PresR.pure _
  | _ :: _, [], _ => by unfold NonDet.zipWithMx; exact PresR.pure _
  | a :: l, b :: l', h => by
    show PresR R (NonDet.bind (f a b) fun _ => NonDet.zipWithMx f l l')
    exact PresR.bind (h a (by simp) b) fun _ => PresR.zipWithMx_memA l l' fun x hx => h x (by simp [hx])

/-- **`set_mrs`** along any frame of the register-context write and the buffer's word stores. -/
theorem setMrs_genA {R : State Unit → State Unit → Prop} [PreO R] (t : ObjRef) (buf : Option ObjRef)
    (msgs : List Message)
    (hT : ∀ s (x : Tcb) regs, s.kheap t = some (.tcb x) →
      R s { s with kheap := Function.update s.kheap t (some (.tcb { x with tcbArch := archTcbSetRegisters regs x.tcbArch })) })
    (hS : ∀ rb, buf = some rb → ∀ k < 128, ∀ v, PresR R (storeWordOffs (Z := Unit) rb k v)) :
    PresR R (setMrs (Z := Unit) t buf msgs) := by
  intro σ r hr
  unfold setMrs at hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have hy1' : y1 ∈ (NonDet.assertOpt (getTcb (Z := Unit) t σ) σ).1 := hy1
  cases hg : getTcb (Z := Unit) t σ with
  | none => rw [hg] at hy1'; exact absurd hy1' (Set.notMem_empty _)
  | some x =>
    rw [hg] at hy1'
    have e1 : y1 = (x, σ) := hy1'
    subst e1
    obtain ⟨y2, hy2, hr⟩ := hr
    obtain rfl := mem_pureA hy2
    obtain ⟨y3, hy3, hr⟩ := hr
    obtain rfl := mem_pureA hy3
    obtain ⟨y4, hy4, hr⟩ := hr
    obtain ⟨ko, hko, hr4⟩ := setObject_memA hy4
    have F : R σ y4.2 := by
      rw [hr4]; exact hT σ x _ (getTcb_kheapA hg)
    refine PreO.trans F ?_
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain rfl := mem_pureA hy5
    refine (?_ : PresR R _) y4.2 r hr
    cases buf with
    | none => exact PresR.pure _
    | some pptr =>
      refine PresR.bind (PresR.zipWithMx_memA _ _ fun k hk v => hS pptr rfl k ?_ v) fun _ => PresR.pure _
      simp only [List.mem_range'_1, msg_registers_length_A, msgMaxLength] at hk
      omega

section
variable {R : State Unit → State Unit → Prop} [PreO R]
  (hE : ∀ a b : State Unit, a = b → R a b)
  (hU : ∀ {α : Type} (t : ObjRef) (f : UserMonad α), PresR R (asUser (Z := Unit) t f))
  (hC : ∀ p, PresR R (schedContextUpdateConsumed (Z := Unit) p))
include hE hU hC

/-- `make_fault_msg` of every fault kind. -/
theorem makeFaultMsg_genA (f : Fault) (t : ObjRef) : PresR R (makeFaultMsg (Z := Unit) f t) := by
  have ro : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → PresR R m :=
    fun h s x hx => hE _ _ (h s x hx)
  cases f with
  | capFault c rp lf => rw [makeFaultMsg]; exact PresR.bind (hU _ _) fun _ => PresR.pure _
  | unknownSyscallException n => rw [makeFaultMsg]; exact PresR.bind (hU _ _) fun _ => PresR.pure _
  | userException e c => rw [makeFaultMsg]; exact PresR.bind (hU _ _) fun _ => PresR.pure _
  | timeout b =>
    rw [makeFaultMsg]
    refine PresR.bind (ro (PresR.getsThe _)) fun x => ?_
    cases x.tcbSchedContext with
    | none => exact PresR.pure _
    | some sc => exact PresR.bind (hC _) fun _ => PresR.pure _
  | archFault af =>
    rw [makeFaultMsg]
    cases af with
    | vmFault va d => unfold makeArchFaultMsg; exact PresR.bind (hU _ _) fun _ => PresR.pure _
    | vcpuFault h => unfold makeArchFaultMsg; exact PresR.pure _
    | vppiEvent irq => unfold makeArchFaultMsg; exact PresR.pure _
    | vgicMaintenance o => unfold makeArchFaultMsg; exact PresR.bind (PresR.pure _) fun _ => PresR.pure _

/-- **`do_fault_transfer`** (module docstring). -/
theorem doFaultTransfer_genA (badge : Data) (snd rcv : ObjRef) (buf : Option ObjRef)
    (hT : ∀ s (x : Tcb) regs, s.kheap rcv = some (.tcb x) →
      R s { s with kheap := Function.update s.kheap rcv (some (.tcb { x with tcbArch := archTcbSetRegisters regs x.tcbArch })) })
    (hS : ∀ rb, buf = some rb → ∀ k < 128, ∀ v, PresR R (storeWordOffs (Z := Unit) rb k v)) :
    PresR R (doFaultTransfer (Z := Unit) badge snd rcv buf) := by
  have ro : ∀ {α : Type} {m : SMonad Unit α}, PresR (@Eq (State Unit)) m → PresR R m :=
    fun h s x hx => hE _ _ (h s x hx)
  unfold doFaultTransfer
  refine PresR.bind (ro (threadGet_eqPres _ _)) fun fault => ?_
  have tail : ∀ f : Fault, PresR R (do
      let (label, msg) ← makeFaultMsg (Z := Unit) f snd
      let sent ← setMrs rcv buf msg
      setMessageInfo rcv ⟨sent, 0, 0, label⟩
      asUser rcv <| setRegister badge_register badge) := fun f => by
    refine PresR.bind (makeFaultMsg_genA hE hU hC f snd) fun lm => ?_
    refine PresR.bind (setMrs_genA rcv buf _ hT hS) fun _ => PresR.bind ?_ fun _ => hU _ _
    unfold setMessageInfo
    exact hU _ _
  cases fault with
  | none =>
    intro s x hx
    obtain ⟨y, hy, -⟩ := mem_bindA.1 hx
    exact absurd hy (Set.notMem_empty _)
  | some f => exact PresR.bind (PresR.pure _) tail

end

/-- `sched_context_update_consumed` is `SIKA`. -/
theorem updateConsumed_sikA {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} (p : ObjRef) :
    PresR (SIKA i M N don) (schedContextUpdateConsumed (Z := Unit) p) := by
  have w : ∀ c, PresR (SIKA i M N don) (setScObjRef scConsumedUpdate p c) := fun c =>
    updateSc_sikA p _ (fun _ => ⟨rfl, rfl, id, fun _ => ⟨rfl, rfl⟩, Or.inl rfl, fun _ => rfl⟩) (fun _ => rfl)
  unfold schedContextUpdateConsumed
  refine PresR.bind (eqPres_sikA (getSchedContext_eqPres p)) fun _ => PresR.bind (PresR.pure _) fun _ => ?_
  exact PresR.ite' (PresR.bind (w _) fun _ => PresR.pure _) (PresR.bind (w _) fun _ => PresR.pure _)

/-- The sender has no fault and no extra caps, or has a fault (module docstring). -/
def XferCaseA (xs : Tcb) (grant : Bool) : Prop :=
  (xs.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xs = none ∨
    unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
  ∃ f, xs.tcbFault = some f

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The fault branch of `do_ipc_transfer` is `do_fault_transfer` into the receiver's buffer. -/
theorem doIpcTransfer_fault_genA {R : State Unit → State Unit → Prop} [PreO R] {σ : State Unit} {snd rcv : ObjRef}
    {xs xr : Tcb} (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (h : PresR R (doFaultTransfer (Z := Unit) badge snd rcv (ipcBufOfA true xr))) :
    PresRC R (· = σ) (doIpcTransfer (Z := Unit) snd ep badge grant rcv) := by
  unfold doIpcTransfer
  refine PresRC.bind_oneA (lookupIpcBuffer_eqA hkr true) ?_
  refine PresRC.bind_oneA (threadGet_eq _ hks) ?_
  simp only [hf]
  exact PresRC.of_pres h

/-- **`do_ipc_transfer`** (both cases) writes only the receiver's buffer (module docstring). -/
theorem doIpcTransfer_any_ufrA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool) (hcase : XferCaseA xs grant) :
    PresRC (UFrA (BufBytesA (ipcBufOfA true xr))) (· = σ)
      (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) := by
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
  · exact doIpcTransfer_ufrA hPl sf hR hV htr hks hkr hf hal ep badge grant hcaps
  refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
  refine doFaultTransfer_genA (fun a b e => e ▸ PreO.refl a) (fun t g => PresR.ufrA (asUser_presA t g))
    (fun p => PresR.ufrA (inferInstance : SPresInst (schedContextUpdateConsumed (Z := Unit) p)).pres) _ _ _ _
    (fun s x regs hx => UFrA.of_fr (SchedFrameA.upd_tcb hx ⟨rfl, rfl, rfl⟩))
    (fun rb e k hk v => e ▸ storeWordOffs_ufrA rb hk v)

/-- **`do_ipc_transfer`** (both cases) is `SIKA`. -/
theorem doIpcTransfer_any_sikA {i : ObjRef} {M N : ObjRef → Prop}
    {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool) (hcase : XferCaseA xs grant) :
    PresRC (SIKA i M N false) (· = σ) (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) := by
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
  · exact doIpcTransfer_sikA hPl sf hR hV htr hks hkr hf hal ep badge grant hcaps
  refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
  refine doFaultTransfer_genA (fun a b e => e ▸ SIKA.refl a) (fun t g => asUser_sikA t g)
    (fun p => updateConsumed_sikA p) _ _ _ _
    (fun s x regs hx => SIKA.upd hx (.tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩)
      (idleRdy_nscA (by intro _ _ c; cases c)))
    (fun rb _ k _ v => ?_)
  · unfold storeWordOffs
    exact PresR.bind PresR.get fun _ => PresR.bind (PresR.assert _) fun _ => doMachineOp_sikA _

/-- A reply push without donation changes no SC. -/
theorem replyPush_noDon_sikA {i : ObjRef} {M N : ObjRef → Prop} (t d r : ObjRef) (hM : M t) :
    PresR (SIKA i M N false) (replyPush (Z := Unit) t d r false) := by
  unfold replyPush
  refine PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _)) (fun a => ?_)
  refine PresR.bind (eqPres_sikA (by unfold getTcbObjRef; exact threadGet_eqPres _ _)) (fun b => ?_)
  refine PresR.bind (setReplyObjRef_sikA _ _ _ fun _ _ _ => rfl) (fun _ => ?_)
  refine PresR.bind (setThreadState_sikA t hM _ (by intro h; cases h)) (fun _ => ?_)
  intro s x hx
  unfold NonDet.when at hx
  rw [if_neg (by simp)] at hx
  have : x = ((), s) := hx
  rw [this]; exact SIKA.refl _

/-- **Every outcome of `send_ipc` to a waiting receiver writes only the receiver's buffer**, faulted senders
included. -/
theorem sendIpc_recv_ufrFA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hcase : XferCaseA xt g) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1,
      UFrA (BufBytesA (ipcBufOfA true xd)) σ x.2 := by
  suffices H : PresRC (UFrA (BufBytesA (ipcBufOfA true xd))) (· = σ)
      (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) from fun x hx => H σ rfl x hx
  unfold sendIpc
  refine PresRC.bind_oneA (getEndpoint_eq hk) ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ UFrA (BufBytesA (ipcBufOfA true xd)) σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s⟩) ?_
  cases blk <;> dsimp only
  all_goals
    refine PresRC.bind_inv (stepKA _) fun _ => ?_
    refine PresRC.bind_inv (stepKA _) fun recvState => ?_
    cases recvState
    case blockedOnReceive a r dd =>
      dsimp only
      refine PresRC.bind_pureA r ?_
      refine PresRC.bind_last (fun s hs x hx => ?_) (fun _ => PresR.ufrA (by spres))
      exact doIpcTransfer_any_ufrA hPl sf (hR.specSchedA hs.2.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hal _ _ _ hcase
        s rfl x hx
    all_goals (dsimp only; exact PresRC.bind_fail)

/-- **Every outcome of `send_ipc` to a waiting receiver `d` is `SIKA`**, faulted senders included. Without donation
(`don = false`) the send must not donate (`cd = false`). -/
theorem sendIpc_recv_sikFA {i : ObjRef} {M N : ObjRef → Prop} {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (sf : S) {σ : State Unit} (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64}
    {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool) (hcase : XferCaseA xt g)
    (hMt : M (specPtr t)) (hMd : M (specPtr d)) (hNd : N (specPtr d))
    (hti : specPtr t ≠ i) (hdi : specPtr d ≠ i) (hD : DonA σ (specPtr t) xt)
    (hcd : cd = true → xt.tcbSchedContext ≠ none) {don : Bool} (hdon : don = false → cd = false) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, SIKA i M N don σ x.2 := by
  suffices H : PresRC (SIKA i M N don) (· = σ)
      (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) from fun x hx => H σ rfl x hx
  unfold sendIpc
  refine PresRC.bind_oneA (getEndpoint_eq hk) ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s, SIKA.refl s⟩) ?_
  cases blk <;> dsimp only
  all_goals
    refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
    · have h1 := tcbEpDequeue_sikA (i := i) (M := M) (N := N) (don := false) _ e hMd s x hx
      have h2 : SchedFrameA s x.2 := SPresInst.pres s x hx
      exact ⟨h1.upTo, PreO.trans hs.1 (TKInst.pres s x hx), PreO.trans hs.2.1 h2, hs.2.2.trans h1⟩
    refine PresRC.bind_valA (P := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s)
      (Q := fun rs => rs = xd.tcbState) (fun s hs x hx => ?_) (fun recvState _hrs => ?_)
    · have hz : x = (xd.tcbState, s) := by
        unfold getThreadState at hx
        exact threadGet_valA _ (hs.1 _ _ hkd) hx
      subst hz; exact ⟨SIKA.refl s, hs, rfl⟩
    cases recvState
    case blockedOnReceive a r dd =>
      dsimp only
      refine PresRC.bind_pureA r ?_
      refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ SIKA i M N false σ s) (fun _ h => h) ?_
      intro s hs x hx
      obtain ⟨y, hy, hx⟩ := hx
      have hT : SIKA i M N false s y.2 :=
        doIpcTransfer_any_sikA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hal _ _ _ hcase
          s rfl y hy
      refine SIKA.trans hT.upTo ?_
      refine (?_ : PresRC (SIKA i M N don) (SIKA i M N false σ) _) y.2 (hs.2.2.trans hT) x hx
      refine PresRC.sik_stepA ?_ (fun _ => ?_)
      · cases r with
        | none => exact PresR.pure _
        | some r => exact replyUnlinkTcb_sikA _ _ hMd
      refine PresRC.sik_stepA (eqPres_sikA (threadGet_eqPres _ _)) (fun scOpt => ?_)
      refine PresRC.sik_stepA (eqPres_sikA (threadGet_eqPres _ _)) (fun fault => ?_)
      have tail : PresR (SIKA i M N don) (do
          setThreadState (specPtr d) .running
          let destSc ← getTcbObjRef Tcb.tcbSchedContext (specPtr d)
          ifSporadicCurScTestRefillUnblockCheck destSc
          possibleSwitchTo (Z := Unit) (specPtr d)) :=
        PresR.bind (setThreadState_sikA _ hMd _ (by intro h; cases h)) fun _ =>
          PresR.bind (eqPres_sikA (threadGet_eqPres _ _)) fun _ =>
            PresR.bind (refillCheck_sikA _) fun _ => possibleSwitchTo_sikA _ hNd
      have inact : PresRC (SIKA i M N don) (SIKA i M N false σ) (setThreadState (Z := Unit) (specPtr t) .inactive) :=
        PresRC.of_pres fun s x hx => (setThreadState_sikA (don := false) _ hMt _ (by intro h; cases h) s x hx).upTo
      split_ifs with c1 c2
      · refine PresRC.bind_last ?_ (fun _ => tail)
        cases r with
        | none => exact absurd rfl c2.2
        | some r =>
          cases don with
          | true => exact replyPush_sikA hkt hD hMt hMd hti hdi _
          | false =>
            rw [hdon rfl]
            exact PresRC.of_pres (replyPush_noDon_sikA _ _ _ hMt)
      · exact PresRC.bind_last inact (fun _ => tail)
      · refine PresRC.bind_last ?_ (fun _ => tail)
        intro s hs x hx
        unfold NonDet.when at hx
        split_ifs at hx with hg
        swap
        · have : x = ((), s) := hx
          rw [this]; exact SIKA.refl _
        cases don with
        | false => rw [hdon rfl] at hg; exact absurd hg.1 (by simp)
        | true =>
          obtain ⟨⟨c, s1⟩, h1, hx⟩ := mem_bindA.1 hx
          unfold getTcbObjRef at h1
          obtain ⟨y, hy, ey⟩ := SIKA.tcbScA hs hkt
          obtain ⟨ec, es⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hy h1)
          subst es
          rw [ey] at ec
          subst ec
          cases hsc : xt.tcbSchedContext with
          | none => exact absurd hsc (hcd hg.1)
          | some sc =>
            rw [hsc] at hx
            exact schedContextDonate_sikA sc (specPtr d) (specPtr t) (hD sc hsc).1 hdi hti hMd s1 (hD.keep hsc hs) x hx
    all_goals (dsimp only; exact PresRC.bind_fail)

end

end

end Fl4ProofsA64.P3.Sched
