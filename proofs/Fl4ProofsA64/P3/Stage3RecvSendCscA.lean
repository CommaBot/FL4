/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **the current SC's budget across `receive_ipc` from a waiting non-call sender
without a fault** (what `BodyOKA.ofEntry`'s `hobj` reads).

* `CscKA σ σ'`: the current SC pointer is kept and the current SC keeps its refills and refill maximum (`BKeepA`
  without the scalars).
* `refillCheckAssert_bkA`: `if_sporadic_cur_sc_assert_refill_unblock_check` is `BKeepA` (its refill write is to an SC
  other than the current one).
* **`recvSend_run_cscA`**: every outcome of `specRecvSendA` is `CscKA`. The message transfer writes the receiver's
  buffer (the machine state changes), so `BKeepA` does not hold across it; `CscKA` does.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendSpecA
import Fl4ProofsA64.P3.Stage3SigBudgetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **The current SC's budget kept** (module docstring). -/
structure CscKA (σ σ' : State Unit) : Prop where
  csc : σ'.curSc = σ.curSc
  sc : ∀ y' n, σ'.kheap σ.curSc = some (.schedContext y' n) → ∃ y, σ.kheap σ.curSc = some (.schedContext y n) ∧
    y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax

instance : PreO CscKA where
  refl σ := ⟨rfl, fun y _ h => ⟨y, h, rfl, rfl⟩⟩
  trans h1 h2 := ⟨h2.csc.trans h1.csc, fun y'' n h => by
    obtain ⟨y', h', a', b'⟩ := h2.sc y'' n (by rw [h1.csc]; exact h)
    rw [h1.csc] at h'
    obtain ⟨y, h0, a, b⟩ := h1.sc y' n h'
    exact ⟨y, h0, a'.trans a, b'.trans b⟩⟩

theorem BKeepA.toCsc {σ σ' : State Unit} (h : BKeepA σ σ') : CscKA σ σ' := ⟨h.csc, h.sc⟩

theorem refillCheckAssert_bkA (o : Option ObjRef) :
    KPresB (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some true)) := by
  unfold ifCondRefillUnblockCheck
  cases o with
  | none => exact PresR.pure _
  | some p =>
    intro σ r hr
    simp only [NonDet.maybeM] at hr
    obtain ⟨⟨sc, σ1⟩, h1, hr⟩ := mem_bindA.1 hr
    have e1 : σ1 = σ := (getSchedContext_mem h1).1
    rw [e1] at hr
    dsimp only at hr
    rw [nd_gets_bindSc, nd_pure_bindSc] at hr
    try dsimp only at hr
    unfold NonDet.when at hr
    split at hr
    · split at hr
      · rename_i c
        have ne : p ≠ σ.curSc := c rfl
        exact (refillUnblockCheck_onlyA σ r hr).bkeep ne
      · have : r = ((), σ) := hr
        rw [this]; exact PreO.refl _
    · have : r = ((), σ) := hr
      rw [this]; exact PreO.refl _

instance (o : Option ObjRef) : KPresBInst (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some true)) :=
  ⟨refillCheckAssert_bkA o⟩

instance (t : ObjRef) (ts : ThreadState) : KPresBInst (setThreadState (Z := Unit) t ts) :=
  ⟨by unfold setThreadState setThreadStateAct; kbres⟩

theorem doMachineOp_cscA {α : Type} (m : NonDet MachineState α) : PresR CscKA (doMachineOp (Z := Unit) m) := by
  intro σ r hr
  unfold doMachineOp at hr
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  rw [Set.mem_singleton_iff.1 hx] at hr
  obtain ⟨y, hy, hr⟩ := mem_bindA.1 hr
  obtain ⟨-, hy2⟩ := hy
  obtain ⟨z, hz, hr⟩ := mem_bindA.1 hr
  rw [Set.mem_singleton_iff.1 hz] at hr
  rw [Set.mem_singleton_iff.1 hr, hy2]
  exact ⟨rfl, fun y n h => ⟨y, h, rfl, rfl⟩⟩

theorem storeWordOffs_cscA (p : ObjRef) (x : Nat) (v : Word) :
    PresR CscKA (storeWordOffs (Z := Unit) p x v) := by
  intro σ r hr
  unfold storeWordOffs at hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ, σ) := hy1
  subst e1
  obtain ⟨y2, hy2, hr⟩ := hr
  have e2 : y2 = ((), σ) := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = (σ.machineState, σ) := hy3
  subst e3
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy4, hr⟩ := hr
  have e4 : s2 = σ := hy4.2
  subst e4
  obtain ⟨y5, hy5, hr⟩ := hr
  have e5 : y5 = ((), { s2 with machineState := ms' }) := hy5
  subst e5
  have e6 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e6]
  exact ⟨rfl, fun y n h => ⟨y, h, rfl, rfl⟩⟩

/-- The transfer's frame with the current SC's budget. -/
def UCscA (B : Word → Prop) (a b : State Unit) : Prop := UFrA B a b ∧ CscKA a b

instance (B : Word → Prop) : PreO (UCscA B) where
  refl σ := ⟨PreO.refl σ, PreO.refl σ⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, PreO.trans h1.2 h2.2⟩

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- `sched_context_update_consumed` keeps the current SC's budget. -/
theorem updateConsumed_cscA (p : ObjRef) : PresR CscKA (schedContextUpdateConsumed (Z := Unit) p) := by
  have w : ∀ c, PresR CscKA (setScObjRef scConsumedUpdate p c) := fun c s r hr => by
    obtain ⟨z, n, hk, e⟩ := updateSchedContext_memA p _ hr
    rw [e]
    refine ⟨rfl, fun y' k h => ?_⟩
    by_cases hp : s.curSc = p
    · subst hp
      simp only [Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨z, hk, rfl, rfl⟩
    · exact ⟨y', by simpa only [Function.update_of_ne hp] using h, rfl, rfl⟩
  unfold schedContextUpdateConsumed
  refine PresR.bind (fun s x hx => by rw [← getSchedContext_eqPres p s x hx]; exact PreO.refl s) fun _ =>
    PresR.bind (PresR.pure _) fun _ => ?_
  exact PresR.ite' (PresR.bind (w _) fun _ => PresR.pure _) (PresR.bind (w _) fun _ => PresR.pure _)

/-- The fault branch of `do_ipc_transfer` keeps the current SC's budget. -/
theorem doIpcTransfer_fault_cscA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb}
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) {f : Fault}
    (hf : xs.tcbFault = some f) (ep : Option ObjRef) (badge : Badge) (grant : Bool) :
    ∀ x ∈ (doIpcTransfer (Z := Unit) snd ep badge grant rcv σ).1, CscKA σ x.2 := by
  have h : PresRC CscKA (· = σ) (doIpcTransfer (Z := Unit) snd ep badge grant rcv) := by
    refine doIpcTransfer_fault_genA hks hkr hf ep badge grant ?_
    refine doFaultTransfer_genA (fun a b e => e ▸ PreO.refl a)
      (fun t g σ0 r hr => ((KPresBInst.pres : KPresB (asUser (Z := Unit) t g)) σ0 r hr).toCsc)
      (fun p => updateConsumed_cscA p) _ _ _ _ (fun s x regs hx => ?_)
      (fun rb _ k _ v => storeWordOffs_cscA rb k v)
    refine ⟨rfl, fun y' k h => ?_⟩
    by_cases hp : s.curSc = rcv
    · simp only [hp, Function.update_self, Option.some.injEq, reduceCtorEq] at h
    · exact ⟨y', by simpa only [Function.update_of_ne hp] using h, rfl, rfl⟩
  exact fun x hx => h σ rfl x hx

/-- **The current SC's budget across the `SendEP` arm of `receive_ipc`** (module docstring). -/
theorem recvSend_run_cscA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t sd : U64}
    (htr : th t = some .tcb) {e : ObjRef} {q : List ObjRef}
    {xt xs : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hal : ∀ rb, ipcBufOfA true xt = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (rep : Option ObjRef) {e' : ObjRef} {dd : SenderPayload} (hst : xs.tcbState = .blockedOnSend e' dd)
    (hcase : XferCaseA xs dd.senderCanGrant) :
    ∀ x ∈ (specRecvSendA (specPtr t) e rep (specPtr sd :: q) σ).1, CscKA σ x.2 := by
  suffices H : PresRC CscKA (· = σ) (specRecvSendA (specPtr t) e rep (specPtr sd :: q))
    from fun x hx => H σ rfl x hx
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ CscKA σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s, PreO.refl s⟩) ?_
  unfold specRecvSendA
  refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
  · have e0 : s = x.2 := (PresR.assert _ : PresR (@Eq (State Unit)) (NonDet.assert _)) s x hx
    rw [← e0]
    exact ⟨PreO.refl s, hs⟩
  refine PresRC.bind_pureA (specPtr sd) ?_
  refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
  · have h1 : CscKA s x.2 := ((KPresBInst.pres : KPresB (tcbEpDequeue (Z := Unit) (specPtr sd) e)) s x hx).toCsc
    have h2 : SchedFrameA s x.2 := SPresInst.pres s x hx
    exact ⟨h1, PreO.trans hs.1 (TKInst.pres s x hx), PreO.trans hs.2.1 h2, PreO.trans hs.2.2 h1⟩
  refine PresRC.bind_valA (P := fun s => TcbKeepA σ s ∧ SchedFrameA σ s ∧ CscKA σ s)
    (Q := fun rs => rs = xs.tcbState) (fun s hs x hx => ?_) (fun senderState hrs => ?_)
  · have hz : x = (xs.tcbState, s) := by
      unfold getThreadState at hx
      exact threadGet_valA _ (hs.1 _ _ hks) hx
    subst hz; exact ⟨PreO.refl s, hs, rfl⟩
  rw [hrs, hst]
  dsimp only
  refine PresRC.bind_pureA dd ?_
  intro s hs x hx
  obtain ⟨y, hy, hx⟩ := hx
  rcases hcase with ⟨hf, hcaps⟩ | ⟨f, hf⟩
  swap
  · refine PreO.trans (doIpcTransfer_fault_cscA (hs.1 _ _ hks) (hs.1 _ _ hkt) hf _ _ _ y hy)
      ((?_ : KPresB _) y.2 x hx).toCsc
    kbres
  have hS : ∀ rb, ipcBufOfA true xt = some rb → ∀ x < 128, ∀ v,
      PresR (UCscA (BufBytesA (ipcBufOfA true xt))) (storeWordOffs (Z := Unit) rb x v) := by
    intro rb erb x hx v σ0 r hr
    have a : UFrA (BufBytesA (ipcBufOfA true xt)) σ0 r.2 := by
      rw [erb]; exact storeWordOffs_ufrA rb hx v σ0 r hr
    exact ⟨a, storeWordOffs_cscA rb x v σ0 r hr⟩
  have hT : UCscA (BufBytesA (ipcBufOfA true xt)) s y.2 :=
    doIpcTransfer_genA (R := UCscA (BufBytesA (ipcBufOfA true xt))) (fun _ _ h => h.1)
      (fun t f σ0 r hr => ⟨PresR.ufrA (asUser_presA t f) σ0 r hr,
        ((KPresBInst.pres : KPresB (asUser (Z := Unit) t f)) σ0 r hr).toCsc⟩)
      (fun a σ0 r hr => ⟨PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a)) σ0 r hr, doMachineOp_cscA _ σ0 r hr⟩)
      (rbo := ipcBufOfA true xt) hS hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hks) (hs.1 _ _ hkt) rfl hf hal
      _ _ _ hcaps s rfl y hy
  refine PreO.trans hT.2 ((?_ : KPresB _) y.2 x hx).toCsc
  kbres

end

end

end Fl4ProofsA64.P3.Sched
