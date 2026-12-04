/-
P3 (aarch64, A64-P3 line RecvPreA): **what the live Reply leaves for a following `handle_recv`** (spec only).

`ReplyExitA t σ σ4 σ'` relates the entry state `σ` of `do_reply_transfer`, its state `σ4` before the SC tail and its end
state `σ'`: the current SC's budget and the last machine time are kept from `σ`; the tail changes only the queues, the
reprogram flag and the scheduler action, queues at most the receiver `t`, and leaves `SwA`; a receiver with its own SC
takes none, so every thread keeps its SC.

* `doIpcTransfer_normal_exA`: a fault-free message transfer keeps the current SC's budget and the last machine time.
* `replyRemove_keepScA`: `reply_remove` of a caller with an SC keeps every thread's SC (no donation).

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendCscA
import Fl4ProofsA64.P3.Stage3RecvSendSwA
import Fl4ProofsA64.P3.Stage3IpcSchedValidA
import Fl4ProofsA64.P3.IpcScReplyTransferA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **The SC tail's step** from `σ4` to `σ'` for the receiver `t`. -/
structure ReplyTailXA (t : ObjRef) (σ4 σ' : State Unit) : Prop where
  frame : σ' = { σ4 with readyQueues := σ'.readyQueues, releaseQueue := σ'.releaseQueue,
                         reprogramTimer := σ'.reprogramTimer, schedulerAction := σ'.schedulerAction }
  rq : (∀ u, σ4.schedulerAction ≠ .switchThread u) → ∀ d p y, y ∈ σ'.readyQueues d p →
    y ∈ σ4.readyQueues d p ∨ y = t
  rls : ∀ y ∈ σ'.releaseQueue, y = t ∨ y ∈ σ4.releaseQueue
  act : σ'.schedulerAction = σ4.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread ∨
    σ'.schedulerAction = .switchThread t
  sw : (∀ u, σ4.schedulerAction ≠ .switchThread u) → SwA σ'

theorem ReplyTailXA.refl (t : ObjRef) (σ : State Unit) : ReplyTailXA t σ σ :=
  ⟨rfl, fun _ _ _ _ h => Or.inl h, fun _ h => Or.inr h, Or.inl rfl, fun h u e => absurd e (h u)⟩

/-- **The live Reply's exit facts** (module docstring). -/
structure ReplyExitA (t : ObjRef) (σ σ4 σ' : State Unit) : Prop where
  csc : CscKA σ σ'
  lmt : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  tail : ReplyTailXA t σ4 σ'
  keepSc : (∀ x, σ.kheap t = some (.tcb x) → x.tcbSchedContext ≠ none) → ∀ p x, σ.kheap p = some (.tcb x) →
    ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbSchedContext = x.tcbSchedContext

/-- The current SC's budget and the last machine time. -/
def CsLmA (a b : State Unit) : Prop := CscKA a b ∧ b.machineState.lastMachineTime = a.machineState.lastMachineTime

instance : PreO CsLmA where
  refl σ := ⟨PreO.refl σ, rfl⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, h2.2.trans h1.2⟩

theorem BKeepA.toCsLm {a b : State Unit} (h : BKeepA a b) : CsLmA a b := ⟨h.toCsc, by rw [h.ms]⟩

theorem csLm_of_kpA {α : Type} (c : SMonad Unit α) [h : KPresBInst c] {σ : State Unit} {r : α × State Unit}
    (hr : r ∈ (c σ).1) : CsLmA σ r.2 := BKeepA.toCsLm (h.pres σ r hr)

/-- The frame of the message transfer with the budget and the time kept. -/
def UCsLmA (B : Word → Prop) (a b : State Unit) : Prop := UFrA B a b ∧ CsLmA a b

instance (B : Word → Prop) : PreO (UCsLmA B) where
  refl σ := ⟨PreO.refl σ, PreO.refl σ⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, PreO.trans h1.2 h2.2⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A fault-free `do_ipc_transfer`** keeps the current SC's budget and the last machine time. -/
theorem doIpcTransfer_normal_exA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    ∀ x ∈ (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv) σ).1, CsLmA σ x.2 := by
  intro x hx
  have hS : ∀ rb, ipcBufOfA true xr = some rb → ∀ k < 128, ∀ v,
      PresR (UCsLmA (BufBytesA (ipcBufOfA true xr))) (storeWordOffs (Z := Unit) rb k v) := by
    intro rb erb k hk v σ0 r hr
    have a : UFrA (BufBytesA (ipcBufOfA true xr)) σ0 r.2 := by
      rw [erb]; exact storeWordOffs_ufrA rb hk v σ0 r hr
    exact ⟨a, storeWordOffs_cscA rb k v σ0 r hr,
      ((show NdTmA (storeWordOffs (Z := Unit) rb k v) by unfold storeWordOffs; tm) σ0 r hr).2.1⟩
  exact (doIpcTransfer_genA (R := UCsLmA (BufBytesA (ipcBufOfA true xr))) (fun _ _ h => h.1)
    (fun t f σ0 r hr => ⟨PresR.ufrA (asUser_presA t f) σ0 r hr,
      ((KPresBInst.pres : KPresB (asUser (Z := Unit) t f)) σ0 r hr).toCsc, (asUser_tmA t f σ0 r hr).2.1⟩)
    (fun a σ0 r hr => ⟨PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a)) σ0 r hr, doMachineOp_cscA _ σ0 r hr,
      (doMachineOp_mtmA (loadWord_mtmA a) σ0 r hr).2.1⟩)
    (rbo := ipcBufOfA true xr) hS hPl sf hR hV htr hks hkr rfl hf hal _ _ _ hcaps σ rfl x hx).2

end

/-- Every thread's SC is kept. -/
def AllScA (a b : State Unit) : Prop :=
  ∀ p x, a.kheap p = some (.tcb x) → ∃ y, b.kheap p = some (.tcb y) ∧ y.tcbSchedContext = x.tcbSchedContext

theorem AllScA.trans {a b c : State Unit} (h1 : AllScA a b) (h2 : AllScA b c) : AllScA a c := fun p x h => by
  obtain ⟨y, hy, e⟩ := h1 p x h
  obtain ⟨z, hz, e'⟩ := h2 p y hy
  exact ⟨z, hz, e'.trans e⟩

theorem AllScA.of_sik {i : ObjRef} {M N : ObjRef → Prop} {a b : State Unit} (R : SIKA i M N false a b) :
    AllScA a b := fun _ _ h => R.tcbScA h

/-- **`reply_remove` of a caller with an SC** donates nothing. -/
theorem replyRemove_keepScA {i t r : ObjRef} {σ σ1 : State Unit} {x : Tcb} (hkt : σ.kheap t = some (.tcb x))
    (hx : x.tcbSchedContext ≠ none) (h : ((), σ1) ∈ (replyRemove (Z := Unit) t r σ).1) : AllScA σ σ1 := by
  unfold replyRemove at h
  obtain ⟨⟨rp, s1⟩, h1, h⟩ := mem_bindA.1 h
  have e1 : σ = s1 := getReply_eqPres r σ _ h1
  subst e1
  simp only at h
  obtain ⟨u, hu, h⟩ := mem_bindA.1 h
  have eu : σ = u.2 := (PresR.assert (R := @Eq (State Unit)) _) σ u hu
  rw [← eu] at h
  obtain ⟨⟨o, s2⟩, h2, h⟩ := mem_bindA.1 h
  have e2 : σ = s2 := (PresR.gets (R := @Eq (State Unit)) _) σ _ h2
  subst e2
  simp only at h
  cases o with
  | none =>
    dsimp only at h
    have h' : ((), σ1) ∈ (replyUnlinkTcb (Z := Unit) t r σ).1 := h
    exact AllScA.of_sik (replyUnlinkTcb_sikA (i := i) (M := (· = t)) (N := (· = t)) (don := false) t r rfl σ _ h')
  | some p =>
    dsimp only at h
    obtain ⟨⟨l, s3⟩, h3, h⟩ := mem_bindA.1 h
    unfold NonDet.liftM at h3
    obtain ⟨⟨y, s4⟩, h3a, h3b⟩ := mem_bindA.1 h3
    have e4 : s4 = σ := (getSchedContext_eqPres p σ _ h3a).symm
    obtain ⟨el, es3⟩ := Prod.mk.inj (show (l, s3) = (y.scReplies, s4) from h3b)
    rw [e4] at es3
    rw [es3] at h
    simp only at h
    obtain ⟨⟨c, s5⟩, h5, h⟩ := mem_bindA.1 h
    unfold getTcbObjRef at h5
    obtain ⟨ec, es5⟩ := Prod.mk.inj (threadGet_valA Tcb.tcbSchedContext hkt h5)
    rw [es5] at h
    simp only at h
    obtain ⟨v, hv, h⟩ := mem_bindA.1 h
    have T : TKeepA σ v.2 := replyUnlinkSc_tpres p r σ v hv
    obtain ⟨w, hw, h⟩ := mem_bindA.1 h
    unfold NonDet.when at hw
    split_ifs at hw with hg
    · exact absurd (ec.symm.trans hg.2) hx
    have ew : w = ((), v.2) := hw
    rw [ew] at h
    have S : SIKA i (· = t) (· = t) false v.2 σ1 :=
      replyUnlinkTcb_sikA (i := i) (M := (· = t)) (N := (· = t)) (don := false) t r rfl v.2 _ h
    refine AllScA.trans (fun q z hz => ?_) (AllScA.of_sik S)
    obtain ⟨-, -, -, -, -, -, fwd, -⟩ := T
    exact fwd q z hz

end

end Fl4ProofsA64.P3.Sched
