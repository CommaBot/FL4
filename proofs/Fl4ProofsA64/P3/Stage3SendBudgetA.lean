/-
P3 (aarch64, A64-P3 Stage 3, dispatch restore): **the budget frame across a message transfer** (shared by the
woken-receiver IPC arms).

`BKeepA` keeps the whole machine state, which the transfer's buffer stores change. `BLA σ σ'` is `BKeepA` with the
last machine time in place of the machine state: the current thread and SC, the clock, the consumed time, the idle
thread and the last machine time are kept, a resuming state came from a resuming state, and the current SC keeps its
refills and refill maximum.

* `BKeepA.toBLA`, `PresR.blA` (every `KPresB` step), `doMachineOp_blA`, `storeWordOffs_blA`.
* `doIpcTransfer_blA`: `doIpcTransfer_genA` along `UFrA ∧ BLA` (a sender without fault and extra caps).
* **`sendIpc_recv_blA`**: every outcome of the spec's `send_ipc` to a waiting receiver is `BLA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendSpecFrA
import Fl4ProofsA64.P3.Stage3SigBudgetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **The budget frame up to the user memory** (module docstring). -/
structure BLA (σ σ' : State Unit) : Prop where
  ct : σ'.curThread = σ.curThread
  csc : σ'.curSc = σ.curSc
  time : σ'.curTime = σ.curTime
  used : σ'.consumedTime = σ.consumedTime
  idle : σ'.idleThread = σ.idleThread
  lmt : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime
  act : σ'.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread
  sc : ∀ y' n, σ'.kheap σ.curSc = some (.schedContext y' n) → ∃ y, σ.kheap σ.curSc = some (.schedContext y n) ∧
    y'.scRefills = y.scRefills ∧ y'.scRefillMax = y.scRefillMax

theorem BKeepA.toBLA {σ σ' : State Unit} (h : BKeepA σ σ') : BLA σ σ' :=
  ⟨h.ct, h.csc, h.time, h.used, h.idle, by rw [h.ms], h.act, h.sc⟩

instance : PreO BLA where
  refl σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun y _ h => ⟨y, h, rfl, rfl⟩⟩
  trans h1 h2 := ⟨h2.ct.trans h1.ct, h2.csc.trans h1.csc, h2.time.trans h1.time, h2.used.trans h1.used,
    h2.idle.trans h1.idle, h2.lmt.trans h1.lmt, fun h => h1.act (h2.act h), fun y'' n h => by
      obtain ⟨y', h', a', b'⟩ := h2.sc y'' n (by rw [h1.csc]; exact h)
      rw [h1.csc] at h'
      obtain ⟨y, h0, a, b⟩ := h1.sc y' n h'
      exact ⟨y, h0, a'.trans a, b'.trans b⟩⟩

theorem PresR.blA {α : Type} {m : SMonad Unit α} (h : KPresB m) : PresR BLA m := fun σ r hr => (h σ r hr).toBLA

theorem PresR.andA {α : Type} {R1 R2 : State Unit → State Unit → Prop} {m : SMonad Unit α} (h1 : PresR R1 m)
    (h2 : PresR R2 m) : PresR (fun a b => R1 a b ∧ R2 a b) m := fun σ r hr => ⟨h1 σ r hr, h2 σ r hr⟩

theorem doMachineOp_blA {α : Type} (mop : NonDet MachineState α)
    (h : ∀ ms, ∀ x ∈ (mop ms).1, x.2.lastMachineTime = ms.lastMachineTime) :
    PresR BLA (doMachineOp (Z := Unit) mop) := by
  intro σ r hr
  obtain ⟨y1, hy1, hr⟩ := hr
  have e1 : y1 = (σ.machineState, σ) := hy1
  subst e1
  obtain ⟨⟨⟨a, ms'⟩, s2⟩, hy2, hr⟩ := hr
  have hm : (a, ms') ∈ (mop σ.machineState).1 := hy2.1
  have e2 : s2 = σ := hy2.2
  subst e2
  obtain ⟨y3, hy3, hr⟩ := hr
  have e3 : y3 = ((), { s2 with machineState := ms' }) := hy3
  subst e3
  have e4 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e4]
  exact ⟨rfl, rfl, rfl, rfl, rfl, h _ _ hm, id, fun y _ h => ⟨y, h, rfl, rfl⟩⟩

theorem loadWord_lmtA (a : Word) : ∀ ms, ∀ x ∈ (loadWord a ms).1, x.2.lastMachineTime = ms.lastMachineTime := by
  intro ms x hx
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = (ms.underlyingMemory, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, hx⟩ := hx
  have e2 : y2 = ((), ms) := hy2.2
  subst e2
  rw [mem_pureA hx]

theorem storeWord_lmtA (p w : Word) : ∀ ms, ∀ x ∈ (storeWord p w ms).1, x.2.lastMachineTime = ms.lastMachineTime := by
  intro ms x hx
  unfold storeWord at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = ((), ms) := hy1.2
  subst e1
  have e2 : x = ((), { ms with underlyingMemory := storeMem ms.underlyingMemory p w }) := hx
  rw [e2]

theorem storeWordOffs_blA (p : ObjRef) (x : Nat) (v : Word) : PresR BLA (storeWordOffs (Z := Unit) p x v) := by
  unfold storeWordOffs
  exact PresR.bind PresR.get fun _ => PresR.bind (PresR.assert _) fun _ => doMachineOp_blA _ (storeWord_lmtA _ _)

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- `UFrA` and `BLA`. -/
def UBA (B : Word → Prop) (a b : State Unit) : Prop := UFrA B a b ∧ BLA a b

instance (B : Word → Prop) : PreO (UBA B) where
  refl σ := ⟨PreO.refl σ, PreO.refl σ⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, PreO.trans h1.2 h2.2⟩

/-- **The transfer keeps the budget frame** (module docstring). -/
theorem doIpcTransfer_blA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    PresRC (UBA (BufBytesA (ipcBufOfA true xr))) (· = σ)
      (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) :=
  doIpcTransfer_genA (R := UBA (BufBytesA (ipcBufOfA true xr))) (fun _ _ h => h.1)
    (fun t f => PresR.andA (PresR.ufrA (asUser_presA t f)) (PresR.blA (asUser_bkA t f)))
    (fun a => PresR.andA (PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a))) (doMachineOp_blA _ (loadWord_lmtA a)))
    (rbo := ipcBufOfA true xr) (fun rb e x hx v => PresR.andA (e ▸ storeWordOffs_ufrA rb hx v) (storeWordOffs_blA rb x v))
    hPl sf hR hV htr hks hkr rfl hf hal ep badge grant hcaps

/-- One step keeping the scheduler frame, every TCB and the budget frame, along the reachability predicate. -/
theorem stepKBA {B : Word → Prop} {σ0 : State Unit} {α : Type} (m : SMonad Unit α) [hs : SPresInst m]
    [hk : TKInst m] [hb : KPresBInst m] :
    ∀ s, (TcbKeepA σ0 s ∧ UBA B σ0 s) → ∀ x ∈ (m s).1, UBA B s x.2 ∧ (TcbKeepA σ0 x.2 ∧ UBA B σ0 x.2) :=
  fun s h x hx =>
    have h1 : UBA B s x.2 := ⟨UFrA.of_fr (hs.pres s x hx), (hb.pres s x hx).toBLA⟩
    ⟨h1, PreO.trans h.1 (hk.pres s x hx), PreO.trans h.2 h1⟩

set_option maxHeartbeats 1000000 in
/-- **`send_ipc` to a waiting receiver keeps the budget frame** (module docstring). -/
theorem sendIpc_recv_blA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    ∀ x ∈ (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e σ).1, BLA σ x.2 := by
  suffices H : PresRC (UBA (BufBytesA (ipcBufOfA true xd))) (· = σ)
      (sendIpc (Z := Unit) blk call badge g gr cd (specPtr t) e) from fun x hx => (H σ rfl x hx).2
  unfold sendIpc
  refine PresRC.bind_oneA (getEndpoint_eq hk) ?_
  refine PresRC.monoPA (P' := fun s => TcbKeepA σ s ∧ UBA (BufBytesA (ipcBufOfA true xd)) σ s)
    (fun s h => h ▸ ⟨fun _ _ h => h, PreO.refl s⟩) ?_
  cases blk <;> dsimp only
  all_goals
    refine PresRC.bind_inv (stepKBA _) fun _ => ?_
    refine PresRC.bind_inv (stepKBA _) fun recvState => ?_
    cases recvState
    case blockedOnReceive a r dd =>
      dsimp only
      refine PresRC.bind_pureA r ?_
      refine PresRC.bind_last (fun s hs x hx => ?_) (fun _ => PresR.andA (PresR.ufrA (by spres)) (PresR.blA (by kbres)))
      exact doIpcTransfer_blA hPl sf (hR.specSchedA hs.2.1.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hf hal _ _ _ hcaps
        s rfl x hx
    all_goals (dsimp only; exact PresRC.bind_fail)

end

end

end Fl4ProofsA64.P3.Sched
