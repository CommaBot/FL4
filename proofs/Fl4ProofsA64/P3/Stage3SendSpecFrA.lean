/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **the spec frame of `send_ipc` to a waiting receiver** (the message transfer
writes the receiver's IPC buffer, so `SchedFrameA`'s "user memory kept" does not hold).

* `BufBytesA rb`: the bytes of the 128 words of the buffer `rb`. **`UFrA B`**: `SpecSchedA`, SC sizes kept, user memory
  kept outside `B`; a preorder, implied by `SchedFrameA` (`PresR.ufrA`).
* `storeWordOffs_ufrA`, `copyMrs_ufrA` (any state; the message length at most 127). `copyMrs_genA`,
  `doIpcTransfer_genA`: the same along any frame `R` under `UFrA`.
* `StateRelA.specSchedA`: the CSpace relation across a `SpecSchedA` step (the CNodes and the TCBs' cap slots kept).
* **`doIpcTransfer_ufrA`** (a sender without fault, no extra caps: `hcaps` as `do_ipc_transfer_relA`'s) and
  **`sendIpc_recv_ufrA`**: every outcome of the spec's `send_ipc` to a waiting receiver `d` is `UFrA` of the receiver's
  buffer bytes. The receive-slot lookup (`getReceiveSlots_oneA`) keeps the state at every state `UFrA`-reachable from a
  `StateRelA` one; the rest of `send_ipc` is `SPresA` (`P3/SpecFrameIpcA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.SpecFrameIpcA
import Fl4ProofsA64.P3.EpSendRecvA
import Fl4ProofsA64.P3.FrontEndExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

/-- The bytes of the 128 words of the buffer `rb` (none without a buffer). -/
def BufBytesA (rb : Option ObjRef) (a : Word) : Prop :=
  ∃ p, rb = some p ∧ ∃ k, k < 128 ∧ ∃ y : Word, y.toNat < 8 ∧ a = bufAddr p k + y

/-- **The scheduler frame with user memory changed inside `B` only.** -/
def UFrA (B : Word → Prop) (σ σ' : State Unit) : Prop :=
  SpecSchedA σ σ' ∧ SSzA σ σ' ∧
    ∀ a, ¬ B a → σ'.machineState.underlyingMemory a = σ.machineState.underlyingMemory a

instance ufrPreOA (B : Word → Prop) : PreO (UFrA B) where
  refl σ := ⟨SpecSchedA.refl σ, SSzA.refl σ, fun _ _ => rfl⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, SSzA.trans h1.2.1 h2.2.1, fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

theorem UFrA.of_fr {B : Word → Prop} {σ σ' : State Unit} (h : SchedFrameA σ σ') : UFrA B σ σ' :=
  ⟨h.1, h.2.1, fun _ _ => by rw [h.2.2]⟩

theorem PresR.ufrA {B : Word → Prop} {α : Type} {m : SMonad Unit α} (h : SPresA m) : PresR (UFrA B) m :=
  fun s x hx => UFrA.of_fr (h s x hx)

theorem PresR.mapM_memA {σ β γ : Type} {R : σ → σ → Prop} [PreO R] {f : γ → NonDet σ β} :
    ∀ (l : List γ), (∀ a ∈ l, PresR R (f a)) → PresR R (NonDet.mapM f l)
  | [], _ => PresR.pure _
  | a :: l, h => by
    show PresR R (NonDet.bind (f a) fun b => NonDet.bind (NonDet.mapM f l) fun bs => NonDet.pure (b :: bs))
    exact PresR.bind (h a (by simp)) fun _ =>
      PresR.bind (PresR.mapM_memA l fun x hx => h x (by simp [hx])) fun _ => PresR.pure _

theorem PresRC.monoPA {σ α : Type} {R : σ → σ → Prop} {P P' : σ → Prop} {m : NonDet σ α}
    (hP : ∀ s, P s → P' s) (h : PresRC R P' m) : PresRC R P m := fun s hs x hx => h s (hP s hs) x hx

/-- Binding after a step with one outcome keeping the (fixed) state. -/
theorem PresRC.bind_oneA {σ α β : Type} {R : σ → σ → Prop} {m : NonDet σ α} {f : α → NonDet σ β}
    {s0 : σ} {a : α} (hm : m s0 = ({(a, s0)}, False)) (hf : PresRC R (· = s0) (f a)) :
    PresRC R (· = s0) (NonDet.bind m f) := by
  rintro s rfl x ⟨y, hy, hx⟩
  rw [hm] at hy
  have e : y = (a, s) := hy
  subst e
  exact hf s rfl x hx

theorem PresRC.bind_pureA {σ α β : Type} {R : σ → σ → Prop} {P : σ → Prop} {f : α → NonDet σ β} (a : α)
    (hf : PresRC R P (f a)) : PresRC R P (NonDet.bind (NonDet.pure a) f) := by
  rintro s hs x ⟨y, hy, hx⟩
  have e : y = (a, s) := hy
  subst e
  exact hf s hs x hx

/-! ## User-memory stores -/

theorem storeWord_memA {p w : Word} {ms : MachineState} {x : Unit × MachineState} (hx : x ∈ (storeWord p w ms).1) :
    x.2.underlyingMemory = storeMem ms.underlyingMemory p w := by
  unfold storeWord at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = ((), ms) := hy1.2
  subst e1
  have e2 : x = ((), { ms with underlyingMemory := storeMem ms.underlyingMemory p w }) := hx
  rw [e2]

theorem loadWord_keepA (a : Word) : ∀ ms, ∀ x ∈ (loadWord a ms).1, x.2.underlyingMemory = ms.underlyingMemory := by
  intro ms x hx
  obtain ⟨y1, hy1, hx⟩ := hx
  have e1 : y1 = (ms.underlyingMemory, ms) := hy1
  subst e1
  obtain ⟨y2, hy2, hx⟩ := hx
  have e2 : y2 = ((), ms) := hy2.2
  subst e2
  rw [mem_pureA hx]

/-- **A store into word `x < 128` of the buffer `p`.** -/
theorem storeWordOffs_ufrA (p : ObjRef) {x : Nat} (hx : x < 128) (v : Word) :
    PresR (UFrA (BufBytesA (some p))) (storeWordOffs (Z := Unit) p x v) := by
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
  have hm : (a, ms') ∈ (storeWord (p + BitVec.ofNat 64 (x * wordSize)) v σ.machineState).1 := hy4.1
  have e4 : s2 = σ := hy4.2
  subst e4
  obtain ⟨y5, hy5, hr⟩ := hr
  have e5 : y5 = ((), { s2 with machineState := ms' }) := hy5
  subst e5
  have e6 : r = (a, { s2 with machineState := ms' }) := hr
  rw [e6]
  have hmem := storeWord_memA hm
  refine ⟨⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, SSzA.of_kheap rfl, fun b hb => ?_⟩
  show ms'.underlyingMemory b = _
  rw [hmem]
  exact storeMem_other _ _ _ _ fun y hy e => hb ⟨p, rfl, x, hx, y, hy, e⟩

/-- **`copy_mrs`** along any frame of the user registers, the word loads and the receive buffer's word stores. -/
theorem copyMrs_genA {R : State Unit → State Unit → Prop} [PreO R]
    (hU : ∀ {α : Type} (t : ObjRef) (f : UserMonad α), PresR R (asUser (Z := Unit) t f))
    (hL : ∀ a, PresR R (doMachineOp (Z := Unit) (loadWord a)))
    (snd : ObjRef) (sbuf : Option ObjRef) (rcv : ObjRef) (rbuf : Option ObjRef)
    (hS : ∀ rb, rbuf = some rb → ∀ x < 128, ∀ v, PresR R (storeWordOffs (Z := Unit) rb x v))
    (n : LengthType) (hn : n.toNat ≤ 127) : PresR R (copyMrs (Z := Unit) snd sbuf rcv rbuf n) := by
  unfold copyMrs
  refine PresR.bind_pure _ _ ?_
  refine PresR.bind (PresR.mapM_memA _ fun x _ => PresR.bind (hU _ _) fun _ => hU _ _) (fun _ => ?_)
  rcases sbuf with _ | sb <;> rcases rbuf with _ | rb <;> dsimp only
  · exact PresR.bind (PresR.pure _) fun _ => PresR.pure _
  · exact PresR.bind (PresR.pure _) fun _ => PresR.pure _
  · exact PresR.bind (PresR.pure _) fun _ => PresR.pure _
  · refine PresR.bind (PresR.mapM_memA _ fun x hx => ?_) fun _ => PresR.pure _
    have hx' : x < 128 := by
      simp only [unat, List.mem_range'_1] at hx
      omega
    refine PresR.bind ?_ fun v => hS rb rfl x hx' v
    unfold loadWordOffs
    exact hL _

/-- **`copy_mrs`** writes only the receive buffer's words. -/
theorem copyMrs_ufrA (snd : ObjRef) (sbuf : Option ObjRef) (rcv : ObjRef) (rbuf : Option ObjRef) (n : LengthType)
    (hn : n.toNat ≤ 127) : PresR (UFrA (BufBytesA rbuf)) (copyMrs (Z := Unit) snd sbuf rcv rbuf n) :=
  copyMrs_genA (fun t f => PresR.ufrA (asUser_presA t f))
    (fun a => PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a))) snd sbuf rcv rbuf
    (fun rb e x hx v => e ▸ storeWordOffs_ufrA rb hx v) n hn

theorem miLength_leA (w : Data) : (dataToMessageInfo w).miLength.toNat ≤ 120 := by
  unfold dataToMessageInfo
  dsimp only
  split
  · decide
  · rename_i h
    simp only [gt_iff_lt, BitVec.not_lt, BitVec.le_def] at h
    simpa using h

/-- **`StateRelA` across a `SpecSchedA` step** (the CNodes and the TCBs' cap slots are kept). -/
theorem _root_.Fl4ProofsA64.P3.StateRelA.specSchedA {th : TypedHeapA} {mem : U64 → U64} {σ σ' : State Unit}
    (J : StateRelA th mem σ) (HS : SpecSchedA σ σ') : StateRelA th mem σ' := by
  constructor
  · intro p r hp
    obtain ⟨cs, h1, h2, h3⟩ := J.cnode p r hp
    exact ⟨cs, HS.keep h1 (fun _ h => by cases h)
      (fun h => by rcases h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2, h3⟩
  · intro t ht
    obtain ⟨x, h1, h2⟩ := J.tcb t ht
    obtain ⟨x', e', hx⟩ := HS.tcb h1
    exact ⟨x', e', fun i hi => by rw [hx.1]; exact h2 i hi⟩

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 1000000 in
/-- **`do_ipc_transfer` without fault and extra caps** along any frame `R` under `UFrA` of the receiver's buffer. -/
theorem doIpcTransfer_genA {R : State Unit → State Unit → Prop} [PreO R] {B : Word → Prop}
    (hUF : ∀ a b, R a b → UFrA B a b)
    (hU : ∀ {α : Type} (t : ObjRef) (f : UserMonad α), PresR R (asUser (Z := Unit) t f))
    (hL : ∀ a, PresR R (doMachineOp (Z := Unit) (loadWord a))) {rbo : Option ObjRef}
    (hS : ∀ rb, rbo = some rb → ∀ x < 128, ∀ v, PresR R (storeWordOffs (Z := Unit) rb x v))
    {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hrbo : ipcBufOfA true xr = rbo) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    PresRC R (· = σ)
      (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) := by
  have reach : ∀ s, R σ s → StateRelA th (L.mem sf) s := fun s h => hR.specSchedA (hUF _ _ h).1
  unfold doIpcTransfer
  refine PresRC.bind_oneA (lookupIpcBuffer_eqA hkr true) ?_
  refine PresRC.bind_oneA (threadGet_eq _ hks) ?_
  simp only [hf]
  refine PresRC.bind_oneA (lookupIpcBuffer_eqA hks false) ?_
  unfold doNormalTransfer
  refine PresRC.bind_oneA (getMessageInfo_eqA hks) ?_
  cases grant <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
    | refine PresRC.bind_pureA (R := R) [] ?_
    | refine PresRC.bind_oneA (catch_lookupExtraCaps_nilA
        (by rcases hcaps with h | h | h <;> first | exact Or.inl h | exact Or.inr h | cases h)) ?_
  all_goals
    refine PresRC.monoPA (P' := fun s => R σ s)
      (fun s h => h ▸ PreO.refl s) ?_
    refine PresRC.bind_inv (fun s hs x hx => ?_) (fun _ => ?_)
    · have h := copyMrs_genA (R := R) hU hL (specPtr snd) (ipcBufOfA false xs) (specPtr rcv) (ipcBufOfA true xr)
        (fun rb e => hS rb (hrbo ▸ e)) _
        (by have := miLength_leA (xs.tcbArch.tcbContext.userRegs msg_info_register); omega) s x hx
      exact ⟨h, PreO.trans hs h⟩
    refine PresRC.bind_inv (fun s hs x hx => ?_)
      (fun _ => PresRC.of_pres (by unfold setMessageInfo; exact PresR.bind (hU _ _) fun _ => hU _ _))
    have hsl : ∀ rb, ipcBufOfA true xr = some rb →
        ∃ sl, getReceiveSlots (Z := Unit) (specPtr rcv) (some rb) s = ({(sl, s)}, False) :=
      fun rb hrb => getReceiveSlots_oneA hPl sf s (reach s hs) hV htr (hal rb hrb)
    rw [transferCaps_nilA _ ep _ _ hsl] at hx
    have e : x.2 = s := by rw [Set.mem_singleton_iff.mp hx]
    exact ⟨by rw [e]; exact PreO.refl s, by rw [e]; exact hs⟩

/-- **`do_ipc_transfer` without fault and extra caps** writes only the receiver's buffer (module docstring). -/
theorem doIpcTransfer_ufrA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {snd rcv : U64}
    (htr : th rcv = some .tcb) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) (hf : xs.tcbFault = none)
    (hal : ∀ rb, ipcBufOfA true xr = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (ep : Option ObjRef) (badge : Badge) (grant : Bool)
    (hcaps : grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
    PresRC (UFrA (BufBytesA (ipcBufOfA true xr))) (· = σ)
      (doIpcTransfer (Z := Unit) (specPtr snd) ep badge grant (specPtr rcv)) :=
  doIpcTransfer_genA (R := UFrA (BufBytesA (ipcBufOfA true xr))) (fun _ _ h => h)
    (fun t f => PresR.ufrA (asUser_presA t f)) (fun a => PresR.ufrA (doMachineOp_presA _ (loadWord_keepA a)))
    (rbo := ipcBufOfA true xr) (fun rb e x hx v => e ▸ storeWordOffs_ufrA rb hx v)
    hPl sf hR hV htr hks hkr rfl hf hal ep badge grant hcaps

/-- One step keeping the scheduler frame and every TCB, along the reachability predicate. -/
theorem stepKA {B : Word → Prop} {σ0 : State Unit} {α : Type} (m : SMonad Unit α) [hs : SPresInst m]
    [hk : TKInst m] :
    ∀ s, (TcbKeepA σ0 s ∧ UFrA B σ0 s) → ∀ x ∈ (m s).1, UFrA B s x.2 ∧ (TcbKeepA σ0 x.2 ∧ UFrA B σ0 x.2) :=
  fun s h x hx =>
    have h1 : UFrA B s x.2 := UFrA.of_fr (hs.pres s x hx)
    ⟨h1, PreO.trans h.1 (hk.pres s x hx), PreO.trans h.2 h1⟩

set_option maxHeartbeats 1000000 in
/-- **`send_ipc` to a waiting receiver** (module docstring). -/
theorem sendIpc_recv_ufrA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {q : List ObjRef}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint (.recvEP (specPtr d :: q))))
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (blk call : Bool) (badge : Badge) (g gr cd : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) :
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
      exact doIpcTransfer_ufrA hPl sf (hR.specSchedA hs.2.1) hV htr (hs.1 _ _ hkt) (hs.1 _ _ hkd) hf hal _ _ _ hcaps
        s rfl x hx
    all_goals (dsimp only; exact PresRC.bind_fail)

end

end

end Fl4ProofsA64.P3.Sched
