/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I6 (1/2): `getReceiveSlots` and the composing combinators** (l4v
`get_receive_slots_reads_respects`; port of the A64 `ConfRRDet`, `ConfRecvSlots`).

`getReceiveSlots thread (some rb)` reads the receive buffer's words 125..127 (`loadCapTransfer`), looks the receive root up in the
receiver's CSpace (`lookupCap`), then the target slot, checks it is empty and returns it (or nothing). For a receiver of the
subject's label and a readable receive buffer it behaves identically (`NdSim`) in two related states. Combinators on `ReadsRespectsX`:
`of_ndsim`, `bindE`, `catch`. Hypotheses: the buffer is aligned, does not wrap and is readable (`xib_lookup_read` gives them).
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.AcIpcXfer

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem ReadsRespectsX.of_ndsim {α : Type} (aag : PASX L) (l : L) {P : State DetExt → Prop} {m : NonDet (State DetExt) α}
    (h : ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → P s → P t → NdSim m s t) : ReadsRespectsX aag l P m := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨-, hM, -, -, hD'⟩ := h s t hI hA hs ht
  obtain ⟨hx2, hx'⟩ := hM x hx
  have e : y = (x.1, t) := hD'.1 hy hx'
  subst e
  rw [hx2]
  exact ⟨rfl, hI, hA⟩

/-- A read-only computation (`NdSim` at a state and itself) leaves the state alone. -/
theorem NdSim.keep {α : Type} {m : NonDet (State DetExt) α} {s : State DetExt} (h : NdSim m s s) :
    ∀ z ∈ (m s).1, z.2 = s := fun z hz => (h.2.1 z hz).1

/-- Sequencing in the exception monad, the results compared as `Except` values (equal in both runs). `hv` carries the first half's
postcondition (on `ok` results) into the second half's precondition. -/
theorem ReadsRespectsX.bindE {ε α β : Type} (aag : PASX L) (l : L) {P Q : State DetExt → Prop} {Pg : α → State DetExt → Prop}
    {m : NonDetE (State DetExt) ε α} {f : α → NonDetE (State DetExt) ε β}
    (hm : ReadsRespectsX aag l P (ExceptT.run m))
    (hv : NonDet.Valid Q (ExceptT.run m) fun r s => ∀ a, r = .ok a → Pg a s)
    (hf : ∀ a, ReadsRespectsX aag l (Pg a) (ExceptT.run (f a))) :
    ReadsRespectsX aag l (fun s => P s ∧ Q s) (ExceptT.run (m >>= f)) := by
  show ReadsRespectsX aag l _ (NonDet.bind (ExceptT.run m) (fun e => ExceptT.bindCont f e))
  refine EquivValid.bind (Pg := fun r s => ∀ a, r = .ok a → Pg a s) (fun r => ?_) hm hv
  cases r with
  | error e => exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
  | ok a => exact EquivValid.mono (hf a) (fun s hs => hs a rfl)

/-- `constOnFailure c m`/`emptyOnFailure`: the handler is the constant `c`. -/
theorem ReadsRespectsX.catch {ε α : Type} (aag : PASX L) (l : L) {P : State DetExt → Prop} {m : NonDetE (State DetExt) ε α} (c : α)
    (hm : ReadsRespectsX aag l P (ExceptT.run m)) :
    ReadsRespectsX aag l (fun s => P s ∧ True) (NonDetE.catch m fun _ => NonDet.pure c) := by
  unfold NonDetE.catch
  refine EquivValid.bind (Q := fun _ => True) (Pg := fun _ _ => True) (fun r => ?_) hm (fun _ _ _ _ => trivial)
  cases r with
  | error e => exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
  | ok a => exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)


theorem xcp_bufAddr_align {rb : Word} (h : rb.toNat % 8 = 0) (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (k : Nat) (hk : k < 128) :
    (bufAddr rb k).toNat % 8 = 0 := by
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hw : wordSize = 8 := rfl
  rw [h2] at hnw
  have hk8 : (BitVec.ofNat 64 (k * wordSize)).toNat = k * 8 := by
    simp only [BitVec.toNat_ofNat]; rw [hw]; exact Nat.mod_eq_of_lt (by omega)
  unfold bufAddr
  have hlt : rb.toNat + k * 8 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hk8, Nat.mod_eq_of_lt hlt]
  omega

theorem xcp_dmo_loadWord {Z : Type} [StateExt Z] (σ : State Z) (a : Word) (h : a.toNat % 8 = 0) :
    doMachineOp (Z := Z) (loadWord a) σ = ({(loadWordAt σ.machineState.underlyingMemory a, σ)}, False) := by
  unfold doMachineOp
  rw [nd_gets_bind, loadWord_eq _ _ h, nd_bind_one (selectF_one _ σ)]
  dsimp only
  rw [nd_bind_one (show NonDet.modify (fun state : State Z => { state with machineState := σ.machineState }) σ =
    ({((), σ)}, False) from rfl)]
  rfl

theorem xcp_loadCapTransfer_eq {σ : State DetExt} {rb : Word} (hal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0) :
    loadCapTransfer (Z := DetExt) rb σ =
      ({(⟨dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 125)),
          dataToCptr (loadWordAt σ.machineState.underlyingMemory (bufAddr rb 126)),
          loadWordAt σ.machineState.underlyingMemory (bufAddr rb 127)⟩, σ)}, False) := by
  unfold loadCapTransfer captransferFromWords
  rw [nd_pure_bind']
  have e0 : rb + BitVec.ofNat 64 (msgMaxLength + msgMaxExtraCaps + 2) * BitVec.ofNat 64 wordSize = bufAddr rb 125 := by
    unfold bufAddr; congr 1
  have e1 : bufAddr rb 125 + BitVec.ofNat 64 wordSize = bufAddr rb 126 := by
    unfold bufAddr; rw [BitVec.add_assoc]; congr 1
  have e2 : bufAddr rb 125 + 2 * BitVec.ofNat 64 wordSize = bufAddr rb 127 := by
    unfold bufAddr; rw [BitVec.add_assoc]; congr 1
  rw [e0, e1, e2, nd_bind_one (xcp_dmo_loadWord σ _ (hal 125 (by omega))),
    nd_bind_one (xcp_dmo_loadWord σ _ (hal 126 (by omega))), nd_bind_one (xcp_dmo_loadWord σ _ (hal 127 (by omega)))]
  rfl


theorem xcp_loadCapTransfer_sim (aag : PASX L) {s s' : State DetExt} (hI : ReadsEquivX aag s s') {rb : Word}
    (hal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0) (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) :
    NdSim (loadCapTransfer (Z := DetExt) rb : SMonad DetExt CapTransfer) s s' := by
  have w : ∀ k, k ∈ [125, 126, 127] →
      loadWordAt s.machineState.underlyingMemory (bufAddr rb k) = loadWordAt s'.machineState.underlyingMemory (bufAddr rb k) :=
    fun k hk => xib_loadWordAt_agree (fun i hi => xix_mem_eq hI (xib_bufWord_readable hnw hrd (by simp at hk; omega) hi))
  unfold NdSim NdDet
  rw [xcp_loadCapTransfer_eq hal (σ := s), xcp_loadCapTransfer_eq hal (σ := s'), w 125 (by simp), w 126 (by simp), w 127 (by simp)]
  simp

theorem xcp_unifyFailure_ok_mem {F α : Type} {m : NonDetE (State DetExt) F α} {τ τ' : State DetExt} {a : α}
    (hu : (Except.ok a, τ') ∈ ((unifyFailure m : NonDetE (State DetExt) Unit α) τ).1) : (Except.ok a, τ') ∈ (m τ).1 := by
  unfold unifyFailure NonDetE.handleE at hu
  obtain ⟨⟨r, s2⟩, g1, g2⟩ := bind_mem hu
  cases r with
  | ok v =>
    have g3 : (Except.ok a, τ') = ((Except.ok v : Except Unit α), s2) := g2
    obtain ⟨g4, g5⟩ := Prod.mk.inj g3
    cases g4
    rw [g5]; exact g1
  | error e =>
    have := throwE_mem g2
    simp at this

theorem xcp_getReceiveSlots_sim (aag : PASX L) (l : L) {s s' : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s s')
    (hA : AffectsEquivX aag l s s') {thread rb : ObjRef} (hown : aag.objAbs thread = aag.subject)
    (hal : rb.toNat % 2 ^ msgAlignBits = 0) (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) :
    NdSim (getReceiveSlots thread (some rb) : SMonad DetExt (List CslotPtr)) s s' := by
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hal' : rb.toNat % 8 = 0 := by rw [h2] at hal; omega
  have hal8 : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0 := fun k hk =>
    xcp_bufAddr_align (by simpa [bufAddr] using hal') hnw k hk
  unfold getReceiveSlots
  refine NdSim.bind (xcp_loadCapTransfer_sim aag hI hal8 hnw hrd) (fun ct _ => ?_)
  unfold emptyOnFailure
  refine NdSim.catch ?_ (fun _ _ => NdSim.pure _ s s')
  refine NdSimE.bind (NdSimE.handleE (lookupCap_sim aag l hp hI hA hown _) (fun _ _ => NdSimE.throwError _ s s')) (fun cnode hcn => ?_)
  have hc : ∀ o r g, cnode = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro o r g hcg
    have hm : (Except.ok cnode, s) ∈ ((lookupCap thread ct.ctReceiveRoot : LFMonad DetExt Cap) s).1 := xcp_unifyFailure_ok_mem hcn
    exact lookupCap_cnode_owned hp hown hm o r g hcg
  refine NdSimE.bind (NdSimE.handleE (lookupSlotForCnodeOp_sim aag l hp hI hA false hc _ _) (fun _ _ => NdSimE.throwError _ s s'))
    (fun slot hsl => ?_)
  have hm : (Except.ok slot, s) ∈ ((lookupSlotForCnodeOp false cnode ct.ctReceiveIndex (unat ct.ctReceiveDepth) : SEMonad DetExt CslotPtr) s).1 :=
    xcp_unifyFailure_ok_mem hsl
  have hown' := (lookupSlotForCnodeOp_owned' hp hc hm).2
  have hk : s.kheap slot.1 = s'.kheap slot.1 := xix_kheap_eq hI hA (Or.inl (xix_canRead_of_owned hown'))
  exact NdSimE.bind (NdSimE.liftE (NdSim.ofGetCap slot hk)) (fun cap _ =>
    NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s s')) (fun _ _ => NdSimE.returnOk _ s s'))

/-- **`getReceiveSlots` has a single value whenever it does not fail** (for a receiver of the subject's label and a readable receive buffer):
`NdSim` at a state and itself. -/
theorem xcp_getReceiveSlots_one (aag : PASX L) (l : L) {σ : State DetExt} (hp : PasRefined aag σ) {thread rb : ObjRef}
    (hown : aag.objAbs thread = aag.subject) (hal : rb.toNat % 2 ^ msgAlignBits = 0)
    (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a)
    (hnf : ¬ (getReceiveSlots (Z := DetExt) thread (some rb) σ).2) :
    ∃ sl, getReceiveSlots (Z := DetExt) thread (some rb) σ = ({(sl, σ)}, False) := by
  exact NdSim.one (xcp_getReceiveSlots_sim aag l hp (ReadsEquivX.refl aag σ) (AffectsEquivX.refl aag l σ) hown hal hnw hrd) hnf


end

end Fl4Proofs.P4
