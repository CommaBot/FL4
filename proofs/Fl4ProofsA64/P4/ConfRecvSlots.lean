/-
P4 (DESIGN.md §9), confidentiality **C3i, `getReceiveSlots`** (l4v `get_receive_slots_reads_respects`).

`getReceiveSlots thread (some rb)` reads the receive buffer's words 125..127 (`loadCapTransfer`), looks the receive root up in the
receiver's CSpace (`lookupCap`), then the target slot (`lookupTargetSlot`), checks it is empty, and returns it (or nothing). For a
receiver `thread` of the subject's label it behaves identically (`NdSim`) in two related states provided the buffer is readable.

Hypotheses (the same as the integrity side's `lookupIpcBuffer_recv`/`IpcBufAlignA`, none new): `hal` the buffer is aligned to its size,
`hnw` it does not wrap, `hrd` every address of the buffer is readable by the subject (l4v `ipc_buffer_has_read_auth`). For a buffer that comes from
`lookupIpcBuffer true thread`, `hrd` is derived by `ConfIpcBufRead.lookupIpcBuffer_recv_read` + `ptrRange_canRead` (see the corollary there,
which gives `hal`/`hnw`/`hrd` together).

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.ConfLookup
import Fl4ProofsA64.P4.AcIpcXfer
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P3.EpCopyMrsA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- A readable address holds the same byte in two related states. -/
theorem mem_eq_of_obs {aag : PASA L} {s t : State Unit} (hr : ReadsEquiv aag s t) {x : Word} (hx : aag.canRead x) :
    s.machineState.underlyingMemory x = t.machineState.underlyingMemory x :=
  (hr.states _ hx).machine.1 x rfl

theorem loadWordAt_congr {um um' : Word → Word8} {p : Word}
    (h : ∀ i ∈ intUpto 0 7, um (p + (7 - BitVec.ofInt 64 i)) = um' (p + (7 - BitVec.ofInt 64 i))) :
    loadWordAt um p = loadWordAt um' p := by
  unfold loadWordAt
  congr 1
  exact List.map_congr_left h

theorem capTransfer_offsets : ∀ k ∈ [125, 126, 127], ∀ i ∈ intUpto 0 7,
    (BitVec.ofNat 64 (k * wordSize) + (7 - BitVec.ofInt 64 i)).toNat < 1024 := by
  decide

/-- The 24 bytes of the cap-transfer words lie in the buffer, hence are readable. -/
theorem capTransfer_readable {aag : PASA L} {rb : Word} (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) {k : Nat} (hk : k ∈ [125, 126, 127]) {i : Int} (hi : i ∈ intUpto 0 7) :
    aag.canRead (bufAddr rb k + (7 - BitVec.ofInt 64 i)) := by
  apply hrd
  have hc := capTransfer_offsets k hk i hi
  have e : bufAddr rb k + (7 - BitVec.ofInt 64 i) = rb + (BitVec.ofNat 64 (k * wordSize) + (7 - BitVec.ofInt 64 i)) := by
    unfold bufAddr; rw [BitVec.add_assoc]
  rw [e]
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hb : (rb + (BitVec.ofNat 64 (k * wordSize) + (7 - BitVec.ofInt 64 i))).toNat =
      rb.toNat + (BitVec.ofNat 64 (k * wordSize) + (7 - BitVec.ofInt 64 i)).toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2] at hnw
  refine ⟨by omega, ?_⟩
  rw [h2]; omega

theorem loadCapTransfer_sim (aag : PASA L) {s s' : State Unit} (hI : ReadsEquiv aag s s') {rb : Word}
    (hal : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0) (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) :
    NdSim (loadCapTransfer (Z := Unit) rb : SMonad Unit CapTransfer) s s' := by
  have w : ∀ k, k ∈ [125, 126, 127] →
      loadWordAt s.machineState.underlyingMemory (bufAddr rb k) = loadWordAt s'.machineState.underlyingMemory (bufAddr rb k) :=
    fun k hk => loadWordAt_congr (fun i hi => mem_eq_of_obs hI (capTransfer_readable hnw hrd hk hi))
  unfold NdSim NdDet
  rw [loadCapTransfer_eqA hal (σ := s), loadCapTransfer_eqA hal (σ := s'), w 125 (by simp), w 126 (by simp), w 127 (by simp)]
  simp

theorem unifyFailure_ok_mem {F α : Type} {m : NonDetE (State Unit) F α} {τ τ' : State Unit} {a : α}
    (hu : (Except.ok a, τ') ∈ ((unifyFailure m : NonDetE (State Unit) Unit α) τ).1) : (Except.ok a, τ') ∈ (m τ).1 := by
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

theorem getReceiveSlots_sim (aag : PASA L) (l : L) {s s' : State Unit} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') {thread rb : ObjRef} (hown : aag.objAbs thread = aag.subject)
    (hal : rb.toNat % 2 ^ msgAlignBits = 0) (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) :
    NdSim (getReceiveSlots thread (some rb) : SMonad Unit (List CslotPtr)) s s' := by
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hal' : rb.toNat % 8 = 0 := by rw [h2] at hal; omega
  have hal8 : ∀ k, k < 128 → (bufAddr rb k).toNat % 8 = 0 := fun k hk =>
    bufAddr_align (by simpa [bufAddr] using hal') k hk
  unfold getReceiveSlots
  refine NdSim.bind (loadCapTransfer_sim aag hI hal8 hnw hrd) (fun ct _ => ?_)
  unfold emptyOnFailure
  refine NdSim.catch ?_ (fun _ _ => NdSim.pure _ s s')
  refine NdSimE.bind (NdSimE.handleE (lookupCap_sim aag l hp hI hA hown _) (fun _ _ => NdSimE.throwError _ s s')) (fun cnode hcn => ?_)
  have hc : ∀ o r g, cnode = .cnodeCap o r g → aag.objAbs o = aag.subject := by
    intro o r g hcg
    have hm : (Except.ok cnode, s) ∈ ((lookupCap thread ct.ctReceiveRoot : LFMonad Unit Cap) s).1 := unifyFailure_ok_mem hcn
    exact lookupCap_cnode_owned hp hown hm o r g hcg
  refine NdSimE.bind (NdSimE.handleE (lookupSlotForCnodeOp_sim aag l hp hI hA false hc _ _) (fun _ _ => NdSimE.throwError _ s s'))
    (fun slot hsl => ?_)
  have hm : (Except.ok slot, s) ∈ ((lookupSlotForCnodeOp false cnode ct.ctReceiveIndex (unat ct.ctReceiveDepth) : SEMonad Unit CslotPtr) s).1 :=
    unifyFailure_ok_mem hsl
  have hown' := (lookupSlotForCnodeOp_owned' hp hc hm).2
  have hk : s.kheap slot.1 = s'.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl (canRead_of_owned hown'))
  exact NdSimE.bind (NdSimE.liftE (NdSim.ofGetCap slot hk)) (fun cap _ =>
    NdSimE.bind (NdSimE.whenE (fun _ => NdSimE.throwError _ s s')) (fun _ _ => NdSimE.returnOk _ s s'))

/-- **`getReceiveSlots` has a single value whenever it does not fail** (for a receiver of the subject's label and a readable receive buffer):
`NdSim` at a state and itself. -/
theorem getReceiveSlots_one (aag : PASA L) (l : L) {σ : State Unit} (hp : PasRefined aag σ) {thread rb : ObjRef}
    (hown : aag.objAbs thread = aag.subject) (hal : rb.toNat % 2 ^ msgAlignBits = 0)
    (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64) (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a)
    (hnf : ¬ (getReceiveSlots (Z := Unit) thread (some rb) σ).2) :
    ∃ sl, getReceiveSlots (Z := Unit) thread (some rb) σ = ({(sl, σ)}, False) := by
  obtain ⟨-, hM, -, hD, -⟩ := getReceiveSlots_sim aag l hp (ReadsEquiv.refl aag σ) (AffectsEquiv.refl aag l σ) hown hal hnw hrd
  obtain ⟨x, hx⟩ := hD.2 hnf
  have hx2 : x.2 = σ := (hM x hx).1
  have hx' : x = (x.1, σ) := Prod.ext rfl hx2
  refine ⟨x.1, Prod.ext ?_ ?_⟩
  · ext y
    constructor
    · intro hy
      have := hD.1 hy hx
      rw [this, hx']; rfl
    · intro hy
      have : y = (x.1, σ) := hy
      rw [this, ← hx']; exact hx
  · exact propext ⟨fun h => absurd h hnf, False.elim⟩

end

end Fl4ProofsA64.P4
