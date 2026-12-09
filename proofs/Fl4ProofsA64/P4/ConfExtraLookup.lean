/-
P4 (DESIGN.md §9), confidentiality **C3a, the extra-cap lookup** (l4v `lookup_extra_caps_reads_respects`).

`lookupExtraCaps thread buffer mi` reads the cptrs of the message's extra caps from the **sender's IPC buffer** (words `122 ..`) and looks each
up in the sender's CSpace. For a sender `thread` of the subject's label whose buffer is aligned, not wrapping and readable it behaves
identically (`NdSimE`) in two related states: `NdSim.mapM`, `NdSimE.mapME` (the loops), `loadWordOffs_sim` (a readable aligned word),
`getExtraCptrs_sim`, `lookupCapAndSlot_sim` under `capFaultOnFailure`.

The extra-cap lookup needs the sender to be the subject's **own** thread (the CSpace lookups need an owned root, as l4v's
`lookup_extra_caps_rev` needs `is_subject`), not only readable: an extra-cap transfer from a merely readable sender is not covered.

`hmi` (at most 3 extra caps) bounds the buffer word indices below 128; it comes from `miExtraCaps_le`. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvGenLemmas
import Fl4ProofsA64.P4.ConfTransferBuf
import Fl4ProofsA64.P3.FrontEndExtraA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

section
variable {S α β ε : Type}

theorem NdSim.mapM {f : α → NonDet S β} {s s' : S} :
    ∀ (l : List α), (∀ a ∈ l, NdSim (f a) s s') → NdSim (NonDet.mapM f l) s s'
  | [], _ => NdSim.pure _ s s'
  | a :: rest, h => by
    unfold NonDet.mapM
    exact NdSim.bind (h a (by simp)) (fun b _ =>
      NdSim.bind (NdSim.mapM rest (fun x hx => h x (by simp [hx]))) (fun bs _ => NdSim.pure _ s s'))

theorem NdSim.liftM {m : NonDet S α} {s s' : S} (g : α → β) (hm : NdSim m s s') : NdSim (NonDet.liftM g m) s s' :=
  NdSim.bind hm (fun a _ => NdSim.pure _ s s')

theorem NdSimE.mapME {f : α → NonDetE S ε β} {s s' : S} :
    ∀ (l : List α), (∀ a ∈ l, NdSimE (f a) s s') → NdSimE (NonDetE.mapME f l) s s'
  | [], _ => NdSimE.returnOk _ s s'
  | a :: rest, h => by
    unfold NonDetE.mapME
    exact NdSimE.bind (h a (by simp)) (fun b _ =>
      NdSimE.bind (NdSimE.mapME rest (fun x hx => h x (by simp [hx]))) (fun bs _ => NdSimE.returnOk _ s s'))

end

variable {Z : Type} [StateExt Z] [ExtView Z]

variable {L : Type}

theorem miExtraCaps_le (w : Data) : unat (dataToMessageInfo w).miExtraCaps ≤ 3 := by
  show BitVec.toNat (dataToMessageInfo w).miExtraCaps ≤ 3
  unfold dataToMessageInfo
  dsimp only
  have hm : (mask 2 : Data).toNat = 3 := by decide
  rw [BitVec.toNat_and, hm]
  exact Nat.and_le_right

/-- A readable aligned buffer word loads identically in two related states. -/
theorem loadWordOffs_sim (aag : PASA L) {s s' : State Z} (hI : ReadsEquiv aag s s') (p : ObjRef) (x : Nat)
    (hal : (bufAddr p x).toNat % 8 = 0) (hrd : ∀ i ∈ intUpto 0 7, aag.canRead (bufAddr p x + (7 - BitVec.ofInt 64 i))) :
    NdSim (loadWordOffs (Z := Z) p x : SMonad Z Word) s s' := by
  have e : loadWordAt s.machineState.underlyingMemory (bufAddr p x) = loadWordAt s'.machineState.underlyingMemory (bufAddr p x) :=
    loadWordAt_congr (fun i hi => mem_eq_of_obs hI (hrd i hi))
  have hp := NdSim.pure (S := State Z) (loadWordAt s.machineState.underlyingMemory (bufAddr p x)) s s'
  unfold NdSim NdDet at hp ⊢
  rw [loadWordOffs_eqAD s p x hal, loadWordOffs_eqAD s' p x hal]
  have e' : loadWordAtA s'.machineState.underlyingMemory (bufAddrA p x) = loadWordAtA s.machineState.underlyingMemory (bufAddrA p x) :=
    e.symm
  rw [e']
  simpa [NonDet.pure] using hp

theorem getExtraCptrs_sim (aag : PASA L) {s s' : State Z} (hI : ReadsEquiv aag s s') {buffer : Option ObjRef} (mi : MessageInfo)
    (hmi : unat mi.miExtraCaps ≤ 3)
    (hsb : ∀ b, buffer = some b → b.toNat % 2 ^ msgAlignBits = 0 ∧ b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a) :
    NdSim (getExtraCptrs buffer mi : SMonad Z (List CapRef)) s s' := by
  cases buffer with
  | none => exact NdSim.pure _ s s'
  | some b =>
    obtain ⟨hal, hnw, hrd⟩ := hsb b rfl
    have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
    have hal' : b.toNat % 8 = 0 := by rw [h2] at hal; omega
    unfold getExtraCptrs
    refine NdSim.liftM _ (NdSim.mapM _ (fun x hx => ?_))
    rw [List.mem_range'_1] at hx
    have hx128 : x < 128 := by
      have : bufferCptrIndex = 122 := rfl
      omega
    exact loadWordOffs_sim aag hI b x (bufAddr_align (by simpa [bufAddr] using hal') x hx128)
      (fun i hi => bufWord_readable hnw hrd hx128 hi)

/-- **`lookupExtraCaps` for a sender of the subject's label** whose IPC buffer is readable. -/
theorem lookupExtraCaps_sim (aag : PASA L) (l : L) {s s' : State Z} (hp : PasRefined aag s) (hI : ReadsEquiv aag s s')
    (hA : AffectsEquiv aag l s s') {thread : ObjRef} (hown : aag.objAbs thread = aag.subject) {buffer : Option ObjRef}
    (mi : MessageInfo) (hmi : unat mi.miExtraCaps ≤ 3)
    (hsb : ∀ b, buffer = some b → b.toNat % 2 ^ msgAlignBits = 0 ∧ b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a) :
    NdSimE (lookupExtraCaps thread buffer mi : FMonad Z (List (Cap × CslotPtr))) s s' := by
  unfold lookupExtraCaps
  refine NdSimE.bind (NdSimE.liftE (getExtraCptrs_sim aag hI mi hmi hsb)) (fun cptrs _ => ?_)
  refine NdSimE.mapME cptrs (fun cptr _ => ?_)
  unfold capFaultOnFailure
  exact NdSimE.handleE (lookupCapAndSlot_sim aag l hp hI hA hown cptr) (fun _ _ => NdSimE.throwError _ s s')

end

end Fl4ProofsA64.P4
