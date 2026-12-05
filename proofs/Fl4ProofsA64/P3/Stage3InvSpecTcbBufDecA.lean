/-
P3 (aarch64, A64-P4 `tcbcfg`, CP3): **the spec's buffer decode of SetIPCBuffer / Configure**, as lemmas on their own
(`decodeSetIpcBuffer` of one address word and one extra cap): address 0 (no cap), and a non-zero 1024-aligned address with
a native non-device Frame source. They are the cut-outs of `tcbSetIpcBufZero_invSpecA` / `tcbSetIpcBuf_invSpecA`'s inline
computations, so that the Configure `InvSpec` (`tcbConfigure_invSpecA`'s hypothesis `hbd`) can use them.

New module; no premise.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcbCfgA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical Fl4ProofsA64.P3.ReplyErr

noncomputable section

theorem bufDecZeroA {σ : State Unit} {t : ObjRef} {sl : CslotPtr} (y : Cap × CslotPtr) :
    (decodeSetIpcBuffer (Z := Unit) [(0#u64 : U64).bv] (.threadCap t) sl [y]).run σ =
      ({(.ok (.threadControlCaps t sl none none none none (some (Fl4SpecA64.dataToVref (0#u64 : U64).bv, none))), σ)},
        False) := by
  unfold decodeSetIpcBuffer
  have hz : Fl4SpecA64.dataToVref (0#u64 : U64).bv = 0 := rfl
  have ha : ¬ ([(0#u64 : U64).bv] : List Data).length = 0 := by simp
  have hx0 : ¬ ([y] : List (Cap × CslotPtr)).length = 0 := by simp
  simp only [ha, hx0, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, List.getElem?_cons_zero]
  dsimp only [Fl4SpecA64.the, Option.getD_some]
  simp only [hz, ↓reduceIte, ndE_pure_bindA]
  rfl


theorem bufDecNzA {σ : State Unit} {t : ObjRef} {sl : CslotPtr} {ptr rights asid va baddr : U64}
    {size : capability.FrameSize} {mp ep : Bool} (y : Cap × CslotPtr)
    (hy : absCapA (.Frame ptr size rights false mp ep asid va) = y.1) (hbn : baddr ≠ 0#u64)
    (hbal : baddr.val % 1024 = 0) :
    (decodeSetIpcBuffer (Z := Unit) [baddr.bv] (.threadCap t) sl [y]).run σ =
      ({(.ok (.threadControlCaps t sl none none none none (some (Fl4SpecA64.dataToVref baddr.bv,
        some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), y.2)))), σ)}, False) := by
  unfold decodeSetIpcBuffer
  have ha : ¬ ([baddr.bv] : List Data).length = 0 := by simp
  have hx0 : ¬ ([y] : List (Cap × CslotPtr)).length = 0 := by simp
  have hz : ¬ Fl4SpecA64.dataToVref baddr.bv = 0 := fun h0 => hbn (UScalar.eq_of_val_eq (by
    have := congrArg BitVec.toNat h0
    simpa [Fl4SpecA64.dataToVref] using this))
  have hder := deriveFrameSpecA σ y.2 ptr rights asid va size mp ep
  rw [hy] at hder
  have hchk : (checkValidIpcBuffer (Z := Unit) (Fl4SpecA64.dataToVref baddr.bv)
      (absCapA (.Frame ptr size rights false false false 0#u64 0#u64))).run σ = ({(.ok (), σ)}, False) := by
    show (checkValidIpcBuffer (Z := Unit) baddr.bv _).run σ = _
    rw [tcbBufferCheck_specA]
    simp [bufAligned_ofModA baddr hbal]
  simp only [ha, hx0, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, List.getElem?_cons_zero]
  dsimp only [Fl4SpecA64.the, Option.getD_some]
  simp only [hz, ↓reduceIte, ndE_pure_bindA]
  simp only [nonDetE_assocBufA]
  rw [run_bind_okA hder, run_bind_okA hchk]
  simp only [ndE_pure_bindA]
  rfl

end

end Fl4ProofsA64.P3
