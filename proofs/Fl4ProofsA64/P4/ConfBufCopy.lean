/-
P4 (DESIGN.md §9), confidentiality **C3a, the message copy through the IPC buffers** (l4v `copy_mrs_reads_respects`, the buffer loop).

`copyBufMemA um sb rb xs` is the user memory after copying the buffer words `xs` from the sender's buffer `sb` to the receiver's `rb`
(the spec's `mapM` of `loadWordOffs`/`storeWordOffs`, as one function: `Fl4ProofsA64.P3.Endp.mapM_copyA`). If two memories agree on a set
`R` of addresses and every byte of every copied sender word is in `R`, the two results agree on `R` (the same words are stored in both
runs): `copyBufMemA_agree`. `bufWord_readable`: the bytes of any of the 128 words of a readable buffer are readable;
`bufIdxA_lt`: the copied words are the buffer's words (`miLength ≤ 120`).

No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfRecvSlots

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- Two byte memories agree on the addresses `R`. -/
def AgreeOn (R : Word → Prop) (m m' : Word → Word8) : Prop := ∀ x, R x → m x = m' x

theorem storeMem_agree {R : Word → Prop} {m m' : Word → Word8} (h : AgreeOn R m m') (p w : Word) :
    AgreeOn R (storeMem m p w) (storeMem m' p w) := by
  unfold storeMem
  generalize intUpto 0 7 = l
  induction l generalizing m m' with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons]
    apply ih
    intro x hx
    simp only [Function.update_apply]
    split_ifs
    · rfl
    · exact h x hx

theorem copyBufMemA_agree {R : Word → Prop} (sb rb : Word) :
    ∀ (xs : List Nat) {m m' : Word → Word8}, AgreeOn R m m' →
      (∀ x ∈ xs, ∀ i ∈ intUpto 0 7, R (bufAddr sb x + (7 - BitVec.ofInt 64 i))) →
      AgreeOn R (copyBufMemA m sb rb xs) (copyBufMemA m' sb rb xs)
  | [], _, _, h, _ => h
  | x :: xs, m, m', h, hs => by
    unfold copyBufMemA
    have e : loadWordAt m' (bufAddr sb x) = loadWordAt m (bufAddr sb x) :=
      (loadWordAt_congr (fun i hi => h _ (hs x (by simp) i hi))).symm
    rw [e]
    exact copyBufMemA_agree sb rb xs (storeMem_agree h _ _) (fun y hy => hs y (by simp [hy]))

/-- Every byte of every word of a readable buffer is readable. -/
theorem bufWord_readable {aag : PASA L} {rb : Word} (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
    (hrd : ∀ a ∈ ptrRange rb msgAlignBits, aag.canRead a) {x : Nat} (hx : x < 128) {i : Int} (hi : i ∈ intUpto 0 7) :
    aag.canRead (bufAddr rb x + (7 - BitVec.ofInt 64 i)) := by
  apply hrd
  have h2 : 2 ^ msgAlignBits = 1024 := by rw [msgAlignBits_eq]; norm_num
  have hx8 : (BitVec.ofNat 64 (x * wordSize)).toNat = x * 8 := by
    simp only [BitVec.toNat_ofNat]
    have hw : wordSize = 8 := rfl
    rw [hw]
    exact Nat.mod_eq_of_lt (by omega)
  have hi7 : (7 - BitVec.ofInt 64 i).toNat ≤ 7 := by
    rw [intUpto_07] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : bufAddr rb x + (7 - BitVec.ofInt 64 i) = rb + (BitVec.ofNat 64 (x * wordSize) + (7 - BitVec.ofInt 64 i)) := by
    unfold bufAddr; rw [BitVec.add_assoc]
  have hc : (BitVec.ofNat 64 (x * wordSize) + (7 - BitVec.ofInt 64 i)).toNat < 1024 := by
    rw [BitVec.toNat_add, hx8, Nat.mod_eq_of_lt (by omega)]
    omega
  have hb : (rb + (BitVec.ofNat 64 (x * wordSize) + (7 - BitVec.ofInt 64 i))).toNat =
      rb.toNat + (BitVec.ofNat 64 (x * wordSize) + (7 - BitVec.ofInt 64 i)).toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e]
  rw [h2] at hnw
  refine ⟨by omega, ?_⟩
  rw [h2]; omega

/-- A message length from the message-info register is at most 120. -/
theorem miLength_le (w : Data) : unat (dataToMessageInfo w).miLength ≤ 120 := by
  unfold dataToMessageInfo
  dsimp only
  split
  · decide
  · rename_i hc
    exact BitVec.le_def.mp (BitVec.not_lt.mp hc)

/-- The words `copy_mrs` copies through the buffers are words of the buffers. -/
theorem bufIdxA_lt {n : LengthType} (hn : unat n ≤ 120) : ∀ x ∈ bufIdxA n, x < 128 := by
  intro x hx
  unfold bufIdxA at hx
  rw [List.mem_range'_1] at hx
  have hl : msg_registers.length = 4 := by decide
  omega

end

end Fl4ProofsA64.P4
