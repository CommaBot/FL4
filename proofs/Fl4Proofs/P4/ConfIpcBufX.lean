/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1b, I2: IPC buffers** (port of the A64 `ConfBufCopy` and `ConfIpcBufRead`).
Byte memories that agree on a set stay so under the word copy, and the buffer `lookupIpcBuffer` returns is readable: the thread's frame
cap gives `read` on it. The alignment and no-wrap facts about the frame cap are explicit hypotheses (cap validity, not derivable from
`PasRefined`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.AcIpcBuf
import Fl4Proofs.P4.ConfEquivRelX
import Fl4Proofs.P3.EpBufSpec

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Two byte memories agree on the addresses `R`. -/
def xib_AgreeOn (R : Word → Prop) (m m' : Word → Word8) : Prop := ∀ x, R x → m x = m' x

theorem xib_storeMem_agree {R : Word → Prop} {m m' : Word → Word8} (h : xib_AgreeOn R m m') (p w : Word) :
    xib_AgreeOn R (storeMem m p w) (storeMem m' p w) := by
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

theorem xib_loadWordAt_agree {um um' : Word → Word8} {p : Word}
    (h : ∀ i ∈ intUpto 0 7, um (p + (7 - BitVec.ofInt 64 i)) = um' (p + (7 - BitVec.ofInt 64 i))) :
    loadWordAt um p = loadWordAt um' p := by
  unfold loadWordAt
  exact congrArg wordRcat (List.map_congr_left h)

theorem xib_copyBufMem_agree {R : Word → Prop} (sb rb : Word) :
    ∀ (xs : List Nat) {m m' : Word → Word8}, xib_AgreeOn R m m' →
      (∀ x ∈ xs, ∀ i ∈ intUpto 0 7, R (bufAddr sb x + (7 - BitVec.ofInt 64 i))) →
      xib_AgreeOn R (copyBufMem m sb rb xs) (copyBufMem m' sb rb xs)
  | [], _, _, h, _ => h
  | x :: xs, m, m', h, hs => by
    unfold copyBufMem
    have e : loadWordAt m' (bufAddr sb x) = loadWordAt m (bufAddr sb x) :=
      (xib_loadWordAt_agree (fun i hi => h _ (hs x (by simp) i hi))).symm
    rw [e]
    exact xib_copyBufMem_agree sb rb xs (xib_storeMem_agree h _ _) (fun y hy => hs y (by simp [hy]))

/-- Every byte of every word of a readable buffer is readable. -/
theorem xib_bufWord_readable {aag : PASX L} {rb : Word} (hnw : rb.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64)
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
theorem xib_miLength_le (w : Data) : unat (dataToMessageInfo w).miLength ≤ 120 := by
  unfold dataToMessageInfo
  dsimp only
  split
  · decide
  · rename_i hc
    exact BitVec.le_def.mp (BitVec.not_lt.mp hc)

/-- The words `copyMrs` copies through the buffers are words of the buffers. -/
theorem xib_bufIdx_lt {n : LengthType} (hn : unat n ≤ 120) : ∀ x ∈ bufIdx n, x < 128 := by
  intro x hx
  unfold bufIdx at hx
  rw [List.mem_range'_1] at hx
  have hl : msg_registers.length = 4 := by decide
  omega

/-- The buffer `lookupIpcBuffer` returns: the state is unchanged, the buffer does not wrap, it lies in the thread's page frame, and the
thread has `read` on it (either direction). -/
theorem xib_lookup_read {aag : PASX L} (isRecv : Bool) {σ : State DetExt} (hp : PasRefined aag σ) {t : ObjRef}
    {x : Option ObjRef × State DetExt} (h : x ∈ ((lookupIpcBuffer isRecv t : SMonad DetExt (Option ObjRef)) σ).1) {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) (hal : tcb.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ dev p R mt sz md, tcb.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    x.2 = σ ∧ ∀ b, x.1 = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      (∃ dev p R mt sz md, tcb.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) ∧
        b = p + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize sz))) ∧
      ∀ a ∈ ptrRange b msgAlignBits, (aag.objAbs t, .read, aag.objAbs a) ∈ aag.policy := by
  have hx2 : x.2 = σ := (lookupIpcBuffer_ro (Z := DetExt) isRecv t).ro σ x h
  refine ⟨hx2, fun b hb => ?_⟩
  rw [lookupIpcBuffer_eq hk isRecv] at h
  have e : x = (ipcBufOf isRecv tcb, σ) := h
  rw [e] at hb
  have hb' : ipcBufOf isRecv tcb = some b := hb
  have frame : ∃ dev p R mt sz md, tcb.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) ∧
      Rights.allowRead ∈ R ∧ b = p + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize sz)) := by
    unfold ipcBufOf at hb'
    split at hb'
    · rename_i dev p R mt sz md hfr
      split at hb'
      · rename_i hR
        refine ⟨dev, p, R, mt, sz, md, hfr, ?_, (Option.some.inj hb').symm⟩
        rcases hR with h1 | ⟨h1, _⟩
        · exact h1 (by simp [vmReadWrite])
        · exact h1 (by simp [vmReadOnly])
      · cases hb'
    · cases hb'
  obtain ⟨dev, p, R, mt, sz, md, hfr, hr, eb⟩ := frame
  have hno := hnw dev p R mt sz md hfr
  have hoff := ipcOffset_bound tcb.tcbIpcBuffer sz hal
  have hpos : 0 < 2 ^ msgAlignBits := Nat.two_pow_pos _
  have hbn : b.toNat = p.toNat + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize sz)).toNat := by
    rw [eb, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, ⟨dev, p, R, mt, sz, md, hfr, eb⟩, fun a ha => ?_⟩
  have hin : a ∈ ptrRange p (pageBitsForSize sz) := by
    obtain ⟨a1, a2⟩ := ha
    exact ⟨by omega, by omega⟩
  have hcap : capsOfState σ (t, tcbCnodeIndex 2) = some tcb.tcbIpcframe := by
    simp only [capsOfState, hk, capOf]
    exact tcbCnodeMap_ipcframe tcb
  rw [hfr] at hcap
  exact hp.objs t .read a (.caps (t, tcbCnodeIndex 2) _ a .read hcap
    (by simpa [objRefsAc, archObjRefsAc] using hin)
    (by simp [capAuthConferred, archCapAuthConferred, vspaceCapRightsToAuth, hr]))

/-- A readable thread's buffer is readable: the subject reads the thread's label, which reads the buffer's. -/
theorem xib_buf_canRead {aag : PASX L} {t b : ObjRef} (ht : aag.canRead t)
    (h : ∀ a ∈ ptrRange b msgAlignBits, (aag.objAbs t, .read, aag.objAbs a) ∈ aag.policy) :
    ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a := fun a ha => SubjectReads.threadPages ht (h a ha)

/-- The page offset of an aligned buffer address keeps the alignment. -/
theorem xib_ipcBuf_aligned {p ib : Word} {sz : VMPageSize} (hp : p.toNat % 2 ^ msgAlignBits = 0)
    (hib : ib.toNat % 2 ^ msgAlignBits = 0) (hnw : p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    (p + (ib &&& mask (pageBitsForSize sz))).toNat % 2 ^ msgAlignBits = 0 := by
  have hm0 : (mask (pageBitsForSize sz) : Word).toNat = 2 ^ pageBitsForSize sz - 1 := by cases sz <;> decide
  have hk : msgAlignBits ≤ pageBitsForSize sz := by
    rw [msgAlignBits_eq]
    cases sz <;> decide
  have hd : 2 ^ msgAlignBits ∣ 2 ^ pageBitsForSize sz := Nat.pow_dvd_pow 2 hk
  have hm : (ib &&& mask (pageBitsForSize sz)).toNat = ib.toNat % 2 ^ pageBitsForSize sz := by
    rw [BitVec.toNat_and, hm0, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : (ib &&& mask (pageBitsForSize sz)).toNat < 2 ^ pageBitsForSize sz := by
    rw [hm]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsum : (p + (ib &&& mask (pageBitsForSize sz))).toNat = p.toNat + (ib &&& mask (pageBitsForSize sz)).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum, hm]
  have h1 : 2 ^ msgAlignBits ∣ ib.toNat % 2 ^ pageBitsForSize sz := (Nat.dvd_mod_iff hd).mpr (Nat.dvd_of_mod_eq_zero hib)
  exact Nat.mod_eq_zero_of_dvd (dvd_add (Nat.dvd_of_mod_eq_zero hp) h1)

end

end Fl4Proofs.P4
