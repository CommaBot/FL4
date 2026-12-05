/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **a TCB's IPC buffer lies in a user frame, from the record** (the `hu` of
the transfer theorems: `send_ipc_recvA`, `do_ipc_transfer_anyA`, `tcbReadRegisters_callJointA`).

* `andNotMaskA_toNat`, `maskAndA_toNat`: the page masks of the three page sizes, as numbers.
* **`bufAddr_pageA`**: the page of word `k < 128` of a buffer `p + (w &&& mask n)` with `p` aligned to `2^n` and `w`
  aligned to 1024 is `p`.
* **`JStage3A.bufFrameA`**: for a TCB of the record, every word of its IPC buffer (either lookup) is in a user frame.
  Slot 2's FL4 cap is a non-device, non-EPT frame `q` (`StateRelA.tcb`, `CapRelA`); its page is a spec data page
  (`userFr`), `q` is aligned to its size (J7's `S1aCapCol.fo` `FrameOK`: the heap object `H q = .other bits`, and
  `HeapOK.align`), and the buffer is 1024-aligned (`bufAl`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcGlueUA
import Fl4ProofsA64.P3.Stage3SysPlaceA
import Fl4ProofsA64.P3.Stage3SendSpecFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

theorem andNotMaskA_toNat (x : BitVec 64) {k : Nat} (hk : k ∈ [12, 21, 30]) :
    (x &&& ~~~(Fl4SpecA64.mask k : BitVec 64)).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have e : ~~~(Fl4SpecA64.mask k : BitVec 64) = BitVec.allOnes 64 <<< k := by
    simp at hk; rcases hk with rfl | rfl | rfl <;> decide
  rw [e, ← BitVec.shiftLeft_ushiftRight]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]

theorem maskAndA_toNat (x : BitVec 64) {k : Nat} (hk : k ∈ [12, 21, 30]) :
    (x &&& (Fl4SpecA64.mask k : BitVec 64)).toNat = x.toNat % 2 ^ k := by
  have h : (Fl4SpecA64.mask k : BitVec 64).toNat = 2 ^ k - 1 := by
    simp at hk; rcases hk with rfl | rfl | rfl <;> decide
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem pageBitsA_mem (vms : VMPageSize) : pageBitsForSize vms ∈ [12, 21, 30] := by
  cases vms <;> simp [pageBitsForSize, pageBits, ptTranslationBits]

/-- Masking down to a smaller page then to a larger one is masking down to the larger one. -/
theorem andNotMask_chainA (X : BitVec 64) {n pg : Nat} (hn : n ∈ [12, 21, 30]) (hpg : pg ∈ [12, 21, 30])
    (hle : n ≤ pg) : X &&& ~~~(Fl4SpecA64.mask pg : BitVec 64) =
      (X &&& ~~~(Fl4SpecA64.mask n : BitVec 64)) &&& ~~~(Fl4SpecA64.mask pg : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [andNotMaskA_toNat _ hpg, andNotMaskA_toNat _ hpg, andNotMaskA_toNat _ hn]
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ pg = 2 ^ n * t := ⟨2 ^ (pg - n), by rw [← Nat.pow_add]; congr 1; omega⟩
  have hm : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  have key : X.toNat / 2 ^ n * 2 ^ n / 2 ^ pg = X.toNat / 2 ^ pg := by
    rw [ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hm]
  rw [key]

/-- **The page of a buffer word** (module docstring). -/
theorem bufAddr_pageA {q : U64} {n : Nat} (hn : n ∈ [12, 21, 30]) (hq : q.val % 2 ^ n = 0) (w : BitVec 64)
    (hw : w.toNat % 1024 = 0) {k : Nat} (hk : k < 128) :
    bufAddr (specPtr q + (w &&& Fl4SpecA64.mask n)) k &&& ~~~(Fl4SpecA64.mask n : BitVec 64) = specPtr q := by
  have hn39 : n ≤ 39 := by simp at hn; omega
  have hn10 : 10 ≤ n := by simp at hn; omega
  apply BitVec.eq_of_toNat_eq
  rw [andNotMaskA_toNat _ hn]
  unfold bufAddr
  rw [BitVec.toNat_add, BitVec.toNat_add, maskAndA_toNat w hn, BitVec.toNat_ofNat]
  have hA : (specPtr q).toNat % 2 ^ n = 0 := (specPtr_mod q hn39).trans hq
  have hAlt : (specPtr q).toNat < 2 ^ 64 := (specPtr q).isLt
  have hwm : w.toNat % 2 ^ n % 1024 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (show 1024 ∣ 2 ^ n from Nat.pow_dvd_pow 2 hn10)]; exact hw
  have hwl : w.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  obtain ⟨f, hf⟩ : 1024 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn10
  obtain ⟨e, he⟩ : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ : 2 ^ n ∣ (specPtr q).toNat := Nat.dvd_of_mod_eq_zero hA
  have hPpos : 0 < 2 ^ n := by positivity
  have hk8 : k * wordSize < 1024 := by unfold wordSize; omega
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at hAlt he ⊢
  generalize (specPtr q).toNat = A at *
  generalize w.toNat % 2 ^ n = o at *
  generalize 2 ^ n = P at *
  generalize k * wordSize = j at *
  subst hc
  have hce : c < e := Nat.lt_of_mul_lt_mul_left (a := P) (by omega)
  have hle : P * c + P ≤ P * e := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hce
  have hoj : o + j < P := by omega
  rw [Nat.mod_eq_of_lt (show P * c + o < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show j < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show P * c + o + j < 18446744073709551616 by omega), Nat.add_assoc,
    Nat.mul_add_div hPpos, Nat.div_eq_of_lt hoj, Nat.add_zero, Nat.mul_comm]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 1000000 in
/-- **The frame of a record TCB's IPC buffer** (module docstring): a heap object `H q = .other n` aligned to `2^n`, a
spec data page of that size, and the buffer at `specPtr q + (tcbIpcBuffer &&& mask n)`. -/
theorem JStage3A.bufFrameObjA {R7 : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R7) s a σ m)
    {d : U64} (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd)) (b : Bool) {rp : ObjRef}
    (hrp : ipcBufOfA b xd = some rp) :
    ∃ q vms b' pg, H b' = some (.other (pageBitsForSize pg)) ∧ b'.val ≤ q.val ∧
      q.val + 2 ^ pageBitsForSize vms ≤ b'.val + 2 ^ pageBitsForSize pg ∧ q.val % 2 ^ pageBitsForSize vms = 0 ∧
      rp = specPtr q + (xd.tcbIpcBuffer &&& Fl4SpecA64.mask (pageBitsForSize vms)) ∧
      σ.kheap (specPtr b') = some (.archObj (.dataPage false pg)) := by
  have hth : Z.th d = some .tcb := (J.sr.thT d).2 hd
  obtain ⟨x', hk', hs⟩ := J.j.1.st.tcb d hth
  rw [hkd] at hk'
  cases hk'
  obtain ⟨ac, hac, hca⟩ := hs 2 (by decide)
  rw [tcbCnodeMap_twoA] at hac
  cases hac
  have hyOS : slotAddrA (specPtr d) (BitVec.ofNat 64 2) ∈ OS :=
    J.j5.2.1 _ ⟨d, Or.inr ⟨hth, 2, by decide, rfl⟩⟩
  rw [capAtA_eq] at hca
  obtain ⟨-, hab⟩ := hca
  generalize hc : capA st s (slotAddrA (specPtr d) (BitVec.ofNat 64 2)) = c at hab
  cases c with
  | Frame q sz r dev mp ept asid va =>
    replace hab : absCapA (.Frame q sz r dev mp ept asid va) = xd.tcbIpcframe := hab
    cases dev
    · cases ept
      · have erp : rp = specPtr q + (xd.tcbIpcBuffer &&& Fl4SpecA64.mask (pageBitsForSize (frameSizeOfA sz))) := by
          unfold ipcBufOfA at hrp
          rw [← hab] at hrp
          simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte] at hrp
          split_ifs at hrp
          exact (Option.some.inj hrp).symm
        obtain ⟨b', pg, hHb, hk, g1, g2⟩ := J.userFr _ hyOS q sz r mp false asid va hc
        obtain ⟨Pt, Ub, -, -, -, cc, -⟩ := J.j7
        have hfo := cc.fo _ hyOS q sz r mp false asid va hc
        have hal : q.val % 2 ^ pageBitsForSize (frameSizeOfA sz) = 0 := by
          cases sz
          · exact (hfo 12#u64 rfl).al J.sys.ent.heap
          · exact (hfo 21#u64 rfl).al J.sys.ent.heap
          · exact (hfo 30#u64 rfl).al J.sys.ent.heap
        exact ⟨q, frameSizeOfA sz, b', pg, hHb, g1, g2, hal, erp, hk⟩
      · unfold ipcBufOfA at hrp; rw [← hab] at hrp; simp [absCapA, absFrameE] at hrp
    · unfold ipcBufOfA at hrp; rw [← hab] at hrp; cases ept <;> simp [absCapA, absFrameE] at hrp
  | _ =>
    unfold ipcBufOfA at hrp
    rcases CapEqA.eq_or_pt hab with e | ⟨p', a', v', e⟩ <;> rw [e] at hrp <;> simp [absCapA] at hrp

/-- **A record TCB's IPC buffer is in a user frame** (module docstring). -/
theorem JStage3A.bufFrameA {R7 : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R7) s a σ m)
    {d : U64} (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd)) (b : Bool) :
    ∀ rp, ipcBufOfA b xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ := by
  intro rp hrp k hk
  obtain ⟨q, vms, b', pg, hHb, g1, g2, hal, erp, hpg⟩ := J.bufFrameObjA hd hkd b hrp
  refine ⟨pg, ?_⟩
  have hn := pageBitsA_mem vms
  have hpgm := pageBitsA_mem pg
  have h1p : 1 ≤ 2 ^ pageBitsForSize vms := Nat.one_le_two_pow
  have hle : pageBitsForSize vms ≤ pageBitsForSize pg := by
    have h3 : 2 ^ pageBitsForSize vms ≤ 2 ^ pageBitsForSize pg := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
  have hbal : b'.val % 2 ^ pageBitsForSize pg = 0 := by
    have := J.sys.ent.heap.align b' _ hHb; simpa [HKind.bits] using this
  have hpg39 : pageBitsForSize pg ≤ 39 := by simp at hpgm; omega
  have e1 := bufAddr_pageA hn hal xd.tcbIpcBuffer (J.bufAl d hd xd hkd) hk
  rw [erp, andNotMask_chainA _ hn hpgm hle, e1, mask_page_eqA q b' _ hpg39 hbal g1 (by omega)]
  exact hpg

/-- The buffer's word 0 is aligned. -/
theorem JStage3A.bufAlign0A {R7 : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R7) s a σ m)
    {d : U64} (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd)) (b : Bool) :
    ∀ rp, ipcBufOfA b xd = some rp → (bufAddr rp 0).toNat % 8 = 0 := by
  intro rp hrp
  obtain ⟨q, vms, -, -, -, -, -, hal, erp, -⟩ := J.bufFrameObjA hd hkd b hrp
  have hn := pageBitsA_mem vms
  have hn39 : pageBitsForSize vms ≤ 39 := by simp at hn; omega
  have hn10 : 10 ≤ pageBitsForSize vms := by simp at hn; omega
  have hA : (specPtr q).toNat % 2 ^ pageBitsForSize vms = 0 := (specPtr_mod q hn39).trans hal
  have h8 : 8 ∣ 2 ^ pageBitsForSize vms := Nat.pow_dvd_pow 2 (by omega : 3 ≤ pageBitsForSize vms)
  have hw : (xd.tcbIpcBuffer &&& Fl4SpecA64.mask (pageBitsForSize vms)).toNat % 1024 = 0 := by
    rw [maskAndA_toNat _ hn, Nat.mod_mod_of_dvd _ (show 1024 ∣ 2 ^ pageBitsForSize vms from Nat.pow_dvd_pow 2 hn10)]
    exact J.bufAl d hd xd hkd
  have hA8 : (specPtr q).toNat % 8 = 0 := Nat.mod_eq_zero_of_dvd (h8.trans (Nat.dvd_of_mod_eq_zero hA))
  rw [erp]
  unfold bufAddr
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The bytes of a buffer word lie in its frame**, under the FL4 naming. -/
theorem fl4Ptr_bufA {q : U64} {k0 : Nat} (hn : k0 ∈ [12, 21, 30]) (hfit : q.val + 2 ^ k0 ≤ 2 ^ 64) (w : BitVec 64)
    (hw : w.toNat % 1024 = 0) {k : Nat} (hk : k < 128) {y : Word} (hy : y.toNat < 8) :
    q.val ≤ (fl4Ptr (bufAddr (specPtr q + (w &&& Fl4SpecA64.mask k0)) k + y)).val ∧
      (fl4Ptr (bufAddr (specPtr q + (w &&& Fl4SpecA64.mask k0)) k + y)).val < q.val + 2 ^ k0 := by
  have hn10 : 10 ≤ k0 := by simp at hn; omega
  have hm : (w &&& Fl4SpecA64.mask k0).toNat = w.toNat % 2 ^ k0 := maskAndA_toNat w hn
  have hwm : w.toNat % 2 ^ k0 % 1024 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (show 1024 ∣ 2 ^ k0 from Nat.pow_dvd_pow 2 hn10)]; exact hw
  obtain ⟨f, hf⟩ : 1024 ∣ 2 ^ k0 := Nat.pow_dvd_pow 2 hn10
  have hwl : w.toNat % 2 ^ k0 < 2 ^ k0 := Nat.mod_lt _ (by positivity)
  have hk8 : k * wordSize + 8 ≤ 1024 := by unfold wordSize; omega
  have ev : ∀ z : Fl4SpecA64.Word, (fl4Ptr z).val = (z - pptrShiftA).toNat := fun z => by rw [fl4Ptr_def]; rfl
  rw [ev]
  unfold bufAddr
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, specPtr_toNat, hm,
    BitVec.toNat_ofNat, pptrShiftA_toNat]
  have hq : q.val < 2 ^ 64 := q.hBounds
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at hfit hq ⊢
  generalize w.toNat % 2 ^ k0 = o at *
  generalize 2 ^ k0 = P at *
  generalize k * wordSize = j at *
  omega

/-- **(D12) J10 across a step changing user memory only in a record TCB's receive buffer**: the buffer's frame is a
heap object (`bufFrameObjA`), off every free untyped part (`ObjAllocA`). -/
theorem JStage3A.specZero_of_recvBufA {R7 : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R7) s a σ m)
    {d : U64} (hd : d ∈ Z.T) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd)) {σ' : State Unit}
    (hum : ∀ x, ¬ Sched.BufBytesA (ipcBufOfA true xd) x →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x) :
    ∀ x : Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x := by
  intro x hfree
  by_contra hne
  have hB : Sched.BufBytesA (ipcBufOfA true xd) x := Classical.byContradiction fun h => hne (hum x h)
  obtain ⟨rp, hrp, k, hk, y, hy, rfl⟩ := hB
  obtain ⟨q, vms, b', pg, hH, g1, g2, -, erp, -⟩ := J.bufFrameObjA hd hkd true hrp
  obtain ⟨u, hu, qu, b, fi, dd, hc, -, f1, f2⟩ := hfree
  have hO := J.objAlloc b' (2 ^ pageBitsForSize pg) (Or.inr (Or.inr (Or.inr ⟨_, hH, rfl⟩))) u hu qu b fi dd hc
  have hfit0 : b'.val + 2 ^ pageBitsForSize pg ≤ 2 ^ 64 := by
    have := J.sys.ent.heap.fits b' _ hH; simpa [HKind.bits] using this
  have h1p : 1 ≤ 2 ^ pageBitsForSize vms := Nat.one_le_two_pow
  have hfit : q.val + 2 ^ pageBitsForSize vms ≤ 2 ^ 64 := by omega
  rw [erp] at f1 f2
  have hb := fl4Ptr_bufA (pageBitsA_mem vms) hfit xd.tcbIpcBuffer (J.bufAl d hd xd hkd) hk hy
  omega

end

end

end Fl4ProofsA64.P3
