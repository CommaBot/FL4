/-
P4 (DESIGN.md §9), X2 W5, x86: **every TCB's IPC buffer address is `2^msgAlignBits`-aligned** (`IpcBufAlignA`) and what it gives the buffer
writes (`IpcBufAlignA.in_frame`: inside a frame whose range does not wrap, the buffer does not wrap and lies in the frame). The A64
`ofEntry` / `w1_acInvBuf` are the x86 bridge obligation (W8), not here.
-/
import Fl4Proofs.P4.AcInvQA
import Fl4Proofs.P4.AcIpcBuf

namespace Fl4Proofs.P4

open Fl4Spec
open Classical

/-- **[J-x86-bridge] an IPC-buffer frame cap that the lookup can use (`vmReadOnly ⊆ R`) is not a device frame** (x86 `lookupIpcBuffer` does not test `dev`, `authIpcBuffers`
needs a non-device frame). The kernel enforces it at `TCBConfigure` (`checkValidIPCBuffer`); P3's `BufInv` gives it only for caps
with `vmReadOnly ⊆ R`, which is all the lookup uses (W8 derives this form or weakens the consumers' `hnw`). -/
def IpcBufDevA {Z : Type} (σ : State Z) : Prop :=
  ∀ t x dev p R mt sz md, σ.kheap t = some (.tcb x) → x.tcbIpcframe = .archObjectCap (.pageCap dev p R mt sz md) →
    vmReadOnly ⊆ R → dev = false

/-- Every TCB's IPC buffer address is aligned to the buffer's size. -/
def IpcBufAlignA {Z : Type} (σ : State Z) : Prop :=
  ∀ (t : ObjRef) (x : Tcb), σ.kheap t = some (.tcb x) → x.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0

/-- **The IPC buffer lies inside its frame** (and does not wrap). -/
theorem IpcBufAlignA.in_frame {Z : Type} {σ : State Z} (h : IpcBufAlignA σ) {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) {p : ObjRef} {sz : VMPageSize}
    (hnw : p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize sz))).toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ptrRange (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize sz))) msgAlignBits ⊆ ptrRange p (pageBitsForSize sz) := by
  have hoff := ipcOffset_bound x.tcbIpcBuffer sz (h t x hk)
  have hpos : 0 < 2 ^ msgAlignBits := Nat.two_pow_pos _
  have hbn : (p + (x.tcbIpcBuffer &&& mask (pageBitsForSize sz))).toNat =
      p.toNat + (x.tcbIpcBuffer &&& mask (pageBitsForSize sz)).toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨a1, a2⟩ := ha
  exact ⟨by omega, by omega⟩

end Fl4Proofs.P4
