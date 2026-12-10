/-
P4 (DESIGN.md §9), S3a **G14**, AArch64: **`JStage3EntryA ⇒` every TCB's IPC buffer address is
`2^msgAlignBits`-aligned** (`IpcBufAlignA`), with non-vacuity at `w1`, and what it gives the buffer writes.

* `IpcBufAlignA.ofEntry`: from the record field `JStage3A.bufAl` (`UtBufAlA`, over the tracked threads) and
  `FinCovA.tcb` (every spec TCB is tracked). No new premise.
* `IpcBufAlignA.in_frame`: with a frame cap whose range does not wrap (the conclusion of the S2f line's `FrameNoWrapA`),
  the IPC buffer in that frame does not wrap and lies inside it.

No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.AcInvQBridgeA
import Fl4ProofsA64.P4.AcIpcBuf

namespace Fl4ProofsA64.P4

open Fl4SpecA64
open Classical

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

end Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64
open Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`JStage3EntryA ⇒ IpcBufAlignA`**, 0 new premises. -/
theorem IpcBufAlignA.ofEntry
    (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : IpcBufAlignA σ := by
  intro t x hk
  have hT : fl4Ptr t ∈ Z.T := (X.j.1.thT _).1 (X.finCov.tcb t x hk)
  have h := X.bufAl (fl4Ptr t) hT x (by rw [specPtr_fl4Ptr]; exact hk)
  rw [msgAlignBits_eq]
  exact h

end

end

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`IpcBufAlignA` at the `w1` boot state on a one-node platform**. -/
theorem w1_acInvBuf {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    IpcBufAlignA (w1SUA KB IB 1 now mt sl uw) :=
  IpcBufAlignA.ofEntry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr).toJStage3A

end Fl4ProofsA64.P4
