/-
# P2 (AArch64, A64-P3 gen 8, stage S1b): the lock premise `KernDetA` and its discharge from lock-map reads

The shared home of AArch64's lock premise (any A64 slot that needs "a user-word write keeps the locks" imports this
module). The x86_64 counterpart is `Fl4Proofs/P2/SlJLk.lean` (`KernDetS`, `hlk_of_lkDetS`, `LkReads`,
`kernelDet_of_reads`, `kernelDetS_of_reads`).

* **`KernDetA U Locks s`**, **`KernDetA.wr`**: moved verbatim from `P2/S1bUf.lean` (gen 7; statements byte-identical,
  `S1bUf` imports this module). `KernDetA.mono` (a larger written set).
* **`LkReadsA R Locks`**: `Locks` reads only the words `R` (and the core and the kernel base), at every state (x86_64
  `LkReads`).
* **`kernelDetA_of_reads`**: `LkReadsA R Locks`, `R` aligned and off `U` gives `KernDetA U Locks s` at every `s`
  (x86_64 `kernelDet_of_reads` / `kernelDetS_of_reads`; here unguarded, since vmF's `kd` is asked at every state).
* **`kd_of_reads_Ub`**: vmF's `kd` (`∀ s, KernDetA K.user i.Locks s`, `P2/S1bUf.lean`'s `VmFPremAb.kd`) at a gen-6
  bridge layout (`LayIxb`: `K = layoutA … Ub`) from `LkReadsA R Locks` with `R` aligned and every word of `R` either
  outside P1's object memory `K.heap.omega` (the kernel image's static data: fl4-store's lock `TABLE`) or in the
  kernel-state block `[K.ksb, K.ksb + 788736)` (the per-core nodes). `R ∩ Ub = ∅` is then derived from P1
  (`UbA.ub`: user frames are `omega` words; `UbA.ksOff`: they are off the block).

## Why `LkReadsA` stays a premise
As on x86_64 (`SlJLk`'s module docstring), AArch64's `Locks : S → U64 → Prop` (`E2E.LocalPath.Locks`,
`E2EA.VmFArgA.Locks`) is tied to the execution model only by `E2E.StartAt` [P] (`P.Locks σ = hs`, `hs` the
`Serial` configuration's separate lock component, never model memory); no A64 module defines a concrete lock map
over `L.mem`. So "the lock map reads only aligned kernel words outside `Ub`" is not derivable from the A64 model:
it is the proposed [P] `hR : LkReadsA R i.Locks` (with `hRa`, `hRk` as in `kd_of_reads_Ub`), the A64 form of the
glue fact that fl4-sync's held set lives in kernel memory. `R := ∅` is admissible (a ghost lock set determined by
the core and the kernel base). No existing statement changed (the move is verbatim).

## Gen 9: the approved read-locality [P]
* **`LkKernelReadsA K Locks`** [P] (ruled 2026-11-30): the shared name of the read-locality premise,
  `∃ R, LkReadsA R Locks ∧ (∀ x ∈ R, Aligned x) ∧ ∀ x ∈ R, x ∉ K.heap.omega ∨ InW K.ksb 788736 x`; every A64 slot
  takes it by this name. **`LkKernelReadsA.ghost`**: `R := ∅` for a ghost lock map. **`kd_of_kernelReads_Ub`**:
  vmF's `kd` from it (`P2/S1bUf.lean`'s `VmFPremAc.toB`).
-/
import Fl4ProofsA64.P2.S1bUb
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.S1b
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout InW)

noncomputable section
open Classical

section uf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`Locks` determined at `s` by the core, the kernel base and the aligned words outside `U`** (x86_64
`Fl4Proofs/P2/SlJLk.lean`'s `KernDetS`). -/
def KernDetA (U : Set U64) (Locks : S → U64 → Prop) (s : S) : Prop :=
  ∀ s' : S, L.cpu s' = L.cpu s → L.ksb s' = L.ksb s → (∀ x, Aligned x → x ∉ U → L.mem s' x = L.mem s x) →
    Locks s' = Locks s

/-- **The lock lemma**: a write of an aligned word of `U` keeps the locks (x86_64 `hlk_of_lkDetS`). -/
theorem KernDetA.wr {U : Set U64} {Locks : S → U64 → Prop} {s : S} (h : KernDetA (L := L) U Locks s) {b : U64}
    (hb : b ∈ U) (hba : Aligned b) (v : U64) : Locks (L.wr s b v) = Locks s :=
  h _ (L.cpu_wr _ _ _) (L.ksb_wr _ _ _) (fun x hx hxu => mem_wr_ne' hba hx (fun e => hxu (e ▸ hb)))

/-- Determined by the words outside a larger set is determined by the words outside a smaller one (x86_64
`LkDetS.mono`). -/
theorem KernDetA.mono {U U' : Set U64} {Locks : S → U64 → Prop} {s : S} (hUU : U ⊆ U')
    (h : KernDetA (L := L) U' Locks s) : KernDetA (L := L) U Locks s :=
  fun s' hc hk hm => h s' hc hk (fun x hx hxu => hm x hx (fun h' => hxu (hUU h')))

/-- **`Locks` reads only the words `R`** (and the core and the kernel base), at every state (x86_64 `LkReads`).
As a hypothesis of `kernelDetA_of_reads` / `kd_of_reads_Ub` it is the proposed [P] of the module docstring. -/
def LkReadsA (R : Set U64) (Locks : S → U64 → Prop) : Prop :=
  ∀ s s' : S, L.cpu s' = L.cpu s → L.ksb s' = L.ksb s → (∀ x ∈ R, L.mem s' x = L.mem s x) →
    Locks s' = Locks s

/-- **`KernDetA` from the lock map's reads** (x86_64 `kernelDet_of_reads`): a lock map reading only aligned words
off `U` is determined, at every state, by the core, the kernel base and the aligned words off `U`. -/
theorem kernelDetA_of_reads {U R : Set U64} {Locks : S → U64 → Prop} (hR : LkReadsA (L := L) R Locks)
    (hRa : ∀ x ∈ R, Aligned x) (hRu : ∀ x ∈ R, x ∉ U) : ∀ s, KernDetA (L := L) U Locks s :=
  fun s s' hc hk hm => hR s s' hc hk (fun x hx => hm x (hRa x hx) (hRu x hx))

variable {T Cs Sg Scs : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}

/-- **No word of `R` is a `Ub` word** at a bridge layout, when each lies outside P1's object memory or in the
kernel-state block (`UbA.ub`, `UbA.ksOff`). -/
theorem reads_offUb (hI : LayIxb st K T Cs H Sg Scs Z) {R : Set U64}
    (hRk : ∀ x ∈ R, x ∉ K.heap.omega ∨ InW K.ksb 788736 x) : ∀ x ∈ R, x ∉ K.user := by
  intro x hx hu
  obtain ⟨σ, Cs', OS, U, Ac, Pp, Tb, Vc, Ub, Lv, n, rfl, -, P, W, -⟩ := hI
  rcases hRk x hx with h | ⟨h1, h2⟩
  · exact h (W.ub x hu)
  · have h1' : (L.ksb σ).val ≤ x.val := h1
    have h2' : x.val < (L.ksb σ).val + 788736 := h2
    rcases W.ksOff P hu with e | e <;> omega

/-- **vmF's `kd`** (`VmFPremAb.kd`, `P2/S1bUf.lean`) at a gen-6 bridge layout, from the lock map's reads: `hR` [P]
(proposed, module docstring), `hRa` (aligned), `hRk` (each read word is off P1's object memory or in the
kernel-state block). -/
theorem kd_of_reads_Ub (hI : LayIxb st K T Cs H Sg Scs Z) {R : Set U64} {Locks : S → U64 → Prop}
    (hR : LkReadsA (L := L) R Locks) (hRa : ∀ x ∈ R, Aligned x)
    (hRk : ∀ x ∈ R, x ∉ K.heap.omega ∨ InW K.ksb 788736 x) : ∀ s, KernDetA (L := L) K.user Locks s :=
  kernelDetA_of_reads hR hRa (reads_offUb hI hRk)

variable (K) in
/-- **The lock map reads only kernel words** [P] (architect ruling 2026-11-30 02:19Z, A64-P3 gen 9): `Locks` reads
only (the core, the kernel base and) aligned words `R`, each either outside P1's object memory `K.heap.omega` or in
the kernel-state block `[K.ksb, K.ksb + 788736)`. Why: A64's `Locks` is a ghost tied to the model only by
`E2E.StartAt` [P] (module docstring), so the fact is not derivable; fl4-sync's held set lives in kernel memory —
fl4-store's lock `static TABLE` is kernel-image static data outside `K.heap.omega`, the per-core held records are
node words of the kernel-state block — never in user frames. `R := ∅` witnesses any ghost lock map determined by the
core and the kernel base (`LkKernelReadsA.ghost`). -/
def LkKernelReadsA (Locks : S → U64 → Prop) : Prop :=
  ∃ R : Set U64, LkReadsA (L := L) R Locks ∧ (∀ x ∈ R, Aligned x) ∧
    ∀ x ∈ R, x ∉ K.heap.omega ∨ InW K.ksb 788736 x

/-- A ghost lock map (reading no memory word) satisfies `LkKernelReadsA`, with `R := ∅`. -/
theorem LkKernelReadsA.ghost {Locks : S → U64 → Prop} (h : LkReadsA (L := L) ∅ Locks) :
    LkKernelReadsA (L := L) K Locks := ⟨∅, h, fun _ hx => ((Set.mem_empty_iff_false _).1 hx).elim,
      fun _ hx => ((Set.mem_empty_iff_false _).1 hx).elim⟩

/-- **vmF's `kd`** at a gen-6 bridge layout from `LkKernelReadsA` [P] (`kd_of_reads_Ub` on its witness). -/
theorem kd_of_kernelReads_Ub (hI : LayIxb st K T Cs H Sg Scs Z) {Locks : S → U64 → Prop}
    (h : LkKernelReadsA (L := L) K Locks) : ∀ s, KernDetA (L := L) K.user Locks s :=
  let ⟨_, hR, hRa, hRk⟩ := h
  kd_of_reads_Ub hI hR hRa hRk

end uf

end

end Fl4ProofsA64.P2.S1b
