/-
# P1 (aarch64, line P2-A64V gen 8): a write of a user-frame word keeps `BXI` and the VCPU typing `VcTy`

The AArch64 frame lemma the `ARMVCPURun` exit's `huf` needs (x86_64 gets it through P3's `JAtZ.userWrB`): a guest
or a VMM thread writes the words of its user frames, and such a write keeps P1's state invariants.

* **`BXI.userWr`**: `BXI` is kept by a write of a `UsrW` word (a word outside every TCB and node, apart from the
  endpoints and notifications, off `Sg`, the kernel-global block and the SC objects). It is `bufw_xfer`
  (`P1/QueueSignal.lean`: `BlkOK` is kept by writes of user registers and `UsrW` words) for the one-word footprint
  `{b}`, through `BXI.blk` / `BlkOK.bxi`.
* **`VKeep.userWr`**: such a write, of a word that is no VCPU word, keeps every word `VcTy` reads (`VKeep`): the
  VCPU words (not `b`), each thread's `VCPU` / `RUN_VCPU` words and its IPC-buffer slot's two cap words (TCB words,
  `b` lies outside the TCBs, `out_ne_field`), the kernel base.
* **`VcTy.userWr`**: `VcTy` is kept by a write of a word of `Ub` (its words are `UsrW` words, `VcTy.usr`, and no
  VCPU words, `VcOK.ubv`) — `VcTy.keep` along `VKeep.userWr`.
* **`BXI.userWrV`**: both at once, for `b ∈ Ub` (the form the run exit's `huf` takes: `Ub` is the layout's user
  words by the P2 convention `VcLink.user`).

No premise. Only a new file; no existing statement changed.
-/
import Fl4ProofsA64.P1.QueueVcTy
import Fl4ProofsA64.P1.QueueRecv
import Fl4ProofsA64.P1.QueueSignal
import Fl4ProofsA64.P1.QueueCallers
import Fl4ProofsA64.P1.VmRootRd
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-- **A write of a `UsrW` word keeps `BXI`** (module docstring). -/
theorem BXI.userWr {s : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hU : UsrW st T Cs H Sg Scs Z s b) (v : U64) : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac (L.wr s b v) :=
  BlkOK.bxi (bufw_xfer (U := {b}) (BXI.blk h) (fun b' hb' => by rw [hb']; exact hU)
    ((writesIn_wr hU.out.1).mono fun x hx => Or.inr hx)).1

namespace W7
namespace R
namespace ST

/-- **A write of a `UsrW` word that is no VCPU word keeps the words `VcTy` reads** (module docstring). -/
theorem VKeep.userWr {Vc Ub : Set U64} {s : S} {b : U64} (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (hTp : TcbPlaced T) (hU : UsrW st T Cs H Sg Scs Z s b) (hbV : ¬ VcW Vc b) (v : U64) :
    VKeep st T Vc s (L.wr s b v) := by
  have hba : Aligned b := hU.out.1
  have tf : ∀ t ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem (L.wr s b v) (core.num.U64.wrapping_add t K) = L.mem s (core.num.U64.wrapping_add t K) :=
    fun t ht K k1 k2 => L.mem_wr_ne hba (field_aligned (hTp t ht) k1 k2)
      (out_ne_field hU.out ht (hTp t ht) k1).symm
  refine ⟨L.ksb_wr _ _ _, fun x hx => L.mem_wr_ne hba (hTy.w hx).1 (fun e => hbV ?_),
    fun t ht => tf t ht _ (by simp) (by simp), fun t ht => tf t ht 3672#u64 (by simp) (by simp),
    fun t ht => Or.inl ?_⟩
  · rw [UScalar.eq_of_val_eq e]; exact hx
  · have hta := hTp t ht
    have n0 := out_ne_field hU.out ht hta (K := 64#u64) (by simp)
    have n8 := out_ne_field hU.out ht hta (K := 72#u64) (by simp)
    refine cap_wr _ hba ⟨?_, fun e => n0 ?_⟩ ⟨?_, fun e => n8 ?_⟩
    · rw [sbWordA_eq]; exact field_aligned hta (by simp) (by simp)
    · rw [← sbWordA_eq, ← e]
    · rw [sbWordA8_eq]; exact field_aligned hta (by simp) (by simp)
    · rw [← sbWordA8_eq, ← e]

/-- **A write of a word of `Ub` keeps `VcTy`** (module docstring). -/
theorem VcTy.userWr {Vc Ub OS : Set U64} {s : S} {b : U64} (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub s)
    (hF : VcOK T Scs Z OS Vc Ub) (hTp : TcbPlaced T) (hb : b ∈ Ub) (v : U64) :
    VcTy st T Cs Ω H Sg Scs Z Vc Ub (L.wr s b v) :=
  hTy.keep (VKeep.userWr hTy hTp (hTy.usr b hb) (hF.ubv b hb) v)

end ST
end R
end W7

open W7.R.ST in
/-- **A write of a word of `Ub` keeps `BXI` and `VcTy`** (module docstring). -/
theorem BXI.userWrV {Vc Ub OS : Set U64} {s : S} {b : U64} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (hF : VcOK T Scs Z OS Vc Ub) (hb : b ∈ Ub) (v : U64) :
    BXI st T Cs Ω H Sg Rp Scs Nt Z Ac (L.wr s b v) ∧ VcTy st T Cs Ω H Sg Scs Z Vc Ub (L.wr s b v) := by
  exact ⟨BXI.userWr h (hTy.usr b hb) v, VcTy.userWr hTy hF h.1.choose_spec.choose_spec.tcbs hb v⟩

end

end Fl4ProofsA64.P1
