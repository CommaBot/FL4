/-
P4 (DESIGN.md §9), S4e, AArch64: **the finalise arms' loop invariant survives a VSpace-only write** (S2f's `FinK''`, with
`FinK`, `FinK'` and its pieces). The arch arms of `fl4FinaliseCap` write only page tables, ASID pools, FL4's Ext roots and the
ASID table (`NvEq`: every non-VSpace object is the same), so every fact `K` reads (cap-reachable endpoint / notification /
Reply queues, frame caps' no-wrap, blocked ⇒ in queue, SC ↔ notification links) is kept: `FinK''.of_nv`. No premises.
-/
import Fl4ProofsA64.P4.AcVsUnmapOps
import Fl4ProofsA64.P4.AcFinKpp
import Fl4ProofsA64.P4.AcVsShrink

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem NvEq.holder {σ σ' : State Unit} (h : NvEq σ σ') {p : ObjRef} (hh : HolderOkA σ' p) : HolderOkA σ p := by
  rcases hh with ⟨t, ht⟩ | ⟨r, cs, hk, hw⟩
  · exact Or.inl ⟨t, h.obj (by simp [IsVsObj]) ht⟩
  · exact Or.inr ⟨r, cs, h.obj (by simp [IsVsObj]) hk, hw⟩

theorem NvEq.avail {σ σ' : State Unit} (h : NvEq σ σ') {c : Cap} (hv : Avail σ' c) : Avail σ c := by
  obtain ⟨sl, hh, hc⟩ := hv
  exact ⟨sl, h.holder hh, by rw [← h.caps]; exact hc⟩

theorem ObjKeep.of_nv {σ σ' : State Unit} (h : NvRa σ σ') : ObjKeep σ σ' where
  ra := h.2
  ep p y := h.1 p (.endpoint y) (by simp [IsVsObj])
  ntfn p y := h.1 p (.notification y) (by simp [IsVsObj])
  reply p y := h.1 p (.reply y) (by simp [IsVsObj])
  tcb t x hx := ⟨x, (h.1 t (.tcb x) (by simp [IsVsObj])).2 hx, rfl, rfl⟩

theorem CapKeep.of_nv {σ σ' : State Unit} (h : NvEq σ σ') : CapKeep σ σ' := fun _ _ hv => h.avail hv

theorem BR.of_nv {σ σ' : State Unit} (h : NvEq σ σ') : BR σ σ' where
  tcb t x' hx := ⟨x', h.obj (by simp [IsVsObj]) hx, rfl⟩
  ep p y hy := ⟨y, (h p (.endpoint y) (by simp [IsVsObj])).2 hy, rfl⟩
  ntfn p y q hy e := ⟨y, (h p (.notification y) (by simp [IsVsObj])).2 hy, e⟩

theorem BRL.of_nv {σ σ' : State Unit} (h : NvEq σ σ') : BRL σ σ' where
  toBR := BR.of_nv h
  sc p y' k' hy := ⟨y', k', h.obj (by simp [IsVsObj]) hy, rfl⟩
  scF p y k hy := ⟨y, k, (h p (.schedContext y k) (by simp [IsVsObj])).2 hy, rfl⟩
  nt p z' hz := ⟨z', h.obj (by simp [IsVsObj]) hz, rfl⟩
  ntF p z hz := ⟨z, (h p (.notification z) (by simp [IsVsObj])).2 hz, rfl⟩
  scY p y' k' hy := ⟨y', k', h.obj (by simp [IsVsObj]) hy, rfl⟩
  scYF p y k hy := ⟨y, k, (h p (.schedContext y k) (by simp [IsVsObj])).2 hy, rfl⟩
  tcY p x' hx := ⟨x', h.obj (by simp [IsVsObj]) hx, rfl⟩
  tcYF p x hx := ⟨x, (h p (.tcb x) (by simp [IsVsObj])).2 hx, rfl⟩
  cap _ _ hv := h.avail hv

theorem FinK.of_nv {σ σ' : State Unit} (hk : FinK σ) (h : NvRa σ σ') : FinK σ' :=
  hk.keep (ObjKeep.of_nv h) (CapKeep.of_nv h.1)

theorem FinK'.of_nv {σ σ' : State Unit} (hk : FinK' σ) (h : NvRa σ σ') : FinK' σ' :=
  ⟨hk.k.of_nv h, hk.blk.of_BR (BR.of_nv h.1)⟩

theorem FinK''.of_nv {σ σ' : State Unit} (hk : FinK'' σ) (h : NvRa σ σ') : FinK'' σ' :=
  ⟨hk.k'.of_nv h, hk.links.of_BRL (BRL.of_nv h.1)⟩

end

end Fl4ProofsA64.P4
