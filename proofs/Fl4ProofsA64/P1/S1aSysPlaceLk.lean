/-
P1 (aarch64, W23 S5): **`SysPlace`'s lookup fields from the two lookup equations** (`src`, `slotw`, `ext`).

`SysPlace` (MdbLive) carries the invoked slot's placement (`src : slot ∈ OS`, `slotw : CapSlotW …`) and the extra-cap slots
(`ext : every nonzero extra slot ∈ OS`) as facts about the lookup results. They follow from the lookups themselves at a
`SlotTy` state whose current thread's CSpace-root slot (`slotIdx cur 0 = cur`) is an `OS` slot:
* **`SysPlace.ofLookups`**: from `cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1)` (MdbIrqH's `lookup_slot.cov`: `r1.slot ∈ OS`
  and `SlotCov`, then MdbPoolM's `SlotCov.slotW`) and `ipc.lookup_extra_caps … = ok (.Ok e)` (MdbLook's `lookup_extra_caps.inOS`, the
  loop invariant included) the `SysPlace` at `(e, r1.slot)`; `heap/os/win/core0/wu` from an older `SysPlace` of the same state.
Named premises (explicit parameters, none new): `SlotTy` (the caller's), `TcbSlotsOS`, `L.curW s ∈ H.tcbs`. No [J]/[W]/[S]. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryChain
import Fl4ProofsA64.P1.MdbPoolM
import Fl4ProofsA64.P1.MdbIrqH
import Fl4ProofsA64.P1.MdbLook

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS : Set U64} {ia ie : Nat}

/-- **The current thread's CSpace-root slot is an `OS` slot.** -/
theorem curW_mem_OS {s : S} (hts : TcbSlotsOS H.tcbs OS) (hcur : L.curW s ∈ H.tcbs) : L.curW s ∈ OS := by
  have h := hts _ hcur 0#u64 (by decide)
  have e : slotIdx (L.curW s) 0#u64 = L.curW s := by
    exact slotIdx0 _
  rwa [e] at h

/-- **`SysPlace` from the two lookups** (module docstring). -/
theorem SysPlace.ofLookups {s : S} {extra0 : Aeneas.Std.Array obj.Slot 3#usize} {slot0 : U64}
    (P0 : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra0 slot0)
    (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s)
    (B : SysL st H Cs OS ia ie s) (hts : TcbSlotsOS H.tcbs OS) (hcur : L.curW s ∈ H.tcbs)
    {cptr buf : U64} {info : msginfo.MessageInfo} {r1} {e : Aeneas.Std.Array obj.Slot 3#usize}
    (hl : cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1))
    (he : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e)) :
    SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot := by
  have ht := curW_mem_OS (s := s) hts hcur
  have h1 := cspace.lookup_slot.cov hT ht cptr
  rw [hl, WP.spec_ok] at h1
  have h2 := ipc.lookup_extra_caps.inOS hT ht buf info
  rw [he, WP.spec_ok] at h2
  obtain ⟨hsl, hcov⟩ := h1 r1 rfl
  exact { heap := P0.heap, os := P0.os, win := P0.win, ty := hT, core0 := P0.core0, ext := h2 e rfl,
          src := hsl, slotw := SlotCov.slotW P0.heap P0.os B hsl hcov, wu := P0.wu }

end Fl4ProofsA64.P1.W7.R.ST
