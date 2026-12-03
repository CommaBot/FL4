/-
P3 (aarch64, delete hooks W3, contract §45 step 2, executor 18): **`BufCover` across a finaliser step that rewrites
TCBs**. `BufCover.frameK` is the sibling of `BufCover.stepA` (`P3/DelBufKeepA`) for a step whose spec side is not
slot-only (`cancel_all_signals` changes thread states): it asks the buffer address words and buffer slot caps of the
tracked TCBs to be kept, and the spec TCBs to keep their IPC buffer fields (`NtfnTcbKeepA.buf` for the restart
steps; the bound-notification unlink also does).
No named premise; new module.
-/
import Fl4ProofsA64.P3.DelBufKeepA
import Fl4ProofsA64.P3.SigTcbKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {s r : S} {σ σ' : Fl4SpecA64.State Unit}

/-- `BufCover` across a step keeping the buffer words and slot caps, with the spec's buffer fields kept. -/
theorem BufCover.frameK (h : BufCover st T Bf s σ)
    (ib : ∀ t ∈ T, L.mem r (ibWordA t) = L.mem s (ibWordA t))
    (k : ∀ t ∈ T, capA st r (sbWordA t) = capA st s (sbWordA t))
    (hs : ∀ t ∈ T, ∃ x, σ.kheap (specPtr t) = some (.tcb x))
    (K : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
      y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer) : BufCover st T Bf r σ' := by
  intro t ht x' b sb w hx' hb hl
  obtain ⟨x, hx⟩ := hs t ht
  obtain ⟨y, hy, hf, hbuf⟩ := K _ _ hx
  rw [hx'] at hy; cases hy
  have hb0 : ipcBufOfA b x = some sb := by
    rw [← hb]; unfold ipcBufOfA; rw [hf, hbuf]
  have hlk : msg.lookup_ipc_buffer st r b t = msg.lookup_ipc_buffer st s b t := by
    have hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
    unfold msg.lookup_ipc_buffer
    rw [ipc_buffer_word, ipc_buffer_word, ib t ht, hsl]
    simp only [bind_ok]
    rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, Fl4ProofsA64.P1.W7.R.ST.capA_eq, k t ht]
  rw [hlk] at hl
  exact h t ht x b sb w hx hb0 hl

end

/-- The restart steps' keep gives `BufCover.frameK`'s spec premise. -/
theorem NtfnTcbKeepA.buf {σ σ' : Fl4SpecA64.State Unit} (K : NtfnTcbKeepA σ σ') :
    ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧
      y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer := fun p x h => by
  obtain ⟨y, hy, -, -, -, -, hf, hb, -⟩ := K.tcb p x h
  exact ⟨y, hy, hf, hb⟩

end Fl4ProofsA64.P3
