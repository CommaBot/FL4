/-
# P2 (AArch64 vm timer, line P2-A64VT gen 3): **an accepted VM-timer run on the guarded store, every case**

`vtimer_accG` (`P2/VtTw.lean`) proves the quiet case and asks the fire case as `hF`; `vtimer_accG_fnw`
(`P2/VtTf.lean`, generated from x86_64 `AccessLvmTf`) proves the fire case when the due notification wakes nobody
(`NoWake`). On AArch64 every accepted fire wakes nobody (`vt_noWake`, `P2/VtNw.lean`: `ok1` declines a plan with a
waiter or a `WAITING` notification), so:

* **`vtimer_accGF`**: an accepted VM-timer run is the same run on any `GRd` / `GWr` store answering the quiet case's
  words (`IrqRd` / `IrqWr`, `vtimer_accG`) and the fire case's (`FireRd` / `FireWr`, the tree's height / deadline
  writes, `fire_ok`'s reads: `vtimer_accG_fnw`). No `hF`.

No named premises (`hNt`: P1's notifications typed in `H`, as `fire_tail_nw_core`'s).
-/
import Fl4ProofsA64.P2.VtTf
import Fl4ProofsA64.P2.VtNw
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R W : U64 → Prop}
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {A : Type} (ar : machine.Arch A)

/-- **An accepted VM-timer run on the guarded store, quiet or fire** (module docstring). -/
theorem vtimer_accGF {gS : machine.Store S} [PathObl.GRd gS st R] [PathObl.GWr gS st W]
    (hA : P0.ArchTotal ar) {s s' : S} {a a' : A} {irq n : U64} {p : localtimer.TimerIrqPlan}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    (gRd : IrqOk st s → ∀ w, Aligned w → IrqRd st Z s w → R w)
    (gWr : IrqOk st s → ∀ w, Aligned w → IrqWr st Z s w → w ≠ stA (L.curW s) → W w)
    (gRdF : IrqOk st s → (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) →
      ∀ w, Aligned w → FireRd st T Z s w → R w)
    (gWrF : IrqOk st s → (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) ≠ 0#u64 →
      TmHere st s (L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN))) →
      ∀ w, Aligned w → FireWr st T Z s w → w ≠ stA (L.curW s) → W w)
    (hIq : ∀ i, interrupt.state_off irq = ok i → R (core.num.U64.wrapping_add (L.ksb s) i))
    (hD1 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (hD2 : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME))
    (gfire : ∀ (s1 : S), L.ksb s1 = L.ksb s → L.cpu s1 = L.cpu s →
      (∀ b, Aligned b → b ≠ ctA (L := L) s → b ≠ cnA (L := L) s → L.mem s1 b = L.mem s b) → ∀ now : U64,
      localtimer.fire_ok gS s1 (L.cpu s) (L.curW s) p now = localtimer.fire_ok st s1 (L.cpu s) (L.curW s) p now)
    (hwH : ∀ X y v, y ∈ T → FootLtArmed st s (L.cpu s) y →
      (L.mem X (tdA y) ≠ 0#u64 → (L.mem X (thA y)).val >>> 8 = (L.cpu s).val ∧ v.val >>> 8 = (L.cpu s).val) →
      gS.write X (thA y) v = st.write X (thA y) v)
    (hwD : ∀ X y v, y ∈ T → FootLtArmed st s (L.cpu s) y → L.mem X (affA y) = L.cpu s →
      L.mem s (affA y) = L.cpu s →
      (L.mem X (tdA y) ≠ 0#u64 ∨ v ≠ 0#u64 → (L.mem X (thA y)).val >>> 8 = (L.cpu s).val) →
      gS.write X (tdA y) v = st.write X (tdA y) v)
    (hRn : n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (fN : n ≠ 0#u64 → VFar st T Cs Scs Z s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (h : localvm.handle_vm_timer_irq_local st ar s a irq p n = ok (true, s', a')) :
    localvm.handle_vm_timer_irq_local gS ar s a irq p n = ok (true, s', a') := by
  refine vtimer_accG ar hA hI gRd gWr (fun _ => hIq) (fun _ => hD1) (fun _ => hD2) hRn fN (fun hq => ?_) h
  have hNW : NoWake st s := by
    obtain ⟨mx, tip, -, -, -, etip, eb, -, -, -, -, -, -, et⟩ := vtimer_split ar h
    obtain ⟨s1, a1, now, i2, b4, due, x, s3, a3, s4, a4, eu, enow, -, ei2, eb4, edue, hc, -⟩ :=
      vtimerTail_split ar et
    obtain ⟨-, rfl⟩ := hq s1 a1 now i2 b4 due eu enow ei2 eb4 edue
    cases hc with
    | quiet _ hd => exact absurd hd (by decide)
    | fire _ _ hf hw hn => exact vt_noWake ar hA hI hNt etip eb eu hf hw hn
  exact vtimer_accG_fnw ar hA hI hNt gRdF gWrF hIq hD1 hD2 gfire hwH hwD hRn fN hq hNW h

end

end Fl4ProofsA64.P2
