import Fl4ProofsA64.P1.S1aActFault
import Fl4ProofsA64.P1.S1aActIpcS3

/-!
P1 (aarch64, A64-P1 Wave-28 slot 5): **the fault IPC and `handle_fault` keep `SchedAct` with no `[S]` premise.**

The donation hook `hDonS` of `faults.send_fault_ipc.schedAct` / `faults.handle_fault.schedAct` (S1aActFault) is discharged by Slot 3's `SAK.donate`
(S1aActIpcS3) at the state after `set_fault`:

* `faults.donHook`: the hook, for any `can_donate`.
* **`faults.send_fault_ipc.schedAct'`**, **`faults.handle_fault.schedAct'`**: the theorems of S1aActFault without `hDonS`.

No premise; new file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {P3Ok : S → Prop}

/-- **The donation hook of the fault IPC** (module docstring). -/
theorem faults.donHook {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64} (s : S) (a : A) (t : obj.Tcb)
    (f : error.Fault) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : UserOK st T Cs Ω H U s) (hc : CanBlock st T Ac s t)
    (can_donate : Bool) (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) :
    can_donate = true → ∀ (s1 : S) (e : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      faults.set_fault st s t f = ok s1 → H e = some .ep → DonHook (st := st) (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg)
        (Rp := Rp) (Scs := Scs) (Nt := Nt) (Ac := Ac) (Z := Z) ar s1 a t e Q R := by
  intro hcd s1 e Q R eq1 hH s3 i r hP3 hdT hdt hdi he hP
  have hT := h.1.choose_spec.choose_spec.tcbs
  obtain ⟨⟨-, hU1, hc1⟩, sc1⟩ := spec_at (WP.spec_and (faults.set_fault.blk s t f h hc.mem hU hc)
    (faults.set_fault.sc s t f hT hc.mem)) eq1
  exact SAK.donate hA s1 a can_donate t (L.epQ s1 e).head Q R hc1 (fun e' => by rw [sc1]; exact hdon e') hdi hdt hdT i s3 r hP3
    hcd he hP

/-- **The fault IPC keeps `SchedAct`** (`faults.send_fault_ipc.schedAct` with `hDonS` discharged). -/
theorem faults.send_fault_ipc.schedAct' {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (t : obj.Tcb)
    (handler : capability.Cap) (can_donate : Bool) (f : error.Fault)
    (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : UserOK st T Cs Ω H U s)
    (hc : CanBlock st T Ac s t) (hct : CapTyped H Rp Nt handler) (hRV : RunVcpuInv st T s)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    faults.send_fault_ipc st ar s a t handler can_donate f ⦃ r => SchedAct st r.2.1 ∧ (r.1 = false → r.2.1 = s) ⦄ :=
  faults.send_fault_ipc.schedAct hA hxf s a t handler can_donate f hG h hU hc hct hRV hdon hs hcur
    (faults.donHook hA s a t f h hU hc can_donate hdon)

/-- **`handle_fault` keeps `SchedAct`** (`faults.handle_fault.schedAct` with `hDonS` discharged). -/
theorem faults.handle_fault.schedAct' {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (t : obj.Tcb)
    (f : error.Fault) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hU : UserOK st T Cs Ω H U s) (hc : CanBlock st T Ac s t)
    (hcap : obj.Tcb.slot t layout.tcb.SLOT_FAULT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (hRV : RunVcpuInv st T s) (hs : SchedAct st s) (hcur : L.actionW s = 0#u64 → L.curW s = t) :
    faults.handle_fault st ar s a t f ⦃ r => SchedAct st r.1 ⦄ :=
  faults.handle_fault.schedAct hA hxf s a t f hG h hU hc hcap hRV hs hcur
    (fun hd => faults.donHook hA s a t f h hU hc true (fun _ => hd) rfl)

end

end Fl4ProofsA64.P1
