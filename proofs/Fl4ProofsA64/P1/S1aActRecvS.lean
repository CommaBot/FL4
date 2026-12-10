import Fl4ProofsA64.P1.S1aActRecvEnt
import Fl4ProofsA64.P1.S1aActIpcR3
import Fl4ProofsA64.P1.S1aActFault

/-!
P1 (aarch64, A64-P1 Wave-28 slot 4, Phase 2 glue): the two **[S]** premises of `syscall.handle_recv.schedAct` / `recv.entA` (`RecvS`)
from Slot 3's and Slot 5's leaves.

* **`syscall.cap_fault_recv.schedAct`**: `cap_fault_recv` keeps `SchedAct`, from Slot 5's `faults.handle_fault.schedAct`
  (the fault is the current thread's; `hcur` is `rfl`). Its own named premise **[S] `hDonS`** is passed through.
* **`RecvS.rfs`**: the `receive_from_sender` component of `RecvS`, from Slot 3's `endpoint.receive_from_sender.schedAct'` (no `[S]`):
  `hRV`, `hvm` at the `RecvPre` states by `RecvPre.rvi` / `RecvPre.stt`, `UserOK` by `UserOK.ksb`, the transfer guard by `RecvG`.

No new premise kind: the per-run facts (`XferOK`, `RecvG`, `UserOK`, `XG`, the cap-typedness, [J] `RunVcpuInv`) are those of
`handle_recv.bxiA` / `handle_fault.schedAct`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {P3Ok : S → Prop}

/-- **`cap_fault_recv` keeps `SchedAct`** (Slot 5's `handle_fault.schedAct` for the current thread). -/
theorem syscall.cap_fault_recv.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64}
    (hxf : XferOKA st ar T Cs Ω H Sg Rp Scs Nt Z U (XG st T Cs Ω H Sg Scs Z P3Ok)) (s : S) (a : A) (cptr : U64)
    (lf : error.LookupFault) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hU : UserOK st T Cs Ω H U s) (hc : CanBlock st T Ac s (L.curW s))
    (hcap : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_FAULT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (hRV : RunVcpuInv st T s) (hs : SchedAct st s)
    (hDonS : L.mem s (scA (L.curW s)) ≠ 0#u64 → ∀ (s1 : S) (e : U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      faults.set_fault st s (L.curW s) (error.Fault.Cap cptr true lf) = ok s1 → H e = some .ep →
      DonHook (st := st) (T := T) (Cs := Cs) (Ω := Ω) (H := H) (Sg := Sg) (Rp := Rp) (Scs := Scs) (Nt := Nt) (Ac := Ac)
        (Z := Z) ar s1 a (L.curW s) e Q R) :
    syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => SchedAct st s' ⦄ := by
  unfold syscall.cap_fault_recv
  step with sched.cur_thread.spec as ⟨t1, e1⟩
  have e1' : t1 = L.curW s := e1
  subst e1'
  exact WP.spec_mono (faults.handle_fault.schedAct hA hxf s a _ (error.Fault.Cap cptr true lf) hG h hU hc hcap hRV hs
    (fun _ => rfl) hDonS) fun r hr => by
      obtain ⟨s', a'⟩ := r
      simpa using hr

/-- **The `receive_from_sender` component of `RecvS`** from Slot 3's `receive_from_sender.schedAct'`. -/
theorem RecvS.rfs {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {U : Set U64} {G : S → Prop}
    (hxf : XferOK st ar T Cs Ω H Sg Rp Scs Nt Z U G) (s : S) (a : A) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hG : RecvG st ar H Rp G s a) (h : SchedQueuesInv st T Cs Ω H s Q R) (hB : BoundInv st T Ac s)
    (hX : XInv st T Cs Ω Sg Rp Scs Nt Z s) (hS : SCsOK st T Ω Sg Scs Z Ac s) (hSg : SgOK st Ω Sg s)
    (hU : UserOK st T Cs Ω H U s) (hc : CanBlock st T Ac s (L.curW s)) (hRV : RunVcpuInv st T s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) :
    ∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ Rp) → H e = some .ep →
      ∀ (s2 : S) (a2 : A) (r : U64), BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s2 → CanBlock st T Ac s2 (L.curW s) →
      (r ≠ 0#u64 → r ∈ Rp ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = L.curW s)) →
      L.ksb s2 = L.ksb s → ¬ BlockedR (L.mem s2 (stA (L.idleW s2))) →
      L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a (L.curW s) rc s2 → SchedAct st s2 →
      endpoint.receive_from_sender st ar s2 a2 (L.curW s) e r ⦃ s' _ => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
        SchedAct st s' ⦄ := by
  intro rc e hrc hH s2 a2 r hok hc2 hr kb ib h0 h2 hp hs2
  obtain ⟨⟨Q2, R2, h2'⟩, hB2, hX2, hS2, hSg2⟩ := hok
  exact endpoint.receive_from_sender.schedAct' hA hxf s2 a2 (L.curW s) e r Q2 R2
    (fun s1 hH' hst hd => hG rc e s2 s1 hrc hp hH' hst hd) h2' hB2 hX2 hS2 hSg2 (hU.ksb kb) hc2 hH ⟨h0, h2⟩ hr
    (RecvPre.rvi Q R h hB hX hS hSg hc hrc hRV hp) (by rw [RecvPre.stt Q R h hB hX hS hSg hc hrc hp]; exact hvm) hs2

end

end Fl4ProofsA64.P1
