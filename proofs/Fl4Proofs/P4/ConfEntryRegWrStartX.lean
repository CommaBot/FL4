/-
P4 (DESIGN.md §9), x86_64 confidentiality **single-register-write kit, the `.start` invariants** (`ConfEntryRegWrStartX`, over `ConfEntryRegWrSpecX`).

`rwSt σ t x r v` is `σ` with thread `t`'s TCB `x` having user register `r` set to `v` (the one outcome of `rwStep t r v`, `rwStep_eq`). `rw_start`: the seven spec facts that
`JReachU`'s `.start` asks (`SInvX`, `SInvIP`, `UtPgR`, `GpmOutV`, `IdleVtS`, `DevRangeS`, `IrqCarry`) are kept by the write, for any thread, register and value. Two writes compose by two uses.
Named premises: none. No [J]/[P]/[W]/[S].
-/
import Fl4Proofs.P4.ConfEntryRegWrSpecX
import Fl4Proofs.P4.ConfEntryWitPX

open Classical

namespace Fl4Proofs.P4

open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvR.B8w

noncomputable section

/-- **`σ` after the register write**. -/
def rwSt (σ : State Unit) (t : ObjRef) (x : Tcb) (r : Register) (v : Word) : State Unit :=
  Notif.updK σ t (.tcb (Notif.setReg x r v))

theorem rwStep_eq {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (r : Register) (v : Word) :
    rwStep t r v σ = ({((), rwSt σ t x r v)}, False) :=
  Notif.asUser_setRegister_eq r v hk

theorem rwSt_mem {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (r : Register) (v : Word) :
    ((), rwSt σ t x r v) ∈ (rwStep t r v σ).1 := by
  rw [rwStep_eq hk]; exact Set.mem_singleton _

theorem rwSt_kheap (σ : State Unit) (t : ObjRef) (x : Tcb) (r : Register) (v : Word) :
    (rwSt σ t x r v).kheap = Function.update σ.kheap t (some (.tcb (Notif.setReg x r v))) := rfl

theorem rwSt_capAt {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (r : Register) (v : Word) :
    ∀ sl, SInvU.capAt (rwSt σ t x r v) sl = SInvU.capAt σ sl :=
  SInvR.G5.capAt_updTcb (x' := Notif.setReg x r v) hk rfl (rwSt_kheap σ t x r v)

theorem rwSt_capOpt {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (r : Register) (v : Word)
    (p : ObjRef) (cref : CapRef) : capOpt ((rwSt σ t x r v).kheap p) cref = capOpt (σ.kheap p) cref := by
  have e := rwSt_capAt hk r v (p, cref)
  rw [SInvUZ.capAt_capOpt, SInvUZ.capAt_capOpt] at e; exact e

theorem rwSt_kheap_ne {σ : State Unit} {t : ObjRef} {x : Tcb} (r : Register) (v : Word) (o : ObjRef) (ko : KernelObject)
    (h : (rwSt σ t x r v).kheap o = some ko) (hn : ∀ y, ko ≠ .tcb y) : σ.kheap o = some ko := by
  rw [rwSt_kheap] at h
  by_cases e : o = t
  · rw [e, Function.update_self] at h; exact absurd (Option.some.inj h).symm (hn _)
  · rwa [Function.update_of_ne e] at h

theorem rwSt_view {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (r : Register) (v : Word) :
    SInvU.uV (rwSt σ t x r v) = SInvU.uV σ :=
  SInvU.uk_asUser t (setRegister r v) σ rfl _ (rwSt_mem hk r v)

theorem rw_start {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (r : Register) (v : Word)
    (hX : SInvR.G4.SInvX σ) (hIP : SInvR.G5.SInvIP σ) (hU : SInvUZ.UtPgR σ) (hG : SInvGp.GpmOutV σ) (hV : SInvIV.IdleVtS σ)
    (hD : SInvDV.DevRangeS σ) (hC : SInvIB.IrqCarry σ) :
    SInvR.G4.SInvX (rwSt σ t x r v) ∧ SInvR.G5.SInvIP (rwSt σ t x r v) ∧ SInvUZ.UtPgR (rwSt σ t x r v) ∧
      SInvGp.GpmOutV (rwSt σ t x r v) ∧ SInvIV.IdleVtS (rwSt σ t x r v) ∧ SInvDV.DevRangeS (rwSt σ t x r v) ∧
      SInvIB.IrqCarry (rwSt σ t x r v) := by
  have hm := rwSt_mem hk r v
  have hcap := rwSt_capAt hk r v
  have hco := rwSt_capOpt hk r v
  have hview := rwSt_view hk r v
  refine ⟨sinvWR_rw t r v hX _ hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      { ioP := fun sl f l o h => hIP.ioP sl f l o (by rw [← hcap]; exact h)
        ioN := fun sl sl' f l o f' l' o' h h' hv =>
          hIP.ioN sl sl' f l o f' l' o' (by rw [← hcap]; exact h) (by rw [← hcap]; exact h') hv
        utZ := fun sl p sz fi h => hIP.utZ sl p sz fi (by rw [← hcap]; exact h) }
  · exact fun p cref b n f hc o sz hk' => hU p cref b n f (by rw [← hco]; exact hc) o sz
      (rwSt_kheap_ne r v o _ hk' (fun y h => by cases h))
  · unfold SInvGp.GpmOutV; rw [hview]; exact hG
  · unfold SInvIV.IdleVtS; rw [hview]; exact hV
  · exact SInvDV.zd_iff.1 (SInvDV.ik_zd (fun _ => SInvV.hv_asUser t (setRegister r v)) (fun _ => SInvDV.ob_asUser t (setRegister r v))
      _ (SInvDV.zd_iff.2 hD) _ hm)
  · rcases hC with hb | ⟨hs, hl⟩
    · exact Or.inl hb
    · exact Or.inr ⟨hs, fun p cref irq hc => hl p cref irq (by rw [← hco]; exact hc)⟩

end

end Fl4Proofs.P4
