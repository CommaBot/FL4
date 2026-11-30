/-
# P2 (AArch64 local timer): the timer interrupt local path with the fire case's `hF` / `hFm` discharged

`irq_localPathG3`: `irq_localPathG2` (`P2/TmOnce.lean`: `IsProg`, `NoZero` and `ReadOnce` discharged) with its fire-case
premises `hF` / `hFm` proved, as x86_64's `irq_localPathW` / `irq_localPathP` (`P2/FootTimerIrqLPW`, `LPP`) prove
them: a fire run whose signal wakes nobody by `irq_acc_fire_nw` / `irq_move_fire_nw` (`P2/FootTimerFireOwn.lean`),
a waking one by `irq_acc_fire_wk` / `irq_move_fire_wk` (`P2/FootTimerFireAk.lean`, `P2/FootTimerFireMk.lean`).
`irq_localPathG2` keeps its statement.

Premises: `irq_localPathG2`'s without `hF` / `hFm` (`hA`, `hK`, `hUO`, `hm` [P], `hEU` [J], `hlk` [P], `IrqEnt`'s [J]
parts), plus x86_64 `irq_localPathP`'s

* `hPL` [P] (`PlanLk lk pl`: the plan's notification / endpoint / reply locks are held);
* `hOL` [J] (`ObjLay K H Rp`: endpoints and replies lie in their object regions);
* `hBA` [P] (`BufAt` after `handle_interrupt` on a waking fire run);
* `hSwT` / `hSwTm` [P] (`SwTailP` on the `acc` / `move` guarded stores: `schedule`'s tail when the action is the
  woken thread; x86_64 discharges them by `aw_tail_sw`, `P2/FootTimerFireSy.lean`, not yet ported: AArch64's
  switch block also reads `set_vm_root`'s `VmRootR` words of the thread it switches to),

and one AArch64 premise:

* `hRVa` [P] (P1's [J] `RunVcpuInv` at the state after `handle_interrupt` on a waking fire run: the woken thread
  runs no VCPU, which AArch64's SC donation in `send_signal` needs; the counterpart of `hBA`).
-/
import Fl4ProofsA64.P2.FootTimerIrqLPP
import Fl4ProofsA64.P2.TmOnce
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap
open Classical
open Fl4ProofsA64.P2.PathObl (guard mguard gd StepOK irq_isProg)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {irq : U64} {m : U64 → U64}
variable {A : Type} (ar : machine.Arch A) {pl : localtimer.TimerIrqPlan}
variable {lk : S → U64 → Prop}

/-- **The timer interrupt is a local path, the fire case proved** (module docstring). -/
noncomputable def irq_localPathG3 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K)
    (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay K H Rp)
    (hBA : ∀ s a, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a → ¬ NoWake st s →
      ∃ U : Set U64, ∀ s2 a2 s3 a3, interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) →
        BufAt st T Cs H Sg Scs Z U s3)
    (hRVa : ∀ s a, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → IrqFire st ar s a → ¬ NoWake st s →
      ∀ s2 a2 s3 a3, interrupt.handle_interrupt st ar s2 a2 irq = ok (s3, a3) → RunVcpuInv st T s3)
    (hSwT : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      SwTailP st (guard st (MaxR K st lk s) (MaxW K st lk s)) ar T Cs Ω H Sg Rp Scs Nt Z Ac (MaxR K st lk s) s)
    (hSwTm : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      SwTailP st (gd st (fun _ => True) (StWrOK st K m (L.cpu s) (lk s))) ar T Cs Ω H Sg Rp Scs Nt Z Ac
        (fun _ => True) s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) :=
  irq_localPathG2 ar hA hK hUO hm hEU hlk
    (fun s a s1 a1 hE hf h => if hnw : NoWake st s then
        irq_acc_fire_nw ar hA hK hE.k hE.ent.ly hE.ent.aff hE.ent.nth hf hnw h
      else by
        obtain ⟨U, hU⟩ := hBA s a hE hf hnw
        exact irq_acc_fire_wk ar hA hK hE.k hE.ent.ly hE.ent.aff hE.ent.nth hOL hPL hU (hRVa s a hE hf hnw)
          (hSwT s hE) hf hnw h)
    (fun s a s1 a1 hE hf h => if hnw : NoWake st s then
        irq_move_fire_nw ar hA hK hUO (irq_isProg S irq pl) hE.k hE.ent.ly hE.ent.nth hf hnw h
      else by
        obtain ⟨U, hU⟩ := hBA s a hE hf hnw
        exact irq_move_fire_wk ar hA hK hUO (irq_isProg S irq pl) hE.k hE.ent.ly hE.ent.aff hE.ent.nth hOL hPL hU
          (hRVa s a hE hf hnw) (hSwTm s hE) hf hnw h)

end

end Fl4ProofsA64.P2
