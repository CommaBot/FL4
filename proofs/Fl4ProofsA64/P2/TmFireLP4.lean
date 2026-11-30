/-
# P2 (AArch64 local timer): the timer interrupt local path with only entry premises left in the fire case

`irq_localPathG4`: `irq_localPathG3` (`P2/TmFireLP.lean`) with its run premises discharged, as x86_64's
`irq_localPathP2` / `irq_localPathP3` (`P2/FootTimerIrqLPP2`, `LPP3`) discharge them:

* `hSwT` / `hSwTm` (the schedule tail when the action is the woken thread): by `irq_acc_fire_wk2` /
  `irq_move_fire_wk2` (`P2/FootTimerIrqLPP2.lean`, through `aw_tail_sw`, `P2/FootTimerFireSy.lean`), the switch
  block's `set_vm_root` words from `SlotLay` (`SlotLay.v`, `SlotLay.h`), `IrqLay.kr` / `.tab` and P1 `AsidOff`;
* `hBA` (`BufAt` after `handle_interrupt`): by `irq_bufAt_run` from the entry premise `hUB` (`P2/FootTimerIrqLPP3.lean`);
* `hRVa` (P1's `RunVcpuInv` after `handle_interrupt`): by `irq_rvi_run` from `RunVcpuInv` at the entry state.

The `NoWake` fire runs are `irq_acc_fire_nw` / `irq_move_fire_nw`, as in `irq_localPathG3`, which keeps its
statement.

Premises: `irq_localPathG2`'s without `hF` / `hFm` (`hA`, `hK`, `hUO`, `hm` [P], `hEU` [J], `hlk` [P], `IrqEnt`'s [J]
parts: `IrqLay` with its `hv` / `rv` fields), plus

* `hPL` [P] (`PlanLk lk pl`: the plan's notification / endpoint / reply locks are held);
* `hOL` [J] (`ObjLay K H Rp`: endpoints and replies lie in their object regions);
* `hUB` [J] (at every entry state, some user-word set `U` with P1 `UserOK` and every TCB's `lookup_ipc_buffer`
  landing in `U`; x86_64 `irq_localPathP3`'s);
* `hSL` [J] (`SlotLay K st T s` at every entry state: the slot capability words of every thread homed on this core
  lie in slot regions of TCBs; x86_64 `irq_localPathP2`'s, which covers the HIGH_VSPACE slot at TCB offsets 192 /
  200 as well);
* `hRVe` [J] (P1's `RunVcpuInv` at every entry state: a thread with a nonzero `RUN_VCPU` is in `TS_RUNNING_VM`;
  A64 P1's existing premise, `P1/RunVcpu.lean`).
-/
import Fl4ProofsA64.P2.FootTimerIrqLPP3
import Fl4ProofsA64.P2.TmFireLP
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

/-- **The timer interrupt is a local path, the fire case from entry premises only** (module docstring). -/
noncomputable def irq_localPathG4 (hA : P0.ArchTotal ar) (hK : RegionOK K) (hUO : E2E.UserOK K)
    (hm : E2E.MasksWr st)
    (hEU : ∀ s b v, IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq s → b ∈ K.user → Aligned b →
      IrqEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac irq (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → lk (L.wr s b v) = lk s)
    (hPL : PlanLk lk pl) (hOL : ObjLay K H Rp)
    (hUB : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → SlotLay K st T s)
    (hRVe : ∀ s, IrqEntM K st T Cs Ω H Sg Rp Scs Nt Z Ac irq m s → RunVcpuInv st T s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m) (· ∈ K.user) :=
  irq_localPathG2 ar hA hK hUO hm hEU hlk
    (fun s a s1 a1 hE hf h => if hnw : NoWake st s then
        irq_acc_fire_nw ar hA hK hE.k hE.ent.ly hE.ent.aff hE.ent.nth hf hnw h
      else by
        obtain ⟨U, hU, hb⟩ := hUB s hE
        exact irq_acc_fire_wk2 ar hA hK hE.k hE.ent.ly hE.ent.aff hE.ent.nth hOL hPL
          (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) (hSL s hE).v (hSL s hE).h
          (irq_rvi_run ar hA hE.ent.inv (hRVe s hE) hf h) (hRVe s hE) hf hnw h)
    (fun s a s1 a1 hE hf h => if hnw : NoWake st s then
        irq_move_fire_nw ar hA hK hUO (irq_isProg S irq pl) hE.k hE.ent.ly hE.ent.nth hf hnw h
      else by
        obtain ⟨U, hU, hb⟩ := hUB s hE
        exact irq_move_fire_wk2 ar hA hK hUO (irq_isProg S irq pl) hE.k hE.ent.ly hE.ent.aff hE.ent.nth hOL hPL
          (irq_bufAt_run ar hA hE.ent.inv hU hb hf h) (irq_rvi_run ar hA hE.ent.inv (hRVe s hE) hf h) (hRVe s hE)
          hf hnw h)

end

end Fl4ProofsA64.P2
