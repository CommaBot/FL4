import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aActFinish

/-!
P1 (aarch64, A64-P1 Wave-26 slot 1): **`SchedAct` along the generic `syscall::syscall` chain** (`S1aKsbGen`'s `syscall.syscall.gen.chainK`, third block of the
`Yield` vertical slice).

* **`syscall.syscall.gen.schedAct`**: the same walk as `gen.chainK` (`cur_thread`; `NEXT_IP` read, `FAULT_IP` write, `flags` read,
  `update_timestamp`; `budget_ok`; `dispatch_syscall`; `finish`), carrying `SchedAct` beside the chain.
  - The entry prefix proves `SchedAct s2` as part of the same `hpre` premise that gives `BudgetSuff` (an instance fact about this very prefix:
    `set_reg.schedAct` for the `FAULT_IP` write, a footprint for `update_timestamp`).
  - **`check_budget_restart` needs no timeout path**: under `BudgetSuff s2 a2` it returns `true` and the state `s2` unchanged
    (`syscall.budget_ok.chainDK`), so `SchedAct` is carried by the `Q` of `budget_ok.chainDK`.
  - `hd` (`dispatch_syscall` keeps `SchedAct`, from the arm's `handle_X.schedAct`) and `hfin` (`finish` keeps `SchedAct`) are the arm-level
    hooks, shaped like `gen.chainK`'s `hd`; both are discharged per arm. `hfin` is **not yet provable here**: `finish`'s last step `vcpu::check`
    needs `vcpu.check.schedAct` (`S1aActFinish`), whose `hbuf`/`hpw` [P] are facts about the post-`schedule` state; see the slot report.

No premise beyond the hooks. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **`syscall` (`fast = false`) keeps `SchedAct`, given the arm's dispatch and `finish` hooks** (module docstring). -/
theorem syscall.syscall.gen.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ∧ SchedAct st s2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → SchedAct st s2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => (KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3) ∧ SchedAct st s3 ⦄)
    (hfin : ∀ {Ub3 : Set U64} {s3 : S} {a3 : A}, CD Ub3 s3 → RunVcpuInv st H.tcbs s3 → SchedAct st s3 →
      syscall.finish st ar s3 a3 ⦃ s' _ => SchedAct st s' ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => SchedAct st s' ⦄ := by
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
  rintro s1 ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainDK (Q := fun s2 a2 => Q s2 a2 ∧ SchedAct st s2) hA a D1
    hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, ⟨Ub2, hs2, D2, k2⟩, hQ, hsa⟩
  subst hb
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind (hd hQ hsa D2) ?_
  rintro ⟨s3, a3⟩ ⟨⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩, hsa3⟩
  refine WP.spec_bind (hfin D3 hRV3 hsa3) ?_
  rintro ⟨s', a'⟩ hr
  exact (WP.spec_ok _).2 hr

end Fl4ProofsA64.P1.W7.R.ST
