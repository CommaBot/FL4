/-
P1 (aarch64, Wave 19 slot 2, layer A, part 3): **`syscall.syscall` over any arm whose decode ends in `S1aKX`: `S1aStepEnt` without `[S] hksb`**.

* **`syscall.syscall.gen.chainX`**: `gen.chainK`'s proof (the `FAULT_IP` write, `budget_ok`, `dispatch_syscall`, `finish`) with the dispatch post `S1aKX`.
  The arm premise `hd` is quantified over the reached state `s2` and guarded by the run's own `Q` (`hpre`'s post) and the chain `CD` at the
  entry's witnesses: an internal combinator, discharged in every exported concrete `*.entX`, never left as a premise there. The result is a chain at
  some witnesses (`∃ Pp' Tb' Hr' Te' Lv' Re' bits'`).
* **`syscall.syscall.gen.entX`**: `S1aStepEnt.ofChain` (it does not mention the witnesses).
* **`syscall.syscall.{sendT,callT}.entX`**: the existing `SnT` family through `KDecX.ofKD (KDec.ofSnT …)`: the X layer covers the K layer.
Relation to S1aKsbGen: `gen.entK` follows from `gen.entX` through `KDecX.ofKD`/`S1aKX.ofKD`; both exist because that file is frozen (merge when thawed).
Named premises: [P] `P0.ArchTotal`; the per-run `SnPreT` / `CaPreT` facts of S1aKsbGen. No new [S]/[W]; no `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aKXInv

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KX" Ub:max s0:max s:max => S1aKX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) over any arm ending in `S1aKX` maps a chain state with `DelIn` to a chain state at some witnesses** (module docstring). -/
theorem syscall.syscall.gen.chainX (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KX Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ (Pp' Tb' Hr' Te' : Set U64) (Lv' Re' bits' : U64 → Nat)
      (Ac' Ub' : Set U64), Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp' Tb' Hr' Te' Kt Lv' Re' bits' KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ := by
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
  refine WP.spec_bind (syscall.budget_ok.chainDK (Q := Q) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, ⟨Ub2, hs2, D2, k2⟩, hQ⟩
  subst hb
  have hd' := hd hQ D2
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd' ?_
  rintro ⟨s3, a3⟩ ⟨⟨_, _, _, _, _, _, _, Ub3, hs3, D3, k3⟩, hRV3⟩
  refine WP.spec_bind (syscall.finish.chainK hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c,
    k.trans (k3.trans (k2.trans k1))⟩

set_option maxHeartbeats 2000000 in
/-- **`syscall` over any arm ending in `S1aKX`: `S1aStepEnt` without `[S] hksb`** (`S1aStepEnt.ofChain` on `.gen.chainX`). -/
theorem syscall.syscall.gen.entX (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KX Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.syscall.gen.chainX hA a hmm D Pz hpre hd) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨_, _, _, _, _, _, _, Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over a Thread cap (`SnT`) through the X layer** (the K layer's `sendT.entK`, covered). -/
theorem syscall.syscall.sendT.entX (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreT st ar H Cs OS U Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainX hA _ hnum D2 (Dec := fun s c => SnDecT st H Cs OS U Ac s c) hQ
      (fun _ h => KDecX.ofKD (KDec.ofSnT hA D2 h _ _ _ _))) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over a Thread cap (`SnT`) through the X layer** (the K layer's `callT.entK`, covered). -/
theorem syscall.syscall.callT.entX (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hpre : CaPreT st ar H Cs OS U Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entX hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainX hA _ D2 (Dec := fun s c => SnDecT st H Cs OS U Ac s c) hQ
      (fun _ h => KDecX.ofKD (KDec.ofSnT hA D2 h _ _ _ _))) hU

end Fl4ProofsA64.P1.W7.R.ST
