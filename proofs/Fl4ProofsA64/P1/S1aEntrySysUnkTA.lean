/-
P1 (aarch64, A64-P1 entry composition, Wave 15 slot 4): **`syscall.syscall` (`fast = false`) on every out-of-range number**, `.chain` and `.ent` (`unkTotal`), with no `[S]` number exclusion.

`S1aEntrySysUnkA` covers every number but `SysDebugNameThread` / `SysVMEnter`; `S1aEntrySysUnkNA` and `S1aEntrySysUnkVA` cover those two. Here `handle_unknown_syscall.total` splits on the number
and `syscall.syscall.unkTotal.chain` / `.ent` are `unk.chain` / `unk.ent` without `hN1` / `hN2`.
Named premises: [P] `P0.ArchTotal`; per-run nested `⦃ ⦄` facts about the states this run reaches (`UnkPre2`: `UnkPre` off the two numbers, `UnkPreN` on `SysDebugNameThread`, `UnkPreV` on
`SysVMEnter`; no witness is built for them, as for `UnkPre`); `.ent` additionally [S] the run keeps `ksb`. No new [J]/[W]; no free `∀ σ` hook.
New file only.
-/
import Fl4ProofsA64.P1.S1aEntrySysUnkVA
import Fl4ProofsA64.P1.S1aEntrySysUnkNA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The per-run premise of `handle_unknown_syscall` on any number** (module docstring). -/
def UnkPre2 (H : Heap) (Ac : Set U64) (Cs OS : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64)
    (number : Std.I64) (s : S) (a : A) : Prop :=
  (number ≠ fl4_abi.syscall.SysDebugNameThread → number ≠ fl4_abi.syscall.SysVMEnter →
    UnkPre st ar H Ac Cs OS extra slot number s a) ∧
  (number = fl4_abi.syscall.SysDebugNameThread → UnkPreN st H s) ∧
  (number = fl4_abi.syscall.SysVMEnter → UnkPreV st ar H Ac Cs OS extra slot number s a)

/-- **`handle_unknown_syscall` (`fast = false`) on any number maps a chain state with `DelIn` to a chain state.** -/
theorem syscall.handle_unknown_syscall.total (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (number : Std.I64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : UnkPre2 st ar H Ac Cs OS extra slot number s a) :
    syscall.handle_unknown_syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  by_cases h1 : number = fl4_abi.syscall.SysDebugNameThread
  · exact syscall.handle_unknown_syscall.chainN hA a number h1 D (hpre.2.1 h1)
  by_cases h2 : number = fl4_abi.syscall.SysVMEnter
  · exact syscall.handle_unknown_syscall.chainV hA a number h2 D Pz (hpre.2.2 h2)
  exact syscall.handle_unknown_syscall.chain hA a number h1 h2 D Pz (hpre.1 h1 h2)

set_option maxHeartbeats 16000000 in
/-- **`syscall` (`fast = false`) on any out-of-range number maps a chain state with `DelIn` to a chain state** (`unk.chain` without the two number exclusions). -/
theorem syscall.syscall.unkTotal.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  unfold syscall.syscall
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  refine WP.spec_bind hpre ?_
  intro next hn
  simp only [lift, bind_ok]
  refine WP.spec_bind (syscall.fault_ip_set.chainD _ D Pz hn) ?_
  rintro s1 ⟨Ub1, hs1, D1, Pz1, h1⟩
  refine WP.spec_bind h1 ?_
  intro f ⟨hf0, hrest⟩
  simp only [lift, bind_ok, hf0, bne_self_eq_false, ite_false]
  have KU : syscall.handle_unknown_syscall st ar s1 a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ :=
    WP.spec_mono (syscall.handle_unknown_syscall.total hA a number D1 Pz1 hrest) fun r h => by
      obtain ⟨b, s', a'⟩ := r
      simp only [WP.uncurry'_pair] at h ⊢
      obtain ⟨Ac', Ub', hs, c⟩ := h
      exact ⟨Ac', Ub', fun x hx => hs1 (hs hx), c⟩
  by_cases hlt : number < fl4_abi.syscall.SYSCALL_MIN
  · simp only [hlt, ite_true]; exact KU
  · have hgt : number > fl4_abi.syscall.SYSCALL_MAX := hu.resolve_left hlt
    simp only [hlt, hgt, ite_true, ite_false]; exact KU

set_option maxHeartbeats 16000000 in
/-- **The out-of-range `syscall`'s `S1aStepEnt`, every number** (`S1aStepEnt.ofChain` on `unkTotal.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.unkTotal.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64}
    (hu : number < fl4_abi.syscall.SYSCALL_MIN ∨ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          UnkPre2 st ar H Ac Cs OS extra slot number s1 a ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.unkTotal.chain hA a hu D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
