/-
P1 (aarch64, A64-P1 Wave-17 slot 3, T3): **`syscall.syscall` (`fast = false`) on `Send` / `NBSend` and `SysCall` with the real `Endpoint`-send and `TCB Suspend` arms**,
`.chain` and `.ent` (S1aEntrySysSendEA / S1aEntrySysCallEA over `SnDecT`).

* **`syscall.sendBodyT.chainD`**, **`syscall.dispatch_syscall.sendT.chainD`**, **`syscall.syscall.sendT.chain`** / **`.ent`** and the `callT` counterparts, with S1aCTcbEVC's
  `handle_invocation.{send,call}T.chainD`; **`SnQT`** / **`SnPreT`**, **`CaQT`** / **`CaPreT`**: the per-run premises with `SnDecT`.

Scope: [S] `SnDecT` covers a Notification cap, `DecNop`, `DecArmRej`, an `Endpoint` cap with the send right and a `Thread` cap at `TCBSuspend`; the other TCB labels
(Resume, Configure, ...) and the remaining decode arms are not covered. Per-run `SnPreT` / `CaPreT` have no witness at `BootW1.w1`; `.ent` additionally [S] `hksb`.
No new [W]; no free `∀ σ` hook. New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbEVC
import Fl4ProofsA64.P1.S1aEntrySysSendA
import Fl4ProofsA64.P1.S1aEntrySysCallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st ar) in
/-- **The facts at the state after `update_timestamp`**: for the `CAP` register value, `SnDecT`, `SnFlt` and `SnRun`. -/
def SnQT (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    SnDecT st H Cs OS U Ac s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRun st ar H Cs OS Ac extra slot blk s a cptr

variable (st ar) in
/-- **The entry's per-run premise**: the register read, the `FAULT_IP` write, the flag clear, then at the state after `update_timestamp`
the budget suffices and `SnQT` holds. -/
def SnPreT (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (blk : Bool)
    (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
          SnQT st ar H Cs OS U Ac extra slot blk s2 a2 ⦄ ⦄ ⦄ ⦄

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation` and `after_invocation` map a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.sendBodyT.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (cptr : U64) (blk : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDecT st H Cs OS U Ac s cptr) (hFlt : blk = true → SnFlt st H Cs OS Ac s)
    (hpre : SnRun st ar H Cs OS Ac extra slot blk s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a false blk false false cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.sendT.chainD hA a cptr blk D hDec hFlt) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainD hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨⟨Ub2, hs2, D2⟩, hr⟩
  exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2, hr⟩

set_option maxHeartbeats 1000000 in
/-- **The dispatch of the `Send` / `NBSend` arms maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.dispatch_syscall.sendT.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hQ : SnQT st ar H Cs OS U Ac extra slot blk s a) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 a3 => ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2, h3⟩ := hQ cptr ec
  rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true, if_true, ↓reduceIte]
    exact syscall.sendBodyT.chainD hA a cptr true D h1 h2 h3
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
    exact syscall.sendBodyT.chainD hA a cptr false D h1 h2 h3

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) on the `Send` / `NBSend` arms maps a chain state with `DelIn` to a chain state** (module docstring). -/
theorem syscall.syscall.sendT.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreT st ar H Cs OS U Ac extra slot blk s a) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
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
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainD (Q := fun s2 a2 => SnQT st ar H Cs OS U Ac extra slot blk s2 a2) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, hQ⟩
  subst hb
  have hd := syscall.dispatch_syscall.sendT.chainD hA a2 hnum D2 hQ
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chain hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 2000000 in
/-- **The `Send`-class `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain` on `syscall.syscall.sendT.chain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.sendT.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreT st ar H Cs OS U Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a number false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.sendT.chain hA a hnum D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk


variable (st ar) in
/-- **The facts at the state after `update_timestamp`**: for the `CAP` register value, `SnDecT`, `SnFlt` and `CaRun`. -/
def CaQT (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s : S) (a : A) : Prop :=
  ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
    SnDecT st H Cs OS U Ac s cptr ∧ SnFlt st H Cs OS Ac s ∧ CaRun st ar H Cs OS Ac extra slot s a cptr

variable (st ar) in
/-- **The entry's per-run premise** (as `SnPre`). -/
def CaPreT (H : Heap) (Cs OS U Ac : Set U64) (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) (s : S) (a : A) : Prop :=
  obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
    obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
      obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
        sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ CaQT st ar H Cs OS U Ac extra slot s2 a2 ⦄ ⦄ ⦄ ⦄

set_option maxHeartbeats 2000000 in
/-- **`handle_invocation` and `after_invocation` of the `SysCall` shape map a chain state with `DelIn` to one**. -/
theorem syscall.callBodyT.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (cptr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDecT st H Cs OS U Ac s cptr) (hFlt : SnFlt st H Cs OS Ac s) (hpre : CaRun st ar H Cs OS Ac extra slot s a cptr) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a true true true false cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.callT.chainD hA a cptr D hDec hFlt) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainD hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨⟨Ub2, hs2, D2⟩, hr⟩
  exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2, hr⟩

set_option maxHeartbeats 1000000 in
/-- **The dispatch of `SysCall` maps a chain state with `DelIn` to one**. -/
theorem syscall.dispatch_syscall.callT.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hQ : CaQT st ar H Cs OS U Ac extra slot s a) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysCall ⦃ s3 a3 => ∃ Ub3, Ub3 ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub3 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2, h3⟩ := hQ cptr ec
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]
  exact syscall.callBodyT.chainD hA a cptr D h1 h2 h3

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) on `SysCall` maps a chain state with `DelIn` to a chain state**. -/
theorem syscall.syscall.callT.chain (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreT st ar H Cs OS U Ac extra slot s a) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ⦄ := by
  have hmm : ¬ fl4_abi.syscall.SysCall < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ fl4_abi.syscall.SysCall > fl4_abi.syscall.SYSCALL_MAX := by
    simp [fl4_abi.syscall.SysCall, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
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
  simp only [lift, bind_ok, hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
  refine WP.spec_bind (syscall.budget_ok.chainD (Q := fun s2 a2 => CaQT st ar H Cs OS U Ac extra slot s2 a2) hA a D1 hrest) ?_
  rintro ⟨b, s2, a2⟩ ⟨hb, Ub2, hs2, D2, hQ⟩
  subst hb
  have hd := syscall.dispatch_syscall.callT.chainD hA a2 D2 hQ
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd ?_
  rintro ⟨s3, a3⟩ ⟨Ub3, hs3, D3, hRV3⟩
  refine WP.spec_bind (syscall.finish.chain hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c⟩

set_option maxHeartbeats 2000000 in
/-- **The `SysCall` `syscall`'s `S1aStepEnt`** (`S1aStepEnt.ofChain`; [S] the run keeps `ksb`). -/
theorem syscall.syscall.callT.ent (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreT st ar H Cs OS U Ac extra slot s a) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hksb : syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => L.ksb s' = L.ksb s ⦄) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (WP.spec_and (syscall.syscall.callT.chain hA a D Pz hpre) hksb) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨Ac', Ub', -, c⟩, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

end Fl4ProofsA64.P1.W7.R.ST
