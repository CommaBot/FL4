/-
P1 (aarch64, Wave 18 slot 1, stage 1a part 4 and stage 1b): **`syscall.syscall` over any arm, with the kernel base kept: `S1aStepEnt` without `[S] hksb`**.

* **`syscall.syscall.gen.chainK` / `.entK`**: the prefix every `syscall.syscall` proof repeats (the `FAULT_IP` write, `budget_ok`, `dispatch_syscall`, `finish`) once;
  the arm is a premise `hd`, quantified over the reached state `s2` and guarded by the run's own `Q` (`hpre`'s post) and the chain `CD`: an internal combinator, discharged in every exported concrete `*.entK`, never left as a premise there.
* **`syscall.invBody.gen.chainDK`**: `handle_invocation` (S1aKsbHi) then `after_invocation`; **`dispatch_syscall.sendGen` / `callGen`**: the `Send` /
  `NBSend` and `SysCall` shapes over any decode `KDec`; **`KDec.ofSn{,E,T,C}`**: `decode_invocation.sendArm{,E,T,C}` with `S1aChainD.ofArm*K`.
* **Stage 1b**: the `.entK` of the `Send` (`Sn`), `SendE`, `SendC`, `SendT`, `Call`, `CallE`, `CallT` arms: the statements of the W15–W17 `.ent` theorems with `hksb` dropped.
Named premises: [P] `P0.ArchTotal`; the per-run `SnPre*` / `CaPre*` facts of the W15–W17 entries; no [S] `hksb`, no new [W]; no undischarged `∀ σ` hook on the exported `*.entK`.
-/
import Fl4ProofsA64.P1.S1aKsbHi
import Fl4ProofsA64.P1.S1aKsbFin
import Fl4ProofsA64.P1.S1aCSendEVC
import Fl4ProofsA64.P1.S1aCnHC
import Fl4ProofsA64.P1.S1aCTcbEVC
import Fl4ProofsA64.P1.S1aEntrySysSendEA
import Fl4ProofsA64.P1.S1aEntrySysCnA
import Fl4ProofsA64.P1.S1aEntrySysCallEA
import Fl4ProofsA64.P1.S1aCTcbSysE
import Fl4ProofsA64.P1.S1aEntrySysYieldA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st ar) in
/-- **The decode of a `handle_invocation` at `s`, ending in the chain with the kernel base kept** (module docstring). -/
def KDec (H : Heap) (Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64) (Lv Re bits KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s : S) (a : A) (cptr : U64) (call blk don fp : Bool) : Prop :=
  ∀ r1 cap buf info e length, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
    obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
    syscall.decode_invocation st ar s a info.label length r1.slot cap blk call don fp buf e ⦃ _ s1 _ =>
      S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s s1 ⦄

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

/-! ## The decode of each arm family -/

theorem KDec.ofSn (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s) (hDec : SnDec st H Cs OS U Ac s cptr)
    (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArm hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmNK h

theorem KDec.ofSnE (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s) (hDec : SnDecE st H Cs OS U Ac s cptr)
    (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmE hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmVK h

theorem KDec.ofSnT (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s) (hDec : SnDecT st H Cs OS U Ac s cptr)
    (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmT hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
    blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmTK h

theorem KDec.ofSnC (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} (D : CD Ub s) (hDec : SnDecC st H Cs OS U Ac s cptr)
    (call blk don fp : Bool) : KDc Ub s a cptr call blk don fp := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨hsn, Dp, Pp', hNI⟩ := hDec r1 cap buf info e er ec ei eb er2
  exact WP.spec_mono (syscall.decode_invocation.sendArmC hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks D.ch.r2.capRefs.refs a
    hsn hNI length blk call don fp buf) fun r h => by obtain ⟨_, s1, _⟩ := r; exact D.ofArmVCK h

/-! ## The invocation body and the dispatch -/

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` then `after_invocation` over any decode** (module docstring). -/
theorem syscall.invBody.gen.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (call blk don fp : Bool)
    (D : CD Ub s) (hFlt : blk = true → SnFlt st H Cs OS Ac s) (hdec : KDc Ub s a cptr call blk don fp)
    (hpre : syscall.handle_invocation st ar s a call blk don fp cptr ⦃ r s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      (∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s1 a1 ∧
        syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
          (irq != syscall.NO_IRQ) = true →
            SysPlace st H Cs H.frame H.replies H.ntfns OS s1' extra slot ∧ RunVcpuInv st H.tcbs s1' ⦄ ⦄) ∧
      syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H.tcbs s2 ⦄ ⦄) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a call blk don fp cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => KD Ub s s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.gen.chainDK hA a cptr call blk don fp D hFlt hdec) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨Ub1, hs1, D1, k1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainDK hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨h2, hr⟩
  exact (WP.spec_ok _).2 ⟨S1aKD.tr hs1 k1 h2, hr⟩

set_option maxHeartbeats 2000000 in
/-- **The dispatch of the `Send` / `NBSend` arms over any decode** (module docstring). -/
theorem syscall.dispatch_syscall.sendGen.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) {Dec : S → U64 → Prop}
    (hQ : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      Dec s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRun st ar H Cs OS Ac extra slot blk s a cptr)
    (hdec : ∀ cptr, Dec s cptr → KDc Ub s a cptr false blk false false) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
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
    exact syscall.invBody.gen.chainDK hA a cptr false true false false D h2 (hdec cptr h1) h3
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
    exact syscall.invBody.gen.chainDK hA a cptr false false false false D h2 (hdec cptr h1) h3

set_option maxHeartbeats 2000000 in
/-- **The dispatch of `SysCall` over any decode** (module docstring). -/
theorem syscall.dispatch_syscall.callGen.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    {Dec : S → U64 → Prop}
    (hQ : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      Dec s cptr ∧ SnFlt st H Cs OS Ac s ∧ CaRun st ar H Cs OS Ac extra slot s a cptr)
    (hdec : ∀ cptr, Dec s cptr → KDc Ub s a cptr true true true false) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysCall ⦃ s3 _ => KD Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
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
  exact syscall.invBody.gen.chainDK hA a cptr true true true false D (fun _ => h2) (hdec cptr h1) h3

/-! ## `syscall.syscall` -/

set_option maxHeartbeats 4000000 in
/-- **`gen.chainK` with `DelIn` kept at the exit** (`finish.chainKD`). -/
theorem syscall.syscall.gen.chainKD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ := by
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
  rintro ⟨s3, a3⟩ ⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩
  refine WP.spec_bind (syscall.finish.chainKD hA a3 D3 hRV3) ?_
  rintro ⟨s', a'⟩ hr
  simp only [WP.uncurry'_pair] at hr
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  exact (WP.spec_ok _).2 ⟨Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c, k.trans (k3.trans (k2.trans k1))⟩

/-- **`syscall` (`fast = false`) over any arm maps a chain state with `DelIn` to a chain state, the kernel base kept** (module docstring). -/
theorem syscall.syscall.gen.chainK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' s' ∧ L.ksb s' = L.ksb s ⦄ :=
  WP.spec_mono (syscall.syscall.gen.chainKD hA a hmm D Pz hpre hd) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', hs, c, k⟩ := h
    exact ⟨Ac', Ub', hs, c.ch, k⟩

/-- **`syscall` over any arm: `S1aStepEnt` without `[S] hksb`** (`S1aStepEnt.ofChain` on `.gen.chainK`). -/
theorem syscall.syscall.gen.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  WP.spec_mono (syscall.syscall.gen.chainK hA a hmm D Pz hpre hd) fun r h => by
    obtain ⟨b, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ac', Ub', -, c, hk⟩ := h
    exact S1aStepEnt.ofChain c hU hk

theorem syscall.send_range {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false)) :
    ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
  rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]

theorem syscall.call_range : ¬ fl4_abi.syscall.SysCall < fl4_abi.syscall.SYSCALL_MIN ∧
    ¬ fl4_abi.syscall.SysCall > fl4_abi.syscall.SYSCALL_MAX := by
  simp [fl4_abi.syscall.SysCall, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]

/-! ## Stage 1b: the `.entK` of the send-class and call-class arms -/

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms (`Sn`, notification cap): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.send.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPre st ar H Cs OS U Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDec st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSn hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over an Endpoint cap (`SnE`): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendE.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreE st ar H Cs OS U Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecE st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnE hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over a CNode cap (`SnC`): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendC.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreC st ar H Cs OS U Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecC st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnC hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over a Thread cap (`SnT`): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.sendT.entK (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreT st ar H Cs OS U Ac extra slot blk s a) (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecT st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnT hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` (`Sn`, notification cap): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.call.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hpre : CaPre st ar H Cs OS U Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDec st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSn hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over an Endpoint cap (`SnE`): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callE.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hpre : CaPreE st ar H Cs OS U Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecE st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnE hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over a Thread cap (`SnT`): `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.callT.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hpre : CaPreT st ar H Cs OS U Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecT st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnT hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 16000000 in
/-- **The `Yield` arm: `S1aStepEnt` without `[S] hksb`** (`handle_yield.sw`, `S1aChainD.ofRpWVK`). -/
theorem syscall.syscall.yield.entK (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧
            (L.mem s2 (scA (L.curW s2)) ≠ 0#u64 → L.cscW s2 = L.mem s2 (scA (L.curW s2))) ∧
            L.actionW s2 ≠ L.curW s2 ∧ L.cscW s2 ∈ Ac ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            RunVcpuInv st H.tcbs s2 ∧
            syscall.handle_yield st ar s2 a2 ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysYield false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (by simp [fl4_abi.syscall.SysYield, fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX])
    D Pz hpre (fun {Ub2 s2 a2} hQ D2 => by
      obtain ⟨Pz2, hcsc, hna, hcA, hcb, hRV, hhi⟩ := hQ
      unfold syscall.dispatch_syscall
      step with sched.cur_thread.spec as ⟨t2, e2⟩
      step with obj.Tcb.reg.spec as ⟨cptr⟩
      step with obj.Tcb.reg.spec as ⟨reply⟩
      simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
        fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait, fl4_abi.syscall.SysReplyRecv,
        fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait, fl4_abi.syscall.SysYield]
      exact WP.spec_mono (WP.spec_and (syscall.handle_yield.sw hA a2 D2.I D2.ch.sys D2.ch.sym D2.ch.blk Pz2 D2.ch.hks
        hcsc hna hcA hcb hRV) hhi) fun r h => by
          obtain ⟨s3, a3⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          obtain ⟨W, hR⟩ := h
          exact ⟨D2.ofRpWVK (SW.toV W) (IrqN.ofK D2.I rfl W.1.ksb D2.I.irq W.2.1), hR⟩) hU

end Fl4ProofsA64.P1.W7.R.ST
