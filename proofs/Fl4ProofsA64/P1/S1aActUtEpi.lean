import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aActEntDGen
import Fl4ProofsA64.P1.S1aActFinD

/-!
P1 (aarch64, Wave 34 slot 4): **the three wrappers around `handle_invocation` with the entry heap and the exit heap apart** (for an invocation that grows the heap).

The entry chain is over `H OS Hr Ac`; after the invocation it is over some `H2 OS2 Hr2 Ac2`, with user words `U2` (every other set the same). They are only known after the decode, so they are existential in the post conditions,
together with `Pin H2 OS2 Hr2 U2`, a predicate the caller chooses to say which they are and which is passed through unread (for a Retype, `runX`'s: they are those of its creation record). With `Pin := fun _ _ _ _ => True` the conclusion would say only that some heap has a chain.
`UserOK … U2` is carried to the end (it depends on the state only through `ksb`), and so is `SchedAct`: `hhi` says the invocation returned `Ok`, so `after_invocation` does nothing.
The whole `syscall` ends with `SchedAct`, `CurRun` and [J] `RunVcpuInv` (`finish.entD`).

* **`syscall.invBody.gen.chainDK2`** (shape of `invBody.gen.chainDK`, `S1aKsbGen:84`): `handle_invocation` then `after_invocation`.
* **`syscall.dispatch_syscall.sendGen.chainDK2`** (shape of `sendGen.chainDK`, `S1aKsbGen:107`): the `Send` / `NBSend` dispatch.
* **`syscall.syscall.gen.chainKD2`** (shape of `gen.chainKD`, `S1aKsbGen:153`): the whole `syscall`, from the entry chain over `H` to a chain over `H2`.

These are internal combinators: `hhi` and `hd` are hooks about this run that the arm's own theorem discharges. [V?] no theorem here instantiates them.
Premises: [P] `P0.ArchTotal`, and the hooks above. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Pin : Heap → Set U64 → Set U64 → Set U64 → Prop}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KD2" H2:max OS2:max Hr2:max Ac2:max Ub:max s0:max s:max =>
  S1aKD st ar H2 Cs OS2 Vc Uq Ub Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s0 s

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` then `after_invocation`, ending over the exit heap** (shape of `S1aKsbGen:84`). -/
theorem syscall.invBody.gen.chainDK2 (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (call blk don fp : Bool)
    (hhi : syscall.handle_invocation st ar s a call blk don fp cptr ⦃ r s1 a1 =>
      ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
      r = core.result.Result.Ok () ∧ SchedAct st s1 ∧
      UserOK st H2.tcbs Cs H2.omega H2 U2 s1 ∧
      KD2 H2 OS2 Hr2 Ac2 Ub s s1 ∧
      SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1 extra slot ∧
      (∀ e, r = core.result.Result.Err e → McsPre st ar H2 Ac2 s1 a1 ∧
        syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
          (irq != syscall.NO_IRQ) = true →
            SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1' extra slot ∧ RunVcpuInv st H2.tcbs s1' ⦄ ⦄) ∧
      syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H2.tcbs s2 ⦄ ⦄) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a call blk don fp cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
        KD2 H2 OS2 Hr2 Ac2 Ub s s' ∧ RunVcpuInv st H2.tcbs s' ∧ UserOK st H2.tcbs Cs H2.omega H2 U2 s' ∧ SchedAct st s' ⦄ := by
  refine WP.spec_bind hhi ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨H2, OS2, Hr2, Ac2, U2, hp, hok, hsa, hu, ⟨Ub1, hs1, D1, k1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  have same : syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => s2 = s1 ⦄ := by
    have e : syscall.after_invocation st ar s1 a1 (core.result.Result.Ok ()) = ok (true, s1, a1) := rfl
    rw [hok, e]
    exact (WP.spec_ok _).2 rfl
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainDK hA a1 r D1 Pz1 hmc) (WP.spec_and hq same)) ?_
  rintro ⟨b, s2, a2⟩ ⟨h2, hr, es⟩
  have kd := S1aKD.tr hs1 k1 h2
  have user : UserOK st H2.tcbs Cs H2.omega H2 U2 s2 := by
    obtain ⟨_, -, -, k⟩ := kd
    exact hu.ksb (k.trans k1.symm)
  have sa : SchedAct st s2 := by
    have es' : s2 = s1 := es
    rw [es']; exact hsa
  exact (WP.spec_ok _).2 ⟨H2, OS2, Hr2, Ac2, U2, hp, kd, hr, user, sa⟩

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` dispatch, ending over the exit heap** (shape of `S1aKsbGen:107`). -/
theorem syscall.dispatch_syscall.sendGen.chainDK2 (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (hhi : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      syscall.handle_invocation st ar s a false blk false false cptr ⦃ r s1 a1 =>
        ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
        r = core.result.Result.Ok () ∧ SchedAct st s1 ∧
        UserOK st H2.tcbs Cs H2.omega H2 U2 s1 ∧
        KD2 H2 OS2 Hr2 Ac2 Ub s s1 ∧
        SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1 extra slot ∧
        (∀ e, r = core.result.Result.Err e → McsPre st ar H2 Ac2 s1 a1 ∧
          syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
            (irq != syscall.NO_IRQ) = true →
              SysPlace st H2 Cs H2.frame H2.replies H2.ntfns OS2 s1' extra slot ∧ RunVcpuInv st H2.tcbs s1' ⦄ ⦄) ∧
        syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H2.tcbs s2 ⦄ ⦄) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
      KD2 H2 OS2 Hr2 Ac2 Ub s s3 ∧ RunVcpuInv st H2.tcbs s3 ∧ UserOK st H2.tcbs Cs H2.omega H2 U2 s3 ∧ SchedAct st s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  have h3 := hhi cptr ec
  rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true, if_true, ↓reduceIte]
    exact syscall.invBody.gen.chainDK2 hA a cptr false true false false h3
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
    exact syscall.invBody.gen.chainDK2 hA a cptr false false false false h3

set_option maxHeartbeats 4000000 in
/-- **`syscall` (`fast = false`) from a chain over the entry heap to a chain over the exit heap** (shape of `S1aKsbGen:153`).
`hd` is also told that the user words of the chain after the prefix are among the entry's (`Ub2 ⊆ Ub`). -/
theorem syscall.syscall.gen.chainKD2 (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX)
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {Q : S → A → Prop}
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hd : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A}, Ub2 ⊆ Ub → Q s2 a2 → CD Ub2 s2 →
      syscall.dispatch_syscall st ar s2 a2 number ⦃ s3 _ => ∃ (H2 : Heap) (OS2 Hr2 Ac2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
        KD2 H2 OS2 Hr2 Ac2 Ub2 s2 s3 ∧ RunVcpuInv st H2.tcbs s3 ∧ UserOK st H2.tcbs Cs H2.omega H2 U2 s3 ∧ SchedAct st s3 ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => ∃ (H2 : Heap) (OS2 Hr2 U2 : Set U64), Pin H2 OS2 Hr2 U2 ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H2 Cs OS2 Vc Uq Ub' Pt Pp Tb Hr2 Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ∧
      UserOK st H2.tcbs Cs H2.omega H2 U2 s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H2.tcbs s' ⦄ := by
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
  have hd' := hd (fun x hx => hs1 (hs2 hx)) hQ D2
  simp only [ite_true, if_true, ↓reduceIte, Bool.false_eq_true, if_false]
  refine WP.spec_bind hd' ?_
  rintro ⟨s3, a3⟩ ⟨H2, OS2, Hr2, Ac2, U2, hp, ⟨Ub3, hs3, D3, k3⟩, hRV3, hu3, hsa3⟩
  refine WP.spec_bind (WP.spec_and (syscall.finish.chainKD hA a3 D3 hRV3) (syscall.finish.entD hA a3 D3 hRV3 hsa3)) ?_
  rintro ⟨s', a'⟩ ⟨hr, he⟩
  simp only [WP.uncurry'_pair] at hr he
  obtain ⟨Ac', Ub', hs, c, k⟩ := hr
  obtain ⟨-, hsa, hcr, hrv⟩ := he
  exact (WP.spec_ok _).2 ⟨H2, OS2, Hr2, U2, hp, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hs hx))), c,
    k.trans (k3.trans (k2.trans k1)), hu3.ksb k, hsa, hcr, hrv⟩

end Fl4ProofsA64.P1.W7.R.ST
