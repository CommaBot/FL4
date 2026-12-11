import Fl4ProofsA64.P1.S1aActScRun

/-!
P1 (aarch64, W36 slot 4): **the `Send` / `NBSend` / `Call` entry of `SchedControl_ConfigureFlags`, with the chain over the grown active set at the exit**
(`syscall.syscall.schedCtl.entD`).

The decode may make the target SchedContext active, so the exit chain is over some `Ac''` that is **existential** (`S1aExitState` quantifies it; `gen.chainKD2` / `invGen.chainDK2`, S1aActUtEpi / S1aActUtCallEpi,
the shape of `syscall.syscall.utRetype.entD`; here the heap, the slots and the deletion tables are the entry's). Its hooks:

* the per-run arm fact `ScArm st H Cs` (S1aActScRun): the lookups succeed on a `SchedControl cpu` cap and the label is `ConfigureFlags`, with
  [J] `cpu ∈ Cs` and [J] `hsz` (see there). It is read after the prefix (`S1aPre … (S1aCapArm st (ScArm st H Cs))`);
* the decode facts (`DecPre`, `SysPlace` of the extra slot) are **proved** from it by `SnDecL.ofSc` and the chain (`SnDecMinX.toFull`), as `sendGen.entBA` does
  (no new [S]);
* `syscall.handle_invocation.schedCtl.runKD2` (S1aActScRun) is the run.

The exit gives `S1aStepEnt` over the entry's heap, `SchedAct`, `CurRun`, [J] `RunVcpuInv` and `∃ Ac'' Ub', Ub' ⊆ Ub ∧ S1aChainD … Ac''`.
**`Ac''` is existential, and not pinned** (`finish.chainKD` hands back `∃ Ac'`, and the `Pin` of `chainKD2` carries no `Ac`): for an SC `c ∈ Scs` its membership is decided by the exit state's `REFILL_MAX` word (the chain's `SCsOK.act : c ∈ Ac ↔ rmax c ≠ 0`),
so that a configured SC is active at the exit iff `rmax ≠ 0` there (`S1aChainD.act_of_rmax` / `.rmax_of_act` below). The entry is correct whatever the decode returns (an error return keeps the active set).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start; [J] `cpu ∈ Cs` (in `ScArm`, per run); **[S] `hsz`** (in `ScArm`, per run: an SC cap's recorded size is the object's size in the heap; a cap-legality invariant that the chain should give; closed at the witness state). Both are [V?] until a witness supplies them.
Covered: `Send` / `NBSend` / `Call` of `SchedControl_ConfigureFlags` on any SchedContext cap in the extra slot (the target's thread null, the current one,
or another: `configure_flags.schedAct`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **The active set of an exit chain is decided by the exit state**: an SC `c ∈ Scs` with `REFILL_MAX ≠ 0` is in `Ac` (`SCsOK.act`). -/
theorem S1aChainD.act_of_rmax {s : S} {Ub' : Set U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) {c : U64} (hc : c ∈ H.scs)
    (h : L.rmax s c ≠ 0#u64) : c ∈ Ac :=
  (D.ch.blk.2.2.2.1.act c hc).2 h

/-- **… and conversely an SC not in `Ac` has `REFILL_MAX = 0`.** -/
theorem S1aChainD.rmax_of_act {s : S} {Ub' : Set U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) {c : U64} (hc : c ∈ H.scs)
    (h : c ∈ Ac) : L.rmax s c ≠ 0#u64 :=
  (D.ch.blk.2.2.2.1.act c hc).1 h

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

set_option maxHeartbeats 16000000 in
/-- **A `Send` / `NBSend` / `Call` of `SchedControl_ConfigureFlags`, with the chain over the grown active set at the exit** (module docstring). -/
theorem syscall.syscall.schedCtl.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false) ∨
      (number = fl4_abi.syscall.SysCall ∧ blk = true))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : S1aPre st ar s a (S1aCapArm st (ScArm st H Cs))) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac'', ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac'' K Ty s' ⦄ := by
  have hs : SchedAct st s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧ S1aCapArm st (ScArm st H Cs) s2 a2) (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) hpre
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => ((RunVcpuInv st H.tcbs s2 ∧ S1aCapArm st (ScArm st H Cs) s2 a2) ∧ SchedAct st s2 ∧
      UserOK st H.tcbs Cs H.omega H U s2 ∧ CurRun st s2 ∧ L.idleW s2 ≠ L.curW s2 ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM) ∧ SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot)
    (fun s2 a2 _ Pz2 hU2 k hq => ⟨⟨hq, SchedAct.ofCurKeep hs k, hU2, hC.of_keep k, k.ni ni, k.nvm nvm⟩, Pz2⟩) hR
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with h | h | ⟨rfl, -⟩
    · exact syscall.send_range (Or.inl h)
    · exact syscall.send_range (Or.inr h)
    · exact syscall.call_range
  refine WP.spec_mono (syscall.syscall.gen.chainKD2 hA a hmm
    (Pin := fun H2 OS2 Hr2 U2 => H2 = H ∧ OS2 = OS ∧ Hr2 = Hr ∧ U2 = U) D Pz hP
    (fun {Ub2 s2 a2} hsub hQ D2 => ?_)) ?_
  · obtain ⟨⟨⟨hrv2, harmC⟩, hsa2, hU2, hC2, ni2, nvm2⟩, Pz2⟩ := hQ
    refine syscall.dispatch_syscall.invGen.chainDK2 hA a2 hnum (extra := extra) (slot := slot) (fun call don cptr hc => ?_)
    have harm := harmC cptr hc
    obtain ⟨r1, cpu, buf, info, e, hlk, hcap, hinfo, hbuf, hex, hlbl, hcpu, hsz⟩ := harm
    have full := SnDecMinX.toFull D2 Pz2 hU2
      (SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL hC2 ni2 nvm2 hrv2 (SnDecL.ofSc (harmC cptr hc))))
    obtain ⟨-, Dp, Pp', -⟩ := full r1 (.SchedControl cpu) buf info e hlk hcap hinfo hbuf hex
    exact syscall.handle_invocation.schedCtl.runKD2 hA a2 cptr call blk don D2 hU2 hsa2 hlk hcap hinfo hbuf hex hlbl hcpu hsz Dp Pp' Pz2
  · rintro ⟨s', a'⟩ h
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨H2, OS2, Hr2, U2, ⟨hH, hOS, hHr, hU2e⟩, Ac', Ub', hsub, c, k, hUo, hsa, hcr, hrv⟩ := h
    subst hH hOS hHr hU2e
    exact ⟨⟨S1aStepEnt.ofChain c.ch hUo rfl, hsa, hcr, hrv⟩, Ac', Ub', hsub, c⟩

end Fl4ProofsA64.P1.W7.R.ST
