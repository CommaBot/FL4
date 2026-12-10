/-
P1 (aarch64, A64-P1 Wave-25 slot 2): **the entry side of `CurRun`** — the entry prefix and the user steps keep `CurRun` (the state fact
"the thread the kernel exited to is running"), and `CurRun` at the start state replaces the per-run `DecRest'` facts at the decode state.

* **`CurKeep s s'`**: the seven words `CurRun` reads (`CUR_THREAD`, `IDLE_THREAD`, `SCHED_ACTION`, `CUR_SC` of the current core's node, and the
  current thread's `STATE`, `inqA`, `scA` words) are equal at `s` and `s'`; `CurKeep.ofW` gives it from a `WritesIn` footprint that misses those
  words, `CurKeep.ofReg` (a register write of the current thread: `RegWd`, all words below `STATE`), `CurKeep.ofPP` (`update_timestamp`: `PPW`),
  `CurKeep.ofUser` (a write of user words `U`: `UserOK`). `CurRun.of_keep`.
* **`syscall.prefix.addCur`** (the sibling of `syscall.prefix.addPlace`): the entry prefix (`NEXT_IP` read, `FAULT_IP` write, `flags` read,
  `update_timestamp`) carries `CurRun s` to `s2` (and `SysPlace`, `UserOK`, the chain as `addPlace`).
* **`DecRest'.ofCur`**: `CurRun s` with `ni`, `nvm` and `rv` gives `DecRest'`; **`CanBlock.ofCur`**, **`SnFlt.ofCur`**: the `CanBlock` and
  `stA cur ≠ TS_INACTIVE` parts of `SnFlt` (`Runnable.ne_inactive`); `SysPlace` and `RunVcpuInv` stay the entry's.
* **`SnDecS G X`**: gate ∧ `ni` ∧ `nvm` ∧ `rv` ∧ `X` (what the decode premise is left with), **`SnDecMinX'.ofS`**, and the prefix maps
  **`SnPreG.ofCur`** / **`CaPreG.ofCur`** / **`SnPreR.ofCur`** / **`CaPreR.ofCur`** (given `CurRun s` at the entry start, a premise over `SnDecS`
  gives the one over `SnDecMinX'`, hence over any `Dec` it implies); the entry siblings **`sendC3.entS`**, **`callC3.entS`** (two instances).
* **Start-state `ni`/`nvm`/`rv`** (`addKeep`, with `S1aRvEnt`'s `addRv`): `SnDecL G X` (label gate and tail only), `SnPreR.ofCurRv` / `CaPreR.ofCurRv`, `sendC3.entS'`, `callC3.entS'`.
* **`CurRun.user`**: a step that writes only user words `U` keeps `CurRun` (between two kernel entries user code writes only `U`).

**`.entS` is not a weakening of `.entR`; it is a different shape**: `.entR` asks `DecRest'` (the current thread runs, `act = 0`, not queued, ...) at the
decode state as a per-run fact; `.entS` asks `CurRun` at the *start* state of the entry plus `ni` / `nvm` / `rv` at the decode state. Neither premise
implies the other (`CurRun` has the `idleW ≠ curW` guard and carries no `ni`/`nvm`/`rv`; `DecRest'` is a per-run fact about `s2`). Its use is that
`CurRun` is a *state invariant that a kernel exit can provide* (W25 slot 1, `S1aCurRun`), unlike the per-run `DecRest'`.
**`CurRun` currently has no exit-side producer**: slot 1 found that on the resume path (`schedule` entered with `act = 0`, `cur` unchanged) the exit
cannot yet prove `CurRun` — an l4v-style invariant `act = 0 → cur schedulable ∧ not queued` is missing — so this file only moves the premise from
"per-run at the decode state" to "state fact at the start".

Named premises: [P] `P0.ArchTotal`; [J] `rv` (`RunVcpuInv`) as in `DecRest'`. No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryR
import Fl4ProofsA64.P1.S1aCurRun
import Fl4ProofsA64.P1.S1aRvEnt
import Fl4ProofsA64.P1.FastTailNvm

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
  {Qq : U64 → U64 → List U64} {Rq : U64 → List U64}

variable (st) in
/-- **The seven words `CurRun` reads are kept** (module docstring). -/
def CurKeep (s s' : S) : Prop :=
  L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ∧ L.actionW s' = L.actionW s ∧ L.cscW s' = L.cscW s ∧
  L.mem s' (stA (L.curW s)) = L.mem s (stA (L.curW s)) ∧ L.mem s' (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) ∧
  L.mem s' (scA (L.curW s)) = L.mem s (scA (L.curW s))

theorem CurKeep.trans {s1 s2 s3 : S} (h : CurKeep st s1 s2) (h2 : CurKeep st s2 s3) : CurKeep st s1 s3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  rw [a1] at b5 b6 b7
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

/-- **`CurRun` follows a `CurKeep` step.** -/
theorem CurRun.of_keep {s s' : S} (h : CurRun st s) (k : CurKeep st s s') : CurRun st s' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  intro hi
  rw [k1, k2] at hi
  obtain ⟨act, run, nb, nrp, nq, nr, hc⟩ := h hi
  simp only [k1, k3, k4, k5, k6, k7]
  exact ⟨act, run, nb, nrp, nq, nr, hc⟩

/-- **`CurKeep` from a footprint that misses the node words `0, 8, 16, 24` and the TCB words `3328, 3464, 3592` of the current thread.** -/
theorem CurKeep.ofW {T Cs Ω : Set U64} {s s' : S} {Wd : U64 → Prop} (q : SchedQueuesInv st T Cs Ω H s Qq Rq)
    (w : WritesIn st s s' Wd)
    (hn : ∀ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16 ∨ o.val = 24) → ¬ Wd (L.nodeAt s (L.cpu s) o))
    (hf : ∀ K : U64, (K.val = 3328 ∨ K.val = 3464 ∨ K.val = 3592) → ¬ Wd (wa (L.curW s) K)) :
    CurKeep st s s' := by
  have hN := q.nodes _ q.cur
  have hT := q.tcbs _ q.curT
  have nd : ∀ o : U64, (o.val = 0 ∨ o.val = 8 ∨ o.val = 16 ∨ o.val = 24) →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := fun o ho => by
    rw [w.2.1, nodeAt_of_ksb w.1]
    exact w.mem_eq (nodeAt_aligned hN (by omega) (by omega)) (hn o ho)
  have fd : ∀ K : U64, (K.val = 3328 ∨ K.val = 3464 ∨ K.val = 3592) →
      L.mem s' (wa (L.curW s) K) = L.mem s (wa (L.curW s) K) := fun K hK =>
    w.mem_eq (field_aligned hT (by omega) (by omega)) (hf K hK)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold LawfulStore.curW; exact nd _ (by rw [curth0]; simp)
  · unfold LawfulStore.idleW; exact nd _ (by rw [idle8]; simp)
  · unfold LawfulStore.actionW; exact nd _ (by rw [act_val]; simp)
  · unfold LawfulStore.cscW LawfulStore.nodeA; exact nd _ (by simp [layout.node.CUR_SC])
  · rw [stA_eq]; exact fd _ (by simp)
  · rw [inqA_eq]; exact fd _ (by simp)
  · rw [scA_eq]; exact fd _ (by simp)

/-- **A register write of the current thread keeps `CurKeep`** (`RegWd`: `Ω` words and TCB words below `STATE`). -/
theorem CurKeep.ofReg {T Cs : Set U64} {s s' : S} (q : SchedQueuesInv st T Cs H.omega H s Qq Rq)
    (w : WritesIn st s s' (RegWd H.omega (L.curW s))) : CurKeep st s s' := by
  refine CurKeep.ofW q w (fun o ho hp => ?_) (fun K hK hp => ?_)
  · rcases hp with hp | ⟨K', hK3, hK8, e⟩
    · exact out_ne_node (q.omega _ hp) q.cur (q.nodes _ q.cur) (o := o) (by omega) rfl
    · exact node_ne_field (q.nodes _ q.cur) (o := o) (by omega) q.curT (q.tcbs _ q.curT) (K := K') (by omega) e
  · rcases hp with hp | ⟨K', hK3, hK8, e⟩
    · exact out_ne_field (q.omega _ hp) q.curT (q.tcbs _ q.curT) (K := K) (by omega) rfl
    · have hv := congrArg UScalar.val e
      rw [field_val (y := L.curW s) (K := K) (q.tcbs _ q.curT) (by omega),
        field_val (y := L.curW s) (K := K') (q.tcbs _ q.curT) (by omega)] at hv
      omega

/-- **`update_timestamp`'s footprint (`PPW`) keeps `CurKeep`** (`hΩ`: the `WORK_UNITS` word is an `Ω` word, `ks_work_units`). -/
theorem CurKeep.ofPP {T Cs Ω : Set U64} {s s' : S} (q : SchedQueuesInv st T Cs Ω H s Qq Rq)
    (hΩ : wa (L.ksb s) layout.ks.WORK_UNITS ∈ Ω) (w : WritesIn st s s' (PPW st s)) : CurKeep st s s' := by
  have hN := q.nodes _ q.cur
  refine CurKeep.ofW q w (fun o ho hp => ?_) (fun K hK hp => ?_)
  · rcases hp with e | e | e
    · exact out_ne_node (o := o) (q.omega _ hΩ) q.cur hN (by omega) (congrArg UScalar.val e)
    · have := congrArg UScalar.val e
      unfold LawfulStore.nodeA at this
      rw [nodeAt_val hN (by omega), nodeAt_val hN (by simp [layout.node.CUR_TIME])] at this
      simp [layout.node.CUR_TIME] at this; omega
    · have := congrArg UScalar.val e
      unfold LawfulStore.nodeA at this
      rw [nodeAt_val hN (by omega), nodeAt_val hN (by simp [layout.node.CONSUMED])] at this
      simp [layout.node.CONSUMED] at this; omega
  · rcases hp with e | e | e
    · exact out_ne_field (K := K) (q.omega _ hΩ) q.curT (q.tcbs _ q.curT) (by omega) (congrArg UScalar.val e)
    · exact node_ne_field (K := K) (o := layout.node.CUR_TIME) hN (by simp [layout.node.CUR_TIME]) q.curT
        (q.tcbs _ q.curT) (by omega) (by unfold LawfulStore.nodeA at e; exact e.symm)
    · exact node_ne_field (K := K) (o := layout.node.CONSUMED) hN (by simp [layout.node.CONSUMED]) q.curT
        (q.tcbs _ q.curT) (by omega) (by unfold LawfulStore.nodeA at e; exact e.symm)

/-- **A write of user words keeps `CurKeep`** (`UserOK`: user words are off the TCBs and the nodes). -/
theorem CurKeep.ofUser {T Cs Ω : Set U64} {U : Set U64} {s s' : S} (q : SchedQueuesInv st T Cs Ω H s Qq Rq)
    (hU : UserOK st T Cs Ω H U s) (w : WritesIn st s s' (fun b => b ∈ U)) : CurKeep st s s' :=
  CurKeep.ofW q w (fun o ho (hb : L.nodeAt s (L.cpu s) o ∈ U) =>
      out_ne_node (hU _ hb).1 q.cur (q.nodes _ q.cur) (o := o) (by omega) rfl)
    (fun K hK (hb : wa (L.curW s) K ∈ U) =>
      out_ne_field (hU _ hb).1 q.curT (q.tcbs _ q.curT) (K := K) (by omega) rfl)

/-- **A step that writes only user words keeps `CurRun`** (between two kernel entries the user writes only `U`). -/
theorem CurRun.user {Cs U : Set U64} {s s' : S} {Ac : Set U64}
    (B : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (w : WritesIn st s s' (fun b => b ∈ U)) (h : CurRun st s) : CurRun st s' := by
  obtain ⟨Q1, R1, q⟩ := B.1
  exact h.of_keep (CurKeep.ofUser q hU w)

/-- **The entry prefix keeps the `CurRun` words** (`CurKeep s s2` at the decode state; the sibling of `syscall.prefix.addPlace`). -/
theorem syscall.prefix.addKeep (hA : P0.ArchTotal ar) {s : S} (a : A) {Q Q' : S → A → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hmap : ∀ s2 a2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 → CurKeep st s s2 →
      Q s2 a2 → Q' s2 a2)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q' s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  refine WP.spec_mono hpre ?_
  intro next hn
  obtain ⟨Q0, R0, q⟩ := D.ch.blk.1
  refine WP.spec_mono (WP.spec_and (syscall.fault_ip_set.chainDK _ D Pz hn)
    (reg_rw (Ω := H.omega) (s := s) (d := L.curW s) (r := layout.reg.FAULT_IP) (q.tcbs _ q.curT)
      (by simp [layout.reg.FAULT_IP]))) ?_
  rintro s1 ⟨⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩, w1⟩
  have c1 : CurKeep st s s1 := CurKeep.ofReg q w1
  refine WP.spec_mono h1 ?_
  rintro f ⟨hf0, hrest⟩
  refine ⟨hf0, ?_⟩
  have C := D1.ch
  obtain ⟨Q1, R1, q1⟩ := C.blk.1
  have hT := sched.update_timestamp.chainDK hA a D1
  have hK := sched.update_timestamp.keepS (Vc := Vc) (Vc' := Vc) (Ub' := Uq) (Pt' := Pt) hA a C.sys C.sym C.blk C.del.heap C.del.os
    C.hc0 C.del.vr C.del.wu
  have hw := sched.update_timestamp.w (T := H.tcbs) hA s1 a (q1.nodes _ q1.cur)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and hT hK) hrest) hw) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨⟨Ub2, hs2, D2, k2⟩, ⟨⟨-, -, -, ok⟩, -⟩⟩, hb, hq⟩, w2⟩
  have w2' : WritesIn st s1 s2 (PPW st s1) := w2
  have c2 : CurKeep st s1 s2 := CurKeep.ofPP q1 (ks_work_units C.blk).2.1 w2'
  exact ⟨hb, hmap s2 a2 ⟨Ub2, hs2.trans hs1, D2⟩ (Pz1.keepO ok k2) (hU.ksb (k2.trans k1))
    (c1.trans c2) hq⟩

/-- **The entry prefix keeps `CurRun`** (module docstring). -/
theorem syscall.prefix.addCur (hA : P0.ArchTotal ar) {s : S} (a : A) {Q Q' : S → A → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (hmap : ∀ s2 a2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 → CurRun st s2 →
      Q s2 a2 → Q' s2 a2)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q' s2 a2 ⦄ ⦄ ⦄ ⦄ :=
  syscall.prefix.addKeep hA a D Pz hU (fun s2 a2 d p u k hq => hmap s2 a2 d p u (hC.of_keep k) hq) hpre

theorem CurKeep.ni {s s2 : S} (k : CurKeep st s s2) (h : L.idleW s ≠ L.curW s) : L.idleW s2 ≠ L.curW s2 := by
  rw [k.1, k.2.1]; exact h

theorem CurKeep.nvm {s s2 : S} (k : CurKeep st s s2) (h : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) :
    L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM := by
  rw [k.1, k.2.2.2.2.1]; exact h

/-! ## `DecRest'` and `SnFlt` from `CurRun` -/

/-- **`Runnable` is not `TS_INACTIVE`.** -/
theorem Runnable.ne_inactive {v : U64} (h : Runnable v) : v ≠ sched.TS_INACTIVE := by
  rcases h with e | e | e <;> rw [e] <;>
    simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_INACTIVE]

/-- **`DecRest'` from `CurRun s`** with the three facts `CurRun` does not carry (`ni`, `nvm`, [J] `rv`). -/
theorem DecRest'.ofCur {T : Set U64} {s : S} (C : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (rv : RunVcpuInv st T s) : DecRest' st T Ac s :=
  C.toDecRest' ni rv nvm

/-- **`CanBlock` from `CurRun s`** (`nb`/`nrp`/`nq`/`nr` from `CurRun`; `mem`, `ac`, `na` from `BlkOK` and `act = 0`). -/
theorem CanBlock.ofCur {s : S} (B : SysL st H Cs OS ia ie s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (C : CurRun st s)
    (ni : L.idleW s ≠ L.curW s) : CanBlock st H.tcbs Ac s (L.curW s) :=
  let ⟨act, _, nb, nrp, nq, nr, hcsc⟩ := C ni
  { mem := BlkOK.curMem hB, nb := nb, nrp := nrp, nq := nq, nr := nr, na := na_of_act B hB act, ni := ni,
    ac := (cur_ac hB.2.1 (BlkOK.curMem hB) act hcsc).1 }

/-- **`SnFlt` from `CurRun s`**: the entry's `SysPlace` and [J] `rv`, and `CanBlock` and `stA cur ≠ TS_INACTIVE` from `CurRun`. -/
theorem SnFlt.ofCur {s : S} (B : SysL st H Cs OS ia ie s)
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (C : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (rv : RunVcpuInv st H.tcbs s) : SnFlt st H Cs OS Ac s :=
  ⟨extra, slot, Pz, CanBlock.ofCur B hB C ni, Runnable.ne_inactive (C ni).2.1, rv⟩

/-! ## The decode premise over `CurRun` -/

variable (st) in
/-- **The decode premise left after `CurRun`**: the gate, `ni`, `nvm`, [J] `rv` and the gate-internal tail `X` (the shape of `SnDecMinX'`
with `DecRest'` replaced by `CurRun` at the start). -/
def SnDecS (G : capability.Cap → U64 → Prop) (X : S → capability.Cap → U64 → Prop) (H : Heap) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      G cap info.label ∧ L.idleW s ≠ L.curW s ∧ L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM ∧
        RunVcpuInv st H.tcbs s ∧ X s cap info.label

/-- **`SnDecS` and `CurRun` give `SnDecMinX'`.** -/
theorem SnDecMinX'.ofS {G X} {s : S} {cptr : U64} (C : CurRun st s) (h : SnDecS st G X H s cptr) :
    SnDecMinX' st G X H Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, ni, nvm, rv, x⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, DecRest'.ofCur C ni nvm rv, x⟩

/-- **The `Send` prefix over `SnDecS` with `CurRun s` gives it over any `Dec` that `SnDecMinX'` implies.** -/
theorem SnPreG.ofCur (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (hD : ∀ s2 c, SnDecMinX' st G X H Ac s2 c → Dec s2 c)
    (h : SnPreG st ar (fun s c => SnDecS st G X H s c) H Cs OS Ac extra slot blk s a) :
    SnPreG st ar Dec H Cs OS Ac extra slot blk s a :=
  syscall.prefix.addCur hA a D Pz hU hC (Q' := SnQG st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 _ _ _ _ hC2 hq cptr hc => let ⟨x, y, z⟩ := hq cptr hc; ⟨hD s2 cptr (SnDecMinX'.ofS hC2 x), y, z⟩) h

/-- **The `Call` prefix over `SnDecS` with `CurRun s`.** -/
theorem CaPreG.ofCur (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (hD : ∀ s2 c, SnDecMinX' st G X H Ac s2 c → Dec s2 c)
    (h : CaPreG st ar (fun s c => SnDecS st G X H s c) H Cs OS Ac extra slot s a) :
    CaPreG st ar Dec H Cs OS Ac extra slot s a :=
  syscall.prefix.addCur hA a D Pz hU hC (Q' := CaQG st ar Dec H Cs OS Ac extra slot)
    (fun s2 _ _ _ _ hC2 hq cptr hc => let ⟨x, y, z⟩ := hq cptr hc; ⟨hD s2 cptr (SnDecMinX'.ofS hC2 x), y, z⟩) h

/-- **`SnPreR` (the weakest `Send` premise) over `SnDecS` with `CurRun s`.** -/
theorem SnPreR.ofCur (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (hD : ∀ s2 c, SnDecMinX' st G X H Ac s2 c → Dec s2 c)
    (h : SnPreR st ar (fun s c => SnDecS st G X H s c) H Cs OS Ac extra slot blk s a) :
    SnPreR st ar Dec H Cs OS Ac extra slot blk s a :=
  syscall.prefix.addCur hA a D Pz hU hC (Q' := SnQR st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 _ _ _ _ hC2 hq cptr hc => let ⟨x, y, z⟩ := hq cptr hc; ⟨hD s2 cptr (SnDecMinX'.ofS hC2 x), y, z⟩) h

/-- **`CaPreR` (the weakest `SysCall` premise) over `SnDecS` with `CurRun s`.** -/
theorem CaPreR.ofCur (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (hD : ∀ s2 c, SnDecMinX' st G X H Ac s2 c → Dec s2 c)
    (h : CaPreR st ar (fun s c => SnDecS st G X H s c) H Cs OS Ac extra slot s a) :
    CaPreR st ar Dec H Cs OS Ac extra slot s a :=
  syscall.prefix.addCur hA a D Pz hU hC (Q' := CaQR st ar Dec H Cs OS Ac extra slot)
    (fun s2 _ _ _ _ hC2 hq cptr hc => let ⟨x, y, z⟩ := hq cptr hc; ⟨hD s2 cptr (SnDecMinX'.ofS hC2 x), y, z⟩) h

variable (st) in
/-- **The decode premise left when `ni`, `nvm`, `rv` and `CurRun` are all start-state facts**: the label gate and the tail `X`. -/
def SnDecL (G : capability.Cap → U64 → Prop) (X : S → capability.Cap → U64 → Prop) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      G cap info.label ∧ X s cap info.label

/-- **`SnDecL` with `CurRun`, `ni`, `nvm`, `rv` at the same state gives `SnDecMinX'`.** -/
theorem SnDecMinX'.ofL {G X} {s : S} {cptr : U64} (C : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (rv : RunVcpuInv st H.tcbs s) (h : SnDecL st G X s cptr) :
    SnDecMinX' st G X H Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨g, x⟩ := h r1 cap buf info e er ec ei eb ee
  exact ⟨g, DecRest'.ofCur C ni nvm rv, x⟩

/-- **`SnPreR` over the bare label gate `SnDecL`**, given `CurRun`, `ni`, `nvm` and [J] `RunVcpuInv` at the entry's start state
(`addRv` then `addKeep`). -/
theorem SnPreR.ofCurRv (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop} {blk : Bool}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (rv : RunVcpuInv st H.tcbs s) (hD : ∀ s2 c, SnDecMinX' st G X H Ac s2 c → Dec s2 c)
    (h : SnPreR st ar (fun s c => SnDecL st G X s c) H Cs OS Ac extra slot blk s a) :
    SnPreR st ar Dec H Cs OS Ac extra slot blk s a :=
  syscall.prefix.addKeep hA a D Pz hU (Q := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      SnQR st ar (fun s c => SnDecL st G X s c) H Cs OS Ac extra slot blk s2 a2)
    (Q' := SnQR st ar Dec H Cs OS Ac extra slot blk)
    (fun s2 _ _ _ _ k hq cptr hc => let ⟨x, y, z⟩ := hq.2 cptr hc
      ⟨hD s2 cptr (SnDecMinX'.ofL (hC.of_keep k) (k.ni ni) (k.nvm nvm) hq.1 x), y, z⟩)
    (syscall.prefix.addRv hA a D Pz hU rv (fun _ _ _ _ _ rv2 hq => ⟨rv2, hq⟩) h)

/-- **`CaPreR` over the bare label gate `SnDecL`** (as `SnPreR.ofCurRv`). -/
theorem CaPreR.ofCurRv (hA : P0.ArchTotal ar) {s : S} (a : A) {G X} {Dec : S → U64 → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hU : UserOK st H.tcbs Cs H.omega H U s)
    (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (rv : RunVcpuInv st H.tcbs s) (hD : ∀ s2 c, SnDecMinX' st G X H Ac s2 c → Dec s2 c)
    (h : CaPreR st ar (fun s c => SnDecL st G X s c) H Cs OS Ac extra slot s a) :
    CaPreR st ar Dec H Cs OS Ac extra slot s a :=
  syscall.prefix.addKeep hA a D Pz hU (Q := fun s2 a2 => RunVcpuInv st H.tcbs s2 ∧
      CaQR st ar (fun s c => SnDecL st G X s c) H Cs OS Ac extra slot s2 a2)
    (Q' := CaQR st ar Dec H Cs OS Ac extra slot)
    (fun s2 _ _ _ _ k hq cptr hc => let ⟨x, y, z⟩ := hq.2 cptr hc
      ⟨hD s2 cptr (SnDecMinX'.ofL (hC.of_keep k) (k.ni ni) (k.nvm nvm) hq.1 x), y, z⟩)
    (syscall.prefix.addRv hA a D Pz hU rv (fun _ _ _ _ _ rv2 hq => ⟨rv2, hq⟩) h)

/-! ## `.entS`: two instances -/

section entS
variable {number : Std.I64} {blk : Bool}

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC3.entS (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hpre : SnPreR st ar (fun s c => SnDecS st SnArmC3 XnoneG H s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC3.entR hA a hnum D Pz (SnPreR.ofCur hA a D Pz hU hC (fun _ _ h => h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callC3.entS (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (hpre : CaPreR st ar (fun s c => SnDecS st SnArmC3 XnoneG H s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callC3.entR hA a D Pz (CaPreR.ofCur hA a D Pz hU hC (fun _ _ h => h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.sendC3.entS' (hA : P0.ArchTotal ar) {s : S} (a : A)
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (rv : RunVcpuInv st H.tcbs s)
    (hpre : SnPreR st ar (fun s c => SnDecL st SnArmC3 XnoneG s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.sendC3.entR hA a hnum D Pz (SnPreR.ofCurRv hA a D Pz hU hC ni nvm rv (fun _ _ h => h) hpre) hU

set_option maxHeartbeats 2000000 in
theorem syscall.syscall.callC3.entS' (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s) (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (rv : RunVcpuInv st H.tcbs s)
    (hpre : CaPreR st ar (fun s c => SnDecL st SnArmC3 XnoneG s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.callC3.entR hA a D Pz (CaPreR.ofCurRv hA a D Pz hU hC ni nvm rv (fun _ _ h => h) hpre) hU

end entS

end Fl4ProofsA64.P1.W7.R.ST
