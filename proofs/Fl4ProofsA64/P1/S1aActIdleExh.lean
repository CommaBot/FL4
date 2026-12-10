import Fl4ProofsA64.P1.S1aActIntrExh

/-!
P1 (aarch64, Wave 32 slot 2): **the interrupt entry with an insufficient budget when the current thread is the idle thread.**

An exit state can have the idle thread as the current thread (`schedule` found nothing to run); the next kernel entry is then an interrupt.
`S1aActIntrExh`'s `exh.entD` / `exh.exitX` need `idle ≠ cur`, because `check_budget.exh` goes through `CanBlock` (which says the thread is not the
idle thread) and `CurRun` (guarded by `idle ≠ cur`).

* **`IdleSk s`** (`[S]`, below): when idle is current, its `STATE` is not runnable and the current SC is its `SC` field.
* **`sched.charge_budget.exhI`**, **`sched.check_budget.exhI`**: with `idle = cur` and `IdleSk`, `charge_budget` runs `charge_budget.part1`
  (which charges `cur_sc`, or skips the accounting for `idle_sc`) and `is_schedulable idle` is false (the thread is not runnable), so there is no
  `end_timeslice`. The chain keeps its `RpPI` form; `SchedAct` is vacuous at `idle = cur`.
* **`syscall.handle_interrupt_entry.exhI.entD`** / **`.exitX`**: as `exh.entD` / `exh.exitX` with `idle = cur` in place of `idle ≠ cur`.

**`[S]` `IdleSk`.** Premise of the new entry (per run, at the state after `update_timestamp`): *we believe it is an invariant but did not prove that
every entry keeps it.* Two facts: (a) the idle thread is never runnable (`boot.rs` gives it `TS_IDLE`; the only writers of a `STATE` word are
`set_thread_state` calls, ≈ 80 of them); (b) when idle is current, `CUR_SC` is the idle thread's `SC` (`switch_sched_context` at the end of every
`schedule`). Making (a) a chain invariant needs "no capability names the idle TCB" for the whole capability table (`CapOK` gives `Thread ptr ∈ T`,
and the idle TCB is in `T`), the `tcb.decode` invocations being the writers that can reach it; the chain has only `BoundInv.idleNB` (idle not
blocked) and `BoundInv.idle` (its `SC` field is non-null). That is the work to do to turn `IdleSk` into a proved invariant.
Satisfiable: at any state with `idle ≠ cur` the implication holds trivially (`idleSk_of_ne`); at `idle = cur` the boot state gives both facts
(`boot_idleSk`, S1aActIdleWit).

**Why not unreachable.** With `idle = cur`, `update_timestamp` adds the elapsed time to `CONSUMED`, and only `charge_budget` resets it (and
only after `check_budget` failed); the idle SC's refill is finite (`boot.rs: configure_sched_context(idle, isc, max_ticks)`), so after the idle
thread has run longer than `max_ticks`, `BudgetSuff` fails at the next interrupt.

**Not covered**: the syscall entries from an idle current thread (a syscall needs a user thread: `S1aRun`'s user step has `idle ≠ cur`).
[P] `P0.ArchTotal`, [J] `RunVcpuInv`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

variable (st) in
/-- **`[S]` The idle thread as the current thread** (module docstring). -/
def IdleSk (s : S) : Prop :=
  L.idleW s = L.curW s → ¬ Runnable (L.mem s (stA (L.idleW s))) ∧ L.cscW s = L.mem s (scA (L.idleW s))

/-- `SchedAct` holds at a state whose current thread is the idle thread. -/
theorem SchedAct.ofIdle {s : S} (h : L.idleW s = L.curW s) : SchedAct st s := fun _ hn => absurd h hn

set_option maxHeartbeats 16000000 in
/-- **`charge_budget` with the idle thread current** (module docstring). -/
theorem sched.charge_budget.exhI (hA : P0.ArchTotal ar) {s : S} (a : A) (used : U64) (cto : Bool)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (hid : L.idleW s = L.curW s) (hsk : IdleSk st s) (hRV : RunVcpuInv st H.tcbs s)
    (hc0 : 0#u64 ∈ Cs) :
    sched.charge_budget st ar s a used cto ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s s' ∧
      RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ⦄ := by
  have h0 := B.ly.h0
  have hcT : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  obtain ⟨hnr, hcs⟩ := hsk hid
  have hT' : L.idleW s ∈ H.tcbs := by rw [hid]; exact hcT
  have hcA : L.cscW s ∈ Ac := by
    rw [hcs]; exact h.2.1.sact _ hT' (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h.2.1.idle
  have hp0 : ∀ {s1 : S} k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  have W0 : RpWV st H Cs OS Vc ia ie Ac s s := RpWV.start B Y h
  have P0' : RpPI st H Cs OS Vc ia ie Ac s s := ⟨W0.1.post, W0.2, I.irq⟩
  refine sched.charge_budget.part1 (Φ := fun s' _ => RpPI st H Cs OS Vc ia ie Ac s s' ∧
      RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s)
    (F := 3672#u64) hA a used cto h h0 Y B.vr hcA (by simp) (by simp) fun s3 b3 d ea ec ecs f rv => ?_
  have P3 := RpPI.dmd I hc0 hks P0' hp0 d b3
  have hRV3 : RunVcpuInv st H.tcbs s3 := hRV.keep (fun y hy => (f y hy).2.1) rv
  step with sched.cur_thread.spec as ⟨ct, ct_post⟩
  have e2 : ct = L.curW s3 := ct_post
  subst e2
  step with sched.is_schedulable.spec' as ⟨b1, b1_post⟩
  split
  · rename_i hb1
    obtain ⟨hrun, -⟩ := b1_post hb1
    have est : L.mem s3 (stA (L.curW s3)) = L.mem s (stA (L.idleW s)) := by rw [ec, ← hid]; exact (f _ hT').2.1
    exact absurd (est ▸ hrun) hnr
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨P3, hRV3, ec, d.idle⟩

set_option maxHeartbeats 16000000 in
/-- **Without `BudgetSuff`, `check_budget` with the idle thread current returns false** (module docstring). -/
theorem sched.check_budget.exhI (hA : P0.ArchTotal ar) {s : S} (a : A)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (hid : L.idleW s = L.curW s) (hsk : IdleSk st s) (hRV : RunVcpuInv st H.tcbs s)
    (hc0 : 0#u64 ∈ Cs) (hx : ¬ BudgetSuff st ar s a) :
    sched.check_budget st ar s a ⦃ r s' _ => r = false ∧ RpPI st H Cs OS Vc ia ie Ac s s' ∧
      RunVcpuInv st H.tcbs s' ∧ L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ⦄ := by
  unfold sched.check_budget
  obtain ⟨sc, esc, -⟩ := specEx (sched.cur_sc.spec (st := st) s)
  obtain ⟨c, ec', -⟩ := specEx (sched.consumed.spec (st := st) s)
  rw [esc, bind_ok, ec', bind_ok]
  obtain ⟨b, eb, -⟩ := specEx (sporadic.sufficient.ok (st := st) hA s a sc c)
  have hbf : b = false := by
    cases b
    · rfl
    exact absurd ⟨sc, c, esc, ec', eb⟩ hx
  rw [eb, bind_ok, hbf]
  simp only [Bool.false_eq_true, if_false]
  refine WP.spec_bind (sched.charge_budget.exhI hA a c true I B Y h hks hid hsk hRV hc0) ?_
  rintro ⟨s1, a1⟩ P
  simp only [WP.uncurry'_pair] at P
  exact (WP.spec_ok _).2 ⟨rfl, P⟩

set_option maxHeartbeats 16000000 in
/-- **The interrupt entry with an insufficient budget and the idle thread current, with the exit chain** (module docstring). -/
theorem syscall.handle_interrupt_entry.exhI.entD (hA : P0.ArchTotal ar) {s : S} (a : A) (irq : U64) (D : CD Ub s)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hid : L.idleW s = L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧ IdleSk st s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  unfold syscall.handle_interrupt_entry
  refine WP.spec_bind (WP.spec_and (WP.spec_and (WP.spec_and (sched.update_timestamp.chainDK hA a D) hpre)
    (sched.update_timestamp.schedAct hA a D (SchedAct.ofIdle hid))) (sched.update_timestamp.curKeep hA a D)) ?_
  rintro ⟨s1, a1⟩ h1
  simp only [WP.uncurry'_pair] at h1
  obtain ⟨⟨⟨⟨Ub1, hs1, D1, k1⟩, hx, Pz, hRV1, hsk⟩, hsA1⟩, ck⟩ := h1
  have hid1 : L.idleW s1 = L.curW s1 := by rw [ck.1, ck.2.1]; exact hid
  refine WP.spec_bind (sched.check_budget.exhI hA a1 D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hks hid1 hsk hRV1 D1.ch.hc0 hx) ?_
  rintro ⟨b, s2, a2⟩ h2
  simp only [WP.uncurry'_pair] at h2
  obtain ⟨-, P2, hRV2, ec2, ei2⟩ := h2
  have hsA2 : SchedAct st s2 := SchedAct.ofIdle (by rw [ei2, ec2]; exact hid1)
  obtain ⟨Ub2, hs2, D2⟩ := S1aChainD.ofRpPI D1 P2
  have Pz2 := SysPlace.ofXfer2 Pz P2.1.1.sys.stz.1.1.mdbS P2.1.2.2.2.2.2 (RpPI.ksb P2)
  refine WP.spec_bind (WP.spec_and (WP.spec_and (interrupt.handle_interrupt.chainDK hA a2 irq D2 Pz2 hRV2)
    (interrupt.handle_interrupt.rvi hA a2 irq D2.I D2.ch.sys D2.ch.sym D2.ch.blk D2.ch.hks Pz2 hRV2))
    (interrupt.handle_interrupt.schedAct hA a2 irq D2.I D2.ch.sys D2.ch.sym D2.ch.blk D2.ch.hks Pz2 hRV2 hsA2)) ?_
  rintro ⟨s3, a3⟩ h3
  simp only [WP.uncurry'_pair] at h3
  obtain ⟨⟨⟨Ub3, hs3, D3, k3⟩, hRV3⟩, hsA3⟩ := h3
  exact WP.spec_mono (finish.entDK hA a3 D3 hRV3 hsA3 hU (k3.trans ((RpPI.ksb P2).trans k1))) fun r hr => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    obtain ⟨h1, Ac', Ub', hsub, c⟩ := hr
    exact ⟨h1, Ac', Ub', fun x hx => hs1 (hs2 (hs3 (hsub hx))), c⟩

/-- **The same from an exit state whose current thread is the idle thread** (module docstring). -/
theorem syscall.handle_interrupt_entry.exhI.exitX (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (E : S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s)
    (hid : L.idleW s = L.curW s)
    (hpre : sched.update_timestamp st ar s a ⦃ s1 a1 => ¬ BudgetSuff st ar s1 a1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ∧ IdleSk st s1 ⦄) :
    syscall.handle_interrupt_entry st ar s a irq ⦃ s' _ => S1aExitState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty s' ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, hSE, -, -, -⟩ := E
  refine WP.spec_mono (syscall.handle_interrupt_entry.exhI.entD hA a irq D hSE.2.2.2.2.1 hid hpre) fun r h => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  exact S1aExitState.ofEntD h

end Fl4ProofsA64.P1.W7.R.ST
