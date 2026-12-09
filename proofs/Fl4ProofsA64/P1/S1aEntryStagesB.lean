/-
P1 (aarch64, A64-P1 entry composition, E3): **the time stages and the interrupt over the chain with the deletion inputs**.

* **`DelIn.ofKeepV`**: `DelIn.ofSW`'s construction from a keep post `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ OSKeep` and a `VKeep` (the stages whose
  lemmas end in the keep tuple, not in a walk bundle).
* **`sched.update_timestamp.chainD`** (`VKeep` by `VKeep.ofDfW` over the `{40}` footprint of `keepS`), **`sched.commit_time.chainD`** (a `DMD 0` step:
  `SW.dmd0`), **`interrupt.handle_interrupt.chainD`** (`handle_interrupt.sw` already ends in `SW`).
Named premises: [P] `P0.ArchTotal`; per-state facts as the stage theorems (`SysPlace`, `RunVcpuInv` for the interrupt). No new [J]/[W]/`Ty`.
**Not here** (see the report): `handle_recv`, `handle_fault`, `complete_run`, `handle_vgic_maintenance`, `handle_vppi_event` and `end_timeslice`'s timeout
path end in `RpPost`/`S1aStepR2K` closers, which export no `VKeep`; a chain with `DelIn` across them needs their proofs re-stated with the chain closer.
-/
import Fl4ProofsA64.P1.S1aEntryStagesA
import Fl4ProofsA64.P1.S1aCIrq

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add

/-- **`DelIn` after a keep step with `VKeep`** (module docstring). -/
theorem DelIn.ofKeepV {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (d : ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s ∧ ArmVsK st H OS Vc s0 s ∧ OSKeep st OS s0 s)
    (vk : VKeep st H.tcbs Vc s0 s) : DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := d.2.2.1.1
  have vs : VsKeep st (L.ksb s0) Pt s0 s := d.2.2.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keep vk
      ty := I.tyk s0 s I.ty vs
      irq := ?_
      vcc := d.1.2.2.2.1 I.vcc
      fu := I.fu.keepO d.2.2.2 }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk
  · rw [hk]; exact I.irq.oka I.del.irq (OKA.of_osk d.2.2.2)

set_option maxHeartbeats 8000000 in
/-- **`update_timestamp` maps a chain state with `DelIn` to one.** -/
theorem sched.update_timestamp.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    sched.update_timestamp st ar s a ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have C := D.ch
  obtain ⟨Q, R, q⟩ := id C.blk.1
  have e40 : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
  refine WP.spec_mono (WP.spec_and
    (sched.update_timestamp.keepS (Vc := Vc) hA a C.sys C.sym C.blk C.del.heap C.del.os C.hc0 C.del.vr C.del.wu)
    (sched.update_timestamp.w hA s a (q.nodes _ q.cur))) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨d, blk'⟩, w⟩ := hh
  have Dw : ∀ b, PPW st s b → DfW st H.tcbs Cs H.frame H.scBits {40} s b := by
    rintro b (rfl | rfl | rfl)
    · exact Or.inr ⟨layout.ks.WORK_UNITS, by rw [e40]; rfl, by rw [e40]; omega, by rw [e40], rfl⟩
    · unfold LawfulStore.nodeA
      exact Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CUR_TIME, by simp [layout.node.CUR_TIME],
        by simp [layout.node.CUR_TIME], rfl⟩))
    · unfold LawfulStore.nodeA
      exact Or.inl (Or.inr (Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by simp [layout.node.CONSUMED],
        by simp [layout.node.CONSUMED], rfl⟩))
  have vk : VKeep st H.tcbs Vc s s' :=
    VKeep.ofDfW C.blk C.del.os C.del.vc C.del.sca D.I.vty C.sys.ly.kslo (w.mono Dw)
  obtain ⟨Ub', hs, c⟩ := C.ofKeep d blk'
  exact ⟨Ub', hs, ⟨c, D.I.ofKeepV d vk⟩⟩

set_option maxHeartbeats 8000000 in
/-- **`commit_time` maps a chain state with `DelIn` to one** (a `DMD 0` step, as `commit_time.keepS`). -/
theorem sched.commit_time.chainD (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s) :
    sched.commit_time st ar s a ⦃ s' => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have C := D.ch
  have h := C.blk
  have h0 := C.sys.ly.h0
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hO' := hX.1
  have hc : L.cscW s ∈ H.scs := hX.2.2.cur
  have hN' := q.nodes _ q.cur
  obtain ⟨hP, hz⟩ := hO'.sc _ hc
  have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have aC : Aligned (L.nodeA s layout.node.CONSUMED) := nodeAt_aligned hN' (by rw [cnv]; omega) (by rw [cnv])
  have oC : Outside (L.nodeA s layout.node.CONSUMED) (L.cscW s) (H.scBits (L.cscW s)) :=
    node_out_place (fun b hb hin => hO'.scW _ hc b hb hin) q.omega q.cur hN' (by rw [cnv]; omega) (by rw [cnv])
  refine WP.spec_mono (WP.spec_and (sched.commit_time.fr hA a (hS.all _ hc).1 rfl aC oC)
    (sched.commit_time.blk hA a h)) fun s' ⟨hw, hb⟩ => ?_
  have d : DMD st H Cs 0#u64 s s' := DMD.ofNSc h h0 C.sym C.sys.vr (hw.1.mono fun b hb => by
    rcases hb with (hr | e) | e
    · have hv80 := hr.1
      exact NScW.ofSC hc hP hz hr.inSC ⟨by omega, by omega, by omega, by omega, fun e => absurd e (by omega)⟩
    · rw [e]
      exact NScW.ofSCo hc hP hz (by simp [layout.sc.CONSUMED])
        ⟨by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED], by simp [layout.sc.CONSUMED],
          by simp [layout.sc.CONSUMED], fun e => absurd e (by simp [layout.sc.CONSUMED])⟩
    · exact Or.inl ⟨L.cpu s, q.cur, layout.node.CONSUMED, by rw [cnv]; omega, by rw [cnv], by rw [cnv]; omega,
        fun _ => by rw [cnv]; omega, e⟩)
  exact D.ofSW (SW.dmd0 D.I C.hc0 C.hks (SW.start C.sys C.sym C.blk) d hb.1)

/-- **`handle_interrupt` maps a chain state with `DelIn` to one** (`handle_interrupt.sw` ends in `SW`). -/
theorem interrupt.handle_interrupt.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (irq : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hRV : RunVcpuInv st H.tcbs s) :
    interrupt.handle_interrupt st ar s a irq ⦃ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ :=
  WP.spec_mono (interrupt.handle_interrupt.sw hA a irq D.I D.ch.sys D.ch.sym D.ch.blk D.ch.hks Pz hRV) fun r W => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at W ⊢
    exact D.ofSW W

end Fl4ProofsA64.P1.W7.R.ST
