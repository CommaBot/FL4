/-
P1 (aarch64, A64-P1 Wave-14 slot 2, T2): **the Reply walk with `VKeep` and `IrqN`, part 1: the tail** (prefix `rpwvm_`).

* **`RpWI.dmd`**: a `DMD p` step keeps `RpWI` (`RpW.dmdK`, `VKeep.dmdS`, `IrqN.ofK`), with the `OS` words kept.
* **`RpWI.toPI`**: an `RpWI` walk is an `RpPI` post (no transfer: `RpW.post`).
* **`reply_tail.rpwv`**: S1aCReplyTl's `reply_tail.rpw` over `RpWI` (the `DMD` steps by `RpWI.dmd`, the timeout fault by
  S1aEntryRpWVD's `handle_timeout.rpwv`), post `RpPI`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5). New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVD
import Fl4ProofsA64.P1.S1aCReplyTl

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A `DMD p` step keeps `RpWI`** (`RpWV.dmd`'s walk with `IrqN.ofK`), the `OS` words kept. -/
theorem RpWI.dmd {Uq : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop} {p : U64} {s0 s s' : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : RpWI st H Cs OS Vc ia ie Ac s0 s)
    (hp : ∀ k, H p = some k → ¬ (ia ≤ p.val ∧ p.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) p k)
    (d : DMD st H Cs p s s') (b : BK s') : RpWI st H Cs OS Vc ia ie Ac s0 s' ∧ OSKeep st OS s s' := by
  obtain ⟨R', k⟩ := W.1.1.dmdK I.del.heap I.del.os I.del.sca hc0 I.del.vr hks hp d b
  exact ⟨⟨⟨R', W.1.2.trans (VKeep.dmdS I W.1.2 W.1.1.blk d)⟩, IrqN.ofK I W.1.1.ksb d.w.1 W.2 k⟩, k⟩

/-- **An `RpWI` walk is an `RpPI` post** (no transfer). -/
theorem RpWI.toPI {s0 s : S} (W : RpWI st H Cs OS Vc ia ie Ac s0 s) : RpPI st H Cs OS Vc ia ie Ac s0 s :=
  ⟨W.1.1.post, W.1.2, W.2⟩

set_option maxHeartbeats 8000000 in
/-- **The tail of a Reply** (module docstring). -/
theorem reply_tail.rpwv (hA : P0.ArchTotal ar) {Uq : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s3 : S} {a2 : A} {i ft : U64}
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hks : HeapKsOff H (L.ksb s0)) (W : RpWI st H Cs OS Vc ia ie Ac s0 s3)
    (r : RTail st H.tcbs Ac s3 i) (hRV : RunVcpuInv st H.tcbs s3) :
    (do
      let i3 ← obj.Tcb.sc st i s3
      let b2 ← obj.Sc.is_null i3
      if b2 then ok (s3, a2)
      else
        let b3 ← sched.is_runnable st s3 i
        if b3 then
          let b4 ← sporadic.ready st s3 i3
          if b4 then
            let b5 ← sporadic.sufficient st ar s3 a2 i3 0#u64
            if b5 then
              let s4 ← sched.possible_switch_to st s3 i
              ok (s4, a2)
            else
              let b6 ← faults.valid_timeout_handler st s3 i
              if b6 then
                if ft != fl4_abi.consts.fault.Timeout then
                  let badge ← obj.Sc.badge st i3 s3
                  faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge)
                else
                  let s4 ← sched.postpone st s3 i3
                  ok (s4, a2)
              else
                let s4 ← sched.postpone st s3 i3
                ok (s4, a2)
          else
            let b5 ← faults.valid_timeout_handler st s3 i
            if b5 then
              if ft != fl4_abi.consts.fault.Timeout then
                let badge ← obj.Sc.badge st i3 s3
                faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge)
              else
                let s4 ← sched.postpone st s3 i3
                ok (s4, a2)
            else
              let s4 ← sched.postpone st s3 i3
              ok (s4, a2)
        else ok (s3, a2)) ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have R := W.1.1
  have h0 := R.sys.ly.h0
  have hp0 : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s3 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  step with obj.Tcb.sc.spec as ⟨i3, ei3⟩
  step with obj.Sc.is_null.spec as ⟨b2, eb2⟩
  split
  · exact (WP.spec_ok _).2 W.toPI
  rename_i hb2
  have hi0 : L.mem s3 (scA i) ≠ 0#u64 := fun e => hb2 (by rw [eb2, ei3, e]; rfl)
  subst ei3
  refine WP.spec_bind (sched.is_runnable.spec' s3 i) fun b3 hb3 => ?_
  split
  swap
  · exact (WP.spec_ok _).2 W.toPI
  rename_i hb3t
  have hrun := hb3 hb3t
  have PP : (do
      let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
      ok (s4, a2)) ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s0 s' ⦄ :=
    WP.spec_bind (sched.postpone.dmd 0#u64 i R.blk h0 R.sym R.sys.vr r hrun hi0) fun s4 ⟨d4, b4⟩ =>
      (WP.spec_ok _).2 (RpWI.dmd I Pz.core0 hks W hp0 d4 b4).1.toPI
  have TO : ∀ badge : U64, faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge) ⦃ s' _ =>
      RpPI st H Cs OS Vc ia ie Ac s0 s' ⦄ := fun badge =>
    faults.handle_timeout.rpwv hA a2 i _ Pz W.1 I hks W.2 r.cb
      (fun e => not_runnable_inactive (e ▸ hrun)) hRV
  have VT : (do
      let b6 ← faults.valid_timeout_handler st s3 i
      if b6 then
        if ft != fl4_abi.consts.fault.Timeout then
          let badge ← obj.Sc.badge st (L.mem s3 (scA i)) s3
          faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge)
        else
          let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
          ok (s4, a2)
      else
        let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
        ok (s4, a2)) ⦃ s' _ => RpPI st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
    refine WP.spec_bind (P0.faults.valid_timeout_handler.p0 st s3 i hS) fun b6 _ => ?_
    split
    · split
      · exact WP.spec_bind (P0.obj.Sc.badge.p0 st _ s3 hS) fun badge _ => TO badge
      · exact PP
    · exact PP
  refine WP.spec_bind (sporadic.ready.spec s3 _) fun b4 _ => ?_
  split
  · refine WP.spec_bind (sporadic.sufficient.ok hA s3 a2 _ 0#u64) fun b5 _ => ?_
    split
    · exact WP.spec_bind (sched.possible_switch_to.dmd 0#u64 i R.blk h0 R.sym R.sys.vr r.mem hrun r.ac)
        fun s4 ⟨d4, b4⟩ => (WP.spec_ok _).2 (RpWI.dmd I Pz.core0 hks W hp0 d4 b4).1.toPI
    · exact VT
  · exact VT

end Fl4ProofsA64.P1.W7.R.ST
