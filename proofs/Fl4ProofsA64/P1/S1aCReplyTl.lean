/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 6): **the Reply's tail** (QueueReplyX's `reply_tail`).

* **`sched.postpone.dmd`**: `postpone` of the replied-to thread's SC is a `DMD p` step (QueueYield's `postpone.allF`,
  QueueFootS's `postpone.kw`, RunVcpuKeep's `postpone.fld`, MdbSigL's `K8.Foot.ofQ`, as `resume.dmd`).
* **`reply_tail.rpw`**: the tail from S1aCReplyW's bundle: the switch (MdbSigL's `possible_switch_to.dmd`), the
  postpone, or the timeout fault IPC (S1aCReplyTo's `handle_timeout.rpw`), each to `RpPost`.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (contract §5).
-/
import Fl4ProofsA64.P1.S1aCReplyTo

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`postpone` of the replied-to thread's SC is a `DMD p` step** (module docstring). -/
theorem sched.postpone.dmd (p : U64) {s : S} (i : U64) (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (r : RTail st H.tcbs Ac s i) (hrun : Runnable (L.mem s (stA i)))
    (hi0 : L.mem s (scA i) ≠ 0#u64) :
    sched.postpone st s (L.mem s (scA i)) ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  obtain ⟨hcS, htc, hcc⟩ := hX.2.2.bound i r.mem hi0
  have hm : scCoreA (L.mem s (scA i)) ∈ H.omega := hSg.sub _ (hX.1.fixW _ hcS).2
  have ht' : L.mem s (scTcbA (L.mem s (scA i))) ∈ H.tcbs := by rw [htc]; exact r.mem
  have hr0 : (L.mem s (inqA (L.mem s (scTcbA (L.mem s (scA i))))) &&& sched.Q_RELEASE) = 0#u64 := by
    rw [htc]; exact r.nr
  have hcore := q.omega _ hm
  have F := spec_all (P := fun (K : {K : U64 // K.val < 4096 ∧ K.val % 8 = 0 ∧
      (K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672)}) (s' : S) =>
      ∀ y ∈ H.tcbs, L.mem s' (wa y K.1) = L.mem s (wa y K.1))
    (WP.spec_mono (sched.postpone.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ Q R q ht' hr0
      hcore hcc) fun _ _ => trivial)
    fun K => sched.postpone.fld s _ Q R q ht' hr0 hcore hcc K.2.1 K.2.2.1
      (by have := K.2.2.2; omega) (by have := K.2.2.2; omega)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (sched.postpone.allF s _ Q R q ht' hB hX hSg hr0 hcore hcc
    (by rw [htc]; exact hrun) (by rw [htc]; exact r.na) (by rw [htc]; exact hi0) (by rw [htc]; exact r.ac hi0))
    (sched.postpone.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s _ Q R q ht' hr0 hcore hcc)) F) ?_
  rintro s' ⟨⟨⟨Q', R', q', hB', hX', hSg', f5, -⟩, f⟩, k⟩
  exact ⟨DMD.ofNone h h0 Y VR (K8.Foot.d (K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 => k ⟨K, h1, h2, h3⟩ y hy))
    (LvF.of_fr C f5), ⟨⟨Q', R', q'⟩, hB', hX', hS.fr f5, hSg'⟩⟩

set_option maxHeartbeats 8000000 in
/-- **The Reply's tail to `RpPost`** (module docstring). -/
theorem reply_tail.rpw (hA : P0.ArchTotal ar) {Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s3 : S} {a2 : A} {i ft : U64}
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (R : RpW st H Cs OS Vc ia ie Ac s0 s3)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s0))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt)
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
        else ok (s3, a2)) ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h0 := R.sys.ly.h0
  have hp0 : ∀ k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s3 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  step with obj.Tcb.sc.spec as ⟨i3, ei3⟩
  step with obj.Sc.is_null.spec as ⟨b2, eb2⟩
  split
  · exact (WP.spec_ok _).2 R.post
  rename_i hb2
  have hi0 : L.mem s3 (scA i) ≠ 0#u64 := fun e => hb2 (by rw [eb2, ei3, e]; rfl)
  subst ei3
  refine WP.spec_bind (sched.is_runnable.spec' s3 i) fun b3 hb3 => ?_
  split
  swap
  · exact (WP.spec_ok _).2 R.post
  rename_i hb3t
  have hrun := hb3 hb3t
  have PP : (do
      let s4 ← sched.postpone st s3 (L.mem s3 (scA i))
      ok (s4, a2)) ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ :=
    WP.spec_bind (sched.postpone.dmd 0#u64 i R.blk h0 R.sym R.sys.vr r hrun hi0) fun s4 ⟨d4, b4⟩ =>
      (WP.spec_ok _).2 (R.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks hp0 d4 b4).1.post
  have TO : ∀ badge : U64, faults.handle_timeout st ar s3 a2 i (error.Fault.Timeout badge) ⦃ s' _ =>
      RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ := fun badge =>
    faults.handle_timeout.rpw hA a2 i _ Pz R hSA hTS hks hvr r.cb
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
        ok (s4, a2)) ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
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
        fun s4 ⟨d4, b4⟩ => (WP.spec_ok _).2 (R.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks hp0 d4 b4).1.post
    · exact VT
  · exact VT

end Fl4ProofsA64.P1.W7.R.ST
