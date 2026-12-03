/-
P1 (aarch64, A64-P1 completion, stage 2 (c), c3): **the faults** (frozen D4: one theorem per kernel function, from
per-state premises, with post `S1aStepR2K`).

* **`faults.handle_fault.rpw`**: from S1aCReplyW's bundle `RpW s0 s`, the fault IPC to the thread's fault-handler
  endpoint (S1aCReplyTo's `handle_timeout.rpw` with the fault slot and the thread's SC as donation), or, with no
  endpoint handler, the thread made inactive (`set_thread_state.dmdT`, the thread named: live; QueueXferA's
  `handle_fault.bxiA` inactive branch, `sts_all`).
* **`faults.handle_fault.s1a`**, **`faults.handle_timeout.s1a`**: the S1a step post (S1aCBudget's
  `S1aStepR2K.ofRpPost`).

Named premises: [P] `P0.ArchTotal`. Per-state facts: the faulting thread can block and is not inactive, the placement
`Pz`, [J] `RunVcpuInv` (as `handle_timeout.rpw`).
-/
import Fl4ProofsA64.P1.S1aCFinish

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **The fault IPC or the faulting thread's stop** (module docstring). -/
theorem faults.handle_fault.rpw (hA : P0.ArchTotal ar) {Vc' Ub' Pt' : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A) (i : U64) (f : error.Fault)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (R : RpW st H Cs OS Vc ia ie Ac s0 s)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s0))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s0) Pt')
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE)
    (hRV : RunVcpuInv st H.tcbs s) :
    faults.handle_fault st ar s a i f ⦃ s' _ => RpPost st H Cs OS Vc ia ie Ac s0 s' ⦄ := by
  have ht := hc.mem
  have h0 := R.sys.ly.h0
  have q0 := R.blk.1.choose_spec.choose_spec
  have hT := q0.tcbs
  have P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot :=
    SysPlace.ofXfer Pz R.sys.sys.stz.1.1.mdbS R.xs R.ksb
  have hx : slotIdx i layout.tcb.SLOT_FAULT_HANDLER ∈ OS :=
    hTS i ht _ (by simp [layout.tcb.SLOT_FAULT_HANDLER])
  have hs : obj.Tcb.slot i layout.tcb.SLOT_FAULT_HANDLER = ok (slotIdx i layout.tcb.SLOT_FAULT_HANDLER) := by
    simp [obj.Tcb.slot, lift, slotIdx, layout.cte.SIZE]
  have hty := (P.ty _ hx).capTy
  unfold faults.handle_fault
  rw [hs, bind_ok, capA_eq, bind_ok]
  step with obj.Tcb.sc.spec as ⟨sci, esci⟩
  unfold faults.send_fault_ipc
  refine WP.spec_bind (Pₘ := fun r : Bool × S × A => RpPost st H Cs OS Vc ia ie Ac s0 r.2.1 ∧
      (r.1 = false → r.2.1 = s)) ?_ ?_
  swap
  · rintro ⟨x, s2, a2⟩ ⟨h2, e2⟩
    simp only [uncurry_apply_pair]
    split
    · exact (WP.spec_ok _).2 h2
    rename_i hb
    have e2' : s2 = s := e2 (by simpa using hb)
    subst e2'
    obtain ⟨⟨Q3, R3, q3⟩, hB3, hX3, hS3, hSg3⟩ := id R.blk
    refine WP.spec_bind (WP.spec_and (sts_all s2 i _ Q3 R3 q3 hB3 hX3 hS3 hSg3 ht not_blocked_inactive inactive_ne
      (Or.inr hc.nb) (hX3.noref (q3.tcbs i ht) hc.nrp (fun e => hc.nb (Or.inr (Or.inl e))))
      ⟨fun c hc' p hp hm => absurd hm (q3.notQ ht hc.nq hc' hp), fun c hc' hm => absurd hm (q3.notR ht hc.nr hc'),
        fun e => absurd e hc.na⟩)
      (sched.set_thread_state.dmdT i sched.TS_INACTIVE R.blk h0 R.sym R.sys.vr ht hc.nrp)) ?_
    rintro s4 ⟨⟨h4, hB4, hX4, hS4, hSg4, -, -⟩, d4⟩
    have b4 : BK s4 := ⟨⟨Q3, R3, h4.congrX empty_congr⟩, hB4, hX4, hS4, hSg4⟩
    refine (WP.spec_ok _).2 (R.dmdK Pz.heap Pz.os hSA Pz.core0 hvr hks (fun k hk hia => ?_) d4 b4).1.post
    have e : H i = some .tcb := ht
    rw [e] at hk; cases hk
    exact R.sys.ln _ .tcb ht (LiveQ.tcb ht (Or.inl hrun)) hia
  split
  all_goals first | exact (WP.spec_ok _).2 ⟨R.post, fun _ => rfl⟩ | skip
  rename_i p b x y g gr hcx
  have hpH : H p = some .ep := by
    have := hty.1.1.1 p b x y g gr
    rw [hcx] at this; exact this rfl
  refine WP.spec_bind (spec_eq' (WP.spec_and (WP.spec_and (WP.spec_and
    (faults.set_fault.blk (U := ∅) s i f R.blk ht (fun b hb => absurd hb (Set.notMem_empty b)) hc)
    (faults.set_fault.rv s i f hT ht)) (faults.set_fault.fw s i f hT ht)) (faults.set_fault.sc s i f hT ht))) ?_
  rintro s1 ⟨-, ⟨⟨⟨b1, -, hc1⟩, rv1⟩, w1⟩, sc1⟩
  obtain ⟨R1, k1⟩ := R.dmdK (p := 0#u64) Pz.heap Pz.os hSA Pz.core0 hvr hks
    (fun k hk => by rw [h0] at hk; cases hk) (DMD.ofFld 0#u64 R.blk h0 R.sym R.sys.vr w1) b1
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot :=
    SysPlace.ofXfer Pz R1.sys.sys.stz.1.1.mdbS R1.xs R1.ksb
  have hp : ∀ k, H p = some k → ∃ z ∈ OS, NamesA (capA st s1 z) p k := fun k hk => by
    rw [hpH] at hk; cases hk
    exact ⟨_, hx, by rw [k1.capA hx, hcx]; exact names_ep⟩
  have hr1 : L.mem s1 (stA i) ≠ sched.TS_INACTIVE := by rw [(rv1 i ht).1]; exact hrun
  have hRV1 : RunVcpuInv st H.tcbs s1 := hRV.rvSt rv1
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [R1.ksb]; exact hks
  have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s1) Pt' := by rw [R1.ksb]; exact hvr
  have hdon : (sci != 0#u64) = true → L.mem s1 (scA i) ≠ 0#u64 := fun e => by
    rw [sc1, ← esci]; simpa using e
  by_cases hst1 : L.epState s1 p = 2#u64
  · refine WP.spec_bind (endpoint.send_ipc.recvS (Vc := Vc) (Vc' := Vc') (Ub := Ub') (Pt := Pt') hA a true false b g
      gr (sci != 0#u64) i p P1 b1 hSA hTS R1.sys R1.sym hpH hst1 hp hc1 hr1 hdon hRV1) fun r hh => ?_
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hh
    have carry := hh.2.2.2 hks1 hvr1
    exact (WP.spec_ok _).2 ⟨⟨hh.1, hh.2.1, hh.2.2.1, R1.xc.trans carry.1, R1.xv.trans carry.2.1, s1, R1.xs,
      R1.xv, carry.2.2, carry.2.1⟩, fun e => by cases e⟩
  · obtain ⟨⟨Q2, R2, q2⟩, -⟩ := id b1
    have hst0 : L.epState s1 p = 0#u64 ∨ L.epState s1 p = 1#u64 := by
      rcases ep_state3 q2 hpH with e0 | e0 | e0
      · exact Or.inl e0
      · exact Or.inr e0
      · exact absurd e0 hst1
    refine WP.spec_bind (endpoint.send_ipc.blockS (Vc := Vc) (Vc' := Vc') (Ub := Ub') (Pt := Pt') a true false b g gr
      (sci != 0#u64) i p P1 b1 hSA R1.sys R1.sym hpH hst0 hp (fun _ => hc1) hr1) fun r hh => ?_
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hh
    have carry := hh.2.2.2 hks1 hvr1
    exact (WP.spec_ok _).2 ⟨⟨hh.1, hh.2.1, hh.2.2.1, R1.xc.trans carry.1, R1.xv.trans carry.2.1, s1, R1.xs,
      R1.xv, Or.inl fun z hz => carry.2.2.capA hz, carry.2.1⟩, fun e => by cases e⟩

section top
variable {K : capability.Cap → Prop} {Ty : S → Prop} {Uq Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat}
  {n : U64}

/-- **`handle_fault` keeps the S1a step post** (`handle_fault.rpw`, `S1aStepR2K.ofRpPost`). -/
theorem faults.handle_fault.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (i : U64) (f : error.Fault)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    faults.handle_fault st ar s a i f ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (faults.handle_fault.rpw hA a i f Pz (RpW.start B Y h) I.del.sca I.ts hks I.del.vr hc hrun hRV)
    fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact S1aStepR2K.ofRpPost I P C Df R sep KC

/-- **`handle_timeout` keeps the S1a step post** (S1aCReplyTo's `handle_timeout.rpw`, `S1aStepR2K.ofRpPost`). -/
theorem faults.handle_timeout.s1a (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (i : U64) (f : error.Fault)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (h : BK s)
    (hks : HeapKsOff H (L.ksb s)) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s i) (hrun : L.mem s (stA i) ≠ sched.TS_INACTIVE) (hRV : RunVcpuInv st H.tcbs s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Df : DevFrAl st OS s)
    (R : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s) (KC : S1aHiK st OS Kt KLv s) :
    faults.handle_timeout st ar s a i f ⦃ s' _ => S1aStepR2K st Cs Ub Kt KLv ia ie n s' ⦄ :=
  WP.spec_mono (faults.handle_timeout.rpw hA a i f Pz (RpW.start B Y h) I.del.sca I.ts hks I.del.vr hc hrun hRV)
    fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact S1aStepR2K.ofRpPost I P C Df R sep KC

end top

end Fl4ProofsA64.P1.W7.R.ST
