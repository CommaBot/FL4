import Fl4ProofsA64.P1.S1aActArm
import Fl4ProofsA64.P1.S1aSysPlaceCp2
/-!
P1 (aarch64, A64-P1 Wave-28 slot 2): **`SchedAct` through the Domain cap's `decode_invocation` arm**.

* **`obj.ks_set.schedAct`**, **`sched.set_dom_sched.schedAct`**: a state-block word is in `Ω`, outside every TCB and node
  (`SchedAct.wrOut`).
* **`domain.decode.schedAct`** / **`syscall.decode_invocation.domainAct`**: every arm of `domain::decode` keeps `SchedAct`: SetSet
  (the stall, the restart, `set_domain.schedAct`), ScheduleConfigure (the restart, `set_dom_sched`), ScheduleSetStart (the
  restart, three state-block words, `reschedule_required`), and the error leaves (no write).

* **`SchedAct.capw`**, **`syscall.decode_invocation.cnode4Act`** (and `cnodeCpAct` for `Copy` / `Mint`): the CNode `Copy` / `Mint` /
  `Move` / `Mutate` arm keeps `SchedAct` (the restart by `set_thread_state.schedAct`, then the `insert_with_cap` / `move_cap`
  footprint `CapW` keeps action / current / idle / fields).

* **`tcb.decode_set_priority.schedAct`**, **`tcb.decode.prioAct`**, **`syscall.decode_invocation.prioAct`**: TCB `SetPriority` /
  `SetMCPriority` (the stall, the restart, then `set_priority.schedAct` or the `MCP` field write by `wrTcb`).

Premises: `DecPre` (as `domain.decode.dfK`), `SchedAct s`; for the TCB arms also the existing arm premises `hmcp` (every `MCP` field `< 256`)
and `hcs` (the caller has a scheduling context), as in `tcb.decode_set_priority.prioDM`. No new `[J]`/`[P]`/`[W]`/`[S]` premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}
variable {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat}
variable {A : Type _} {ar : machine.Arch A}

/-- **A state-block word write keeps `BlkOK` and `SchedAct`.** -/
theorem obj.ks_set.schedAct (s : S) (o v : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ho : o.val < 223488)
    (h8 : o.val % 8 = 0) (hs : SchedAct st s) :
    obj.ks_set st s o v ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (obj.ks_set.blk s o v h ho h8) (obj.ks_set.spec s o v)) ?_
  rintro s' ⟨⟨h', -⟩, e⟩
  subst e
  have q := h.1.choose_spec.choose_spec
  exact ⟨h', hs.wrOut q.tcbs q.curT (q.nodes _ q.cur) q.cur (q.omega _ (h.2.2.2.2.ksΩ o ho h8))⟩

/-- **`set_dom_sched` at index 0 keeps `SchedAct`.** -/
theorem sched.set_dom_sched.schedAct (s : S) (i d du : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hi : i.val < 1) (hs : SchedAct st s) :
    sched.set_dom_sched st s i d du ⦃ s' => SchedAct st s' ⦄ := by
  have hi0 : i = 0#u64 := UScalar.eq_of_val_eq (by simp; omega)
  subst hi0
  unfold sched.set_dom_sched layout.ks.DOM_SCHEDULE
  simp only [lift, bind_ok, layout.WORD]
  step as ⟨w, hw⟩
  have o1 : (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul 0#u64 16#u64)).val = 192 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hw]
  have o2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add w (core.num.U64.wrapping_mul 0#u64 16#u64))
      8#u64).val = 200 := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, hw]
  refine WP.spec_bind (obj.ks_set.schedAct s _ d h (by rw [o1]; omega) (by rw [o1]) hs) fun s1 ⟨b1, hs1⟩ => ?_
  exact WP.spec_mono (obj.ks_set.schedAct s1 _ du b1 (by rw [o2]; omega) (by rw [o2]) hs1) fun s2 ⟨_, h2⟩ => h2

set_option maxHeartbeats 4000000 in
/-- **`domain::decode` keeps `SchedAct`** (every arm; the shape of `domain.decode.dfK`). -/
theorem domain.decode.schedAct (hA : P0.ArchTotal ar) (s : S) (a : A) (lbl len buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (hs : SchedAct st s) :
    domain.decode st ar s a lbl len buf extra ⦃ r => SchedAct st r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h := D.bxi
  have hct : L.curW s ∈ H.tcbs := h.1.choose_spec.choose_spec.curT
  have R0 : SchedAct st s := hs
  have Er : ∀ e : error.SysError, (ok ((core.result.Result.Err (error.Exc.Sys e) : core.result.Result Unit error.Exc),
      s, a) : Result _) ⦃ r => SchedAct st r.2.1 ⦄ := fun _ => (WP.spec_ok _).2 hs
  have RS : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s2 =>
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧ SchedAct st s2 ⦄ := by
    obtain ⟨Q0, R1, q0⟩ := h.1
    exact WP.spec_mono (WP.spec_and (sched.set_thread_state.dfR s (L.curW s) h.blk hct D.run)
      (sched.set_thread_state.schedAct s (L.curW s) sched.TS_RESTART q0 hct hs)) fun _ ⟨⟨h2, _, _⟩, hs2⟩ => ⟨h2, hs2⟩
  unfold domain.decode
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  clear ect
  simp only [error.illegal, error.truncated, error.invalid_arg, error.range, bind_ok]
  by_cases hl1 : lbl = fl4_abi.label.DomainSetSet
  · have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
    rw [if_pos hl1]
    split <;> [exact Er _; refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dom _ => ?_]
    split <;> [exact Er _; refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_]
    simp only [obj.Slot.is_null, bind_ok]
    split <;> [exact Er _; rename_i h0]
    refine WP.spec_bind (D.extra s (WritesIn.refl _ _) sl (hsl ▸ List.getElem_mem hl0) (by simpa using h0))
      fun c hc => ?_
    cases c <;> first | exact Er _ | skip
    rename_i ptr
    have hpT : ptr ∈ H.tcbs := hc.2.1 ptr rfl
    dsimp only
    refine WP.spec_bind (smp.remote_tcb_stall.schedAct hA s a ptr h hs) ?_
    rintro ⟨s1, a1⟩ ⟨hs1, h1, ec1, es1⟩
    try simp only [WP.uncurry'_pair]
    have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by rw [es1]; exact D.run
    obtain ⟨Q1, R1, q1⟩ := h1.1
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.blk hct run1)
      (sched.set_thread_state.schedAct s1 (L.curW s) sched.TS_RESTART q1 hct hs1)) fun s2 ⟨⟨h2, _, _⟩, hs2⟩ => ?_
    exact WP.spec_bind (sched.set_domain.schedAct s2 ptr dom h2 hpT hs2) fun s3 hs3 => (WP.spec_ok _).2 hs3
  rw [if_neg hl1]
  have CF : ∀ index dom du : U64, index.val < 1 → (do
      let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
      let s2 ← sched.set_dom_sched st s1 index dom du
      ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a)) ⦃ r =>
        SchedAct st r.2.1 ⦄ := fun index dom du hi =>
    WP.spec_bind RS fun s2 ⟨h2, hs2⟩ =>
      WP.spec_bind (sched.set_dom_sched.schedAct s2 index dom du h2 hi hs2) fun s3 hs3 =>
        (WP.spec_ok _).2 hs3
  by_cases hl2 : lbl = fl4_abi.label.DomainScheduleConfigure
  · rw [if_pos hl2]
    split
    · exact Er _
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun index _ => ?_
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dom _ => ?_
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun du _ => ?_
    simp only [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    step as ⟨i, hi⟩
    split
    · step*
      all_goals first | exact Er _ | exact (WP.spec_ok _).2 R0
    rename_i hix
    have hix' : index.val < 1 := by simp at hix hi; omega
    split
    · step as ⟨i1, _⟩
      exact R0
    unfold domain.MAX_DURATION
    step as ⟨m1, _⟩
    step as ⟨m2, _⟩
    repeat' first
      | exact Er _
      | exact (WP.spec_ok _).2 R0
      | exact CF _ _ _ hix'
      | refine WP.spec_bind (P0.obj.ks_get.p0 st s _ hS) fun _ _ => ?_
      | split
      | step
  rw [if_neg hl2]
  by_cases hl3 : lbl = fl4_abi.label.DomainScheduleSetStart
  · rw [if_pos hl3]
    split
    · exact Er _
    refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun index _ => ?_
    simp only [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    split
    · step as ⟨i, _⟩
      exact R0
    refine WP.spec_bind (sched.dom_sched_duration.spec s index) fun i _ => ?_
    split
    · exact Er _
    refine WP.spec_bind RS fun s2 ⟨h2, hs2⟩ => ?_
    refine WP.spec_bind (obj.ks_set.schedAct s2 _ index h2 (by simp [layout.ks.DOM_SCHED_START])
      (by simp [layout.ks.DOM_SCHED_START]) hs2) fun s3 ⟨h3, hs3⟩ => ?_
    refine WP.spec_bind (obj.ks_set.schedAct s3 _ 0#u64 h3 (by simp [layout.ks.DOMAIN_TIME])
      (by simp [layout.ks.DOMAIN_TIME]) hs3) fun s4 ⟨h4, hs4⟩ => ?_
    step as ⟨i1, _⟩
    refine WP.spec_bind (obj.ks_set.schedAct s4 _ i1 h4 (by simp [layout.ks.DOM_SCHED_IDX])
      (by simp [layout.ks.DOM_SCHED_IDX]) hs4) fun s5 ⟨h5, hs5⟩ => ?_
    obtain ⟨Q5, R5, q5⟩ := h5.1
    refine WP.spec_bind (sched.reschedule_required.schedAct s5 Q5 R5 q5 h5.2.1 h5.2.2.2.2) fun s6 hs6 => ?_
    exact (WP.spec_ok _).2 hs6
  rw [if_neg hl3]
  exact Er _

/-- **The Domain cap's arm of `decode_invocation` keeps `SchedAct`.** -/
theorem syscall.decode_invocation.domainAct (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .Domain extra)
    (hs : SchedAct st s) (a : A) (lbl len slot : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .Domain blk call don fp buf extra ⦃ r s' _ =>
      SchedAct st s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr hs
  · exact WP.spec_mono (domain.decode.schedAct hA s a lbl len buf extra D hs) fun r d => by
      obtain ⟨r, s', a'⟩ := r
      exact d

/-- **A `CapW` footprint keeps `SchedAct`** (`W7.blk_of_capw`: action, current, idle, fields from offset 224). -/
theorem SchedAct.capw {s s' : S} {B : U64 → Prop} (hs : SchedAct st s)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hw : WritesIn st s s' B) (hB : ∀ b, B b → W7.CapW T Ω Sg b) :
    SchedAct st s' := by
  obtain ⟨-, -, ec, -, ea, f, nd, -⟩ := W7.blk_of_capw h hw hB
  have q := h.1.choose_spec.choose_spec
  have hct : L.curW s ∈ T := q.curT
  have ei : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW; rw [hw.2.1, nodeAt_of_ksb hw.1]
    exact nd _ q.cur _ (by rw [idle8]; omega) (by rw [idle8])
  refine hs.keep' (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq, f _ hct 3328#u64 (by simp) (by simp) (by simp), ← stA_eq]
  · rw [inqA_eq, f _ hct 3592#u64 (by simp) (by simp) (by simp), ← inqA_eq]

/-- **The CNode `Copy` / `Mint` / `Move` / `Mutate` arm of `decode_invocation` keeps `SchedAct`.** -/
theorem syscall.decode_invocation.cnode4Act {OS : Set U64} {ia ie : Nat} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hcap : obj.Slot.cap st slot s = ok cap) (hs : SchedAct st s)
    (a : A) {lbl : U64} (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := D.bxi.blk
  have hm : MdbST st OS s := B.sys.stz.1.1
  have hct : L.curW s ∈ H.tcbs := q.curT
  have R1 : ∀ s2, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2 →
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧ SchedAct st s2 := fun s2 er =>
    let r := spec_at (WP.spec_and (sched.set_thread_state.dfR s (L.curW s) hB hct D.run)
      (sched.set_thread_state.schedAct s (L.curW s) sched.TS_RESTART q hct hs)) er
    ⟨r.1.1, r.2⟩
  refine syscall.decode_invocation.cnodeG hs a len slot cap blk call don fp buf extra hf ?_
  refine cnode.decode.copyG (P := SchedAct st) hs a hl4 cap (lookup_tgt_in P.ty cap (RootOK.of_slot P.ty P.src hcap)) ?_
  intro dest hd
  refine cnode.decode_copy.genR P.os q hs
    (fun sl hsl hs0 i d => lookup_src_in P.ty _ (RootOK.of_slot P.ty (P.ext sl hsl hs0) (capA_eq s sl)) i d) ?_ ?_
  · intro s2 v nc er k2 _ hv hs0 hd0 he hn0
    have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
    have h2 := cnode.copied_cap.mv (st := st) s lbl len buf v (capA st s v) (cnode.copied_cap.lblT hl4 hwf he) hwf
    rw [he, WP.spec_ok] at h2
    have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
    obtain ⟨pp, nn⟩ := (hm.mdbS.keep k2).lnk P.os hv
    obtain ⟨b2, hs2⟩ := R1 s2 er
    refine WP.spec_mono (cdt.move_cap.lrF P.os (LR.self s2) hv hd hsd (P.os.canon P.win hd) (h2 nc true rfl).2.2 pp nn) ?_
    rintro s' ⟨hWr, -⟩
    exact hs2.capw b2 hWr fun _ h => h
  · intro s2 v nc er k2 _ hv hs0 hd0 he hn0
    have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
    have hw2 := cnode.copied_cap.wf (st := st) s lbl len buf v (capA st s v) (cnode.copied_cap.lblF hl4 hwf he) hwf
    rw [he, WP.spec_ok] at hw2
    have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
    obtain ⟨-, nn⟩ := (hm.mdbS.keep k2).lnk P.os hv
    obtain ⟨b2, hs2⟩ := R1 s2 er
    refine WP.spec_mono (cdt.insert_with_cap.lrF P.os (LR.self s2) hv hd hsd (P.os.canon P.win hd) (k2.capA hv) hs0
      (hw2 nc false rfl).2 nn) ?_
    rintro s' ⟨hWr, -⟩
    exact hs2.capw b2 hWr fun _ h => h

/-- **The CNode `Copy` / `Mint` arm keeps `SchedAct`** (`cnode4Act` at two labels). -/
theorem syscall.decode_invocation.cnodeCpAct {OS : Set U64} {ia ie : Nat} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hcap : obj.Slot.cap st slot s = ok cap) (hs : SchedAct st s)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ => SchedAct st s' ⦄ :=
  syscall.decode_invocation.cnode4Act D P B hcap hs a (hl.elim Or.inl fun h => Or.inr (Or.inl h)) hf len blk call don fp buf

local notation "wa" => core.num.U64.wrapping_add

set_option hygiene false in
local macro "pleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 hs1
  | (simp only [error.invalid_cap, error.truncated, error.illegal, error.range, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
     exact (WP.spec_ok _).2 hs1))

set_option maxHeartbeats 2000000 in
/-- **`decode_set_priority` (SetPriority / SetMCPriority) after the stall keeps `SchedAct`.** -/
theorem tcb.decode_set_priority.schedAct {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : obj.Slot}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {prio : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1) (hs1 : SchedAct st s1)
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) :
    tcb.decode_set_priority st ar s1 a1 t { length := len, buf, call, slot, extra } prio ⦃ r =>
      SchedAct st r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  obtain ⟨Q1, R1, q1⟩ := h1.bxi.1
  unfold tcb.decode_set_priority
  refine WP.spec_bind (tcb.extra_with_length.memi _ 0#usize _ (by simp)) ?_
  rintro r hx
  rcases r with x | e
  swap
  · pleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hxm, hx0⟩ := hx x rfl
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun p _ => ?_
  refine WP.spec_bind (tcb.thread_arg.tcb (pos := 1#u64) D h1.node hxm hx0) ?_
  rintro r ⟨-, hT2⟩
  rcases r with auth | e
  swap
  · pleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hauth := hT2 auth rfl
  refine WP.spec_bind (tcb.check_prio.le s1 p auth) ?_
  rintro r ⟨-, hle⟩
  rcases r with u | e
  swap
  · pleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have RA : tcb.restart_caller st s1 ⦃ s2 => SchedAct st s2 ⦄ := by
    unfold tcb.restart_caller
    refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
    rw [ect]
    exact sched.set_thread_state.schedAct s1 _ sched.TS_RESTART q1 q1.curT hs1
  refine WP.spec_bind (WP.spec_and (h1.restart D) RA) fun s2 ⟨⟨R, _, ec2, k⟩, hs2⟩ => ?_
  obtain ⟨⟨Q2, R2, q2⟩, hB2, hX2, hS2, hSg2⟩ := R
  have cur : t = L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) → t = L.curW s := fun e => e.trans ec2
  have esc : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
    rw [k.scf hct, scA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have einq : L.mem s2 (inqA (L.curW s)) = L.mem s (inqA (L.curW s)) := by
    rw [k.inqf hct, inqA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  cases prio
  · unfold tcb.thread_control_sched
    simp only [lift, bind_ok, tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP,
      tcb.SCHED_UPDATE_SC]
    simp
    refine WP.spec_bind (obj.Tcb.set_mcp.wr s2 t p) fun s3 e3 => ?_
    subst e3
    refine (WP.spec_ok _).2 ?_
    exact hs2.wrTcb q2.tcbs q2.curT ht (q2.nodes _ q2.cur) (K := 3440#u64) (by simp) (by simp) (by simp) (by simp)
  · have hv : p.val < 256 := lt_of_le_of_lt (hle rfl)
      (by rw [h1.fld auth hauth 3440#u64 (by simp) (by simp)]; exact hmcp auth hauth)
    unfold tcb.thread_control_sched
    simp only [lift, bind_ok, tcb.SCHED_UPDATE_PRIO, tcb.SCHED_UPDATE_FAULT, tcb.SCHED_UPDATE_MCP,
      tcb.SCHED_UPDATE_SC]
    simp
    refine WP.spec_bind (sched.set_priority.schedAct s2 t p Q2 R2 q2 ht hv
      (fun e => by rw [cur e, einq]; exact D.cb.nr) (fun e => by rw [cur e, esc]; exact hcs)
      (fun e => by rw [cur e, esc]; exact D.cb.ac hcs) hB2 hX2 hSg2 hS2 hs2) fun s3 hs3 => ?_
    exact (WP.spec_ok _).2 hs3

local macro "lbl_neP" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **`tcb.decode` at SetPriority / SetMCPriority keeps `SchedAct`.** -/
theorem tcb.decode.prioAct (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hl : lbl = fl4_abi.label.TCBSetPriority ∨ lbl = fl4_abi.label.TCBSetMCPriority) (hs : SchedAct st s)
    (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r => SchedAct st r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (WP.spec_and (smp.remote_tcb_stall.schedAct hA s a t D.bxi hs)
    (smp.remote_tcb_stall.stS hA a t D.bxi)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨hs1, -⟩, h1, -⟩
  try simp only [uncurry_apply_pair]
  rcases hl with hl | hl
  · iterate 9
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · lbl_neP
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    exact tcb.decode_set_priority.schedAct D h1 hs1 hmcp hcs
  · iterate 10
      refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
      · lbl_neP
    refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
    exact tcb.decode_set_priority.schedAct D h1 hs1 hmcp hcs

/-- **The Thread arm of `decode_invocation` at SetPriority / SetMCPriority keeps `SchedAct`.** -/
theorem syscall.decode_invocation.prioAct (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (hs : SchedAct st s) (hmcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256)
    (hcs : L.mem s (scA (L.curW s)) ≠ 0#u64) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.TCBSetPriority ∨ lbl = fl4_abi.label.TCBSetMCPriority) (len slot : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SchedAct st s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr hs
  · exact WP.spec_mono (tcb.decode.prioAct hA D hl hs hmcp hcs) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

end
end Fl4ProofsA64.P1
