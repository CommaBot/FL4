import Fl4ProofsA64.P1.S1aActFinish
import Fl4ProofsA64.P1.MdbRunQ

/-!
P1 (aarch64, A64-P1 Wave-27 slot 1): **`SchedAct` through `vcpu::check`** (third step of `syscall::finish`).

* **`sched.set_thread_state.run_act`**: making the current thread `TS_RUNNING` under `SchedAct` keeps the scheduler action (resumed, it is
  schedulable: bound SC by `BoundInv.resume`, active by `SCsOK.act`, not release queued by `SchedAct`).
* **`vcpu.check.schedAct`**: `vcpu::check` of the current thread keeps `SchedAct` and is a `RunK` step (`set_thread_state.runK`). The `RUN_VCPU = 0`
  branch is `set_reg` then `set_thread_state`; the bound-notification branch writes the notification's state word, then
  `vcpu.complete_run.pre` (`MdbRunW`) gives a footprint off the five key words up to the final `set_thread_state`.

**Re-walked** (frozen proof bodies repeated here): the notification branch of `vcpu.check.rq` (`MdbRunQ`, up to the `complete_run` call);
the `RUN_VCPU = 0` branch is the W26 side branch's (`eb8a2068f`).

**Premises** (no new assumption; the ones `vcpu.check.s1a` derives from its decode context): `BlkOK`, the current-SC fact `hcsc`, `hna` (the
action names no thread), `hW` [W] (VCPU words), `hU` [W] (user words), `hrv` (the run VCPU is a VCPU of `Vc`), `hBuf` [P] (the run frame).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {A : Type _} {ar : machine.Arch A}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- What the exit's `CurRun` reads beyond `SchedAct`: current and idle thread, current SC, the current thread's `SC` field are kept, and the
action too when the current thread is not idle. -/
def RunK (st : machine.Store S) [L : LawfulStore st] (s s' : S) : Prop :=
  L.curW s' = L.curW s ∧ L.idleW s' = L.idleW s ∧ L.cscW s' = L.cscW s ∧
    L.mem s' (scA (L.curW s)) = L.mem s (scA (L.curW s)) ∧ (L.idleW s ≠ L.curW s → L.actionW s' = L.actionW s)

theorem RunK.refl (s : S) : RunK st s s := ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem RunK.trans {s s1 s2 : S} (h : RunK st s s1) (k : RunK st s1 s2) : RunK st s s2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := k
  rw [a1] at b4
  rw [a1, a2] at b5
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun hn => (b5 hn).trans (a5 hn)⟩

/-- **The current thread made `TS_RUNNING` under `SchedAct` keeps the action** (module docstring). -/
theorem sched.set_thread_state.run_act {x : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac x) (hs : SchedAct st x)
    (hn : L.idleW x ≠ L.curW x) :
    sched.set_thread_state st x (L.curW x) sched.TS_RUNNING ⦃ s' => L.actionW s' = L.actionW x ⦄ := by
  obtain ⟨⟨Q, R, hq⟩, hB, hX, hS, -⟩ := h
  have hT := hq.tcbs
  have hct : L.curW x ∈ T := hq.curT
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec x _ _) fun s1 e1 => ?_
  subst e1
  obtain ⟨ea, ec, -, hinq, -, hv⟩ := wr_state_keys (v := sched.TS_RUNNING) hq hct
  have hN1 : NodePlaced st T (L.wr x (stA (L.curW x)) sched.TS_RUNNING) (L.cpu (L.wr x (stA (L.curW x)) sched.TS_RUNNING)) := by
    rw [LawfulStore.cpu_wr]; exact (hq.nodes _ hq.cur).ksb (L.ksb_wr _ _ _)
  by_cases h0 : L.actionW x = 0#u64
  swap
  · unfold sched.schedule_tcb
    step with sched.cur_thread.spec as ⟨t1, ht1⟩
    step with tcb_eq.spec as ⟨b⟩
    split
    · step with sched.action.spec as ⟨i, ei⟩
      split
      · rename_i hr
        exact absurd (by rw [← ea, ← ei, hr, resume_val] : L.actionW x = 0#u64) h0
      · exact (WP.spec_ok _).2 ea
    · exact (WP.spec_ok _).2 ea
  have hbd := hB.resume h0
  have hsc : L.mem x (scA (L.curW x)) ∈ Scs := (hX.2.2.bound _ hct hbd).1
  have hmax : L.rmax x (L.mem x (scA (L.curW x))) ≠ 0#u64 := (hS.act _ hsc).1 (hB.curA hct h0)
  have hrel := (hs h0 hn).2.2
  have al : Aligned (stA (L.curW x)) := by rw [stA_eq]; exact field_aligned (hT _ hct) (by simp) (by simp)
  have esc : L.mem (L.wr x (stA (L.curW x)) sched.TS_RUNNING) (scA (L.curW x)) = L.mem x (scA (L.curW x)) := by
    refine L.mem_wr_ne al (scA_aligned (hT _ hct)) fun e => ?_
    have := field_ne (K1 := 3328#u64) (K2 := 3464#u64) (hT _ hct) (hT _ hct) (by simp) (by simp) (fun _ => by simp)
    rw [← stA_eq, ← scA_eq] at this
    exact this (UScalar.eq_of_val_eq e)
  have emax : L.rmax (L.wr x (stA (L.curW x)) sched.TS_RUNNING) (L.mem x (scA (L.curW x))) =
      L.rmax x (L.mem x (scA (L.curW x))) := by
    have ho := hq.omega _ (hS.sub _ (hS.all _ hsc).2.1)
    refine L.mem_wr_ne al ho.1 fun e => ?_
    have := out_ne_field (K := 3328#u64) ho hct (hT _ hct) (by simp)
    rw [← stA_eq] at this
    exact this e
  have hsch : sched.is_schedulable st (L.wr x (stA (L.curW x)) sched.TS_RUNNING) (L.curW x) = ok true := by
    have hrun : Runnable (L.mem (L.wr x (stA (L.curW x)) sched.TS_RUNNING) (stA (L.curW x))) := by
      rw [hv]; exact Or.inl rfl
    unfold sched.is_schedulable
    rw [eq_of_spec_fd (sched.is_runnable.spec (L := L) _ _)]
    unfold Runnable at hrun
    simp only [bind_ok, decide_eq_true hrun, ↓reduceIte]
    rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) _ _)]
    simp only [bind_ok]
    rw [eq_of_spec_fd (obj.Sc.is_null.spec _)]
    simp only [bind_ok, esc, decide_eq_false hbd, Bool.false_eq_true, ↓reduceIte]
    unfold sporadic.sc_active
    rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) _ _)]
    have hpos : L.rmax x (L.mem x (scA (L.curW x))) > 0#u64 := by
      rcases Nat.eq_zero_or_pos (L.rmax x (L.mem x (scA (L.curW x)))).val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by simpa using e)) hmax
      · scalar_tac
    simp only [bind_ok, emax, hpos, decide_true, ↓reduceIte]
    rw [eq_of_spec_fd (sched.in_release_queue.spec (L := L) _ _), hinq _ hct]
    simp [hrel]
  unfold sched.schedule_tcb
  step with sched.cur_thread.spec as ⟨t1, ht1⟩
  step with tcb_eq.spec as ⟨b⟩
  split
  · step with sched.action.spec as ⟨i, ei⟩
    split
    · rw [hsch]
      simp only [bind_ok, ↓reduceIte, WP.spec_ok]
      exact ea
    · exact (WP.spec_ok _).2 ea
  · exact (WP.spec_ok _).2 ea

/-- **`sts cur RUNNING` is a `RunK` step** (`sts_fine`'s two words miss the others; the action by `run_act`). -/
theorem sched.set_thread_state.runK {x : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac x) (hs : SchedAct st x) :
    sched.set_thread_state st x (L.curW x) sched.TS_RUNNING ⦃ s' => RunK st x s' ⦄ := by
  have hq := h.1.choose_spec.choose_spec
  have hT := hq.tcbs
  have hct : L.curW x ∈ T := hq.curT
  have hN := hq.nodes _ hq.cur
  have key : ∀ s' : S, WritesIn st x s' (fun b => b = stA (L.curW x) ∨ b = L.nodeAt x (L.cpu x) layout.node.SCHED_ACTION) →
      L.curW s' = L.curW x ∧ L.idleW s' = L.idleW x ∧ L.cscW s' = L.cscW x ∧
        L.mem s' (scA (L.curW x)) = L.mem x (scA (L.curW x)) := by
    intro s' w
    have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 16 →
        L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem x (L.nodeAt x (L.cpu x) o) := by
      intro o ho h8 h16
      rw [w.2.1, nodeAt_of_ksb w.1]
      refine w.mem_eq (nodeAt_aligned hN ho h8) ?_
      rintro (e | e)
      · rw [stA_eq] at e
        exact node_ne_field (K := 3328#u64) hN ho hct (hT _ hct) (by simp) e
      · have := congrArg UScalar.val e
        rw [nodeAt_val hN ho, nodeAt_val hN (by rw [act_val]; omega), act_val] at this
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold LawfulStore.curW; exact nd _ (by rw [curth0]; omega) (by rw [curth0]) (by rw [curth0]; omega)
    · unfold LawfulStore.idleW; exact nd _ (by rw [idle8]; omega) (by rw [idle8]) (by rw [idle8]; omega)
    · unfold LawfulStore.cscW LawfulStore.nodeA
      exact nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    · refine w.mem_eq (scA_aligned (hT _ hct)) ?_
      rintro (e | e)
      · rw [stA_eq, scA_eq] at e
        exact field_ne (K1 := 3464#u64) (K2 := 3328#u64) (hT _ hct) (hT _ hct) (by simp) (by simp) (fun _ => by simp) e
      · rw [scA_eq] at e
        exact node_ne_field (K := 3464#u64) hN (by rw [act_val]; omega) hct (hT _ hct) (by simp) e.symm
  have f := W7.R.ST.sts_fine x (L.curW x) sched.TS_RUNNING hN (hT _ hct)
  by_cases hn : L.idleW x ≠ L.curW x
  · refine WP.spec_mono (WP.spec_and f (sched.set_thread_state.run_act h hs hn)) fun s' hh => ?_
    obtain ⟨a, b, c, d⟩ := key s' hh.1
    exact ⟨a, b, c, d, fun _ => hh.2⟩
  · refine WP.spec_mono f fun s' w => ?_
    obtain ⟨a, b, c, d⟩ := key s' w
    exact ⟨a, b, c, d, fun h => absurd h hn⟩

/-- A footprint off the current node's words and the current thread's state, `SC` and queue words keeps `ActKey` and is a `RunK` step. -/
theorem ActKey.of_off {s s' : S} {A : U64 → Prop} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (w : WritesIn st s s' A)
    (hA : ∀ b, A b → (∀ o : U64, o.val < 4288 → o.val % 8 = 0 → L.nodeAt s (L.cpu s) o ≠ b) ∧
      ∀ K : U64, (K.val = 3328 ∨ K.val = 3464 ∨ K.val = 3592) → core.num.U64.wrapping_add (L.curW s) K ≠ b) :
    ActKey st s' = ActKey st s ∧ RunK st s s' := by
  have hT := h.tcbs
  have hct : L.curW s ∈ T := h.curT
  have hN := h.nodes _ h.cur
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → ¬ A (L.nodeAt s (L.cpu s) o) := fun o ho h8 hb =>
    (hA _ hb).1 o ho h8 rfl
  have ek : ActKey st s' = ActKey st s := ?_
  · have ek' := ek
    simp only [ActKey, Prod.mk.injEq] at ek'
    obtain ⟨ea, ec, ei, -, -⟩ := ek'
    refine ⟨ek, ec, ei, ?_, ?_, fun _ => ea⟩
    · unfold LawfulStore.cscW LawfulStore.nodeA
      rw [w.2.1, nodeAt_of_ksb w.1]
      exact w.mem_eq (nodeAt_aligned hN (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))
        (nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))
    · exact w.mem_eq (scA_aligned (hT _ hct)) fun hb => (hA _ hb).2 3464#u64 (Or.inr (Or.inl (by simp))) (scA_eq _).symm
  refine ActKey.of_writesIn w
    (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val])) (nd _ (by rw [act_val]; omega) (by rw [act_val]))
    (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0])) (nd _ (by rw [curth0]; omega) (by rw [curth0]))
    (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) (nd _ (by rw [idle8]; omega) (by rw [idle8]))
    (by rw [stA_eq]; exact field_aligned (hT _ hct) (by simp) (by simp))
    (fun hb => (hA _ hb).2 3328#u64 (Or.inl (by simp)) (stA_eq _).symm)
    (field_aligned (hT _ hct) (K := 3592#u64) (by simp) (by simp))
    (fun hb => (hA _ hb).2 3592#u64 (Or.inr (Or.inr (by simp))) rfl)

/-- A word off every object is none of the key words (`ActKey.of_off`). -/
theorem outside_off {s : S} {b : U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (ho : OutsideObjs st T Cs s b) :
    (∀ o : U64, o.val < 4288 → o.val % 8 = 0 → L.nodeAt s (L.cpu s) o ≠ b) ∧
      ∀ K : U64, (K.val = 3328 ∨ K.val = 3464 ∨ K.val = 3592) → core.num.U64.wrapping_add (L.curW s) K ≠ b :=
  ⟨fun _ h1 _ e => out_ne_node ho h.cur (h.nodes _ h.cur) h1 (congrArg UScalar.val e),
    fun K hK e => out_ne_field (K := K) ho h.curT (h.tcbs _ h.curT) (by omega) (congrArg UScalar.val e)⟩

end

namespace W7
namespace R
namespace ST

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U Vc : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

/-- **`vcpu::check` of the current thread keeps `SchedAct`** (module docstring). -/
theorem vcpu.check.schedAct (hA : P0.ArchTotal ar) {s : S} (a : A)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hna : ∀ y ∈ H.tcbs, L.actionW s ≠ y)
    (hW : ∀ v ∈ Vc, VcWords H.omega H.frame v) (hU : ∀ b ∈ U, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b)
    (hrv : L.mem s (runVcpuA (L.curW s)) = 0#u64 ∨ L.mem s (runVcpuA (L.curW s)) ∈ Vc)
    (hBuf : ∀ x', WritesIn st s x' (RnN st H Cs Vc U (L.curW s) (L.ksb s)) → RunBuf st U x' (L.curW s))
    (hs : SchedAct st s) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => SchedAct st s' ∧ RunK st s s' ⦄ := by
  have hb0 := h
  obtain ⟨⟨Q, R, hq⟩, hB, hX, hS, hSg⟩ := h
  have hT := hq.tcbs
  have hct : L.curW s ∈ H.tcbs := hq.curT
  have hN := hq.nodes _ hq.cur
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 ⟨hs, RunK.refl s⟩
  rename_i hvm0
  have hvm : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    rw [← ei]; by_contra hne; exact hvm0 (bne_iff_ne.mpr hne)
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  by_cases hv0 : L.mem s (wa (L.curW s) 3672#u64) = 0#u64
  · rw [if_pos hv0]
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ s _ L.total) fun ip _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP ip (hT _ hct)
      (by simp [layout.reg.FAULT_IP])) ?_
    rintro s2 ⟨K, hK, e2⟩
    subst e2
    have hK' : K.val < 3328 := by
      have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
      omega
    obtain ⟨h2, -, -⟩ := regW_all (K := K) (v := ip) hb0 hct (by omega) hK' (by omega)
    have hw : WritesIn st s (L.wr s (wa (L.curW s) K) ip) (· = wa (L.curW s) K) :=
      writesIn_wr (field_aligned (hT _ hct) (by omega) (by omega))
    have ek2 : ActKey st (L.wr s (wa (L.curW s) K) ip) = ActKey st s ∧ RunK st s (L.wr s (wa (L.curW s) K) ip) := by
      refine ActKey.of_off hq hw fun b e => ?_
      subst e
      exact ⟨fun o ho _ => node_ne_field (K := K) hN ho hct (hT _ hct) (by omega),
        fun K' hK2 => field_ne (hT _ hct) (hT _ hct) (by omega) (by omega) (fun _ => by omega)⟩
    have hs2 := hs.ofKey ek2.1
    have ec := ek2.2.1
    have q2 := h2.1.choose_spec.choose_spec
    refine WP.spec_bind (Pₘ := fun x => SchedAct st x ∧ RunK st s x) ?_ (fun x hx => (WP.spec_ok _).2 hx)
    have h1 := sched.set_thread_state.schedAct _ (L.curW s) sched.TS_RUNNING q2 hct hs2
    have h3 := sched.set_thread_state.runK h2 hs2
    rw [ec] at h3
    exact WP.spec_mono (WP.spec_and h1 h3) fun x hx => ⟨hx.1, ek2.2.trans hx.2⟩
  rw [if_neg hv0]
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val s _) fun n en => ?_
  split
  swap
  · exact (WP.spec_ok _).2 ⟨hs, RunK.refl s⟩
  rename_i hn
  refine WP.spec_bind (obj.Ntfn.state.spec s n) fun i3 ei3 => ?_
  split
  swap
  · exact (WP.spec_ok _).2 ⟨hs, RunK.refl s⟩
  rename_i hact0
  have hn0 : n ≠ 0#u64 := by simpa using hn
  have hact : L.epState s n = obj.NTFN_ACTIVE := by rw [← ei3]; exact hact0
  have hnH : H n = some .ntfn := by rw [en]; exact hX.2.2.bnd _ hct (by rw [← en]; exact hn0)
  obtain ⟨E, EQ, hEW⟩ := hq.eps
  have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hnH)
  obtain ⟨hE, hEN, -⟩ := hEW.1 n he
  have hTS := epTSA_val hE
  have a2 : Aligned (epTSA n) := (ep_aligned hE).2
  refine WP.spec_bind (obj.Ntfn.badge.any s n) fun bd _ => ?_
  refine WP.spec_bind (obj.Ntfn.set_state.val s n _) fun s1 e1 => ?_
  subst e1
  obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, -, -, -, -⟩ :=
    ntfn_idle_all hq hB hX hS hSg hnH (by rw [hact, ntfn_active_val]; decide)
  have hout : OutsideObjs st H.tcbs Cs s (epTSA n) := by
    refine ⟨a2, fun t ht => ?_, fun c hc => ?_⟩
    · have := hE.disj t ht; rw [hTS]; omega
    · have := hEN.1 c hc; rw [hTS]; omega
  have hw := writesIn_wr (st := st) (s := s)
    (v := (L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) a2
  obtain ⟨an, ecs⟩ := ani_of_wi hw hN hq.cur hT fun b e => Or.inl (by rw [e]; exact hout)
  have hw' : WritesIn st s (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)))
      (RnN st H Cs Vc U (L.curW s) (L.ksb s)) := hw.mono fun b e => Or.inr ⟨n, hnH, e⟩
  obtain ⟨ek1, k1⟩ := ActKey.of_off hq hw fun b e => by subst e; exact outside_off hq hout
  have hs1 := hs.ofKey ek1
  have rvm : Runnable sched.TS_RUNNING_VM := Or.inr (Or.inr rfl)
  generalize hs1e : L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) = s1 at *
  have ec1 : L.curW s1 = L.curW s := an.2.2
  have st1 : L.mem s1 (stA (L.curW s)) = sched.TS_RUNNING_VM := by
    rw [stA_eq, f2 _ hct _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hvm
  have rv1 : L.mem s1 (runVcpuA (L.curW s)) = L.mem s (runVcpuA (L.curW s)) := by
    unfold runVcpuA; rw [f2 _ hct _ (by simp) (by simp) (by simp) (by simp)]
  have sc1 : L.mem s1 (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
    rw [scA_eq]; exact f2 _ hct _ (by simp) (by simp) (by simp) (by simp)
  have hk1 : L.ksb s1 = L.ksb s := hw'.1
  have c1 : Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 s1 :=
    ⟨by rw [ec1, sc1, ecs]; exact hcsc, Ac, BlkOK.bxi ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩, rfl, rfl, Or.inl rfl,
      fun y hy => by rw [an.1]; exact hna y hy, by rw [ec1, st1]; exact nbr_runnable rvm, WritesIn.refl _ _⟩
  have hbuf := hBuf _ hw'
  refine WP.spec_mono (vcpu.complete_run.pre (Vc := Vc) (Ub := U) hA c1 hW (fun b hb => (hU b hb).ksb hk1) a
    (L.curW s) _ _ _ _ hct
    (fun _ => by rw [rv1]; exact hrv.resolve_left (fun e => hv0 e)) (fun _ => hbuf)) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  rcases hr.2 with e | ⟨s10, c10, w10, h11⟩
  · subst e; exact ⟨hs1, k1⟩
  have q1 := h2
  have ek10 : ActKey st s10 = ActKey st s1 ∧ RunK st s1 s10 := by
    refine ActKey.of_off q1 w10 fun b hb => ?_
    rcases hb with hb | ⟨v, hv, o, ho, h8, rfl⟩ | ⟨z, hz, ⟨K', k1, k2, k3, rfl⟩ | rfl⟩
    · exact outside_off q1 ((hU b hb).ksb hk1).out
    · exact outside_off q1 (q1.omega _ (hW v hv o ho h8).2.1)
    · exact ⟨fun o ho _ => node_ne_field (K := K') (q1.nodes _ q1.cur) ho hz (q1.tcbs z hz) (by omega),
        fun K hK => field_ne (q1.tcbs _ q1.curT) (q1.tcbs z hz) (by omega) (by omega) (fun _ => by omega)⟩
    · exact ⟨fun o ho _ => node_ne_field (K := 3672#u64) (q1.nodes _ q1.cur) ho hz (q1.tcbs z hz) (by simp),
        fun K hK => field_ne (q1.tcbs _ q1.curT) (q1.tcbs z hz) (by omega) (by simp)
          (fun _ => by simp; omega)⟩
  have hs10 := hs1.ofKey ek10.1
  have ec10 : L.curW s10 = L.curW s := (c10.curEq).trans ec1
  obtain ⟨Ac', hb10⟩ := c10.bxi
  have hb10' := hb10.blk
  have q10 := hb10'.1.choose_spec.choose_spec
  have hct10 : L.curW s ∈ H.tcbs := ec10 ▸ q10.curT
  have h1 := sched.set_thread_state.schedAct s10 (L.curW s) sched.TS_RUNNING q10 hct10 hs10
  rw [h11] at h1
  have h1' : SchedAct st s' := (WP.spec_ok _).1 h1
  have h3 := sched.set_thread_state.runK hb10' hs10
  rw [ec10, h11] at h3
  exact ⟨h1', k1.trans (ek10.2.trans ((WP.spec_ok _).1 h3))⟩

end

end ST
end R
end W7

end Fl4ProofsA64.P1
