/-
# P2 (AArch64 vcpu run, line P2-A64V gen 5): from the exit's `complete_run` to `finish`

The plain exit's accepted tail at the post-`update_timestamp` state `X1` is `complete_run ct` (to `s2`),
`check_budget` (sufficient: `vxa_hsuf`, so it returns `s2`) and `localvm.finish` at `s2`. This module proves the
`finish` step (`vxa_tail_of`'s `hfn`) on any store answering as `st` on `VxRS K Locks s` and writing as `st` on
`VxWS K Locks s`, from `vxa_finish` (`P2/VexitAFin.lean`) at `s2`:

* `vxa_sched_congr`: `is_schedulable` reads the state's runnability, the SC field, `IN_QUEUES` and the SC's
  `REFILL_MAX`;
* **`vxa_crun_fwS`**: when `ct` stays schedulable once `RUNNING` (`schedule_tcb_sch`), `complete_run`'s
  `set_thread_state` is the bare `STATE` write: its write set is `CrW` and `ct`'s `STATE`, and `ct` ends `RUNNING`
  (the scheduler action is kept);
* `vxa_scq_agree` (P2-A64T's `SCq.agree` with agreement on the SC's words only: the run frame and the VCPU's
  `RUN_CALLER` may be `Ω` words), `vxa_crf_tcb` (TCB words a `CrF` step keeps), `vxa_rel_keep` (`RelNone` across
  a step keeping the release head, the current time, the threads' SC fields and the SCs' words);
* `VBase.wrSc`, `VBase.scAcc`: the current SC is read and written by this core (`ScAcc`);
* **`vxa_hfn`**: `hfn` of `vxa_tail_of` for the plain exit, from the checks' results at the entry state (the
  current thread on the current SC, yielding to nobody, `RUNNING_VM`, schedulable, `sched_quiet`), at `X1`
  (nothing due, the budget sufficient) and `WcetConst` [P]. P1's invariant at `X1` is `update_timestamp.bxc`
  (`irq_quiet_schedule`), the quiet facts at `X1` are `irq_quiet_pre`; both are carried over `complete_run`'s
  frame.

Premises: `WcetConst` [P] (through `vxa_hsuf`); `hub` [P] (the current thread has no bound VCPU, as `vxa_crun`).
Everything else is hypotheses (`VxPre`, the run frame `U` in user memory).

Gen 7 (dedupe, statements unchanged): gen 6's `vxa_ndT`, `vxa_ndNode`, `VBase.scAccW`, `vxa_hsufK` (now
`vxa_hsufK2`'s corollary) and `vxa_hfnR` moved here from `P2/VexitAFinR.lean`; `vxa_hfn` is `vxa_hfnR` with
`W = VxWS`, no other-thread writes and `Y = X1`.
-/
import Fl4ProofsA64.P2.VexitASuf
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld GateField TimerField GField)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu Special wpermV_of_own)

section gen
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- `is_schedulable` at two states agreeing on what it reads. -/
theorem vxa_sched_congr {X Y : S} {t : U64}
    (hrY : L.mem Y (stA t) = sched.TS_RUNNING ∨ L.mem Y (stA t) = sched.TS_RESTART ∨
      L.mem Y (stA t) = sched.TS_RUNNING_VM)
    (hrX : L.mem X (stA t) = sched.TS_RUNNING ∨ L.mem X (stA t) = sched.TS_RESTART ∨
      L.mem X (stA t) = sched.TS_RUNNING_VM)
    (hs : L.mem Y (scA t) = L.mem X (scA t)) (hq : L.mem Y (inqA t) = L.mem X (inqA t))
    (hm : L.rmax Y (L.mem X (scA t)) = L.rmax X (L.mem X (scA t))) :
    sched.is_schedulable st Y t = sched.is_schedulable st X t := by
  have r0 : ∀ Q : S, sched.is_runnable st Q t = ok (decide (L.mem Q (stA t) = sched.TS_RUNNING ∨
      L.mem Q (stA t) = sched.TS_RESTART ∨ L.mem Q (stA t) = sched.TS_RUNNING_VM)) :=
    fun Q => eq_of_spec_fd (sched.is_runnable.spec Q t)
  have n0 : ∀ c : obj.Sc, obj.Sc.is_null c = ok (decide (c = 0#u64)) := fun c => eq_of_spec_fd (obj.Sc.is_null.spec c)
  have m0 : ∀ (Q : S) (c : obj.Sc), obj.Sc.refill_max st c Q = ok (L.rmax Q c) :=
    fun Q c => eq_of_spec_fd (obj.Sc.refill_max.spec Q c)
  have q0 : ∀ Q : S, sched.in_release_queue st Q t = ok (decide ((L.mem Q (inqA t) &&& sched.Q_RELEASE) ≠ 0#u64)) :=
    fun Q => eq_of_spec_fd (sched.in_release_queue.spec Q t)
  unfold sched.is_schedulable sporadic.sc_active
  simp only [r0, tcb_sc_ok, n0, m0, q0, bind_ok]
  rw [decide_eq_true hrY, decide_eq_true hrX, hs, hm, hq]

/-- P2-A64T's `SCq.agree` with agreement on the SC's own words only. -/
theorem vxa_scq_agree {X Y : S} {c : U64} {z : Nat} (h : SCq st X Ω c z)
    (ag : ∀ b, Aligned b → InSC c z b → L.mem Y b = L.mem X b) : SCq st Y Ω c z := by
  have em : L.rmax Y c = L.rmax X c := ag _ h.2.2.2.2 h.2.2.2.1
  exact ⟨fun hm => (h.1 (em ▸ hm)).agree fun b hb hin => ag b hb hin, h.2.1, h.2.2⟩

/-- **`RelNone` across a step keeping the release head, the current time, the threads' SC fields and the SCs'
words** (P2-A64T's `rel_hw` with these facts in place of its write set). -/
theorem vxa_rel_keep {X Y : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X)
    (eA : ∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt X (L.cpu X) o)
    (eh : L.mem Y (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD) =
      L.mem X (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD))
    (ect : L.curTime Y = L.curTime X) (esc : ∀ y ∈ T, L.mem Y (scA y) = L.mem X (scA y))
    (keep : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem Y b = L.mem X b)
    (h : RelNone st X) : RelNone st Y := by
  obtain ⟨⟨Q, R, hq⟩, hB, hX, -, hS⟩ := hI
  have hcC := hq.cur
  unfold RelNone at h ⊢
  rw [ect, eA, eh]
  generalize hh : L.mem X (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD) = h0 at h ⊢
  rcases h with h | h
  · exact Or.inl h
  by_cases h00 : h0 = 0#u64
  · exact Or.inl h00
  right
  have hrel := hq.release _ hcC
  have hmem : h0 ∈ R (L.cpu X) := by
    have e := hrel.head
    change L.mem X (L.nodeAt X (L.cpu X) layout.node.RELEASE_HEAD) = _ at e
    rw [hh] at e
    cases hR : R (L.cpu X) with
    | nil => rw [hR] at e; exact absurd e h00
    | cons x xs => rw [hR] at e; simp only [List.headD_cons] at e; subst e; simp
  have hhT : h0 ∈ T := hq.memTR hcC hmem
  rw [esc _ hhT]
  have haff : L.mem X (affA h0) = L.cpu X := hq.inR _ hcC h0 hmem
  have hrb : (L.mem X (inqA h0) &&& sched.Q_RELEASE) ≠ 0#u64 := (hq.released h0 hhT).2 (by rw [haff]; exact hmem)
  have hsc0 : L.mem X (scA h0) ≠ 0#u64 := hB.r h0 hhT hrb
  have hscS : L.mem X (scA h0) ∈ Scs := (hX.2.2.bound h0 hhT hsc0).1
  have hAc : L.mem X (scA h0) ∈ Ac := hB.sact h0 hhT (Or.inr (Or.inl hrb)) hsc0
  have kp := keep _ hscS
  generalize hsc : L.mem X (scA h0) = sc at h hscS hAc kp ⊢
  have hmax : L.rmax X sc ≠ 0#u64 := (hS.act sc hscS).1 hAc
  obtain ⟨hwf, -, -⟩ := hS.all sc hscS
  have wf := hwf hmax
  obtain ⟨h8, hm, hfit⟩ := wf.bounds
  obtain ⟨-, -, -, hhd, -, hri⟩ := wf.inside
  have hmin := wf.min_le
  simp at hmin
  have e1 : L.rhead Y sc = L.rhead X sc :=
    kp _ (by unfold Aligned; rw [hhd]; omega) ⟨by rw [hhd]; omega, by rw [hhd]; omega⟩
  obtain ⟨r1, r2, r3⟩ := hri (L.rhead X sc) wf.head_lt
  have e2 : L.mem Y (rtA sc (L.rhead X sc)) = L.mem X (rtA sc (L.rhead X sc)) :=
    kp _ (by unfold Aligned; rw [r1]; omega) ⟨by rw [r1]; omega, by rw [r1]; omega⟩
  simp only [LawfulStore.refill] at h ⊢
  rw [e1, e2]
  exact h

end gen

/-! ## `complete_run` keeping the action -/

section fw
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **`complete_run ct` of a thread schedulable once `RUNNING`**: it writes `CrW` and `ct`'s `STATE`, which ends
`RUNNING`. -/
theorem vxa_crun_fwS (hA : P0.ArchTotal ar) {U : Set U64} (X1 : S) (a1 : A) (ct stop w1 w2 w3 : U64)
    (hta : TcbAddr ct) (hbuf : RunBuf st U X1 ct) (hal : ∀ b ∈ U, Aligned b)
    (hcA : Aligned (core.num.U64.wrapping_add (L.mem X1 (runVcpuA ct)) vcpu.RUN_CALLER))
    (hrv0 : L.mem X1 (runVcpuA ct) ≠ 0#u64)
    (hsk : ∀ s10, WritesIn st X1 s10 (CrW U (L.mem X1 (runVcpuA ct)) ct) →
      sched.is_schedulable st (L.wr s10 (stA ct) sched.TS_RUNNING) ct = ok true) :
    vcpu.complete_run st ar X1 a1 ct stop w1 w2 w3 ⦃ s' _ => WritesIn st X1 s'
      (CrF U (L.mem X1 (runVcpuA ct)) ct (stA ct)) ∧ L.mem s' (stA ct) = sched.TS_RUNNING ⦄ :=
  vxa_crun_fwG ar hA X1 a1 ct stop w1 w2 w3 hta hbuf hal hcA (fun e => absurd e hrv0) fun s10 w10 => by
    have e : sched.set_thread_state st s10 ct sched.TS_RUNNING = ok (L.wr s10 (stA ct) sched.TS_RUNNING) := by
      unfold sched.set_thread_state
      rw [eq_of_spec_fd (obj.Tcb.set_state.spec (L := L) s10 ct sched.TS_RUNNING)]
      simp only [bind_ok]
      exact schedule_tcb_sch _ _ (hsk s10 w10)
    rw [e, WP.spec_ok]
    have ha : Aligned (stA ct) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
    refine ⟨(w10.trans (writesIn_wr ha)).mono fun b hb => ?_, L.mem_wr_same ha⟩
    rcases hb with h | e
    · exact Or.inl h
    · exact Or.inr (Or.inl e)

end fw

/-! ## Words under rules 7 and 8, kept words -/

section words
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {s : S}

/-- A word of an SC region whose `CORE` is this core, other than `CORE`: written by this core. -/
theorem VBase.wrSc (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {c b : U64}
    (hc : L.mem s (fld c 16#u64) = L.cpu s) (ha : Aligned b) (hr : region K.toKLayout b = .sc c)
    (h16 : b.val ≠ c.val + 16) : VxWS (st := st) K Locks s b := by
  refine ⟨ha, Or.inr (wpermV_of_own (P.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e)) ?_)⟩
  show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) b)
  simp only [own, hr, if_neg h16]
  exact hc

/-- **The current SC is this core's** (`ScAcc` for `VxRS` / `VxWS`). -/
theorem VBase.scAcc (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    ScAcc (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (L.cscW s) (Z (L.cscW s)) := by
  obtain ⟨⟨Q, Rq, hq⟩, hB, hX, -, hS⟩ := P.bxi
  have hcs : L.cscW s ∈ Scs := hX.2.2.cur
  have hcore : L.mem s (fld (L.cscW s) 16#u64) = L.cpu s := by rw [← scCore_fld]; exact P.cscCore
  have hrg : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → region K.toKLayout b = .sc (L.cscW s) :=
    fun b hi => P.lay.base.scw _ _ (P.hSc _ hcs) b hi
  obtain ⟨hP, hz⟩ := hX.1.sc _ hcs
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hX.1 hS hcs
  refine ⟨fun b ha hi => P.rdSc hK hcore ha (hrg b hi), fun b ha hi => P.wrSc hK hcore ha (hrg b hi.inSC)
    (by have := hi.1; omega), P.wrSc hK hcore hcq.2.2.1.2 (hrg _ hcq.2.2.1.1) (by rw [hv, hcv]; omega)⟩

/-- A word of a TCB `y` that a `CrF U vc ct (stA ct)` step keeps: any word of another TCB at an offset from 192,
and the words of `ct` past `STATE` other than `RUN_VCPU`. -/
theorem vxa_crf_tcb (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {U : Set U64}
    (hUu : ∀ b ∈ U, b ∈ K.user) {vc : U64} (hvK : vc ∈ K.vcpus) (hf : vc.val + 4096 ≤ 2 ^ 64)
    {X1 s2 : S} {ct : U64} (hct : K.heap ct = some .tcb)
    (w : WritesIn st X1 s2 (CrF U vc ct (stA ct))) {y : U64} (hy : K.heap y = some .tcb) {o : U64}
    (h1 : 192 ≤ o.val) (h2 : o.val < 4096) (h8 : o.val % 8 = 0) (hc : y = ct → 3328 < o.val ∧ o.val ≠ 3672) :
    L.mem s2 (core.num.U64.wrapping_add y o) = L.mem X1 (core.num.U64.wrapping_add y o) := by
  have hya := P.lay.base.tcbA y hy
  have hcta := P.lay.base.tcbA ct hct
  have hr : region K.toKLayout (core.num.U64.wrapping_add y o) = .tcb y := P.lay.base.tcbw y hy o h1 h2
  refine w.mem_eq (field_aligned hya h2 h8) ?_
  rintro ((hu | e | e | ⟨K', k1, k2, -, e⟩) | e | e)
  · have := (P.lay.base.user _ (hUu _ hu)).1
    rw [hr] at this; cases this
  · have hv : (core.num.U64.wrapping_add vc vcpu.RUN_CALLER).val = vc.val + 24 := by
      rw [vlj_wa_val (p := vc) (o := vcpu.RUN_CALLER) (by simp; omega)]; simp
    have hin : InVcpu K vc (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) := ⟨hvK, by unfold InW; omega⟩
    have hn := hK.none _ _ hin
    rw [← e, hr] at hn; cases hn
  · exact tcb_word_ne hya hcta h2 (by simp) (fun e' => by have := hc e'; simp; omega) e
  · exact tcb_word_ne hya hcta h2 (by omega) (fun e' => by have := hc e'; omega) e
  · rw [stA_eq] at e
    exact tcb_word_ne hya hcta h2 (by simp) (fun e' => by have := hc e'; simp; omega) e
  · rw [stA_eq] at e
    exact tcb_word_ne hya hcta h2 (by simp) (fun e' => by have := hc e'; simp; omega) e

end words

/-! ## Owners of the tail's writes -/

section nd
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {s : S}

/-- A TCB word off the deciding offsets decides no owner. -/
theorem vxa_ndT (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {t off : U64}
    (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (n1 : off.val ≠ 3520)
    (n2 : off.val ≠ 3328) (n3 : off.val ≠ 3336) (n4 : off.val ≠ 3528) (n5 : off.val ≠ 3568) :
    ¬ OwnMap.DecW K.toKLayout (core.num.U64.wrapping_add t off) := by
  have hv : (core.num.U64.wrapping_add t off).val - t.val = off.val := by
    rw [tcb_wadd_val (P.lay.base.tcbA t ht) h2]; omega
  exact OwnMap.nondec_of_region hK.base
    (Or.inl ⟨t, P.lay.base.tcbw _ ht off h1 h2, by omega, by omega, by omega, by omega, by omega⟩)

/-- A node word decides no owner. -/
theorem vxa_ndNode (hK : RegionOKV K) {b c : U64} (h : region K.toKLayout b = .node c) :
    ¬ OwnMap.DecW K.toKLayout b :=
  OwnMap.nondec_of_region hK.base (Or.inr (Or.inl ⟨c, h⟩))

/-- **The current SC is read by `VxRS` and written by any `W` covering `VxWS`'s non-deciding words.** -/
theorem VBase.scAccW (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {W : U64 → Prop}
    (hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b → W b) :
    ScAcc (VxRS (st := st) K Locks s) W (L.cscW s) (Z (L.cscW s)) := by
  obtain ⟨⟨Q, Rq, hq⟩, hB, hX, -, hS⟩ := P.bxi
  have hcs : L.cscW s ∈ Scs := hX.2.2.cur
  have hrg : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → region K.toKLayout b = .sc (L.cscW s) :=
    fun b hi => P.lay.base.scw _ _ (P.hSc _ hcs) b hi
  obtain ⟨hP, hz⟩ := hX.1.sc _ hcs
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hX.1 hS hcs
  have SA := P.scAcc (Locks := Locks) hK
  have nd : ∀ b, region K.toKLayout b = .sc (L.cscW s) → b.val ≠ (L.cscW s).val + 16 →
      ¬ OwnMap.DecW K.toKLayout b :=
    fun b hr hne => OwnMap.nondec_of_region hK.base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hr, hne⟩)))))
  exact ⟨SA.rd, fun b ha hi => hW b (SA.wr b ha hi) (nd b (hrg b hi.inSC) (by have := hi.1; omega)),
    hW _ SA.cons (nd _ (hrg _ hcq.2.2.1.1) (by rw [hv, hcv]; omega))⟩

end nd

/-! ## `hsuf` from keep facts -/

section hsuf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
variable {A : Type} {ar : machine.Arch A}

/-- **The budget is still sufficient after `complete_run`**, from keep facts (gen 5's `vxa_hsuf`). -/
theorem vxa_hsufK (hw : WcetConst ar) (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {X1 s2 : S} {a1 a2 : A} (hk : XKeep (st := st) (K := K) s X1)
    (k2 : L.ksb s2 = L.ksb s) (c2 : L.cpu s2 = L.cpu s)
    (kN : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s (L.cpu s) o) = L.mem X1 (L.nodeAt s (L.cpu s) o))
    (kS : ∀ b, Aligned b → region K.toKLayout b = .sc (L.cscW s) → L.mem s2 b = L.mem X1 b)
    (hs1 : sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true) :
    ∀ sc c, sched.cur_sc st s2 = ok sc → sched.consumed st s2 = ok c →
      sporadic.sufficient st ar s2 a2 sc c = ok true :=
  vxa_hsufK2 hw hK P hk k2 c2
    (kN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))
    (kN _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) kS hs1

end hsuf

/-! ## `hfn` for the plain exit -/

section hfn
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **`hfn` of the exit, on the checked store** (module docstring): `vxa_hfn` for a store writing as `st` the
words of `VxWS` that decide no owner (`hW`), with `complete_run` started at a state `Y` reached from `X1` by
other threads' register writes (`E`). -/
theorem vxa_hfnR (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} [GRd gS st (VxRS (st := st) K Locks s)] {W : U64 → Prop} [GWr gS st W]
    (hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b → W b)
    (hub : K.vcpuOf (L.curW s) = 0#u64) (hf : vc.val + 4096 ≤ 2 ^ 64) (hv0 : vc ≠ 0#u64)
    {U : Set U64} (hUu : ∀ b ∈ U, b ∈ K.user) (hal : ∀ b ∈ U, Aligned b)
    (hsct : L.mem s (scA (L.curW s)) = L.cscW s) (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)
    (hstv : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM)
    (esch : sched.is_schedulable st s (L.curW s) = ok true)
    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)
    {a a1 : A} {X1 : S} {now : U64} (eu : sched.update_timestamp st ar s a = ok (X1, a1))
    (enow : sched.cur_time st X1 = ok now) (erel : localtimer.release_due st X1 (L.cpu s) = ok false)
    (edue : localtimer.timer_due st X1 (L.cpu s) now = ok false)
    (eb : sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true)
    {E : U64 → Prop} (hE : ∀ b, E b → ORegW T (L.curW s) b) {Y : S} (wY : WritesIn st X1 Y E)
    (hbuf : RunBuf st U Y (L.curW s)) (stop w1 w2 w3 : U64) :
    ∀ s2 a2 x s3 a3, vcpu.complete_run st ar Y a1 (L.curW s) stop w1 w2 w3 = ok (s2, a2) →
      sched.check_budget st ar s2 a2 = ok (x, s3, a3) →
      localvm.finish gS ar s3 a3 = localvm.finish st ar s3 a3 := by
  intro s2 a2 x s3 a3 ecr ecb
  have B := P.toVBase
  have hI := P.bxi
  have h0 := hI.1.choose_spec.choose_spec
  have hT : TcbPlaced T := h0.tcbs
  have hcC : L.cpu s ∈ Cs := h0.cur
  have hN : NodePlaced st T s (L.cpu s) := h0.nodes _ hcC
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hT _ hcT
  have htK := P.hT _ hcT
  have hvK := P.vcK hv0
  have hX := hI.2.2.1
  have hS := hI.2.2.2.2
  have hO := hX.1
  have hcs : L.cscW s ∈ Scs := hX.2.2.cur
  have hcq : SCq st s Ω (L.cscW s) (Z (L.cscW s)) := scq_of hO hS hcs
  have hmx0 : L.rmax s (L.cscW s) ≠ 0#u64 := (hS.act _ hcs).1 P.csc
  -- `s → X1`: the timestamp
  have hk : XKeep (st := st) (K := K) s X1 := by
    obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
    have eu' := eu
    rw [update_timestamp_ok ar P.np hn] at eu'
    have eS := (Prod.mk.inj (ok_inj_ff eu')).1
    rw [← eS]; exact B.utKeepX hK n
  obtain ⟨hT1, hR1, hact1⟩ := irq_quiet_pre ar hA hI eq eu enow erel edue (WritesIn.refl X1 _)
  have hB1 := (irq_quiet_schedule ar (a3 := a1) hA hI eq eu enow erel edue (WritesIn.refl X1 _)).1
  have hcC1 : L.cpu X1 ∈ Cs := by rw [hk.cpu]; exact hcC
  have e1N : ∀ o, L.nodeAt X1 (L.cpu X1) o = L.nodeAt s (L.cpu s) o := hk.nodeAt
  -- `X1 → Y`: other threads' register words
  have kY : L.ksb Y = L.ksb s := wY.1.trans hk.ksb
  have cY : L.cpu Y = L.cpu s := wY.2.1.trans hk.cpu
  have nEc : ∀ off : U64, off.val < 4096 → ¬ E (core.num.U64.wrapping_add (L.curW s) off) := by
    intro off ho he
    obtain ⟨t, o, htT', hne, ho1, ho2, e⟩ := hE _ he
    exact tcb_word_ne ht' (hT t htT') ho (by omega) (fun e' => absurd e'.symm hne) e
  have crfK : ∀ {z : S} {n : U64}, WritesIn st Y z (CrF U vc (L.curW s) n) → ∀ {b : U64}, Aligned b →
      region K.toKLayout b ≠ .none → region K.toKLayout b ≠ .tcb (L.curW s) → b ≠ n →
      (∀ t, K.heap t = some .tcb → region K.toKLayout b ≠ .tcb t) → L.mem z b = L.mem X1 b := by
    intro z n w b ha h1 h2 h3 h4
    refine (vxa_crf_keep hK B hUu hvK hf w ha h1 h2 h3).trans (wY.2.2 b ha ?_)
    intro he
    obtain ⟨t, o', htT', -, ho1, ho2, e⟩ := hE _ he
    exact h4 t (P.hT t htT') (by rw [e]; exact P.lay.base.tcbw t (P.hT t htT') o' (by omega) (by omega))
  have crfT : ∀ {z : S}, WritesIn st Y z (CrF U vc (L.curW s) (stA (L.curW s))) → ∀ {y : U64},
      K.heap y = some .tcb → ∀ {o : U64}, 552 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
      (y = L.curW s → 3328 < o.val ∧ o.val ≠ 3672) →
      L.mem z (core.num.U64.wrapping_add y o) = L.mem X1 (core.num.U64.wrapping_add y o) := by
    intro z w y hy o h1 h2 h8 hc
    refine (vxa_crf_tcb hK B hUu hvK hf htK w hy (by omega) h2 h8 hc).trans
      (wY.2.2 _ (field_aligned (P.lay.base.tcbA y hy) h2 h8) ?_)
    intro he
    obtain ⟨t, o', htT', -, ho1, ho2, e⟩ := hE _ he
    exact tcb_word_ne (P.lay.base.tcbA y hy) (hT t htT') h2 (by omega) (fun _ => by omega) e
  -- `X1 → s2`: `complete_run`
  have hrv : L.mem Y (runVcpuA (L.curW s)) = vc := by
    rw [P.vcg]
    exact (wY.2.2 _ (field_aligned ht' (K := 3672#u64) (by simp) (by simp)) (nEc 3672#u64 (by simp))).trans
      (hk.ctw 3672#u64 (by simp) (by simp) (by simp))
  have hcA : Aligned (core.num.U64.wrapping_add (L.mem Y (runVcpuA (L.curW s))) vcpu.RUN_CALLER) := by
    rw [hrv]; exact (P.vcWR hK hf hv0 (o := vcpu.RUN_CALLER) (by simp) (by simp) (by simp)).1.1
  have haS : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned ht' (by simp) (by simp)
  have k3328 : (3328#u64 : U64).val = 3328 := by simp
  have hstR : region K.toKLayout (stA (L.curW s)) = .tcb (L.curW s) := by
    rw [stA_eq]; exact P.lay.base.tcbw _ htK 3328#u64 (by simp) (by simp)
  have hsk : ∀ s10, WritesIn st Y s10 (CrW U (L.mem Y (runVcpuA (L.curW s))) (L.curW s)) →
      sched.is_schedulable st (L.wr s10 (stA (L.curW s)) sched.TS_RUNNING) (L.curW s) = ok true := by
    intro s10 w10
    rw [hrv] at w10
    have w' : WritesIn st Y s10 (CrF U vc (L.curW s) (stA (L.curW s))) := w10.mono fun b h => Or.inl h
    have kw : ∀ off : U64, 3328 < off.val → off.val < 4096 → off.val % 8 = 0 → off.val ≠ 3672 →
        L.mem (L.wr s10 (stA (L.curW s)) sched.TS_RUNNING) (core.num.U64.wrapping_add (L.curW s) off) =
          L.mem s (core.num.U64.wrapping_add (L.curW s) off) := by
      intro off h1 h2 h3 h4
      rw [L.mem_wr_ne haS (field_aligned ht' h2 h3)
        (by rw [stA_eq, vxa_val _ 3328#u64 ht' (by simp), vxa_val _ off ht' h2, k3328]; omega)]
      exact (crfT w' htK (by omega) h2 h3 (fun _ => ⟨by omega, h4⟩)).trans
        (hk.ctw off (by omega) h2 h3)
    rw [← esch]
    refine vxa_sched_congr (Or.inl (L.mem_wr_same haS)) (Or.inr (Or.inr hstv)) ?_ ?_ ?_
    · rw [scA_eq]; exact kw 3464#u64 (by simp) (by simp) (by simp) (by simp)
    · exact kw 3592#u64 (by simp) (by simp) (by simp) (by simp)
    · rw [hsct]
      unfold LawfulStore.rmax
      obtain ⟨hma, hmr, -, -⟩ := P.lay.scmax _ _ (P.hSc _ hcs)
      have hns : maxA (L.cscW s) ≠ stA (L.curW s) := fun e => by
        rw [e, hstR] at hmr; cases hmr
      rw [L.mem_wr_ne haS hma (fun e => hns (UScalar.eq_of_val_eq e).symm)]
      exact (crfK w' hma (by rw [hmr]; simp) (by rw [hmr]; simp) hns (fun t _ e => by rw [hmr] at e; cases e)).trans
        (hk.far _ hma (by rw [hmr]; simp) (by rw [hmr]; simp))
  have pf := post_of_ok (vxa_crun_fwS ar hA Y a1 (L.curW s) stop w1 w2 w3 ht' hbuf hal hcA
    (by rw [hrv]; exact hv0) hsk) ecr
  try simp only [WP.uncurry'_pair] at pf
  obtain ⟨wf0, hrun2⟩ := pf
  rw [hrv] at wf0
  -- `check_budget`: sufficient, so it returns `s2`
  have hstN : ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ stA (L.curW s) := fun o ho e => by
    have hr := B.nodeReg o ho
    rw [e, hstR] at hr; cases hr
  have kN0 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s (L.cpu s) o) = L.mem X1 (L.nodeAt s (L.cpu s) o) := fun o ho h8 => by
    have hr := B.nodeReg o ho
    exact crfK wf0 (nodeAt_aligned B.np ho h8) (by rw [hr]; simp) (fun e => by rw [hr] at e; cases e)
      (hstN o ho) (fun t _ e => by rw [hr] at e; cases e)
  have kS0 : ∀ b, Aligned b → region K.toKLayout b = .sc (L.cscW s) → L.mem s2 b = L.mem X1 b :=
    fun b ha hr => crfK wf0 ha (by rw [hr]; simp) (by rw [hr]; simp) (fun e => by rw [e, hstR] at hr; cases hr)
      (fun t _ e => by rw [hr] at e; cases e)
  have ecs2 : sched.cur_sc st s2 = ok (L.cscW s2) := eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)
  have hsuf := vxa_hsufK (a2 := a2) hw hK B hk (wf0.1.trans kY) (wf0.2.1.trans cY) kN0 kS0 eb (L.cscW s2) _ ecs2
    (consumed_ok s2)
  rw [check_budget_suf ar ecs2 (consumed_ok s2) hsuf] at ecb
  have e3 := ok_inj_ff ecb
  simp only [Prod.mk.injEq] at e3
  obtain ⟨-, rfl, rfl⟩ := e3
  -- what `s2` kept
  have k2 : L.ksb s2 = L.ksb s := wf0.1.trans kY
  have c2 : L.cpu s2 = L.cpu s := wf0.2.1.trans cY
  have e2N : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c2, nodeAt_of_ksb k2]
  have eA21 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt X1 (L.cpu X1) o := fun o => (e2N o).trans (e1N o).symm
  have nd21 : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s (L.cpu s) o) = L.mem X1 (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8
    exact kN0 o ho h8
  have ndS : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.CUR_TIME.val →
      o.val ≠ layout.node.CONSUMED.val → L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8 h1 h2
    rw [e2N, nd21 o ho h8]; exact hk.node o ho h8 h1 h2
  have hcur2 : L.curW s2 = L.curW s := by
    unfold LawfulStore.curW
    exact ndS _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD, layout.node.CUR_TIME]) (by simp [layout.node.CUR_THREAD, layout.node.CONSUMED])
  have hcs2 : L.cscW s2 = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    exact ndS _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
  have ctK : ∀ off : U64, 3328 < off.val → off.val < 4096 → off.val % 8 = 0 → off.val ≠ 3672 →
      L.mem s2 (core.num.U64.wrapping_add (L.curW s) off) = L.mem s (core.num.U64.wrapping_add (L.curW s) off) :=
    fun off h1 h2 h3 h4 => (crfT wf0 htK (by omega) h2 h3
      (fun _ => ⟨by omega, h4⟩)).trans (hk.ctw off (by omega) h2 h3)
  have tS : ∀ y ∈ T, ∀ off : U64, 3328 < off.val → off.val < 4096 → off.val % 8 = 0 → off.val ≠ 3672 →
      L.mem s2 (core.num.U64.wrapping_add y off) = L.mem s (core.num.U64.wrapping_add y off) := by
    intro y hy off h1 h2 h3 h4
    by_cases hyc : y = L.curW s
    · rw [hyc]; exact ctK off h1 h2 h3 h4
    have hyK := P.hT y hy
    have hr : region K.toKLayout (core.num.U64.wrapping_add y off) = .tcb y := P.lay.base.tcbw y hyK off (by omega) h2
    refine (crfT wf0 hyK (by omega) h2 h3 (fun e => absurd e hyc)).trans
      (hk.far _ (field_aligned (hT y hy) h2 h3) (by rw [hr]; simp) ?_)
    rw [hr]; intro e; injection e with e; exact hyc e
  have sS1 : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem s2 b = L.mem X1 b := by
    intro c hc b ha hi
    have hr := P.lay.base.scw c (Z c) (P.hSc c hc) b hi
    refine crfK wf0 ha (by rw [hr]; simp) (by rw [hr]; simp) ?_ (fun t _ e => by rw [hr] at e; cases e)
    intro e
    rw [e, hstR] at hr
    cases hr
  have sS : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → L.mem s2 b = L.mem s b := by
    intro c hc b ha hi
    have hr := P.lay.base.scw c (Z c) (P.hSc c hc) b hi
    exact (sS1 c hc b ha hi).trans (hk.far b ha (by rw [hr]; simp) (by rw [hr]; simp))
  -- the release head at `s2`
  have hrs : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → ∃ zr, L.mem s2 (rhA (L := L) s2) ∈ T ∧
      VxRS (st := st) K Locks s (scA (L.mem s2 (rhA (L := L) s2))) ∧
      SCq st s2 Ω (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2)))) zr ∧
      L.rmax s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2)))) ≠ 0#u64 ∧
      (∀ b, InSC (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2)))) zr b → Aligned b → VxRS (st := st) K Locks s b) ∧
      (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))) ≠ L.cscW s2 →
        ∀ b, InSC (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2)))) zr b → Outside b (L.cscW s2) (Z (L.cscW s))) ∧
      (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))) = L.cscW s2 → zr = Z (L.cscW s)) := by
    have e0 : L.mem s2 (rhA (L := L) s2) = L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) :=
      ndS _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
        (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
        (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
    rw [e0, hcs2]
    intro hne
    obtain ⟨r1, r2, r3, r4, r5⟩ := rel_facts hI hne
    generalize hrh : L.mem s (L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD) = rh at hne r1 r2 r3 r4 r5 ⊢
    have esc : L.mem s2 (scA rh) = L.mem s (scA rh) := by
      rw [scA_eq]; exact tS rh r1 3464#u64 (by simp) (by simp) (by simp) (by simp)
    rw [esc]
    have hqr := scq_of hO hS r4
    have hcore : L.mem s (fld (L.mem s (scA rh)) 16#u64) = L.cpu s := by
      rw [← scCore_fld, hX.2.2.aff _ r1 r3, r2]
    refine ⟨Z (L.mem s (scA rh)), r1,
      B.rdGate hK (off := 3464#u64) (P.hT _ r1) (by simp) (by simp) (by simp) (by simp [GateField]),
      vxa_scq_agree hqr (sS _ r4), ?_,
      fun b hb ha => B.rdSc hK hcore ha (P.lay.base.scw _ _ (P.hSc _ r4) b hb), fun hn b hb => ?_,
      fun e => by rw [e]⟩
    · unfold LawfulStore.rmax
      rw [sS _ r4 _ hqr.2.2.2.2 hqr.2.2.2.1]; exact r5
    · have := hO.scDisj _ r4 _ hcs hn
      unfold Outside; unfold InSC at hb; omega
  -- the earliest timer at `s2`
  have eTX : L.mem X1 (L.nodeAt X1 (L.cpu X1) layout.node.TIMER_MIN) =
      L.mem s (L.nodeAt s (L.cpu s) layout.node.TIMER_MIN) := by
    rw [e1N]
    exact hk.node _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have eA : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s2 (L.nodeAt s2 (L.cpu s2) o) = L.mem X1 (L.nodeAt X1 (L.cpu X1) o) := fun o h1 h2 => by
    rw [e2N, nd21 o h1 h2, ← e1N o]
  have htd : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 → L.mem s2 (tmA (L := L) s2) ∈ T ∧
      VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.mem s2 (tmA (L := L) s2)) 3528#u64) := by
    have e0 : L.mem s2 (tmA (L := L) s2) = L.mem X1 (L.nodeAt X1 (L.cpu X1) layout.node.TIMER_MIN) :=
      eA _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
    rw [e0]
    intro hne
    have hne' := hne
    rw [eTX] at hne'
    refine ⟨?_, (vxa_rd1K (Locks := Locks) hK B hk).td hne⟩
    rw [eTX]; exact (tmin_facts (BXI.blk hI) hcC hne').1
  have hT2 : L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.TIMER_MIN) = 0#u64 ∨
      L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CUR_TIME) <
        L.mem s2 (tdA (L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.TIMER_MIN))) := by
    rw [eA _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]),
      eA _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]
    rcases (TInv.tm (BXI.blk hB1)).min _ hcC1 with hz | hmT
    · exact Or.inl hz
    rcases hT1 with h | h
    · exact Or.inl h
    right
    unfold tdA at h ⊢
    rw [crfT wf0 (P.hT _ hmT) (o := 3528#u64) (by simp) (by simp) (by simp)
      (fun _ => ⟨by simp, by simp⟩)]
    exact h
  have hRl : RelNone st s2 := by
    refine vxa_rel_keep hB1 eA21 ?_ ?_ ?_ sS1 hR1
    · rw [e1N]; exact nd21 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
    · unfold LawfulStore.curTime LawfulStore.nodeA
      exact eA _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
    · intro y hy
      rw [scA_eq]
      exact crfT wf0 (P.hT _ hy) (o := 3464#u64) (by simp) (by simp) (by simp)
        (fun _ => ⟨by simp, by simp⟩)
  have hact2 : L.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    unfold LawfulStore.actionW
    rw [eA _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])]
    exact hact1
  -- `finish` at `s2`
  have rCt : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VxWS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) ∧
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) :=
    fun off a b c d e f => B.ctWR hK hub a b c d e f
  obtain ⟨oF, hoF, eF⟩ := regA_eq ht' (r := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
  obtain ⟨oN, hoN, eN⟩ := regA_eq ht' (r := layout.reg.NEXT_IP) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])
  simp at hoF hoN
  refine vxa_finish (gS := gS) (R := VxRS (st := st) K Locks s) (W := W) ar hA s2 a2
    (zc := Z (L.cscW s)) (by rw [c2]; exact hcC) (by rw [c2]; exact hN.ksb k2) hT
    (fun b hb => (h0.omega b hb).ksb k2) (by rw [hcur2]; exact hcT)
    (by rw [hcur2, hcs2, scA_eq, ctK 3464#u64 (by simp) (by simp) (by simp) (by simp), ← scA_eq]; exact hsct)
    (by rw [hcs2]; exact vxa_scq_agree hcq (sS _ hcs))
    (by rw [hcs2]; unfold LawfulStore.rmax; rw [sS _ hcs _ hcq.2.2.2.2 hcq.2.2.2.1]; exact hmx0)
    (fun o h1 h2 => by rw [e2N]; exact ⟨(B.nodeWR hK o h1 h2).2, hW _ (B.nodeWR hK o h1 h2).1 (vxa_ndNode hK (B.nodeReg o h1))⟩)
    (by rw [hcs2]; exact B.scAccW hK hW)
    (by rw [hcur2]; exact B.rdGate hK (off := 3464#u64) htK (by simp) (by simp) (by simp) (by simp [GateField]))
    (by rw [k2]; exact B.rdKs hK (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
    (fun hne => by
      obtain ⟨zr, q1, q2, q3, q4, q5, q6, q7⟩ := hrs hne
      exact ⟨zr, q1, q2, q3, q4, q5, q6, q7⟩)
    htd hT2
    (fun hne => by
      obtain ⟨zr, -, q2, q3, q4, q5, -, -⟩ := hrs hne
      exact ⟨q2, ScAcc.head (W := fun _ => True) ⟨fun b ha hb => q5 b hb ha, fun _ _ _ => trivial, trivial⟩
        (q3.1 q4)⟩)
    hRl hact2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hcur2]; unfold yieldA; rw [ctK 3472#u64 (by simp) (by simp) (by simp) (by simp)]; exact hy0
  · rw [hcur2]; exact hrun2
  · rw [hcur2]
    exact (rCt 3472#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2
  · rw [hcur2]
    exact (rCt layout.tcb.STATE (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2
  · rw [hcur2, eF]
    exact (rCt oF (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).2
  · rw [hcur2, eN]
    exact hW _ (rCt oN (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).1 (vxa_ndT hK B htK (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · rw [hcur2]
    exact (rCt 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2

set_option maxHeartbeats 4000000 in
/-- **`hfn` of the plain exit** (module docstring): after `complete_run` and a sufficient `check_budget`,
`finish` runs the same on the guarded store. -/
theorem vxa_hfn (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st (VxWS (st := st) K Locks s)]
    (hub : K.vcpuOf (L.curW s) = 0#u64) (hf : vc.val + 4096 ≤ 2 ^ 64) (hv0 : vc ≠ 0#u64)
    {U : Set U64} (hUu : ∀ b ∈ U, b ∈ K.user) (hal : ∀ b ∈ U, Aligned b)
    (hsct : L.mem s (scA (L.curW s)) = L.cscW s) (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)
    (hstv : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM)
    (esch : sched.is_schedulable st s (L.curW s) = ok true)
    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)
    {a a1 : A} {X1 : S} {now : U64} (eu : sched.update_timestamp st ar s a = ok (X1, a1))
    (enow : sched.cur_time st X1 = ok now) (erel : localtimer.release_due st X1 (L.cpu s) = ok false)
    (edue : localtimer.timer_due st X1 (L.cpu s) now = ok false)
    (eb : sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true)
    (hbuf : RunBuf st U X1 (L.curW s)) (stop w1 w2 w3 : U64) :
    ∀ s2 a2 x s3 a3, vcpu.complete_run st ar X1 a1 (L.curW s) stop w1 w2 w3 = ok (s2, a2) →
      sched.check_budget st ar s2 a2 = ok (x, s3, a3) →
      localvm.finish gS ar s3 a3 = localvm.finish st ar s3 a3 :=
  vxa_hfnR ar hA hw hK P (W := VxWS (st := st) K Locks s) (fun _ h _ => h) hub hf hv0 hUu hal hsct hy0 hstv esch eq
    eu enow erel edue eb (E := fun _ => False) (fun _ h => h.elim) (WritesIn.refl X1 _) hbuf stop w1 w2 w3

end hfn

end Fl4ProofsA64.P2.PathObl
