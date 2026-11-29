/-
# P2 (AArch64 vcpu run, line P2-A64V gen 6): the plain exit's accepted tail on the checked store (`hfin`)

`vexitA_gs_of` (`P2/VexitAWalk.lean`) asks the plain exit's accepted tail `vxTail` (`complete_run`,
`check_budget`, `localvm.finish` at the post-`update_timestamp` state `X1`) to answer as on `st` (`hfin`). This
module composes it, on any store answering `VxRS K Locks s` reads as `st` and writing as `st` the `VxWS K Locks s`
words that decide no owner (`hW`; `VxWS` itself for `PathObl.acc`, P2-A64's checked store `PathObl.gd` for
`PathObl.move`) and `ct`'s `STATE` with `RUNNING` (`hwS`):

* `vxa_ndT`, `vxa_ndNode`, **`VBase.scAccW`**: the words the tail writes decide no owner (a TCB word off the
  deciding offsets, a node word, the current SC's ring and `CONSUMED` words), so `hW` covers them;
* **`vxa_hsufK`**: gen 5's `vxa_hsuf` from keep facts (node words, the current SC's words) instead of a write set;
* **`vxa_hfnR`**: gen 5's `vxa_hfn` for such a store and with `complete_run` started at a state `Y` reached from
  `X1` by other threads' register writes (`ORegW`, for the HVC exit's guest `ELR_EL1`); the proof is `vxa_hfn`'s,
  each keep across `X1 → Y` added (`crfK`, `crfT`);
* **`vxa_hfinR`**: `hfin` for the plain exit, from `vexitA_split` (the checks' results), `vxa_crunR` (no `hvr`),
  `guard_suf` with `vxa_hsuf`, and `vxa_hfnR`, through `vxa_tail_of`; the run frame at `X1` is `VxPreR.buf`'s,
  carried over `update_timestamp` (`RunBuf.of_eq`).

Premises: `WcetConst` [P]; `VxPreR`'s (`P2/VexitAR.lean`).
-/
import Fl4ProofsA64.P2.VexitAR
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld GateField TimerField GField)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu Special wpermV_of_own)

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
      sporadic.sufficient st ar s2 a2 sc c = ok true := by
  intro sc c esc ec
  have hsc : sc = L.cscW s2 := ok_inj_ff (esc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)))
  have hc : c = L.mem s2 (cnA (L := L) s2) := ok_inj_ff (ec.symm.trans (consumed_ok s2))
  subst hsc hc
  have e2 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c2, nodeAt_of_ksb k2]
  have ecs : L.cscW s2 = L.cscW s := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [e2, kN _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])]
    exact hk.node _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
  have ecn : L.mem s2 (cnA (L := L) s2) = L.mem X1 (cnA (L := L) X1) := by
    show L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) = L.mem X1 (L.nodeAt X1 (L.cpu X1) layout.node.CONSUMED)
    rw [e2, hk.nodeAt]
    exact kN _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  rw [ecs, ecn]
  have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
  obtain ⟨-, hwd⟩ := P.scHead hK (Locks := fun _ _ => False) hcur ((P.bxi.2.2.2.2.act _ hcur).1 P.csc)
    (by rw [← scCore_fld]; exact P.cscCore)
  have kp : ∀ b, (b = headA (L.cscW s) ∨ b = rtA (L.cscW s) (L.rhead s (L.cscW s)) ∨
      b = raA (L.cscW s) (L.rhead s (L.cscW s))) → L.mem s2 b = L.mem X1 b ∧ L.mem X1 b = L.mem s b := by
    intro b hb
    obtain ⟨ha, hr⟩ := hwd b hb
    exact ⟨kS b ha hr, hk.far b ha (by rw [hr]; simp) (by rw [hr]; simp)⟩
  have eh1 : L.rhead X1 (L.cscW s) = L.rhead s (L.cscW s) := (kp _ (Or.inl rfl)).2
  have eh2 : L.rhead s2 (L.cscW s) = L.rhead X1 (L.cscW s) := (kp _ (Or.inl rfl)).1
  have erf : L.refill s2 (L.cscW s) (L.rhead X1 (L.cscW s)) = L.refill X1 (L.cscW s) (L.rhead X1 (L.cscW s)) := by
    unfold LawfulStore.refill
    rw [eh1, (kp _ (Or.inr (Or.inl rfl))).1, (kp _ (Or.inr (Or.inr rfl))).1]
  rw [vxa_suff_congr hw a1 a2 _ _ eh2 erf]
  exact hs1

end hsuf

/-! ## `hfn` on the checked store -/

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


/-- The run frame at the post-`update_timestamp` state (`VxPreR.buf` carried over the timestamp's two node
words). -/
theorem vxa_bufX (hA : P0.ArchTotal ar) (hK : RegionOKV K) (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hv0 : vc ≠ 0#u64) {a a1 : A} {X1 : S} (eu : sched.update_timestamp st ar s a = ok (X1, a1)) :
    ∃ U : Set U64, (∀ b ∈ U, b ∈ K.user) ∧ (∀ b ∈ U, Aligned b) ∧ RunBuf st U X1 (L.curW s) := by
  have B := P.toVBase
  have h0 := P.bxi.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := h0.tcbs _ hcT
  have hvK := P.vcK hv0
  have hf := P.vfit hv0
  obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu' := eu
  rw [update_timestamp_ok ar B.np hn] at eu'
  have eS := (Prod.mk.inj (ok_inj_ff eu')).1
  have hk : XKeep (st := st) (K := K) s X1 := by rw [← eS]; exact B.utKeepX hK n
  obtain ⟨U, hUu, hal, hb⟩ := P.buf
  refine ⟨U, hUu, hal, RunBuf.of_eq hb ?_ (hk.ctw 3672#u64 (by simp) (by simp) (by simp)) ?_⟩
  · -- the buffer slot's two words are not the timestamp words
    have hct := ct_cn (L := L) B.np
    have a64 : Aligned (sbWordA (L.curW s)) := by rw [sbWordA_eq]; exact field_aligned ht' (by simp) (by simp)
    have a72 : Aligned (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64) := by
      rw [sbWordA8_eq]; exact field_aligned ht' (by simp) (by simp)
    have nf : ∀ o : U64, o.val < 4288 → ∀ K' : U64, K'.val < 4096 →
        L.nodeAt s (L.cpu s) o ≠ core.num.U64.wrapping_add (L.curW s) K' :=
      fun o ho K' hK' => node_ne_field B.np ho hcT ht' hK'
    rw [← eS]
    unfold utW
    rw [cap_wr _ hct.2.1 ⟨a64, by rw [sbWordA_eq]; exact nf _ (by simp [layout.node.CONSUMED]) _ (by simp)⟩
        ⟨a72, by rw [sbWordA8_eq]; exact nf _ (by simp [layout.node.CONSUMED]) _ (by simp)⟩,
      cap_wr _ hct.1 ⟨a64, by rw [sbWordA_eq]; exact nf _ (by simp [layout.node.CUR_TIME]) _ (by simp)⟩
        ⟨a72, by rw [sbWordA8_eq]; exact nf _ (by simp [layout.node.CUR_TIME]) _ (by simp)⟩]
  · rw [← P.vcg]
    show L.mem X1 (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) = L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET)
    have k : vcpu.RUN_OFFSET.val < 4096 := by simp
    have hro : (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET).val = vc.val + vcpu.RUN_OFFSET.val :=
      vlj_wa_val (by omega)
    have hin : InVcpu K vc (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) := ⟨hvK, by unfold InW; omega⟩
    have hr := hK.none _ _ hin
    exact hk.far _ (P.vcWR hK hf hv0 (o := vcpu.RUN_OFFSET) (by simp) (by simp) (by simp)).1.1
      (by rw [hr]; simp) (by rw [hr]; simp)

set_option maxHeartbeats 4000000 in
/-- **`hfin` of the plain exit** (module docstring). -/
theorem vxa_hfinR (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} {W : U64 → Prop} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st W]
    (hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b → W b)
    (hwS : SWr gS st (L.curW s) sched.TS_RUNNING)
    {a : A} {stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)} {s' : S} {a' : A}
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok (true, s', a')) :
    ∀ X1 a1, sched.update_timestamp st ar s a = ok (X1, a1) →
      vxTail ar st X1 a1 (L.curW s) stop w1 w2 w3 = ok (true, s', a') →
      vxTail ar gS X1 a1 (L.curW s) stop w1 w2 w3 = ok (true, s', a') := by
  intro X1 a1 eu ht
  obtain ⟨hstv, hv0, eok, esch, eq, -, X1', a1', now, eu', enow, eb, eaq, -, -⟩ := vexitA_split ar h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff (eu.symm.trans eu'))
  obtain ⟨-, hy0, hsct, -⟩ := vxa_current_vm_ok_true eok
  obtain ⟨edue, erel⟩ := vxa_aq_true eaq
  have B := P.toVBase
  have h0 := P.bxi.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := h0.tcbs _ hcT
  have hvK := P.vcK hv0
  have hf := P.vfit hv0
  obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu'' := eu
  rw [update_timestamp_ok ar B.np hn] at eu''
  have eS := (Prod.mk.inj (ok_inj_ff eu'')).1
  have hk : XKeep (st := st) (K := K) s X1 := by rw [← eS]; exact B.utKeepX hK n
  obtain ⟨U, hUu, hal, hbX⟩ := vxa_bufX ar hA hK P hv0 eu
  have hcr := vxa_crunR ar hA hK P hW hwS hv0 eu (E := fun _ => False) (fun _ h => h.elim)
    (WritesIn.refl X1 _) stop w1 w2 w3 hbX hUu hal
  have hN1 : NodePlaced st T X1 (L.cpu X1) := by rw [hk.cpu]; exact B.np.ksb hk.ksb
  have hrv1 : L.mem X1 (runVcpuA (L.curW s)) = vc := by
    rw [P.vcg]; exact hk.ctw 3672#u64 (by simp) (by simp) (by simp)
  have hcA : Aligned (core.num.U64.wrapping_add (L.mem X1 (runVcpuA (L.curW s))) vcpu.RUN_CALLER) := by
    rw [hrv1]; exact (P.vcWR hK hf hv0 (o := vcpu.RUN_CALLER) (by simp) (by simp) (by simp)).1.1
  rw [vxa_tail_of ar hcr ?_ ?_]
  · exact ht
  · intro s2 a2 ecr
    have wf := post_of_ok (vxa_crun_fw ar hA X1 a1 (L.curW s) stop w1 w2 w3 ht' hN1 hbX hal hcA) ecr
    try simp only [WP.uncurry'_pair] at wf
    rw [hrv1] at wf
    have hsuf := vxa_hsuf (a2 := a2) hw hK B hUu hvK hf hk wf eb
    have k2 : L.ksb s2 = L.ksb s := wf.1.trans hk.ksb
    have c2 : L.cpu s2 = L.cpu s := wf.2.1.trans hk.cpu
    have e2 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c2, nodeAt_of_ksb k2]
    refine Fl4ProofsA64.P2.sched.check_budget.guard_suf ar s2 a2 ?_ ?_ ?_ hsuf
    · rw [e2]; exact B.rdNode hK _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    · rw [e2]; exact B.rdNode hK _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
    · intro sc esc
      have hsc : sc = L.cscW s2 := ok_inj_ff (esc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)))
      have ecs : L.cscW s2 = L.cscW s := by
        have e := vxa_crf_node hK B hUu hvK hf hk wf (o := layout.node.CUR_SC) (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION])
        unfold LawfulStore.cscW LawfulStore.nodeA
        rw [e, hk.nodeAt]
        exact hk.node _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
      rw [hsc, ecs]
      have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
      obtain ⟨hR, hwd⟩ := B.scHead hK (Locks := Locks) hcur ((P.bxi.2.2.2.2.act _ hcur).1 P.csc)
        (by rw [← scCore_fld]; exact P.cscCore)
      obtain ⟨ha, hr⟩ := hwd _ (Or.inl rfl)
      have eh : L.rhead s2 (L.cscW s) = L.rhead s (L.cscW s) := by
        unfold LawfulStore.rhead
        refine (vxa_crf_keep hK B hUu hvK hf wf ha (by rw [hr]; simp) (by rw [hr]; simp) ?_).trans
          (hk.far _ ha (by rw [hr]; simp) (by rw [hr]; simp))
        intro e
        rw [e, hk.nodeAt] at hr
        rw [B.nodeReg _ (by simp [layout.node.SCHED_ACTION])] at hr
        cases hr
      unfold RdHead at *
      rw [eh]; exact hR
  · intro s2 a2 x s3 a3 ecr ecb
    exact vxa_hfnR ar hA hw hK P.toVxPre hW P.hub hf hv0 hUu hal hsct hy0 hstv esch eq eu enow erel edue eb
      (E := fun _ => False) (fun _ h => h.elim) (WritesIn.refl X1 _) hbX stop w1 w2 w3 s2 a2 x s3 a3 ecr ecb

end hfn

end Fl4ProofsA64.P2.PathObl
