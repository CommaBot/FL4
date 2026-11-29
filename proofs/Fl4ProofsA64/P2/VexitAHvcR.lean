/-
# P2 (AArch64 vcpu run, line P2-A64V gen 6): the HVC exit's accepted tail on the checked store (`hfinH`)

An HVC exit (`hvc = some (g, elr)`) runs `vxTailH`: after `update_timestamp` (state `X1`) it reads the guest's
`ELR_EL1` and may rewrite it (state `s2`), then runs `vxTail`'s steps at `s2`. The guest `g` is `vc`'s bound thread
(`vexitA_split`, `vxa_vcpu_guest`), a thread of `T` (`VxPreR.gbind`) other than the current one (its `VCPU` names
`vc ≠ 0`, the current thread's is 0: `VxPreR.hub`), so its `ELR_EL1` word is an `ORegW` word and gen 6's
`vxa_crunR` / `vxa_hfnR` apply at `s2`:

* `vxa_hsufK2`: `vxa_hsufK` with the node keep facts for `CUR_SC` and `CONSUMED` only (a `complete_run` frame
  that may write `SCHED_ACTION`);
* `cap_of_wi`: a capability read across a step that misses its two words;
* **`vxa_tailR`**: `vxTail` from a state `Y` reached from `X1` by other threads' register writes runs the same on
  the checked store, given the exit's checks (`vxa_hfinR`'s steps, at `Y`);
* **`vxa_hfinHR`**: `hfinH` for the HVC exit: the `ELR_EL1` read and write are rule 8's `lock vc` words (gen 3 /
  gen 5's `VxPre.gregR` / `gregW`; the write decides no owner, `OwnMapV.greg_nondec`), then `vxa_tailR`.

Premises: `hg0` [P] (Architect 21:12Z: fl4-kernel-aarch64 `entry.rs:415-417` reports the HVC of `guest_tcb`, the
thread whose guest exited, a TCB, so the reported guest is not null; P1's `RunVcpuInv` does not state
`vc.TCB ≠ 0`); `WcetConst` [P]; `VxPreR`'s (`P2/VexitAR.lean`).
-/
import Fl4ProofsA64.P2.VexitAFinR
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld GateField TimerField GField)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu)

section hsuf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S}
variable {A : Type} {ar : machine.Arch A}

/-- **`vxa_hsufK` with the `CUR_SC` / `CONSUMED` node keeps only.** -/
theorem vxa_hsufK2 (hw : WcetConst ar) (hK : RegionOKV K) (P : VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    {X1 s2 : S} {a1 a2 : A} (hk : XKeep (st := st) (K := K) s X1)
    (k2 : L.ksb s2 = L.ksb s) (c2 : L.cpu s2 = L.cpu s)
    (kC : L.mem s2 (L.nodeAt s (L.cpu s) layout.node.CUR_SC) = L.mem X1 (L.nodeAt s (L.cpu s) layout.node.CUR_SC))
    (kM : L.mem s2 (L.nodeAt s (L.cpu s) layout.node.CONSUMED) =
      L.mem X1 (L.nodeAt s (L.cpu s) layout.node.CONSUMED))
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
    rw [e2, kC]
    exact hk.node _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
      (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
  have ecn : L.mem s2 (cnA (L := L) s2) = L.mem X1 (cnA (L := L) X1) := by
    show L.mem s2 (L.nodeAt s2 (L.cpu s2) layout.node.CONSUMED) = L.mem X1 (L.nodeAt X1 (L.cpu X1) layout.node.CONSUMED)
    rw [e2, hk.nodeAt]
    exact kM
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

/-- A capability read across a step that misses the slot's two words. -/
theorem cap_of_wi {X Y : S} {E : U64 → Prop} (w : WritesIn st X Y E) {sl : U64} (h0 : Aligned sl ∧ ¬ E sl)
    (h1 : Aligned (core.num.U64.wrapping_add sl 8#u64) ∧ ¬ E (core.num.U64.wrapping_add sl 8#u64)) :
    obj.Slot.cap st sl Y = obj.Slot.cap st sl X := by
  unfold obj.Slot.cap
  rw [L.read_pair_eq, L.read_pair_eq, w.2.2 _ h0.1 h0.2, w.2.2 _ h1.1 h1.2]

end hsuf

section tail
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **`vxTail` at a state past other threads' register writes, on the checked store** (module docstring). -/
theorem vxa_tailR (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} {W : U64 → Prop} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st W]
    (hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b → W b)
    (hwS : SWr gS st (L.curW s) sched.TS_RUNNING) (hv0 : vc ≠ 0#u64)
    (hsct : L.mem s (scA (L.curW s)) = L.cscW s) (hy0 : L.mem s (yieldA (L.curW s)) = 0#u64)
    (hstv : L.mem s (stA (L.curW s)) = sched.TS_RUNNING_VM)
    (esch : sched.is_schedulable st s (L.curW s) = ok true)
    (eq : localtimer.sched_quiet st s (L.cpu s) = ok true)
    {a a1 : A} {X1 : S} {now : U64} (eu : sched.update_timestamp st ar s a = ok (X1, a1))
    (enow : sched.cur_time st X1 = ok now) (erel : localtimer.release_due st X1 (L.cpu s) = ok false)
    (edue : localtimer.timer_due st X1 (L.cpu s) now = ok false)
    (eb : sporadic.sufficient st ar X1 a1 (L.cscW s) (L.mem X1 (cnA (L := L) X1)) = ok true)
    {E : U64 → Prop} (hE : ∀ b, E b → ORegW T (L.curW s) b) {Y : S} (wY : WritesIn st X1 Y E)
    {U : Set U64} (hbY : RunBuf st U Y (L.curW s)) (hUu : ∀ b ∈ U, b ∈ K.user) (hal : ∀ b ∈ U, Aligned b)
    (stop w1 w2 w3 : U64) :
    vxTail ar gS Y a1 (L.curW s) stop w1 w2 w3 = vxTail ar st Y a1 (L.curW s) stop w1 w2 w3 := by
  have B := P.toVBase
  have h0 := P.bxi.1.choose_spec.choose_spec
  have hTp : TcbPlaced T := h0.tcbs
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := hTp _ hcT
  have hvK := P.vcK hv0
  have hf := P.vfit hv0
  obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu'' := eu
  rw [update_timestamp_ok ar B.np hn] at eu''
  have eS := (Prod.mk.inj (ok_inj_ff eu'')).1
  have hk : XKeep (st := st) (K := K) s X1 := by rw [← eS]; exact B.utKeepX hK n
  have kY : L.ksb Y = L.ksb s := wY.1.trans hk.ksb
  have cY : L.cpu Y = L.cpu s := wY.2.1.trans hk.cpu
  have nEr : ∀ b, (∀ t, K.heap t = some .tcb → region K.toKLayout b ≠ .tcb t) → ¬ E b := by
    intro b hr he
    obtain ⟨t, o, htT', -, ho1, ho2, rfl⟩ := hE b he
    have htK' := P.hT t htT'
    exact hr t htK' (P.lay.base.tcbw t htK' o (by omega) (by omega))
  have nEc : ∀ off : U64, off.val < 4096 → ¬ E (core.num.U64.wrapping_add (L.curW s) off) := by
    intro off ho he
    obtain ⟨t, o, htT', hne, ho1, ho2, e⟩ := hE _ he
    exact tcb_word_ne ht' (hTp t htT') ho (by omega) (fun e' => absurd e'.symm hne) e
  have hcr := vxa_crunR ar hA hK P hW hwS hv0 eu hE wY stop w1 w2 w3 hbY hUu hal
  have hNY : NodePlaced st T Y (L.cpu Y) := by rw [cY]; exact B.np.ksb kY
  have hrvY : L.mem Y (runVcpuA (L.curW s)) = vc := by
    rw [P.vcg]
    exact (wY.2.2 _ (field_aligned ht' (K := 3672#u64) (by simp) (by simp)) (nEc 3672#u64 (by simp))).trans
      (hk.ctw 3672#u64 (by simp) (by simp) (by simp))
  have hcA : Aligned (core.num.U64.wrapping_add (L.mem Y (runVcpuA (L.curW s))) vcpu.RUN_CALLER) := by
    rw [hrvY]; exact (P.vcWR hK hf hv0 (o := vcpu.RUN_CALLER) (by simp) (by simp) (by simp)).1.1
  refine vxa_tail_of ar hcr ?_ ?_
  · intro s2 a2 ecr
    have wf := post_of_ok (vxa_crun_fw ar hA Y a1 (L.curW s) stop w1 w2 w3 ht' hNY hbY hal hcA) ecr
    try simp only [WP.uncurry'_pair] at wf
    rw [hrvY] at wf
    have eSA : L.nodeAt Y (L.cpu Y) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
      rw [cY, nodeAt_of_ksb kY]
    have kp : ∀ b, Aligned b → region K.toKLayout b ≠ .none → region K.toKLayout b ≠ .tcb (L.curW s) →
        b ≠ L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION →
        (∀ t, K.heap t = some .tcb → region K.toKLayout b ≠ .tcb t) → L.mem s2 b = L.mem X1 b :=
      fun b ha h1 h2 h3 h4 => (vxa_crf_keep hK B hUu hvK hf wf ha h1 h2 (by rw [eSA]; exact h3)).trans
        (wY.2.2 b ha (nEr b h4))
    have k2 : L.ksb s2 = L.ksb s := wf.1.trans kY
    have c2 : L.cpu s2 = L.cpu s := wf.2.1.trans cY
    have e2 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s (L.cpu s) o := fun o => by rw [c2, nodeAt_of_ksb k2]
    have kNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ layout.node.SCHED_ACTION.val →
        L.mem s2 (L.nodeAt s (L.cpu s) o) = L.mem X1 (L.nodeAt s (L.cpu s) o) := by
      intro o ho h8 hsa
      have hr := B.nodeReg o ho
      refine kp _ (nodeAt_aligned B.np ho h8) (by rw [hr]; simp) (fun e => by rw [hr] at e; cases e) ?_
        (fun t _ e => by rw [hr] at e; cases e)
      intro e
      have e' := congrArg UScalar.val e
      rw [nodeAt_val B.np ho, nodeAt_val B.np (by simp [layout.node.SCHED_ACTION])] at e'
      omega
    have kS0 : ∀ b, Aligned b → region K.toKLayout b = .sc (L.cscW s) → L.mem s2 b = L.mem X1 b :=
      fun b ha hr => kp b ha (by rw [hr]; simp) (by rw [hr]; simp)
        (fun e => by rw [e, B.nodeReg _ (by simp [layout.node.SCHED_ACTION])] at hr; cases hr)
        (fun t _ e => by rw [hr] at e; cases e)
    have hsuf := vxa_hsufK2 (a2 := a2) hw hK B hk k2 c2
      (kNd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
        (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION]))
      (kNd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
        (by simp [layout.node.CONSUMED, layout.node.SCHED_ACTION])) kS0 eb
    refine Fl4ProofsA64.P2.sched.check_budget.guard_suf ar s2 a2 ?_ ?_ ?_ hsuf
    · rw [e2]; exact B.rdNode hK _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
    · rw [e2]; exact B.rdNode hK _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
    · intro sc esc
      have hsc : sc = L.cscW s2 := ok_inj_ff (esc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)))
      have ecs : L.cscW s2 = L.cscW s := by
        unfold LawfulStore.cscW LawfulStore.nodeA
        rw [e2, kNd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC, layout.node.SCHED_ACTION])]
        exact hk.node _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
          (by simp [layout.node.CUR_SC, layout.node.CUR_TIME]) (by simp [layout.node.CUR_SC, layout.node.CONSUMED])
      rw [hsc, ecs]
      have hcur : L.cscW s ∈ Scs := P.bxi.2.2.1.2.2.cur
      obtain ⟨hR, hwd⟩ := B.scHead hK (Locks := Locks) hcur ((P.bxi.2.2.2.2.act _ hcur).1 P.csc)
        (by rw [← scCore_fld]; exact P.cscCore)
      obtain ⟨ha, hr⟩ := hwd _ (Or.inl rfl)
      have eh : L.rhead s2 (L.cscW s) = L.rhead s (L.cscW s) := by
        unfold LawfulStore.rhead
        exact (kS0 _ ha hr).trans (hk.far _ ha (by rw [hr]; simp) (by rw [hr]; simp))
      unfold RdHead at *
      rw [eh]; exact hR
  · intro s2 a2 x s3 a3 ecr ecb
    exact vxa_hfnR ar hA hw hK P.toVxPre hW P.hub hf hv0 hUu hal hsct hy0 hstv esch eq eu enow erel edue eb
      hE wY hbY stop w1 w2 w3 s2 a2 x s3 a3 ecr ecb

set_option maxHeartbeats 4000000 in
/-- **`hfinH` of the HVC exit** (module docstring; `hg0` [P]). -/
theorem vxa_hfinHR (hA : P0.ArchTotal ar) (hw : WcetConst ar) (hK : RegionOKV K)
    (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} {W : U64 → Prop} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st W]
    (hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b → W b)
    (hwS : SWr gS st (L.curW s) sched.TS_RUNNING)
    {a : A} {stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)} {s' : S} {a' : A}
    (hg0 : ∀ g elr, hvc = some (g, elr) → g ≠ 0#u64)
    (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok (true, s', a')) :
    ∀ X1 a1 g elr, sched.update_timestamp st ar s a = ok (X1, a1) → hvc = some (g, elr) →
      vxTailH ar st X1 a1 (L.curW s) stop w1 w2 w3 g elr = ok (true, s', a') →
      vxTailH ar gS X1 a1 (L.curW s) stop w1 w2 w3 g elr = ok (true, s', a') := by
  intro X1 a1 g elr eu ehv ht
  obtain ⟨hstv, hv0, eok, esch, eq, hgg, X1', a1', now, eu', enow, eb, eaq, -, -⟩ := vexitA_split ar h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff (eu.symm.trans eu'))
  obtain ⟨-, hy0, hsct, -⟩ := vxa_current_vm_ok_true eok
  obtain ⟨edue, erel⟩ := vxa_aq_true eaq
  have hgne := hg0 g elr ehv
  have eg := vxa_vcpu_guest hv0 (hgg g elr ehv)
  subst eg
  obtain ⟨hgt, hgv, hgT⟩ := P.gbind hgne
  have hgct : L.mem s vc ≠ L.curW s := fun e => hv0 (by rw [← hgv, e, P.hub])
  have hgta := P.lay.base.tcbA _ hgt
  obtain ⟨oe, hoe, ee⟩ := regA_eq hgta (r := layout.reg.ELR_EL1) (by simp [layout.reg.ELR_EL1])
  have hoe' : oe.val = 512 := by rw [hoe]; simp [layout.reg.ELR_EL1]
  have hea : Aligned (regA (L.mem s vc) layout.reg.ELR_EL1) := by
    rw [ee]; exact field_aligned hgta (by omega) (by omega)
  have hE : ∀ b, b = regA (L.mem s vc) layout.reg.ELR_EL1 → ORegW T (L.curW s) b :=
    fun b hb => ⟨L.mem s vc, oe, hgT, hgct, by omega, by omega, hb.trans ee⟩
  obtain ⟨U, hUu, hal, hbX⟩ := vxa_bufX ar hA hK P hv0 eu
  have hgr : region K.toKLayout (regA (L.mem s vc) layout.reg.ELR_EL1) = .tcb (L.mem s vc) ∧
      (regA (L.mem s vc) layout.reg.ELR_EL1).val - (L.mem s vc).val = oe.val := by
    rw [ee]; exact hK.greg _ hgt oe ⟨by omega, by omega⟩
  have hgd := hgr.2
  refine (vxa_tailH_of ar (gS := gS)
    (obj.Tcb.reg.guard _ X1 _ (P.gregR hK hv0 hgt hgv (by simp [layout.reg.ELR_EL1])))
    (obj.Tcb.set_reg.guard _ X1 _ elr (hW _ (P.gregW hK hv0 hgt hgv (by simp [layout.reg.ELR_EL1]))
      (OwnMapV.greg_nondec hK hgr.1 ⟨by omega, by omega⟩))) ?_).trans ht
  intro s2 e2
  have wY : WritesIn st X1 s2 (· = regA (L.mem s vc) layout.reg.ELR_EL1) := by
    split at e2
    · rw [set_reg_ok'] at e2
      obtain rfl := ok_inj_ff e2
      exact writesIn_wr hea
    · obtain rfl := ok_inj_ff e2
      exact WritesIn.refl _ _
  -- the run frame at `s2`
  have B := P.toVBase
  have h0 := P.bxi.1.choose_spec.choose_spec
  have hcT : L.curW s ∈ T := h0.curT
  have ht' := h0.tcbs _ hcT
  have nEc : ∀ off : U64, off.val < 4096 →
      core.num.U64.wrapping_add (L.curW s) off ≠ regA (L.mem s vc) layout.reg.ELR_EL1 := by
    intro off ho e
    rw [ee] at e
    exact tcb_word_ne ht' hgta ho (by omega) (fun e' => absurd e'.symm hgct) e
  have hvK := P.vcK hv0
  have hf := P.vfit hv0
  have hbY : RunBuf st U s2 (L.curW s) := by
    refine RunBuf.of_eq hbX ?_ ?_ ?_
    · refine cap_of_wi wY ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rw [sbWordA_eq]; exact field_aligned ht' (by simp) (by simp)
      · rw [sbWordA_eq]; exact nEc _ (by simp)
      · rw [sbWordA8_eq]; exact field_aligned ht' (by simp) (by simp)
      · rw [sbWordA8_eq]; exact nEc _ (by simp)
    · exact wY.2.2 _ (field_aligned ht' (by simp) (by simp)) (nEc 3672#u64 (by simp))
    · have hk : XKeep (st := st) (K := K) s X1 := by
        obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
        have eu'' := eu
        rw [update_timestamp_ok ar B.np hn] at eu''
        have eS := (Prod.mk.inj (ok_inj_ff eu'')).1
        rw [← eS]; exact B.utKeepX hK n
      have hrv1 : L.mem X1 (runVcpuA (L.curW s)) = vc := by
        rw [P.vcg]; exact hk.ctw 3672#u64 (by simp) (by simp) (by simp)
      rw [hrv1]
      show L.mem s2 (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) = L.mem X1 (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET)
      have k : vcpu.RUN_OFFSET.val < 4096 := by simp
      have hro : (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET).val = vc.val + vcpu.RUN_OFFSET.val :=
        vlj_wa_val (by omega)
      have hin : InVcpu K vc (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) := ⟨hvK, by unfold InW; omega⟩
      have hr := hK.none _ _ hin
      refine wY.2.2 _ (P.vcWR hK hf hv0 (o := vcpu.RUN_OFFSET) (by simp) (by simp) (by simp)).1.1 fun e => ?_
      rw [e, hgr.1] at hr; cases hr
  exact vxa_tailR ar hA hw hK P hW hwS hv0 hsct hy0 hstv esch eq eu enow erel edue eb hE wY hbY hUu hal
    stop w1 w2 w3

end tail

end Fl4ProofsA64.P2.PathObl
