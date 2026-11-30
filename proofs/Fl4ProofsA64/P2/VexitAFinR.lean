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

Gen 7: `vxa_ndT`, `vxa_ndNode`, `VBase.scAccW`, `vxa_hsufK` and `vxa_hfnR` now live in `P2/VexitAMid.lean`
(statements unchanged; `vxa_hfn` is `vxa_hfnR`'s corollary, `vxa_hsufK` is `vxa_hsufK2`'s).
-/
import Fl4ProofsA64.P2.VexitAR
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld GateField TimerField GField)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu Special wpermV_of_own)

/-! ## `hfn` on the checked store -/

section hfn
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}
variable {A : Type} (ar : machine.Arch A)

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
  obtain ⟨U, hUu, hal, hb⟩ := P.buf hv0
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
