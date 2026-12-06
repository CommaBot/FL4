/-
P3 (aarch64, A64-P3 S4 W4): **`vcpu.check` refinement and `ScFinishVcpuA.S4FinishHookA`
discharge**:
- `VcpuXferStateA.ntfn_set_idle`: single-word `obj.Ntfn.set_state ... NTFN_IDLE` framing on
  `VcpuXferStateA` and `VcpuRunPresA`.
- `vcpu_check_s4_hookA`: discharges `ScFinishVcpuA.S4FinishHookA` directly from
  `complete_run_refinesA`.
- `vcpu_check_refinesA`: `vcpu.check st ar s a ct` refines `fl4VcpuCheck (specPtr ct)` on
  `VcpuXferStateA` (all 4 branches: non-`RunningVM`, `RunningVM` + `runVcpu = 0` recovery,
  `RunningVM` + `runVcpu ≠ 0` + no active bound notification, and `RunningVM` + `runVcpu ≠ 0` +
  active bound notification).

No new named premise.
-/
import Fl4ProofsA64.P3.VcpuRunLinkJA
import Fl4ProofsA64.P3.ScFinishVcpuA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem runVcpuA_eq (t : U64) : runVcpuA t = wa t 3672#u64 := rfl

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- Disjointness of a bound notification's state word `epTSA n` from the `VcpuXferStateA`
footprint (all VCPU pages, TCBs, SCs, CNode slots, `OS`, `Ub`, `ksb`, VSpace, and `ExtFootE`). -/
structure NtfnStateWordDisjA (Z : XSetsA) (OS Ub : Set U64) (ksb n : U64) : Prop where
  al : Aligned (epTSA n)
  ne_vc : ¬ VcPage Z.V (epTSA n)
  ne_ub : epTSA n ∉ Ub
  ne_tcb : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → epTSA n ≠ wa t K
  ne_sc : ∀ c ∈ Z.C, epTSA n ≠ wa c 24#u64 ∧ epTSA n ≠ wa c 72#u64 ∧ epTSA n ≠ maxA c ∧
    Aligned (wa c 24#u64) ∧ Aligned (wa c 72#u64) ∧ Aligned (maxA c)
  ne_ks : ∀ o : U64, o.val < ksSizeA → epTSA n ≠ wa ksb o
  ne_slot : ∀ y, SlotWA Z.th y →
    epTSA n ≠ y ∧ epTSA n ≠ wa y 8#u64 ∧ epTSA n ≠ wa y 16#u64 ∧ epTSA n ≠ wa y 24#u64
  ne_os : ∀ y ∈ OS,
    epTSA n ≠ y ∧ epTSA n ≠ wa y 8#u64 ∧ epTSA n ≠ wa y 16#u64 ∧ epTSA n ≠ wa y 24#u64
  ne_vs : ¬ VsFootA Z.Pp Z.S1 Z.Y ksb (epTSA n)
  ne_ext : ¬ ExtFootE Z.X Z.Y Z.T2 (epTSA n)
  ext_al : ∀ q, ExtFootE Z.X Z.Y Z.T2 q → Aligned q
  vs_al : ∀ q, VsFootA Z.Pp Z.S1 Z.Y ksb q → Aligned q

private theorem nodeAt_eq_wa_ksb_localA (s : S) (c o : U64) (hc : c.val < 128) (ho : o.val < 4288) :
    ∃ k : U64, k.val < ksSizeA ∧ L.nodeAt s c o = wa (L.ksb s) k :=
  nodeAt_eq_wa_ksbA (L := L) s c o hc ho

private theorem irqWordA_lt_ksSizeA (ksb i : U64) (hi : i.val < 5376) :
    ∃ k : U64, k.val < ksSizeA ∧ irqWordA ksb i = wa ksb k := by
  refine ⟨irqOffA i, ?_, rfl⟩
  unfold irqOffA ksSizeA
  simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
    UScalar.size, UScalarTy.numBits]
  have h224 : (224#u64).val = 224 := rfl
  have h8 : (8#u64).val = 8 := rfl
  rw [h224, h8]; omega

set_option maxHeartbeats 600000 in
/-- Writing `obj.NTFN_IDLE` into a bound notification's state word `epTSA n`, paired with
updating `σ.kheap (specPtr n)` to `.notification { ntfn with ntfnObj := .idleNtfn }`, preserves
`VcpuXferStateA` and `VcpuRunPresA`. -/
theorem VcpuXferStateA.ntfn_set_idle {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {n : U64} {ntfn : Fl4SpecA64.Notification}
    (hkn : σ.kheap (specPtr n) = some (.notification ntfn))
    (hND : NtfnStateWordDisjA Z OS Ub (L.ksb s) n) :
    let s1 := L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    let σ1 := updKSc σ (specPtr n) (.notification { ntfn with ntfnObj := .idleNtfn })
    VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 ∧
    L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
    VcpuRunPresA L Z OS s s1 σ σ1 := by
  intro s1 σ1
  have hksb1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
  have hne_t : ∀ t ∈ Z.T, specPtr n ≠ specPtr t := fun t ht e => by
    obtain ⟨xt, hkt, -⟩ := X.vcpu.core.tcb t ht; rw [← e, hkn] at hkt; cases hkt
  have hne_v : ∀ v ∈ Z.V, specPtr n ≠ specPtr v := fun v hv e => by
    obtain ⟨xv, hkv, -⟩ := X.vcpu.core.obj v hv; rw [← e, hkn] at hkv; cases hkv
  have hne_c : ∀ c ∈ Z.C, specPtr n ≠ scRenA m c := fun c hc e => by
    have hsc := X.j.1.sch.sc c hc
    obtain ⟨y, n0, hkc, -⟩ := hsc; rw [← e, hkn] at hkc; cases hkc
  have hwr_ne : ∀ {q : U64}, Aligned q → epTSA n ≠ q → L.mem s1 q = L.mem s q :=
    fun hq hne => mem_wr_neA hND.al hq hne
  have hne_tcb_word : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem s1 (wa t K) = L.mem s (wa t K) := fun t ht K hK hK8 =>
    hwr_ne (aligned_wa (by unfold Aligned; have := (hU.tcb_al t ht).align; omega) K hK8) (hND.ne_tcb t ht K hK)
  have hne_node : ∀ c : U64, c.val < 128 → ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s1 (L.nodeAt s c o) = L.mem s (L.nodeAt s c o) := fun c hc o ho ho8 => by
    obtain ⟨k, hk, heq⟩ := nodeAt_eq_wa_ksb_localA (L := L) s c o hc ho
    exact hwr_ne (X.vcpu.place.node_al c o ho8) (heq ▸ hND.ne_ks k hk)
  have hos : OSKeep st OS s s1 := fun y hy => by
    have hya := hU.al_os y hy
    exact ⟨hwr_ne hya (hND.ne_os y hy).1,
      hwr_ne (aligned_wa hya 8#u64 (by decide)) (hND.ne_os y hy).2.1,
      hwr_ne (aligned_wa hya 16#u64 (by decide)) (hND.ne_os y hy).2.2.1,
      hwr_ne (aligned_wa hya 24#u64 (by decide)) (hND.ne_os y hy).2.2.2⟩
  have hslot : ∀ y, SlotWA Z.th y →
      L.mem s1 y = L.mem s y ∧ L.mem s1 (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s1 (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s1 (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => by
      obtain ⟨h0, h8, h16, h24⟩ := hND.ne_slot y hy
      exact ⟨hwr_ne (hfa _ (.slot y _ hy (Or.inl rfl))) h0,
        hwr_ne (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) h8,
        hwr_ne (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) h16,
        hwr_ne (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) h24⟩
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem s1) y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hos y hy; unfold capAtA; rw [h0, h8]
  have hcap_sl : ∀ y, SlotWA Z.th y → capAtA (L.mem s1) y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hslot y hy; unfold capAtA; rw [h0, h8]
  have hrev_sl : ∀ y, SlotWA Z.th y → revA (L.mem s1) y = revA (L.mem s) y := fun y hy => by
    obtain ⟨-, -, -, h24⟩ := hslot y hy; unfold revA; rw [h24]
  have hSt : StateRelA Z.th (L.mem s1) σ1 := by
    refine ⟨fun p r hp => ?_, fun t ht => ?_⟩
    · obtain ⟨cs, hkp, hwf, hslots⟩ := X.j.1.st.cnode p r hp
      have hne : specPtr p ≠ specPtr n := fun e => by rw [e, hkn] at hkp; cases hkp
      refine ⟨cs, by rw [updKSc_other _ hne]; exact hkp, hwf, fun idx hidx => ?_⟩
      have hsr := hslots idx hidx
      unfold SlotRelA at hsr ⊢
      rw [hcap_sl _ (Or.inr ⟨p, r, hp, idx, hidx, rfl⟩)]; exact hsr
    · obtain ⟨xt, hkt, hslots⟩ := X.j.1.st.tcb t ht
      have htT : t ∈ Z.T := (X.j.1.thT t).1 ht
      refine ⟨xt, by rw [updKSc_other _ (hne_t t htT).symm]; exact hkt, fun i hi => ?_⟩
      have hsr := hslots i hi
      unfold SlotRelA at hsr ⊢
      rw [hcap_sl _ (Or.inl ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩)]; exact hsr
  have hCdt : CdtRelA st Z.th s1 σ1 Z.G := by
    have h0 := X.j.1.cdt
    refine ⟨h0.tree.keepO (fun y hy => hslot y (Or.inl hy)), h0.cdt, h0.cdt_slot,
      fun sl hsl => by rw [hrev_sl _ (absSlot_w hsl)]; exact h0.orig sl hsl,
      h0.par_slot, fun a' p' hp' => by
        have hp_sl : SlotWA Z.th p' := by
          obtain ⟨sl, hsl, hsl_a⟩ := h0.par_slot a' p' hp'
          have hcdt := h0.cdt sl hsl; rw [hsl_a, hp'] at hcdt
          cases hq : σ.cdt sl with
          | none => rw [hq] at hcdt; cases hcdt
          | some q =>
            rw [hq] at hcdt; simp only [Option.map_some, Option.some.injEq] at hcdt
            rw [← hcdt]; exact absSlot_w (h0.cdt_slot sl q hq).2
        rw [hrev_sl p' hp_sl]; exact h0.prev a' p' hp'⟩
  have hnode' : ∀ c ∈ Z.Cs,
      L.mem s1 (L.nodeAt s1 c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
      L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
      L.mem s1 (L.nodeAt s1 c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
      L.mem s1 (L.nodeAt s1 c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) := fun c hc => by
    simp only [nodeAt_ksb hksb1]
    exact ⟨hne_node c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
      hne_node c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
      hne_node c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
      hne_node c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩
  have hSch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s1 σ1 m := by
    have h0 := X.j.1.sch
    exact {
      core := by rw [hcpu1]; exact h0.core
      cpuCs := by rw [hcpu1]; exact h0.cpuCs
      curOfW := fun c hc => by rw [(hnode' c hc).1]; exact h0.curOfW c hc
      curScOfW := fun c hc => by rw [(hnode' c hc).2.2.1]; exact h0.curScOfW c hc
      cur := h0.cur
      csc := h0.csc
      idle := by unfold LawfulStore.idleW; rw [hcpu1, nodeAt_ksb hksb1, hne_node _ hcpu layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]; exact h0.idle
      idleOf := fun c hc => by rw [(hnode' c hc).2.1]; exact h0.idleOf c hc
      idleScOf := fun c hc => by rw [(hnode' c hc).2.2.2]; exact h0.idleScOf c hc
      act := by unfold LawfulStore.actionW; rw [hcpu1, nodeAt_ksb hksb1, hne_node _ hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide)]; exact h0.act
      time := by unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcpu1, nodeAt_ksb hksb1, hne_node _ hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide)]; exact h0.time
      aff := fun t ht => by
        unfold affA; rw [hne_tcb_word t ht 3520#u64 (by decide) (by decide)]
        exact h0.aff t ht
      affT := h0.affT
      tcb := fun t ht => by
        obtain ⟨xt, hkt, hst, hsc0⟩ := h0.tcb t ht
        refine ⟨xt, by rw [updKSc_other _ (hne_t t ht).symm]; exact hkt, ?_, ?_⟩
        · rw [stA_eq, hne_tcb_word t ht 3328#u64 (by decide) (by decide), ← stA_eq]; exact hst
        · rw [scA_eq, hne_tcb_word t ht 3464#u64 (by decide) (by decide), ← scA_eq]; exact hsc0
      sc := fun c hc => by
        have hne_c' : scRenA m c ≠ specPtr n := (hne_c c hc).symm
        obtain ⟨y, n0, hkc, hrest⟩ := h0.sc c hc
        refine ⟨y, n0, by rw [updKSc_other _ hne_c']; exact hkc, ?_⟩
        rw [hwr_ne (hND.ne_sc c hc).2.2.2.1 (hND.ne_sc c hc).1]
        exact hrest
      scOff := h0.scOff }
  have hIrq : IrqRelA (L.mem s1) (L.ksb s1) σ1 := by
    have h0 := X.j.1.irq
    refine ⟨fun i hi => ?_, by rw [hksb1]; exact h0.node, by rw [hksb1]; exact h0.nodeHi⟩
    rw [hksb1]
    obtain ⟨k, hk, heq⟩ := irqWordA_lt_ksSizeA (L.ksb s) i hi
    rw [hwr_ne (hfa _ (.nslot _ (.irq i hi))) (heq ▸ hND.ne_ks k hk)]; exact h0.st i hi
  have hRest : SchedRestA (L := L) Z s1 σ1 m := by
    have h0 := X.j.1.rest
    exact {
      rq := fun p hp => by rw [hcpu1]; exact h0.rq p hp
      rqDom := h0.rqDom
      rel := by rw [hcpu1]; exact h0.rel
      consumed := by rw [hcpu1, nodeAt_ksb hksb1, hne_node _ hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide)]; exact h0.consumed
      repr := by rw [hcpu1, nodeAt_ksb hksb1, hne_node _ hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)]; exact h0.repr
      curDom := by rw [hksb1, hwr_ne (hfa _ (.nslot _ (.glob _ (Or.inl rfl)))) (hND.ne_ks 8#u64 (by unfold ksSizeA; decide))]; exact h0.curDom
      domTime := by rw [hksb1, hwr_ne (hfa _ (.nslot _ (.glob _ (Or.inr rfl)))) (hND.ne_ks 16#u64 (by unfold ksSizeA; decide))]; exact h0.domTime
      prio := fun t ht => by
        obtain ⟨x, hkt, h1, h2, h3⟩ := h0.prio t ht
        refine ⟨x, by rw [updKSc_other _ (hne_t t ht).symm]; exact hkt, h1, ?_, ?_⟩
        · unfold domA at h2 ⊢; rw [hne_tcb_word t ht 3432#u64 (by decide) (by decide)]; exact h2
        · unfold prioA at h3 ⊢; rw [hne_tcb_word t ht 3448#u64 (by decide) (by decide)]; exact h3
      scMem := fun t ht hnz => by
        rw [scA_eq, hne_tcb_word t ht 3464#u64 (by decide) (by decide), ← scA_eq] at hnz ⊢
        exact h0.scMem t ht hnz
      refillMax := fun c hc => by
        obtain ⟨y, n_sc, hks, hrm⟩ := h0.refillMax c hc
        refine ⟨y, n_sc, by rw [updKSc_other _ (hne_c c hc).symm]; exact hks, ?_⟩
        rw [hwr_ne (hND.ne_sc c hc).2.2.2.2.1 (hND.ne_sc c hc).2.1]; exact hrm }
  have hVs_kh : ∀ p, (∃ q ∈ Z.Pp, specPtr q = p) ∨ (∃ q ∈ Z.S1, specPtr q = p) ∨ (∃ q ∈ Z.Y, specPtr q = p) →
      σ1.kheap p = σ.kheap p := fun p hp => by
    apply updKSc_other
    intro e; subst e
    rcases hp with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [he, hkn] at hkp; cases hkp
    · obtain ⟨pt, hkp, -⟩ := X.j.1.vs.pt q hq; rw [he, hkn] at hkp; cases hkp
    · obtain ⟨hv0, hkp⟩ := X.j.2.2.2.obj q hq; rw [he, hkn] at hkp; cases hkp
  have hVs : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s1) (L.ksb s1) σ1 := by
    rw [hksb1]
    exact (X.j.1.vs.of_spec (σ' := σ1) rfl hVs_kh).of_mem fun b hb => hwr_ne (hND.vs_al b hb) (fun e => hND.ne_vs (e ▸ hb))
  have hExt_kh : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.X ∨ q ∈ Z.Y ∨ q ∈ Z.T2 → σ1.kheap (specPtr q) = σ.kheap (specPtr q) := fun q hq => by
    apply updKSc_other
    intro e
    rcases hq with hq | hq | hq | hq
    · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [e, hkn] at hkp; cases hkp
    · obtain ⟨es, hkp⟩ := X.j.2.2.1.obj q hq; rw [e, hkn] at hkp; cases hkp
    · obtain ⟨l1, hkp⟩ := X.j.2.2.2.obj q hq; rw [e, hkn] at hkp; cases hkp
    · obtain ⟨pt, hkp, -⟩ := X.j.1.ext.s2pt q hq; rw [e, hkn] at hkp; cases hkp
  have hExt : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s1) σ1 :=
    (X.j.1.ext.of_spec (σ' := σ1) rfl (fun q hq => hExt_kh q (by rcases hq with h | h | h <;> simp [h]))).of_mem
      fun b hb => hwr_ne (hND.ext_al b hb) (fun e => hND.ne_ext (e ▸ hb))
  have hJ : JAtZA (L := L) AR Z s1 a σ1 m :=
    { st := hSt, cdt := hCdt, sch := hSch, irq := hIrq, rest := hRest, ar := X.j.1.ar,
      place := by rw [hksb1]; exact X.j.1.place,
      thT := X.j.1.thT, csN := X.j.1.csN,
      idleT := fun c hc => by rw [(hnode' c hc).2.1]; exact X.j.1.idleT c hc,
      idleC := fun c hc => by rw [(hnode' c hc).2.2.2]; exact X.j.1.idleC c hc,
      curT := fun c hc => by rw [(hnode' c hc).1]; exact X.j.1.curT c hc,
      cscC := fun c hc => by rw [(hnode' c hc).2.2.1]; exact X.j.1.cscC c hc,
      ksFit := by rw [hksb1]; exact X.j.1.ksFit,
      scOffD := X.j.1.scOffD,
      cv := fun y hy => by rw [hcap_sl y (Or.inl hy)]; exact X.j.1.cv y hy,
      pml := fun y hy p mp asid hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.1.pml y hy p mp asid hc,
      vs := hVs, ext := hExt,
      vsu := by
        rw [hksb1]
        exact X.j.1.vsu.of_frame X.j.1.ext.xal (fun b hb => hb.elim
          (fun hb => hwr_ne (hND.ext_al b hb) (fun e => hND.ne_ext (e ▸ hb)))
          (fun hb => hwr_ne (hND.vs_al b hb) (fun e => hND.ne_vs (e ▸ hb))))
          ⟨rfl, fun p hp => hVs_kh _ (Or.inl ⟨p, hp, rfl⟩)⟩
          (PtClosedA.of_cap fun y hy => Or.inl (hcap_sl y (Or.inl hy))) }
  have hS2 : Stage2CoreA (L := L) Z s1 σ1 :=
    ⟨fun r hr => by rw [hExt_kh r (Or.inr (Or.inl hr))]; exact X.j.2.2.1.obj r hr,
     fun p es h => by
       by_cases hp : p = specPtr n
       · subst hp; rw [updKSc_same] at h; cases h
       · rw [updKSc_other _ hp] at h; exact X.j.2.2.1.back p es h,
     fun y hy p l mp asid va hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.2.2.1.cap y hy p l mp asid va hc⟩
  have hHV : HighVSpaceCoreA (L := L) Z s1 σ1 :=
    ⟨fun r hr => by rw [hExt_kh r (Or.inr (Or.inr (Or.inl hr)))]; exact X.j.2.2.2.obj r hr,
     fun p l1 h => by
       by_cases hp : p = specPtr n
       · subst hp; rw [updKSc_same] at h; cases h
       · rw [updKSc_other _ hp] at h; exact X.j.2.2.2.back p l1 h,
     fun y hy p mp asid hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.2.2.2.cap y hy p mp asid hc⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par s1 := X.tr.keepO hos
  have hty : TyKeepA σ σ1 :=
    TyKeepA.upd hkn (fun _ _ e => by cases e) (fun _ e => by cases e)
  have hCar : CarryA Z (L.mem s1) σ1 :=
    ⟨X.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
     X.car.2.of_keepA hty.1 hty.2 fun y hy => by
       rw [hcap_os y ((X.tr.lk.members y).1 hy).1]; exact CapFinEqA.refl _⟩
  have hF : FrameMemRelA Z OS Ub (L.ksb s1) (L.mem s1) σ1.machineState.underlyingMemory := by
    refine ⟨X.fmem.aligned,
      fun b hb => by rw [hwr_ne (X.fmem.aligned b hb) (fun e => hND.ne_ub (e ▸ hb))]; exact X.fmem.agree b hb,
      fun y hy ptr sz r mp s2 asid va hc => by rw [hcap_os y hy] at hc; exact X.fmem.frames y hy ptr sz r mp s2 asid va hc,
      X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc, by rw [hksb1]; exact X.fmem.disj_ks⟩
  have hrun_eq : ∀ t : U64, runVcpuA t = wa t 3672#u64 := fun _ => rfl
  have hv1 : VcpuRelA (L := L) Z OS Ub s1 σ1 := by
    have hvc_mem : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        L.mem s1 (wa v o) = L.mem s (wa v o) := fun v hv o ho ho8 =>
      hwr_ne (aligned_wa (X.vcpu.place.vc_al hv) o ho8) (fun e => hND.ne_vc (e ▸ ⟨v, hv, o, ho, ho8, rfl⟩))
    have hvc_zero : ∀ v ∈ Z.V, L.mem s1 v = L.mem s v := fun v hv => by
      have h := hvc_mem v hv 0#u64 (by decide) (by decide)
      rwa [show wa v 0#u64 = v by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]] at h
    exact {
      core := ⟨fun v hv => by
        obtain ⟨xv, hkv, hvt, hrc⟩ := X.vcpu.core.obj v hv
        exact ⟨xv, by rw [updKSc_other _ (hne_v v hv).symm]; exact hkv,
          by rw [hvc_zero v hv]; exact hvt,
          by rw [hvc_mem v hv 24#u64 (by decide) (by decide)]; exact hrc⟩,
        fun p xv h => by
          by_cases hp : p = specPtr n
          · subst hp; rw [updKSc_same] at h; cases h
          · rw [updKSc_other _ hp] at h; exact X.vcpu.core.back p xv h,
        fun t ht => by
          obtain ⟨xt, hkt, htv, hrv⟩ := X.vcpu.core.tcb t ht
          exact ⟨xt, by rw [updKSc_other _ (hne_t t ht).symm]; exact hkt,
            by rw [hne_tcb_word t ht 3664#u64 (by decide) (by decide)]; exact htv,
            by rw [hrun_eq, hne_tcb_word t ht 3672#u64 (by decide) (by decide), ← hrun_eq]; exact hrv⟩,
        fun y hy v hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.vcpu.core.cap y hy v hc⟩
      owner := fun v hv => by rw [hvc_mem v hv 8#u64 (by decide) (by decide)]; exact X.vcpu.owner v hv
      vppi := fun v hv xv hkv => by
        rw [updKSc_other _ (hne_v v hv).symm] at hkv
        rw [hvc_mem v hv 16#u64 (by decide) (by decide)]; exact X.vcpu.vppi v hv xv hkv
      runOff := fun v hv xv hkv => by
        rw [updKSc_other _ (hne_v v hv).symm] at hkv
        rw [hvc_mem v hv 32#u64 (by decide) (by decide)]; exact X.vcpu.runOff v hv xv hkv
      runOut := fun v hv xv hkv => by
        rw [updKSc_other _ (hne_v v hv).symm] at hkv
        rw [hvc_mem v hv 40#u64 (by decide) (by decide)]; exact X.vcpu.runOut v hv xv hkv
      regs := fun v hv xv hkv i hi => by
        rw [updKSc_other _ (hne_v v hv).symm] at hkv
        have hval := vcpuRegOffA_val hi
        rw [show vcpuRegWA v i = wa v (vcpuRegOffA i) from rfl,
            hvc_mem v hv (vcpuRegOffA i) (by omega) (by omega)]
        exact X.vcpu.regs v hv xv hkv i hi
      bind_v2t := fun v hv t htv hnz => by
        rw [hvc_zero v hv] at htv
        obtain ⟨htT, hback⟩ := X.vcpu.bind_v2t v hv t htv hnz
        exact ⟨htT, by rw [hne_tcb_word t htT 3664#u64 (by decide) (by decide)]; exact hback⟩
      bind_t2v := fun t ht v hvt hnz => by
        rw [hne_tcb_word t ht 3664#u64 (by decide) (by decide)] at hvt
        obtain ⟨hvV, hback⟩ := X.vcpu.bind_t2v t ht v hvt hnz
        exact ⟨hvV, by rw [hvc_zero v hvV]; exact hback⟩
      run_v2c := fun v hv c hrc hnz => by
        rw [hvc_mem v hv 24#u64 (by decide) (by decide)] at hrc
        obtain ⟨hcT, hback⟩ := X.vcpu.run_v2c v hv c hrc hnz
        exact ⟨hcT, by rw [hrun_eq, hne_tcb_word c hcT 3672#u64 (by decide) (by decide), ← hrun_eq]; exact hback⟩
      run_c2v := fun c hc v hrv hnz => by
        rw [hrun_eq, hne_tcb_word c hc 3672#u64 (by decide) (by decide), ← hrun_eq] at hrv
        obtain ⟨hvV, hback⟩ := X.vcpu.run_c2v c hc v hrv hnz
        exact ⟨hvV, by rw [hvc_mem v hvV 24#u64 (by decide) (by decide)]; exact hback⟩
      run_state := fun c hc hnz => by
        rw [hrun_eq, hne_tcb_word c hc 3672#u64 (by decide) (by decide), ← hrun_eq] at hnz
        rw [stA_eq, hne_tcb_word c hc 3328#u64 (by decide) (by decide), ← stA_eq]
        exact X.vcpu.run_state c hc hnz
      bind_run_disj := fun t ht hnz => by
        rw [hne_tcb_word t ht 3664#u64 (by decide) (by decide)] at hnz
        rw [hrun_eq, hne_tcb_word t ht 3672#u64 (by decide) (by decide), ← hrun_eq]
        exact X.vcpu.bind_run_disj t ht hnz
      idle_no_vcpu := fun c hc => by
        rw [(hnode' c hc).2.1]
        have hiT := hIdleT c hc
        rw [hne_tcb_word _ hiT 3664#u64 (by decide) (by decide),
            hrun_eq, hne_tcb_word _ hiT 3672#u64 (by decide) (by decide), ← hrun_eq]
        exact X.vcpu.idle_no_vcpu c hc
      live := fun v hv hor => by
        rw [hvc_zero v hv, hvc_mem v hv 24#u64 (by decide) (by decide)] at hor
        obtain ⟨y, hy, hcap⟩ := X.vcpu.live v hv hor
        exact ⟨y, hy, by rw [hcap_os y hy]; exact hcap⟩
      arch := X.vcpu.arch
      place := by rw [hksb1]; exact X.vcpu.place }
  have hX1 : VcpuXferStateA (L := L) AR Z OS Ub m a s1 σ1 :=
    ⟨⟨hJ, hv1.core, hS2, hHV⟩, hTr, hCar, hv1, hF,
     fun t ht x hkt r => by
       rw [updKSc_other _ (hne_t t ht).symm] at hkt
       have ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA t r
       have hlt := regIdxA_lt r
       rw [hreg_eq, hne_tcb_word t ht _ (by omega) (by omega), ← hreg_eq]
       exact X.regs t ht x hkt r⟩
  have hpres : VcpuRunPresA L Z OS s s1 σ σ1 :=
    ⟨hos,
     fun t ht => ⟨by rw [inqA_eq, hne_tcb_word t ht 3592#u64 (by decide) (by decide), ← inqA_eq],
                  by rw [scA_eq, hne_tcb_word t ht 3464#u64 (by decide) (by decide), ← scA_eq]⟩,
     fun c hc => hwr_ne (hND.ne_sc c hc).2.2.2.2.2 (hND.ne_sc c hc).2.2.1,
     fun c hc => (hnode' c hc).2.1,
     fun q hq => inUserFrame_updKScA hkn (fun _ h => by cases h) hq,
     fun u hu h => by rwa [hrun_eq, hne_tcb_word u hu 3672#u64 (by decide) (by decide), ← hrun_eq] at h⟩
  exact ⟨hX1, hksb1, hcpu1, hpres⟩

/-- **S4 finish hook discharge (`ScFinishVcpuA.S4FinishHookA`)**: directly instantiates
`ScFinishVcpuA.S4FinishHookA` via `complete_run_refinesA` for any postcondition `Post` implied
by `VcpuXferStateA` and `VcpuRunPresA`. -/
theorem vcpu_check_s4_hookA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s' : S} {σ' : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s' σ')
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s'))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ')
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s').val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s' q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s') o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {ct : U64} (hct : ct ∈ Z.T)
    (hBufNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s') (sbWordA ct) ≠ .Frame p sz r d mp true asid va)
    (hRunSched : L.mem s' (runVcpuA ct) ≠ 0#u64 →
      L.mem s' (scA ct) ≠ 0#u64 ∧ L.rmax s' (L.mem s' (scA ct)) ≠ 0#u64 ∧
      (L.mem s' (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr ct ∉ σ'.releaseQueue ∧
      Aligned (maxA (L.mem s' (scA ct))) ∧ stA ct ≠ maxA (L.mem s' (scA ct)))
    (hNotRel : specPtr ct ∉ σ'.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA ct ≠ wa (L.ksb s') o)
    (hSc_st : ∀ c ∈ Z.C, stA ct ≠ wa c 24#u64 ∧ stA ct ≠ wa c 72#u64)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s') (stA ct))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA ct))
    (badge : U64)
    (Post : S × A → State Unit → Prop)
    (hPost : ∀ hw' r τ,
      VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m r.2 r.1 τ →
      VcpuRunPresA L Z OS s' r.1 σ' τ → Post r τ) :
    S4FinishHookA (st := st) ar s' a σ' ct badge Post := by
  unfold S4FinishHookA
  refine WP.spec_mono (complete_run_refinesA X hP hAK hVR hU hLD hUbUser hCs hcpu hExt hSw hfa hsub
    hIdleT hksTcb hSlotTcb hOS_tcb hct hBufNotS2 hRunSched hNotRel hSlotSt hOS_st hKs_st hSc_st
    hVs_st hExt_st (stop := fl4_abi.consts.vcpu_run_stop.INTERRUPT) (stopSpec := .interrupt)
    (by unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl) badge 0#u64 0#u64) ?_
  rintro r ⟨hw', τ, hcr, X', -, -, -, -, -, -, hpres⟩
  exact ⟨τ, hcr, hPost hw' r τ X' hpres⟩

set_option maxHeartbeats 800000 in
/-- **`vcpu.check` refines `fl4VcpuCheck`** on `VcpuXferStateA` (covering all 4 branches:
non-`RunningVM`, `RunningVM` with no linked VCPU recovery, `RunningVM` with linked VCPU and
no active bound notification, and `RunningVM` with linked VCPU and active bound notification). -/
theorem vcpu_check_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hUbUser : ∀ q ∈ Ub, inUserFrame (specPtr q) σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {ct : U64} (hct : ct ∈ Z.T)
    (hBufNotS2 : ∀ p sz r d mp asid va,
      capAtA (L.mem s) (sbWordA ct) ≠ .Frame p sz r d mp true asid va)
    (hVmSched : L.mem s (stA ct) = sched.TS_RUNNING_VM →
      L.mem s (scA ct) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA ct)) ≠ 0#u64 ∧
      (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr ct ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA ct))) ∧ stA ct ≠ maxA (L.mem s (scA ct)))
    (hNotRel : specPtr ct ∉ σ.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA ct ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA ct ≠ wa c 24#u64 ∧ stA ct ≠ wa c 72#u64 ∧ stA ct ≠ maxA c ∧ Aligned (maxA c))
    (hSc_reg : ∀ c ∈ Z.C, Endp.regA ct layout.reg.FAULT_IP ≠ maxA c)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA ct))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA ct))
    (hNtfn : ∀ xct, σ.kheap (specPtr ct) = some (.tcb xct) →
      L.mem s (stA ct) = sched.TS_RUNNING_VM → L.mem s (runVcpuA ct) ≠ 0#u64 →
      FinishNotificationA (st := st) s σ ct xct ∧
      (∀ n, L.mem s (boundA ct) = n → n ≠ 0#u64 → NtfnStateWordDisjA Z OS Ub (L.ksb s) n)) :
    vcpu.check st ar s a ct ⦃ res =>
      ∃ hw' σ',
        fl4VcpuCheck (Z := Unit) (specPtr ct) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        VcpuRunPresA L Z OS s res.1 σ σ' ⦄ := by
  unfold vcpu.check
  rw [eq_of_spec_fd (obj.Tcb.state.spec s ct), bind_ok]
  obtain ⟨xct, hkc, hst_c, -⟩ := X.j.1.sch.tcb ct hct
  obtain ⟨xct', hkc', -, hrv_c⟩ := X.vcpu.core.tcb ct hct
  rw [hkc] at hkc'; cases hkc'
  have hst_iff : L.mem s (stA ct) = sched.TS_RUNNING_VM ↔ xct.tcbState = .ext .runningVM := by
    constructor
    · intro h
      have hv : tsCodeA xct.tcbState = 8 := by
        rw [← hst_c, h]; unfold sched.TS_RUNNING_VM; rfl
      cases hts : xct.tcbState with
      | ext e => cases e; rfl
      | _ => rw [hts] at hv; simp [tsCodeA] at hv
    · intro h
      apply UScalar.eq_of_val_eq
      rw [hst_c, h]; unfold sched.TS_RUNNING_VM tsCodeA; rfl
  by_cases hvm : L.mem s (stA ct) = sched.TS_RUNNING_VM
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 hvm)]
    have hvm_s : xct.tcbState = .ext .runningVM := hst_iff.1 hvm
    have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 := layout_tcb_run_vcpu_eqA
    have hrun_eq : wa ct 3672#u64 = runVcpuA ct := by unfold runVcpuA; rfl
    rw [hrv_const, bind_ok, lift_ok, bind_ok, hrun_eq, L.read_eq, bind_ok]
    obtain ⟨hsc, hrm, hiq, hnr, hma, hmx⟩ := hVmSched hvm
    by_cases hrv0 : L.mem s (runVcpuA ct) = 0#u64
    · -- Branch 2: RunningVM with runVcpu = 0 → copy NEXT_IP to FAULT_IP, set TS_RUNNING
      rw [if_pos hrv0]
      rw [eq_of_spec_fd (obj.Tcb.reg.spec s ct layout.reg.NEXT_IP), bind_ok]
      set ip := L.mem s (Endp.regA ct layout.reg.NEXT_IP)
      rw [eq_of_spec_fd (obj.Tcb.set_reg.spec s ct layout.reg.FAULT_IP ip), bind_ok]
      have hreg_fip : Endp.regA ct layout.reg.FAULT_IP = Endp.regA ct (regIdxA .faultIP) := by
        unfold layout.reg.FAULT_IP regIdxA; rfl
      have hX1 : VcpuXferStateA (L := L) AR Z OS Ub m a (L.wr s (Endp.regA ct layout.reg.FAULT_IP) ip)
          (ctxUpdA σ (specPtr ct) xct { xct.tcbArch.tcbContext with
            userRegs := Function.update xct.tcbArch.tcbContext.userRegs .faultIP ip.bv }) := by
        rw [hreg_fip]
        exact X.tcb_reg_wr hU hCs hcpu hfa hsub hIdleT hksTcb hSlotTcb hct hkc .faultIP ip
      set s1 := L.wr s (Endp.regA ct layout.reg.FAULT_IP) ip
      set uc1 : UserContext := { xct.tcbArch.tcbContext with
        userRegs := Function.update xct.tcbArch.tcbContext.userRegs .faultIP ip.bv }
      set xct1 : Tcb := { xct with tcbArch := { xct.tcbArch with tcbContext := uc1 } }
      set σ1 := ctxUpdA σ (specPtr ct) xct uc1
      have hksb1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
      have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
      have hta := hU.tcb_al ct hct
      have hal_t : Aligned ct := by unfold Aligned; have := hta.align; omega
      obtain ⟨hKval, hreg_wa⟩ := regA_eq_wa_KA ct .faultIP
      have hlt_fip := regIdxA_lt .faultIP
      have hal_fip : Aligned (Endp.regA ct layout.reg.FAULT_IP) := by
        rw [hreg_fip, hreg_wa]; exact aligned_wa hal_t _ (by omega)
      have hne_fip_tcb : ∀ K : U64, 3328 ≤ K.val → K.val < 4096 →
          Endp.regA ct layout.reg.FAULT_IP ≠ wa ct K := fun K hK1 hK2 => by
        rw [hreg_fip, hreg_wa]
        exact field_ne hta hta (by omega) hK2 (fun _ h => by omega)
      have hrv1 : L.mem s1 (runVcpuA ct) = 0#u64 := by
        rw [runVcpuA_eq, mem_wr_neA hal_fip (aligned_wa hal_t 3672#u64 (by decide)) (hne_fip_tcb 3672#u64 (by decide) (by decide)), ← runVcpuA_eq]; exact hrv0
      have hsc1 : L.mem s1 (scA ct) = L.mem s (scA ct) := by
        rw [scA_eq, mem_wr_neA hal_fip (aligned_wa hal_t 3464#u64 (by decide)) (hne_fip_tcb 3464#u64 (by decide) (by decide)), ← scA_eq]
      have hiq1 : L.mem s1 (inqA ct) = L.mem s (inqA ct) := by
        rw [inqA_eq, mem_wr_neA hal_fip (aligned_wa hal_t 3592#u64 (by decide)) (hne_fip_tcb 3592#u64 (by decide) (by decide)), ← inqA_eq]
      have hkc1 : σ1.kheap (specPtr ct) = some (.tcb xct1) := updKSc_same _ _ _
      have hrm1 : L.rmax s1 (L.mem s1 (scA ct)) = L.rmax s (L.mem s (scA ct)) := by
        rw [hsc1]
        have hscC := X.j.1.rest.scMem ct hct hsc
        exact mem_wr_neA hal_fip hma (hSc_reg _ hscC)
      have hfa1 : ∀ q, FootA (L := L) Z s1 q → Aligned q := fun q hq =>
        hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq)
      have hIdleT1 : ∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => by
        obtain ⟨k, hk, heq⟩ := nodeAt_eq_wa_ksb_localA (L := L) s c layout.node.IDLE_THREAD (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
        rw [nodeAt_ksb hksb1]
        rw [mem_wr_neA hal_fip (X.vcpu.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide))
          (by rw [hreg_fip, hreg_wa, heq]; exact hksTcb ct hct _ (by omega) (by omega) k hk)]
        exact hIdleT c hc
      refine WP.spec_bind (hX1.set_state_running_from_vm hU hCs (hcpu1 ▸ hcpu) hfa1 hsub hIdleT1 hct hkc1 hvm_s
        hrv1 (hsc1 ▸ hsc) (hrm1 ▸ hrm) (hiq1 ▸ hiq) (hsc1 ▸ hma) (hsc1 ▸ hmx) hnr
        hSlotSt hOS_st (hksb1 ▸ hKs_st) (fun c hc => ⟨(hSc_st c hc).1, (hSc_st c hc).2.1⟩) (hksb1 ▸ hVs_st) hExt_st) ?_
      rintro s2 ⟨rfl, σ2, hst2, hX2, rfl⟩
      rw [WP.spec_ok]
      have hget_ip : ip.bv = xct.tcbArch.tcbContext.userRegs .nextIP := by
        have h := X.regs ct hct xct hkc .nextIP
        rwa [show regIdxA .nextIP = layout.reg.NEXT_IP by unfold regIdxA layout.reg.NEXT_IP layout.reg.ELR_EL1; rfl] at h
      have hsp_chk : fl4VcpuCheck (Z := Unit) (specPtr ct) σ = ({((), stUpdA σ1 (specPtr ct) xct1 .running)}, False) := by
        unfold fl4VcpuCheck
        rw [nd_bind_oneSc (by unfold getThreadState; exact threadGet_eqSc _ hkc), hvm_s]; unfold NonDet.when; rw [if_pos rfl]
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_c]; unfold optRefA; rw [if_pos hrv0]; dsimp only
        have hnr_reg : nextInstructionRegister = .nextIP := rfl
        have hfr_reg : faultRegister = .faultIP := rfl
        rw [hnr_reg, hfr_reg]
        have hf_eq : (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) (archTcbContextGet xct.tcbArch) =
            setRegister .faultIP ip.bv (archTcbContextGet xct.tcbArch) := by
          rw [nd_bind_oneSc (m := getRegister .nextIP) rfl]; dsimp only [archTcbContextGet]; rw [← hget_ip]
        have hfault_eq : asUser (Z := Unit) (specPtr ct) (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) σ =
            ({((), σ1)}, False) := by
          have h1 : asUser (Z := Unit) (specPtr ct) (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) σ =
              asUser (Z := Unit) (specPtr ct) (setRegister .faultIP ip.bv) σ := by
            unfold asUser
            have hg : NonDet.getsThe (getTcb (Z := Unit) (specPtr ct)) σ = ({(xct, σ)}, False) := by
              simp [NonDet.getsThe, getTcb, readObject, hkc, NonDet.assertOpt]; rfl
            rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet xct.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
                hf_eq, nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet xct.tcbArch) : SMonad Unit UserContext) σ = _ from rfl)]
          exact h1.trans (asUser_setReg_oneA hkc .faultIP ip.bv)
        rw [nd_bind_oneSc hfault_eq]; exact hst2
      have hal_st : Aligned (stA ct) := by rw [stA_eq]; exact aligned_wa hal_t 3328#u64 (by decide)
      have hpres1 : VcpuRunPresA L Z OS s s1 σ σ1 := by
        refine ⟨fun y hy => ?_, fun t ht => ?_, fun c hc => ?_, fun c hc => ?_,
          fun q hq => inUserFrame_updKScA hkc (fun _ h => by cases h) hq, fun u hu h => ?_⟩
        · have hya := hU.al_os y hy
          obtain ⟨h0, h8, h16, h24⟩ := hU.tcb_offOs ct hct
            (wa 256#u64 (core.num.U64.wrapping_mul (regIdxA .faultIP) 8#u64)) (by omega) (by omega) y hy
          rw [← hreg_wa, ← hreg_fip] at h0 h8 h16 h24
          exact ⟨mem_wr_neA hal_fip hya h0,
            mem_wr_neA hal_fip (aligned_wa hya 8#u64 (by decide)) h8,
            mem_wr_neA hal_fip (aligned_wa hya 16#u64 (by decide)) h16,
            mem_wr_neA hal_fip (aligned_wa hya 24#u64 (by decide)) h24⟩
        · have ht_al : Aligned t := by unfold Aligned; have := (hU.tcb_al t ht).align; omega
          have hne_t : ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → Endp.regA ct layout.reg.FAULT_IP ≠ wa t K := fun K hK1 hK2 => by
            by_cases eq : ct = t
            · subst eq; exact hne_fip_tcb K hK1 hK2
            · rw [hreg_fip, hreg_wa]; exact field_ne hta (hU.tcb_al t ht) (by omega) hK2 (fun h _ => eq h)
          exact ⟨by rw [inqA_eq, mem_wr_neA hal_fip (aligned_wa ht_al 3592#u64 (by decide)) (hne_t 3592#u64 (by decide) (by decide)), ← inqA_eq],
            by rw [scA_eq, mem_wr_neA hal_fip (aligned_wa ht_al 3464#u64 (by decide)) (hne_t 3464#u64 (by decide) (by decide)), ← scA_eq]⟩
        · exact mem_wr_neA hal_fip (hSc_st c hc).2.2.2 (hSc_reg c hc)
        · obtain ⟨k, hk, heq⟩ := nodeAt_eq_wa_ksb_localA (L := L) s c layout.node.IDLE_THREAD (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
          rw [nodeAt_ksb hksb1]
          exact mem_wr_neA hal_fip (X.vcpu.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide))
            (by rw [hreg_fip, hreg_wa, heq]; exact hksTcb ct hct _ (by omega) (by omega) k hk)
        · have hu_al : Aligned u := by unfold Aligned; have := (hU.tcb_al u hu).align; omega
          have hne_u : Endp.regA ct layout.reg.FAULT_IP ≠ wa u 3672#u64 := by
            by_cases eq : ct = u
            · subst eq; exact hne_fip_tcb 3672#u64 (by decide) (by decide)
            · rw [hreg_fip, hreg_wa]; exact field_ne hta (hU.tcb_al u hu) (by omega) (by decide) (fun h _ => eq h)
          rwa [runVcpuA_eq, mem_wr_neA hal_fip (aligned_wa hu_al 3672#u64 (by decide)) hne_u, ← runVcpuA_eq] at h
      have hpres2 : VcpuRunPresA L Z OS s1 (L.wr s1 (stA ct) sched.TS_RUNNING) σ1 (stUpdA σ1 (specPtr ct) xct1 .running) := by
        refine ⟨fun y hy => ?_, fun t ht => ?_, fun c hc => ?_, fun c hc => ?_,
          fun q hq => inUserFrame_updKScA hkc1 (fun _ h => by cases h) hq, fun u hu h => ?_⟩
        · have hya := hU.al_os y hy
          exact ⟨mem_wr_neA hal_st hya (hOS_st y hy).1,
            mem_wr_neA hal_st (aligned_wa hya 8#u64 (by decide)) (hOS_st y hy).2.1,
            mem_wr_neA hal_st (aligned_wa hya 16#u64 (by decide)) (hOS_st y hy).2.2.1,
            mem_wr_neA hal_st (aligned_wa hya 24#u64 (by decide)) (hOS_st y hy).2.2.2⟩
        · have ht_al : Aligned t := by unfold Aligned; have := (hU.tcb_al t ht).align; omega
          have hne_t : ∀ K : U64, 3384 ≤ K.val → K.val < 4096 → stA ct ≠ wa t K := fun K hK1 hK2 => by
            rw [stA_eq]
            by_cases eq : ct = t
            · subst eq; exact field_ne hta hta (by decide) hK2 (fun _ h => by change (3328 : Nat) = K.val at h; omega)
            · exact field_ne hta (hU.tcb_al t ht) (by decide) hK2 (fun h _ => eq h)
          exact ⟨by rw [inqA_eq, mem_wr_neA hal_st (aligned_wa ht_al 3592#u64 (by decide)) (hne_t 3592#u64 (by decide) (by decide)), ← inqA_eq],
            by rw [scA_eq, mem_wr_neA hal_st (aligned_wa ht_al 3464#u64 (by decide)) (hne_t 3464#u64 (by decide) (by decide)), ← scA_eq]⟩
        · exact mem_wr_neA hal_st (hSc_st c hc).2.2.2 (hSc_st c hc).2.2.1
        · obtain ⟨k, hk, heq⟩ := nodeAt_eq_wa_ksb_localA (L := L) s1 c layout.node.IDLE_THREAD (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
          rw [nodeAt_ksb (L.ksb_wr _ _ _)]
          exact mem_wr_neA hal_st (by rw [nodeAt_ksb hksb1]; exact X.vcpu.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide))
            (by rw [heq, hksb1]; exact hKs_st k hk)
        · have hu_al : Aligned u := by unfold Aligned; have := (hU.tcb_al u hu).align; omega
          have hne_u : stA ct ≠ wa u 3672#u64 := by
            rw [stA_eq]
            by_cases eq : ct = u
            · subst eq; exact field_ne hta hta (by decide) (by decide) (fun _ h => by change (3328 : Nat) = 3672 at h; omega)
            · exact field_ne hta (hU.tcb_al u hu) (by decide) (by decide) (fun h _ => eq h)
          rwa [runVcpuA_eq, mem_wr_neA hal_st (aligned_wa hu_al 3672#u64 (by decide)) hne_u, ← runVcpuA_eq] at h
      exact ⟨Z.hw, _, hsp_chk, hX2, (L.ksb_wr _ _ _).trans hksb1, (L.cpu_wr _ _ _).trans hcpu1, hpres1.trans hpres2⟩
    · -- Branch 3 & 4: RunningVM with runVcpu ≠ 0 → check bound notification
      rw [if_neg hrv0, eq_of_spec_fd (obj.Tcb.bound_ntfn.val s ct), bind_ok]
      obtain ⟨hFN, hND_fn⟩ := hNtfn xct hkc hvm hrv0
      set n := L.mem s (boundA ct)
      have hsp_pre : fl4VcpuCheck (Z := Unit) (specPtr ct) σ = (do
          let nOpt ← getTcbObjRef Tcb.tcbBoundNotification (specPtr ct)
          match nOpt with
          | some n0 => do
            let ntfn ← getNotification n0
            match ntfn.ntfnObj with
            | .activeNtfn badge => do
              setNotification n0 { ntfn with ntfnObj := .idleNtfn }
              fl4CompleteRun (specPtr ct) .interrupt badge 0 0
            | _ => pure ()
          | none => pure ()) σ := by
        unfold fl4VcpuCheck
        rw [nd_bind_oneSc (by unfold getThreadState; exact threadGet_eqSc _ hkc), hvm_s]; unfold NonDet.when; rw [if_pos rfl]
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_c]; unfold optRefA; rw [if_neg hrv0]; rfl
      have hbound : getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr ct) σ =
          ({(optRefA n, σ)}, False) := by
        unfold getTcbObjRef; rw [threadGet_eqSc _ hkc, hFN.1]
      by_cases hn0 : n = 0#u64
      · rw [if_neg (by rw [bne_iff_ne]; exact not_not.2 hn0), WP.spec_ok]
        refine ⟨Z.hw, σ, ?_, X, rfl, rfl, VcpuRunPresA.refl L Z OS s σ⟩
        rw [hsp_pre, nd_bind_oneSc hbound]; unfold optRefA; rw [if_pos hn0]; rfl
      · rw [if_pos (bne_iff_ne.2 hn0)]
        obtain ⟨ntfn, hkn, hview⟩ := hFN.2 n rfl hn0
        rw [eq_of_spec_fd (obj.Ntfn.state.spec s n), bind_ok]
        have hgetN : getNotification (Z := Unit) (specPtr n) σ = ({(ntfn, σ)}, False) :=
          getNotification_eq hkn
        have hsp_n : fl4VcpuCheck (Z := Unit) (specPtr ct) σ = (do
            match ntfn.ntfnObj with
            | .activeNtfn badge => do
              setNotification (specPtr n) { ntfn with ntfnObj := .idleNtfn }
              fl4CompleteRun (specPtr ct) .interrupt badge 0 0
            | _ => pure ()) σ := by
          rw [hsp_pre, nd_bind_oneSc hbound]; unfold optRefA; rw [if_neg hn0]; dsimp only
          change (getNotification (specPtr n) >>= _) σ = _
          rw [nd_bind_oneSc hgetN]
        cases hno : ntfn.ntfnObj with
        | idleNtfn =>
          rw [hno] at hview; rw [if_neg hview, WP.spec_ok]
          exact ⟨Z.hw, σ, by rw [hsp_n, hno]; rfl, X, rfl, rfl, VcpuRunPresA.refl L Z OS s σ⟩
        | waitingNtfn q =>
          rw [hno] at hview; rw [if_neg hview, WP.spec_ok]
          exact ⟨Z.hw, σ, by rw [hsp_n, hno]; rfl, X, rfl, rfl, VcpuRunPresA.refl L Z OS s σ⟩
        | activeNtfn b =>
          rw [hno] at hview
          rw [if_pos hview.1, eq_of_spec_fd (obj.Ntfn.badge.val s n), bind_ok]
          set badge := L.mem s (ntfnBdA n)
          rw [eq_of_spec_fd (obj.Ntfn.set_state.val (st := st) s n obj.NTFN_IDLE), bind_ok]
          have hND := hND_fn n rfl hn0
          obtain ⟨hX1, hksb1, hcpu1, hpres1⟩ := X.ntfn_set_idle hU hCs hcpu hfa hsub hIdleT hkn hND
          set s1 := L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
          set σ1 := updKSc σ (specPtr n) (.notification { ntfn with ntfnObj := .idleNtfn })
          have hsetN : setNotification (Z := Unit) (specPtr n) { ntfn with ntfnObj := .idleNtfn } σ =
              ({((), σ1)}, False) := setNotification_eq _ hkn
          have hfa1 : ∀ q, FootA (L := L) Z s1 q → Aligned q := fun q hq =>
            hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq)
          have hBuf1 : ∀ p sz r d mp asid va,
              capAtA (L.mem s1) (sbWordA ct) ≠ .Frame p sz r d mp true asid va := by
            have hta := hU.tcb_al ct hct
            have hal_t : Aligned ct := by unfold Aligned; have := hta.align; omega
            have heq : capAtA (L.mem s1) (sbWordA ct) = capAtA (L.mem s) (sbWordA ct) := by
              have hsb64 : sbWordA ct = wa ct 64#u64 := by
                unfold sbWordA layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl
              have hsb72 : wa (wa ct 64#u64) 8#u64 = wa ct 72#u64 := by
                apply UScalar.eq_of_val_eq
                rw [wa_valP, wa_valP, wa_valP, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                rfl
              unfold capAtA; rw [hsb64, hsb72]
              rw [mem_wr_neA hND.al (aligned_wa hal_t 64#u64 (by decide)) (hND.ne_tcb ct hct 64#u64 (by decide)),
                  mem_wr_neA hND.al (aligned_wa hal_t 72#u64 (by decide)) (hND.ne_tcb ct hct 72#u64 (by decide))]
            rw [heq]; exact hBufNotS2
          have hRun1 : L.mem s1 (runVcpuA ct) ≠ 0#u64 →
              L.mem s1 (scA ct) ≠ 0#u64 ∧ L.rmax s1 (L.mem s1 (scA ct)) ≠ 0#u64 ∧
              (L.mem s1 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
              specPtr ct ∉ σ1.releaseQueue ∧
              Aligned (maxA (L.mem s1 (scA ct))) ∧ stA ct ≠ maxA (L.mem s1 (scA ct)) := fun _ => by
            rw [(hpres1.tcb_meta ct hct).1, (hpres1.tcb_meta ct hct).2]
            have hscC := X.j.1.rest.scMem ct hct hsc
            refine ⟨hsc, ?_, hiq, hnr, hma, hmx⟩
            change L.mem s1 (maxA (L.mem s (scA ct))) ≠ 0#u64
            rw [hpres1.sc_max _ hscC]; exact hrm
          refine WP.spec_mono (complete_run_refinesA hX1 hP hAK hVR hU (hksb1 ▸ hLD)
            (fun q hq => hpres1.user_frame (specPtr q) (hUbUser q hq)) hCs (hcpu1 ▸ hcpu)
            hExt hSw hfa1 hsub (fun c hc => by rw [hpres1.idle c hc]; exact hIdleT c hc)
            (hksb1 ▸ hksTcb) hSlotTcb hOS_tcb hct hBuf1 hRun1 hnr hSlotSt hOS_st
            (hksb1 ▸ hKs_st) (fun c hc => ⟨(hSc_st c hc).1, (hSc_st c hc).2.1⟩) (hksb1 ▸ hVs_st) hExt_st
            (stop := fl4_abi.consts.vcpu_run_stop.INTERRUPT) (stopSpec := .interrupt)
            (by unfold fl4_abi.consts.vcpu_run_stop.INTERRUPT RunStop.word; rfl) badge 0#u64 0#u64) ?_
          rintro res ⟨hw', σ2, hcr, hX2, hksb2, hcpu2, -, -, -, -, hpres2⟩
          refine ⟨hw', σ2, ?_, hX2, hksb2.trans hksb1, hcpu2.trans hcpu1, hpres1.trans hpres2⟩
          rw [hsp_n, hno]
          change (setNotification (specPtr n) { ntfn with ntfnObj := .idleNtfn } >>=
            fun _ => fl4CompleteRun (specPtr ct) .interrupt b 0 0) σ = _
          rw [nd_bind_oneSc hsetN, ← hview.2]; exact hcr
  · -- Branch 1: not RunningVM → no-op
    rw [if_pos (bne_iff_ne.2 hvm), WP.spec_ok]
    refine ⟨Z.hw, σ, ?_, X, rfl, rfl, VcpuRunPresA.refl L Z OS s σ⟩
    unfold fl4VcpuCheck
    rw [nd_bind_oneSc (by unfold getThreadState; exact threadGet_eqSc _ hkc)]
    unfold NonDet.when
    rw [if_neg (fun h => hvm (hst_iff.2 h))]; rfl

end

end Fl4ProofsA64.P3.Vcpu
