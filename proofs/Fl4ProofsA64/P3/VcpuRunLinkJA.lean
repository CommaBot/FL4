/-
P3 (aarch64, A64-P3 S4 W2b-1): **VCPU link updates, `cancel_run`, and `complete_run` refinement**.

Provides:
- `TcbLinkDisjA`: placement disjointness for TCB VCPU link words (`t + 3664`, `t + 3672`).
- `VcpuVmRootA`: architecture `vspace.set_vm_root` root-switch premise (discharged by `ScArchSwA`
  + `vspace.set_vm_root.same`).
- `VcpuXferStateA.of_hw`: updating `(a, Z.hw)` across `vspace.set_vm_root` with `s, σ` unchanged.
- `VcpuXferStateA.clear_run_link`: lockstep clearing of `vc.RUN_CALLER := 0` and `ct.RUN_VCPU := 0`.
- `VcpuXferStateA.dissoc_bind`: lockstep clearing of `vc.TCB := 0`, `vc.OWNER_CPU := 0`, `t.VCPU := 0`,
  and `t.SPSR_EL1` sanitisation (`fl4DissociateVcpuTcb`).
- `VcpuXferStateA.assoc_bind`: lockstep setting of `vc.TCB := t`, `t.VCPU := vc`.
- `VcpuXferStateA.set_state_running`: `sched.set_thread_state ... TS_RUNNING` from `TS_RUNNING_VM`.
- `cancel_run_refinesA`: `vcpu.cancel_run` refines `fl4CancelRun` (both quiet and live).
- `complete_run_refinesA`: `vcpu.complete_run` refines `fl4CompleteRun` (reusing W3's
  `read_state_to_frame_refinesA`, 7× `VcpuXferStateA.tcb_reg_wr`, and `VcpuVmRootA`).

Named premises: `[P] VcpuPlatAgreeA ar`, `[P] VcpuArchKeepsA ar AR`, `[P] VcpuVmRootA st ar AR`.
-/
import Fl4ProofsA64.P3.VcpuXferJA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Section 1: Disjointness & VM-root premises -/

/-- Placement disjointness for TCB VCPU link words (`t + 3664` `VCPU`, `t + 3672` `RUN_VCPU`)
against non-VCPU footprint words (slots, kernel state block, SCs, VSpace). -/
structure TcbLinkDisjA (Z : XSetsA) (ksb : U64) : Prop where
  offSlot : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) →
    ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64
  offKs : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) →
    ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa ksb o
  offSc : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) →
    ∀ c ∈ Z.C, wa t K ≠ wa c 24#u64 ∧ wa t K ≠ wa c 72#u64
  offVs : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) →
    ¬ VsFootA Z.Pp Z.S1 Z.Y ksb (wa t K)
  offExt : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) →
    ¬ ExtFootE Z.X Z.Y Z.T2 (wa t K)

-- `VcpuVmRootA` is imported from `Fl4ProofsA64.P3.VcpuPremisesA` via `VcpuRelA`.

section helpers
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- `FootA` depends on the store `s` only through `L.ksb s` and `L.cpu s`. -/
theorem footA_of_ksb_cpuA {Z : XSetsA} {s s' : S}
    (hksb : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) {q : U64}
    (hq : FootA (L := L) Z s' q) : FootA (L := L) Z s q := by
  match hq with
  | .slot y _ hy hw => exact .slot y q hy hw
  | .nslot _ hn =>
    refine .nslot q ?_
    match hn with
    | .node c _ hc ho =>
      simp only [nodeAt_ksb hksb] at ho; exact .node c q hc ho
    | .cur _ ho =>
      rw [hcpu] at ho; simp only [nodeAt_ksb hksb] at ho; exact .cur q ho
    | .tcb t _ ht ho => exact .tcb t q ht ho
    | .sc c hc => exact .sc c hc
    | .vcpu v _ hv ho => exact .vcpu v q hv ho
    | .irq i hi => rw [hksb]; exact .irq i hi
    | .cur2 _ ho =>
      rw [hcpu] at ho; simp only [nodeAt_ksb hksb] at ho; exact .cur2 q ho
    | .glob _ ho => rw [hksb] at ho; exact .glob q ho
    | .tcb2 t _ ht ho => exact .tcb2 t q ht ho
    | .sc2 c hc => exact .sc2 c hc
    | .vs _ hv => rw [hksb] at hv; exact .vs q hv
    | .ext _ he => exact .ext q he

/-- Updating only `(a, Z.hw)` preserves `VcpuXferStateA` with `Z' := { Z with hw := hw' }`. -/
theorem VcpuXferStateA.of_hw {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a a' : A} {hw' : HwRootA} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ) (hAR' : AR a' hw') :
    VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m a' s σ :=
  ⟨⟨{ st := X.j.1.st, cdt := X.j.1.cdt, sch := X.j.1.sch, irq := X.j.1.irq,
      rest := { rq := X.j.1.rest.rq, rqDom := X.j.1.rest.rqDom, rel := X.j.1.rest.rel,
                consumed := X.j.1.rest.consumed, repr := X.j.1.rest.repr, curDom := X.j.1.rest.curDom,
                domTime := X.j.1.rest.domTime, prio := X.j.1.rest.prio, scMem := X.j.1.rest.scMem,
                refillMax := X.j.1.rest.refillMax },
      ar := hAR', place := X.j.1.place, thT := X.j.1.thT, csN := X.j.1.csN,
      idleT := X.j.1.idleT, idleC := X.j.1.idleC, curT := X.j.1.curT, cscC := X.j.1.cscC,
      ksFit := X.j.1.ksFit, scOffD := X.j.1.scOffD, cv := X.j.1.cv, pml := X.j.1.pml,
      vs := X.j.1.vs, ext := X.j.1.ext, vsu := X.j.1.vsu },
    ⟨{ X.j.2.1 with }, { X.j.2.2.1 with }, { X.j.2.2.2 with }⟩⟩,
    X.tr, X.car, { X.vcpu with core := { X.vcpu.core with }, place := { X.vcpu.place with } },
    { X.fmem with }, X.regs⟩

set_option maxHeartbeats 400000 in
/-- Framing `JAtZA`, `Stage2CoreA`, `HighVSpaceCoreA`, `TreeA`, `CarryA`, `FrameMemRelA`, and
`TcbRegsRelA` across a store/spec step that leaves all non-VCPU-link footprint words, all
user-frame words, all TCB user registers, and all non-VCPU/non-TCB-link spec fields unchanged. -/
theorem jAtZA_of_vcpuLinkStepA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s s' : S} {σ σ' : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hksb : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hslot : ∀ y, SlotWA Z.th y →
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64))
    (hos : ∀ y ∈ OS,
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64))
    (hnode : ∀ c ∈ Z.Cs,
      L.mem s' (L.nodeAt s c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
      L.mem s' (L.nodeAt s c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
      L.mem s' (L.nodeAt s c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
      L.mem s' (L.nodeAt s c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC))
    (htcb : ∀ t ∈ Z.T,
      L.mem s' (stA t) = L.mem s (stA t) ∧ L.mem s' (scA t) = L.mem s (scA t) ∧
      L.mem s' (affA t) = L.mem s (affA t) ∧ L.mem s' (prioA t) = L.mem s (prioA t) ∧
      L.mem s' (domA t) = L.mem s (domA t))
    (hsc : ∀ c ∈ Z.C, L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64) ∧
      L.mem s' (wa c 72#u64) = L.mem s (wa c 72#u64))
    (hcur : L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) = L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM))
    (hglob : L.mem s' (wa (L.ksb s) 8#u64) = L.mem s (wa (L.ksb s) 8#u64) ∧
      L.mem s' (wa (L.ksb s) 16#u64) = L.mem s (wa (L.ksb s) 16#u64))
    (hirq : ∀ i : U64, i.val < 5376 → L.mem s' (irqWordA (L.ksb s) i) = L.mem s (irqWordA (L.ksb s) i))
    (hvs : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b)
    (hext : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b)
    (hub : ∀ b ∈ Ub, L.mem s' b = L.mem s b)
    (hspec_glob : SpecGlobA σ σ')
    (hspec_asid : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hspec_um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hspec_cdt : σ'.cdt = σ.cdt ∧ σ'.isOriginalCap = σ.isOriginalCap)
    (hspec_kh : ∀ p, (∀ v ∈ Z.V, specPtr v ≠ p) → (∀ t ∈ Z.T, specPtr t ≠ p) → σ'.kheap p = σ.kheap p)
    (hspec_tcb : ∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
      ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
        x'.tcbState = x.tcbState ∧ x'.tcbSchedContext = x.tcbSchedContext ∧
        x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority ∧
        (∀ i < tcbSlotsA, Fl4SpecA64.tcbCnodeMap x' (Fl4SpecA64.tcbCnodeIndex i) =
          Fl4SpecA64.tcbCnodeMap x (Fl4SpecA64.tcbCnodeIndex i)))
    (hspec_ty : TyKeepA σ σ')
    (hspec_s2 : ∀ p es, σ'.kheap p = some (.archObj (.ext (.stage2Root es))) →
      σ.kheap p = some (.archObj (.ext (.stage2Root es))))
    (hspec_hv : ∀ p l1, σ'.kheap p = some (.archObj (.ext (.highVSpace l1))) →
      σ.kheap p = some (.archObj (.ext (.highVSpace l1))))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) :
    JAtZA (L := L) AR Z s' a σ' m ∧
    Stage2CoreA (L := L) Z s' σ' ∧
    HighVSpaceCoreA (L := L) Z s' σ' ∧
    TreeA st OS Z.G.chains Z.G.par s' ∧
    CarryA Z (L.mem s') σ' ∧
    FrameMemRelA Z OS Ub (L.ksb s') (L.mem s') σ'.machineState.underlyingMemory := by
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hos y hy; unfold capAtA; rw [h0, h8]
  have hcap_sl : ∀ y, SlotWA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hslot y hy; unfold capAtA; rw [h0, h8]
  have hrev_sl : ∀ y, SlotWA Z.th y → revA (L.mem s') y = revA (L.mem s) y := fun y hy => by
    obtain ⟨-, -, -, h24⟩ := hslot y hy; unfold revA; rw [h24]
  have hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => by
    apply hspec_kh
    · intro v hv heq
      obtain ⟨xv, hkv, -, -⟩ := X.vcpu.core.obj v hv
      obtain ⟨xc, n, hkc, -⟩ := X.j.1.sch.sc c hc
      rw [heq] at hkv; rw [hkv] at hkc; cases hkc
    · intro t ht heq
      obtain ⟨xt, hkt, -, -⟩ := X.vcpu.core.tcb t ht
      obtain ⟨xc, n, hkc, -⟩ := X.j.1.sch.sc c hc
      rw [heq] at hkt; rw [hkt] at hkc; cases hkc
  have hSt : StateRelA Z.th (L.mem s') σ' := by
    refine ⟨fun p r hp => ?_, fun t ht => ?_⟩
    · obtain ⟨cs, hkc, hwf, hslots⟩ := X.j.1.st.cnode p r hp
      have hne_v : ∀ v ∈ Z.V, specPtr v ≠ specPtr p := fun v hv e => by
        obtain ⟨xv, hkv, -, -⟩ := X.vcpu.core.obj v hv; rw [e, hkc] at hkv; cases hkv
      have hne_t : ∀ t ∈ Z.T, specPtr t ≠ specPtr p := fun t ht e => by
        obtain ⟨xt, hkt, -, -⟩ := X.vcpu.core.tcb t ht; rw [e, hkc] at hkt; cases hkt
      refine ⟨cs, by rw [hspec_kh _ hne_v hne_t]; exact hkc, hwf, fun idx hidx => ?_⟩
      have hsr := hslots idx hidx
      have hsl : SlotWA Z.th (slotAddrA (specPtr p) (Fl4SpecA64.ofBl idx)) :=
        Or.inr ⟨p, r, hp, idx, hidx, rfl⟩
      obtain ⟨h0, h8, -, -⟩ := hslot _ hsl
      unfold SlotRelA at hsr ⊢; unfold capAtA; rw [h0, h8]; exact hsr
    · obtain ⟨x, hkt, hslots⟩ := X.j.1.st.tcb t ht
      have htT : t ∈ Z.T := (X.j.1.thT t).1 ht
      obtain ⟨x', hkt', -, -, -, -, hcm⟩ := hspec_tcb t htT x hkt
      refine ⟨x', hkt', fun i hi => ?_⟩
      have hsr := hslots i hi
      have hsl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 i)) :=
        ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩
      obtain ⟨h0, h8, -, -⟩ := hslot _ (Or.inl hsl)
      unfold SlotRelA at hsr ⊢; unfold capAtA; rw [h0, h8, hcm i hi]; exact hsr
  have hCdt : CdtRelA st Z.th s' σ' Z.G := by
    have h0 := X.j.1.cdt
    refine ⟨h0.tree.keepO (fun y hy => hslot y (Or.inl hy)), ?_, ?_, ?_, h0.par_slot, ?_⟩
    · intro sl hsl; rw [hspec_cdt.1]; exact h0.cdt sl hsl
    · intro sl q hq; rw [hspec_cdt.1] at hq; exact h0.cdt_slot sl q hq
    · intro sl hsl
      rw [hspec_cdt.2, hrev_sl _ (absSlot_w hsl)]
      exact h0.orig sl hsl
    · intro a' p' hp'
      have hp_sl : SlotWA Z.th p' := by
        obtain ⟨sl, hsl, hsl_a⟩ := h0.par_slot a' p' hp'
        have hcdt := h0.cdt sl hsl
        rw [hsl_a, hp'] at hcdt
        cases hq : σ.cdt sl with
        | none => rw [hq] at hcdt; cases hcdt
        | some q =>
          rw [hq] at hcdt; simp only [Option.map_some, Option.some.injEq] at hcdt
          rw [← hcdt]; exact absSlot_w (h0.cdt_slot sl q hq).2
      rw [hrev_sl p' hp_sl]; exact h0.prev a' p' hp'
  have hSch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s' σ' m := by
    have h0 := X.j.1.sch
    have hnode' : ∀ c ∈ Z.Cs,
        L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
        L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
        L.mem s' (L.nodeAt s' c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
        L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) := by
      intro c hc; simp only [nodeAt_ksb hksb]; exact hnode c hc
    have hact : L.actionW s' = L.actionW s := by
      unfold LawfulStore.actionW; rw [hcpu, nodeAt_ksb hksb]; exact hcur.1
    have htime : L.curTime s' = L.curTime s := by
      unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcpu, nodeAt_ksb hksb]; exact hcur.2.1
    exact {
      core := by rw [hcpu]; exact h0.core
      cpuCs := by rw [hcpu]; exact h0.cpuCs
      curOfW := fun c hc => by rw [(hnode' c hc).1]; exact h0.curOfW c hc
      curScOfW := fun c hc => by rw [(hnode' c hc).2.2.1]; exact h0.curScOfW c hc
      cur := by rw [hspec_glob.cur]; exact h0.cur
      csc := by rw [hspec_glob.csc]; exact h0.csc
      idle := by unfold LawfulStore.idleW; rw [hspec_glob.idle, hcpu, nodeAt_ksb hksb, (hnode _ h0.cpuCs).2.1]; exact h0.idle
      idleOf := fun c hc => by rw [(hnode' c hc).2.1]; exact h0.idleOf c hc
      idleScOf := fun c hc => by rw [(hnode' c hc).2.2.2]; exact h0.idleScOf c hc
      act := by rw [hspec_glob.act, hact]; exact h0.act
      time := by rw [hspec_glob.time, htime]; exact h0.time
      aff := fun t ht => by rw [(htcb t ht).2.2.1]; exact h0.aff t ht
      affT := h0.affT
      tcb := fun t ht => by
        obtain ⟨x, hkt, hst, hsc0⟩ := h0.tcb t ht
        obtain ⟨x', hkt', h1, h2, -⟩ := hspec_tcb t ht x hkt
        exact ⟨x', hkt', by rw [(htcb t ht).1, h1]; exact hst, by rw [(htcb t ht).2.1, h2]; exact hsc0⟩
      sc := fun c hc => by rw [hC c hc, (hsc c hc).1]; exact h0.sc c hc
      scOff := h0.scOff }
  have hIrq : IrqRelA (L.mem s') (L.ksb s') σ' := by
    have h0 := X.j.1.irq.of_spec hspec_glob
    exact {
      st := fun i hi => by rw [hksb, hirq i hi]; exact h0.st i hi
      node := by rw [hksb]; exact h0.node
      nodeHi := by rw [hksb]; exact h0.nodeHi }
  have hRest : SchedRestA (L := L) Z s' σ' m := by
    have h0 := X.j.1.rest
    exact {
      rq := fun p hp => by rw [hspec_glob.rq, hcpu]; exact h0.rq p hp
      rqDom := fun d p hd => by rw [hspec_glob.rq]; exact h0.rqDom d p hd
      rel := by rw [hspec_glob.rls, hcpu]; exact h0.rel
      consumed := by rw [hspec_glob.cons, hcpu, nodeAt_ksb hksb, hcur.2.2.1]; exact h0.consumed
      repr := by rw [hspec_glob.repr, hcpu, nodeAt_ksb hksb, hcur.2.2.2]; exact h0.repr
      curDom := by rw [hspec_glob.dom, hksb, hglob.1]; exact h0.curDom
      domTime := by rw [hspec_glob.domT, hksb, hglob.2]; exact h0.domTime
      prio := fun t ht => by
        obtain ⟨x, hkt, h1, h2, h3⟩ := h0.prio t ht
        obtain ⟨x', hkt', -, -, hdom, hpr, -⟩ := hspec_tcb t ht x hkt
        exact ⟨x', hkt', by rw [hdom]; exact h1, by rw [(htcb t ht).2.2.2.2]; exact h2, by rw [(htcb t ht).2.2.2.1, hpr]; exact h3⟩
      scMem := fun t ht hnz => by rw [(htcb t ht).2.1] at hnz ⊢; exact h0.scMem t ht hnz
      refillMax := fun c hc => by rw [hC c hc, (hsc c hc).2]; exact h0.refillMax c hc }
  have hVs_kh : ∀ p, (∃ q ∈ Z.Pp, specPtr q = p) ∨ (∃ q ∈ Z.S1, specPtr q = p) ∨ (∃ q ∈ Z.Y, specPtr q = p) →
      σ'.kheap p = σ.kheap p := by
    intro p hp; apply hspec_kh
    · intro v hv heq
      obtain ⟨xv, hkv, -, -⟩ := X.vcpu.core.obj v hv
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := X.j.1.vs.pt q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
      · obtain ⟨hv0, hkp⟩ := X.j.2.2.2.obj q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
    · intro t ht heq
      obtain ⟨xt, hkt, -, -⟩ := X.vcpu.core.tcb t ht
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := X.j.1.vs.pt q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
      · obtain ⟨hv0, hkp⟩ := X.j.2.2.2.obj q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
  have hVs : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s') (L.ksb s') σ' := by
    rw [hksb]
    exact (X.j.1.vs.of_spec hspec_asid hVs_kh).of_mem hvs
  have hExt_kh : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.X ∨ q ∈ Z.Y ∨ q ∈ Z.T2 → σ'.kheap (specPtr q) = σ.kheap (specPtr q) := by
    intro q hq; apply hspec_kh
    · intro v hv heq
      obtain ⟨xv, hkv, -, -⟩ := X.vcpu.core.obj v hv
      rcases hq with hq | hq | hq | hq
      · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
      · obtain ⟨es, hkp⟩ := X.j.2.2.1.obj q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
      · obtain ⟨l1, hkp⟩ := X.j.2.2.2.obj q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := X.j.1.ext.s2pt q hq; rw [heq] at hkv; rw [hkv] at hkp; cases hkp
    · intro t ht heq
      obtain ⟨xt, hkt, -, -⟩ := X.vcpu.core.tcb t ht
      rcases hq with hq | hq | hq | hq
      · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
      · obtain ⟨es, hkp⟩ := X.j.2.2.1.obj q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
      · obtain ⟨l1, hkp⟩ := X.j.2.2.2.obj q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := X.j.1.ext.s2pt q hq; rw [heq] at hkt; rw [hkt] at hkp; cases hkp
  have hExt : ExtVsRelA Z.Pp Z.S1 Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ' :=
    (X.j.1.ext.of_spec hspec_asid (fun q hq => hExt_kh q (by rcases hq with h | h | h <;> simp [h]))).of_mem hext
  have hJ : JAtZA (L := L) AR Z s' a σ' m :=
    { st := hSt, cdt := hCdt, sch := hSch, irq := hIrq, rest := hRest, ar := X.j.1.ar,
      place := by rw [hksb]; exact X.j.1.place,
      thT := X.j.1.thT, csN := X.j.1.csN,
      idleT := fun c hc => by simp only [nodeAt_ksb hksb]; rw [(hnode c hc).2.1]; exact X.j.1.idleT c hc,
      idleC := fun c hc => by simp only [nodeAt_ksb hksb]; rw [(hnode c hc).2.2.2]; exact X.j.1.idleC c hc,
      curT := fun c hc => by simp only [nodeAt_ksb hksb]; rw [(hnode c hc).1]; exact X.j.1.curT c hc,
      cscC := fun c hc => by simp only [nodeAt_ksb hksb]; rw [(hnode c hc).2.2.1]; exact X.j.1.cscC c hc,
      ksFit := by rw [hksb]; exact X.j.1.ksFit,
      scOffD := X.j.1.scOffD,
      cv := fun y hy => by rw [hcap_sl y (Or.inl hy)]; exact X.j.1.cv y hy,
      pml := fun y hy p mp asid hc => by
        rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.1.pml y hy p mp asid hc,
      vs := hVs, ext := hExt,
      vsu := by
        rw [hksb]
        exact X.j.1.vsu.of_frame X.j.1.ext.xal (fun b hb => hb.elim (hext b) (hvs b))
          ⟨hspec_asid, fun p hp => hVs_kh _ (Or.inl ⟨p, hp, rfl⟩)⟩
          (PtClosedA.of_cap fun y hy => Or.inl (hcap_sl y (Or.inl hy))) }
  have hS2 : Stage2CoreA (L := L) Z s' σ' :=
    ⟨fun r hr => by rw [hExt_kh r (Or.inr (Or.inl hr))]; exact X.j.2.2.1.obj r hr,
     fun p es h => X.j.2.2.1.back p es (hspec_s2 p es h),
     fun y hy p l mp asid va hc => by
       rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.2.2.1.cap y hy p l mp asid va hc⟩
  have hHV : HighVSpaceCoreA (L := L) Z s' σ' :=
    ⟨fun r hr => by rw [hExt_kh r (Or.inr (Or.inr (Or.inl hr)))]; exact X.j.2.2.2.obj r hr,
     fun p l1 h => X.j.2.2.2.back p l1 (hspec_hv p l1 h),
     fun y hy p mp asid hc => by
       rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.2.2.2.cap y hy p mp asid hc⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par s' := X.tr.keepO hos
  have hCar : CarryA Z (L.mem s') σ' :=
    ⟨X.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
     X.car.2.of_keepA hspec_ty.1 hspec_ty.2 fun y hy => by
       rw [hcap_os y ((X.tr.lk.members y).1 hy).1]; exact CapFinEqA.refl _⟩
  have hF : FrameMemRelA Z OS Ub (L.ksb s') (L.mem s') σ'.machineState.underlyingMemory := by
    refine ⟨X.fmem.aligned, fun b hb => by rw [hub b hb, hspec_um]; exact X.fmem.agree b hb,
      fun y hy ptr sz r mp s2 asid va hc => by
        rw [hcap_os y hy] at hc; exact X.fmem.frames y hy ptr sz r mp s2 asid va hc,
      X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc,
      by rw [hksb]; exact X.fmem.disj_ks⟩
  exact ⟨hJ, hS2, hHV, hTr, hCar, hF⟩

/-- Helper: `VcPlacedA.disj_ks` in `≠ wa (L.ksb s) o` form. -/
theorem vc_disj_ksA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hpl : VcPlacedA Z OS Ub ksb) (hfit : ksb.val + ksSizeA ≤ 2 ^ 64)
    {b : U64} (hvp : VcPage Z.V b) (o : U64) (ho : o.val < ksSizeA) :
    b ≠ wa ksb o := fun e =>
  hpl.disj_ks b hvp (by rw [e, wa_valP, Nat.mod_eq_of_lt (by omega)]; omega)

/-- Helper: `VcPlacedA.disj_ub` in `≠ b` form. -/
theorem vc_disj_ubA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hpl : VcPlacedA Z OS Ub ksb) {v : U64} (hvp : VcPage Z.V v) {b : U64} (hb : b ∈ Ub) :
    v ≠ b := fun e => hpl.disj_ub v hvp (e ▸ hb)

/-- `layout.tcb.RUN_VCPU = ok 3672#u64`. -/
theorem layout_tcb_run_vcpu_eqA : layout.tcb.RUN_VCPU = ok 3672#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec

/-- Helper: a single aligned write to a VCPU header word (`wa vc o`, `o < 4096`, `o % 8 = 0`)
preserves every non-VCPU-link footprint word, every `OS` word, every `Ub` word, and every TCB
user-register word. -/
private theorem vcHdr_wr_preservesA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    {vc o : U64} (hvc : vc ∈ Z.V) (ho : o.val < 4096) (ho8 : o.val % 8 = 0) (val : U64) :
    let s' := L.wr s (wa vc o) val
    (∀ y, SlotWA Z.th y →
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) ∧
    (∀ y ∈ OS,
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) ∧
    (∀ c ∈ Z.Cs,
      L.mem s' (L.nodeAt s c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
      L.mem s' (L.nodeAt s c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
      L.mem s' (L.nodeAt s c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
      L.mem s' (L.nodeAt s c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC)) ∧
    (∀ t ∈ Z.T,
      L.mem s' (stA t) = L.mem s (stA t) ∧ L.mem s' (scA t) = L.mem s (scA t) ∧
      L.mem s' (affA t) = L.mem s (affA t) ∧ L.mem s' (prioA t) = L.mem s (prioA t) ∧
      L.mem s' (domA t) = L.mem s (domA t)) ∧
    (∀ c ∈ Z.C, L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64) ∧
      L.mem s' (wa c 72#u64) = L.mem s (wa c 72#u64)) ∧
    (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) = L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM)) ∧
    (L.mem s' (wa (L.ksb s) 8#u64) = L.mem s (wa (L.ksb s) 8#u64) ∧
      L.mem s' (wa (L.ksb s) 16#u64) = L.mem s (wa (L.ksb s) 16#u64)) ∧
    (∀ i : U64, i.val < 5376 → L.mem s' (irqWordA (L.ksb s) i) = L.mem s (irqWordA (L.ksb s) i)) ∧
    (∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b) ∧
    (∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b) ∧
    (∀ b ∈ Ub, L.mem s' b = L.mem s b) ∧
    (∀ t ∈ Z.T, ∀ r : Register, L.mem s' (Endp.regA t (regIdxA r)) = L.mem s (Endp.regA t (regIdxA r))) := by
  have hvp : VcPage Z.V (wa vc o) := vcpuHdr_in_vcPage hvc ho ho8
  have hal_w : Aligned (wa vc o) := X.vcpu.place.vcPage_al hvp
  have hksFit := X.j.1.ksFit
  have hnd : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem (L.wr s (wa vc o) val) (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := fun c hc k hk hk8 =>
    mem_wr_neA hal_w (X.vcpu.place.node_al c k hk8) (X.vcpu.place.disj_node hksFit hvp hc (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨h0, h8, h16, h24⟩ := hSw _ hvp y hy
    exact ⟨mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inl rfl))) h0,
      mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) h8,
      mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) h16,
      mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) h24⟩
  · intro y hy
    have h0 := X.vcpu.place.disj_os _ hvp y hy
    have hya : Aligned y := by
      -- `OS` slot words are 8-aligned via `hU` or `X.tr`
      have := (hU.al_os y hy)
      exact this
    exact ⟨mem_wr_neA hal_w hya h0.1,
      mem_wr_neA hal_w (aligned_wa hya 8#u64 (by decide)) h0.2.1,
      mem_wr_neA hal_w (aligned_wa hya 16#u64 (by decide)) h0.2.2.1,
      mem_wr_neA hal_w (aligned_wa hya 24#u64 (by decide)) h0.2.2.2⟩
  · intro c hc
    exact ⟨hnd c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
      hnd c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
      hnd c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
      hnd c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩
  · intro t ht
    have hta := X.vcpu.place.al_t t ht
    refine ⟨mem_wr_neA hal_w (by rw [stA_eq]; exact aligned_wa hta 3328#u64 (by decide))
              (by rw [stA_eq]; exact X.vcpu.place.disj_tcb vc hvc t ht o 3328#u64 ho (by decide)),
            mem_wr_neA hal_w (by unfold scA; exact aligned_wa hta 3464#u64 (by decide))
              (by unfold scA; exact X.vcpu.place.disj_tcb vc hvc t ht o 3464#u64 ho (by decide)),
            mem_wr_neA hal_w (by unfold affA; exact aligned_wa hta 3520#u64 (by decide))
              (by unfold affA; exact X.vcpu.place.disj_tcb vc hvc t ht o 3520#u64 ho (by decide)),
            mem_wr_neA hal_w (hfa _ (.nslot _ (.tcb2 t _ ht (Or.inl rfl))))
              (by unfold prioA; exact X.vcpu.place.disj_tcb vc hvc t ht o 3448#u64 ho (by decide)),
            mem_wr_neA hal_w (hfa _ (.nslot _ (.tcb2 t _ ht (Or.inr rfl))))
              (by unfold domA; exact X.vcpu.place.disj_tcb vc hvc t ht o 3432#u64 ho (by decide))⟩
  · intro c hc
    exact ⟨mem_wr_neA hal_w (hfa _ (.nslot _ (.sc c hc)))
            (X.vcpu.place.disj_sc vc hvc c hc o 24#u64 ho (by decide)),
      mem_wr_neA hal_w (hfa _ (.nslot _ (.sc2 c hc)))
            (X.vcpu.place.disj_sc vc hvc c hc o 72#u64 ho (by decide))⟩
  · exact ⟨hnd (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide),
      hnd (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide),
      hnd (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide),
      hnd (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)⟩
  · exact ⟨mem_wr_neA hal_w (hfa _ (.nslot _ (.glob _ (Or.inl rfl))))
            (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp 8#u64 (by unfold ksSizeA; decide)),
      mem_wr_neA hal_w (hfa _ (.nslot _ (.glob _ (Or.inr rfl))))
            (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp 16#u64 (by unfold ksSizeA; decide))⟩
  · intro i hi
    exact mem_wr_neA hal_w (hfa _ (.nslot _ (.irq i hi)))
      (vc_disj_ksA X.vcpu.place X.j.1.ksFit hvp (irqOffA i) (by
        unfold irqOffA ksSizeA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          UScalar.size, UScalarTy.numBits]
        have h16 : (224#u64).val = 224 := rfl
        have h8 : (8#u64).val = 8 := rfl
        rw [h16, h8]; omega))
  · intro b hb
    exact mem_wr_neA hal_w (hfa _ (.nslot _ (.vs b hb)))
      (fun e => X.vcpu.place.disj_vs _ hvp (e ▸ hb))
  · intro b hb
    exact mem_wr_neA hal_w (hfa _ (.nslot _ (.ext b hb)))
      (fun e => hExt _ hvp (e ▸ hb))
  · intro b hb
    exact mem_wr_neA hal_w (X.fmem.aligned b hb)
      (vc_disj_ubA X.vcpu.place hvp hb)
  · intro t ht r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA t r
    have hlt := regIdxA_lt r
    have hta := hU.tcb_al t ht
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hta.align; omega) _ (by omega)
    exact mem_wr_neA hal_w hal_r (by
      rw [hreg_eq]; exact X.vcpu.place.disj_tcb vc hvc t ht o _ ho (by omega))

/-- Helper: a single aligned write to a TCB VCPU link word (`wa t K`, `K ∈ {3664, 3672}`)
preserves every non-VCPU-link footprint word, every `OS` word, every `Ub` word, every VCPU page
word, and every TCB user-register word. -/
private theorem tcbLink_wr_preservesA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {t K : U64} (ht : t ∈ Z.T) (hK : K = 3664#u64 ∨ K = 3672#u64) (val : U64) :
    let s' := L.wr s (wa t K) val
    (∀ y, SlotWA Z.th y →
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) ∧
    (∀ y ∈ OS,
      L.mem s' y = L.mem s y ∧ L.mem s' (wa y 8#u64) = L.mem s (wa y 8#u64) ∧
      L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧ L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64)) ∧
    (∀ c ∈ Z.Cs,
      L.mem s' (L.nodeAt s c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
      L.mem s' (L.nodeAt s c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
      L.mem s' (L.nodeAt s c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
      L.mem s' (L.nodeAt s c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC)) ∧
    (∀ u ∈ Z.T,
      L.mem s' (stA u) = L.mem s (stA u) ∧ L.mem s' (scA u) = L.mem s (scA u) ∧
      L.mem s' (affA u) = L.mem s (affA u) ∧ L.mem s' (prioA u) = L.mem s (prioA u) ∧
      L.mem s' (domA u) = L.mem s (domA u)) ∧
    (∀ c ∈ Z.C, L.mem s' (wa c 24#u64) = L.mem s (wa c 24#u64) ∧
      L.mem s' (wa c 72#u64) = L.mem s (wa c 72#u64)) ∧
    (L.mem s' (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) = L.mem s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.CONSUMED) = L.mem s (L.nodeAt s (L.cpu s) layout.node.CONSUMED) ∧
      L.mem s' (L.nodeAt s (L.cpu s) layout.node.REPROGRAM) = L.mem s (L.nodeAt s (L.cpu s) layout.node.REPROGRAM)) ∧
    (L.mem s' (wa (L.ksb s) 8#u64) = L.mem s (wa (L.ksb s) 8#u64) ∧
      L.mem s' (wa (L.ksb s) 16#u64) = L.mem s (wa (L.ksb s) 16#u64)) ∧
    (∀ i : U64, i.val < 5376 → L.mem s' (irqWordA (L.ksb s) i) = L.mem s (irqWordA (L.ksb s) i)) ∧
    (∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b) ∧
    (∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b) ∧
    (∀ b ∈ Ub, L.mem s' b = L.mem s b) ∧
    (∀ u ∈ Z.T, ∀ r : Register, L.mem s' (Endp.regA u (regIdxA r)) = L.mem s (Endp.regA u (regIdxA r))) ∧
    (∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o)) := by
  have hta := hU.tcb_al t ht
  have hKlt : K.val < 4096 := by rcases hK with rfl | rfl <;> decide
  have hK8 : K.val % 8 = 0 := by rcases hK with rfl | rfl <;> decide
  have hal_w : Aligned (wa t K) := aligned_wa (by unfold Aligned; have := hta.align; omega) K hK8
  have hnd : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem (L.wr s (wa t K) val) (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := fun c hc k hk hk8 => by
    obtain ⟨o, ho, heq⟩ := nodeAt_eq_wa_ksbA (L := L) s c k hc (by omega)
    exact mem_wr_neA hal_w (X.vcpu.place.node_al c k hk8) (by rw [heq]; exact hLD.offKs t ht K hK o ho)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨h0, h8, h16, h24⟩ := hLD.offSlot t ht K hK y hy
    exact ⟨mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inl rfl))) h0,
      mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) h8,
      mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) h16,
      mem_wr_neA hal_w (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) h24⟩
  · intro y hy
    obtain ⟨h0, h8, h16, h24⟩ := hOS_tcb t ht K hK y hy
    have hya : Aligned y := hU.al_os y hy
    exact ⟨mem_wr_neA hal_w hya h0,
      mem_wr_neA hal_w (aligned_wa hya 8#u64 (by decide)) h8,
      mem_wr_neA hal_w (aligned_wa hya 16#u64 (by decide)) h16,
      mem_wr_neA hal_w (aligned_wa hya 24#u64 (by decide)) h24⟩
  · intro c hc
    exact ⟨hnd c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
      hnd c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
      hnd c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
      hnd c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩
  · intro u hu
    have hua := hU.tcb_al u hu
    refine ⟨mem_wr_neA hal_w (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t u hu) 3328#u64 (by decide))
              (by rw [stA_eq]; exact field_ne hta hua hKlt (by decide) (fun _ => by rcases hK with rfl | rfl <;> decide)),
            mem_wr_neA hal_w (by unfold scA; exact aligned_wa (X.vcpu.place.al_t u hu) 3464#u64 (by decide))
              (by unfold scA; exact field_ne hta hua hKlt (by decide) (fun _ => by rcases hK with rfl | rfl <;> decide)),
            mem_wr_neA hal_w (by unfold affA; exact aligned_wa (X.vcpu.place.al_t u hu) 3520#u64 (by decide))
              (by unfold affA; exact field_ne hta hua hKlt (by decide) (fun _ => by rcases hK with rfl | rfl <;> decide)),
            mem_wr_neA hal_w (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inl rfl))))
              (by unfold prioA; exact field_ne hta hua hKlt (by decide) (fun _ => by rcases hK with rfl | rfl <;> decide)),
            mem_wr_neA hal_w (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inr rfl))))
              (by unfold domA; exact field_ne hta hua hKlt (by decide) (fun _ => by rcases hK with rfl | rfl <;> decide))⟩
  · intro c hc
    obtain ⟨h24, h32⟩ := hLD.offSc t ht K hK c hc
    exact ⟨mem_wr_neA hal_w (hfa _ (.nslot _ (.sc c hc))) h24,
      mem_wr_neA hal_w (hfa _ (.nslot _ (.sc2 c hc))) h32⟩
  · exact ⟨hnd (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide),
      hnd (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide),
      hnd (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide),
      hnd (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)⟩
  · exact ⟨mem_wr_neA hal_w (hfa _ (.nslot _ (.glob _ (Or.inl rfl))))
            (hLD.offKs t ht K hK 8#u64 (by unfold ksSizeA; decide)),
      mem_wr_neA hal_w (hfa _ (.nslot _ (.glob _ (Or.inr rfl))))
            (hLD.offKs t ht K hK 16#u64 (by unfold ksSizeA; decide))⟩
  · intro i hi
    exact mem_wr_neA hal_w (hfa _ (.nslot _ (.irq i hi)))
      (hLD.offKs t ht K hK (irqOffA i) (by
        unfold irqOffA ksSizeA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          UScalar.size, UScalarTy.numBits]
        have h16 : (224#u64).val = 224 := rfl
        have h8 : (8#u64).val = 8 := rfl
        rw [h16, h8]; omega))
  · intro b hb
    exact mem_wr_neA hal_w (hfa _ (.nslot _ (.vs b hb)))
      (fun e => hLD.offVs t ht K hK (e ▸ hb))
  · intro b hb
    exact mem_wr_neA hal_w (hfa _ (.nslot _ (.ext b hb)))
      (fun e => hLD.offExt t ht K hK (e ▸ hb))
  · intro b hb
    exact mem_wr_neA hal_w (X.fmem.aligned b hb)
      (fun e => X.fmem.disj_tcb b hb t ht K hKlt e.symm)
  · intro u hu r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA u r
    have hlt := regIdxA_lt r
    have hua := hU.tcb_al u hu
    have hal_r : Aligned (Endp.regA u (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hua.align; omega) _ (by omega)
    exact mem_wr_neA hal_w hal_r (by
      rw [hreg_eq]; exact field_ne hta hua hKlt (by omega) (fun _ => by rcases hK with rfl | rfl <;> (have : (3664#u64).val = 3664 := rfl; have : (3672#u64).val = 3672 := rfl; omega)))
  · intro v hv o ho ho8
    exact mem_wr_neA hal_w (aligned_wa (X.vcpu.place.vc_al hv) o ho8)
      (X.vcpu.place.disj_tcb v hv t ht o K ho hKlt).symm

/-! ## Section 2: Lockstep Run-Link Clear (`cancel_run` / `complete_run` / `unbind` stale) -/

/-- Clearing `vc.RUN_CALLER := 0` and `ct.RUN_VCPU := 0` in lockstep with
`fl4VcpuExtUpdate (specPtr vc) (runCaller := none) >> setRunVcpu (specPtr ct) none`
preserves `VcpuXferStateA`. -/
theorem VcpuXferStateA.clear_run_link {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {vc ct : U64} (hvc : vc ∈ Z.V) (hct : ct ∈ Z.T)
    (hlink : L.mem s (wa vc 24#u64) = ct) (hback : L.mem s (runVcpuA ct) = vc)
    {v : Vcpu} {x : Tcb}
    (hkv : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (hkc : σ.kheap (specPtr ct) = some (.tcb x)) :
    let s1 := L.wr s (wa vc 24#u64) 0#u64
    let s2 := L.wr s1 (runVcpuA ct) 0#u64
    let σ2 := updKSc (updKSc σ (specPtr vc) (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })))
      (specPtr ct) (.tcb { x with tcbExt := { x.tcbExt with tcbRunVcpu := none } })
    VcpuXferStateA (L := L) AR Z OS Ub m a s2 σ2 := by
  dsimp only
  set s1 := L.wr s (wa vc 24#u64) 0#u64
  set s2 := L.wr s1 (runVcpuA ct) 0#u64
  set σ1 := updKSc σ (specPtr vc) (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))
  set σ2 := updKSc σ1 (specPtr ct) (.tcb { x with tcbExt := { x.tcbExt with tcbRunVcpu := none } })
  have hne_vc_ct : specPtr vc ≠ specPtr ct := fun e => by rw [e, hkc] at hkv; cases hkv
  have hP1 := vcHdr_wr_preservesA X hU hCs hcpu hExt hSw hfa hvc (o := 24#u64) (by decide) (by decide) 0#u64
  -- Intermediate `VcpuXferStateA`? No, compose the two store-preservation facts directly!
  have hksb1 : L.ksb s1 = L.ksb s := L.ksb_wr _ _ _
  have hcpu1 : L.cpu s1 = L.cpu s := L.cpu_wr _ _ _
  have hksb2 : L.ksb s2 = L.ksb s := by rw [L.ksb_wr, hksb1]
  have hcpu2 : L.cpu s2 = L.cpu s := by rw [L.cpu_wr, hcpu1]
  have hta_ct := hU.tcb_al ct hct
  have hal_rv : Aligned (runVcpuA ct) := by
    unfold runVcpuA; exact aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3672#u64 (by decide)
  have hal_rc : Aligned (wa vc 24#u64) := X.vcpu.place.vcPage_al (vcpuHdr_in_vcPage hvc (by decide) (by decide))
  have hrun_eq : runVcpuA ct = wa ct 3672#u64 := by unfold runVcpuA; rfl
  -- Check `tcbLink_wr_preservesA` on `s` and transfer to `s1` via `mem_wr_neA`!
  have hmem_other : ∀ b, Aligned b → b ≠ wa vc 24#u64 → b ≠ runVcpuA ct → L.mem s2 b = L.mem s b := by
    intro b hb h1 h2
    rw [mem_wr_neA hal_rv hb h2.symm, mem_wr_neA hal_rc hb h1.symm]
  have hslot_ne : ∀ y, SlotWA Z.th y →
      (wa vc 24#u64 ≠ y ∧ wa vc 24#u64 ≠ wa y 8#u64 ∧ wa vc 24#u64 ≠ wa y 16#u64 ∧ wa vc 24#u64 ≠ wa y 24#u64) ∧
      (runVcpuA ct ≠ y ∧ runVcpuA ct ≠ wa y 8#u64 ∧ runVcpuA ct ≠ wa y 16#u64 ∧ runVcpuA ct ≠ wa y 24#u64) :=
    fun y hy => ⟨hSw _ (vcpuHdr_in_vcPage hvc (by decide) (by decide)) y hy,
      by rw [hrun_eq]; exact hLD.offSlot ct hct 3672#u64 (Or.inr rfl) y hy⟩
  have hnd_eq : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem s2 (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := fun c hc k hk hk8 => by
    obtain ⟨o, ho, heq⟩ := nodeAt_eq_wa_ksbA (L := L) s c k hc (by omega)
    exact hmem_other _ (X.vcpu.place.node_al c k hk8)
      (X.vcpu.place.disj_node X.j.1.ksFit (vcpuHdr_in_vcPage hvc (by decide) (by decide)) hc (by omega)).symm
      (by rw [hrun_eq, heq]; exact (hLD.offKs ct hct 3672#u64 (Or.inr rfl) o ho).symm)
  have hspec_tcb : ∀ t ∈ Z.T, ∀ xt, σ.kheap (specPtr t) = some (.tcb xt) →
      ∃ x', σ2.kheap (specPtr t) = some (.tcb x') ∧
        x'.tcbState = xt.tcbState ∧ x'.tcbSchedContext = xt.tcbSchedContext ∧
        x'.tcbDomain = xt.tcbDomain ∧ x'.tcbPriority = xt.tcbPriority ∧
        (∀ i < tcbSlotsA, Fl4SpecA64.tcbCnodeMap x' (Fl4SpecA64.tcbCnodeIndex i) =
          Fl4SpecA64.tcbCnodeMap xt (Fl4SpecA64.tcbCnodeIndex i)) := by
    intro t ht xt hkt
    by_cases et : t = ct
    · subst t
      rw [hkc] at hkt; cases hkt
      exact ⟨{ x with tcbExt := { x.tcbExt with tcbRunVcpu := none } }, updKSc_same _ _ _,
        rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · have hne_t : specPtr t ≠ specPtr ct := fun e => et (specPtr_inj e)
      have hne_v : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv] at hkt; cases hkt
      exact ⟨xt, by rw [updKSc_other _ hne_t, updKSc_other _ hne_v]; exact hkt,
        rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hspec_ty : TyKeepA σ σ2 := by
    refine ⟨fun o r cs ho => ?_, fun o t ho => ?_⟩
    · have h1 : o ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at ho; cases ho
      have h2 : o ≠ specPtr vc := fun e => by subst e; rw [updKSc_other _ hne_vc_ct, updKSc_same] at ho; cases ho
      rw [updKSc_other _ h1, updKSc_other _ h2] at ho; exact ⟨cs, ho⟩
    · by_cases e1 : o = specPtr ct
      · subst e1; exact ⟨x, hkc⟩
      · have h2 : o ≠ specPtr vc := fun e => by subst e; rw [updKSc_other _ hne_vc_ct, updKSc_same] at ho; cases ho
        rw [updKSc_other _ e1, updKSc_other _ h2] at ho; exact ⟨t, ho⟩
  obtain ⟨hJ, hS2, hHV, hTr, hCar, hF⟩ := jAtZA_of_vcpuLinkStepA (σ' := σ2) X hksb2 hcpu2
    (fun y hy => by
      obtain ⟨⟨a0, a8, a16, a24⟩, ⟨b0, b8, b16, b24⟩⟩ := hslot_ne y hy
      exact ⟨hmem_other _ (hfa _ (.slot y _ hy (Or.inl rfl))) a0.symm b0.symm,
        hmem_other _ (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) a8.symm b8.symm,
        hmem_other _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inl rfl))))) a16.symm b16.symm,
        hmem_other _ (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) a24.symm b24.symm⟩)
    (fun y hy => by
      have hya := hU.al_os y hy
      have a := X.vcpu.place.disj_os (wa vc 24#u64) (vcpuHdr_in_vcPage hvc (by decide) (by decide)) y hy
      obtain ⟨b0, b8, b16, b24⟩ := hOS_tcb ct hct 3672#u64 (Or.inr rfl) y hy
      rw [← hrun_eq] at b0 b8 b16 b24
      exact ⟨hmem_other _ hya a.1.symm b0.symm,
        hmem_other _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm b8.symm,
        hmem_other _ (aligned_wa hya 16#u64 (by decide)) a.2.2.1.symm b16.symm,
        hmem_other _ (aligned_wa hya 24#u64 (by decide)) a.2.2.2.symm b24.symm⟩)
    (fun c hc => ⟨hnd_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
      hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
      hnd_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
      hnd_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩)
    (fun u hu => by
      have hua := hU.tcb_al u hu
      exact ⟨hmem_other _ (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t u hu) 3328#u64 (by decide))
              (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc u hu 24#u64 3328#u64 (by decide) (by decide)).symm)
              (by rw [stA_eq, hrun_eq]; exact (field_ne hta_ct hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem_other _ (by unfold scA; exact aligned_wa (X.vcpu.place.al_t u hu) 3464#u64 (by decide))
              (by unfold scA; exact (X.vcpu.place.disj_tcb vc hvc u hu 24#u64 3464#u64 (by decide) (by decide)).symm)
              (by unfold scA; rw [hrun_eq]; exact (field_ne hta_ct hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem_other _ (by unfold affA; exact aligned_wa (X.vcpu.place.al_t u hu) 3520#u64 (by decide))
              (by unfold affA; exact (X.vcpu.place.disj_tcb vc hvc u hu 24#u64 3520#u64 (by decide) (by decide)).symm)
              (by unfold affA; rw [hrun_eq]; exact (field_ne hta_ct hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem_other _ (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inl rfl))))
              (by unfold prioA; exact (X.vcpu.place.disj_tcb vc hvc u hu 24#u64 3448#u64 (by decide) (by decide)).symm)
              (by unfold prioA; rw [hrun_eq]; exact (field_ne hta_ct hua (by decide) (by decide) (fun _ => by decide)).symm),
        hmem_other _ (hfa _ (.nslot _ (.tcb2 u _ hu (Or.inr rfl))))
              (by unfold domA; exact (X.vcpu.place.disj_tcb vc hvc u hu 24#u64 3432#u64 (by decide) (by decide)).symm)
              (by unfold domA; rw [hrun_eq]; exact (field_ne hta_ct hua (by decide) (by decide) (fun _ => by decide)).symm)⟩)
    (fun c hc => by
      obtain ⟨b24, b32⟩ := hLD.offSc ct hct 3672#u64 (Or.inr rfl) c hc
      rw [← hrun_eq] at b24 b32
      exact ⟨hmem_other _ (hfa _ (.nslot _ (.sc c hc)))
              (X.vcpu.place.disj_sc vc hvc c hc 24#u64 24#u64 (by decide) (by decide)).symm b24.symm,
        hmem_other _ (hfa _ (.nslot _ (.sc2 c hc)))
              (X.vcpu.place.disj_sc vc hvc c hc 24#u64 72#u64 (by decide) (by decide)).symm b32.symm⟩)
    ⟨hnd_eq (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide),
     hnd_eq (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide),
     hnd_eq (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide),
     hnd_eq (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)⟩
    ⟨hmem_other _ (hfa _ (.nslot _ (.glob _ (Or.inl rfl))))
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit (vcpuHdr_in_vcPage hvc (by decide) (by decide)) 8#u64 (by unfold ksSizeA; decide)).symm
       (by rw [hrun_eq]; exact (hLD.offKs ct hct 3672#u64 (Or.inr rfl) 8#u64 (by unfold ksSizeA; decide)).symm),
     hmem_other _ (hfa _ (.nslot _ (.glob _ (Or.inr rfl))))
       (vc_disj_ksA X.vcpu.place X.j.1.ksFit (vcpuHdr_in_vcPage hvc (by decide) (by decide)) 16#u64 (by unfold ksSizeA; decide)).symm
       (by rw [hrun_eq]; exact (hLD.offKs ct hct 3672#u64 (Or.inr rfl) 16#u64 (by unfold ksSizeA; decide)).symm)⟩
    (fun i hi => by
      have ho : (irqOffA i).val < ksSizeA := by
        unfold irqOffA ksSizeA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          UScalar.size, UScalarTy.numBits]
        have h16 : (224#u64).val = 224 := rfl
        have h8 : (8#u64).val = 8 := rfl
        rw [h16, h8]; omega
      exact hmem_other _ (hfa _ (.nslot _ (.irq i hi)))
        (vc_disj_ksA X.vcpu.place X.j.1.ksFit (vcpuHdr_in_vcPage hvc (by decide) (by decide)) (irqOffA i) ho).symm
        (by rw [hrun_eq]; exact (hLD.offKs ct hct 3672#u64 (Or.inr rfl) (irqOffA i) ho).symm))
    (fun b hb => hmem_other _ (hfa _ (.nslot _ (.vs b hb)))
      (fun e => X.vcpu.place.disj_vs _ (vcpuHdr_in_vcPage hvc (by decide) (by decide)) (e.symm ▸ hb))
      (fun e => hLD.offVs ct hct 3672#u64 (Or.inr rfl) (by rw [← hrun_eq, e.symm]; exact hb)))
    (fun b hb => hmem_other _ (hfa _ (.nslot _ (.ext b hb)))
      (fun e => hExt _ (vcpuHdr_in_vcPage hvc (by decide) (by decide)) (e.symm ▸ hb))
      (fun e => hLD.offExt ct hct 3672#u64 (Or.inr rfl) (by rw [← hrun_eq, e.symm]; exact hb)))
    (fun b hb => hmem_other _ (X.fmem.aligned b hb)
      (vc_disj_ubA X.vcpu.place (vcpuHdr_in_vcPage hvc (by decide) (by decide)) hb).symm
      (fun e => X.fmem.disj_tcb b hb ct hct 3672#u64 (by decide) (by rw [← hrun_eq]; exact e)))
    (SpecGlobA.ofKey rfl) rfl rfl ⟨rfl, rfl⟩
    (fun p hnv hnt => by
      change (updKSc (updKSc σ (specPtr vc) _) (specPtr ct) _).kheap p = σ.kheap p
      rw [updKSc_other _ (fun e => hnt ct hct e.symm), updKSc_other _ (fun e => hnv vc hvc e.symm)])
    hspec_tcb hspec_ty
    (fun p es hp => by
      change (updKSc (updKSc σ (specPtr vc) _) (specPtr ct) _).kheap p = _ at hp
      have h1 : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hp; cases hp
      have h2 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_other _ hne_vc_ct, updKSc_same] at hp; cases hp
      rw [updKSc_other _ h1, updKSc_other _ h2] at hp; exact hp)
    (fun p l1 hp => by
      change (updKSc (updKSc σ (specPtr vc) _) (specPtr ct) _).kheap p = _ at hp
      have h1 : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hp; cases hp
      have h2 : p ≠ specPtr vc := fun e => by subst e; rw [updKSc_other _ hne_vc_ct, updKSc_same] at hp; cases hp
      rw [updKSc_other _ h1, updKSc_other _ h2] at hp; exact hp)
    hsub
  -- Prove `VcpuCoreA`, `VcpuRelA`, `TcbRegsRelA`
  have hvc_mem_ne : ∀ v' ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      (v' ≠ vc ∨ o ≠ 24#u64) → L.mem s2 (wa v' o) = L.mem s (wa v' o) := fun v' hv' o ho ho8 hne => by
    have h1 : wa v' o ≠ wa vc 24#u64 := by
      by_cases ev : v' = vc
      · subst ev
        rcases hne with h | hone
        · exact absurd rfl h
        · exact X.vcpu.place.same_vcpu_ne hv' ho (by decide) hone
      · exact X.vcpu.place.disj_vcpu hv' hvc ev ho (by decide)
    have h2 : wa v' o ≠ runVcpuA ct := by
      rw [hrun_eq]; exact X.vcpu.place.disj_tcb v' hv' ct hct o 3672#u64 ho (by decide)
    exact hmem_other _ (aligned_wa (X.vcpu.place.vc_al hv') o ho8) h1 h2
  have hwa0 : ∀ v' : U64, wa v' 0#u64 = v' := fun v' => by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hvc0 : ∀ v' ∈ Z.V, L.mem s2 v' = L.mem s v' := fun v' hv' => by
    rw [← hwa0 v']; exact hvc_mem_ne v' hv' 0#u64 (by decide) (by decide) (Or.inr (by decide))
  have hrc_same : L.mem s2 (wa vc 24#u64) = 0#u64 := by
    have hne : runVcpuA ct ≠ wa vc 24#u64 := by
      rw [hrun_eq]; exact (X.vcpu.place.disj_tcb vc hvc ct hct 24#u64 3672#u64 (by decide) (by decide)).symm
    rw [mem_wr_neA hal_rv hal_rc hne, L.mem_wr_same hal_rc]
  have hrv_same : L.mem s2 (runVcpuA ct) = 0#u64 := L.mem_wr_same hal_rv
  have htcb_3664 : ∀ t ∈ Z.T, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    hmem_other _ (aligned_wa (X.vcpu.place.al_t t ht) 3664#u64 (by decide))
      (X.vcpu.place.disj_tcb vc hvc t ht 24#u64 3664#u64 (by decide) (by decide)).symm
      (by rw [hrun_eq]; exact field_ne (hU.tcb_al t ht) hta_ct (by decide) (by decide) (fun _ => by decide))
  have hrv_ne : ∀ t ∈ Z.T, t ≠ ct → L.mem s2 (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht hne =>
    hmem_other _ (by unfold runVcpuA; exact aligned_wa (X.vcpu.place.al_t t ht) 3672#u64 (by decide))
      (by unfold runVcpuA; exact (X.vcpu.place.disj_tcb vc hvc t ht 24#u64 3672#u64 (by decide) (by decide)).symm)
      (by rw [hrun_eq]; unfold runVcpuA; exact field_ne (hU.tcb_al t ht) hta_ct (by decide) (by decide) (fun e => absurd e hne))
  have hVcore : VcpuCoreA (L := L) Z s2 σ2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v' hv'
      by_cases ev : v' = vc
      · subst v'
        refine ⟨{ v with vcpuExt := { v.vcpuExt with runCaller := none } }, ?_, ?_, ?_⟩
        · rw [updKSc_other _ hne_vc_ct, updKSc_same]
        · rw [hvc0 vc hvc]
          obtain ⟨v0, hkv0, ht0, -⟩ := X.vcpu.core.obj vc hvc
          rw [hkv] at hkv0; cases hkv0; exact ht0
        · rw [hrc_same]; rfl
      · have hne1 : specPtr v' ≠ specPtr ct := fun e => by
          obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v' hv'; rw [e, hkc] at hkv0; cases hkv0
        have hne2 : specPtr v' ≠ specPtr vc := fun e => ev (specPtr_inj e)
        obtain ⟨v0, hkv0, ht0, hr0⟩ := X.vcpu.core.obj v' hv'
        exact ⟨v0, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkv0,
          by rw [hvc0 v' hv']; exact ht0,
          by rw [hvc_mem_ne v' hv' 24#u64 (by decide) (by decide) (Or.inl ev)]; exact hr0⟩
    · intro p xv hkp
      by_cases ep : p = specPtr vc
      · subst ep; exact ⟨vc, hvc, rfl⟩
      · have hne1 : p ≠ specPtr ct := fun e => by subst e; rw [updKSc_same] at hkp; cases hkp
        rw [updKSc_other _ hne1, updKSc_other _ ep] at hkp
        exact X.vcpu.core.back p xv hkp
    · intro t ht
      by_cases et : t = ct
      · subst t
        refine ⟨{ x with tcbExt := { x.tcbExt with tcbRunVcpu := none } }, updKSc_same _ _ _, ?_, ?_⟩
        · rw [htcb_3664 ct hct]
          obtain ⟨x0, hkt0, hv0, -⟩ := X.vcpu.core.tcb ct hct
          rw [hkc] at hkt0; cases hkt0; exact hv0
        · rw [hrv_same]; rfl
      · have hne1 : specPtr t ≠ specPtr ct := fun e => et (specPtr_inj e)
        have hne2 : specPtr t ≠ specPtr vc := fun e => by
          obtain ⟨x0, hkt0, -, -⟩ := X.vcpu.core.tcb t ht; rw [e, hkv] at hkt0; cases hkt0
        obtain ⟨x0, hkt0, hv0, hr0⟩ := X.vcpu.core.tcb t ht
        exact ⟨x0, by rw [updKSc_other _ hne1, updKSc_other _ hne2]; exact hkt0,
          by rw [htcb_3664 t ht]; exact hv0,
          by rw [hrv_ne t ht et]; exact hr0⟩
    · intro y hy p hcap
      obtain ⟨⟨a0, a8, -, -⟩, ⟨b0, b8, -, -⟩⟩ := hslot_ne y (Or.inl hy)
      have hc' : capAtA (L.mem s2) y = capAtA (L.mem s) y := by
        unfold capAtA
        rw [hmem_other _ (hfa _ (.slot y _ (Or.inl hy) (Or.inl rfl))) a0.symm b0.symm,
            hmem_other _ (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inl rfl)))) a8.symm b8.symm]
      rw [hc'] at hcap; exact X.vcpu.core.cap y hy p hcap
  have hkv_cases : ∀ v' ∈ Z.V, ∀ x', σ2.kheap (specPtr v') = some (.archObj (.vcpu x')) →
      (v' = vc ∧ x' = { v with vcpuExt := { v.vcpuExt with runCaller := none } }) ∨
      (v' ≠ vc ∧ σ.kheap (specPtr v') = some (.archObj (.vcpu x'))) := by
    intro v' hv' x' hkx
    by_cases ev : v' = vc
    · subst v'
      rw [updKSc_other _ hne_vc_ct, updKSc_same] at hkx; cases hkx
      exact Or.inl ⟨rfl, rfl⟩
    · have hne1 : specPtr v' ≠ specPtr ct := fun e => by
        obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v' hv'; rw [e, hkc] at hkv0; cases hkv0
      have hne2 : specPtr v' ≠ specPtr vc := fun e => ev (specPtr_inj e)
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hkx
      exact Or.inr ⟨ev, hkx⟩
  have hVrel : VcpuRelA (L := L) Z OS Ub s2 σ2 := by
    refine ⟨hVcore, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch, by rw [hksb2]; exact X.vcpu.place⟩
    · intro v' hv'
      rw [hvc_mem_ne v' hv' 8#u64 (by decide) (by decide) (Or.inr (by decide))]
      exact X.vcpu.owner v' hv'
    · intro v' hv' x' hkx
      rw [hvc_mem_ne v' hv' 16#u64 (by decide) (by decide) (Or.inr (by decide))]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.vppi v' hvc v hkv
      · exact X.vcpu.vppi v' hv' x' h0
    · intro v' hv' x' hkx
      rw [hvc_mem_ne v' hv' 32#u64 (by decide) (by decide) (Or.inr (by decide))]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.runOff v' hvc v hkv
      · exact X.vcpu.runOff v' hv' x' h0
    · intro v' hv' x' hkx
      rw [hvc_mem_ne v' hv' 40#u64 (by decide) (by decide) (Or.inr (by decide))]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.runOut v' hvc v hkv
      · exact X.vcpu.runOut v' hv' x' h0
    · intro v' hv' x' hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      have hne24 : vcpuRegOffA i ≠ 24#u64 := fun e => by
        have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; have : (24#u64).val = 24 := rfl; omega
      rw [vcpuRegWA, hvc_mem_ne v' hv' (vcpuRegOffA i) hlt h8 (Or.inr hne24)]
      rcases hkv_cases v' hv' x' hkx with ⟨rfl, rfl⟩ | ⟨-, h0⟩
      · exact X.vcpu.regs v' hvc v hkv i hi
      · exact X.vcpu.regs v' hv' x' h0 i hi
    · intro v' hv' t ht hne
      rw [hvc0 v' hv'] at ht
      obtain ⟨htT, htv⟩ := X.vcpu.bind_v2t v' hv' t ht hne
      exact ⟨htT, by rw [htcb_3664 t htT]; exact htv⟩
    · intro t ht v' hv' hne
      rw [htcb_3664 t ht] at hv'
      obtain ⟨hvV, hvt⟩ := X.vcpu.bind_t2v t ht v' hv' hne
      exact ⟨hvV, by rw [hvc0 v' hvV]; exact hvt⟩
    · intro v' hv' c hc hne
      by_cases ev : v' = vc
      · subst v'; rw [hrc_same] at hc; exact absurd hc.symm hne
      · rw [hvc_mem_ne v' hv' 24#u64 (by decide) (by decide) (Or.inl ev)] at hc
        obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v' hv' c hc hne
        have hne_c : c ≠ ct := fun ec => by subst ec; rw [hback] at hcv; exact ev hcv.symm
        exact ⟨hcT, by rw [hrv_ne c hcT hne_c]; exact hcv⟩
    · intro c hc v' hv' hne
      by_cases ec : c = ct
      · subst c; rw [hrv_same] at hv'; exact absurd hv'.symm hne
      · rw [hrv_ne c hc ec] at hv'
        obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v' hv' hne
        have hne_v : v' ≠ vc := fun ev => by subst ev; rw [hlink] at hvc'; exact ec hvc'.symm
        exact ⟨hvV, by rw [hvc_mem_ne v' hvV 24#u64 (by decide) (by decide) (Or.inl hne_v)]; exact hvc'⟩
    · intro c hc hne
      by_cases ec : c = ct
      · subst c; rw [hrv_same] at hne; exact absurd rfl hne
      · rw [hrv_ne c hc ec] at hne
        have hst_eq' : L.mem s2 (stA c) = L.mem s (stA c) :=
          hmem_other _ (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t c hc) 3328#u64 (by decide))
            (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvc c hc 24#u64 3328#u64 (by decide) (by decide)).symm)
            (by rw [stA_eq, hrun_eq]; exact (field_ne hta_ct (hU.tcb_al c hc) (by decide) (by decide) (fun _ => by decide)).symm)
        rw [hst_eq']; exact X.vcpu.run_state c hc hne
    · intro t ht hne
      rw [htcb_3664 t ht] at hne
      by_cases et : t = ct
      · subst t; exact hrv_same
      · rw [hrv_ne t ht et]; exact X.vcpu.bind_run_disj t ht hne
    · intro c hc
      have hni : L.nodeAt s2 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [hksb2]
      rw [hni, hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]
      have hidT := hIdleT c hc
      refine ⟨by rw [htcb_3664 _ hidT]; exact (X.vcpu.idle_no_vcpu c hc).1, ?_⟩
      by_cases ec : L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) = ct
      · rw [ec]; exact hrv_same
      · rw [hrv_ne _ hidT ec]; exact (X.vcpu.idle_no_vcpu c hc).2
    · intro v' hv' hor
      have hor0 : L.mem s v' ≠ 0#u64 ∨ L.mem s (wa v' 24#u64) ≠ 0#u64 := by
        rcases hor with h | h
        · rw [hvc0 v' hv'] at h; exact Or.inl h
        · by_cases ev : v' = vc
          · subst v'; rw [hrc_same] at h; exact absurd rfl h
          · rw [hvc_mem_ne v' hv' 24#u64 (by decide) (by decide) (Or.inl ev)] at h; exact Or.inr h
      obtain ⟨y, hy, hcap⟩ := X.vcpu.live v' hv' hor0
      refine ⟨y, hy, ?_⟩
      have hya := hU.al_os y hy
      have a := X.vcpu.place.disj_os (wa vc 24#u64) (vcpuHdr_in_vcPage hvc (by decide) (by decide)) y hy
      obtain ⟨b0, b8, -, -⟩ := hOS_tcb ct hct 3672#u64 (Or.inr rfl) y hy
      rw [← hrun_eq] at b0 b8
      unfold capAtA
      rw [hmem_other _ hya a.1.symm b0.symm,
          hmem_other _ (aligned_wa hya 8#u64 (by decide)) a.2.1.symm b8.symm]
      exact hcap
  have hRegs : TcbRegsRelA (L.mem s2) σ2 Z.T := by
    intro t ht xt hkt r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA t r
    have hlt := regIdxA_lt r
    have hta := hU.tcb_al t ht
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hta.align; omega) _ (by omega)
    rw [hmem_other _ hal_r
      (by rw [hreg_eq]; exact (X.vcpu.place.disj_tcb vc hvc t ht 24#u64 _ (by decide) (by omega)).symm)
      (by rw [hreg_eq, hrun_eq]; exact field_ne hta hta_ct (by omega) (by decide) (fun _ => by have : (3672#u64).val = 3672 := rfl; omega))]
    by_cases et : t = ct
    · subst t; rw [updKSc_same] at hkt; cases hkt
      exact X.regs ct hct x hkc r
    · have hne1 : specPtr t ≠ specPtr ct := fun e => et (specPtr_inj e)
      have hne2 : specPtr t ≠ specPtr vc := fun e => by
        obtain ⟨x0, hkt0, -, -⟩ := X.vcpu.core.tcb t ht; rw [e, hkv] at hkt0; cases hkt0
      rw [updKSc_other _ hne1, updKSc_other _ hne2] at hkt
      exact X.regs t ht xt hkt r
  exact ⟨⟨hJ, hVcore, hS2, hHV⟩, hTr, hCar, hVrel, hF, hRegs⟩

/-! ## Section 3: `vcpu.cancel_run` refinement (quiet & live) -/

/-- **`vcpu.cancel_run` refines `fl4CancelRun`**, preserving `VcpuXferStateA` (both quiet
`RUN_VCPU = 0` and live `RUN_VCPU = vc ≠ 0`). -/
theorem cancel_run_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub) (hLD : TcbLinkDisjA Z (L.ksb s))
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hOS_tcb : ∀ t ∈ Z.T, ∀ K : U64, (K = 3664#u64 ∨ K = 3672#u64) → ∀ y ∈ OS,
      wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {t : U64} (ht : t ∈ Z.T) :
    vcpu.cancel_run st ar s a t ⦃ res =>
      res.2 = a ∧
      L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
      (L.mem s (runVcpuA t) = 0#u64 → res.1 = s) ∧
      L.mem res.1 (runVcpuA t) = 0#u64 ∧
      ∃ σ',
        fl4CancelRun (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a res.1 σ' ⦄ := by
  unfold vcpu.cancel_run
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 := layout_tcb_run_vcpu_eqA
  rw [hrv_const, bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
  have hrun_eq : wa t 3672#u64 = runVcpuA t := by unfold runVcpuA; rfl
  rw [hrun_eq]
  obtain ⟨xt, hkt, -, hrv_spec⟩ := X.vcpu.core.tcb t ht
  by_cases hnz : (L.mem s (runVcpuA t) != 0#u64) = true
  · have hne0 : L.mem s (runVcpuA t) ≠ 0#u64 := by
      intro e; rw [e] at hnz; exact absurd hnz (by decide)
    rw [if_pos hnz]
    set vc := L.mem s (runVcpuA t)
    obtain ⟨hvcV, hlink⟩ := X.vcpu.run_c2v t ht vc rfl hne0
    obtain ⟨v, hkv, -, -⟩ := X.vcpu.core.obj vc hvcV
    have hrc_const : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
    rw [hrc_const, lift_ok, bind_ok, L.write_eq, bind_ok, bind_ok, L.write_eq, bind_ok, WP.spec_ok]
    have hsome : xt.tcbExt.tcbRunVcpu = some (specPtr vc) := by
      rw [hrv_spec]; unfold optRefA; rw [if_neg hne0]
    have hal_rv : Aligned (runVcpuA t) := by
      unfold runVcpuA; exact aligned_wa (X.vcpu.place.al_t t ht) 3672#u64 (by decide)
    exact ⟨rfl, by simp [L.ksb_wr], by simp [L.cpu_wr], fun h => absurd h hne0, L.mem_wr_same hal_rv,
      _, fl4CancelRun_someA hkt hkv hsome,
      X.clear_run_link hU hLD hCs hcpu hExt hSw hfa hsub hIdleT hOS_tcb hvcV ht hlink rfl hkv hkt⟩
  · have heq0 : L.mem s (runVcpuA t) = 0#u64 := by
      by_contra hne; exact hnz (bne_iff_ne.2 hne)
    rw [if_neg hnz, WP.spec_ok]
    have hnone : xt.tcbExt.tcbRunVcpu = none := by
      rw [hrv_spec, heq0]; rfl
    exact ⟨rfl, rfl, rfl, fun _ => rfl, heq0, σ, fl4CancelRun_noneA hkt hnone, X⟩

/-! ## Section 4: `sched.set_thread_state ... TS_RUNNING` from `TS_RUNNING_VM` -/

set_option maxHeartbeats 400000 in
/-- Setting `ct` from `TS_RUNNING_VM` to `TS_RUNNING` (`sched.set_thread_state st s ct TS_RUNNING`)
when `ct` is schedulable (`scA ct ≠ 0`, `rmax ≠ 0`, not in `Q_RELEASE`), paired with
`setThreadState (specPtr ct) .running`, preserves `VcpuXferStateA`. -/
theorem VcpuXferStateA.set_state_running_from_vm {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {ct : U64} (hct : ct ∈ Z.T)
    {x : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb x))
    (hvm : x.tcbState = .ext .runningVM)
    (hno_run : L.mem s (runVcpuA ct) = 0#u64)
    (hsc : L.mem s (scA ct) ≠ 0#u64)
    (hrm : L.rmax s (L.mem s (scA ct)) ≠ 0#u64)
    (hiq : (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64)
    (hma : Aligned (maxA (L.mem s (scA ct)))) (hmx : stA ct ≠ maxA (L.mem s (scA ct)))
    (hNotRel : specPtr ct ∉ σ.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA ct ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA ct ≠ wa c 24#u64 ∧ stA ct ≠ wa c 72#u64)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA ct))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA ct)) :
    sched.set_thread_state st s ct sched.TS_RUNNING ⦃ s' =>
      s' = L.wr s (stA ct) sched.TS_RUNNING ∧
      ∃ σ', setThreadState (Z := Unit) (specPtr ct) .running σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a s' σ' ∧
        σ' = stUpdA σ (specPtr ct) x .running ⦄ := by
  have hta := hU.tcb_al ct hct
  rw [set_thread_state_run_wrA hta hsc hrm hiq hma hmx, WP.spec_ok]
  set s' := L.wr s (stA ct) sched.TS_RUNNING
  set σ' := stUpdA σ (specPtr ct) x .running
  have hal_st : Aligned (stA ct) := by
    rw [stA_eq]; exact aligned_wa (by unfold Aligned; have := hta.align; omega) 3328#u64 (by decide)
  -- `setThreadState (specPtr ct) .running σ = ({((), σ')}, False)` (`.running` + active SC + not in releaseQueue => schedulable)
  have hst_spec : setThreadState (Z := Unit) (specPtr ct) .running σ = ({((), σ')}, False) := by
    apply setThreadState_eqA σ (specPtr ct) x hkc .running
    intro _ _
    have hsc_mem : L.mem s (scA ct) ∈ Z.C := X.j.1.rest.scMem ct hct hsc
    obtain ⟨x0, hkc0, -, hsc_eq⟩ := X.j.1.sch.tcb ct hct
    rw [hkc] at hkc0; cases hkc0
    have hsc_some : x.tcbSchedContext = some (scRenA m (L.mem s (scA ct))) := by
      rw [hsc_eq]; unfold optScA; rw [if_neg hsc]
    obtain ⟨y, n, hy, hrm_eq⟩ := X.j.1.rest.refillMax _ hsc_mem
    have hne_sc : scRenA m (L.mem s (scA ct)) ≠ specPtr ct := fun e => by
      rw [e, hkc] at hy; cases hy
    have hhk' : σ'.kheap (specPtr ct) = some (.tcb { x with tcbState := .running }) := by
      unfold σ' stUpdA setObjA; simp [Function.update]
    have hy' : σ'.kheap (scRenA m (L.mem s (scA ct))) = some (.schedContext y n) := by
      dsimp only [σ', stUpdA, setObjA]; rw [Function.update_of_ne hne_sc]; exact hy
    have hpos : 0 < y.scRefillMax := by
      rw [hrm_eq]; by_contra h0; apply hrm
      apply UScalar.eq_of_val_eq
      unfold LawfulStore.rmax; rw [maxA_eqA]
      exact Nat.eq_zero_of_not_pos h0
    exact schedulable_ofA hhk' rfl hsc_some hy' hpos hNotRel
  refine ⟨rfl, σ', hst_spec, ?_⟩
  have hksb' : L.ksb s' = L.ksb s := L.ksb_wr _ _ _
  have hcpu' : L.cpu s' = L.cpu s := L.cpu_wr _ _ _
  have hnd_eq : ∀ c : U64, c.val < 128 → ∀ k : U64, k.val < 128 → k.val % 8 = 0 →
      L.mem s' (L.nodeAt s c k) = L.mem s (L.nodeAt s c k) := fun c hc k hk hk8 => by
    obtain ⟨o, ho, heq⟩ := nodeAt_eq_wa_ksbA (L := L) s c k hc (by omega)
    exact mem_wr_neA hal_st (X.vcpu.place.node_al c k hk8) (by rw [heq]; exact hKs_st o ho)
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hOS_st y hy
    have hya := hU.al_os y hy
    unfold capAtA; rw [mem_wr_neA hal_st hya h0, mem_wr_neA hal_st (aligned_wa hya 8#u64 (by decide)) h8]
  have hcap_sl : ∀ y, SlotWA Z.th y → capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hSlotSt y hy
    unfold capAtA
    rw [mem_wr_neA hal_st (hfa _ (.slot y _ hy (Or.inl rfl))) h0,
        mem_wr_neA hal_st (hfa _ (.slot y _ hy (Or.inr (Or.inl rfl)))) h8]
  have hrev_sl : ∀ y, SlotWA Z.th y → revA (L.mem s') y = revA (L.mem s) y := fun y hy => by
    obtain ⟨-, -, -, h24⟩ := hSlotSt y hy
    unfold revA; rw [mem_wr_neA hal_st (hfa _ (.slot y _ hy (Or.inr (Or.inr (Or.inr rfl))))) h24]
  have hos' : OSKeep st OS s s' := fun y hy => by
    obtain ⟨h0, h8, h16, h24⟩ := hOS_st y hy
    have hya := hU.al_os y hy
    exact ⟨mem_wr_neA hal_st hya h0,
      mem_wr_neA hal_st (aligned_wa hya 8#u64 (by decide)) h8,
      mem_wr_neA hal_st (aligned_wa hya 16#u64 (by decide)) h16,
      mem_wr_neA hal_st (aligned_wa hya 24#u64 (by decide)) h24⟩
  have hTy : TyKeepA σ σ' := TyKeepA.upd hkc (fun _ _ e => by cases e) (fun _ _ => ⟨x, rfl⟩)
  have hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => by
    have hne : scRenA m c ≠ specPtr ct := fun e => by
      obtain ⟨xc, n, hkc0, -⟩ := X.j.1.sch.sc c hc; rw [e, hkc] at hkc0; cases hkc0
    unfold σ' stUpdA setObjA; simp [Function.update, hne]
  have hT_other : ∀ t ∈ Z.T, t ≠ ct → σ'.kheap (specPtr t) = σ.kheap (specPtr t) := fun t _ hne => by
    unfold σ' stUpdA setObjA; exact Function.update_of_ne (fun e => hne (specPtr_inj e)) _ _
  have hSt : StateRelA Z.th (L.mem s') σ' := by
    refine ⟨fun p r hp => ?_, fun t ht => ?_⟩
    · obtain ⟨cs, hkc0, hwf, hslots⟩ := X.j.1.st.cnode p r hp
      have hne : specPtr p ≠ specPtr ct := fun e => by rw [e, hkc] at hkc0; cases hkc0
      refine ⟨cs, by unfold σ' stUpdA setObjA; simp [Function.update, hne, hkc0], hwf, fun idx hidx => ?_⟩
      have hsr := hslots idx hidx
      have hsl : SlotWA Z.th (slotAddrA (specPtr p) (Fl4SpecA64.ofBl idx)) :=
        Or.inr ⟨p, r, hp, idx, hidx, rfl⟩
      unfold SlotRelA at hsr ⊢; rw [hcap_sl _ hsl]; exact hsr
    · obtain ⟨xt, hkt, hslots⟩ := X.j.1.st.tcb t ht
      have htT : t ∈ Z.T := (X.j.1.thT t).1 ht
      by_cases et : t = ct
      · subst t; rw [hkc] at hkt; cases hkt
        refine ⟨{ x with tcbState := .running }, by unfold σ' stUpdA setObjA; simp [Function.update], fun i hi => ?_⟩
        have hsr := hslots i hi
        have hsl : IsSlotA Z.th (slotAddrA (specPtr ct) (BitVec.ofNat 64 i)) := ⟨ct, Or.inr ⟨ht, i, hi, rfl⟩⟩
        unfold SlotRelA at hsr ⊢; rw [hcap_sl _ (Or.inl hsl)]; exact hsr
      · refine ⟨xt, by rw [hT_other t htT et]; exact hkt, fun i hi => ?_⟩
        have hsr := hslots i hi
        have hsl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 i)) := ⟨t, Or.inr ⟨ht, i, hi, rfl⟩⟩
        unfold SlotRelA at hsr ⊢; rw [hcap_sl _ (Or.inl hsl)]; exact hsr
  have hCdt : CdtRelA st Z.th s' σ' Z.G := by
    have h0 := X.j.1.cdt
    refine ⟨h0.tree.keepO (fun y hy => by
      obtain ⟨h0w, h8w, h16w, h24w⟩ := hSlotSt y (Or.inl hy)
      exact ⟨mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inl rfl))) h0w,
        mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inl rfl)))) h8w,
        mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inr (Or.inl rfl))))) h16w,
        mem_wr_neA hal_st (hfa _ (.slot y _ (Or.inl hy) (Or.inr (Or.inr (Or.inr rfl))))) h24w⟩),
      h0.cdt, h0.cdt_slot, fun sl hsl => by rw [hrev_sl _ (absSlot_w hsl)]; exact h0.orig sl hsl,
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
  have hSch : SchedRelA (L := L) Z.T Z.C Z.Cs Z.curOf Z.curScOf s' σ' m := by
    have h0 := X.j.1.sch
    have hnode' : ∀ c ∈ Z.Cs,
        L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) ∧
        L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∧
        L.mem s' (L.nodeAt s' c layout.node.CUR_SC) = L.mem s (L.nodeAt s c layout.node.CUR_SC) ∧
        L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) := fun c hc => by
      simp only [nodeAt_ksb hksb']
      exact ⟨hnd_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide),
        hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide),
        hnd_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide),
        hnd_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)⟩
    have hact : L.actionW s' = L.actionW s := by
      unfold LawfulStore.actionW; rw [hcpu', nodeAt_ksb hksb']
      exact hnd_eq (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (by unfold layout.node.SCHED_ACTION; decide)
    have htime : L.curTime s' = L.curTime s := by
      unfold LawfulStore.curTime LawfulStore.nodeA; rw [hcpu', nodeAt_ksb hksb']
      exact hnd_eq (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (by unfold layout.node.CUR_TIME; decide)
    exact {
      core := by rw [hcpu']; exact h0.core
      cpuCs := by rw [hcpu']; exact h0.cpuCs
      curOfW := fun c hc => by rw [(hnode' c hc).1]; exact h0.curOfW c hc
      curScOfW := fun c hc => by rw [(hnode' c hc).2.2.1]; exact h0.curScOfW c hc
      cur := h0.cur
      csc := h0.csc
      idle := by unfold LawfulStore.idleW; rw [hcpu', nodeAt_ksb hksb', hnd_eq (L.cpu s) hcpu layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]; exact h0.idle
      idleOf := fun c hc => by rw [(hnode' c hc).2.1]; exact h0.idleOf c hc
      idleScOf := fun c hc => by rw [(hnode' c hc).2.2.2]; exact h0.idleScOf c hc
      act := by rw [hact]; exact h0.act
      time := by rw [htime]; exact h0.time
      aff := fun t ht => by
        have haff_eq : L.mem s' (affA t) = L.mem s (affA t) :=
          mem_wr_neA hal_st (by unfold affA; exact aligned_wa (X.vcpu.place.al_t t ht) 3520#u64 (by decide))
            (by rw [stA_eq]; unfold affA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        rw [haff_eq]; exact h0.aff t ht
      affT := h0.affT
      tcb := fun t ht => by
        obtain ⟨xt, hkt, hst0, hsc0⟩ := h0.tcb t ht
        have hsc_eq : L.mem s' (scA t) = L.mem s (scA t) :=
          mem_wr_neA hal_st (by unfold scA; exact aligned_wa (X.vcpu.place.al_t t ht) 3464#u64 (by decide))
            (by rw [stA_eq]; unfold scA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        by_cases et : t = ct
        · subst t; rw [hkc] at hkt; cases hkt
          refine ⟨{ x with tcbState := .running }, ?_, ?_, by rw [hsc_eq]; exact hsc0⟩
          · unfold σ' stUpdA setObjA; simp [Function.update]
          · rw [L.mem_wr_same hal_st]; dsimp only; unfold sched.TS_RUNNING tsCodeA; decide
        · have hst_eq' : L.mem s' (stA t) = L.mem s (stA t) :=
            mem_wr_neA hal_st (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t t ht) 3328#u64 (by decide))
              (by rw [stA_eq, stA_eq]; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun e => absurd e.symm et))
          exact ⟨xt, by rw [hT_other t ht et]; exact hkt, by rw [hst_eq']; exact hst0, by rw [hsc_eq]; exact hsc0⟩
      sc := fun c hc => by
        rw [hC c hc, mem_wr_neA hal_st (hfa _ (.nslot _ (.sc c hc))) (hSc_st c hc).1]
        exact h0.sc c hc
      scOff := h0.scOff }
  have hIrq : IrqRelA (L.mem s') (L.ksb s') σ' := by
    have h0 : IrqRelA (L.mem s) (L.ksb s) σ' :=
      X.j.1.irq.of_spec (SpecGlobA.ofKey rfl)
    exact {
      st := fun i hi => by
        rw [hksb', mem_wr_neA hal_st (hfa _ (.nslot _ (.irq i hi))) (hKs_st (irqOffA i) (by
          unfold irqOffA ksSizeA
          simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
            UScalar.size, UScalarTy.numBits]
          have h16 : (224#u64).val = 224 := rfl
          have h8 : (8#u64).val = 8 := rfl
          rw [h16, h8]; omega))]
        exact h0.st i hi
      node := by rw [hksb']; exact h0.node
      nodeHi := by rw [hksb']; exact h0.nodeHi }
  have hRest : SchedRestA (L := L) Z s' σ' m := by
    have h0 := X.j.1.rest
    exact {
      rq := fun p hp => by rw [hcpu']; exact h0.rq p hp
      rqDom := h0.rqDom
      rel := by rw [hcpu']; exact h0.rel
      consumed := by rw [hcpu', nodeAt_ksb hksb', hnd_eq (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (by unfold layout.node.CONSUMED; decide)]; exact h0.consumed
      repr := by rw [hcpu', nodeAt_ksb hksb', hnd_eq (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (by unfold layout.node.REPROGRAM; decide)]; exact h0.repr
      curDom := by rw [hksb', mem_wr_neA hal_st (hfa _ (.nslot _ (.glob _ (Or.inl rfl)))) (hKs_st 8#u64 (by unfold ksSizeA; decide))]; exact h0.curDom
      domTime := by rw [hksb', mem_wr_neA hal_st (hfa _ (.nslot _ (.glob _ (Or.inr rfl)))) (hKs_st 16#u64 (by unfold ksSizeA; decide))]; exact h0.domTime
      prio := fun t ht => by
        obtain ⟨xt, hkt, h1, h2, h3⟩ := h0.prio t ht
        have hp_eq : L.mem s' (prioA t) = L.mem s (prioA t) :=
          mem_wr_neA hal_st (hfa _ (.nslot _ (.tcb2 t _ ht (Or.inl rfl))))
            (by rw [stA_eq]; unfold prioA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        have hd_eq : L.mem s' (domA t) = L.mem s (domA t) :=
          mem_wr_neA hal_st (hfa _ (.nslot _ (.tcb2 t _ ht (Or.inr rfl))))
            (by rw [stA_eq]; unfold domA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        by_cases et : t = ct
        · subst t; rw [hkc] at hkt; cases hkt
          exact ⟨{ x with tcbState := .running }, by unfold σ' stUpdA setObjA; simp [Function.update],
            h1, by rw [hd_eq]; exact h2, by rw [hp_eq]; exact h3⟩
        · exact ⟨xt, by rw [hT_other t ht et]; exact hkt, h1, by rw [hd_eq]; exact h2, by rw [hp_eq]; exact h3⟩
      scMem := fun t ht hnz => by
        have hsc_eq : L.mem s' (scA t) = L.mem s (scA t) :=
          mem_wr_neA hal_st (by unfold scA; exact aligned_wa (X.vcpu.place.al_t t ht) 3464#u64 (by decide))
            (by rw [stA_eq]; unfold scA; exact field_ne hta (hU.tcb_al t ht) (by decide) (by decide) (fun _ => by decide))
        rw [hsc_eq] at hnz ⊢; exact h0.scMem t ht hnz
      refillMax := fun c hc => by
        rw [hC c hc, mem_wr_neA hal_st (hfa _ (.nslot _ (.sc2 c hc))) (hSc_st c hc).2]
        exact h0.refillMax c hc }
  have hVs_kh : ∀ p, (∃ q ∈ Z.Pp, specPtr q = p) ∨ (∃ q ∈ Z.S1, specPtr q = p) ∨ (∃ q ∈ Z.Y, specPtr q = p) →
      σ'.kheap p = σ.kheap p := fun p hp => by
    have hne : p ≠ specPtr ct := fun e => by
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [e, hkc] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := X.j.1.vs.pt q hq; rw [e, hkc] at hkp; cases hkp
      · obtain ⟨l1, hkp⟩ := X.j.2.2.2.obj q hq; rw [e, hkc] at hkp; cases hkp
    unfold σ' stUpdA setObjA; simp [Function.update, hne]
  have hExt_kh : ∀ q, q ∈ Z.Pp ∨ q ∈ Z.X ∨ q ∈ Z.Y ∨ q ∈ Z.T2 → σ'.kheap (specPtr q) = σ.kheap (specPtr q) := fun q hq => by
    have hne : specPtr q ≠ specPtr ct := fun e => by
      rcases hq with hq | hq | hq | hq
      · obtain ⟨ap, hkp, -⟩ := X.j.1.vs.pool q hq; rw [e, hkc] at hkp; cases hkp
      · obtain ⟨es, hkp⟩ := X.j.2.2.1.obj q hq; rw [e, hkc] at hkp; cases hkp
      · obtain ⟨l1, hkp⟩ := X.j.2.2.2.obj q hq; rw [e, hkc] at hkp; cases hkp
      · obtain ⟨pt, hkp, -⟩ := X.j.1.ext.s2pt q hq; rw [e, hkc] at hkp; cases hkp
    unfold σ' stUpdA setObjA; simp [Function.update, hne]
  have hJ : JAtZA (L := L) AR Z s' a σ' m :=
    { st := hSt, cdt := hCdt, sch := hSch, irq := hIrq, rest := hRest, ar := X.j.1.ar,
      place := by rw [hksb']; exact X.j.1.place,
      thT := X.j.1.thT, csN := X.j.1.csN,
      idleT := fun c hc => by simp only [nodeAt_ksb hksb']; rw [hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]; exact X.j.1.idleT c hc,
      idleC := fun c hc => by simp only [nodeAt_ksb hksb']; rw [hnd_eq c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (by unfold layout.node.IDLE_SC; decide)]; exact X.j.1.idleC c hc,
      curT := fun c hc => by simp only [nodeAt_ksb hksb']; rw [hnd_eq c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (by unfold layout.node.CUR_THREAD; decide)]; exact X.j.1.curT c hc,
      cscC := fun c hc => by simp only [nodeAt_ksb hksb']; rw [hnd_eq c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (by unfold layout.node.CUR_SC; decide)]; exact X.j.1.cscC c hc,
      ksFit := by rw [hksb']; exact X.j.1.ksFit,
      scOffD := X.j.1.scOffD,
      cv := fun y hy => by rw [hcap_sl y (Or.inl hy)]; exact X.j.1.cv y hy,
      pml := fun y hy p mp asid hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.1.pml y hy p mp asid hc,
      vs := by rw [hksb']; exact (X.j.1.vs.of_spec (rfl : σ'.archState.armAsidTable = σ.archState.armAsidTable) hVs_kh).of_mem fun b hb => mem_wr_neA hal_st (hfa _ (.nslot _ (.vs b hb))) (fun e => hVs_st (e ▸ hb)),
      ext := (X.j.1.ext.of_spec (rfl : σ'.archState.armAsidTable = σ.archState.armAsidTable) fun q hq => hExt_kh q (by rcases hq with h | h | h <;> simp [h])).of_mem
        fun b hb => mem_wr_neA hal_st (hfa _ (.nslot _ (.ext b hb))) (fun e => hExt_st (e ▸ hb)),
      vsu := by
        rw [hksb']
        exact X.j.1.vsu.of_frame X.j.1.ext.xal (fun b hb => hb.elim
          (fun hb => mem_wr_neA hal_st (hfa _ (.nslot _ (.ext b hb))) (fun e => hExt_st (e ▸ hb)))
          (fun hb => mem_wr_neA hal_st (hfa _ (.nslot _ (.vs b hb))) (fun e => hVs_st (e ▸ hb))))
          ⟨rfl, fun p hp => hVs_kh _ (Or.inl ⟨p, hp, rfl⟩)⟩
          (PtClosedA.of_cap fun y hy => Or.inl (hcap_sl y (Or.inl hy))) }
  have hS2 : Stage2CoreA (L := L) Z s' σ' :=
    ⟨fun r hr => by rw [hExt_kh r (Or.inr (Or.inl hr))]; exact X.j.2.2.1.obj r hr,
     fun p es hp => by
       have hne : p ≠ specPtr ct := fun e => by subst e; unfold σ' stUpdA setObjA at hp; simp [Function.update] at hp
       unfold σ' stUpdA setObjA at hp; simp [Function.update, hne] at hp; exact X.j.2.2.1.back p es hp,
     fun y hy p l mp asid va hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.2.2.1.cap y hy p l mp asid va hc⟩
  have hHV : HighVSpaceCoreA (L := L) Z s' σ' :=
    ⟨fun r hr => by rw [hExt_kh r (Or.inr (Or.inr (Or.inl hr)))]; exact X.j.2.2.2.obj r hr,
     fun p l1 hp => by
       have hne : p ≠ specPtr ct := fun e => by subst e; unfold σ' stUpdA setObjA at hp; simp [Function.update] at hp
       unfold σ' stUpdA setObjA at hp; simp [Function.update, hne] at hp; exact X.j.2.2.2.back p l1 hp,
     fun y hy p mp asid hc => by rw [hcap_sl y (Or.inl hy)] at hc; exact X.j.2.2.2.cap y hy p mp asid hc⟩
  have hvc_mem : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) :=
    fun v hv o ho ho8 => mem_wr_neA hal_st (aligned_wa (X.vcpu.place.vc_al hv) o ho8)
      (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb v hv ct hct o 3328#u64 ho (by decide)).symm)
  have hwa0 : ∀ v : U64, wa v 0#u64 = v := fun v => by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  have hvc0 : ∀ v ∈ Z.V, L.mem s' v = L.mem s v := fun v hv => by
    rw [← hwa0 v]; exact hvc_mem v hv 0#u64 (by decide) (by decide)
  have htcb_other : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → o ≠ 3328#u64 →
      L.mem s' (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 hne =>
    mem_wr_neA hal_st (aligned_wa (X.vcpu.place.al_t t ht) o ho8)
      (by rw [stA_eq]; exact field_ne hta (hU.tcb_al t ht) (by decide) ho (fun _ e => hne (UScalar.eq_of_val_eq e.symm)))
  have hrun_mem : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) := fun t ht => by
    have : runVcpuA t = wa t 3672#u64 := by unfold runVcpuA; rfl
    rw [this]; exact htcb_other t ht 3672#u64 (by decide) (by decide) (by decide)
  have hkv_eq : ∀ v ∈ Z.V, ∀ x', σ'.kheap (specPtr v) = some (.archObj (.vcpu x')) →
      σ.kheap (specPtr v) = some (.archObj (.vcpu x')) := fun v hv x' hkx => by
    obtain ⟨v0, hkv0, -, -⟩ := X.vcpu.core.obj v hv
    have hne : specPtr v ≠ specPtr ct := fun e => by rw [e, hkc] at hkv0; cases hkv0
    unfold σ' stUpdA setObjA at hkx; simpa [Function.update, hne] using hkx
  have hVcore : VcpuCoreA (L := L) Z s' σ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨v0, hkv0, ht0, hr0⟩ := X.vcpu.core.obj v hv
      have hne : specPtr v ≠ specPtr ct := fun e => by rw [e, hkc] at hkv0; cases hkv0
      exact ⟨v0, by unfold σ' stUpdA setObjA; simp [Function.update, hne, hkv0],
        by rw [hvc0 v hv]; exact ht0, by rw [hvc_mem v hv 24#u64 (by decide) (by decide)]; exact hr0⟩
    · intro p xv hkp
      have hne : p ≠ specPtr ct := fun e => by subst e; unfold σ' stUpdA setObjA at hkp; simp [Function.update] at hkp
      unfold σ' stUpdA setObjA at hkp; simp [Function.update, hne] at hkp
      exact X.vcpu.core.back p xv hkp
    · intro t ht
      obtain ⟨xt, hkt, hv0, hr0⟩ := X.vcpu.core.tcb t ht
      by_cases et : t = ct
      · subst t; rw [hkc] at hkt; cases hkt
        exact ⟨{ x with tcbState := .running }, by unfold σ' stUpdA setObjA; simp [Function.update],
          by rw [htcb_other ct hct 3664#u64 (by decide) (by decide) (by decide)]; exact hv0,
          by rw [hrun_mem ct hct]; exact hr0⟩
      · exact ⟨xt, by rw [hT_other t ht et]; exact hkt,
          by rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)]; exact hv0,
          by rw [hrun_mem t ht]; exact hr0⟩
    · intro y hy p hcap; rw [hcap_sl y (Or.inl hy)] at hcap; exact X.vcpu.core.cap y hy p hcap
  have hVrel : VcpuRelA (L := L) Z OS Ub s' σ' := by
    refine ⟨hVcore, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch, by rw [hksb']; exact X.vcpu.place⟩
    · intro v hv; rw [hvc_mem v hv 8#u64 (by decide) (by decide)]; exact X.vcpu.owner v hv
    · intro v hv x' hkx; rw [hvc_mem v hv 16#u64 (by decide) (by decide)]; exact X.vcpu.vppi v hv x' (hkv_eq v hv x' hkx)
    · intro v hv x' hkx; rw [hvc_mem v hv 32#u64 (by decide) (by decide)]; exact X.vcpu.runOff v hv x' (hkv_eq v hv x' hkx)
    · intro v hv x' hkx; rw [hvc_mem v hv 40#u64 (by decide) (by decide)]; exact X.vcpu.runOut v hv x' (hkv_eq v hv x' hkx)
    · intro v hv x' hkx i hi
      have hlt : (vcpuRegOffA i).val < 4096 := by rw [vcpuRegOffA_val hi]; omega
      have h8 : (vcpuRegOffA i).val % 8 = 0 := by rw [vcpuRegOffA_val hi]; omega
      rw [vcpuRegWA, hvc_mem v hv (vcpuRegOffA i) hlt h8]; exact X.vcpu.regs v hv x' (hkv_eq v hv x' hkx) i hi
    · intro v hv t ht hne; rw [hvc0 v hv] at ht
      obtain ⟨htT, htv⟩ := X.vcpu.bind_v2t v hv t ht hne
      exact ⟨htT, by rw [htcb_other t htT 3664#u64 (by decide) (by decide) (by decide)]; exact htv⟩
    · intro t ht v hv hne; rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hv
      obtain ⟨hvV, hvt⟩ := X.vcpu.bind_t2v t ht v hv hne
      exact ⟨hvV, by rw [hvc0 v hvV]; exact hvt⟩
    · intro v hv c hc hne; rw [hvc_mem v hv 24#u64 (by decide) (by decide)] at hc
      obtain ⟨hcT, hcv⟩ := X.vcpu.run_v2c v hv c hc hne
      exact ⟨hcT, by rw [hrun_mem c hcT]; exact hcv⟩
    · intro c hc v hv hne; rw [hrun_mem c hc] at hv
      obtain ⟨hvV, hvc'⟩ := X.vcpu.run_c2v c hc v hv hne
      exact ⟨hvV, by rw [hvc_mem v hvV 24#u64 (by decide) (by decide)]; exact hvc'⟩
    · intro c hc hne; rw [hrun_mem c hc] at hne
      have hne_c : c ≠ ct := fun ec => by subst ec; exact hne hno_run
      rw [mem_wr_neA hal_st (by rw [stA_eq]; exact aligned_wa (X.vcpu.place.al_t c hc) 3328#u64 (by decide))
        (by rw [stA_eq, stA_eq]; exact field_ne hta (hU.tcb_al c hc) (by decide) (by decide) (fun e => absurd e.symm hne_c))]
      exact X.vcpu.run_state c hc hne
    · intro t ht hne; rw [htcb_other t ht 3664#u64 (by decide) (by decide) (by decide)] at hne
      rw [hrun_mem t ht]; exact X.vcpu.bind_run_disj t ht hne
    · intro c hc
      have hni : L.nodeAt s' c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
        unfold LawfulStore.nodeAt; rw [hksb']
      rw [hni, hnd_eq c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (by unfold layout.node.IDLE_THREAD; decide)]
      have hidT := hIdleT c hc
      rw [htcb_other _ hidT 3664#u64 (by decide) (by decide) (by decide), hrun_mem _ hidT]
      exact X.vcpu.idle_no_vcpu c hc
    · intro v hv hor; rw [hvc0 v hv, hvc_mem v hv 24#u64 (by decide) (by decide)] at hor
      obtain ⟨y, hy, hcap⟩ := X.vcpu.live v hv hor
      exact ⟨y, hy, by rw [hcap_os y hy]; exact hcap⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par s' := X.tr.keepO hos'
  have hCar : CarryA Z (L.mem s') σ' :=
    ⟨X.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
     X.car.2.of_keepA hTy.1 hTy.2 fun y hy => by rw [hcap_os y ((X.tr.lk.members y).1 hy).1]; exact CapFinEqA.refl _⟩
  have hF : FrameMemRelA Z OS Ub (L.ksb s') (L.mem s') σ'.machineState.underlyingMemory :=
    ⟨X.fmem.aligned, fun b hb => by
      rw [mem_wr_neA hal_st (X.fmem.aligned b hb)
        (fun e => X.fmem.disj_tcb b hb ct hct 3328#u64 (by decide) (by rw [← stA_eq]; exact e.symm))]
      exact X.fmem.agree b hb,
     fun y hy ptr sz r mp s2 asid va hc => by rw [hcap_os y hy] at hc; exact X.fmem.frames y hy ptr sz r mp s2 asid va hc,
     X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc, by rw [hksb']; exact X.fmem.disj_ks⟩
  have hRegs : TcbRegsRelA (L.mem s') σ' Z.T := by
    intro t ht xt hkt r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA t r
    have hlt := regIdxA_lt r
    have hta_t := hU.tcb_al t ht
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hta_t.align; omega) _ (by omega)
    rw [mem_wr_neA hal_st hal_r (by
      rw [stA_eq, hreg_eq]
      have h3328 : (3328#u64 : U64).val = 3328 := rfl
      exact field_ne hta hta_t (by decide) (by omega) (fun _ => by omega))]
    by_cases et : t = ct
    · subst t; unfold σ' stUpdA setObjA at hkt; simp [Function.update] at hkt; subst hkt
      exact X.regs ct hct x hkc r
    · rw [hT_other t ht et] at hkt; exact X.regs t ht xt hkt r
  exact ⟨⟨⟨hJ, hVcore, hS2, hHV⟩, hTr, hCar, hVrel, hF, hRegs⟩, rfl⟩

/-! ## Section 5: `vcpu.complete_run` refinement -/

/-- `inUserFrame` is preserved when `updKSc` overwrites a non-`dataPage` object (such as a TCB or VCPU). -/
theorem inUserFrame_updKScA {σ : State Unit} {p : ObjRef} {o0 o1 : KernelObject}
    (h0 : σ.kheap p = some o0) (hnd : ∀ sz, o0 ≠ .archObj (.dataPage false sz))
    {q : ObjRef} (hq : inUserFrame q σ) :
    inUserFrame q (updKSc σ p o1) := by
  obtain ⟨sz, hsz⟩ := hq
  refine ⟨sz, ?_⟩
  have hne : (q &&& ~~~(mask (pageBitsForSize sz))) ≠ p := fun e => by
    rw [e, h0] at hsz; exact hnd sz (Option.some.inj hsz)
  rw [updKSc_other _ hne]; exact hsz

/-- Preservation bundle for `complete_run_refinesA` and `unbind_refinesA`, allowing clean chaining
of `OSKeep`, `hBufNotS2`, `hRunSched`, `hUbUser`, `hvc_cap`, and `ht_not_idle` across multiple steps. -/
structure VcpuRunPresA {S : Type} {st : machine.Store S} (L : LawfulStore st)
    (Z : XSetsA) (OS : Set U64) (s s' : S) (σ σ' : State Unit) : Prop where
  os : OSKeep st OS s s'
  tcb_meta : ∀ t ∈ Z.T,
    L.mem s' (inqA t) = L.mem s (inqA t) ∧ L.mem s' (scA t) = L.mem s (scA t)
  sc_max : ∀ c ∈ Z.C, L.mem s' (maxA c) = L.mem s (maxA c)
  idle : ∀ c ∈ Z.Cs,
    L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)
  user_frame : ∀ q, inUserFrame q σ → inUserFrame q σ'
  run_mon : ∀ u ∈ Z.T, L.mem s' (runVcpuA u) ≠ 0#u64 → L.mem s (runVcpuA u) ≠ 0#u64

theorem VcpuRunPresA.refl {S : Type} {st : machine.Store S} (L : LawfulStore st)
    (Z : XSetsA) (OS : Set U64) (s : S) (σ : State Unit) :
    VcpuRunPresA L Z OS s s σ σ :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ h => h⟩

theorem VcpuRunPresA.trans {S : Type} {st : machine.Store S} {L : LawfulStore st}
    {Z : XSetsA} {OS : Set U64} {s1 s2 s3 : S} {σ1 σ2 σ3 : State Unit}
    (h1 : VcpuRunPresA L Z OS s1 s2 σ1 σ2) (h2 : VcpuRunPresA L Z OS s2 s3 σ2 σ3) :
    VcpuRunPresA L Z OS s1 s3 σ1 σ3 :=
  ⟨fun y hy => ⟨(h2.os y hy).1.trans (h1.os y hy).1, (h2.os y hy).2.1.trans (h1.os y hy).2.1,
      (h2.os y hy).2.2.1.trans (h1.os y hy).2.2.1, (h2.os y hy).2.2.2.trans (h1.os y hy).2.2.2⟩,
   fun t ht => ⟨(h2.tcb_meta t ht).1.trans (h1.tcb_meta t ht).1, (h2.tcb_meta t ht).2.trans (h1.tcb_meta t ht).2⟩,
   fun c hc => (h2.sc_max c hc).trans (h1.sc_max c hc),
   fun c hc => (h2.idle c hc).trans (h1.idle c hc),
   fun q hq => h2.user_frame q (h1.user_frame q hq),
   fun u hu h => h1.run_mon u hu (h2.run_mon u hu h)⟩

/-- Helper: `msginfo.MessageInfo.to_word` of `MessageInfo.new 0 0 0 4` equals `4#u64`,
matching `Fl4SpecA64.messageInfoToData ⟨4, 0, 0, 0⟩`. -/
private theorem msginfo_4_eqA :
    (do let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 4#u64; msginfo.MessageInfo.to_word mi) = ok 4#u64 ∧
    (4#u64 : U64).bv = Fl4SpecA64.messageInfoToData ⟨4, 0, 0, 0⟩ := by
  constructor
  · unfold msginfo.MessageInfo.new msginfo.MessageInfo.to_word
    rw [bind_ok, lift_ok, bind_ok, u64_shl_i32_ok (by decide) (by decide), bind_ok,
        lift_ok, bind_ok, u64_shl_i32_ok (by decide) (by decide), bind_ok,
        lift_ok, bind_ok, lift_ok, bind_ok, u64_shl_i32_ok (by decide) (by decide), bind_ok,
        lift_ok, bind_ok, lift_ok, bind_ok]
    congr 1
  · unfold Fl4SpecA64.messageInfoToData; decide

/-- Helper: `msg.msg_register` for `0..3` maps to `X2..X5`. -/
private theorem msg_reg_0_3_eqA :
    msg.msg_register 0#u64 = ok layout.reg.X2 ∧
    msg.msg_register 1#u64 = ok layout.reg.X3 ∧
    msg.msg_register 2#u64 = ok layout.reg.X4 ∧
    msg.msg_register 3#u64 = ok layout.reg.X5 := by
  refine ⟨by unfold msg.msg_register; rfl,
          by unfold msg.msg_register; rfl,
          by unfold msg.msg_register; rfl,
          by unfold msg.msg_register; rfl⟩

/-- Helper: `vcpu.read_state_to_frame` only writes aligned words inside `FrameWinA Ub frame`,
leaving every aligned word outside `Ub` untouched. -/
private theorem read_state_to_frame_keeps_offUbA {Ub : Set U64} {s : S} {a : A}
    (hP : VcpuPlatAgreeA ar) {vc frame mask : U64} (hWin : FrameWinA Ub frame)
    (hUbAl : ∀ b ∈ Ub, Aligned b) :
    vcpu.read_state_to_frame st ar s a vc frame mask ⦃ s' =>
      ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s q ⦄ := by
  have hwr_win : ∀ (s0 : S) (k : Nat) (hk : k < 128) (w : U64) (q : U64),
      Aligned q → q ∉ Ub → L.mem (L.wr s0 (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) w) q = L.mem s0 q := by
    intro s0 k hk w q hq hqu
    exact mem_wr_neA (hUbAl _ (hWin.2 k hk)) hq (fun e => hqu (e ▸ hWin.2 k hk))
  have hcopy : ∀ (s0 : S) (from_r to_r : U64), from_r.val ≤ to_r.val + 1 → to_r.val < 64 →
      vcpu.copy_reg_range_to_frame st s0 vc frame from_r to_r ⦃ s' =>
        ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q ⦄ := by
    intro s0 from_r to_r hle0 hto
    unfold vcpu.copy_reg_range_to_frame vcpu.copy_reg_range_to_frame_loop
    apply loop.spec_decr_nat (measure := fun p : S × U64 => to_r.val + 1 - p.2.val)
      (inv := fun p => p.2.val ≤ to_r.val + 1 ∧ ∀ q, Aligned q → q ∉ Ub → L.mem p.1 q = L.mem s0 q)
      (post := fun s' => ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q)
    swap
    · exact ⟨hle0, fun _ _ _ => rfl⟩
    rintro ⟨s1, r⟩ ⟨hrle, hkeep⟩
    dsimp only
    unfold vcpu.copy_reg_range_to_frame_loop.body
    by_cases hle : r ≤ to_r
    · have hrlt : r.val < 64 := by have : r.val ≤ to_r.val := hle; omega
      rw [if_pos hle, u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok,
          vcpu_reg_get_u64_eqA s1 vc r hrlt, bind_ok, L.write_eq, bind_ok,
          u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      have h8r : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
        congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
      have hr1 : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
        change (BitVec.ofNat 64 (r.val + 1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by rw [hr1]; have : r.val ≤ to_r.val := hle; omega, fun q hq hqu => ?_⟩, by dsimp only; rw [hr1]; have : r.val ≤ to_r.val := hle; omega⟩
      rw [h8r, hwr_win s1 r.val (by omega) _ q hq hqu, hkeep q hq hqu]
    · rw [if_neg hle, WP.spec_ok]; exact hkeep
  have hloop0 : ∀ (s0 : S),
      vcpu.read_state_to_frame_loop0 st s0 vc frame fl4GicV3 fl4_abi.consts.vcpu_reg.VGIC_AP1R0 ⦃ s' =>
        ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q ⦄ := by
    intro s0
    have h44 : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val = vrVgicAp1r0 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0 vrVgicAp1r0; rfl
    have h47 : fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val = vrVgicAp1r3 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3 vrVgicAp1r3; rfl
    unfold vcpu.read_state_to_frame_loop0
    apply loop.spec_decr_nat (measure := fun p : S × U64 => vrVgicAp1r3 + 1 - p.2.val)
      (inv := fun p => p.2.val ≤ vrVgicAp1r3 + 1 ∧ ∀ q, Aligned q → q ∉ Ub → L.mem p.1 q = L.mem s0 q)
      (post := fun s' => ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q)
    swap
    · exact ⟨by rw [h44]; unfold vrVgicAp1r0 vrVgicAp1r3; decide, fun _ _ _ => rfl⟩
    rintro ⟨s1, r⟩ ⟨hrle, hkeep⟩
    dsimp only
    unfold vcpu.read_state_to_frame_loop0.body
    by_cases hle : r ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3
    · have hrle' : r.val ≤ vrVgicAp1r3 := by have : r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val := hle; omega
      have hrlt : r.val < 64 := by unfold vrVgicAp1r3 at *; omega
      have hval_ok : (if fl4GicV3 then vcpu.reg_get st s1 vc r else ok 0#u64) =
          ok (if fl4GicV3 then L.mem s1 (vcpuRegWA vc r.val) else 0#u64) := by
        cases fl4GicV3
        · rfl
        · exact vcpu_reg_get_u64_eqA s1 vc r hrlt
      rw [if_pos hle, hval_ok, bind_ok, u64_mul_ok (by change r.val * 8 < 2 ^ 64; omega), bind_ok,
          lift_ok, bind_ok, L.write_eq, bind_ok, u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      have h8r : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
        congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
      have hr1 : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
        change (BitVec.ofNat 64 (r.val + 1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by rw [hr1]; omega, fun q hq hqu => ?_⟩, by dsimp only; rw [hr1]; omega⟩
      rw [h8r, hwr_win s1 r.val (by omega) _ q hq hqu, hkeep q hq hqu]
    · rw [if_neg hle, WP.spec_ok]; exact hkeep
  have hloop1 : ∀ (s0 : S),
      vcpu.read_state_to_frame_loop1 st s0 vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 ⦃ s' =>
        ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q ⦄ := by
    intro s0
    unfold vcpu.read_state_to_frame_loop1
    apply loop.spec_decr_nat (measure := fun p : S × U64 => 16 - p.2.val)
      (inv := fun p => p.2.val ≤ 16 ∧ ∀ q, Aligned q → q ∉ Ub → L.mem p.1 q = L.mem s0 q)
      (post := fun s' => ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q)
    swap
    · exact ⟨by dsimp; decide, fun _ _ _ => rfl⟩
    rintro ⟨s1, i⟩ ⟨hile, hkeep⟩
    dsimp only
    unfold vcpu.read_state_to_frame_loop1.body
    by_cases hi16 : i < 16#u64
    · have hilt : i.val < 16 := hi16
      have hr_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = vrVgicLr0 + i.val := by
        rw [wa_valP]
        have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
        rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
      have hr_lt64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val < 64 := by rw [hr_val]; unfold vrVgicLr0; omega
      have hval_ok : (if i < ⟨BitVec.ofNat 64 fl4NumLrs⟩ then
            vcpu.reg_get st s1 vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i) else ok 0#u64) =
          ok (if i < ⟨BitVec.ofNat 64 fl4NumLrs⟩ then L.mem s1 (vcpuRegWA vc (vrVgicLr0 + i.val)) else 0#u64) := by
        by_cases hlt : i < ⟨BitVec.ofNat 64 fl4NumLrs⟩
        · rw [if_pos hlt, if_pos hlt, vcpu_reg_get_u64_eqA s1 vc _ hr_lt64, hr_val]
        · rw [if_neg hlt, if_neg hlt]
      rw [if_pos hi16, lift_ok, bind_ok, hval_ok, bind_ok,
          u64_mul_ok (by rw [hr_val]; change (vrVgicLr0 + i.val) * 8 < 2 ^ 64; unfold vrVgicLr0; omega), bind_ok,
          lift_ok, bind_ok, L.write_eq, bind_ok, u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      have hmul : (⟨BitVec.ofNat 64 ((wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val * 8#u64.val)⟩ : U64) =
          ⟨BitVec.ofNat 64 (8 * (vrVgicLr0 + i.val))⟩ := by
        congr 1; rw [hr_val]; congr 1; change (vrVgicLr0 + i.val) * 8 = 8 * (vrVgicLr0 + i.val); omega
      have hi1 : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
        change (BitVec.ofNat 64 (i.val + 1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by rw [hi1]; omega, fun q hq hqu => ?_⟩, by dsimp only; rw [hi1]; omega⟩
      rw [hmul, hwr_win s1 (vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega) _ q hq hqu, hkeep q hq hqu]
    · rw [if_neg hi16, WP.spec_ok]; exact hkeep
  have hloop2 : ∀ (s0 : S) (tp : U64),
      vcpu.read_state_to_frame_loop2 st s0 (wa frame 512#u64) tp 0#u64 ⦃ s' =>
        ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q ⦄ := by
    intro s0 tp
    have hcnt : layout.reg.COUNT.val = 37 := by unfold layout.reg.COUNT; rfl
    unfold vcpu.read_state_to_frame_loop2
    apply loop.spec_decr_nat (measure := fun p : S × U64 => 37 - p.2.val)
      (inv := fun p => p.2.val ≤ 37 ∧ ∀ q, Aligned q → q ∉ Ub → L.mem p.1 q = L.mem s0 q)
      (post := fun s' => ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q)
    swap
    · exact ⟨by dsimp; decide, fun _ _ _ => rfl⟩
    rintro ⟨s1, i⟩ ⟨hile, hkeep⟩
    dsimp only
    unfold vcpu.read_state_to_frame_loop2.body
    by_cases hi37 : i < layout.reg.COUNT
    · have hilt : i.val < 37 := by have : i.val < layout.reg.COUNT.val := hi37; omega
      have hval_ok : (if tp != 0#u64 then obj.Tcb.reg st tp s1 i else ok 0#u64) =
          ok (if tp != 0#u64 then L.mem s1 (Endp.regA tp i) else 0#u64) := by
        by_cases hnz : (tp != 0#u64) = true
        · rw [if_pos hnz, if_pos hnz]; exact eq_of_spec_fd (obj.Tcb.reg.spec s1 tp i)
        · rw [if_neg hnz, if_neg hnz]
      rw [if_pos hi37, hval_ok, bind_ok, u64_mul_ok (by change i.val * 8 < 2 ^ 64; omega), bind_ok,
          lift_ok, bind_ok, L.write_eq, bind_ok, u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      have hwa_eq : wa (wa frame 512#u64) ⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ =
          wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩ := by
        apply UScalar.eq_of_val_eq
        rw [wa_valP, wa_valP, wa_valP]
        have h512 : (512#u64 : U64).val = 512 := rfl
        have h8i : (⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ : U64).val = 8 * i.val := by
          change (BitVec.ofNat 64 (i.val * 8)).toNat = 8 * i.val
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h864 : (⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩ : U64).val = 512 + 8 * i.val := by
          change (BitVec.ofNat 64 _).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [h512, h8i, h864, Nat.mod_eq_of_lt (by have := hWin.1; omega),
            Nat.mod_eq_of_lt (by have := hWin.1; omega), Nat.mod_eq_of_lt (by have := hWin.1; omega)]; omega
      have hi1 : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
        change (BitVec.ofNat 64 (i.val + 1)).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by rw [hi1]; omega, fun q hq hqu => ?_⟩, by dsimp only; rw [hi1]; omega⟩
      rw [hwa_eq, hwr_win s1 (64 + i.val) (by omega) _ q hq hqu, hkeep q hq hqu]
    · rw [if_neg hi37, WP.spec_ok]; exact hkeep
  have hGprs : ∀ (s0 : S),
      (do
        let i ← fl4_abi.consts.vcpu_state_mask.GPRS
        let i1 ← lift (mask &&& i)
        if i1 != 0#u64 then do
          let i2 ← 64#u64 * 8#u64
          let gpr_base ← lift (wa frame i2)
          let i3 ← lift (wa vc vcpu.TCB)
          let t_ptr ← st.read s0 i3
          vcpu.read_state_to_frame_loop2 st s0 gpr_base t_ptr 0#u64
        else ok s0) ⦃ s' => ∀ q, Aligned q → q ∉ Ub → L.mem s' q = L.mem s0 q ⦄ := by
    intro s0
    rw [sm_gprs_ok, bind_ok, lift_ok, bind_ok]
    by_cases hg : (mask &&& 16#u64 != 0#u64) = true
    · rw [if_pos hg, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
      exact hloop2 s0 (L.mem s0 (wa vc vcpu.TCB))
    · rw [if_neg hg, WP.spec_ok]; intro _ _ _; rfl
  unfold vcpu.read_state_to_frame
  by_cases hm0 : mask = 0#u64
  · rw [if_pos hm0, WP.spec_ok]; intro _ _ _; rfl
  · rw [if_neg hm0]
    -- Step 1: EL1_SYSREGS
    rw [sm_el1_ok, bind_ok, lift_ok, bind_ok]
    refine WP.spec_bind (Pₘ := fun s1 => ∀ q, Aligned q → q ∉ Ub → L.mem s1 q = L.mem s q) ?_ ?_
    · by_cases h1 : (mask &&& 1#u64 != 0#u64) = true
      · rw [if_pos h1]
        refine WP.spec_bind (hcopy s 0#u64 fl4_abi.consts.vcpu_reg.CSSELR_EL1 (by decide) (by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1; decide)) ?_
        intro s1a h1a
        refine WP.spec_mono (hcopy s1a fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1
          (by unfold fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1; decide)
          (by unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1; decide)) ?_
        intro s1 h1b q hq hqu; rw [h1b q hq hqu, h1a q hq hqu]
      · rw [if_neg h1, WP.spec_ok]; intro _ _ _; rfl
    · intro s1 h1'
      -- Step 2: HYP
      rw [sm_hyp_ok, bind_ok, lift_ok, bind_ok]
      refine WP.spec_bind (Pₘ := fun s2 => ∀ q, Aligned q → q ∉ Ub → L.mem s2 q = L.mem s q) ?_ ?_
      · by_cases h2 : (mask &&& 2#u64 != 0#u64) = true
        · rw [if_pos h2]
          have hvmp : fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val = vrVmpidr := by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2 vrVmpidr; rfl
          have hvdi : fl4_abi.consts.vcpu_reg.VDISR_EL2.val = vrVdisr := by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl
          rw [u64_mul_ok (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, lift_ok, bind_ok,
              vcpu_reg_get_u64_eqA s1 vc _ (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, L.write_eq, bind_ok,
              u64_mul_ok (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, lift_ok, bind_ok,
              vcpu_reg_get_u64_eqA _ vc _ (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, L.write_eq, bind_ok]
          have hm1 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩ := by
            congr 1; rw [hvmp]; unfold vrVmpidr; rfl
          have hm2 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VDISR_EL2.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩ := by
            congr 1; rw [hvdi]; unfold vrVdisr; rfl
          refine WP.spec_bind (hcopy _ fl4_abi.consts.vcpu_reg.VPIDR_EL2 fl4_abi.consts.vcpu_reg.VSESR_EL2
            (by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 fl4_abi.consts.vcpu_reg.VSESR_EL2; decide)
            (by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2; decide)) ?_
          intro s2a h2a
          refine WP.spec_mono (hcopy s2a fl4_abi.consts.vcpu_reg.FAR_EL2 fl4_abi.consts.vcpu_reg.ESR_EL2
            (by unfold fl4_abi.consts.vcpu_reg.FAR_EL2 fl4_abi.consts.vcpu_reg.ESR_EL2; decide)
            (by unfold fl4_abi.consts.vcpu_reg.ESR_EL2; decide)) ?_
          intro s2 h2b q hq hqu
          rw [h2b q hq hqu, h2a q hq hqu, hm2, hwr_win _ vrVdisr (by unfold vrVdisr; decide) _ q hq hqu,
              hm1, hwr_win _ vrVmpidr (by unfold vrVmpidr; decide) _ q hq hqu, h1' q hq hqu]
        · rw [if_neg h2, WP.spec_ok]; exact h1'
      · intro s2 h2'
        -- Step 3: TIMER
        rw [sm_timer_ok, bind_ok, lift_ok, bind_ok]
        refine WP.spec_bind (Pₘ := fun s3 => ∀ q, Aligned q → q ∉ Ub → L.mem s3 q = L.mem s q) ?_ ?_
        · by_cases h3 : (mask &&& 4#u64 != 0#u64) = true
          · rw [if_pos h3]
            refine WP.spec_bind (hcopy s2 fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1
              (by unfold fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1; decide)
              (by unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1; decide)) ?_
            intro s3a h3a
            rw [u64_add_ok (by decide), bind_ok, u64_mul_ok (by decide), bind_ok, lift_ok, bind_ok,
                lift_ok, bind_ok, L.read_eq, bind_ok, L.write_eq, WP.spec_ok]
            intro q hq hqu
            have h101 : (⟨BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (64#u64.val + 37#u64.val)⟩ : U64).val * 8#u64.val)⟩ : U64) =
                ⟨BitVec.ofNat 64 (8 * 101)⟩ := rfl
            rw [h101, hwr_win s3a 101 (by decide) _ q hq hqu, h3a q hq hqu, h2' q hq hqu]
          · rw [if_neg h3, WP.spec_ok]; exact h2'
        · intro s3 h3'
          -- Step 4: VGIC / VGIC_LR / GPRS
          rw [sm_vgic_ok, bind_ok, lift_ok, bind_ok]
          by_cases h4 : (mask &&& 8#u64 != 0#u64) = true
          · rw [if_pos h4, vcpu_num_lrs_eqA hP a, bind_ok]
            obtain ⟨g, hga, hgb⟩ := hP.gic a
            rw [hga, bind_ok]
            have hgvtr : fl4_abi.consts.vcpu_reg.VGIC_VTR.val = vrVgicVtr := by unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr; rfl
            have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
            rw [u64_mul_ok (by rw [hgvtr]; unfold vrVgicVtr; decide), bind_ok, lift_ok, bind_ok,
                hP.vtr a, bind_ok, hdec, vcpu_abi_vgic_vtr_eqA hP a, bind_ok, L.write_eq, bind_ok]
            have hm_vtr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_VTR.val * 8#u64.val)⟩ : U64) =
                ⟨BitVec.ofNat 64 (8 * vrVgicVtr)⟩ := by congr 1; rw [hgvtr]; unfold vrVgicVtr; rfl
            refine WP.spec_bind (hcopy _ fl4_abi.consts.vcpu_reg.VGIC_HCR fl4_abi.consts.vcpu_reg.VGIC_AP0R3
              (by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR fl4_abi.consts.vcpu_reg.VGIC_AP0R3; decide)
              (by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3; decide)) ?_
            intro s4a h4a
            refine WP.spec_bind (hloop0 s4a) ?_
            intro s4b h4b
            refine WP.spec_bind (hloop1 s4b) ?_
            intro s4c h4c
            refine WP.spec_mono (hGprs s4c) ?_
            intro s' hs' q hq hqu
            rw [hs' q hq hqu, h4c q hq hqu, h4b q hq hqu, h4a q hq hqu,
                hm_vtr, hwr_win s3 vrVgicVtr (by unfold vrVgicVtr; decide) _ q hq hqu, h3' q hq hqu]
          · rw [if_neg h4, sm_vgic_lr_ok, bind_ok, lift_ok, bind_ok]
            by_cases h5 : (mask &&& 32#u64 != 0#u64) = true
            · rw [if_pos h5, vcpu_num_lrs_eqA hP a, bind_ok]
              have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
              have helrsr : fl4_abi.consts.vcpu_reg.VGIC_ELRSR.val = vrVgicElrsr := by unfold fl4_abi.consts.vcpu_reg.VGIC_ELRSR vrVgicElrsr; rfl
              rw [u64_mul_ok (by rw [hvhcr]; unfold vrVgicHcr; decide), bind_ok, lift_ok, bind_ok,
                  vcpu_reg_get_u64_eqA s3 vc _ (by rw [hvhcr]; unfold vrVgicHcr; decide), bind_ok, L.write_eq, bind_ok,
                  u64_mul_ok (by rw [helrsr]; unfold vrVgicElrsr; decide), bind_ok, lift_ok, bind_ok,
                  vcpu_reg_get_u64_eqA _ vc _ (by rw [helrsr]; unfold vrVgicElrsr; decide), bind_ok, L.write_eq, bind_ok]
              have hm_hcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_HCR.val * 8#u64.val)⟩ : U64) =
                  ⟨BitVec.ofNat 64 (8 * vrVgicHcr)⟩ := by congr 1; rw [hvhcr]; unfold vrVgicHcr; rfl
              have hm_elr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_ELRSR.val * 8#u64.val)⟩ : U64) =
                  ⟨BitVec.ofNat 64 (8 * vrVgicElrsr)⟩ := by congr 1; rw [helrsr]; unfold vrVgicElrsr; rfl
              have hloop3 : ∀ s0 : S, vcpu.read_state_to_frame_loop3 st s0 vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 =
                  vcpu.read_state_to_frame_loop1 st s0 vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 := fun s0 => by
                unfold vcpu.read_state_to_frame_loop3 vcpu.read_state_to_frame_loop1; congr 1
              rw [hloop3]
              refine WP.spec_bind (hloop1 _) ?_
              intro s5a h5a
              refine WP.spec_mono (hGprs s5a) ?_
              intro s' hs' q hq hqu
              rw [hs' q hq hqu, h5a q hq hqu,
                  hm_elr, hwr_win _ vrVgicElrsr (by unfold vrVgicElrsr; decide) _ q hq hqu,
                  hm_hcr, hwr_win s3 vrVgicHcr (by unfold vrVgicHcr; decide) _ q hq hqu, h3' q hq hqu]
            · rw [if_neg h5]
              refine WP.spec_mono (hGprs s3) ?_
              intro s' hs' q hq hqu
              rw [hs' q hq hqu, h3' q hq hqu]

private theorem ctxUpdA_idem (σ : State Unit) (t : ObjRef) (x : Tcb) (uc1 uc2 : UserContext) :
    ctxUpdA (ctxUpdA σ t x uc1) t { x with tcbArch := archTcbContextSet uc1 x.tcbArch } uc2 =
      ctxUpdA σ t x uc2 := by
  cases σ with
  | mk a b =>
    cases a; unfold ctxUpdA setObjA archTcbContextSet; dsimp only; congr 1; congr 1
    funext p; by_cases hp : p = t <;> simp [Function.update, hp]

private theorem asUser_det_oneA {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) {f : NonDet UserContext Unit} {uc' : UserContext}
    (hf : f (archTcbContextGet x.tcbArch) = ({((), uc')}, False)) :
    asUser (Z := Unit) t f σ = ({((), ctxUpdA σ t x uc')}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  have hsel : NonDet.selectF (f (archTcbContextGet x.tcbArch)) σ = ({(((), uc'), σ)}, False) := by
    rw [hf]
    simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨Set.ext fun y => by simp [Prod.ext_iff], trivial⟩
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) σ =
      ({((), ctxUpdA σ t x uc')}, False) := by
    unfold setObject
    rw [nd_bind_oneSc ho, nd_bind_oneSc (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_oneSc (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    rfl
  unfold asUser
  rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
    nd_bind_oneSc hsel]
  dsimp only
  rw [nd_bind_oneSc (show (pure _ : SMonad Unit Tcb) σ = _ from rfl), nd_bind_oneSc hso]
  rfl

private theorem asUser_seqA {σ σ1 σ2 : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) {f g : NonDet UserContext Unit}
    {uc1 uc2 : UserContext}
    (hf : f (archTcbContextGet x.tcbArch) = ({((), uc1)}, False))
    (hg : g uc1 = ({((), uc2)}, False))
    (h1 : asUser (Z := Unit) t f σ = ({((), σ1)}, False))
    (h2 : asUser (Z := Unit) t g σ1 = ({((), σ2)}, False)) :
    asUser (Z := Unit) t (f >>= fun _ => g) σ = ({((), σ2)}, False) := by
  have heq1 := asUser_det_oneA hk hf
  rw [h1] at heq1
  have hσ1 : σ1 = ctxUpdA σ t x uc1 := by
    have h := congrArg Prod.fst heq1; dsimp only at h
    have hmem : ((), σ1) ∈ ({((), ctxUpdA σ t x uc1)} : Set (Unit × State Unit)) := by rw [← h]; exact Set.mem_singleton _
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 hmem)).2
  subst hσ1
  have hk1 : (ctxUpdA σ t x uc1).kheap t = some (.tcb { x with tcbArch := archTcbContextSet uc1 x.tcbArch }) := by
    unfold ctxUpdA setObjA archTcbContextSet; simp [Function.update]
  have heq2 := asUser_det_oneA hk1 (f := g) (uc' := uc2) (by simpa [archTcbContextGet, archTcbContextSet] using hg)
  rw [h2] at heq2
  have hσ2 : σ2 = ctxUpdA σ t x uc2 := by
    have h := congrArg Prod.fst heq2; dsimp only at h
    have hmem : ((), σ2) ∈ ({((), ctxUpdA (ctxUpdA σ t x uc1) t { x with tcbArch := archTcbContextSet uc1 x.tcbArch } uc2)} : Set (Unit × State Unit)) := by
      rw [← h]; exact Set.mem_singleton _
    have := (Prod.mk.inj (Set.mem_singleton_iff.1 hmem)).2
    rwa [ctxUpdA_idem] at this
  subst hσ2
  exact asUser_det_oneA hk (by rw [nd_bind_oneSc hf]; exact hg)

set_option maxHeartbeats 400000 in
/-- Helper: the 7 TCB user-register writes in `vcpu.complete_run` (BADGE, X2..X5, MSG_INFO,
FAULT_IP := NEXT_IP) refine the corresponding `asUser` / `setMessageInfo` spec steps and
preserve `VcpuXferStateA` and all non-register TCB/VCPU/SC words. -/
private theorem complete_run_regs_stepA {AR : A → HwRootA → Prop} {Z : XSetsA}
    {OS Ub : Set U64} {m : Fl4SpecA64.McState} {a1 : A} {s3 : S} {σ3 : State Unit}
    (X3 : VcpuXferStateA (L := L) AR Z OS Ub m a1 s3 σ3)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu3 : (L.cpu s3).val < 128)
    (hfa3 : ∀ q, FootA (L := L) Z s3 q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdle3 : ∀ c ∈ Z.Cs, L.mem s3 (L.nodeAt s3 c layout.node.IDLE_THREAD) ∈ Z.T)
    (hksTcb3 : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s3) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {ct : U64} (hct : ct ∈ Z.T) {x3 : Tcb} (hkc3 : σ3.kheap (specPtr ct) = some (.tcb x3))
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64)
    {α : Type} {k : S → Result α} {P : α → Prop}
    (hk_cont : ∀ s10 σ10 x10,
        VcpuXferStateA (L := L) AR Z OS Ub m a1 s10 σ10 →
        (∀ tail : SMonad Unit Unit, (do
          asUser (Z := Unit) (specPtr ct) (setRegister badge_register 0)
          asUser (specPtr ct) do
            setRegister .x2 stopSpec.word
            setRegister .x3 w1.bv
            setRegister .x4 w2.bv
            setRegister .x5 w3.bv
          setMessageInfo (specPtr ct) ⟨4, 0, 0, 0⟩
          asUser (specPtr ct) do
            let ip ← getRegister nextInstructionRegister
            setRegister faultRegister ip
          tail) σ3 = tail σ10) →
        σ10.kheap (specPtr ct) = some (.tcb x10) →
        x10.tcbState = x3.tcbState →
        L.ksb s10 = L.ksb s3 → L.cpu s10 = L.cpu s3 →
        (∀ q, Aligned q → (∀ r : Register, Endp.regA ct (regIdxA r) ≠ q) → L.mem s10 q = L.mem s3 q) →
        (∀ q, inUserFrame q σ3 → inUserFrame q σ10) →
        k s10 ⦃ P ⦄) :
    (do
      let s4 ← obj.Tcb.set_reg st ct s3 layout.reg.BADGE 0#u64
      let i ← msg.msg_register 0#u64
      let s5 ← obj.Tcb.set_reg st ct s4 i stop
      let i1 ← msg.msg_register 1#u64
      let s6 ← obj.Tcb.set_reg st ct s5 i1 w1
      let i2 ← msg.msg_register 2#u64
      let s7 ← obj.Tcb.set_reg st ct s6 i2 w2
      let i3 ← msg.msg_register 3#u64
      let s8 ← obj.Tcb.set_reg st ct s7 i3 w3
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 4#u64
      let s9 ← msg.set_msg_info st s8 ct mi
      let ip ← obj.Tcb.reg st ct s9 layout.reg.NEXT_IP
      let s10 ← obj.Tcb.set_reg st ct s9 layout.reg.FAULT_IP ip
      k s10) ⦃ P ⦄ := by
  have hta_ct := hU.tcb_al ct hct
  have hreg_al : ∀ r : Register, Aligned (Endp.regA ct (regIdxA r)) := fun r => by
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r
    have hlt := regIdxA_lt r
    rw [hreg_eq]; exact aligned_wa (by unfold Aligned; have := hta_ct.align; omega) _ (by omega)
  have hreg_wr : ∀ {s0 : S} {σ0 : State Unit} {x0 : Tcb}
      (X0 : VcpuXferStateA (L := L) AR Z OS Ub m a1 s0 σ0)
      (hksb0 : L.ksb s0 = L.ksb s3) (hcpu0 : L.cpu s0 = L.cpu s3)
      (hk0 : σ0.kheap (specPtr ct) = some (.tcb x0))
      (r : Register) (ri : U64) (hri : ri = regIdxA r) (w : U64),
      ∃ s' σ' x',
        obj.Tcb.set_reg st ct s0 ri w = ok s' ∧
        asUser (Z := Unit) (specPtr ct) (setRegister r w.bv) σ0 = ({((), σ')}, False) ∧
        σ'.kheap (specPtr ct) = some (.tcb x') ∧
        x'.tcbState = x0.tcbState ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a1 s' σ' ∧
        L.ksb s' = L.ksb s3 ∧ L.cpu s' = L.cpu s3 ∧
        (∀ q, Aligned q → (∀ r' : Register, Endp.regA ct (regIdxA r') ≠ q) → L.mem s' q = L.mem s0 q) ∧
        (∀ q, inUserFrame q σ0 → inUserFrame q σ') := by
    intro s0 σ0 x0 X0 hksb0 hcpu0 hk0 r ri hri w
    let uc' : UserContext := { x0.tcbArch.tcbContext with userRegs := Function.update x0.tcbArch.tcbContext.userRegs r w.bv }
    refine ⟨L.wr s0 (Endp.regA ct (regIdxA r)) w, ctxUpdA σ0 (specPtr ct) x0 uc',
      { x0 with tcbArch := archTcbContextSet uc' x0.tcbArch },
      by rw [hri]; unfold obj.Tcb.set_reg Endp.regA; rw [lift_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.write_eq],
      asUser_setReg_oneA hk0 r w.bv,
      by unfold ctxUpdA setObjA archTcbContextSet; simp [Function.update],
      rfl,
      X0.tcb_reg_wr hU hCs (by rw [hcpu0]; exact hcpu3)
        (fun q hq => hfa3 q (footA_of_ksb_cpuA hksb0 hcpu0 hq))
        hsub (fun c hc => X0.j.1.idleT c hc) (by rw [hksb0]; exact hksTcb3) hSlotTcb hct hk0 r w,
      by rw [L.ksb_wr, hksb0], by rw [L.cpu_wr, hcpu0],
      fun q hq hne => mem_wr_neA (hreg_al r) hq (hne r),
      fun q hq => inUserFrame_updKScA hk0 (fun _ h => by cases h) hq⟩
  obtain ⟨hmr0, hmr1, hmr2, hmr3⟩ := msg_reg_0_3_eqA
  obtain ⟨hmi_ok, hmi_bv⟩ := msginfo_4_eqA
  obtain ⟨s4, σ4, x4, hs4_ok, hsp4, hkc4, hx4_st, X4, hksb4, hcpu4, hmem4, huf4⟩ :=
    hreg_wr X3 rfl rfl hkc3 .x0 layout.reg.BADGE (by simp [layout.reg.BADGE, layout.reg.X0, regIdxA]) 0#u64
  obtain ⟨s5, σ5, x5, hs5_ok, hsp5, hkc5, hx5_st, X5, hksb5, hcpu5, hmem5, huf5⟩ :=
    hreg_wr X4 hksb4 hcpu4 hkc4 .x2 layout.reg.X2 (by simp [layout.reg.X2, regIdxA]) stop
  obtain ⟨s6, σ6, x6, hs6_ok, hsp6, hkc6, hx6_st, X6, hksb6, hcpu6, hmem6, huf6⟩ :=
    hreg_wr X5 hksb5 hcpu5 hkc5 .x3 layout.reg.X3 (by simp [layout.reg.X3, regIdxA]) w1
  obtain ⟨s7, σ7, x7, hs7_ok, hsp7, hkc7, hx7_st, X7, hksb7, hcpu7, hmem7, huf7⟩ :=
    hreg_wr X6 hksb6 hcpu6 hkc6 .x4 layout.reg.X4 (by simp [layout.reg.X4, regIdxA]) w2
  obtain ⟨s8, σ8, x8, hs8_ok, hsp8, hkc8, hx8_st, X8, hksb8, hcpu8, hmem8, huf8⟩ :=
    hreg_wr X7 hksb7 hcpu7 hkc7 .x5 layout.reg.X5 (by simp [layout.reg.X5, regIdxA]) w3
  obtain ⟨s9, σ9, x9, hs9_ok, hsp9, hkc9, hx9_st, X9, hksb9, hcpu9, hmem9, huf9⟩ :=
    hreg_wr X8 hksb8 hcpu8 hkc8 .x1 layout.reg.MSG_INFO (by simp [layout.reg.MSG_INFO, layout.reg.X1, regIdxA]) 4#u64
  have hmi_new : msginfo.MessageInfo.new 0#u64 0#u64 0#u64 4#u64 = ok ⟨0#u64, 0#u64, 0#u64, 4#u64⟩ := by
    unfold msginfo.MessageInfo.new; rfl
  have hmi_word : msginfo.MessageInfo.to_word ⟨0#u64, 0#u64, 0#u64, 4#u64⟩ = ok 4#u64 := by
    rw [hmi_new, bind_ok] at hmi_ok; exact hmi_ok
  have hip_ok : obj.Tcb.reg st ct s9 layout.reg.NEXT_IP = ok (L.mem s9 (Endp.regA ct (regIdxA .nextIP))) := by
    rw [← regIdxA_nextIP]
    unfold obj.Tcb.reg Endp.regA; rw [lift_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq]
  let ip := L.mem s9 (Endp.regA ct (regIdxA .nextIP))
  obtain ⟨s10, σ10, x10, hs10_ok, hsp10, hkc10, hx10_st, X10, hksb10, hcpu10, hmem10, huf10⟩ :=
    hreg_wr X9 hksb9 hcpu9 hkc9 .faultIP layout.reg.FAULT_IP (by simp [layout.reg.FAULT_IP, regIdxA]) ip
  rw [hs4_ok, bind_ok, hmr0, bind_ok, hs5_ok, bind_ok, hmr1, bind_ok, hs6_ok, bind_ok,
      hmr2, bind_ok, hs7_ok, bind_ok, hmr3, bind_ok, hs8_ok, bind_ok, hmi_new, bind_ok]
  unfold msg.set_msg_info
  rw [hmi_word, bind_ok, hs9_ok, bind_ok, hip_ok, bind_ok, hs10_ok, bind_ok]
  refine hk_cont s10 σ10 x10 X10 ?_ hkc10
    (hx10_st.trans (hx9_st.trans (hx8_st.trans (hx7_st.trans (hx6_st.trans (hx5_st.trans hx4_st))))))
    hksb10 hcpu10 (fun q hq hne => by
      rw [hmem10 q hq hne, hmem9 q hq hne, hmem8 q hq hne, hmem7 q hq hne,
          hmem6 q hq hne, hmem5 q hq hne, hmem4 q hq hne])
    (fun q hq => huf10 q (huf9 q (huf8 q (huf7 q (huf6 q (huf5 q (huf4 q hq)))))))
  intro tail
  have hbadge_eq : badge_register = .x0 := rfl
  have hsp4' : asUser (Z := Unit) (specPtr ct) (setRegister .x0 0) σ3 = ({((), σ4)}, False) := hsp4
  rw [hbadge_eq, nd_bind_oneSc hsp4']
  -- Chain `hsp5..hsp8` via `asUser_seqA`
  have hsp78 : asUser (Z := Unit) (specPtr ct) (do setRegister .x4 w2.bv; setRegister .x5 w3.bv) σ6 = ({((), σ8)}, False) :=
    asUser_seqA hkc6 rfl rfl hsp7 hsp8
  have hsp68 : asUser (Z := Unit) (specPtr ct) (do setRegister .x3 w1.bv; setRegister .x4 w2.bv; setRegister .x5 w3.bv) σ5 = ({((), σ8)}, False) :=
    asUser_seqA hkc5 rfl (by rw [nd_bind_oneSc (m := setRegister .x4 w2.bv) rfl]; rfl) hsp6 hsp78
  have hsp58 : asUser (Z := Unit) (specPtr ct) (do setRegister .x2 stopSpec.word; setRegister .x3 w1.bv; setRegister .x4 w2.bv; setRegister .x5 w3.bv) σ4 = ({((), σ8)}, False) := by
    rw [← hstop]
    exact asUser_seqA hkc4 rfl (by rw [nd_bind_oneSc (m := setRegister .x3 w1.bv) rfl, nd_bind_oneSc (m := setRegister .x4 w2.bv) rfl]; rfl) hsp5 hsp68
  rw [nd_bind_oneSc hsp58]
  have hsmi : setMessageInfo (Z := Unit) (specPtr ct) ⟨4, 0, 0, 0⟩ σ8 = ({((), σ9)}, False) := by
    unfold setMessageInfo
    have hmi_reg : msg_info_register = .x1 := rfl
    rw [hmi_reg, ← hmi_bv]; exact hsp9
  rw [nd_bind_oneSc hsmi]
  have hget_ip : ip.bv = x9.tcbArch.tcbContext.userRegs .nextIP := X9.regs ct hct x9 hkc9 .nextIP
  have hnr : nextInstructionRegister = .nextIP := rfl
  have hfr : faultRegister = .faultIP := rfl
  rw [hnr, hfr]
  have hf_eq : (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) (archTcbContextGet x9.tcbArch) =
      setRegister .faultIP ip.bv (archTcbContextGet x9.tcbArch) := by
    rw [nd_bind_oneSc (m := getRegister .nextIP) rfl]; dsimp only [archTcbContextGet]; rw [← hget_ip]
  have hfault_eq : asUser (Z := Unit) (specPtr ct) (do let ip0 ← getRegister .nextIP; setRegister .faultIP ip0) σ9 =
      asUser (Z := Unit) (specPtr ct) (setRegister .faultIP ip.bv) σ9 := by
    unfold asUser
    have hg : NonDet.getsThe (getTcb (Z := Unit) (specPtr ct)) σ9 = ({(x9, σ9)}, False) := by
      simp [NonDet.getsThe, getTcb, readObject, hkc9, NonDet.assertOpt]; rfl
    rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x9.tcbArch) : SMonad Unit UserContext) σ9 = _ from rfl),
        hf_eq]
    rw [nd_bind_oneSc hg, nd_bind_oneSc (show (pure (archTcbContextGet x9.tcbArch) : SMonad Unit UserContext) σ9 = _ from rfl)]
  rw [nd_bind_oneSc (hfault_eq.trans hsp10)]

set_option maxHeartbeats 600000 in
/-- **`vcpu.complete_run` refines `fl4CompleteRun`** (reusing W3's `read_state_to_frame_refinesA`,
`VcpuXferStateA.clear_run_link`, 7× `VcpuXferStateA.tcb_reg_wr`, `set_state_running_from_vm`,
and `VcpuVmRootA` updating `Z.hw` when `ct = cur_thread`). -/
theorem complete_run_refinesA {AR : A → HwRootA → Prop} {Z : XSetsA}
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
    (hRunSched : L.mem s (runVcpuA ct) ≠ 0#u64 →
      L.mem s (scA ct) ≠ 0#u64 ∧ L.rmax s (L.mem s (scA ct)) ≠ 0#u64 ∧
      (L.mem s (inqA ct) &&& sched.Q_RELEASE) = 0#u64 ∧
      specPtr ct ∉ σ.releaseQueue ∧
      Aligned (maxA (L.mem s (scA ct))) ∧ stA ct ≠ maxA (L.mem s (scA ct)))
    (hNotRel : specPtr ct ∉ σ.releaseQueue)
    (hSlotSt : ∀ y, SlotWA Z.th y → stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hOS_st : ∀ y ∈ OS, stA ct ≠ y ∧ stA ct ≠ wa y 8#u64 ∧ stA ct ≠ wa y 16#u64 ∧ stA ct ≠ wa y 24#u64)
    (hKs_st : ∀ o : U64, o.val < ksSizeA → stA ct ≠ wa (L.ksb s) o)
    (hSc_st : ∀ c ∈ Z.C, stA ct ≠ wa c 24#u64 ∧ stA ct ≠ wa c 72#u64)
    (hVs_st : ¬ VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) (stA ct))
    (hExt_st : ¬ ExtFootE Z.X Z.Y Z.T2 (stA ct))
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (w1 w2 w3 : U64) :
    vcpu.complete_run st ar s a ct stop w1 w2 w3 ⦃ res =>
      ∃ hw' σ',
        fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ')}, False) ∧
        VcpuXferStateA (L := L) AR { Z with hw := hw' } OS Ub m res.2 res.1 σ' ∧
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        L.mem res.1 (runVcpuA ct) = 0#u64 ∧
        (L.mem s (runVcpuA ct) ≠ 0#u64 → L.mem res.1 (wa (L.mem s (runVcpuA ct)) 24#u64) = 0#u64) ∧
        (∀ v ∈ Z.V, L.mem res.1 v = L.mem s v) ∧
        (∀ t ∈ Z.T, L.mem res.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        VcpuRunPresA L Z OS s res.1 σ σ' ⦄ := by
  unfold vcpu.complete_run
  have hrv_const : layout.tcb.RUN_VCPU = ok 3672#u64 := layout_tcb_run_vcpu_eqA
  have hrun_eq : wa ct 3672#u64 = runVcpuA ct := by unfold runVcpuA; rfl
  rw [hrv_const, bind_ok, lift_ok, bind_ok, hrun_eq, L.read_eq, bind_ok]
  obtain ⟨xct, hkc, -, hrv_spec⟩ := X.vcpu.core.tcb ct hct
  by_cases hvc0 : L.mem s (runVcpuA ct) = 0#u64
  · rw [if_pos hvc0, WP.spec_ok]
    have hsp : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ)}, False) := by
      unfold fl4CompleteRun
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hrv_spec, hvc0]; rfl
    exact ⟨Z.hw, σ, hsp, X, rfl, rfl, hvc0, fun h => absurd hvc0 h, fun _ _ => rfl, fun _ _ => rfl, VcpuRunPresA.refl L Z OS s σ⟩
  · rw [if_neg hvc0]
    set vc := L.mem s (runVcpuA ct)
    obtain ⟨hvcV, hlink⟩ := X.vcpu.run_c2v ct hct vc rfl hvc0
    obtain ⟨v, hkv, -, -⟩ := X.vcpu.core.obj vc hvcV
    have hoff_const : vcpu.RUN_OFFSET = 32#u64 := by unfold vcpu.RUN_OFFSET; rfl
    have hmask_const : vcpu.RUN_OUT_MASK = 40#u64 := by unfold vcpu.RUN_OUT_MASK; rfl
    rw [hoff_const, lift_ok, bind_ok, L.read_eq, bind_ok,
        hmask_const, lift_ok, bind_ok, L.read_eq, bind_ok]
    set offset := L.mem s (wa vc 32#u64)
    set out_mask := L.mem s (wa vc 40#u64)
    have hoff_bv : offset.bv = v.vcpuExt.runOffset := X.vcpu.runOff vc hvcV v hkv
    have hmask_bv : out_mask.bv = v.vcpuExt.runOutMask := (X.vcpu.runOut vc hvcV v hkv).1
    refine WP.spec_bind (hAK.vcpu_flush_state a Z.hw vc out_mask X.j.1.ar) ?_
    intro a1 hAR1
    have X_a1 : VcpuXferStateA (L := L) AR Z OS Ub m a1 s σ :=
      ⟨⟨{ X.j.1 with ar := hAR1 }, X.j.2⟩, X.tr, X.car, X.vcpu, X.fmem, X.regs⟩
    -- Step 1: optional `read_state_to_frame` when `out_mask ≠ 0`
    refine WP.spec_bind (Pₘ := fun s1 =>
      ∃ σ1,
        (NonDet.when (v.vcpuExt.runOutMask ≠ 0) do
          let buf ← getCap (specPtr ct, tcbCnodeIndex 2)
          match frameRightsDev buf, stateWindow buf v.vcpuExt.runOffset with
          | some (R, false), some (some frame) =>
            NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame (specPtr vc) frame v.vcpuExt.runOutMask
          | _, _ => pure ()) σ = ({((), σ1)}, False) ∧
        VcpuXferStateA (L := L) AR Z OS Ub m a1 s1 σ1 ∧
        L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
        L.mem s1 (wa vc 24#u64) = ct ∧ L.mem s1 (runVcpuA ct) = vc ∧
        L.mem s1 (scA ct) = L.mem s (scA ct) ∧ L.rmax s1 (L.mem s1 (scA ct)) = L.rmax s (L.mem s (scA ct)) ∧
        L.mem s1 (inqA ct) = L.mem s (inqA ct) ∧
        σ1.kheap = σ.kheap ∧
        (∀ q, Aligned q → q ∉ Ub → L.mem s1 q = L.mem s q)) ?_ ?_
    · by_cases hm0 : (out_mask != 0#u64) = true
      · have hmb : v.vcpuExt.runOutMask ≠ 0 := by
          rw [← hmask_bv]; intro e
          have : out_mask = 0#u64 := u64_eq_of_bv_eq e; rw [this] at hm0; exact absurd hm0 (by decide)
        rw [if_pos hm0]
        have hsbuf : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
          simp [obj.Tcb.slot, lift, sbWordA, layout.tcb.SLOT_BUFFER, layout.cte.SIZE]
        have hcap_ok : obj.Slot.cap st (sbWordA ct) s = ok (capAtA (L.mem s) (sbWordA ct)) := by
          rw [Fl4ProofsA64.P1.W7.R.ST.capA_eq, ← capAtA_eq]
        rw [hsbuf, bind_ok, hcap_ok, bind_ok]
        have hth_ct : Z.th ct = some .tcb := (X.j.1.thT ct).2 hct
        have his_buf : IsSlotA Z.th (sbWordA ct) :=
          ⟨ct, Or.inr ⟨hth_ct, 2, by decide, (bufSlot_eqA ct).symm⟩⟩
        have hos_buf : sbWordA ct ∈ OS := hsub _ his_buf
        obtain ⟨xct', hkc', hslots⟩ := X.j.1.st.tcb ct hth_ct
        rw [hkc] at hkc'; cases hkc'
        have hmap2 : tcbCnodeMap xct (tcbCnodeIndex 2) = some xct.tcbIpcframe := by
          unfold tcbCnodeMap tcbCnodeIndex
          simp only [Function.update]
          rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos trivial]
        have hcapRel : CapRelA (capAtA (L.mem s) (sbWordA ct)) xct.tcbIpcframe := by
          obtain ⟨ac, hac, hrel⟩ := hslots 2 (by decide)
          rw [bufSlot_eqA ct] at hrel
          change tcbCnodeMap xct (tcbCnodeIndex 2) = some ac at hac
          rw [hmap2] at hac; cases hac; exact hrel
        have hgetCap : getCap (Z := Unit) (specPtr ct, tcbCnodeIndex 2) σ = ({(xct.tcbIpcframe, σ)}, False) := by
          unfold getCap; dsimp only
          have hobj : getObject (Z := Unit) (specPtr ct) σ = ({(.tcb xct, σ)}, False) := by
            unfold getObject NonDet.getsThe readObject
            simp [NonDet.gets, hkc, NonDet.assertOpt]; rfl
          rw [nd_bind_oneSc hobj]; dsimp only
          rw [nd_bind_oneSc (m := pure (tcbCnodeMap xct)) rfl, hmap2]; rfl
        have hnoop : ∀ (hsp : (match frameRightsDev xct.tcbIpcframe, stateWindow xct.tcbIpcframe v.vcpuExt.runOffset with
            | some (R, false), some (some frame) =>
              NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame (specPtr vc) frame v.vcpuExt.runOutMask
            | _, _ => pure ()) σ = ({((), σ)}, False)),
            (ok s : Result S) ⦃ s1 =>
              ∃ σ1,
                (NonDet.when (v.vcpuExt.runOutMask ≠ 0) do
                  let buf ← getCap (specPtr ct, tcbCnodeIndex 2)
                  match frameRightsDev buf, stateWindow buf v.vcpuExt.runOffset with
                  | some (R, false), some (some frame) =>
                    NonDet.when (R = vmReadWrite) <| fl4ReadStateToFrame (specPtr vc) frame v.vcpuExt.runOutMask
                  | _, _ => pure ()) σ = ({((), σ1)}, False) ∧
                VcpuXferStateA (L := L) AR Z OS Ub m a1 s1 σ1 ∧
                L.ksb s1 = L.ksb s ∧ L.cpu s1 = L.cpu s ∧
                L.mem s1 (wa vc 24#u64) = ct ∧ L.mem s1 (runVcpuA ct) = vc ∧
                L.mem s1 (scA ct) = L.mem s (scA ct) ∧ L.rmax s1 (L.mem s1 (scA ct)) = L.rmax s (L.mem s (scA ct)) ∧
                L.mem s1 (inqA ct) = L.mem s (inqA ct) ∧
                σ1.kheap = σ.kheap ∧
                (∀ q, Aligned q → q ∉ Ub → L.mem s1 q = L.mem s q) ⦄ := by
          intro hsp; rw [WP.spec_ok]
          refine ⟨σ, ?_, X_a1, rfl, rfl, hlink, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
          unfold NonDet.when; rw [if_pos hmb, nd_bind_oneSc hgetCap]; exact hsp
        rcases hcapRel with ⟨hwf, habs⟩
        cases hc_eq : capAtA (L.mem s) (sbWordA ct) with
        | Frame ptr size rights is_device mp is_s2 asid va =>
          have hs2f : is_s2 = false := by
            cases is_s2 with
            | false => rfl
            | true => exfalso; exact hBufNotS2 ptr size rights is_device mp asid va hc_eq
          subst hs2f
          rw [hc_eq] at habs hwf
          have hbuf_eq : xct.tcbIpcframe = .archObjectCap (.frameCap (specPtr ptr) (vmRightsOfA rights)
              (frameSizeOfA size) is_device (mapDataA mp asid va)) := by
            rw [← habs]; rfl
          have hfrd : frameRightsDev xct.tcbIpcframe = some (vmRightsOfA rights, is_device) := by
            rw [hbuf_eq]; rfl
          have hbits_ok : capability.FrameSize.bits size = ok ⟨BitVec.ofNat 64 (frameBitsA size)⟩ := by
            cases size <;> rfl
          have hbits_eq : frameBitsA size = pageBitsForSize (frameSizeOfA size) := by
            cases size <;> rfl
          have hbits_lt64 : frameBitsA size < 64 := by cases size <;> decide
          have hbits_and : (⟨BitVec.ofNat 64 (frameBitsA size)⟩ &&& 63#u64 : U64) =
              ⟨BitVec.ofNat 64 (frameBitsA size)⟩ := by cases size <;> exact u64_eq_of_bv_eq (by decide)
          have hbits_val : (⟨BitVec.ofNat 64 (frameBitsA size)⟩ : U64).val = frameBitsA size := by
            cases size <;> rfl
          dsimp only
          rw [hbits_ok, bind_ok, lift_ok, bind_ok, hbits_and,
              u64_shl_u64_ok (by rw [hbits_val]; exact hbits_lt64), hbits_val, bind_ok]
          set sz1 : U64 := ⟨(1#u64 : U64).bv <<< frameBitsA size⟩
          have hsz1_bv : sz1.bv = (1 : Word) <<< pageBitsForSize (frameSizeOfA size) := by
            rw [← hbits_eq]; rfl
          have hsz1_val : sz1.val = 2 ^ frameBitsA size := by cases size <;> rfl
          have hwf_r : 1 ≤ rights.val ∧ rights.val ≤ 3 := ⟨hwf.1, hwf.2.1⟩
          have hrw_iff : rights = capability.VM_READ_WRITE ↔ vmRightsOfA rights = vmReadWrite := by
            have h3 : capability.VM_READ_WRITE.val = 3 := by unfold capability.VM_READ_WRITE; rfl
            unfold vmRightsOfA
            constructor
            · intro e; rw [e, h3]; rfl
            · intro e
              by_cases hr3 : rights.val = 3
              · exact UScalar.eq_of_val_eq (by omega)
              · by_cases hr2 : rights.val = 2
                · rw [if_neg hr3, if_pos hr2] at e; exfalso
                  have hm := (Set.ext_iff.1 e .allowWrite).2 (by simp [vmReadWrite])
                  simp [vmReadOnly] at hm
                · rw [if_neg hr3, if_neg hr2] at e; exfalso
                  have hm := (Set.ext_iff.1 e .allowRead).2 (by simp [vmReadWrite])
                  simp [vmKernelOnly] at hm
          by_cases hdev : is_device = true
          · rw [if_pos hdev]
            exact hnoop (by rw [hfrd, hdev]; rfl)
          · have hdevf : is_device = false := by cases is_device <;> simp_all
            rw [if_neg hdev]
            by_cases hrw : rights = capability.VM_READ_WRITE
            · rw [if_pos hrw, lift_ok, bind_ok]
              by_cases hal64 : (offset &&& 63#u64) = 0#u64
              · rw [if_pos hal64]
                have hal64' : offset.bv &&& 63 = 0 := congrArg UScalar.bv hal64
                by_cases hlt_sz : offset < sz1
                · rw [if_pos hlt_sz]
                  have hlt_sz_val : offset.val < sz1.val := hlt_sz
                  rw [u64_sub_ok (by omega), bind_ok]
                  have hsub_val : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val = sz1.val - offset.val := by
                    have hsz_lt : sz1.val < 2 ^ 64 := by rw [hsz1_val]; cases size <;> decide
                    change (BitVec.ofNat 64 _).toNat = _
                    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                  have hsub_bv : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).bv = sz1.bv - offset.bv := by
                    apply BitVec.eq_of_toNat_eq
                    change (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val = (sz1.bv - offset.bv).toNat
                    rw [hsub_val, BitVec.toNat_sub_of_le (by exact le_of_lt hlt_sz_val)]; rfl
                  have hsm_sz : fl4_abi.consts.vcpu_state_mask.SIZE.val = 1024 := by
                    unfold fl4_abi.consts.vcpu_state_mask.SIZE; rfl
                  have hsmSize_nat : smSize.toNat = 1024 := rfl
                  by_cases hge1024 : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64) ≥ fl4_abi.consts.vcpu_state_mask.SIZE
                  · rw [if_pos hge1024, lift_ok, bind_ok]
                    have hge1024_val : 1024 ≤ sz1.val - offset.val := by
                      have : fl4_abi.consts.vcpu_state_mask.SIZE.val ≤ (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val := hge1024
                      omega
                    obtain ⟨hptr_al, hptr_fit, hptr_ub⟩ := X.fmem.frames (sbWordA ct) hos_buf ptr size rights mp false asid va (by rwa [hdevf] at hc_eq)
                    have hoff_mod8 : offset.val % 8 = 0 := by
                      have h64 : offset.val % 64 = 0 := by
                        have := congrArg BitVec.toNat hal64'
                        simpa [BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 6] using this
                      omega
                    set frame : U64 := wa ptr offset
                    have hframe_val : frame.val = ptr.val + offset.val := by
                      rw [wa_valP, Nat.mod_eq_of_lt (by omega)]
                    have hWin : FrameWinA Ub frame := by
                      refine ⟨by omega, fun k hk => ?_⟩
                      have hwa_eq : wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ = wa ptr ⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ := by
                        apply UScalar.eq_of_val_eq
                        rw [wa_valP, hframe_val, wa_valP]
                        have h1 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
                          change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                        have h2 : (⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ : U64).val = offset.val + 8 * k := by
                          change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                        rw [h1, h2]; congr 1; omega
                      rw [hwa_eq]
                      have hok_val : (⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ : U64).val = offset.val + 8 * k := by
                        change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                      exact hptr_ub _ (by omega) (by omega)
                    have hsp_frame : specPtr frame = specPtr ptr + offset.bv := by
                      have hwa_bv : frame.bv = ptr.bv + offset.bv := by
                        apply BitVec.eq_of_toNat_eq
                        change frame.val = (ptr.bv + offset.bv).toNat
                        rw [hframe_val, BitVec.toNat_add]; exact (Nat.mod_eq_of_lt (by omega)).symm
                      unfold specPtr; rw [hwa_bv, BitVec.add_assoc, BitVec.add_comm offset.bv pptrShiftA, ← BitVec.add_assoc]
                    have huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ := fun k hk => by
                      have hq := hUbUser _ (hWin.2 k hk)
                      rwa [specPtr_wa_wordA (by have := hWin.1; omega)] at hq
                    refine WP.spec_mono (WP.spec_and (read_state_to_frame_refinesA X_a1 hP hU hCs hcpu hfa hsub hIdleT hvcV hWin huf (mask := out_mask))
                        (read_state_to_frame_keeps_offUbA hP hWin X_a1.fmem.aligned)) ?_
                    rintro s1 ⟨⟨σ1, hsp1, X1, hkh1, hksb1, hcpu1, _, _⟩, hmem_off⟩
                    refine ⟨σ1, ?_, X1, hksb1, hcpu1, ?_, ?_, ?_, ?_, ?_, hkh1, hmem_off⟩
                    · unfold NonDet.when; rw [if_pos hmb, nd_bind_oneSc hgetCap, hfrd, hdevf, hbuf_eq]
                      unfold stateWindow; dsimp only
                      rw [← hoff_bv, ← hsz1_bv]
                      have hsw_ok : ¬ (offset.bv &&& 63 ≠ 0 ∨ offset.bv ≥ sz1.bv ∨ sz1.bv - offset.bv < smSize) := by
                        rintro (h | h | h)
                        · exact h hal64'
                        · have : sz1.val ≤ offset.val := h; omega
                        · rw [← hsub_bv] at h; have : (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val < smSize.toNat := h; omega
                      rw [if_neg hsw_ok]; dsimp only
                      rw [if_pos (hrw_iff.1 hrw), ← hsp_frame, ← hmask_bv]; exact hsp1
                    · exact hmem_off (wa vc 24#u64) (X.vcpu.place.vcPage_al (vcpuHdr_in_vcPage hvcV (o := 24#u64) (by decide) (by decide)))
                        (fun hub => vc_disj_ubA X.vcpu.place (vcpuHdr_in_vcPage hvcV (o := 24#u64) (by decide) (by decide)) hub rfl) ▸ hlink
                    · exact hmem_off (runVcpuA ct) (by unfold runVcpuA; exact aligned_wa (X.vcpu.place.al_t ct hct) 3672#u64 (by decide))
                        (fun hub => X.fmem.disj_tcb _ hub ct hct 3672#u64 (by decide) (by unfold runVcpuA; rfl))
                    · exact hmem_off (scA ct) (by unfold scA; exact aligned_wa (X.vcpu.place.al_t ct hct) 3464#u64 (by decide))
                        (fun hub => X.fmem.disj_tcb _ hub ct hct 3464#u64 (by decide) (by unfold scA; rfl))
                    · have hsc_eq : L.mem s1 (scA ct) = L.mem s (scA ct) :=
                        hmem_off (scA ct) (by unfold scA; exact aligned_wa (X.vcpu.place.al_t ct hct) 3464#u64 (by decide))
                          (fun hub => X.fmem.disj_tcb _ hub ct hct 3464#u64 (by decide) (by unfold scA; rfl))
                      rw [hsc_eq]
                      obtain ⟨hsc0, -, -, -, hma0, -⟩ := hRunSched hvc0
                      have hscC : L.mem s (scA ct) ∈ Z.C := X.j.1.rest.scMem ct hct hsc0
                      exact hmem_off (maxA (L.mem s (scA ct))) hma0
                        (fun hub => X.fmem.disj_sc _ hub _ hscC 72#u64 (by decide) (maxA_eqA _))
                    · exact hmem_off (inqA ct) (by unfold inqA; exact aligned_wa (X.vcpu.place.al_t ct hct) 3592#u64 (by decide))
                        (fun hub => X.fmem.disj_tcb _ hub ct hct 3592#u64 (by decide) (by unfold inqA; rfl))
                  · rw [if_neg hge1024]
                    exact hnoop (by
                      rw [hfrd, hdevf, hbuf_eq]; unfold stateWindow; dsimp only
                      rw [← hoff_bv, ← hsz1_bv, if_pos (Or.inr (Or.inr (by
                        rw [← hsub_bv]; change (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val < smSize.toNat
                        have : ¬ fl4_abi.consts.vcpu_state_mask.SIZE.val ≤ (⟨BitVec.ofNat 64 (sz1.val - offset.val)⟩ : U64).val := hge1024
                        omega)))]; rfl)
                · rw [if_neg hlt_sz]
                  exact hnoop (by
                    rw [hfrd, hdevf, hbuf_eq]; unfold stateWindow; dsimp only
                    rw [← hoff_bv, ← hsz1_bv, if_pos (Or.inr (Or.inl (by
                      change sz1.val ≤ offset.val; have : ¬ offset.val < sz1.val := hlt_sz; omega)))]; rfl)
              · rw [if_neg hal64]
                exact hnoop (by
                  rw [hfrd, hdevf, hbuf_eq]; unfold stateWindow; dsimp only
                  rw [← hoff_bv, ← hsz1_bv, if_pos (Or.inl (fun e => hal64 (u64_eq_of_bv_eq (a := offset &&& 63#u64) (b := 0#u64) e)))]; rfl)
            · rw [if_neg hrw]
              exact hnoop (by
                rw [hfrd, hdevf, hbuf_eq]; unfold stateWindow; dsimp only
                split_ifs
                · rfl
                · dsimp only; unfold NonDet.when; rw [if_neg (fun e => hrw (hrw_iff.2 e))]; rfl)
        | PageTable p m_pt asid va =>
          rw [hc_eq] at habs
          cases m_pt
          · exact hnoop (by
              have : frameRightsDev xct.tcbIpcframe = none := by rw [← habs]; rfl
              rw [this]; rfl)
          · exact hnoop (by
              cases hbf : xct.tcbIpcframe with
              | archObjectCap ac =>
                cases ac with
                | pageTableCap _ _ _ => rfl
                | _ => rw [hbf] at habs; cases habs
              | _ => rw [hbf] at habs; cases habs)
        | _ =>
          rw [hc_eq] at habs hwf
          dsimp only
          first
          | exact False.elim hwf
          | exact hnoop (by
              have : frameRightsDev xct.tcbIpcframe = none := by rw [← habs]; rfl
              rw [this]; rfl)
      · have hmb : ¬ v.vcpuExt.runOutMask ≠ 0 := by
          rw [← hmask_bv]; intro hne; exact hm0 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg hm0, WP.spec_ok]
        refine ⟨σ, ?_, X_a1, rfl, rfl, hlink, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
        unfold NonDet.when; rw [if_neg hmb]; rfl
    -- Bind Step 1 and run Steps 2..5 (clear run link, 7 TCB reg writes, set_thread_state TS_RUNNING, optional set_vm_root)
    · rintro s1 ⟨σ1, hsp1, X1, hksb1, hcpu1, hlink1, hback1, hsc1, hrm1, hiq1, hkh1, hmem_off1⟩
      have hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu v)) := by rw [hkh1]; exact hkv
      have hkc1 : σ1.kheap (specPtr ct) = some (.tcb xct) := by rw [hkh1]; exact hkc
      have hfa1 : ∀ q, FootA (L := L) Z s1 q → Aligned q :=
        fun q hq => hfa q (footA_of_ksb_cpuA hksb1 hcpu1 hq)
      have hLD1 : TcbLinkDisjA Z (L.ksb s1) := by rw [hksb1]; exact hLD
      have hcpu1' : (L.cpu s1).val < 128 := by rw [hcpu1]; exact hcpu
      have hIdle1 : ∀ c ∈ Z.Cs, L.mem s1 (L.nodeAt s1 c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => X1.j.1.idleT c hc
      have hrc_const : vcpu.RUN_CALLER = 24#u64 := by unfold vcpu.RUN_CALLER; rfl
      rw [hrc_const, lift_ok, bind_ok, L.write_eq, bind_ok, bind_ok, L.write_eq, bind_ok]
      -- Step 2: clear run link
      set s2 := L.wr s1 (wa vc 24#u64) 0#u64
      set s3 := L.wr s2 (runVcpuA ct) 0#u64
      set σ3 := updKSc (updKSc σ1 (specPtr vc) (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } })))
        (specPtr ct) (.tcb { xct with tcbExt := { xct.tcbExt with tcbRunVcpu := none } })
      have X3 : VcpuXferStateA (L := L) AR Z OS Ub m a1 s3 σ3 :=
        X1.clear_run_link hU hLD1 hCs hcpu1' hExt hSw hfa1 hsub hIdle1 hOS_tcb hvcV hct hlink1 hback1 hkv1 hkc1
      -- Step 3: 7 TCB user-register writes (BADGE, X2..X5, MSG_INFO, FAULT_IP := NEXT_IP)
      have hksb3 : L.ksb s3 = L.ksb s := by rw [L.ksb_wr, L.ksb_wr, hksb1]
      have hcpu3 : L.cpu s3 = L.cpu s := by rw [L.cpu_wr, L.cpu_wr, hcpu1]
      have hksTcb3 : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
          ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s3) o := by rw [hksb3]; exact hksTcb
      have hfa3 : ∀ q, FootA (L := L) Z s3 q → Aligned q :=
        fun q hq => hfa q (footA_of_ksb_cpuA hksb3 hcpu3 hq)
      have hIdle3 : ∀ c ∈ Z.Cs, L.mem s3 (L.nodeAt s3 c layout.node.IDLE_THREAD) ∈ Z.T := fun c hc => X3.j.1.idleT c hc
      have hkc3 : σ3.kheap (specPtr ct) = some (.tcb { xct with tcbExt := { xct.tcbExt with tcbRunVcpu := none } }) :=
        updKSc_same _ _ _
      refine complete_run_regs_stepA X3 hU hCs (by rw [hcpu3]; exact hcpu) hfa3 hsub hIdle3 hksTcb3 hSlotTcb hct hkc3 hstop w1 w2 w3 ?_
      intro s10 σ10 x10 X10 hsp_regs hkc10 hx10_st hksb10' hcpu10' hmem10 huf10
      -- Step 4: `sched.set_thread_state ... TS_RUNNING` + optional `vspace.set_vm_root`
      have hksb10 : L.ksb s10 = L.ksb s := hksb10'.trans hksb3
      have hcpu10 : L.cpu s10 = L.cpu s := hcpu10'.trans hcpu3
      have hta_ct := hU.tcb_al ct hct
      have hreg_ne_tcb : ∀ (r : Register) (o : U64), 3328 ≤ o.val → o.val < 4096 →
          Endp.regA ct (regIdxA r) ≠ wa ct o := fun r o h1 h2 => by
        obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r
        have hlt := regIdxA_lt r
        rw [hreg_eq]; exact field_ne hta_ct hta_ct (by omega) h2 (fun _ => by omega)
      have hreg_pres_tcb : ∀ (o : U64), 3328 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
          L.mem s10 (wa ct o) = L.mem s3 (wa ct o) := fun o h1 h2 h8 =>
        hmem10 (wa ct o) (aligned_wa (by unfold Aligned; have := hta_ct.align; omega) o h8) (fun r => hreg_ne_tcb r o h1 h2)
      have hno_run10 : L.mem s10 (runVcpuA ct) = 0#u64 := by
        have hr_eq : runVcpuA ct = wa ct 3672#u64 := by unfold runVcpuA; rfl
        rw [hr_eq, hreg_pres_tcb 3672#u64 (by decide) (by decide) (by decide), ← hr_eq]
        exact L.mem_wr_same (by rw [hr_eq]; exact aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3672#u64 (by decide))
      obtain ⟨hsc0, hrm0, hiq0, hnr0, hma0, hmx0⟩ := hRunSched hvc0
      have hhal_rc : Aligned (wa vc 24#u64) := X.vcpu.place.vcPage_al (vcpuHdr_in_vcPage hvcV (o := 24#u64) (by decide) (by decide))
      have hhal_rv : Aligned (runVcpuA ct) := by
        unfold runVcpuA; exact aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3672#u64 (by decide)
      have hsc10 : L.mem s10 (scA ct) ≠ 0#u64 := by
        have hsc_eq : scA ct = wa ct 3464#u64 := by unfold scA; rfl
        rw [hsc_eq, hreg_pres_tcb 3464#u64 (by decide) (by decide) (by decide)]
        have hal_sc : Aligned (wa ct 3464#u64) := aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3464#u64 (by decide)
        rw [mem_wr_neA hhal_rv hal_sc (by unfold runVcpuA; exact field_ne hta_ct hta_ct (by decide) (by decide) (fun _ => by decide)),
            mem_wr_neA hhal_rc hal_sc (X.vcpu.place.disj_tcb vc hvcV ct hct 24#u64 3464#u64 (by decide) (by decide)),
            ← hsc_eq, hsc1]
        exact hsc0
      have hsc10_eq : L.mem s10 (scA ct) = L.mem s (scA ct) := by
        have hsc_eq : scA ct = wa ct 3464#u64 := by unfold scA; rfl
        rw [hsc_eq, hreg_pres_tcb 3464#u64 (by decide) (by decide) (by decide)]
        have hal_sc : Aligned (wa ct 3464#u64) := aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3464#u64 (by decide)
        rw [mem_wr_neA hhal_rv hal_sc (by unfold runVcpuA; exact field_ne hta_ct hta_ct (by decide) (by decide) (fun _ => by decide)),
            mem_wr_neA hhal_rc hal_sc (X.vcpu.place.disj_tcb vc hvcV ct hct 24#u64 3464#u64 (by decide) (by decide)),
            ← hsc_eq, hsc1]
      have hscC : L.mem s (scA ct) ∈ Z.C := X.j.1.rest.scMem ct hct hsc0
      have hrm10 : L.rmax s10 (L.mem s10 (scA ct)) ≠ 0#u64 := by
        rw [hsc10_eq]; unfold LawfulStore.rmax
        have hreg_ne_sc : ∀ r : Register, Endp.regA ct (regIdxA r) ≠ maxA (L.mem s (scA ct)) := fun r => by
          obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
          rw [hreg_eq, maxA_eqA]; exact hU.tcb_offSc ct hct _ (by omega) (by omega) _ hscC 72#u64 (by decide)
        rw [hmem10 (maxA (L.mem s (scA ct))) hma0 hreg_ne_sc,
            mem_wr_neA hhal_rv hma0 (by unfold runVcpuA; rw [maxA_eqA]; exact (hLD.offSc ct hct 3672#u64 (Or.inr rfl) _ hscC).2),
            mem_wr_neA hhal_rc hma0 (by rw [maxA_eqA]; exact X.vcpu.place.disj_sc vc hvcV _ hscC 24#u64 72#u64 (by decide) (by decide))]
        unfold LawfulStore.rmax at hrm1 hrm0
        rw [← hsc1, hrm1]; exact hrm0
      have hiq10 : (L.mem s10 (inqA ct) &&& sched.Q_RELEASE) = 0#u64 := by
        have hiq_eq : inqA ct = wa ct 3592#u64 := by unfold inqA; rfl
        rw [hiq_eq, hreg_pres_tcb 3592#u64 (by decide) (by decide) (by decide)]
        have hal_iq : Aligned (wa ct 3592#u64) := aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3592#u64 (by decide)
        rw [mem_wr_neA hhal_rv hal_iq (by unfold runVcpuA; exact field_ne hta_ct hta_ct (by decide) (by decide) (fun _ => by decide)),
            mem_wr_neA hhal_rc hal_iq (X.vcpu.place.disj_tcb vc hvcV ct hct 24#u64 3592#u64 (by decide) (by decide)),
            ← hiq_eq, hiq1]
        exact hiq0
      have hvm0 : x10.tcbState = .ext .runningVM := by
        rw [hx10_st]
        have hst_vm : L.mem s (stA ct) = sched.TS_RUNNING_VM := X.vcpu.run_state ct hct hvc0
        obtain ⟨xt0, hkt0, hst_rel, -⟩ := X.j.1.sch.tcb ct hct
        have hx_eq : xt0 = xct := by rw [hkc] at hkt0; cases hkt0; rfl
        rw [hx_eq, hst_vm] at hst_rel
        cases hst_x : xct.tcbState with
        | ext e => cases e <;> simp [hst_x, tsCodeA] at hst_rel ⊢
        | _ => simp [hst_x, tsCodeA] at hst_rel
      refine WP.spec_bind (X10.set_state_running_from_vm hU hCs (by rw [hcpu10]; exact hcpu)
        (fun q hq => hfa q (footA_of_ksb_cpuA hksb10 hcpu10 hq)) hsub
        (fun c hc => X10.j.1.idleT c hc) hct hkc10 hvm0 hno_run10 hsc10 hrm10 hiq10
        (by rw [hsc10_eq]; exact hma0) (by rw [hsc10_eq]; exact hmx0)
        (by rw [X10.j.1.rest.rel, hcpu10, ← X.j.1.rest.rel]; exact hnr0)
        hSlotSt hOS_st (by rw [hksb10]; exact hKs_st) hSc_st
        (by rw [hksb10]; exact hVs_st) hExt_st) ?_
      rintro s11 ⟨hs11_eq, σ11, hst11, X11, hσ11_eq⟩
      -- Build the full `fl4CompleteRun` spec equation
      have hsp_full : fl4CompleteRun (Z := Unit) (specPtr ct) stopSpec w1.bv w2.bv w3.bv σ = ({((), σ11)}, False) := by
        unfold fl4CompleteRun
        have hsome_rv : xct.tcbExt.tcbRunVcpu = some (specPtr vc) := by
          rw [hrv_spec]; unfold optRefA; rw [if_neg hvc0]
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc), hsome_rv]; dsimp only
        rw [nd_bind_oneSc (fl4VcpuFlush_noneA X.vcpu.arch (specPtr vc)),
            nd_bind_oneSc (getVcpu_eqA hkv)]
        erw [nd_bind_oneSc hsp1]
        rw [nd_bind_oneSc (fl4VcpuExtUpdate_eqA _ hkv1)]
        have hne_ct_vc : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv] at hkc; cases hkc
        have hkc1' : (updKSc σ1 (specPtr vc) (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))).kheap (specPtr ct) =
            some (.tcb xct) := by rw [updKSc_other _ hne_ct_vc]; exact hkc1
        rw [nd_bind_oneSc (setRunVcpu_eqA none hkc1'), hsp_regs]
        exact hst11
      have hksb11 : L.ksb s11 = L.ksb s := by rw [hs11_eq, L.ksb_wr, hksb10]
      have hcpu11 : L.cpu s11 = L.cpu s := by rw [hs11_eq, L.cpu_wr, hcpu10]
      have hal_st10 : Aligned (stA ct) := by
        rw [stA_eq]; exact aligned_wa (by unfold Aligned; have := hta_ct.align; omega) 3328#u64 (by decide)
      have hrv11 : L.mem s11 (runVcpuA ct) = 0#u64 := by
        rw [hs11_eq, mem_wr_neA hal_st10 hhal_rv (by rw [stA_eq]; unfold runVcpuA; exact field_ne hta_ct hta_ct (by decide) (by decide) (fun _ => by decide))]
        exact hno_run10
      have hrc11 : L.mem s11 (wa vc 24#u64) = 0#u64 := by
        rw [hs11_eq, mem_wr_neA hal_st10 hhal_rc (by rw [stA_eq]; exact (X.vcpu.place.disj_tcb vc hvcV ct hct 24#u64 3328#u64 (by decide) (by decide)).symm)]
        have hreg_ne_rc : ∀ r : Register, Endp.regA ct (regIdxA r) ≠ wa vc 24#u64 := fun r => by
          obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
          rw [hreg_eq]; exact (X.vcpu.place.disj_tcb vc hvcV ct hct 24#u64 _ (by decide) (by omega)).symm
        rw [hmem10 (wa vc 24#u64) hhal_rc hreg_ne_rc,
            mem_wr_neA hhal_rv hhal_rc (by unfold runVcpuA; exact (X.vcpu.place.disj_tcb vc hvcV ct hct 24#u64 3672#u64 (by decide) (by decide)).symm),
            L.mem_wr_same hhal_rc]
      have hmem_pres : ∀ q, Aligned q → q ∉ Ub →
          wa vc 24#u64 ≠ q → runVcpuA ct ≠ q → (∀ r : Register, Endp.regA ct (regIdxA r) ≠ q) →
          stA ct ≠ q → L.mem s11 q = L.mem s q := fun q hq hqu h1 h2 h3 h4 => by
        rw [hs11_eq, mem_wr_neA hal_st10 hq h4, hmem10 q hq h3,
            mem_wr_neA hhal_rv hq h2, mem_wr_neA hhal_rc hq h1, hmem_off1 q hq hqu]
      have hpres11 : VcpuRunPresA L Z OS s s11 σ σ11 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro y hy
          have hya := hU.al_os y hy
          have hd_vc := X.vcpu.place.disj_os _ (vcpuHdr_in_vcPage hvcV (o := 24#u64) (by decide) (by decide)) y hy
          have hd_rv := hOS_tcb ct hct 3672#u64 (Or.inr rfl) y hy
          have hd_st := hOS_st y hy
          have hreg_os : ∀ r : Register,
              Endp.regA ct (regIdxA r) ≠ y ∧ Endp.regA ct (regIdxA r) ≠ wa y 8#u64 ∧
              Endp.regA ct (regIdxA r) ≠ wa y 16#u64 ∧ Endp.regA ct (regIdxA r) ≠ wa y 24#u64 := fun r => by
            obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
            rw [hreg_eq]; exact hU.tcb_offOs ct hct _ (by omega) (by omega) y hy
          have hqu : ∀ o : U64, (o = 0#u64 ∨ o = 8#u64 ∨ o = 16#u64 ∨ o = 24#u64) → wa y o ∉ Ub := fun o ho hub => by
            have := X.fmem.disj_os _ hub y hy
            rcases ho with rfl | rfl | rfl | rfl
            · have h0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
              exact this.1 h0
            · exact this.2.1 rfl
            · exact this.2.2.1 rfl
            · exact this.2.2.2 rfl
          have hqu0 : y ∉ Ub := fun hub => (X.fmem.disj_os _ hub y hy).1 rfl
          exact ⟨hmem_pres y hya hqu0 hd_vc.1 (by unfold runVcpuA; exact hd_rv.1) (fun r => (hreg_os r).1) hd_st.1,
            hmem_pres (wa y 8#u64) (aligned_wa hya 8#u64 (by decide)) (hqu 8#u64 (Or.inr (Or.inl rfl)))
              hd_vc.2.1 (by unfold runVcpuA; exact hd_rv.2.1) (fun r => (hreg_os r).2.1) hd_st.2.1,
            hmem_pres (wa y 16#u64) (aligned_wa hya 16#u64 (by decide)) (hqu 16#u64 (Or.inr (Or.inr (Or.inl rfl))))
              hd_vc.2.2.1 (by unfold runVcpuA; exact hd_rv.2.2.1) (fun r => (hreg_os r).2.2.1) hd_st.2.2.1,
            hmem_pres (wa y 24#u64) (aligned_wa hya 24#u64 (by decide)) (hqu 24#u64 (Or.inr (Or.inr (Or.inr rfl))))
              hd_vc.2.2.2 (by unfold runVcpuA; exact hd_rv.2.2.2) (fun r => (hreg_os r).2.2.2) hd_st.2.2.2⟩
        · intro t ht
          have hta_t := hU.tcb_al t ht
          have ht_al : Aligned t := by unfold Aligned; have := hta_t.align; omega
          have ht_field : ∀ (o : U64), (o = 3592#u64 ∨ o = 3464#u64) → L.mem s11 (wa t o) = L.mem s (wa t o) := fun o ho => by
            have ho_lt : o.val < 4096 := by rcases ho with rfl | rfl <;> decide
            have ho_8 : o.val % 8 = 0 := by rcases ho with rfl | rfl <;> decide
            refine hmem_pres (wa t o) (aligned_wa ht_al o ho_8)
              (fun hub => X.fmem.disj_tcb _ hub t ht o ho_lt rfl)
              (X.vcpu.place.disj_tcb vc hvcV t ht 24#u64 o (by decide) ho_lt)
              (by unfold runVcpuA; exact field_ne hta_ct hta_t (by decide) ho_lt (fun _ e => by rcases ho with rfl | rfl <;> exact absurd e (by decide)))
              (fun r => by
                obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
                have h3592 : (3592#u64 : U64).val = 3592 := rfl
                have h3464 : (3464#u64 : U64).val = 3464 := rfl
                rw [hreg_eq]; exact field_ne hta_ct hta_t (by omega) ho_lt (fun _ e => by rcases ho with rfl | rfl <;> omega))
              (by rw [stA_eq]; exact field_ne hta_ct hta_t (by decide) ho_lt (fun _ e => by rcases ho with rfl | rfl <;> exact absurd e (by decide)))
          exact ⟨by unfold inqA; exact ht_field 3592#u64 (Or.inl rfl),
                 by unfold scA; exact ht_field 3464#u64 (Or.inr rfl)⟩
        · intro c hc
          have hma_al : Aligned (maxA c) := by
            rw [maxA_eqA]; exact hfa _ (.nslot _ (.sc2 c hc))
          refine hmem_pres (maxA c) hma_al
            (fun hub => X.fmem.disj_sc _ hub c hc 72#u64 (by decide) (maxA_eqA c))
            (by rw [maxA_eqA]; exact X.vcpu.place.disj_sc vc hvcV c hc 24#u64 72#u64 (by decide) (by decide))
            (by unfold runVcpuA; rw [maxA_eqA]; exact (hLD.offSc ct hct 3672#u64 (Or.inr rfl) c hc).2)
            (fun r => by
              obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
              rw [hreg_eq, maxA_eqA]; exact hU.tcb_offSc ct hct _ (by omega) (by omega) c hc 72#u64 (by decide))
            (by rw [maxA_eqA]; exact (hSc_st c hc).2)
        · intro c hc
          have hnd_eq : L.nodeAt s11 c layout.node.IDLE_THREAD = L.nodeAt s c layout.node.IDLE_THREAD := by
            unfold LawfulStore.nodeAt; rw [hksb11]
          rw [hnd_eq]
          have hnd_al : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
            X.vcpu.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)
          have hnd_lt : (layout.node.IDLE_THREAD : U64).val < 4288 := by unfold layout.node.IDLE_THREAD; decide
          have hc128 := hCs c hc
          have hksFit := X.j.1.ksFit
          have hnd_val : (L.nodeAt s c layout.node.IDLE_THREAD).val =
              (L.ksb s).val + 223488 + c.val * 4288 + (layout.node.IDLE_THREAD : U64).val := by
            have hk := (L.ksb s).hBounds; have hc' := c.hBounds
            simp only [ksSizeA] at hksFit
            simp [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
              U64.size_def, U64.numBits, UScalar.size] at hk hc' ⊢; omega
          let kOff : U64 := ⟨BitVec.ofNat 64 (223488 + c.val * 4288 + (layout.node.IDLE_THREAD : U64).val)⟩
          have hkOff_val : kOff.val = 223488 + c.val * 4288 + (layout.node.IDLE_THREAD : U64).val := by
            change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hks_lt : kOff.val < ksSizeA := by rw [hkOff_val]; unfold ksSizeA; omega
          have hnd_wa : L.nodeAt s c layout.node.IDLE_THREAD = wa (L.ksb s) kOff := by
            apply UScalar.eq_of_val_eq; rw [hnd_val, wa_valP, hkOff_val]
            simp only [ksSizeA] at hksFit; rw [Nat.mod_eq_of_lt (by omega)]; omega
          refine hmem_pres (L.nodeAt s c layout.node.IDLE_THREAD) hnd_al
            (fun hub => X.fmem.disj_ks _ hub ⟨by rw [hnd_val]; omega, by rw [hnd_val]; unfold ksSizeA; omega⟩)
            (X.vcpu.place.disj_node hksFit (vcpuHdr_in_vcPage hvcV (o := 24#u64) (by decide) (by decide)) hc128 hnd_lt)
            (by unfold runVcpuA; rw [hnd_wa]; exact hLD.offKs ct hct 3672#u64 (Or.inr rfl) kOff hks_lt)
            (fun r => by
              obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
              rw [hreg_eq, hnd_wa]; exact hksTcb ct hct _ (by omega) (by omega) kOff hks_lt)
            (by rw [hnd_wa]; exact hKs_st kOff hks_lt)
        · intro q hq
          rw [hσ11_eq]
          have hq1 : inUserFrame q σ1 := by unfold inUserFrame at hq ⊢; rwa [hkh1]
          have hq2 : inUserFrame q (updKSc σ1 (specPtr vc) (.archObj (.vcpu { v with vcpuExt := { v.vcpuExt with runCaller := none } }))) :=
            inUserFrame_updKScA hkv1 (fun _ h => by cases h) hq1
          have hne_ct_vc' : specPtr ct ≠ specPtr vc := fun e => by rw [e, hkv1] at hkc1; cases hkc1
          have hq3 : inUserFrame q σ3 :=
            inUserFrame_updKScA (by rw [updKSc_other _ hne_ct_vc']; exact hkc1) (fun _ h => by cases h) hq2
          exact inUserFrame_updKScA hkc10 (fun _ h => by cases h) (huf10 q hq3)
        · intro u hu hne
          by_cases eu : u = ct
          · subst eu; exact absurd hrv11 hne
          · have hta_u := hU.tcb_al u hu
            have hrv_eq : L.mem s11 (runVcpuA u) = L.mem s (runVcpuA u) :=
              hmem_pres (runVcpuA u) (by unfold runVcpuA; exact aligned_wa (by unfold Aligned; have := hta_u.align; omega) 3672#u64 (by decide))
                (fun hub => X.fmem.disj_tcb _ hub u hu 3672#u64 (by decide) (by unfold runVcpuA; rfl))
                (by unfold runVcpuA; exact X.vcpu.place.disj_tcb vc hvcV u hu 24#u64 3672#u64 (by decide) (by decide))
                (by unfold runVcpuA; exact field_ne hta_ct hta_u (by decide) (by decide) (fun e _ => eu e.symm))
                (fun r => by
                  obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
                  have h3672 : (3672#u64 : U64).val = 3672 := rfl
                  rw [hreg_eq]; unfold runVcpuA; exact field_ne hta_ct hta_u (by omega) (by decide) (fun _ => by omega))
                (by rw [stA_eq]; unfold runVcpuA; exact field_ne hta_ct hta_u (by decide) (by decide) (fun _ => by decide))
            rwa [hrv_eq] at hne
      have hv_pres11 : ∀ v' ∈ Z.V, L.mem s11 v' = L.mem s v' := fun v' hv' => by
        have hwa0 : wa v' 0#u64 = v' := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
        have hvp0 : VcPage Z.V v' := by rw [← hwa0]; exact vcpuHdr_in_vcPage hv' (o := 0#u64) (by decide) (by decide)
        refine hmem_pres v' (X.vcpu.place.vc_al hv') (fun hub => vc_disj_ubA X.vcpu.place hvp0 hub rfl)
          (by rw [← hwa0]
              by_cases ev : vc = v'
              · subst ev; exact X.vcpu.place.same_vcpu_ne hvcV (by decide) (by decide) (by decide)
              · exact X.vcpu.place.disj_vcpu hvcV hv' ev (by decide) (by decide))
          (by rw [← hwa0]; unfold runVcpuA; exact (X.vcpu.place.disj_tcb v' hv' ct hct 0#u64 3672#u64 (by decide) (by decide)).symm)
          (fun r => by
            obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
            rw [hreg_eq, ← hwa0]; exact (X.vcpu.place.disj_tcb v' hv' ct hct 0#u64 _ (by decide) (by omega)).symm)
          (by rw [stA_eq, ← hwa0]; exact (X.vcpu.place.disj_tcb v' hv' ct hct 0#u64 3328#u64 (by decide) (by decide)).symm)
      have htv_pres11 : ∀ t ∈ Z.T, L.mem s11 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht => by
        have hta_t := hU.tcb_al t ht
        refine hmem_pres (wa t 3664#u64) (aligned_wa (by unfold Aligned; have := hta_t.align; omega) 3664#u64 (by decide))
          (fun hub => X.fmem.disj_tcb _ hub t ht 3664#u64 (by decide) rfl)
          (X.vcpu.place.disj_tcb vc hvcV t ht 24#u64 3664#u64 (by decide) (by decide))
          (by unfold runVcpuA; exact field_ne hta_ct hta_t (by decide) (by decide) (fun _ => by decide))
          (fun r => by
            obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA ct r; have hlt := regIdxA_lt r
            have h3664 : (3664#u64 : U64).val = 3664 := rfl
            rw [hreg_eq]; exact field_ne hta_ct hta_t (by omega) (by decide) (fun _ => by omega))
          (by rw [stA_eq]; exact field_ne hta_ct hta_t (by decide) (by decide) (fun _ => by decide))
      have hct_cur : sched.cur_thread st s11 = ok (L.curW s11) := eq_of_spec_fd (sched.cur_thread.spec s11)
      rw [hct_cur, bind_ok]
      have heq_ok : obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ct (L.curW s11) = ok (decide (ct = L.curW s11)) := by
        unfold obj.Tcb.Insts.CoreCmpPartialEqTcb.eq; rfl
      rw [heq_ok, bind_ok]
      by_cases hcur_eq : ct = L.curW s11
      · rw [if_pos (by simp [hcur_eq])]
        refine WP.spec_mono (hVR.set_vm_root s11 a1 Z.hw ct X11.j.1.ar) ?_
        rintro ⟨s12, a12⟩ ⟨hs12, hw', hAR12⟩
        dsimp only at hs12; subst hs12
        exact ⟨hw', σ11, hsp_full, X11.of_hw hAR12, hksb11, hcpu11, hrv11, fun _ => hrc11, hv_pres11, htv_pres11, hpres11⟩
      · rw [if_neg (by simp [hcur_eq]), WP.spec_ok]
        exact ⟨Z.hw, σ11, hsp_full, X11, hksb11, hcpu11, hrv11, fun _ => hrc11, hv_pres11, htv_pres11, hpres11⟩

end helpers

end

end Fl4ProofsA64.P3.Vcpu
