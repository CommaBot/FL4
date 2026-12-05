/-
P3 (aarch64, A64-P3 S4 Phase 2F): **§3 VM-exit refinement (`vcpuRunExitA`, `vcpuRunVppiA`) on
`JStage3A`** (pre-`syscall.finish` bodies of `syscall.handle_vcpu_run_exit` and
`syscall.handle_vcpu_run_vppi`).

Composes existing `JStage3A` building blocks with zero hand-rebuilt records, zero global
`FrameMemRelA`, and **NO vacuous `SActA σ` hypothesis** (valid when `curThread` is in
`.ext .runningVM`):
- `JStage3A.timestampA_vcpu` (via `update_timestamp_refinesTA` + `sysL_symL_of_vwA` + `JStage3A.of_schedWr`)
- optional 1-word VPPI mask update (`wa vc 16#u64 := masked ||| 1#u64`) via `JStage3A.of_vcpuStepA`
- `ar.mask_irq` via `JStage3A.of_schedWr` (`WritesIn.refl`)
- `VcpuDelHookA.vcpu_complete_run_stage3A` (zero `FrameMemRelA`, zero `SActA σ`)
- `check_budget_sufficientJ` (`ScCheckA.lean`)
-/
import Fl4ProofsA64.P3.VcpuDelHookA
import Fl4ProofsA64.P3.VcpuExitJA
import Fl4ProofsA64.P3.Stage3T3ArmsVcpu2A
import Fl4ProofsA64.P3.Stage3VcpuRunA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Vcpu

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section exitHelpers

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem lift_okE {α : Type} (x : α) : lift x = ok x := rfl

private theorem wa_zeroE (x : U64) : wa x 0#u64 = x :=
  UScalar.eq_of_val_eq (by rw [wa_valP]; change (x.val + 0) % 2 ^ 64 = x.val; simp [Nat.mod_eq_of_lt x.bv.isLt])

private theorem u64_eq_of_bv_eqE {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

private theorem fl4HandleVcpuRunExit_nonvppi_stage3A {σ σ1 σ2 : Fl4SpecA64.State Unit} {ct : ObjRef}
    {stopSpec : RunStop} {w1 w2 w3 : Word}
    (hne_vppi : stopSpec ≠ .vppi)
    (hsp_ts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False))
    (hct1 : σ1.curThread = ct)
    (hsp_cr : fl4CompleteRun (Z := Unit) ct stopSpec w1 w2 w3 σ1 = ({((), σ2)}, False))
    (hcb_sp : checkBudget (Z := Unit) σ2 = ({(true, σ2)}, False)) :
    fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1, w2, w3⟩ σ = ({((), σ2)}, False) := by
  unfold fl4HandleVcpuRunExit
  rw [nd_bind_oneSc hsp_ts, nd_bind_oneSc (m := NonDet.gets _) rfl, hct1]
  rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_neg hne_vppi]; rfl)]
  rw [nd_bind_oneSc hsp_cr, nd_bind_oneSc hcb_sp]; rfl

private theorem vppi_when_eqE (ct : ObjRef) (irq : Word) (σ1 : Fl4SpecA64.State Unit) :
    (do let vcOpt ← getRunVcpu (Z := Unit) ct
        match vcOpt with
        | some vc => NonDet.when (irq = 27) do
            let v ← getVcpu vc
            let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
            setVcpu vc { v with vcpuVppiMasked := mk }
        | none => pure ()
        doMachineOp (maskInterrupt true (ucast irqLen irq))) σ1 =
    ((do let vcOpt ← getRunVcpu (Z := Unit) ct
         match vcOpt with
         | some vc => NonDet.when (irq = 27) do
             let v ← getVcpu vc
             let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
             setVcpu vc { v with vcpuVppiMasked := mk }
         | none => pure ()) >>= fun _ => doMachineOp (maskInterrupt true (ucast irqLen irq))) σ1 := by
  rw [nd_bind_assocSc]
  apply congrFun; apply congrArg (Bind.bind (getRunVcpu ct)); funext vcOpt
  cases vcOpt with
  | some vc => rfl
  | none => funext s; rw [nd_bind_oneSc (m := pure ()) rfl]

private theorem fl4HandleVcpuRunExit_vppi_stage3A {σ σ1 σ2 σ3 : Fl4SpecA64.State Unit} {ct : ObjRef}
    {irq : Word}
    (hsp_ts : updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False))
    (hct1 : σ1.curThread = ct)
    (hsp_vp : (do let vcOpt ← getRunVcpu (Z := Unit) ct
                  match vcOpt with
                  | some vc => NonDet.when (irq = 27) do
                      let v ← getVcpu vc
                      let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
                      setVcpu vc { v with vcpuVppiMasked := mk }
                  | none => pure ()) σ1 = ({((), σ2)}, False))
    (hsp_cr : fl4CompleteRun (Z := Unit) ct .vppi irq 0 0
        { σ2 with machineState := { σ2.machineState with
            irqMasks := Function.update σ2.machineState.irqMasks (ucast irqLen irq) true } } = ({((), σ3)}, False))
    (hcb_sp : checkBudget (Z := Unit) σ3 = ({(true, σ3)}, False)) :
    fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq, 0, 0⟩ σ = ({((), σ3)}, False) := by
  unfold fl4HandleVcpuRunExit
  rw [nd_bind_oneSc hsp_ts, nd_bind_oneSc (m := NonDet.gets _) rfl, hct1]
  rw [nd_bind_oneSc (by
    rw [NonDet.when, if_pos rfl]
    exact (vppi_when_eqE ct irq σ1).trans (by rw [nd_bind_oneSc hsp_vp, maskInterrupt_stateA]))]
  rw [nd_bind_oneSc hsp_cr, nd_bind_oneSc hcb_sp]; rfl

/-- **`sched.update_timestamp` on `JStage3A`** (NO `SActA σ` required — valid when `curThread` is
in `.ext .runningVM`). `hE : CurEntryGA σ` is discharged at kernel entry via `CurEntryGA.of_cur` (as DelPpA). -/
private theorem JStage3A.timestampA_vcpu {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {Clock : A → Fl4SpecA64.MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄) (hE : CurEntryGA σ) :
    sched.update_timestamp st ar s a ⦃ r =>
      ∃ σ1, updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) ∧
        σ1.kheap = σ.kheap ∧
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.1 r.2 σ1 m ∧
        (∀ u, σ1.schedulerAction ≠ .switchThread u) ∧
        Clock r.2 σ1.machineState ∧
        L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ⦄ := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have E0 : YieldQueueRelA (st := st) Z m κ s σ :=
    ⟨J.sr, fun _ ht _ hx => (J.ep.at_tcb ht hx).st, J.mcp, J.yieldRel⟩
  refine WP.spec_mono (WP.spec_and (WP.spec_and (update_timestamp_refinesTA E0 a P hClock hnd V C)
    (update_timestamp_wordsA E0.sched.toSchedSRN a P hClock)) hAr) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨τ, hτ, E1, hCl, -, -, -, F⟩, now, -, -, es⟩, har⟩
  dsimp only at hτ E1 hCl F es har ⊢
  have eτ := fl4UpdateTimestamp_eqA σ
  rw [hτ] at eτ
  have eτ' : τ = fl4TimestampState (rawNextA σ.machineState) { σ with machineState := rawStateA σ.machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have hsp : updateTimeStamp (Z := Unit) σ = ({((), τ)}, False) := by
    rw [← fl4UpdateTimestamp_eq_l4vA σ hnd hNow, hτ]
  have mem : ((), τ) ∈ (updateTimeStamp (Z := Unit) σ).1 := by rw [hsp]; exact Set.mem_singleton _
  have kh : τ.kheap = σ.kheap := by rw [eτ']; rfl
  have um : τ.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [eτ']; rfl
  have irqN : τ.interruptIrqNode = σ.interruptIrqNode := by rw [eτ']; rfl
  have HS : SpecSchedA σ τ :=
    ⟨fun _ => Or.inl (by rw [kh]), by rw [eτ']; rfl, irqN, by rw [eτ']; rfl, by rw [eτ']; rfl,
     by rw [eτ']; rfl, by rw [eτ']; rfl⟩
  have SSm : SchedSameA σ { τ with curTime := σ.curTime, consumedTime := σ.consumedTime } :=
    { kh := fun q ko _ => by show τ.kheap q = some ko ↔ σ.kheap q = some ko; rw [kh]
      cur := by rw [eτ']; rfl
      idle := by rw [eτ']; rfl
      csc := by rw [eτ']; rfl
      rq := by rw [eτ']; rfl
      rls := by rw [eτ']; rfl
      time := rfl
      cons := rfl }
  have hidle : τ.idleThread = σ.idleThread := by rw [eτ']; rfl
  have ecs : τ.curSc = σ.curSc := by rw [eτ']; rfl
  have ers : τ.releaseQueue = σ.releaseQueue := by rw [eτ']; rfl
  have hmono : σ.curTime ≤ τ.curTime := by rw [eτ']; exact BitVec.le_trans V C
  have sinv0 : SInvXA { τ with curTime := σ.curTime, consumedTime := σ.consumedTime } m n :=
    J.sinv.of_spec SSm (by rw [eτ']; rfl) (SpecIrqA.of_eq J.sinv.irqN kh irqN)
  have sinv : SInvXA τ m n :=
    { sinv0 with
      zc := fun t x hx e hr => by
        rw [kh] at hx
        rw [ecs] at e
        rw [ers] at hr
        by_cases hc0 : σ.consumedTime = 0
        · obtain ⟨x', p, y, k, hx', hp, hy, a⟩ := J.sr.inv.relSc t hr
          rw [hx] at hx'
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hx')
          rw [e] at hp
          obtain rfl := Option.some.inj hp
          exact absurd hr ((hE hc0 y k hy a).2 t x hx e)
        · exact absurd (J.sinv.zc t x hx e hr) hc0
      rlsRun := fun t ht => by
        rw [ers] at ht
        obtain ⟨x, hx, hr⟩ := J.sinv.rlsRun t ht
        exact ⟨x, by rw [kh]; exact hx, hr⟩
      curScReady := fun hc y k hy a => by
        rw [ecs, kh] at hy
        by_cases hc0 : σ.consumedTime = 0
        · exact refillReady_monoA ((hE hc0 y k hy a).1) hmono
        · exact refillReady_monoA (J.sinv.curScReady hc0 y k hy a) hmono
      irqN := SpecIrqA.of_eq J.sinv.irqN kh irqN }
  have SSz : SSzA σ τ := fun _ y _ h => ⟨y, by rw [← kh]; exact h⟩
  have hc0 := J.sq.cur
  have nd := J.sq.nodes _ hc0
  have d48 : layout.node.CUR_TIME.val < 4288 := by simp [layout.node.CUR_TIME]
  have d40 : layout.node.CONSUMED.val < 4288 := by simp [layout.node.CONSUMED]
  have v48 : layout.node.CUR_TIME.val = 48 := by unfold layout.node.CUR_TIME; rfl
  have v40 : layout.node.CONSUMED.val = 40 := by unfold layout.node.CONSUMED; rfl
  have a48 := nodeAt_aligned nd d48 (by rw [v48])
  have a40 := nodeAt_aligned nd d40 (by rw [v40])
  obtain ⟨tA, etA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CUR_TIME := ⟨_, rfl⟩
  obtain ⟨cA, ecA⟩ : ∃ b, b = L.nodeAt s (L.cpu s) layout.node.CONSUMED := ⟨_, rfl⟩
  rw [← etA] at a48; rw [← ecA] at a40
  obtain ⟨used, es'⟩ : ∃ used, s' = L.wr (L.wr s tA now) cA used :=
    ⟨_, by rw [etA, ecA]; exact es⟩
  have hw : WritesIn st s s' (fun b => b = tA ∨ b = cA) := by
    rw [es']; exact (writesIn_wr (st := st) (s := s) (v := now) a48).trans (writesIn_wr (st := st) (v := used) a40)
  have kb : L.ksb s' = L.ksb s := hw.1
  have cpu : L.cpu s' = L.cpu s := hw.2.1
  have tv : tA.val = L.nodeBase s (L.cpu s) + 48 := by rw [etA, nodeAt_val nd d48, v48]
  have cv : cA.val = L.nodeBase s (L.cpu s) + 40 := by rw [ecA, nodeAt_val nd d40, v40]
  have hnb : L.nodeBase s (L.cpu s) = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 := rfl
  have hcpu128 : (L.cpu s).val < 128 := by
    obtain ⟨k, -, hk, h⟩ := J.j.1.csN; have := (h _).1 hc0; omega
  have inKs : ∀ b : U64, (b = tA ∨ b = cA) → (L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 := by
    rintro b (rfl | rfl) <;> [rw [tv, hnb]; rw [cv, hnb]] <;> omega
  have inKs2 : ∀ b : U64, (b = tA ∨ b = cA) → (L.ksb s).val + 223488 ≤ b.val ∧ b.val < (L.ksb s).val + 772352 ∧
      (b.val - (L.ksb s).val - 223488) % 4288 ≠ 120 ∧ (b.val - (L.ksb s).val - 223488) % 4288 ≠ 128 := by
    rintro b (e | e) <;> rw [e]
    · rw [tv, hnb]; refine ⟨by omega, by omega, by omega, by omega⟩
    · rw [cv, hnb]; refine ⟨by omega, by omega, by omega, by omega⟩
  have wS : WritesIn st s s' (SchedStepWA (st := st) Z m σ s) :=
    hw.mono fun b hb => Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (inKs2 b hb))))))
  have osk : OSKeep st OS s s' := J.osKeep_stepA wS
  have offT : ∀ b : U64, (b = tA ∨ b = cA) → ∀ t ∈ H.tcbs, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro b hb t ht; have d := nd.disj t ht
    rcases hb with rfl | rfl <;> [rw [tv]; rw [cv]] <;> (unfold LawfulStore.nodeBase at d ⊢; omega)
  have offW : ∀ b : U64, Aligned b → ¬ (b = tA ∨ b = cA) → L.mem s' b = L.mem s b := fun b hb n => hw.mem_eq hb n
  have tcbK : ∀ t ∈ Z.T, ∀ b : U64, Aligned b → t.val ≤ b.val → b.val < t.val + 4096 → L.mem s' b = L.mem s b := by
    intro t ht b hb h1 h2; have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    refine offW b hb (fun h => ?_); rcases offT b h t htH with g | g <;> omega
  have tK : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K h1 h2; have f := (J.sr.core.tcbs t ht).fits
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact tcbK t ht _ (field_aligned (J.sr.core.tcbs t ht) h1 h2) (by omega) (by omega)
  have hN1 : L.wr s tA now = L.wr s (L.nodeAt s (L.cpu s) layout.node.CUR_TIME) now := by rw [etA]
  have e2 : s' = L.wr (L.wr s tA now) (L.nodeAt (L.wr s tA now) (L.cpu (L.wr s tA now)) layout.node.CONSUMED) used := by
    rw [es', L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _), ← ecA]
  have lf48 : LowFree layout.node.CUR_TIME.val := by rw [v48]; unfold LowFree; omega
  have lf40 : LowFree layout.node.CONSUMED.val := by rw [v40]; unfold LowFree; omega
  have bx1 := nodew_bxc (o := layout.node.CUR_TIME) (v := now) J.sys.ent.bxi lf48 (by rw [v48]; omega) (by rw [v48]; omega)
  rw [← hN1] at bx1
  have bx2 := nodew_bxc (o := layout.node.CONSUMED) (v := used) bx1.1.1 lf40 (by rw [v40]; omega) (by rw [v40]; omega)
  rw [← e2] at bx2
  have sq2 : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨-, hB, hX, hSg, -⟩ := J.sys.ent.bxi
    have n1 := node_bx (o := layout.node.CUR_TIME) (v := now) J.sq hB hX hSg lf48 (by rw [v48]; omega) (by rw [v48]; omega)
    rw [← hN1] at n1; obtain ⟨q1, hB1, hX1, hSg1, -⟩ := n1
    have n2 := node_bx (o := layout.node.CONSUMED) (v := used) q1 hB1 hX1 hSg1 lf40 (by rw [v40]; omega) (by rw [v40]; omega)
    rw [← e2] at n2; exact n2.1
  have hvsKeep : ∀ Pt' Ub' : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub' (L.ksb s) Pt' →
      VsKeep st (L.ksb s) Pt' s s' := fun Pt' Ub' vr b hb => wS.mem_eq (vr.al b hb) (by
    by_cases ha : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := ha
      have hfit := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by rw [e, wa_valP]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepA (by omega) (by omega)
    · exact J.vsr_offStepA vr hb ha)
  have hvsT := (utVsPt_keepA (s' := s') J.sys.ent.vs kb (hvsKeep _ _ J.vsOk)).1
  have hTable (j : U64) : L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) :=
    hvsKeep _ _ J.vsOk _ (.inr (asW_at _ j))
  have offObj : ∀ b : U64,
      ((∃ t ∈ Z.T, t.val ≤ b.val ∧ b.val < t.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ b.val ∧ b.val < q.val + len) → ¬ (b = tA ∨ b = cA) := by
    intro b h hb; have g := inKs b hb
    rcases h with ⟨t, ht, h1, h2⟩ | ⟨q, len, hq, h1, h2⟩
    · have htH : t ∈ H.tcbs := J.tcbs ▸ ht
      rcases offT b hb t htH with k | k <;> omega
    · have k := J.j.1.place.ks q _ hq (fun h => by cases J.j.1.place.irqK hq h)
      simp only [ObjKindA.size, ksSizeA] at k; omega
  have hppObj : ∀ {b : U64}, (EFoot Z.T E Rp Bf b ∨ NFoot N Z.T b ∨
      (∃ r ∈ Rp, b = rNextA r ∨ b = rPrevA r)) →
      (∃ t ∈ Z.T, t.val ≤ b.val ∧ b.val < t.val + 4096) ∨
        ∃ q len, Z.th q = some (.other len) ∧ q.val ≤ b.val ∧ b.val < q.val + len := fun {b} h => by
    have hP := J.ipcPlace
    rcases h with he | hn | ⟨r, hr, h1 | h1⟩
    · rcases he with ⟨e, he, hv⟩ | ⟨r, hr, hv⟩ | ⟨t, ht, hv⟩ | hbuf
      · exact Or.inr ⟨e, _, hP.endpoint e he, by omega, by omega⟩
      · exact Or.inr ⟨r, _, hP.reply r hr, by omega, by omega⟩
      · rcases hv with ⟨h1, h2⟩ | h2
        · unfold TOffN at h2; exact Or.inl ⟨t, ht, by omega, by omega⟩
        · unfold TL at h2; exact Or.inl ⟨t, ht, by omega, by omega⟩
      · obtain ⟨p, len, hq, a, b0⟩ := hP.buffer b hbuf; exact Or.inr ⟨p, len, hq, a, b0⟩
    · rcases hn with ⟨nf, hnf, h1, h2⟩ | ⟨t, ht, e⟩
      · exact Or.inr ⟨nf, _, hP.notification nf hnf, h1, by omega⟩
      · have hf := (J.sr.core.tcbs t ht).fits
        have tf : ∀ K : U64, K.val < 4096 → (∃ t' ∈ Z.T, t'.val ≤ (wa t K).val ∧ (wa t K).val < t'.val + 4096) := fun K hK => by
          have ev : (wa t K).val = t.val + K.val := by rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
          exact ⟨t, ht, by omega, by omega⟩
        rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [stA_eq]; exact Or.inl (tf _ (by simp))
        · exact Or.inl (tf 3336#u64 (by simp))
        · have eb : badgeRegA t = wa t 256#u64 := by
            unfold badgeRegA layout.tcb.REGS layout.reg.BADGE layout.reg.X0
            apply UScalar.eq_of_val_eq
            simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
          rw [eb]; exact Or.inl (tf _ (by simp))
        · exact Or.inl (tf 3448#u64 (by simp))
        · exact Or.inl (tf 3496#u64 (by simp))
        · exact Or.inl (tf 3504#u64 (by simp))
    · exact Or.inr ⟨r, _, hP.reply r hr, by
        obtain ⟨-, -, g3⟩ := J.iplaced.e.rep r hr
        rw [h1]; unfold rNextA layout.reply.NEXT; rw [wa_valP, Nat.mod_eq_of_lt (by simp; omega)]; simp, by
        obtain ⟨-, -, g3⟩ := J.iplaced.e.rep r hr
        rw [h1]; unfold rNextA layout.reply.NEXT; rw [wa_valP, Nat.mod_eq_of_lt (by simp; omega)]; simp⟩
    · exact Or.inr ⟨r, _, hP.reply r hr, by
        obtain ⟨-, -, g3⟩ := J.iplaced.e.rep r hr
        rw [h1]; unfold rPrevA layout.reply.PREV; rw [wa_valP, Nat.mod_eq_of_lt (by simp; omega)]; simp, by
        obtain ⟨-, -, g3⟩ := J.iplaced.e.rep r hr
        rw [h1]; unfold rPrevA layout.reply.PREV; rw [wa_valP, Nat.mod_eq_of_lt (by simp; omega)]; simp⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') τ :=
    J.ep.frame J.iplaced.e (fun b hb hf => offW b hb (offObj b (hppObj (Or.inl hf))))
      ⟨fun _ _ hk => by rw [kh]; exact hk, fun _ _ hk => ⟨_, by rw [kh]; exact hk, rfl⟩,
       fun _ _ hk => ⟨_, by rw [kh]; exact hk, rfl, rfl, rfl, rfl, rfl⟩, um⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') τ :=
    J.ntfn.frame J.iplaced.n (fun b hb hf => offW b hb (offObj b (hppObj (Or.inr (Or.inl hf)))))
      ⟨fun _ _ hk => by rw [kh]; exact hk, fun _ _ hk => ⟨_, by rw [kh]; exact hk, rfl, rfl, rfl⟩⟩
  have reply : ReplyStackRelA (L.mem s') Rp Z.C τ (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun _ _ y k h => ⟨y, k, by rw [kh]; exact h, rfl⟩)
      (fun _ _ y h => ⟨y, by rw [← kh]; exact h, rfl⟩)
    obtain ⟨g1, -, g3⟩ := J.iplaced.e.rep r hr
    have e8 : (rPrevA r).val = r.val + 8 := by unfold rPrevA layout.reply.PREV; rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    have e16 : (rNextA r).val = r.val + 16 := by unfold rNextA layout.reply.NEXT; rw [wa_valP]; exact Nat.mod_eq_of_lt (by simp; omega)
    exact ⟨offW _ (by show _ % 8 = 0; omega) (offObj _ (hppObj (Or.inr (Or.inr ⟨r, hr, Or.inl rfl⟩)))),
           offW _ (by show _ % 8 = 0; omega) (offObj _ (hppObj (Or.inr (Or.inr ⟨r, hr, Or.inr rfl⟩))))⟩
  have bufCover : BufCover st Z.T Bf s' τ := by
    intro t ht y b sb w hy hb hl
    have al := (J.sr.core.tcbs t ht).align; have f := (J.sr.core.tcbs t ht).fits
    have hib : IbSame (L := L) s s' t :=
      ⟨tK t ht _ (by simp) (by simp),
       by rw [sbWordA_eq]; exact tK t ht _ (by simp) (by simp),
       by rw [sbWordA8_eq]; exact tK t ht _ (by simp) (by simp)⟩
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover t ht y b sb w (by rw [← kh]; exact hy) hb hl
  have wv : WritesIn st s s' (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (fun _ => False)) :=
    hw.mono fun b hb => by
      rcases hb with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨L.cpu s, hc0, layout.node.CUR_TIME, by rw [v48]; omega, by rw [v48]; omega, s, rfl, etA⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨L.cpu s, hc0, layout.node.CONSUMED, by rw [v40]; omega, by rw [v40]; omega, s, rfl, ecA⟩))
  have hi : L.idleW s' = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hna8 := nodeAt_val nd (by rw [h8]; decide)
    have hal := nodeAt_aligned nd (by rw [h8]; decide) (by rw [h8])
    rw [cpu, nodeAt_of_ksb kb]
    exact offW _ hal (fun h => by
      rcases h with h | h
      · have hv := congrArg UScalar.val h; rw [hna8, h8, tv] at hv; omega
      · have hv := congrArg UScalar.val h; rw [hna8, h8, cv] at hv; omega)
  obtain ⟨sysl', symL'⟩ := sysL_symL_of_vwA J W wv hi (fun _ h => h.elim)
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun y hy hn => J.j5.2.2 y hy hn)
  have capE : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => osk.capA hy
  have j5' : J5A st Z H OS s' τ m := by
    refine ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb fun j hj => ?_⟩, J.j5.2.1,
      fun y hy hn => by rw [capE y hy]; exact J.j5.2.2 y hy hn⟩
    have eI : irqStAddrA (L.ksb s) j = irqWordA (L.ksb s) j := rfl
    have hv := irqWordA_val J.sr.ksFit hj
    have hal : Aligned (irqWordA (L.ksb s) j) := by have := J.sr.toSchedSRN.ksb_al; show _ % 8 = 0; omega
    rw [eI]; exact offW _ hal (fun h => by have g := inKs _ h; omega)
  have j7' : J7A st (J7R2A st ar nA) Z H OS s' τ m :=
    J7PpKA.keep (st := st) Z H OS s s' σ τ m J.j7 kb osk hvsKeep
  have hSV' : SchedValidA τ :=
    ⟨by rw [eτ']; exact J.schedValid.rq, by rw [eτ']; exact J.schedValid.act,
     by rw [eτ']; exact J.schedValid.blk, by rw [eτ']; exact J.schedValid.rls⟩
  have J' := JStage3A.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    J wS HS SSz (Sched.qk_of mem) um har (fun _ _ => rfl)
    (fun t ht y hy => J.bufAl t ht y (by rw [← kh]; exact hy))
    ⟨ppEntA3 J.sys.ent (BXI.blk bx2.1.1) kb hvsT, sysl'⟩ sq2 (poolOff_keepTableA J.poolOff kb hTable)
    E1.sched (fun q y k h => J.scCov q y k (by rw [← kh]; exact h))
    ep ntfn reply bufCover
    (fun c hc => by obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc; exact ⟨y, by rw [kh]; exact hy, hf⟩)
    E1.mcp E1.links sinv
    (J.sidle.congr kh hidle (by rw [eτ']; exact BitVec.le_trans V C))
    (J.runVcpu.keep (fun t ht => by rw [stA_eq]; exact tK t ht _ (by simp) (by simp))
      (fun t ht => tK t ht 3672#u64 (by simp) (by simp)))
    (J.blkQ.keepA (fun t ht => tK t ht 3336#u64 (by simp) (by simp))
      (fun _ _ x' hx => Or.inr ⟨x', by rwa [kh] at hx, rfl⟩) (fun _ _ h => by rw [kh]; exact h)
      (fun _ _ h => by rw [kh]; exact h))
    symL' hSV' j5' j7'
  exact ⟨τ, hsp, kh, J', fun u => by rw [eτ']; exact hNoSw u, hCl, kb, cpu⟩

/-- Set bit 0 of `vc.VPPI_MASKED` (`wa vc 16#u64`) on `JStage3A` via `JStage3A.of_vcpuStepA`
(NO `SActA σ` required). -/
private theorem vcpu_mask_vppi_stage3A {ar : machine.Arch A} {nA : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {vc : U64} (hvc : vc ∈ Z.V) {v0 : Fl4SpecA64.Vcpu}
    (hkv0 : σ.kheap (specPtr vc) = some (.archObj (.vcpu v0))) :
    let s1 := L.wr s (wa vc 16#u64) (L.mem s (wa vc 16#u64) ||| 1#u64)
    let mk := Function.update v0.vcpuVppiMasked .vppiEventIRQ_VTimer true
    let σ1 := updKSc σ (specPtr vc) (.archObj (.vcpu { v0 with vcpuVppiMasked := mk }))
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m ∧
    (∀ u, σ1.schedulerAction ≠ .switchThread u) := by
  intro s1 mk σ1
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J.j7
  have hVcP := J.vcPlacedA W
  have R6 := J.vcpuRec6A
  have hal16 : Aligned (wa vc 16#u64) := aligned_wa (hVcP.vc_al hvc) 16#u64 (by decide)
  have hw : WritesIn st s s1 (VcpuWrFootA st true Z OS s) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun q hqa hnf =>
      mem_wr_neA hal16 hqa (fun e => hnf (Or.inl ⟨vc, hvc, 16#u64, by decide, by decide, e.symm⟩))⟩
  have hHS : VcpuSpecStepA H σ σ1 true :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun p => by
       by_cases e : p = specPtr vc
       · subst e; exact Or.inr (Or.inr ⟨v0, _, hkv0, updKSc_same _ _ _, trivial⟩)
       · exact Or.inl (updKSc_other _ e),
     fun _ h => absurd rfl h⟩
  have osk : OSKeep st OS s s1 := osKeep_of_vcpuWrCoreA (J.toVcpuCoreA hNoSw) R6.vcOS R6.frOff hw
  have hne_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 64 → (v = vc → o.val ≠ 16) → wa vc 16#u64 ≠ wa v o := fun v hv o ho hne => by
    by_cases hvv : v = vc
    · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by omega)
        (fun e => hne rfl (by have := congrArg UScalar.val e; change 16 = o.val at this; omega))
    · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by omega)
  have ht_eq : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s1 (wa t o) = L.mem s (wa t o) := fun t ht o ho ho8 =>
    mem_wr_neA hal16 (aligned_wa (hVcP.al_t t ht) o ho8) (hVcP.disj_tcb vc hvc t ht 16#u64 o (by decide) ho)
  have hvc_eq : ∀ v ∈ Z.V, L.mem s1 v = L.mem s v ∧ L.mem s1 (wa v 24#u64) = L.mem s (wa v 24#u64) := fun v hv =>
    ⟨mem_wr_neA hal16 (hVcP.vc_al hv) (by simpa [wa_zeroE] using hne_vc v hv 0#u64 (by decide) (fun _ => by decide)),
     mem_wr_neA hal16 (aligned_wa (hVcP.vc_al hv) 24#u64 (by decide)) (hne_vc v hv 24#u64 (by decide) (fun _ => by decide))⟩
  have hcore : VcpuCoreA (L := L) Z s1 σ1 :=
    ⟨fun v hv => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.obj v hv
       rw [(hvc_eq v hv).1, (hvc_eq v hv).2]
       by_cases hvv : v = vc
       · subst hvv; rw [hkv0] at hx; cases hx; exact ⟨_, updKSc_same _ _ _, h1, h2⟩
       · exact ⟨x, by rw [updKSc_other _ (fun e => hvv (specPtr_inj e))]; exact hx, h1, h2⟩,
     fun p x hx => by
       by_cases hp : p = specPtr vc
       · subst hp; exact ⟨vc, hvc, rfl⟩
       · exact J.j.2.1.back p x (by rwa [updKSc_other _ hp] at hx),
     fun t ht => by
       obtain ⟨x, hx, h1, h2⟩ := J.j.2.1.tcb t ht
       have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hx; cases hx
       refine ⟨x, by rw [updKSc_other _ hne]; exact hx,
         by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact h1,
         by unfold runVcpuA at h2 ⊢; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact h2⟩,
     fun y hy => by rw [capAtA_eq, osk.capA (J.j5.2.1 y hy), ← capAtA_eq]; exact J.j.2.1.cap y hy⟩
  have hvcRun : VcRunA st Z.T Z.V s1 :=
    ⟨fun t ht => by rw [ht_eq t ht 3664#u64 (by decide) (by decide)]; exact J.vcRun.tcb t ht,
     fun v hv => by rw [(hvc_eq v hv).2]; exact J.vcRun.vcpu v hv,
     fun v hv => by rw [(hvc_eq v hv).1]; exact J.vcRun.vtcb v hv,
     fun t ht => by unfold runVcpuA; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.run t ht,
     fun t ht hnz => by
       rw [ht_eq t ht 3664#u64 (by decide) (by decide)] at hnz
       unfold runVcpuA; rw [ht_eq t ht 3672#u64 (by decide) (by decide)]; exact J.vcRun.disj t ht hnz⟩
  have hrunVcpu : RunVcpuInv st Z.T s1 := fun t ht hne => by
    unfold runVcpuA at hne; rw [ht_eq t ht 3672#u64 (by decide) (by decide)] at hne
    rw [stA_eq_wa, ht_eq t ht 3328#u64 (by decide) (by decide), ← stA_eq_wa]; exact J.runVcpu t ht hne
  have hEpTcb : ∀ t ∈ Z.T, ∃ x, σ1.kheap (specPtr t) = some (.tcb x) ∧ TcbRelE Rp (L.mem s1) t x := fun t ht => by
    obtain ⟨x, hx, hr⟩ := J.ep.tcb t ht
    have hne : specPtr t ≠ specPtr vc := fun e => by rw [e, hkv0] at hx; cases hx
    refine ⟨x, by rw [updKSc_other _ hne]; exact hx, hr.frame (J.iplaced.e.tcb t ht) (fun b hb htf => ?_)⟩
    obtain ⟨o, ho, ho8, rfl⟩ : ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa t o := by
      have hfit := (J.iplaced.e.tcb t ht).fits; have hal_t := (J.iplaced.e.tcb t ht).align
      have hlt4096 : b.val - t.val < 4096 := by
        have hto := htf.2; unfold TOffN at hto
        rcases hto with h | h | h | h | h | h | h | h | ⟨_, _⟩ | h | h | h | h | h | h <;> omega
      have h1 : b.val - t.val < 2 ^ 64 := by omega
      refine ⟨⟨BitVec.ofNat 64 (b.val - t.val)⟩, ?_, ?_, UScalar.eq_of_val_eq ?_⟩
      · change (BitVec.ofNat 64 _).toNat < 4096; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact hlt4096
      · change (BitVec.ofNat 64 _).toNat % 8 = 0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; have := hb; omega
      · rw [wa_valP]; change b.val = (t.val + (BitVec.ofNat 64 _).toNat) % 2 ^ 64
        have htb := htf.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
    exact ht_eq t ht o ho ho8
  have hEpBuf : ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
      (L.mem s1 (bufW bp.1 k)).bv = loadWordAt σ1.machineState.underlyingMemory (bufAddr bp.2 k.val) ∧
      (bufAddr bp.2 k.val).toNat % 8 = 0 := fun bp hbp k hk => by
    have hbw : BufW Bf (bufW bp.1 k) := ⟨bp, hbp, k, hk, rfl⟩
    rw [mem_wr_neA hal16 (J.iplaced.e.balign _ hbw) (fun e => J.bufOff.vcw _ hbw vc hvc 16#u64 (by decide) (by decide) e.symm)]
    exact J.ep.buf bp hbp k hk
  have hSnap : VcpuStateSnapA Z.V (L.mem s1) σ1 := by
    refine ⟨fun v hv x hkx => ?_, fun v hv x hkx => ?_⟩
    · have halv := hVcP.vc_al hv
      have hne_r : ∀ i < 64, wa vc 16#u64 ≠ vcpuRegWA v i := fun i hi => by
        by_cases hvv : v = vc
        · subst hvv; exact hVcP.same_vcpu_ne hv (by decide) (by rw [vcpuRegOffA_val hi]; omega)
            (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; change 16 = _ at this; omega)
        · exact hVcP.disj_vcpu hvc hv (Ne.symm hvv) (by decide) (by rw [vcpuRegOffA_val hi]; omega)
      rw [mem_wr_neA hal16 (aligned_wa halv 32#u64 (by decide)) (hne_vc v hv 32#u64 (by decide) (fun _ => by decide)),
          mem_wr_neA hal16 (aligned_wa halv 40#u64 (by decide)) (hne_vc v hv 40#u64 (by decide) (fun _ => by decide)),
          mem_wr_neA hal16 (aligned_wa halv 8#u64 (by decide)) (hne_vc v hv 8#u64 (by decide) (fun _ => by decide))]
      by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkx; cases hkx
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := R6.snap.snap v hv v0 hkv0
        refine ⟨fun i hi => by
            rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
                mem_wr_neA hal16 (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (hne_r i hi)]
            exact hr0 i hi,
          by rw [L.mem_wr_same hal16, hvp0]; simp only [mk, Function.update_self, ↓reduceIte]
             cases v0.vcpuVppiMasked .vppiEventIRQ_VTimer <;> decide,
          hro0, hrm0, how0⟩
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx
        obtain ⟨hr0, hvp0, hro0, hrm0, how0⟩ := R6.snap.snap v hv x hkx
        refine ⟨fun i hi => by
            rw [show wa v ⟨BitVec.ofNat 64 (64 + 8 * i)⟩ = vcpuRegWA v i from rfl,
                mem_wr_neA hal16 (hVcP.vcPage_al (vcpuRegWA_in_vcPage hv hi)) (hne_r i hi)]
            exact hr0 i hi,
          by rw [mem_wr_neA hal16 (aligned_wa halv 16#u64 (by decide)) (hne_vc v hv 16#u64 (by decide) (fun e => absurd e hvv))]; exact hvp0,
          hro0, hrm0, how0⟩
    · by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hkx; cases hkx; exact R6.snap.mask v hv v0 hkv0
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hkx; exact R6.snap.mask v hv x hkx
  have R6_1 : VcpuRec6A st Z OS Bf s1 σ1 :=
    { snap := hSnap
      vcSym1 := fun t ht hnz => by
        rw [ht_eq t ht 3664#u64 (by decide) (by decide)] at hnz ⊢
        have hv_m := (J.vcRun.tcb t ht).resolve_left hnz
        rw [(hvc_eq _ hv_m).1]; exact R6.vcSym1 t ht hnz
      vcSym2 := fun v hv hnz => by
        rw [(hvc_eq v hv).2] at hnz ⊢
        have ht_m := (J.vcRun.vcpu v hv).resolve_left hnz
        unfold runVcpuA; rw [ht_eq _ ht_m 3672#u64 (by decide) (by decide)]; exact R6.vcSym2 v hv hnz
      vcBack := fun v hv hnz => by
        rw [(hvc_eq v hv).1] at hnz ⊢
        have ht_m := (J.vcRun.vtcb v hv).resolve_left hnz
        rw [ht_eq _ ht_m 3664#u64 (by decide) (by decide)]; exact R6.vcBack v hv hnz
      runBack := fun t ht hnz => by
        unfold runVcpuA at hnz ⊢; rw [ht_eq t ht 3672#u64 (by decide) (by decide)] at hnz ⊢
        have hv_m := (J.vcRun.run t ht).resolve_left hnz
        unfold runVcpuA at hv_m
        rw [(hvc_eq _ hv_m).2]; exact R6.runBack t ht hnz
      vcOS := R6.vcOS
      frOff := fun y hy p sz r mp ept asid va hcap => by
        rw [L.ksb_wr]; exact R6.frOff y hy p sz r mp ept asid va (by rwa [osk.capA hy] at hcap)
      frTh := R6.frTh.keepA (fun y hy => osk.capA hy) fun _ _ e => e
      userFr := R6.userFr.keepA (fun y hy => osk.capA hy)
        (fun p sz _ h => by rw [updKSc_other _ (fun e => by rw [e, hkv0] at h; cases h)]; exact h)
      bfSpec := R6.bfSpec }
  have wv : WritesIn st s s1 (VW st H.tcbs Z.Cs Z.V {b | b ∈ Ub ∧ FrBw H OS b ∧ FrCw st OS s b} (L.ksb s) (fun _ => False)) :=
    (writesIn_wr hal16).mono fun _ e => by subst e; exact Or.inr (Or.inl ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩)
  have hi : L.idleW s1 = L.idleW s := by
    unfold LawfulStore.idleW
    have h8 : layout.node.IDLE_THREAD.val = 8 := by unfold layout.node.IDLE_THREAD; rfl
    have hna8 := nodeAt_val (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide)
    unfold LawfulStore.nodeBase at hna8
    have hal := nodeAt_aligned (J.sq.nodes _ J.sr.sch.cpuCs) (by rw [h8]; decide) (by rw [h8])
    rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    have hcpu128 : (L.cpu s).val < 128 := by
      obtain ⟨nn, -, hkn, pcs⟩ := J.sr.toSchedSRN.csN; have := (pcs _).1 J.sr.sch.cpuCs; omega
    have hfit := J.sys.ent.ksw
    exact mem_wr_neA hal16 hal (fun e => hVcP.disj_ks _ ⟨vc, hvc, 16#u64, by decide, by decide, rfl⟩
      ⟨by rw [e, hna8, h8]; omega, by rw [e, hna8, h8]; unfold ksSizeA; omega⟩)
  obtain ⟨sysl1, symL1⟩ := sysL_symL_of_vwA J W wv hi (fun _ h => h.elim)
  have hZ : ({ Z with hw := Z.hw } : XSetsA) = Z := by cases Z; rfl
  have J1 := JStage3A.of_vcpuStepA J hNoSw R6 hw hHS J.j.1.ar
    (fun b hb => hw.mem_eq (J.vsOk.al b hb) (utVs_off_vcpuWrCoreA (J.toVcpuCoreA hNoSw) hb))
    hcore hvcRun hrunVcpu hEpTcb hEpBuf
    (fun v hv hd x hx => by
      have hd0 : DeadA st OS .vcpu s v := fun y hy hc => hd y hy (by rw [osk.capA hy]; exact hc)
      by_cases hvv : v = vc
      · subst hvv; rw [updKSc_same] at hx; cases hx; exact J.deadExt.vcpu v hv hd0 v0 hkv0
      · rw [updKSc_other _ (fun e => hvv (specPtr_inj e))] at hx; exact J.deadExt.vcpu v hv hd0 x hx)
    (fun t ht hd => by
      rw [ht_eq t ht 3664#u64 (by decide) (by decide)]
      exact J.deadExt.tvcpu t ht (fun y hy hc => hd y hy (by rw [osk.capA hy]; exact hc)))
    (fun v hv hd => by
      rw [(hvc_eq v hv).2]
      exact J.deadExt.vcDeadRun v hv (fun y hy hc => hd y hy (by rw [osk.capA hy]; exact hc)))
    (fun y hy u num hz => by
      have hz0 : capA st s y = .Zombie u capability.ZOMBIE_TCB num := by rwa [osk.capA hy] at hz
      have huT : u ∈ Z.T := J.tcbs ▸ J.zombieTcb y hy u num hz0
      rw [ht_eq u huT 3664#u64 (by decide) (by decide)]; exact J.zombieNoVcpu y hy u num hz0)
    (SchedValidA.of_vcpuStepA J.schedValid hHS) R6_1 sysl1 symL1
  rw [hZ] at J1
  exact ⟨J1, hNoSw⟩

/-- Lift `JStage3A` across a pure `ar.mask_irq` update to `σ.machineState.irqMasks`
(NO `SActA σ` required). -/
private theorem jstage3A_of_maskInterruptA {Rj : Set U64 → JSlotA S}
    [J7PpA st (J7A st Rj)] [J7PpKA st (J7A st Rj)] {a2 : A}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    (hAR2 : AR a2 Z.hw) (b : Bool) (irq : Fl4SpecA64.Irq) :
    let σm := { σ with machineState := { σ.machineState with
      irqMasks := Function.update σ.machineState.irqMasks irq b } }
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a2 σm m := by
  intro σm
  have hwS : WritesIn st s s (SchedStepWA (st := st) Z m σ s) := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have hj5' : J5A st Z H OS s σm m := J.j5
  have hj7' : J7A st Rj Z H OS s σm m :=
    J7PpKA.keep (st := st) Z H OS s s σ σm m J.j7 rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ _ => rfl)
  have hsr_m : SchedSRA st Z m κ s σm :=
    J.sr.stable (W := fun _ => False) ⟨rfl, rfl, fun _ _ _ => rfl⟩ (fun _ h => h.elim)
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
       fun _ _ _ _ => rfl, fun _ x hx => ⟨x, hx, rfl, rfl, rfl⟩,
       fun _ _ _ _ => rfl, fun _ y hy => ⟨y, hy⟩, fun _ y hy => ⟨y, hy, rfl⟩⟩
      (fun _ _ _ hx hy => by rw [hx] at hy; cases hy; exact Or.inl ⟨rfl, id⟩)
  have hZ : ({ Z with Q := Z.Q, R := Z.R, curOf := Z.curOf, curScOf := Z.curScOf } : XSetsA) = Z := by cases Z; rfl
  have h := JStage3A.of_schedWr (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    J (s' := s) (a' := a2) (σ' := σm) hwS
    ⟨fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ y _ h => ⟨y, h⟩)
    ⟨fun _ x h => ⟨x, h, rfl⟩, fun _ x h => ⟨x, h, List.Sublist.refl _⟩,
     fun _ x h => ⟨x, h, List.Sublist.refl _⟩, fun _ y k h => ⟨y, k, h, fun r => ⟨r, id⟩⟩,
     fun _ y h => ⟨y, h, id⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    rfl hAR2 (fun _ _ => rfl) J.bufAl J.sys J.sq J.poolOff (hZ.symm ▸ hsr_m) J.scCov
    ⟨J.ep.1, J.ep.2, J.ep.3, J.ep.4⟩ ⟨J.ntfn.1, J.ntfn.2⟩
    (by cases J.reply; constructor <;> assumption) J.bufCover
    J.idleNoFault J.mcp (by cases J.yieldRel; constructor <;> assumption)
    (J.sinv.of_spec ⟨fun _ _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by rcases J.sinv.irqN with ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩; exact ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩))
    ⟨J.sidle.f3, J.sidle.f4, J.sidle.f5, J.sidle.f6.of_eq (fun _ => rfl), J.sidle.f7, J.sidle.idleSlot, J.sidle.idleBound⟩
    J.runVcpu ⟨J.blkQ.1, J.blkQ.2⟩ J.symL
    (J.schedValid.congr rfl rfl rfl rfl rfl rfl (fun _ _ _ h => h) (fun _ x h => ⟨x, h, rfl⟩) (fun _ x h => ⟨x, h, rfl, rfl⟩))
    hj5' hj7'
  rwa [hZ] at h

/-- The VPPI mask step on the current thread's VCPU is a `DlA` step. -/
private theorem vppiBlock_dlA (ct : ObjRef) (irq : Word) : NdDlA (do
    let vcOpt ← getRunVcpu (Z := Unit) ct
    match vcOpt with
    | some vc => NonDet.when (irq = 27) do
        let v ← getVcpu vc
        let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
        setVcpu vc { v with vcpuVppiMasked := mk }
    | none => pure ()) := by
  refine NdDlA.bind (getRunVcpu_dlA _) fun o => ?_
  cases o with
  | none => exact NdDlA.pure _
  | some vc => exact NdDlA.when (NdDlA.bind (getVcpu_dlA _) fun _ => setVcpu_dlA _ _)

end exitHelpers

section vcpuExit

variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {stack : U64 → List U64} {κ : U64 → U64} {n : Nat}
  {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 800000 in
/-- **§3 VM-exit refinement (non-VPPI, pre-`syscall.finish`) on `JStage3A`**:
the pre-`syscall.finish` body of `syscall.handle_vcpu_run_exit` refines
`fl4HandleVcpuRunExit ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩` for any `stopSpec ≠ .vppi`.
Zero global `FrameMemRelA`; zero hand-rebuilt records.
`hE : CurEntryGA σ` is discharged at kernel entry via `CurEntryGA.of_cur` (as DelPpA). -/
theorem JStage3A.vcpuRunExitA {ar : machine.Arch A} (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {Clock : A → Fl4SpecA64.MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hnd : numDomains = 1) (hVMT : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hE : CurEntryGA σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hScPost : ∀ (sp : S) (ap : A) (ct stop w1 w2 w3 : U64) (s2 : S) (a2 : A) (hw2 : HwRootA)
      (σ1 σa σ2 : Fl4SpecA64.State Unit) (ss : RunStop),
      vcpu.complete_run st ar sp ap ct stop w1 w2 w3 = ok (s2, a2) →
      updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4CompleteRun (Z := Unit) (specPtr ct) ss w1.bv w2.bv w3.bv σa = ({((), σ2)}, False) → DrA σ1 σ2 →
      JStage3A st AR { Z with hw := hw2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a2 σ2 m →
      ScStateRelA st Z.C m s2 σ2 ∧
      (∃ xsc nsc, σ2.kheap σ2.curSc = some (.schedContext xsc nsc) ∧ scActive xsc = true) ∧
      sporadic.min_budget ar a2 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
      getScRefillSufficient (Z := Unit) σ2.curSc σ2.consumedTime σ2 = ({(true, σ2)}, False))
    {stop : U64} {stopSpec : RunStop} (hstop : stop.bv = stopSpec.word) (hne_vppi : stopSpec ≠ .vppi)
    (w1 w2 w3 : U64) :
    (do
      let (s1, a1) ← sched.update_timestamp st ar s a
      let ct ← sched.cur_thread st s1
      let (s2, a2) ← vcpu.complete_run st ar s1 a1 ct stop w1 w2 w3
      let (_, s3, a3) ← sched.check_budget st ar s2 a2
      ok (s3, a3)) ⦃ res =>
      ∃ hw' σ' σ1,
        fl4HandleVcpuRunExit (Z := Unit) ⟨stopSpec, w1.bv, w2.bv, w3.bv⟩ σ = ({((), σ')}, False) ∧
        updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) ∧ DrA σ1 σ' ∧
        JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) res.1 res.2 σ' m ∧
        ∃ (sp : S) (ap : A) (ct : U64) (σa : State Unit) (ss : RunStop),
          vcpu.complete_run st ar sp ap ct stop w1 w2 w3 = ok (res.1, res.2) ∧
          fl4CompleteRun (Z := Unit) (specPtr ct) ss w1.bv w2.bv w3.bv σa = ({((), σ')}, False) ⦄ := by
  have hArTs : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄ := by
    have hct : sched.cur_time st s = ok (L.curTime s) := by
      unfold sched.cur_time LawfulStore.curTime LawfulStore.nodeA
      rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _)]
    unfold sched.update_timestamp
    rw [hct, bind_ok]
    refine WP.spec_bind (hNowAR a Z.hw J.j.1.ar) ?_
    rintro ⟨now, a1⟩ hAR1
    simp only [uncurry_apply_pair]
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s _ _ _)]
    simp only [bind_ok, lift]
    refine WP.spec_bind (sched.consumed.specA _) ?_
    rintro _ rfl
    refine WP.spec_bind (sched.set_consumed.spec _ _) ?_
    rintro s2 rfl
    simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS,
      show ¬ ((1#u64 : U64) > 1#u64) from by decide, ↓reduceIte, WP.spec_ok]
    exact hAR1
  refine WP.spec_bind (J.timestampA_vcpu hNoSw hNow hClock hnd hVMT hCS hNowEq hArTs hE) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, hsp_ts, -, J1, hNoSw1, hCl1, -, -⟩
  dsimp only at J1 hCl1
  have hσ1_ct : σ1.curThread = specPtr (L.curW s1) := by
    rw [← J1.j.1.sch.cur, J1.j.1.sch.core]; exact J1.j.1.sch.curOfW _ J1.j.1.sch.cpuCs
  change (do let ct ← sched.cur_thread st s1
             let (s2, a2) ← vcpu.complete_run st ar s1 a1 ct stop w1 w2 w3
             let (_, s3, a3) ← sched.check_budget st ar s2 a2
             ok (s3, a3)) ⦃ _ ⦄
  rw [show sched.cur_thread st s1 = ok (L.curW s1) from eq_of_spec_fd (sched.cur_thread.spec s1), bind_ok]
  have hct1 : L.curW s1 ∈ Z.T := J1.sr.curT
  obtain ⟨⟨s2, a2⟩, e_cr, hw2, σ2, hsp_cr, J2, -, -, -, -, -, -, -, -⟩ :=
    spec_existsA (vcpu_complete_run_stage3A (Clock := Clock) J1 hNoSw1 hCl1 hClVm hClFlushState hClFr
      hP hAK hVR hct1 hstop w1 w2 w3)
  rw [e_cr, bind_ok]
  try simp only [uncurry_apply_pair]
  have hDr2 : DrA σ1 σ2 :=
    fl4CompleteRun_drC (specPtr (L.curW s1)) stopSpec w1.bv w2.bv w3.bv σ1 hσ1_ct.symm ((), σ2)
      (by rw [hsp_cr]; exact Set.mem_singleton _)
  obtain ⟨hSc2, ⟨xsc, nsc, hks2, hact2⟩, hmb2, hsuf2⟩ := hScPost s1 a1 (L.curW s1) stop w1 w2 w3 s2 a2 hw2 σ1 σ1 σ2 stopSpec
    e_cr hsp_ts hsp_cr hDr2 J2
  have hks2' : σ2.kheap (scNameA m (L.cscW s2)) = some (.schedContext xsc nsc) := by
    have hcw : σ2.curSc = scNameA m (L.cscW s2) := J2.j.1.sch.curScW
    rw [← hcw]; exact hks2
  refine WP.spec_bind (check_budget_sufficientJ (AR := AR) a2 J2.j.1 hSc2 hks2' hact2 hmb2 hnd hsuf2) ?_
  rintro ⟨b, s3, a3⟩ ⟨heq3, hcb_sp⟩
  have hs3 : s3 = s2 := congrArg (fun t => t.2.1) heq3
  have ha3 : a3 = a2 := congrArg (fun t => t.2.2) heq3
  rw [hs3, ha3]
  exact (WP.spec_ok (s2, a2)).2 ⟨hw2, σ2, σ1,
    fl4HandleVcpuRunExit_nonvppi_stage3A hne_vppi hsp_ts hσ1_ct hsp_cr hcb_sp, hsp_ts, hDr2, J2,
    s1, a1, L.curW s1, σ1, stopSpec, e_cr, hsp_cr⟩

set_option maxHeartbeats 1000000 in
/-- **§3 VM-exit refinement (VPPI, pre-`syscall.finish`) on `JStage3A`**:
the pre-`syscall.finish` body of `syscall.handle_vcpu_run_vppi` refines
`fl4HandleVcpuRunExit ⟨.vppi, irq_id.bv, 0, 0⟩`.
Zero global `FrameMemRelA`; zero hand-rebuilt records; zero vacuous `SActA σ`.
`hE : CurEntryGA σ` is discharged at kernel entry via `CurEntryGA.of_cur` (as DelPpA). -/
theorem JStage3A.vcpuRunVppiA {ar : machine.Arch A} (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hNoSw : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {Clock : A → Fl4SpecA64.MachineState → Prop}
    (hNow : NowAgreeA ar Clock) (hNowAR : ∀ a0 h, AR a0 h → ar.now a0 ⦃ r => AR r.2 h ⦄)
    (hClock : Clock a σ.machineState)
    (hClMask : ∀ a' ms (irq : U64) (b : Bool), Clock a' ms → ar.mask_irq a' irq b ⦃ a'' => Clock a'' ms ⦄)
    (hClVm : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
    (hClFlushState : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hnd : numDomains = 1) (hVMT : ValidMachineTimeA σ) (hCS : CounterStepA σ)
    (hNowEq : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hE : CurEntryGA σ)
    (hP : VcpuPlatAgreeA ar) (hAK : VcpuArchKeepsA ar AR) (hVR : VcpuVmRootA st ar AR)
    (hScPost : ∀ (sp : S) (ap : A) (ct stop w1 w2 w3 : U64) (s3 : S) (a3 : A) (hw3 : HwRootA)
      (σ1 σa σ3 : Fl4SpecA64.State Unit) (ss : RunStop),
      vcpu.complete_run st ar sp ap ct stop w1 w2 w3 = ok (s3, a3) →
      updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4CompleteRun (Z := Unit) (specPtr ct) ss w1.bv w2.bv w3.bv σa = ({((), σ3)}, False) → DrA σ1 σ3 →
      JStage3A st AR { Z with hw := hw3 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a3 σ3 m →
      ScStateRelA st Z.C m s3 σ3 ∧
      (∃ xsc nsc, σ3.kheap σ3.curSc = some (.schedContext xsc nsc) ∧ scActive xsc = true) ∧
      sporadic.min_budget ar a3 ⦃ mb => mb.bv = MIN_BUDGET ⦄ ∧
      getScRefillSufficient (Z := Unit) σ3.curSc σ3.consumedTime σ3 = ({(true, σ3)}, False))
    (irq_id : U64) :
    (do
      let (s1, a1) ← sched.update_timestamp st ar s a
      let ct ← sched.cur_thread st s1
      let i ← layout.tcb.RUN_VCPU
      let i1 ← lift (wa ct i)
      let v ← st.read s1 i1
      let s2 ← if v != 0#u64 then
        if irq_id = layout.irq.TIMER_ID then do
          let i2 ← lift (wa v vcpu.VPPI_MASKED)
          let masked ← st.read s1 i2
          let i3 ← lift (wa v vcpu.VPPI_MASKED)
          let i4 ← lift (masked ||| 1#u64)
          st.write s1 i3 i4
        else ok s1
      else ok s1
      let i2 ← st.cur_cpu s2
      let i3 ← layout.irq.of irq_id i2
      let a2 ← ar.mask_irq a1 i3 true
      let (s3, a3) ← vcpu.complete_run st ar s2 a2 ct fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64
      let (_, s4, a4) ← sched.check_budget st ar s3 a3
      ok (s4, a4)) ⦃ res =>
      ∃ hw' σ' σ1,
        fl4HandleVcpuRunExit (Z := Unit) ⟨.vppi, irq_id.bv, 0, 0⟩ σ = ({((), σ')}, False) ∧
        updateTimeStamp (Z := Unit) σ = ({((), σ1)}, False) ∧ DrA σ1 σ' ∧
        JStage3A st AR { Z with hw := hw' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) res.1 res.2 σ' m ∧
        ∃ (sp : S) (ap : A) (ct : U64) (σa : State Unit) (ss : RunStop),
          vcpu.complete_run st ar sp ap ct fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64 = ok (res.1, res.2) ∧
          fl4CompleteRun (Z := Unit) (specPtr ct) ss irq_id.bv (0#u64).bv (0#u64).bv σa = ({((), σ')}, False) ⦄ := by
  have hArTs : sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄ := by
    have hct : sched.cur_time st s = ok (L.curTime s) := by
      unfold sched.cur_time LawfulStore.curTime LawfulStore.nodeA
      rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_get.spec s _ _)]
    unfold sched.update_timestamp
    rw [hct, bind_ok]
    refine WP.spec_bind (hNowAR a Z.hw J.j.1.ar) ?_
    rintro ⟨now, a1⟩ hAR1
    simp only [uncurry_apply_pair]
    rw [L.cur_cpu_eq, bind_ok, eq_of_spec_fd (obj.node_set.spec s _ _ _)]
    simp only [bind_ok, lift]
    refine WP.spec_bind (sched.consumed.specA _) ?_
    rintro _ rfl
    refine WP.spec_bind (sched.set_consumed.spec _ _) ?_
    rintro s2 rfl
    simp only [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS,
      show ¬ ((1#u64 : U64) > 1#u64) from by decide, ↓reduceIte, WP.spec_ok]
    exact hAR1
  refine WP.spec_bind (J.timestampA_vcpu hNoSw hNow hClock hnd hVMT hCS hNowEq hArTs hE) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, hsp_ts, -, J1, hNoSw1, hCl1, -, -⟩
  dsimp only at J1 hCl1
  have hσ1_ct : σ1.curThread = specPtr (L.curW s1) := by
    rw [← J1.j.1.sch.cur, J1.j.1.sch.core]; exact J1.j.1.sch.curOfW _ J1.j.1.sch.cpuCs
  change (do let ct ← sched.cur_thread st s1
             let i ← layout.tcb.RUN_VCPU
             let i1 ← lift (wa ct i)
             let v ← st.read s1 i1
             let s2 ← if v != 0#u64 then
               if irq_id = layout.irq.TIMER_ID then do
                 let i2 ← lift (wa v vcpu.VPPI_MASKED)
                 let masked ← st.read s1 i2
                 let i3 ← lift (wa v vcpu.VPPI_MASKED)
                 let i4 ← lift (masked ||| 1#u64)
                 st.write s1 i3 i4
               else ok s1
             else ok s1
             let i2 ← st.cur_cpu s2
             let i3 ← layout.irq.of irq_id i2
             let a2 ← ar.mask_irq a1 i3 true
             let (s3, a3) ← vcpu.complete_run st ar s2 a2 ct fl4_abi.consts.vcpu_run_stop.VPPI irq_id 0#u64 0#u64
             let (_, s4, a4) ← sched.check_budget st ar s3 a3
             ok (s4, a4)) ⦃ _ ⦄
  rw [show sched.cur_thread st s1 = ok (L.curW s1) from eq_of_spec_fd (sched.cur_thread.spec s1), bind_ok,
      eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.RUN_VCPU.spec, bind_ok, lift_okE, bind_ok,
      show wa (L.curW s1) 3672#u64 = runVcpuA (L.curW s1) from rfl, L.read_eq, bind_ok]
  set ct := L.curW s1
  have hct1 : ct ∈ Z.T := J1.sr.curT
  obtain ⟨xct1, hkc1, -, hrv1_c⟩ := J1.j.2.1.tcb ct hct1
  have hVppiStep : (if L.mem s1 (runVcpuA ct) != 0#u64 then
        if irq_id = layout.irq.TIMER_ID then do
          let i2 ← lift (wa (L.mem s1 (runVcpuA ct)) vcpu.VPPI_MASKED)
          let masked ← st.read s1 i2
          let i3 ← lift (wa (L.mem s1 (runVcpuA ct)) vcpu.VPPI_MASKED)
          let i4 ← lift (masked ||| 1#u64)
          st.write s1 i3 i4
        else ok s1
      else ok s1) ⦃ s2 =>
      ∃ σ2,
        (do let vcOpt ← getRunVcpu (Z := Unit) (specPtr ct)
            match vcOpt with
            | some vc => NonDet.when (irq_id.bv = 27) do
                let v ← getVcpu vc
                let mk := Function.update v.vcpuVppiMasked .vppiEventIRQ_VTimer true
                setVcpu vc { v with vcpuVppiMasked := mk }
            | none => pure ()) σ1 = ({((), σ2)}, False) ∧
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar hPl.ipa)) s2 a1 σ2 m ∧
        (∀ u, σ2.schedulerAction ≠ .switchThread u) ∧
        σ2.machineState = σ1.machineState ⦄ := by
    by_cases hrv_nz : (L.mem s1 (runVcpuA ct) != 0#u64) = true
    · have hrv_ne0 : L.mem s1 (runVcpuA ct) ≠ 0#u64 := bne_iff_ne.1 hrv_nz
      rw [if_pos hrv_nz]
      set vc := L.mem s1 (runVcpuA ct)
      have hvcV : vc ∈ Z.V := (J1.vcRun.run ct hct1).resolve_left hrv_ne0
      have hrv_some : xct1.tcbExt.tcbRunVcpu = some (specPtr vc) := by rw [hrv1_c]; unfold optRefA; rw [if_neg hrv_ne0]
      by_cases htm : irq_id = layout.irq.TIMER_ID
      · have htm_bv : irq_id.bv = 27 := by rw [htm]; unfold layout.irq.TIMER_ID; rfl
        rw [if_pos htm, show vcpu.VPPI_MASKED = 16#u64 from by unfold vcpu.VPPI_MASKED; rfl,
            lift_okE, bind_ok, L.read_eq, bind_ok,
            lift_okE, bind_ok, bind_ok, L.write_eq, WP.spec_ok]
        obtain ⟨v1, hkv1, -, -⟩ := J1.j.2.1.obj vc hvcV
        obtain ⟨J2, hNoSw2⟩ := vcpu_mask_vppi_stage3A J1 hNoSw1 hvcV hkv1
        refine ⟨_, ?_, J2, hNoSw2, rfl⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_some]; dsimp only; unfold NonDet.when; rw [if_pos htm_bv]
        rw [nd_bind_oneSc (getVcpu_eqA hkv1), setVcpu_eqA hkv1]
      · have htm_nbv : ¬ (irq_id.bv = 27) := fun e => htm (u64_eq_of_bv_eqE (by rw [e]; unfold layout.irq.TIMER_ID; rfl))
        rw [if_neg htm, WP.spec_ok]
        refine ⟨σ1, ?_, J1, hNoSw1, rfl⟩
        rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_some]; dsimp only; unfold NonDet.when; rw [if_neg htm_nbv]; rfl
    · have hrv_eq0 : L.mem s1 (runVcpuA ct) = 0#u64 := by by_contra hne; exact hrv_nz (bne_iff_ne.2 hne)
      rw [if_neg hrv_nz, WP.spec_ok]
      have hrv_none : xct1.tcbExt.tcbRunVcpu = none := by rw [hrv1_c, hrv_eq0]; rfl
      refine ⟨σ1, ?_, J1, hNoSw1, rfl⟩
      rw [nd_bind_oneSc (getRunVcpu_eqA hkc1), hrv_none]; rfl
  refine WP.spec_bind hVppiStep ?_
  rintro s2 ⟨σ2, hsp_vp, J2, hNoSw2, hms2⟩
  rw [L.cur_cpu_eq, bind_ok]
  refine WP.spec_bind (layout_irq_of_totalA irq_id (L.cpu s2)) ?_
  intro irq_hw _
  refine WP.spec_bind (WP.spec_and (hAK.mask_irq a1 Z.hw irq_hw true J2.j.1.ar) (hClMask a1 σ1.machineState irq_hw true hCl1)) ?_
  rintro a2 ⟨hAR2, hCl2⟩
  set σ2m := { σ2 with machineState := { σ2.machineState with
    irqMasks := Function.update σ2.machineState.irqMasks (ucast irqLen irq_id.bv) true } }
  have J2m := jstage3A_of_maskInterruptA J2 hAR2 true (ucast irqLen irq_id.bv)
  have hCl2m : Clock a2 σ2m.machineState := hClFr a2 σ1.machineState σ2m.machineState hCl2
    (by change σ2.machineState.timeState = σ1.machineState.timeState; rw [hms2])
    (by change σ2.machineState.lastMachineTime = σ1.machineState.lastMachineTime; rw [hms2])
  have hvppi_bv : fl4_abi.consts.vcpu_run_stop.VPPI.bv = RunStop.vppi.word := by
    unfold fl4_abi.consts.vcpu_run_stop.VPPI RunStop.word; rfl
  obtain ⟨⟨s3, a3⟩, e_cr, hw3, σ3, hsp_cr, J3, -, -, -, -, -, -, -, -⟩ :=
    spec_existsA (vcpu_complete_run_stage3A (Clock := Clock) J2m hNoSw2 hCl2m hClVm hClFlushState hClFr
      hP hAK hVR hct1 hvppi_bv irq_id 0#u64 0#u64)
  rw [e_cr, bind_ok]
  try simp only [uncurry_apply_pair]
  have K1 : DlA σ1 σ2 := vppiBlock_dlA (specPtr ct) irq_id.bv σ1 ((), σ2) (by rw [hsp_vp]; exact Set.mem_singleton _)
  have K2 : DlA σ2 σ2m := dlA_eqA rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hDr3 : DrA σ1 σ3 := (DlA.toDr (dlA_trans K1 K2)).trans (fl4CompleteRun_drC (specPtr ct) RunStop.vppi irq_id.bv
    (0#u64).bv (0#u64).bv σ2m ((K1.cur.trans hσ1_ct).symm) ((), σ3) (by rw [hsp_cr]; exact Set.mem_singleton _))
  obtain ⟨hSc3, ⟨xsc, nsc, hks3, hact3⟩, hmb3, hsuf3⟩ := hScPost s2 a2 ct fl4_abi.consts.vcpu_run_stop.VPPI irq_id
    0#u64 0#u64 s3 a3 hw3 σ1 σ2m σ3 RunStop.vppi e_cr hsp_ts hsp_cr hDr3 J3
  have hks3' : σ3.kheap (scNameA m (L.cscW s3)) = some (.schedContext xsc nsc) := by
    have hcw : σ3.curSc = scNameA m (L.cscW s3) := J3.j.1.sch.curScW
    rw [← hcw]; exact hks3
  refine WP.spec_bind (check_budget_sufficientJ (AR := AR) a3 J3.j.1 hSc3 hks3' hact3 hmb3 hnd hsuf3) ?_
  rintro ⟨b, s4, a4⟩ ⟨heq4, hcb_sp⟩
  have hs4 : s4 = s3 := congrArg (fun t => t.2.1) heq4
  have ha4 : a4 = a3 := congrArg (fun t => t.2.2) heq4
  rw [hs4, ha4]
  exact (WP.spec_ok (s3, a3)).2 ⟨hw3, σ3, σ1,
    fl4HandleVcpuRunExit_vppi_stage3A hsp_ts hσ1_ct hsp_vp hsp_cr hcb_sp, hsp_ts, hDr3, J3, s2, a2, ct, σ2m, RunStop.vppi, e_cr, hsp_cr⟩

end vcpuExit

end
end Fl4ProofsA64.P3
