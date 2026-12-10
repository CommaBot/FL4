/-
P3 (aarch64, A64 P6 guest-A, Wave-12 slot 5, Phase 5a): **the interrupt top at a `runningVM` current thread: whole-record witness.**

`rwvm3_enter` (`P3/A64WitRichVm3A`) puts `w1r` at the guest-run state `rwvm4S` (root TCB current and `TS_RUNNING_VM`, `RUN_VCPU = vb`,
action `resumeCurThread`, live SC). This module instantiates **`kernelEntryIrq_recVmGA`** (`P3/Stage3KEntryIrqVmA`) there, at the same
state with line `wIrq` unmasked (`rwvmiS`):

* `rwvmi_enter`: `rwvm3_enter` with the two store facts `hvp` needs (`ksb` kept, `cpu` the node-0 one);
* `rwvmi_chargeEntry`: `ChargeEntryVmA` at the guest-run store (`ChargeEntryA.ofVmExitA` without `nvm`);
* `rwvmi_hsuf`, `rwvmi_budgetId`, `rwvmi_line`, `rwvmi_orc`: the budget prefix is the identity on the store (sufficient head), the accepted
  line is `IRQ_RESERVED`, the oracle yields it;
* `rwvmi_top`: the premises of `kernelEntryIrq_recVmGA` and its conclusion (`StepPostA (KExitA …)`).

Hypotheses: those of `rich_J` (`hsl`, `hr`), the arch clock at the entry, the IRQ oracle `hL` (the witness world `OpaqueWIrqA`).
Named premises: [P] `OpaqueWA`. The exhausted-budget plug-in is vacuous here (the head refill is sufficient). New module; no existing
statement changed. Honest scope: this is a witness of binder satisfiability at a `runningVM` current thread, not reachability from `w1r`.
-/
import Fl4ProofsA64.P3.A64WitRichVm4A
import Fl4ProofsA64.P3.A64WitIrqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RE
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.OuterEntry
  Fl4ProofsA64.P3.Wit Fl4Spec Fl4SpecA64

noncomputable section
open Classical

open Fl4ProofsA64.P3.Wit2 (WA AR1 WClock OpaqueWA)

set_option quotPrecheck false
local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw
local notation "IA" => (IB : U64).val
local notation "IE" => (IB : U64).val + 1 * 8192
local notation "κr" => w1SchedScCoreA IB
local notation "Mr" => richMA IB 1
local notation "ipa" => Wit2.ar1_plat.ipa
local notation "S2" => richWS c0 1 r wNow mt sl uw

/-- **The guest-run interrupt state**: `rwvm4S` with line `wIrq` unmasked. -/
def rwvmiS (c0 : WitMsg) (mt sl : U64) (uw : U64 → U64) (a0 a2 : U64) : Fl4SpecA64.State Unit :=
  { rwvm4S c0 mt sl uw a0 a2 with
    machineState := irqUnmaskedMsA (rwvm4S c0 mt sl uw a0 a2).machineState wIrq }

/-! ## `hEnt`: the charge entry facts at a guest-run current thread -/

section charge
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`ChargeEntryVmA` at a current thread that may be `TS_RUNNING_VM`** (`ChargeEntryA.ofVmExitA` without `nvm`). -/
theorem rwvmi_chargeVm
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ Fl4SpecA64.fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (act : σ.schedulerAction = .resumeCurThread) {x : Fl4SpecA64.Tcb} (hx : σ.kheap σ.curThread = some (.tcb x))
    (hsc : x.tcbSchedContext = some σ.curSc) (hnr : σ.curThread ∉ σ.releaseQueue) : ChargeEntryVmA st Ac s := by
  have Y := J.yieldQueueA
  have actW : L.actionW s = 0#u64 := by
    have h := J.sr.sch.act
    rw [act] at h
    unfold actOfA at h
    by_cases h0 : L.actionW s = 0#u64
    · exact h0
    · rw [if_neg h0] at h
      by_cases h1 : L.actionW s = 1#u64
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h; cases h
  have ht := Y.sched.curT
  have hcur := Y.sched.sch.curThread
  obtain ⟨x', kx, ex⟩ := Y.sched.sch.tcb (L.curW s) ht
  have kx' : σ.kheap σ.curThread = some (.tcb x') := by rw [hcur]; exact kx
  rw [hx] at kx'
  obtain rfl := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj kx')
  have hx2 := hsc
  rw [ex] at hx2
  have nz : L.mem s (scA (L.curW s)) ≠ 0#u64 := by
    intro e; rw [optScA, if_pos e] at hx2; cases hx2
  have hs : σ.curSc = scRenA m (L.mem s (scA (L.curW s))) := by
    rw [optScA, if_neg nz] at hx2; exact (Option.some.inj hx2).symm
  have wC : L.mem s (scA (L.curW s)) ∈ Z.C := Y.sched.rest.scMem _ ht nz
  have hcs : σ.curSc = scRenA m (L.cscW s) := by
    have := Y.sched.sch
    rw [← this.csc, this.core]; exact this.curScOfW _ this.cpuCs
  have hcw : L.cscW s = L.mem s (scA (L.curW s)) := Y.sched.scp.inj _ Y.sched.cscC _ wC (hcs.symm.trans hs)
  exact ⟨actW, by rw [hcw]; exact J.curSc_act actW nz, fun _ => ⟨fun _ => hcw,
    Y.sched.relCur.2 (by rw [← hcur]; exact hnr), nz⟩⟩

end charge

/-! ## The entry with the store facts `hvp` needs -/

/-- **`rwvm3_enter` with `ksb` kept and `cpu` at node 0** (the proof of `rwvm3_enter`, with the extra conjuncts). -/
theorem rwvmi_enter (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : Wit3.WClock' a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA),
      JStage3A bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
        (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
        Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s' a'
        (rwvm4S c0 mt sl uw a0 a2) Mr ∧
      Wit3.WClock' a' (σ2).machineState ∧ bL.ksb s' = KB ∧ bL.cpu s' = 0#u64 := by
  have J0 := rich_J (c0 := c0) (mt := mt) (uw := uw) O hsl hr a
  have hNoSw := J0.noSwitch
  have hct : bwv RTb ∈ (richWZA KB IB 1).T := rtMem1
  have hvc : bwv VBn ∈ (richWZA KB IB 1).V := Or.inl rfl
  obtain ⟨J1, hNoSw1⟩ := rwvm2_unbind_stage3A J0.toJStage3EntryA.toJStage3A hNoSw J0.sact hct hvc
    rwvm3_hbind rwvm3_hback rwvm3_hkt0 rwvm3_hkv0
  have J1' : JStage3A bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) (rwvmUbS (richWS c0 1 r wNow mt sl uw)) a
      (rwvm2S (σ2) (witTcbRA c0) vcpuBA) Mr := J1
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W1⟩ := J7A.unp J1'.j7
  have hVcP := J1'.vcPlacedA W1
  have hkv0 := rwvm2_hkv0 (σ2) (witTcbRA c0) vcpuBA
  have hkt0 := rwvm2_hkt0 (σ2) (witTcbRA c0) vcpuBA
  have e_rc0 := rwvm_hrc0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_tv0 := rwvm_htv0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_rv0 := rwvm_hrv0 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_sc := rwvm_hsc (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_rm := rwvm_hrm (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_iq := rwvm_hiq (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_nr := rwvm_hNotRel (c0 := c0) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have e_live := rwvm2_hvc_live (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  have hP := vcpu_enter_run_vm_stage3A (nA := ipa) (ar := AR1) J1' hNoSw1 J1'.vcpuRec6A rwvm3_s2root hVcP
    (vc := bwv VBn) (ct := bwv RTb) (v_tcb := bwv RTb) (a0 := a0) (a2 := a2) hvc hct hct
    e_rc0 e_tv0 e_rv0 ha2 e_live e_sc e_rm e_iq e_nr hkv0 hkt0 (rwvm2_hrun0 (c0 := c0))
  have hclk := rwvm3_prog_clock (ms := (σ2).machineState) (rwvmUbS (richWS c0 1 r wNow mt sl uw)) a (bwv VBn) (bwv RTb)
    (bwv RTb) a0 a2 ha
  have hP' := WP.spec_and hP hclk
  obtain ⟨⟨s10, a4⟩, hprog, ⟨σ', hsp, -, J2, -, -, -, hks, -, -⟩, hcl⟩ := spec_ex_fd hP'
  have heval := rwvm3_spec_eval J1' hct hkv0 hkt0 e_sc e_rm e_nr (a0 := a0) (a2 := a2)
  have hσ : σ' = rwvm3S10 (rwvm2S (σ2) (witTcbRA c0) vcpuBA) (bwv VBn) (bwv RTb)
      { witTcbRA c0 with tcbArch := { (witTcbRA c0).tcbArch with tcbVcpu := none } }
      { vcpuBA with vcpuTcb := none } a0 a2 := by
    have := hsp.symm.trans heval
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj this).1)).2
  have hcpu : bL.cpu s10 = 0#u64 := by
    have h0 := rich_hCs O (bL.cpu s10) J2.sq.cur
    exact UScalar.eq_of_val_eq (by have := h0; rw [O.nodes] at this; simp; omega)
  have J2' : JStage3A bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s10 a4
      (rwvm3S10 (rwvm2S (σ2) (witTcbRA c0) vcpuBA) (bwv VBn) (bwv RTb)
        { witTcbRA c0 with tcbArch := { (witTcbRA c0).tcbArch with tcbVcpu := none } }
        { vcpuBA with vcpuTcb := none } a0 a2) Mr := by rw [← hσ]; exact J2
  exact ⟨s10, a4, J2', hcl, by rw [hks]; rfl, hcpu⟩

/-! ## The budget prefix is the identity (sufficient head) -/

section budgetG
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **The interrupt entry's budget prefix is the identity** at a guest-run current thread (`JSyscallA.budgetOkIdA` with
`JSyscallA.checkBudgetIdA`, on `JStage3A` with `timestampVmA`). -/
theorem rwvmi_budgetIdG
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ Fl4SpecA64.fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (V : ValidMachineTimeA σ) (C : CounterStepA σ) (CI : CurInvA σ) (R : OffReadyA σ)
    (Act : ActIdleA σ) (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hT : (L.curTime s).bv = rawNextA σ.machineState)
    (hsuf : ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False))
    (hwr : ∀ b, L.wr s b (L.mem s b) = s) :
    ∃ a1, sched.update_timestamp st ar s a = ok (s, a1) ∧ sched.check_budget st ar s a1 = ok (true, s, a1) ∧
      ∀ σ1, fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
        fl4CheckBudget (Z := Unit) σ1 = ({(true, σ1)}, False) := by
  have E0 := J.yieldQueueA
  have hw := update_timestamp_wordsA E0.sched.toSchedSRN a P hClock
  obtain ⟨⟨s1, a1⟩, e1, now0, hn, -, hs⟩ := spec_existsA hw
  have hnow0 : now0 = L.curTime s := UScalar.eq_of_val_eq (congrArg BitVec.toNat (hn.trans hT.symm))
  have hs1 : s1 = s := by
    have hs' : s1 = L.wr (L.wr s (L.nodeA s layout.node.CUR_TIME) now0) (L.nodeA s layout.node.CONSUMED)
        (core.num.U64.wrapping_add (L.mem s (L.nodeA s layout.node.CONSUMED))
          (core.num.U64.wrapping_sub now0 (L.curTime s))) := hs
    have z : core.num.U64.wrapping_sub now0 (L.curTime s) = 0#u64 := by
      rw [hnow0]
      have hx : (L.curTime s).val < U64.size := by
        have := (L.curTime s).bv.isLt
        simpa [U64.size_def, U64.numBits] using this
      have e : ∀ x c : Nat, x < c → (x + (c - x)) % c = 0 := fun x c h => by
        rw [Nat.add_sub_cancel' (Nat.le_of_lt h)]; exact Nat.mod_self c
      exact UScalar.eq_of_val_eq (by
        simp [core.num.U64.wrapping_sub_val_eq]
        exact e _ _ hx)
    rw [hs', z, SFF.wadd0', hnow0]
    have h1 : L.wr s (L.nodeA s layout.node.CUR_TIME) (L.curTime s) = s := hwr _
    rw [h1]
    exact hwr _
  rw [hs1] at e1
  have ts := J.timestampVmA hvp P hClock hnd V C CI R Act hNow hAr
  obtain ⟨⟨s2, a2⟩, e2, σ1, e1σ, J1, -, V1, CI1, R1, Act1, Cl1, -, -⟩ := spec_existsA ts
  have eq2 : (s2, a2) = (s, a1) := ok_inj_ff (e2.symm.trans e1)
  obtain ⟨hs2, ha2⟩ := Prod.mk.inj eq2
  obtain ⟨b, dec, spec, off⟩ := spec_existsA
    (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a2 (hmb a2))
  have hb : b = true := by
    have h := hsuf σ1 e1σ
    rw [spec] at h
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).1
  subst hb
  rw [hs2, ha2] at dec
  obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
  refine ⟨a1, e1, code, fun σ1' h => ?_⟩
  have : σ1' = σ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (h.symm.trans e1σ)))).2
  subst this
  exact cb

end budgetG

/-! ## The sufficient head, the accepted line, the oracle -/

theorem rwvmi_hsuf (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {a0 a2 : U64} {σ1 : Fl4SpecA64.State Unit}
    (e : Fl4SpecA64.fl4UpdateTimestamp (Z := Unit) (rwvmiS c0 mt sl uw a0 a2) = ({((), σ1)}, False)) :
    Fl4SpecA64.fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False) := by
  have eτ := Sched.fl4UpdateTimestamp_eqA (rwvmiS c0 mt sl uw a0 a2)
  rw [e] at eτ
  have h : σ1 = Fl4SpecA64.fl4TimestampState (Sched.rawNextA (rwvmiS c0 mt sl uw a0 a2).machineState)
      { rwvmiS c0 mt sl uw a0 a2 with machineState := Sched.rawStateA (rwvmiS c0 mt sl uw a0 a2).machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have hk0 : (σ2).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) :=
    (Function.update_of_ne sc_ne_rt _ _).trans (rich_sc_k layA layK lay1)
  have n1 : specPtr (bwv SCb) ≠ specPtr (bwv VBn) := fun e => by
    rw [e, rwvm3_hkv0 (c0 := c0) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at hk0; cases hk0
  have n2 : specPtr (bwv SCb) ≠ specPtr (bwv RTb) := fun e => by
    rw [e, rwvm3_hkt0 (c0 := c0) (now := wNow) (mt := mt) (sl := sl) (uw := uw)] at hk0; cases hk0
  have hk : σ1.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
    rw [h]
    exact (rwvm4_ko (c0 := c0) (mt := mt) (sl := sl) (uw := uw) (a0 := a0) (a2 := a2) n1 n2).trans hk0
  have hcs : σ1.curSc = specPtr (bwv SCb) := by rw [h]; rfl
  have hu : σ1.consumedTime = 0 := by
    rw [h]
    show (σ2).consumedTime + (wTick - wNow.bv) = 0
    show (0 : Fl4SpecA64.Ticks) + (wTick - wTick) = 0
    simp
  rw [hcs, hu, Sched.fl4GetScRefillSufficient_eqA hk (by simp [rootScA]) 0]
  have hmin := O.hag
  simp [Fl4SpecA64.fl4RefillSufficient, Fl4SpecA64.refillCapacity, Fl4SpecA64.refillHd, rootScA, hmin, hsl, Fl4SpecA64.the]

/-- **The accepted line is not inactive** at any store whose record `J` is at the guest-run interrupt state. -/
theorem rwvmi_line {s : BS} {a : WA} {a0 a2 : U64}
    (J : JStage3A bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s a (rwvmiS c0 mt sl uw a0 a2) Mr) :
    IrqLineBaseA bst s wIrq := by
  have hi : wIrq.val < 5376 := by decide
  have e := J.j.1.irq.st wIrq hi
  have e0 : (rwvmiS c0 mt sl uw a0 a2).interruptStates (BitVec.ofNat 13 wIrq.val) = .irqReserved := by
    show irqStOfA (Fl4ProofsA64.P1.W7.R.ST.BootWit.irqW (BitVec.ofNat 13 wIrq.val).toNat) = .irqReserved
    first | decide | simp [irqStOfA, Fl4ProofsA64.P1.W7.R.ST.BootWit.irqW, wIrq]
  rw [e0] at e
  refine ⟨by decide, fun _ hz => ?_, fun _ h3 => ?_⟩
  · rw [hz] at e
    simp [irqStOfA] at e
  · rw [wit_id]
    intro h
    have := ok_inj_ff h
    revert this
    decide

/-- **The accepted interrupt is the oracle's** at the state the budget prefix reaches. -/
theorem rwvmi_orc (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) {a0 a2 : U64} {σ1 : Fl4SpecA64.State Unit}
    (e1σ : fl4UpdateTimestamp (Z := Unit) (rwvmiS c0 mt sl uw a0 a2) = ({((), σ1)}, False)) : OracleIrqA wIrq σ1 := by
  refine ⟨hL _, ?_⟩
  have eτ := Sched.fl4UpdateTimestamp_eqA (rwvmiS c0 mt sl uw a0 a2)
  rw [e1σ] at eτ
  have h : σ1 = fl4TimestampState (Sched.rawNextA (rwvmiS c0 mt sl uw a0 a2).machineState)
      { rwvmiS c0 mt sl uw a0 a2 with machineState := Sched.rawStateA (rwvmiS c0 mt sl uw a0 a2).machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  rw [h]
  simp [fl4TimestampState, Sched.rawStateA, rwvmiS, irqUnmaskedMsA]
  exact Function.update_self ..

/-! ## The top -/

set_option maxHeartbeats 4000000 in
/-- **`kernelEntryIrq_recVmGA` at a guest-run current thread** (E12, whole-record): every premise is satisfied at the record
`J` of `rwvm3_enter` with line `wIrq` unmasked (`rwvmiS`), and the conclusion `StepPostA (KExitA …)` follows. The exhausted-budget
plug-in is vacuous (the head refill is sufficient). Not a reachability claim. [P] `OpaqueWA`, the oracle `hL`. -/
theorem rwvmi_top (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (a0 a2 : U64) (ha2 : a2.bv &&& ~~~Fl4SpecA64.smAll = 0) :
    ∃ (s' : BS) (a' : WA),
      kCodeA bst AR1 s' a' (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
        StepPostA (KExitA bst AR1 (fun _ _ => True) ipa Mr)
          (fl4CallKernel kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 s' a' (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false))))
            false .interrupt)
          (rwvmiS c0 mt sl uw a0 a2) out ⦄ := by
  have ha' : Wit3.WClock' a (σ2).machineState := by unfold Wit3.WClock'; exact ⟨by rw [ha], by rw [ha]⟩
  obtain ⟨s', a', J2, hCl, hks, hcpu⟩ := rwvmi_enter (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha' a0 a2 ha2
  have en := rwvm4_en (c0 := c0) (mt := mt) (sl := sl) (uw := uw) O hsl hr a a0 a2
  have J0 := rich_J (c0 := c0) (mt := mt) (uw := uw) O hsl hr a
  have JI : JStage3A bst (fun _ _ => True) (richWZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb}) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s' a' (rwvmiS c0 mt sl uw a0 a2) Mr :=
    J2.of_machA (a2 := a') trivial (irqUnmaskedMsA (rwvm4S c0 mt sl uw a0 a2).machineState wIrq) rfl
  have hvp : ∀ b, VsR (bL.ksb s') (w1Pp ∪ richTbS) b → Aligned b ∧ ¬ PPW bst s' b := by
    intro b hb
    have hk : bL.ksb s' = bL.ksb S2 := hks.trans rfl
    rw [hk] at hb
    obtain ⟨h1, h2⟩ := rich_hvp (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) b hb
    exact ⟨h1, fun h => h2 (PPW.of hk (hcpu.trans (RP.cpu2 (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)).symm) h)⟩
  have enI : VcpuEntryA (rwvmiS c0 mt sl uw a0 a2) Mr :=
    { curInv := { tcb := en.curInv.tcb, sc := en.curInv.sc, active := en.curInv.active, notRel := en.curInv.notRel }
      offReady := fun y n h => en.offReady y n h
      actIdle := ⟨en.actIdle.1, en.actIdle.2⟩
      curScNotIdle := fun h => en.curScNotIdle h
      ctAct := fun x hx => en.ctAct x hx
      act := rfl
      ctRun := fun x hx => en.ctRun x hx }
  have noSw : ∀ u, (rwvmiS c0 mt sl uw a0 a2).schedulerAction ≠ .switchThread u := fun u e => by cases e
  have V : ValidMachineTimeA (rwvmiS c0 mt sl uw a0 a2) := J0.validTime
  have C : CounterStepA (rwvmiS c0 mt sl uw a0 a2) := BitVec.le_refl _
  have hNow : fl4ReadRawCounter (rwvmiS c0 mt sl uw a0 a2).machineState = getCurrentTime (rwvmiS c0 mt sl uw a0 a2).machineState :=
    O.hNow _ rfl
  have hAr : sched.update_timestamp bst AR1 s' a' ⦃ r => (fun _ _ => True) r.2 (richWZA KB IB 1).hw ⦄ :=
    WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a' bstTotal Wit2.ar1_total) fun _ _ => trivial
  have hClk : Wit3.WClock' a' (rwvmiS c0 mt sl uw a0 a2).machineState := hCl
  have hEnt : ChargeEntryVmA bst (richH KB IB 1).scs s' := by
    obtain ⟨t, ht, hsc, -⟩ := enI.curInv.tcb
    exact rwvmi_chargeVm JI rfl ht hsc enI.curInv.notRel
  have hsuf := fun {σ1} (e : fl4UpdateTimestamp (Z := Unit) (rwvmiS c0 mt sl uw a0 a2) = ({((), σ1)}, False)) =>
    rwvmi_hsuf (c0 := c0) (mt := mt) (sl := sl) (uw := uw) O hsl e
  have BId := rwvmi_budgetIdG (AR' := fun _ _ => True) JI noSw hvp Wit3.ar1_now' hClk O.nd V C enI.curInv enI.offReady enI.actIdle hNow hAr
    (Wit2.ar1_fl4MinBudget O) ((JI.sr.sch.time).symm.trans rfl) (fun _ e => hsuf e) (fun b => bwr_self _ b)
  obtain ⟨a1, e1, ecb, cbσ⟩ := BId
  refine ⟨s', a', ?_⟩
  rw [fl4CallKernel_interruptA]
  exact kernelEntry_recGA Wit2.ar1_total Wit2.ar1_plat Wit2.witArchSwOf (rich_hCs O) (Wit2.ar1_finPlat O) s' a' _
    (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) trivial
    (interruptBodyVmA Wit2.ar1_total Wit2.ar1_plat ⟨Wit2.ar1_irqArch O, O.maxIRQ⟩ O.nodes (rich_hCs O) rfl
      (Wit2.ar1_fl4MinBudget O) O.hag O.max (Wit2.ar1_faultEnv (st := bst) O (richWZA KB IB 1) (rich_hCs O)).htu O.v2 wIrq JI
      noSw hvp Wit3.ar1_now' hClk O.nd V C enI.curInv enI.offReady enI.actIdle hNow hAr hEnt enI.curScNotIdle
      (fun _ => enI.ctAct)
      (fun σ1 e suf => by
        rw [hsuf e] at suf
        exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
      (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
        rw [hsuf e] at suf
        exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
      (fun b s'' a'' τ eb ebs => by
        have hb : (do let (s0, a0) ← sched.update_timestamp bst AR1 s' a'
                      sched.check_budget bst AR1 s0 a0) = ok (true, s', a1) := by
          simp only [e1, bind_ok, uncurry_apply_pair]; exact ecb
        have e := ok_inj_ff (eb.symm.trans hb)
        have hs : s'' = s' := congrArg (fun p => p.2.1) e
        subst hs
        exact rwvmi_line JI)
      wit_hres
      (fun b s'' a'' τ eb ebs => by
        have eX := Sched.fl4UpdateTimestamp_eqA (rwvmiS c0 mt sl uw a0 a2)
        rw [nd_bind_oneSc eX, cbσ _ eX] at ebs
        have hτ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst ebs))).2
        subst hτ
        exact rwvmi_orc hL eX))
    (Wit2.wit2b_hGapA (st := bst) (AR' := fun _ _ => True) (m := Mr) O Wit2.witArchSwOf (rich_hCs O) s' a' _
      (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))

end

end Fl4ProofsA64.P3.Wit.RE
