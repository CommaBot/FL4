/-
P3 (aarch64, A64 P6 guest-B, G3): **the bound-VCPU VGIC maintenance entry** (`syscall.handle_vgic_maintenance_entry` →
`vcpu.handle_vgic_maintenance`, the `vgic` guest entry of `kGuestBodyA`).

* `wordCtz_eq_bvTrailingZeros`, `vgicIdxA`: FL4's `eisr.trailing_zeros() as u64` is the spec's `wordCtz` of `eisr`
  (Fl4SpecA64.fl4VgicMaint's index).
* `setVgicFault_exactA`, `usrFault_vgicA`: `set_fault` of an indexed `VgicMaintenance` is the four fault words (type 7,
  `w0` = the index, `w1` = 1); a `UsrFaultA` for the spec's `vgicMaintenance (some idx)`.

Named premises: [S] `eisr ≠ 0` (the decode-site scope: the transfer of `vgicMaintenance none` is not proved,
`FaultOKA`). New module.
-/
import Fl4ProofsA64.P3.Stage3SysFrontA
import Fl4ProofsA64.P3.Stage3KEntryIrqBodyA
import Fl4ProofsA64.P3.Stage3KEntryBudgetSysA
import Fl4ProofsA64.P3.Stage3ChargeTmoA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The index -/

private theorem takeWhile_map_range (n : Nat) : ∀ f : Nat → Bool,
    (((List.range n).map f).takeWhile (· = false)).length = ((List.range n).find? f).getD n := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.find?_cons]
    cases h : f 0
    · simp only [List.takeWhile_cons, decide_true, ↓reduceIte, List.length_cons, Bool.false_eq_true]
      rw [List.find?_map]
      have := ih (f ∘ Nat.succ)
      simp only [Function.comp] at this ⊢
      rw [this]
      cases (List.find? (fun x => f (x + 1)) (List.range n)) <;> simp
    · simp

/-- l4v's `word_ctz` (the spec's `wordCtz`) is FL4's `bvTrailingZeros`. -/
theorem wordCtz_eq_bvTrailingZeros {w : Nat} (x : BitVec w) : wordCtz x = bvTrailingZeros x := by
  unfold wordCtz bvTrailingZeros toBl
  rw [← List.map_reverse, List.reverse_reverse]
  exact takeWhile_map_range w x.getLsbD

/-- **FL4's index** `eisr.trailing_zeros() as u64` is the spec's `ctz eisr`. -/
theorem vgicIdxA (eisr : U64) :
    ∃ i3 : U64, (do let i2 ← core.num.U64.trailing_zeros eisr
                    let i3 ← lift (UScalar.cast .U64 i2)
                    ok (i3, true) : Result (U64 × Bool)) = ok (i3, true) ∧
      i3.bv = BitVec.ofNat 64 (wordCtz eisr.bv) := by
  refine ⟨UScalar.cast .U64 (⟨BitVec.ofNat 32 (bvTrailingZeros eisr.bv)⟩ : Std.U32), ?_, ?_⟩
  · simp [core.num.U64.trailing_zeros, lift]
  · have h := Fl4ProofsA64.P0.bvTrailingZeros_le eisr.bv
    rw [wordCtz_eq_bvTrailingZeros]
    apply BitVec.eq_of_toNat_eq
    have hv : (UScalar.cast .U64 (⟨BitVec.ofNat 32 (bvTrailingZeros eisr.bv)⟩ : Std.U32)).val =
        bvTrailingZeros eisr.bv := by
      rw [UScalar.cast_val_eq]
      show (BitVec.ofNat 32 (bvTrailingZeros eisr.bv)).toNat % 2 ^ UScalarTy.U64.numBits = _
      have e64 : UScalarTy.U64.numBits = 64 := by simp [UScalarTy.numBits]
      rw [BitVec.toNat_ofNat, e64, Nat.mod_eq_of_lt (by omega : bvTrailingZeros eisr.bv < 2 ^ 32)]
      exact Nat.mod_eq_of_lt (by omega)
    show (UScalar.cast .U64 (⟨BitVec.ofNat 32 (bvTrailingZeros eisr.bv)⟩ : Std.U32)).val = _
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## The fault words -/

section faultWords
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem setVgicFault_exactA (s : S) (t idx : U64) :
    faults.set_fault st s t (.VgicMaintenance idx true) =
      ok (faultWordsA st s t fl4_abi.consts.fault.VGICMaintenance idx 1#u64 0#u64) := by
  unfold faults.set_fault faultWordsA
  simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_type.spec (st := st) s t _), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w0.wr (st := st) _ t idx), bind_ok]
  rw [eq_of_spec_fd (P1.obj.Tcb.set_fault_w1.wr (st := st) _ t 1#u64), bind_ok]
  exact eq_of_spec_fd (P1.obj.Tcb.set_fault_w2.wr _ t 0#u64)

/-- An indexed `VgicMaintenance` is a `UsrFaultA` (type 7, word 0 = the index, word 1 = 1). -/
theorem usrFault_vgicA (t idx : U64) :
    UsrFaultA st t (.VgicMaintenance idx true) fl4_abi.consts.fault.VGICMaintenance idx 1#u64 0#u64
      (.archFault (.vgicMaintenance (some idx.bv))) := by
  have e : (fl4_abi.consts.fault.VGICMaintenance : U64) = 7#u64 := by
    unfold fl4_abi.consts.fault.VGICMaintenance; rfl
  refine ⟨fun s => setVgicFault_exactA s t idx, ?_, ?_, fun _ h => by (cases h), fun _ _ _ => ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · exact ⟨e, rfl, rfl⟩

end faultWords

/-! ## The guard: FL4's reads and the spec's `fl4BoundSchedGuard` -/

theorem archThreadGet_eqSc {γ : Type} {σ : State Unit} {t : ObjRef} {x : Tcb} (f : ArchTcb → γ)
    (hk : σ.kheap t = some (.tcb x)) : archThreadGet (Z := Unit) f t σ = ({(f x.tcbArch, σ)}, False) := by
  unfold archThreadGet
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) by
    simp [Fl4Spec.NonDet.getsThe, getTcb, readObject, hk, Fl4Spec.NonDet.assertOpt]; rfl)]
  rfl

/-- **The spec's guard at a TCB**: its VCPU, and the tests. -/
theorem fl4BoundSchedGuard_eqA {τ : State Unit} {ct : ObjRef} {x : Tcb} (hk : τ.kheap ct = some (.tcb x)) :
    fl4BoundSchedGuard (Z := Unit) ct τ =
      ({((x.tcbArch.tcbVcpu, decide (x.tcbArch.tcbVcpu ≠ none ∧ ct ∉ τ.readyQueues x.tcbDomain x.tcbPriority) &&
        schedulable ct τ), τ)}, False) := by
  unfold fl4BoundSchedGuard
  have hq : getTcbQueue (Z := Unit) x.tcbDomain x.tcbPriority τ =
      ({(τ.readyQueues x.tcbDomain x.tcbPriority, τ)}, False) := by
    unfold getTcbQueue; rw [nd_gets_bindSc]; rfl
  rw [nd_bind_oneSc (archThreadGet_eqSc _ hk), nd_bind_oneSc (threadGet_eqSc _ hk),
    nd_bind_oneSc (threadGet_eqSc _ hk), nd_bind_oneSc hq, nd_gets_bindSc]
  rfl

theorem q_bit_iffSc (x : U64) : (x &&& sched.Q_QUEUED = 0#u64) ↔ x.val &&& 1 = 0 := by
  have e : sched.Q_QUEUED = 1#u64 := by unfold sched.Q_QUEUED; rfl
  rw [e]; constructor
  · intro h; have := congrArg UScalar.val h; simpa using this
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

theorem nat_and_zero (v : Nat) (hv : v < 4) (h1 : v &&& 2 = 0) (h3 : v &&& 1 = 0) : v = 0 := by
  interval_cases v <;> simp_all

/-- [J] **The `inq` word's scope**: it holds the `Q_QUEUED` and `Q_RELEASE` bits only, i.e. the word is < 4. Not derivable from `SchedQueuesInvX`, which constrains only bits 0 and 1 (FL4's `in_queues != 0` tests the whole word, the spec's guard only the ready queue). -/
def InqBitsA {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64) : Prop :=
  (L.mem s (inqA t)).val < 4

section guardA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **FL4's reads of the bound-VCPU interrupt entries' guard and the spec's**, at the current thread of the record. -/
structure BoundGuardA (st : machine.Store S) [L : LawfulStore st] (s : S) (σ : State Unit) (x : Tcb) : Prop where
  tcb : σ.kheap σ.curThread = some (.tcb x)
  ct : σ.curThread = specPtr (L.curW s)
  cur : sched.cur_thread st s = ok (L.curW s)
  bound : vcpu.bound st s (L.curW s) = ok (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64))
  sched : sched.is_schedulable st s (L.curW s) = ok (schedulable σ.curThread σ)
  inq : obj.Tcb.in_queues st (L.curW s) s = ok (L.mem s (inqA (L.curW s)))
  vcpu : (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64 ↔ x.tcbArch.tcbVcpu = none)
  vcSome : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) ≠ 0#u64 →
    x.tcbArch.tcbVcpu = some (specPtr (L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64)))
  queue : schedulable σ.curThread σ = true →
    (L.mem s (inqA (L.curW s)) = 0#u64 ↔ σ.curThread ∉ σ.readyQueues x.tcbDomain x.tcbPriority)

theorem JStage3A.boundGuardA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes J5 J7 s a σ m)
    (hb : InqBitsA st s (L.curW s)) : ∃ x, BoundGuardA st s σ x := by
  have ht : L.curW s ∈ Z.T := J.sr.curT
  have hon : L.mem s (affA (L.curW s)) = L.cpu s := J.sr.curOn
  have ct : σ.curThread = specPtr (L.curW s) := J.sr.sch.curThread
  obtain ⟨x, hkx, hvc, -⟩ := J.j.2.1.tcb _ ht
  obtain ⟨x', hkx', hd0, -, hprio⟩ := J.sr.rest.prio _ ht
  rw [hkx] at hkx'; cases hkx'
  have hkc : σ.kheap σ.curThread = some (.tcb x) := by rw [ct]; exact hkx
  refine ⟨x, hkc, ct, eq_of_spec_fd (sched.cur_thread.spec (L := L) s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq_of_spec_fd (vcpu.bound.spec (st := st) s _)
  · rw [is_schedulable_eqA, ct, schedulable_eqA J.sr.toSchedSRN ht (J.sr.relOn ht hon) J.stEqA]
  · exact eq_of_spec_fd (obj.Tcb.in_queues.spec (st := st) s _)
  · rw [hvc]; unfold optRefA; split_ifs with h <;> simp [h]
  · intro hne; rw [hvc]; unfold optRefA; rw [if_neg hne]
  · intro hsch
    rw [ct] at hsch ⊢
    have hrel : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 := by
      rw [← schedulable_eqA J.sr.toSchedSRN ht (J.sr.relOn ht hon) J.stEqA] at hsch
      simp only [decide_eq_true_eq] at hsch
      exact hsch.2.2.2
    have hq := J.sr.core.queued _ ht
    rw [hon] at hq
    have hpr : (L.mem s (prioA (L.curW s))).val < 256 := J.sr.core.prio _ ht
    have hrq := J.sr.rest.rq _ hpr
    have hxp : x.tcbPriority = BitVec.ofNat 8 (L.mem s (prioA (L.curW s))).val := by
      rw [hprio]; simp
    rw [hxp, hd0, hrq, mem_map_specPtrSc]
    rw [← hq]
    simp only [ne_eq, not_not]
    have h1 := rel_bit_iffSc _ |>.1 hrel
    have h2 := q_bit_iffSc (L.mem s (inqA (L.curW s)))
    have hv : (L.mem s (inqA (L.curW s))).val < 4 := hb
    constructor
    · intro h0
      have : (L.mem s (inqA (L.curW s))).val = 0 := by rw [h0]; rfl
      exact h2.2 (by rw [this]; rfl)
    · intro h1'
      apply UScalar.eq_of_val_eq
      have h3 := h2.1 h1'
      exact (nat_and_zero _ hv h1 h3).trans rfl

end guardA

/-! ## The budget prefix -/

/-- An insufficient head: `fl4CheckBudget` answers `false`. -/
theorem fl4CheckBudget_falseA {σ1 : State Unit} {r : Bool × State Unit}
    (spec : fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False))
    (h : r ∈ (fl4CheckBudget (Z := Unit) σ1).1) : r.1 = false := by
  unfold fl4CheckBudget at h
  rw [nd_gets_bindSc, nd_gets_bindSc, nd_bind_oneSc spec] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [nd_gets_bindSc] at h
  exact mem_bind_pureA h

theorem actOK_of_runnable {ts : ThreadState} (h : runnable ts = true) : ActivateStateOKA ts := by
  unfold ActivateStateOKA
  cases ts <;> first
    | (simp [runnable] at h; done)
    | simp_all [runnable]
    | (rename_i e; cases e; simp_all [runnable, ExtThreadState.runnable])

section prefixA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **A syscall-entry record's current thread is `schedulable`** (runnable, active SC, off the release queue). -/
theorem JSyscallA.schedulableA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m) : schedulable σ.curThread σ = true :=
  J.toJStage3A.curSchedulableA J.chargeEntryA J.running

set_option maxHeartbeats 4000000 in
/-- **The budget prefix of the bound-VCPU interrupt entries** (`update_timestamp; check_budget`, the spec's
`fl4UpdateTimestamp; fl4CheckBudget`) at the syscall-entry record. The result is a `JStage3QA` with `BodyOKA`; a sufficient
head leaves the syscall-entry record, an exhausted one (the charge) fails the handler's guard (`hChargeG`: the
exhausted-charge branch, `GuardFailA` by `chargeSteps_guardFailA`; its timeout-send branch is `chargeTimeout_guardFailA`). -/
theorem JSyscallA.vgicPrefixA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ m)
    (hvp : ∀ b, VsR (L.ksb s) (Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
    {Clock : A → MachineState → Prop} (P : NowAgreeA ar Clock) (hClock : Clock a σ.machineState)
    (hnd : numDomains = 1) (C : CounterStepA σ)
    (hNow : fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : sched.update_timestamp st ar s a ⦃ r => AR' r.2 Z.hw ⦄)
    (hmb : ∀ a', Fl4MinBudgetAgreeA ar a')
    (hChargeG : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar nA)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
          r.2.1 r.2.2 τ ∧ GuardFailA τ ⦄) :
    (do let (s1, a1) ← sched.update_timestamp st ar s a; sched.check_budget st ar s1 a1) ⦃ r => ∃ τ,
      ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(r.1, τ)}, False) ∧
      JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes nA m
        r.2.1 r.2.2 τ ∧ Sched.BodyOKA τ m ∧
      ((r.1 = true ∧ JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar nA)) r.2.1 r.2.2 τ m) ∨ (r.1 = false ∧ GuardFailA τ)) ⦄ := by
  obtain ⟨⟨s1, a1⟩, hu, σ1, e1, J1, sa1, sw1, V1, CI1, R1, Act1, Cl1, Ent1⟩ :=
    spec_existsA (J.toJStage3A.timestampA J.sact J.noSwitch hvp P hClock hnd J.validTime C J.curInv
      J.offReady J.actIdle hNow hAr)
  rw [hu, bind_ok]
  try simp only [uncurry_apply_pair]
  have fl := fl4UpdateTimestamp_fieldsA e1
  have hni1 : σ1.curSc ≠ idleScPtr → NotIdleScA m σ1.curSc := by
    rw [fl.2.1]; intro h; exact J.curScNotIdle h
  obtain ⟨b, dec, spec, off⟩ := spec_existsA (entryBudgetDecisionA J1.sr.toSchedSRN CI1 J1.sinv.mc a1 (hmb a1))
  cases b
  · have hsch : schedulable σ1.curThread σ1 = true := by
      have m1 : ((), σ1) ∈ (fl4UpdateTimestamp (Z := Unit) σ).1 := by rw [e1]; exact Set.mem_singleton _
      have T : APres (fl4UpdateTimestamp (Z := Unit)) := by
        unfold fl4UpdateTimestamp
        exact PresR.bind (doMachineOp_apres _) fun _ => APres.modify_fix _ (fun _ =>
          ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, rfl, rfl, fun _ y _ h => ⟨y, h, rfl⟩⟩)
      have K : ActKeepA σ σ1 := T σ _ m1
      rw [K.2.1]
      exact K.schedulableA J.schedulableA
    refine WP.spec_mono (hChargeG s1 a1 σ1 hu e1 J1 (Ent1 J.chargeEntryA) V1 CI1 R1 Act1 Cl1 spec) ?_
    rintro r ⟨τ, h, Q, G⟩
    refine ⟨τ, by rw [nd_bind_oneSc e1]; exact h, Q,
      bodyOKA_chargedA V1 hni1 (fl4CheckBudget_chargedA hsch spec h), Or.inr ⟨?_, G⟩⟩
    exact fl4CheckBudget_falseA spec (r := (r.1, τ)) (by rw [h]; exact Set.mem_singleton _)
  · obtain ⟨code, cb⟩ := budgetSuffA (st := st) (ar := ar) dec spec hnd
    rw [code, WP.spec_ok]
    refine ⟨σ1, by rw [nd_bind_oneSc e1]; exact cb, J1.toQA, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · obtain ⟨x0, hkx, -⟩ := J.ep.tcb _ J.sr.curT
      have hr0 : runnable x0.tcbState = true :=
        (runnable_iffA ((J.ep.at_tcb J.sr.curT hkx).st)).1 J.running
      have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
      exact ⟨⟨V1, fun y n _ _ _ => ⟨R1, off rfl R1⟩, fun hr x hx => by
          have hx' : σ.kheap σ.curThread = some (.tcb x) := by rw [← fl.2.2.2, ← fl.2.2.1]; exact hx
          have hk0 : σ.kheap σ.curThread = some (.tcb x0) := by rw [ct]; exact hkx
          rw [hk0] at hx'; cases hx'
          exact actOK_of_runnable hr0⟩,
        fun t e => absurd e (sw1 t), fun h => hni1 h,
        fun y k hk _ _ hc o ho => J1.ownerA y k hk hc o ho⟩
    · have htZ : L.curW s1 ∈ Z.T := J1.sr.curT
      have ct1 : σ1.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
      have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
      have eC : L.curW s1 = L.curW s := specPtr_inj (ct1.symm.trans (fl.2.2.1.trans ct))
      obtain ⟨x0, hkx, -⟩ := J.ep.tcb _ J.sr.curT
      have hr0 : runnable x0.tcbState = true :=
        (runnable_iffA ((J.ep.at_tcb J.sr.curT hkx).st)).1 J.running
      have hk1 : σ1.kheap (specPtr (L.curW s1)) = some (.tcb x0) := by rw [fl.2.2.2, eC]; exact hkx
      have run1 : Runnable (L.mem s1 (stA (L.curW s1))) :=
        (runnable_iffA ((J1.ep.at_tcb htZ hk1).st)).2 hr0
      have En1 := (Ent1 J.chargeEntryA).run run1
      exact
        { toJStage3A := J1
          curInv := CI1
          offOK := off rfl R1
          offReady := R1
          actIdle := Act1
          curScNotIdle := (by rw [fl.2.1]; exact J.curScNotIdle)
          validTime := V1
          sact := sa1
          act := (by rw [fl.1]; exact J.act)
          running := run1
          curSc := En1.1
          cur := ⟨En1.2.1, En1.2.2⟩ }

end prefixA

/-! ## The handler -/

section handlerA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {nA : U64} {m : McState}

/-- The fault environment is insensitive to the ghost lists and the current-thread maps. -/
theorem FaultEnvA.ghost4 (Env : FaultEnvA st ar Z) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
    (co cs : Fl4SpecA64.CoreId → ObjRef) :
    FaultEnvA st ar { Z with Q := Q, R := Rl, curOf := co, curScOf := cs } where
  hA := Env.hA
  hCs := Env.hCs
  h1 := Env.h1
  hmb := Env.hmb
  hmax := Env.hmax
  htu := Env.htu

/-- The spec side, no-op: the guard answers `false`. -/
theorem fl4VgicMaint_noop {τ : State Unit} {x : Tcb} (eisr : Word)
    (hk : τ.kheap τ.curThread = some (.tcb x))
    (hg : ¬ (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true)) :
    fl4VgicMaint (Z := Unit) eisr τ = ({((), τ)}, False) := by
  unfold fl4VgicMaint
  rw [nd_gets_bindSc, nd_bind_oneSc (fl4BoundSchedGuard_eqA hk)]
  have : (decide (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority) &&
      schedulable τ.curThread τ) = false := by
    by_cases h1 : x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority
    · have h2 : schedulable τ.curThread τ = false := by
        by_contra h2
        exact hg ⟨h1.1, h1.2, by simpa using h2⟩
      simp [h2]
    · simp [h1]
  simp only [this]
  unfold NonDet.when
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact nd_pure_applySc _ _

/-- The spec side, delivery: the guard answers `true`. -/
theorem fl4VgicMaint_deliver {τ : State Unit} {x : Tcb} (eisr : Word) (heisr : eisr ≠ 0)
    (hk : τ.kheap τ.curThread = some (.tcb x))
    (hg : x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true) :
    fl4VgicMaint (Z := Unit) eisr τ =
      (handleFault (Z := Unit) τ.curThread
        (.archFault (.vgicMaintenance (some (BitVec.ofNat 64 (wordCtz eisr))))) τ) := by
  unfold fl4VgicMaint
  rw [nd_gets_bindSc, nd_bind_oneSc (fl4BoundSchedGuard_eqA hk)]
  have : (decide (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority) &&
      schedulable τ.curThread τ) = true := by simp [hg.1, hg.2.1, hg.2.2]
  simp only [this]
  unfold NonDet.when
  simp only [↓reduceIte, if_pos heisr]

end handlerA

section handlerB
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {m : McState}

/-- Rust returns at once when the guard fails (a read of the three tests). -/
theorem vgicRust_noop {s : S} {a : A} {τ : State Unit} {x : Tcb} (eisr : U64) (G : BoundGuardA st s τ x)
    (hg : ¬ (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true)) :
    vcpu.handle_vgic_maintenance st ar s a eisr = ok (s, a) := by
  unfold vcpu.handle_vgic_maintenance
  rw [G.cur, bind_ok, G.bound, bind_ok]
  by_cases hv0 : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) = 0#u64
  · simp [hv0]
  · rw [if_neg hv0, G.sched, bind_ok]
    have hv : x.tcbArch.tcbVcpu ≠ none := fun h => hv0 (G.vcpu.2 h)
    by_cases hs : schedulable τ.curThread τ = true
    · rw [hs]
      simp only [↓reduceIte]
      rw [G.inq, bind_ok]
      have hq : τ.curThread ∈ τ.readyQueues x.tcbDomain x.tcbPriority := by
        by_contra hn
        exact hg ⟨hv, hn, hs⟩
      have hi : L.mem s (inqA (L.curW s)) ≠ 0#u64 := fun h0 => (G.queue hs).1 h0 hq
      simp [hi]
    · have : schedulable τ.curThread τ = false := by simpa using hs
      rw [this]
      simp

end handlerB

section handlerC
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {m : McState}

set_option maxHeartbeats 8000000 in
/-- **`vcpu.handle_vgic_maintenance` at the record** (module docstring): the guard's reads agree with the spec's, a
failed guard is a no-op on both sides, a passing one delivers the `VgicMaintenance` fault
(`JSyscallA.deliverFaultA`, `usrFault_vgicA`). [S] `eisr ≠ 0`; [J] `InqBitsA` (inq word < 4, not derivable from `SchedQueuesInvX` (it constrains only bits 0 and 1), needs a lead ruling), `hcase` (the handler cap's scope at the
state, as `vmFault_recFA`); the other branch of `hJ` is the exhausted charge's `GuardFailA`. -/
theorem vgicHandler_refinesA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (eisr : U64) (heisr : eisr ≠ 0#u64)
    {s : S} {a : A} {τ : State Unit}
    (JQ : JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m s a τ)
    (B : Sched.BodyOKA τ m) (hb : InqBitsA st s (L.curW s))
    (hJ : GuardFailA τ ∨ JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a τ m)
    (hcase : ∀ i3 : U64, i3.bv = BitVec.ofNat 64 (wordCtz eisr.bv) →
      FaultNullCaseA st s τ ∨ FaultRecvCaseA st E s τ ∨ FaultDonateCaseA st E s τ ∨ FaultNoDonCaseA st E s τ ∨
        FaultBlockCaseA st E s τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m
          (.VgicMaintenance i3 true) (.archFault (.vgicMaintenance (some i3.bv))) s a τ) :
    vcpu.handle_vgic_maintenance st ar s a eisr ⦃ r =>
      StepPostA (fun s2 a2 τ2 => FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s2 a2 τ2 ∧
        Sched.BodyOKA τ2 m) (fl4VgicMaint (Z := Unit) eisr.bv) τ r ⦄ := by
  obtain ⟨Q, Rl, co, cs, J⟩ := JQ
  obtain ⟨x, G⟩ := J.boundGuardA hb
  have heisr' : eisr.bv ≠ 0 := fun h => heisr (by
    apply UScalar.eq_of_val_eq
    show eisr.bv.toNat = (0#u64).bv.toNat
    rw [h]; rfl)
  by_cases hp : (x.tcbArch.tcbVcpu ≠ none ∧ τ.curThread ∉ τ.readyQueues x.tcbDomain x.tcbPriority ∧
      schedulable τ.curThread τ = true)
  · rcases hJ with hF | JS
    · exact absurd ⟨hp.2.2, hp.2.1⟩ (hF x G.tcb)
    obtain ⟨i3, hi3, hidx⟩ := vgicIdxA eisr
    have hv : L.mem s (core.num.U64.wrapping_add (L.curW s) 3664#u64) ≠ 0#u64 := fun h0 => hp.1 (G.vcpu.1 h0)
    have hiq : L.mem s (inqA (L.curW s)) = 0#u64 := (G.queue hp.2.2).2 hp.2.1
    have hne : (eisr != 0#u64) = true := by simpa using heisr
    have hr : vcpu.handle_vgic_maintenance st ar s a eisr =
        faults.handle_fault st ar s a (L.curW s) (error.Fault.VgicMaintenance i3 true) := by
      unfold vcpu.handle_vgic_maintenance
      rw [G.cur, bind_ok, G.bound, bind_ok, if_neg hv, G.sched, bind_ok, hp.2.2]
      simp only [↓reduceIte]
      rw [G.inq, bind_ok, hiq]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne]
      rw [hi3]
      simp only [bind_ok, uncurry_apply_pair]
    rw [hr]
    have D := JS.deliverFaultA hPl Env (usrFault_vgicA (L.curW s) i3) (fun _ _ => trivial) (hcase i3 hidx)
    unfold FaultDeliverA at D
    rw [G.cur, bind_ok] at D
    refine WP.spec_mono D ?_
    rintro r ⟨υ, mem, h, Bd⟩
    refine ⟨υ, ?_, h, Bd.1⟩
    rw [nd_gets_bindSc] at mem
    rw [fl4VgicMaint_deliver eisr.bv heisr' G.tcb hp, ← hidx]
    exact mem
  · rw [vgicRust_noop eisr G hp, WP.spec_ok]
    exact ⟨τ, by rw [fl4VgicMaint_noop eisr.bv G.tcb hp]; exact Set.mem_singleton _,
      ⟨stack, Q, Rl, co, cs, J⟩, B⟩

end handlerC

/-! ## The entry -/

section entryA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {Final : S → A → State Unit → Prop} {tm : A → Nat → DeadlineViewA}

/-- [S]/[J] **The VGIC entry's scope at the post-prefix state**, guarded by the run that reaches it: [J] the `inq`
word of the current thread holds only the queue bits (`InqBitsA`, < 4); [J] the handler cap's scope for the delivery
(the last disjunct is the delivery itself, for the scopes no arm covers). -/
def VgicScopeA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (nA : U64)
    (m : McState) (s : S) (a : A) (σ : State Unit) (eisr : U64) : Prop :=
  ∀ (b : Bool) (s' : S) (a' : A) (τ : State Unit),
    (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0) = ok (b, s', a') →
    ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ = ({(b, τ)}, False) →
    InqBitsA st s' (L.curW s') ∧ ∀ i3 : U64, i3.bv = BitVec.ofNat 64 (wordCtz eisr.bv) →
      FaultNullCaseA st s' τ ∨ FaultRecvCaseA st E s' τ ∨ FaultDonateCaseA st E s' τ ∨ FaultNoDonCaseA st E s' τ ∨
        FaultBlockCaseA st E s' τ ∨ FaultDeliverA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ nA m
          (.VgicMaintenance i3 true) (.archFault (.vgicMaintenance (some i3.bv))) s' a' τ

set_option maxHeartbeats 8000000 in
/-- **The VGIC entry at the record, `handle_fault` wired**: the budget prefix, the handler, `finish`. -/
theorem vgic_recFA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (eisr : U64) (heisr : eisr ≠ 0#u64) (limit : Nat)
    (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ∀ s1 a1 σ1, sched.update_timestamp st ar s a = ok (s1, a1) →
      fl4UpdateTimestamp (Z := Unit) σ = ({((), σ1)}, False) →
      JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m → ChargeEntryA st Ac s1 →
      ValidMachineTimeA σ1 → CurInvA σ1 → OffReadyA σ1 → ActIdleA σ1 → Clock a1 σ1.machineState →
      fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(false, σ1)}, False) →
      sched.check_budget st ar s1 a1 ⦃ r => ∃ τ,
        fl4CheckBudget (Z := Unit) σ1 = ({(r.1, τ)}, False) ∧
        JStage3QA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes hPl.ipa m
          r.2.1 r.2.2 τ ∧ GuardFailA τ ⦄)
    (hscope : VgicScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ eisr)
    (finish : ∀ s' a' τ, kGuestBodyA st ar s a (.vgic eisr) = ok (s', a') →
      ((), τ) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 →
      FaultRelA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s' a' τ → Sched.BodyOKA τ m →
      syscall.finish st ar s' a' ⦃ r => StepPostA Final (fl4Finish limit view) τ r ⦄) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ r =>
      StepPostA Final (fl4VgicEntryBody eisr.bv >>= fun _ => fl4Finish limit view) σ r ⦄ := by
  have pre := I.J.vgicPrefixA I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb hChargeG
  have e : syscall.handle_vgic_maintenance_entry st ar s a eisr =
      (do let (_, s', a') ← (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0)
          let (s3, a3) ← vcpu.handle_vgic_maintenance st ar s' a' eisr
          syscall.finish st ar s3 a3) := by
    unfold syscall.handle_vgic_maintenance_entry
    simp only [Std.bind_assoc, uncurry_apply_pair]
    first
      | rfl
      | (congr 1; funext x; obtain ⟨_, _⟩ := x; simp only [uncurry_apply_pair, Std.bind_assoc]
         first | rfl | (congr 1; funext y; obtain ⟨_, _, _⟩ := y; rfl))
  have e2 : kGuestBodyA st ar s a (.vgic eisr) =
      (do let (_, s', a') ← (do let (s0, a0) ← sched.update_timestamp st ar s a; sched.check_budget st ar s0 a0)
          vcpu.handle_vgic_maintenance st ar s' a' eisr) := by
    simp only [kGuestBodyA, Std.bind_assoc, uncurry_apply_pair]
    first
      | rfl
      | (congr 1; funext x; obtain ⟨_, _⟩ := x; simp only [uncurry_apply_pair, Std.bind_assoc]
         first | rfl | (congr 1; funext y; obtain ⟨_, _, _⟩ := y; rfl))
  rw [e]
  refine WP.spec_bind (reachedResultA pre) ?_
  rintro ⟨b, s', a'⟩ ⟨preEq, τ, bspec, JQ, B0, hbr⟩
  simp only [uncurry_apply_pair]
  obtain ⟨hb, hcase⟩ := hscope b s' a' τ preEq bspec
  refine WP.spec_bind (reachedResultA (vgicHandler_refinesA hPl Env eisr heisr JQ B0 hb ?_ hcase)) ?_
  · rcases hbr with ⟨-, JS⟩ | ⟨-, G⟩
    · exact Or.inr JS
    · exact Or.inl G
  rintro ⟨s3, a3⟩ ⟨hdl, τ3, mem3, R3, B3⟩
  simp only [uncurry_apply_pair]
  have hr : kGuestBodyA st ar s a (.vgic eisr) = ok (s3, a3) := by
    rw [e2, preEq]
    simp only [bind_ok, uncurry_apply_pair]
    exact hdl
  have mem0 : ((), τ3) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 := by
    unfold fl4VgicEntryBody fl4AcceptedIrqBody
    rw [← nd_bind_assocSc, nd_bind_oneSc bspec]
    exact mem3
  refine WP.spec_mono (finish s3 a3 τ3 hr mem0 R3 B3) ?_
  rintro r ⟨υ, tail, out⟩
  exact ⟨υ, mem_bindA.2 ⟨((), τ3), mem0, tail⟩, out⟩

end entryA

/-! ## The top -/

section topA
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {s : S} {a : A} {σ : State Unit} {m : McState} {Clock : A → MachineState → Prop}
  {tm : A → Nat → DeadlineViewA}

/-- **`vgic_recFA` with `finish` discharged**. -/
theorem vgic_recFinA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (eisr : U64) (heisr : eisr ≠ 0#u64)
    (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VgicScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ eisr)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vgic eisr) = ok (s', a') →
      ((), τ) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    syscall.handle_vgic_maintenance_entry st ar s a eisr ⦃ r =>
      StepPostA (KExitA st ar AR' hPl.ipa m) (fl4VgicEntryBody eisr.bv >>= fun _ => fl4Finish kLimitA view) σ r ⦄ :=
  vgic_recFA hPl Env eisr heisr kLimitA view I hChargeG hscope fun s' a' τ hr mem R B =>
    FaultRelA.finishA Env.hA hPl arch Env.hCs P R B (hFin s' a' τ hr mem B.sw)

/-- **The `vgic` guest entry at the unified top**: FL4's exported `handle_vgic_maintenance_entry` refines the spec
entry `fl4VgicEntryBody eisr` (`fl4AcceptedIrqBody fl4VgicMaint`) followed by `finish`, under the [S] scope `eisr ≠ 0`
and the `VgicScopeA`. No `hNat`: the caller of a bound-VCPU entry is not in `TS_RUNNING_VM`. -/
theorem kernelEntry_vgicA (hPl : ArchPlat ar) (Env : FaultEnvA st ar Z) (eisr : U64) (heisr : eisr ≠ 0#u64)
    (view : State Unit → Fl4TimerView)
    (I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ)
    (hscope : VgicScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ eisr)
    (arch : ArchSwFA st ar) (P : FinPlatA ar AR')
    (hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vgic eisr) = ok (s', a') →
      ((), τ) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 → SwA τ →
      FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ) :
    kCodeA st ar s a (.guest (.vgic eisr) (fl4VgicEntryBody eisr.bv)) ⦃ out =>
      StepPostA (KExitA st ar AR' hPl.ipa m)
        (kOpA (.guest (.vgic eisr) (fl4VgicEntryBody eisr.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  vgic_recFinA hPl Env eisr heisr view I hChargeG hscope arch P hFin

/-- **The premises of `kernelEntry_vgicA`** as one structure (the `*EntryHyps` pattern of `VcpuFaultEntryHyps`); its
inhabitant at a concrete world (guest-A's A1w) is the non-vacuity witness of the top. -/
structure VgicEntryHyps (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A)
    (AR AR' : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (m : McState)
    (Clock : A → MachineState → Prop) (s : S) (a : A) (σ : State Unit) (tm : A → Nat → DeadlineViewA)
    (view : State Unit → Fl4TimerView) (eisr : U64) : Type where
  hPl : ArchPlat ar
  Env : FaultEnvA st ar Z
  heisr : eisr ≠ 0#u64
  I : KEntryFaultInA st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hChargeG : ChargeGuardPremA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m Clock s a σ
  hscope : VgicScopeA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m s a σ eisr
  arch : ArchSwFA st ar
  P : FinPlatA ar AR'
  hFin : ∀ s' a' τ, kGuestBodyA st ar s a (.vgic eisr) = ok (s', a') →
    ((), τ) ∈ (fl4VgicEntryBody (Z := Unit) eisr.bv σ).1 → SwA τ →
    FinishAtA st ar AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ m tm view hPl s' a' τ

/-- The premises give `kernelEntry_vgicA`'s conclusion. -/
theorem VgicEntryHyps.concl {eisr : U64} {view : State Unit → Fl4TimerView}
    (h : VgicEntryHyps st ar AR AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ m Clock s a σ tm view eisr) :
    kCodeA st ar s a (.guest (.vgic eisr) (fl4VgicEntryBody eisr.bv)) ⦃ out =>
      StepPostA (KExitA st ar AR' h.hPl.ipa m)
        (kOpA (.guest (.vgic eisr) (fl4VgicEntryBody eisr.bv)) >>= fun _ => fl4Finish kLimitA view) σ out ⦄ :=
  kernelEntry_vgicA h.hPl h.Env eisr h.heisr view h.I h.hChargeG h.hscope h.arch h.P h.hFin

end topA

end

end Fl4ProofsA64.P3
