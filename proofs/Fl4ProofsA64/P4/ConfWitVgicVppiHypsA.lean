/-
P4 (DESIGN.md §9), AArch64 confidentiality **W13-S4: the VGIC / vPPI entry premises at the `w1` witness world (`witS` / `witSA`, root task running, no VCPU)**.

`VgicEntryHyps` / `VppiBoundEntryHyps` (the binder lists of `kernelEntry_vgicA` / `kernelEntry_vppiA`) are inhabited at `witS r wNow mt sl uw`:
the same record `wit_entryIn` as the three fault entries of `AcWitFaultE1`, the charge guard vacuous (the head refill is sufficient,
`wit_hsuf`), and the scope the `Null` handler of the root thread (`wit_faultCap`, `faultNull_spec`). The current thread has no bound VCPU, so
the handler's no-op branch (`vgicRust_noop`) is the one that runs; the scope is still required as a premise and holds by `Null`.

* `faultNull_spec2`: `faultNull_spec` at a state `σ'` with the same TCB and current thread as `τ` (the vPPI mask leaves both).
* `wv_prefix`: the budget prefix of both entries from `wit_budget_id` and `vgicPrefixA`.
* `wv_vgicHyps` (`eisr = 1`), `wv_vppiHyps` (`irq = 26`, a non-timer line below `2^irqLen`).

Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`. No [J], no [W]. New module; nothing frozen is edited.
-/
import Fl4ProofsA64.P4.AcWitFaultE1
import Fl4ProofsA64.P3.A64WitVmBHypsA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock witTm)

noncomputable section

/-- A non-timer virtual PPI line below `2^irqLen`. -/
theorem irq26_ok : (26#u64 : U64).val < 2 ^ irqLen := by
  have : (26#u64 : U64).val = 26 := rfl
  rw [this]; unfold irqLen irqBits; decide

/-- `faultNull_spec` at a state `σ'` that keeps the current thread and its TCB. -/
theorem faultNull_spec2 {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
    {ar : machine.Arch A} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {nA : U64} {m : McState} {s : S} {a : A} {τ : State Unit}
    (J : JSyscallA st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a τ m)
    {t : U64} (ht : L.curW s = t)
    (hcap : capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null) (σ' : State Unit)
    (hkh : ∀ x, τ.kheap (specPtr t) = some (.tcb x) → σ'.kheap (specPtr t) = some (.tcb x))
    (hct : σ'.curThread = τ.curThread) :
    getCap (Z := Unit) (getTcbFaultHandlerPtr σ'.curThread) σ' = ({(Cap.nullCap, σ')}, False) := by
  have ct : τ.curThread = specPtr t := by rw [← ht]; exact J.j.1.sch.curThread
  have htZ : t ∈ Z.T := ht ▸ J.sr.curT
  obtain ⟨x, hk, hs⟩ := J.j.1.st.tcb _ ((J.j.1.thT _).2 htZ)
  obtain ⟨ac, e, hrel⟩ := hs 3 (by unfold tcbSlotsA; omega)
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have ev : slotIdx t layout.tcb.SLOT_FAULT_HANDLER = slotAddrA (specPtr t) (BitVec.ofNat 64 3) := by
    rw [slotIdx_addrA, h3]
  rw [ev] at hcap
  have hrel' : CapRelA (capA st s (slotAddrA (specPtr t) (BitVec.ofNat 64 3))) ac := hrel
  rw [hcap] at hrel'
  have hac : ac = Cap.nullCap := hrel'.2.symm
  subst hac
  rw [hct, ct]
  exact getCap_tcb_eqA (hkh x hk) e

variable {r mt sl : U64} {uw : U64 → U64}
local notation "S1" => witS r wNow mt sl uw
local notation "σ1" => witSA wNow mt sl uw

/-- The exhausted-charge premise is vacuous at `w1`: the head refill is sufficient. -/
theorem wv_hChargeG (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (a : WA) :
    ChargeGuardPremA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) WClock S1 a σ1 := by
  unfold ChargeGuardPremA
  intro s1 a1 σ1' _ e _ _ _ _ _ _ _ suf
  rw [wit_hsuf O hsl e] at suf
  exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)

/-- **The budget prefix of the guest IRQ entries at `w1`**: one outcome, the store unchanged, the record at the post-state. -/
theorem wv_prefix (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) {b : Bool} {s' : BS} {a' : WA} {τ : State Unit}
    (preEq : (do let (s0, a0) ← sched.update_timestamp bst AR1 S1 a; sched.check_budget bst AR1 s0 a0) = ok (b, s', a'))
    (bspec : ((fl4UpdateTimestamp (Z := Unit)) >>= fun _ => fl4CheckBudget) σ1 = ({(b, τ)}, False)) :
    s' = S1 ∧ JSyscallA bst (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) fl4A64Platform.numNodes (J5A bst)
      (J7A bst (J7R2A bst AR1 Wit2.ar1_plat.ipa)) s' a' τ (w1MA IB 1) := by
  obtain ⟨a1, hb1, hu⟩ := wit_budget_id (c0 := .copy) (uw := uw) (mt := mt) (r := r) O hsl hr a ha
  obtain ⟨e1, e2, e3⟩ := Fl4ProofsA64.P3.Wit.RE.rich_prefix_impl hu hb1 preEq
  subst e1 e2 e3
  have I := wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha
  have pre := I.J.vgicPrefixA I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb (wv_hChargeG O hsl a)
  rw [preEq, WP.spec_ok] at pre
  obtain ⟨τ', bs', _, _, hbr⟩ := pre
  have hτ : τ' = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (bs'.symm.trans bspec)))).2
  subst hτ
  rcases hbr with ⟨-, JS⟩ | ⟨hf, -⟩
  · exact ⟨rfl, JS⟩
  · exact absurd hf (by simp)

theorem wv_vgicScope (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) :
    VgicScopeA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) S1 a σ1 1#u64 := by
  intro b s' a' τ pe bs _ _
  obtain ⟨rfl, J⟩ := wv_prefix (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha pe bs
  have hcap := wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  exact Or.inl ⟨hcap, faultNull_spec J rfl hcap⟩

theorem wv_vppiScope (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) (irq : U64) (hn : irq ≠ layout.irq.TIMER_ID) :
    VppiScopeA bst AR1 (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Wit2.ar1_plat.ipa (w1MA IB 1) S1 a σ1 irq := by
  intro b s' a' τ pe bs
  obtain ⟨rfl, J⟩ := wv_prefix (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha pe bs
  have hcap := wit_faultCap (c0 := .copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
  exact ⟨fun h => absurd h hn, fun _ _ _ _ _ => Or.inl ⟨hcap, faultNull_spec2 J rfl hcap _ (fun _ h => h) rfl⟩⟩

/-- **`VgicEntryHyps` at `w1`** (`eisr = 1`). -/
def wv_vgicHyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) :
    VgicEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
      (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) WClock S1 a σ1 witTm
      (gapViewA bst AR1 (kGuestBodyA bst AR1 S1 a (.vgic 1#u64))) 1#u64 :=
  VgicEntryHyps.ofJ (tm := witTm) O (wit_hCs O) (wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha)
    (wv_hChargeG O hsl a) (wv_vgicScope O hsl hr a ha)
    (fun _ _ _ hb _ B => Wit.RE.finishAt_ofBody O Wit2.witArchSwOf (wit_hCs O) hb B)

/-- **`VppiBoundEntryHyps` at `w1`** (`irq = 26`, a non-timer line). -/
def wv_vppiHyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ1).machineState) :
    VppiBoundEntryHyps bst AR1 (fun _ _ => True) (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U
      (w1H KB IB 1).scs (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) (w1MA IB 1) WClock S1 a σ1 witTm
      (gapViewA bst AR1 (kGuestBodyA bst AR1 S1 a (.vppi 26#u64))) 26#u64 :=
  { hPl := Wit2.ar1_plat
    Env := Wit2.ar1_faultEnv O witZA (wit_hCs O)
    hAK := Wit3.ar1_vcpuKeeps
    hirq := irq26_ok
    I := wit_entryIn (c0 := .copy) (uw := uw) (mt := mt) O hsl hr a ha
    hChargeG := wv_hChargeG O hsl a
    hscope := wv_vppiScope O hsl hr a ha 26#u64 (fun h => by
      have := congrArg UScalar.val h
      rw [Fl4ProofsA64.P0.Consts.layout.irq.TIMER_ID.val_eq] at this
      exact absurd this (by show ¬ (26 : Nat) = 27; decide))
    arch := Wit2.witArchSwOf
    P := Wit2.ar1_finPlat O
    hFin := fun _ _ _ hb _ B => Wit.RE.finishAt_ofBody O Wit2.witArchSwOf (wit_hCs O) hb B }

end

end Fl4ProofsA64.P4
