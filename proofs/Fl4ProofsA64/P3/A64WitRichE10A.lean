/-
P3 (aarch64, A64 P7, line `rich`, E10): **the guest-B entry hypotheses at `w1r` (cur = root, bound to `vb`), modulo `hFin`.**

The pre-state hypotheses of `VcpuFaultEntryHyps.ofJ` / `VgicEntryHyps.ofJ` / `VppiBoundEntryHyps.ofJ` (`P3/A64WitVmBHypsA`)
at the post-`schedule` rich state `richWS c0 …` (`P3/A64WitRichPostA`), with the model arch `AR1` and the clock `WClock`:
the entry record `I` (`rich_entryIn`: `JSyscallA` from `rich_syscallAG`, `hvp`, the counter), the charge premises
(`rich_hCharge`, `rich_hChargeG`: the head refill is sufficient, so the exhausted branch is vacuous) and the scopes
(`rich_vcpuScope`, `rich_vgicScope`, `rich_vppiScope`: the root thread's fault handler is `Null`, `FaultNullCaseA`).

**Modulo `hFin`.** `*_hyps_but_hFin` are *not* end-to-end witnesses: `hFin` stays a binder. It needs the post-body facts
`Sched.BodyOKA` (`validTime`, `budget`, `ctAct`, `scNotIdle`, `owner`) from a concrete evaluation of `kGuestBodyA` for each of
the three bodies (about 900–1,200 lines; no `w1` precedent: `w1`'s `hGap` comes from the entry body proof itself).

Named premises: [P] `OpaqueWA`. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichPostA
import Fl4ProofsA64.P3.A64WitVmBHypsA
import Fl4ProofsA64.P3.A64Wit2BudgetA
import Fl4ProofsA64.P3.A64Wit2EntryA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.RE
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section
open Classical

open Fl4ProofsA64.P3.Wit2 (WA AR1 WClock OpaqueWA)

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r wNow mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 wNow mt sl uw

/-! ## `hvp` -/

theorem rich_hvp : ∀ b, VsR (bL.ksb S2) (w1Pp ∪ richTbS) b → Aligned b ∧ ¬ PPW bst S2 b := by
  intro b hb
  have vW : (wa (bL.ksb S2) layout.ks.WORK_UNITS).val = KBn + 40 := by
    have oW : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
    rw [RP.ksb2, wa_valm, kbv, oW]
    exact Nat.mod_eq_of_lt (by norm_num)
  have vN : ∀ o : U64, o.val = 48 ∨ o.val = 40 → o.val < 4288 →
      (bL.nodeA S2 o).val = KBn + 223488 + o.val := by
    intro o _ ho
    have v := RP.nodeV (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := o) (by simp) ho
    show (bL.nodeAt S2 (bL.cpu S2) o).val = _
    rw [RP.cpu2, RP.nodeAt21, v]
    simp
  have vT := vN layout.node.CUR_TIME (Or.inl (by simp [layout.node.CUR_TIME])) (by simp [layout.node.CUR_TIME])
  have vC := vN layout.node.CONSUMED (Or.inr (by simp [layout.node.CONSUMED])) (by simp [layout.node.CONSUMED])
  have oT : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]
  have oC : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  rw [oT] at vT
  rw [oC] at vC
  have npp : ∀ x : U64, x.val ≠ KBn + 40 → x.val ≠ KBn + 223488 + 48 → x.val ≠ KBn + 223488 + 40 →
      ¬ PPW bst S2 x := by
    rintro x h1 h2 h3 (e | e | e)
    · exact h1 (e ▸ vW)
    · exact h2 (e ▸ vT)
    · exact h3 (e ▸ vC)
  rcases hb with ⟨p, hp, o, ho, h8, e⟩ | ⟨o, h1, h2, h8, e⟩
  · have pv : p.val = PLb ∨ p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b ∨ p.val = HWn ∨ p.val = H1n := by
      simp only [w1Tb, richTbS, w1Pp, Set.mem_union, Set.mem_setOf_eq] at hp
      omega
    have bv : b.val = p.val + o.val := by
      rw [e, wa_valm]
      exact Nat.mod_eq_of_lt (by rcases pv with h | h | h | h | h | h | h <;> omega)
    refine ⟨?_, npp b ?_ ?_ ?_⟩
    · show b.val % 8 = 0
      rw [bv]; rcases pv with h | h | h | h | h | h | h <;> omega
    all_goals (rw [bv]; rcases pv with h | h | h | h | h | h | h <;> omega)
  · have bv : b.val = KBn + o.val := by
      rw [e, wa_valm, RP.ksb2, kbv]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, npp b ?_ ?_ ?_⟩
    · show b.val % 8 = 0
      rw [bv]; omega
    all_goals (rw [bv]; omega)

/-! ## The sufficient head refill -/

theorem rich_hsuf (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {σ1 : Fl4SpecA64.State Unit}
    (e : Fl4SpecA64.fl4UpdateTimestamp (Z := Unit) σ2 = ({((), σ1)}, False)) :
    Fl4SpecA64.fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False) := by
  have eτ := Sched.fl4UpdateTimestamp_eqA σ2
  rw [e] at eτ
  have h : σ1 = Fl4SpecA64.fl4TimestampState (Sched.rawNextA (σ2).machineState)
      { σ2 with machineState := Sched.rawStateA (σ2).machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have hk : σ1.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
    rw [h]
    exact (Function.update_of_ne sc_ne_rt _ _).trans (rich_sc_k layA layK lay1)
  have hcs : σ1.curSc = specPtr (bwv SCb) := by rw [h]; rfl
  have hu : σ1.consumedTime = 0 := by
    rw [h]
    show (σ2).consumedTime + (wTick - wNow.bv) = 0
    show (0 : Fl4SpecA64.Ticks) + (wTick - wTick) = 0
    simp
  rw [hcs, hu, Sched.fl4GetScRefillSufficient_eqA hk (by simp [rootScA]) 0]
  have hmin := O.hag
  simp [Fl4SpecA64.fl4RefillSufficient, Fl4SpecA64.refillCapacity, Fl4SpecA64.refillHd, rootScA, hmin, hsl, Fl4SpecA64.the]

/-! ## The entry record and the charge -/

theorem rich_counterStep : Sched.CounterStepA σ2 := by
  unfold Sched.CounterStepA
  exact BitVec.le_refl _

theorem rich_hCs (O : OpaqueWA) : ∀ c ∈ (richWZA KB IB 1).Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes := fun c hc => by
  rw [O.nodes]; exact hc

set_option quotPrecheck false

local notation "ZW" => richWZA KB IB 1
local notation "HK" => KtH (richH KB IB 1) {bwv KTb}
local notation "OSr" => richOS KB IB 1
local notation "ACr" => (richH KB IB 1).scs
local notation "IA" => (IB : U64).val
local notation "IE" => (IB : U64).val + 1 * 8192
local notation "κr" => w1SchedScCoreA IB
local notation "Mr" => richMA IB 1
local notation "ipa" => Wit2.ar1_plat.ipa

/-- `JSyscallA` at the post-`schedule` rich state, at the model arch. -/
theorem rich_J (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) :
    JSyscallA bst (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => [])
      κr Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) S2 a σ2 Mr := by
  rw [O.nodes]
  exact RP.rich_syscallAG (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) c0 Wit2.witArA a ipa O.nodes hsl hr
    O.ipaBits (by
      have h1 := Wit2.ar1_plat.ipa_eq a
      have h2 : AR1.s2_ipa_bits a = ok 40#u64 := rfl
      rw [h2] at h1
      have h3 : (40#u64 : U64) = Wit2.ar1_plat.ipa := by first | (simp at h1; exact h1) | (simp at h1; exact h1.symm) | exact (Aeneas.Std.Result.ok.injEq _ _).mp h1
      rw [← h3]; rfl)

theorem rich_entryIn (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) :
    KEntryFaultInA bst AR1 (fun _ _ => True) (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅
      w1BfA (fun _ => []) κr ipa Mr WClock S2 a σ2 where
  J := rich_J O hsl hr a
  hvp := rich_hvp
  P := Wit2.ar1_now
  hClock := ha
  hnd := O.nd
  C := rich_counterStep
  hC := O.hC
  hNow := O.hNow _ rfl
  hAr := WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a bstTotal Wit2.ar1_total) fun _ _ => trivial
  hmb := Wit2.ar1_fl4MinBudget O

theorem rich_hCharge (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (a : WA) :
    KEntryChargeA bst AR1 (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => [])
      κr ipa Mr WClock S2 a σ2 (sched.check_budget_restart bst AR1) fl4CheckBudgetRestart := by
  unfold KEntryChargeA
  intro s1 a1 σ1 _ e _ _ _ _ _ _ _ suf
  have h := rich_hsuf O hsl e
  rw [h] at suf
  exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)

theorem rich_hChargeG (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (a : WA) :
    ChargeGuardPremA bst AR1 (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => [])
      κr ipa Mr WClock S2 a σ2 := by
  unfold ChargeGuardPremA
  intro s1 a1 σ1 _ e _ _ _ _ _ _ _ suf
  have h := rich_hsuf O hsl e
  rw [h] at suf
  exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide)

theorem rich_budgetId (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) :
    ∃ a1, syscall.budget_ok bst AR1 S2 a = ok (true, S2, a1) ∧ sched.update_timestamp bst AR1 S2 a = ok (S2, a1) := by
  have J := rich_J (c0 := c0) (uw := uw) (mt := mt) O hsl hr a
  exact J.budgetOkIdA (AR' := fun _ _ => True) rich_hvp Wit2.ar1_now ha O.nd rich_counterStep (O.hNow _ rfl)
    (WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a bstTotal Wit2.ar1_total) fun _ _ => trivial)
    (Wit2.ar1_fl4MinBudget O) ((J.sr.sch.time).symm.trans rfl) (fun _ e => rich_hsuf O hsl e) (fun b => bwr_self _ b)

/-! ## The root thread's fault handler is `Null` -/

theorem rich_faultCap : capA bst S2 (slotIdx (bL.curW S2) layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
  rw [RP.curW2]
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have v0 : (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER).val = RTb + 96 := by
    rw [slotIdx_valG (by rw [vRT, h3]; omega), vRT, h3]
  have v1 : (wa (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64).val = RTb + 104 := by
    rw [wa_valm, v0]
    exact Nat.mod_eq_of_lt (by simp)
  have w0 : bL.mem S2 (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) = 0#u64 := by
    have := RP.wit_rtWords (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 96 (by norm_num)
      (by norm_num) (by rw [v0, vRT])
    rw [this]; simp [RP.richRtW, witRtW, rtW]
  have w1 : bL.mem S2 (wa (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64) = 0#u64 := by
    have := RP.wit_rtWords (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 104 (by norm_num)
      (by norm_num) (by rw [v1, vRT])
    rw [this]; simp [RP.richRtW, witRtW, rtW]
  show CapRt.decodeF (bL.mem S2 _).bv (bL.mem S2 _).bv = _
  rw [w0, w1]
  first | rfl | decide | simp [CapRt.decodeF]

/-- A write to an address off a word is invisible there. -/
theorem rich_mem_wr {w v x : U64} (h : x ≠ w) : bL.mem (bL.wr S2 w v) x = bL.mem S2 x :=
  Function.update_of_ne h _ _


/-! ## The scope of `vcpuFault`: the `FAULT_IP` write leaves the handler `Null` -/

theorem rich_ip_val : (Endp.regA (bwv RTb) layout.reg.FAULT_IP).val = RTb + 256 + 8 * 34 := by
  unfold Endp.regA layout.reg.FAULT_IP layout.tcb.REGS
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits, vRT]

theorem rich_curW_wr' {w v : U64} (hw : w.val = RTb + 256 + 8 * 34 ∨ w.val = VBn + 16) : bL.curW (bL.wr S2 w v) = bwv RTb := by
  have vT : (bL.nodeAt S2 0#u64 layout.node.CUR_THREAD).val = KBn + 223488 := by
    have := RP.nodeV (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := layout.node.CUR_THREAD)
      (by simp) (by simp [layout.node.CUR_THREAD])
    rw [RP.nodeAt21]
    simpa [layout.node.CUR_THREAD] using this
  show bL.mem _ (bL.nodeAt _ (bL.cpu _) layout.node.CUR_THREAD) = _
  rw [nodeAt_wr, LawfulStore.cpu_wr, RP.cpu2]
  have ne : bL.nodeAt S2 0#u64 layout.node.CUR_THREAD ≠ w := fun h => by
    have := congrArg UScalar.val h
    rw [vT] at this
    rcases hw with hw | hw <;> rw [hw] at this <;> norm_num [vRT] at this
  rw [rich_mem_wr ne]
  exact RP.curW2

theorem rich_curW_wr {v : U64} : bL.curW (bL.wr S2 (Endp.regA (bwv RTb) layout.reg.FAULT_IP) v) = bwv RTb :=
  rich_curW_wr' (Or.inl rich_ip_val)


theorem rich_faultCap_wr' {w v : U64} (hw : w.val = RTb + 256 + 8 * 34 ∨ w.val = VBn + 16) :
    capA bst (bL.wr S2 w v) (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
  have h := rich_faultCap (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw)
  rw [RP.curW2] at h
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have v0 : (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER).val = RTb + 96 := by
    rw [slotIdx_valG (by rw [vRT, h3]; omega), vRT, h3]
  have v1 : (wa (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64).val = RTb + 104 := by
    rw [wa_valm, v0]
    exact Nat.mod_eq_of_lt (by simp)
  have n0 : slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER ≠ w := fun e => by
    have := congrArg UScalar.val e
    rw [v0] at this; rcases hw with hw | hw <;> rw [hw] at this <;> norm_num at this
  have n1 : wa (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) 8#u64 ≠ w := fun e => by
    have := congrArg UScalar.val e
    rw [v1] at this; rcases hw with hw | hw <;> rw [hw] at this <;> norm_num at this
  show CapRt.decodeF (bL.mem _ _).bv (bL.mem _ _).bv = _
  rw [rich_mem_wr n0, rich_mem_wr n1]
  exact h

theorem rich_faultCap_wr {v : U64} :
    capA bst (bL.wr S2 (Endp.regA (bwv RTb) layout.reg.FAULT_IP) v) (slotIdx (bwv RTb) layout.tcb.SLOT_FAULT_HANDLER) = .Null :=
  rich_faultCap_wr' (Or.inl rich_ip_val)

/-- `FaultNullCaseA`'s spec side from the record at the state: the handler cap `Null` there gives `getCap` null. -/
theorem rich_faultHandler_null2 {Z : XSetsA} {s' : BS} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : JSyscallA bst (fun _ _ => True) Z HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s' ab τ Mr)
    (hcap : capA bst s' (slotIdx (bL.curW s') layout.tcb.SLOT_FAULT_HANDLER) = .Null) (σ' : Fl4SpecA64.State Unit)
    (hkh : ∀ x, τ.kheap (specPtr (bL.curW s')) = some (.tcb x) → σ'.kheap (specPtr (bL.curW s')) = some (.tcb x))
    (hct : σ'.curThread = τ.curThread) :
    Fl4SpecA64.getCap (Z := Unit) (Fl4SpecA64.getTcbFaultHandlerPtr σ'.curThread) σ' =
      ({(Fl4SpecA64.Cap.nullCap, σ')}, False) := by
  have ct : τ.curThread = specPtr (bL.curW s') := Jr.j.1.sch.curThread
  have htZ : bL.curW s' ∈ Z.T := Jr.sr.curT
  obtain ⟨x, hk, hs⟩ := Jr.j.1.st.tcb _ ((Jr.j.1.thT _).2 htZ)
  obtain ⟨ac, e, hrel⟩ := hs 3 (by unfold tcbSlotsA; omega)
  have h3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by unfold layout.tcb.SLOT_FAULT_HANDLER; rfl
  have ev : slotIdx (bL.curW s') layout.tcb.SLOT_FAULT_HANDLER =
      slotAddrA (specPtr (bL.curW s')) (BitVec.ofNat 64 3) := by
    rw [slotIdx_addrA, h3]
  rw [ev] at hcap
  have hrel' : CapRelA (capA bst s' (slotAddrA (specPtr (bL.curW s')) (BitVec.ofNat 64 3))) ac := hrel
  rw [hcap] at hrel'
  have hac : ac = Fl4SpecA64.Cap.nullCap := hrel'.2.symm
  subst hac
  rw [hct, ct]
  exact getCap_tcb_eqA (hkh x hk) e

theorem rich_faultHandler_null {Z : XSetsA} {s' : BS} {ab : WA} {τ : Fl4SpecA64.State Unit}
    (Jr : JSyscallA bst (fun _ _ => True) Z HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => []) κr
      Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s' ab τ Mr)
    (hcap : capA bst s' (slotIdx (bL.curW s') layout.tcb.SLOT_FAULT_HANDLER) = .Null) :
    Fl4SpecA64.getCap (Z := Unit) (Fl4SpecA64.getTcbFaultHandlerPtr τ.curThread) τ =
      ({(Fl4SpecA64.Cap.nullCap, τ)}, False) :=
  rich_faultHandler_null2 Jr hcap τ (fun _ h => h) rfl

theorem rich_vcpuScope (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) :
    VcpuFaultScopeA bst AR1 (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅
      w1BfA (fun _ => []) κr ipa Mr S2 a σ2 0#u64 := by
  intro Q Rl sb ab τ τPC hb _ _ Jr
  obtain ⟨a1, hb1, _⟩ := rich_budgetId (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha
  rw [hb1] at hb
  have e : S2 = sb ∧ a1 = ab := by simpa using hb
  obtain ⟨e1, e2⟩ := e
  subst e1
  have hcap : capA bst (bL.wr S2 (Endp.regA (bL.curW S2) layout.reg.FAULT_IP)
      (bL.mem S2 (regWA (bL.curW S2) layout.reg.NEXT_IP)))
      (slotIdx (bL.curW (bL.wr S2 (Endp.regA (bL.curW S2) layout.reg.FAULT_IP)
        (bL.mem S2 (regWA (bL.curW S2) layout.reg.NEXT_IP)))) layout.tcb.SLOT_FAULT_HANDLER) = .Null := by
    rw [RP.curW2, rich_curW_wr]
    exact rich_faultCap_wr
  exact Or.inl ⟨hcap, rich_faultHandler_null Jr hcap⟩

/-! ## The budget prefix at the rich state (shared by `vgic` and `vppi`) -/

theorem rich_cbr_true {s s1 : BS} {a a1 : WA}
    (h : sched.check_budget_restart bst AR1 s a = ok (true, s1, a1)) :
    sched.check_budget bst AR1 s a = ok (true, s1, a1) := by
  unfold sched.check_budget_restart at h
  obtain ⟨⟨r, s', a'⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨ct, -, h⟩ := bind_eq_ok h
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b
    · simp at h
    · obtain ⟨s2, -, h⟩ := bind_eq_ok h
      simp at h
  · simp at h
    first | (obtain ⟨e1, e2⟩ := h; subst e1; subst e2; exact hc)
          | (obtain ⟨e1, e2⟩ := h; subst e1; subst e2; exact hc)

theorem rich_prefix_impl {s : BS} {a a1 : WA} {b : Bool} {s' : BS} {a' : WA}
    (hu : sched.update_timestamp bst AR1 s a = ok (s, a1))
    (hb1 : syscall.budget_ok bst AR1 s a = ok (true, s, a1))
    (preEq : (do let (s0, a0) ← sched.update_timestamp bst AR1 s a; sched.check_budget bst AR1 s0 a0) = ok (b, s', a')) :
    b = true ∧ s' = s ∧ a' = a1 := by
  have cb : sched.check_budget bst AR1 s a1 = ok (true, s, a1) := rich_cbr_true (by
    unfold syscall.budget_ok at hb1; rw [hu, bind_ok] at hb1; exact hb1)
  rw [hu, bind_ok] at preEq
  change sched.check_budget bst AR1 s a1 = _ at preEq
  rw [cb] at preEq
  simp at preEq
  exact ⟨preEq.1, preEq.2.1.symm, preEq.2.2.symm⟩

theorem rich_prefix (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) {b : Bool} {s' : BS} {a' : WA} {τ : Fl4SpecA64.State Unit}
    (preEq : (do let (s0, a0) ← sched.update_timestamp bst AR1 S2 a; sched.check_budget bst AR1 s0 a0) = ok (b, s', a'))
    (bspec : ((Fl4SpecA64.fl4UpdateTimestamp (Z := Unit)) >>= fun _ => Fl4SpecA64.fl4CheckBudget) σ2 = ({(b, τ)}, False)) :
    b = true ∧ s' = S2 ∧
      JSyscallA bst (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅ w1BfA (fun _ => [])
        κr Fl4SpecA64.fl4A64Platform.numNodes (J5A bst) (J7A bst (J7R2A bst AR1 ipa)) s' a' τ Mr := by
  obtain ⟨a1, hb1, hu⟩ := rich_budgetId (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha
  have e := rich_prefix_impl hu hb1 preEq
  obtain ⟨e1, e2, e3⟩ := e
  subst e1 e2 e3
  have I := rich_entryIn (c0 := c0) (r := r) (mt := mt) (sl := sl) (uw := uw) O hsl hr a ha
  have pre := I.J.vgicPrefixA I.hvp I.P I.hClock I.hnd I.C I.hNow I.hAr I.hmb (rich_hChargeG O hsl a)
  rw [preEq, WP.spec_ok] at pre
  obtain ⟨τ', bs', _, _, hbr⟩ := pre
  have hτ : τ' = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (bs'.symm.trans bspec)))).2
  subst hτ
  rcases hbr with ⟨-, JS⟩ | ⟨hf, -⟩
  · exact ⟨rfl, rfl, JS⟩
  · exact absurd hf (by simp)

theorem rich_vgicCore (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) {b : Bool} {s' : BS} {a' : WA} {τ : Fl4SpecA64.State Unit}
    (preEq : (do let (s0, a0) ← sched.update_timestamp bst AR1 S2 a; sched.check_budget bst AR1 s0 a0) = ok (b, s', a'))
    (bspec : ((Fl4SpecA64.fl4UpdateTimestamp (Z := Unit)) >>= fun _ => Fl4SpecA64.fl4CheckBudget) σ2 = ({(b, τ)}, False)) :
    FaultNullCaseA bst s' τ := by
  obtain ⟨_, e, Jr⟩ := rich_prefix (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha preEq bspec
  subst e
  exact ⟨rich_faultCap, rich_faultHandler_null Jr rich_faultCap⟩

/-! ## The scope of `vppi`: the masked bit and the `vcpu` write leave the root handler `Null` -/

theorem rich_vc_val : bL.mem S2 (wa (bL.curW S2) 3664#u64) = bwv VBn := by
  rw [RP.curW2]
  have := RP.wit_rtWords (c0 := c0) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) (wa (bwv RTb) 3664#u64) 3664
    (by norm_num) (by norm_num)
    (by rw [wa_valm, vRT, show (3664#u64).val = 3664 from rfl]; exact Nat.mod_eq_of_lt (by norm_num))
  rw [this]; simp [RP.richRtW]

theorem rich_vppiCore (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) {b : Bool} {s' : BS} {a' : WA} {τ : Fl4SpecA64.State Unit}
    (preEq : (do let (s0, a0) ← sched.update_timestamp bst AR1 S2 a; sched.check_budget bst AR1 s0 a0) = ok (b, s', a'))
    (bspec : ((Fl4SpecA64.fl4UpdateTimestamp (Z := Unit)) >>= fun _ => Fl4SpecA64.fl4CheckBudget) σ2 = ({(b, τ)}, False))
    (irq : U64) (vc16 : U64) (hv16 : vc16 = wa (bwv VBn) 16#u64) :
    FaultNullCaseA bst s' (vppiMaskedA τ irq) ∧
    (∀ v0 : Fl4SpecA64.Vcpu, τ.kheap (specPtr (bwv VBn)) = some (.archObj (.vcpu v0)) → ∀ x : U64,
      FaultNullCaseA bst (bL.wr s' vc16 x) (vppiMaskedA (updKSc τ (specPtr (bwv VBn)) (.archObj (.vcpu (vppiMaskUpd v0)))) irq)) := by
  obtain ⟨_, e, Jr⟩ := rich_prefix (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha preEq bspec
  subst e
  have hw : vc16.val = VBn + 16 := by
    rw [hv16, wa_valm, vVB, show (16#u64).val = 16 from rfl]; exact Nat.mod_eq_of_lt (by norm_num)
  refine ⟨⟨rich_faultCap, rich_faultHandler_null2 Jr rich_faultCap _ (fun _ h => h) rfl⟩, ?_⟩
  intro v0 hv x
  have c1 : bL.curW (bL.wr S2 vc16 x) = bwv RTb := rich_curW_wr' (Or.inr hw)
  refine ⟨?_, ?_⟩
  · rw [c1]; exact rich_faultCap_wr' (Or.inr hw)
  · have := rich_faultHandler_null2 Jr rich_faultCap
      (vppiMaskedA (updKSc τ (specPtr (bwv VBn)) (.archObj (.vcpu (vppiMaskUpd v0)))) irq)
      (fun y hy => by
        show Function.update τ.kheap (specPtr (bwv VBn)) _ _ = _
        rw [Function.update_of_ne]; exact hy
        intro h; rw [h] at hy; rw [hv] at hy; cases hy) rfl
    exact this

/-! ## The scopes and the entry hypotheses (modulo `hFin`) -/

theorem rich_vgicScope (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) :
    VgicScopeA bst AR1 (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅
      w1BfA (fun _ => []) κr ipa Mr S2 a σ2 1#u64 :=
  fun _ _ _ _ pe bs _ _ => Or.inl (rich_vgicCore (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha pe bs)

theorem rich_vppiScope (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (irq : U64) :
    VppiScopeA bst AR1 (fun _ _ => True) ZW HK OSr w1U ACr w1Pp richTbS richLvS IA IE ∅ ∅ ∅
      w1BfA (fun _ => []) κr ipa Mr S2 a σ2 irq := by
  intro b s' a' τ pe bs
  obtain ⟨_, e, _⟩ := rich_prefix (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha pe bs
  subst e
  have core := rich_vppiCore (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha pe bs irq _ rfl
  refine ⟨fun _ v0 hv => ?_, fun _ _ _ _ _ => Or.inl core.1⟩
  dsimp only
  rw [rich_vc_val] at hv ⊢
  exact fun _ _ _ _ => Or.inl (core.2 v0 hv _)

/-- **`VcpuFaultEntryHyps` at `w1r` modulo `hFin`** (the one [J] binder left, `hFin`, is the next argument). -/
def rich_vcpuHyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (hCs : ∀ c ∈ (ZW).Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    {tm : WA → Nat → DeadlineViewA} {view : Fl4SpecA64.State Unit → Fl4SpecA64.Fl4TimerView} :=
  VcpuFaultEntryHyps.ofJ (tm := tm) (view := view) O hCs (rich_entryIn (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha)
    (rich_hCharge (c0 := c0) (r := r) (mt := mt) (uw := uw) O hsl a) (rich_vcpuScope (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha)

/-- **`VgicEntryHyps` at `w1r` modulo `hFin`.** -/
def rich_vgicHyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (hCs : ∀ c ∈ (ZW).Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    {tm : WA → Nat → DeadlineViewA} {view : Fl4SpecA64.State Unit → Fl4SpecA64.Fl4TimerView} :=
  VgicEntryHyps.ofJ (tm := tm) (view := view) O hCs (rich_entryIn (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha)
    (rich_hChargeG (c0 := c0) (r := r) (mt := mt) (uw := uw) O hsl a) (rich_vgicScope (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha)

/-- **`VppiBoundEntryHyps` at `w1r` modulo `hFin`.** -/
def rich_vppiHyps (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : WClock a (σ2).machineState) (hCs : ∀ c ∈ (ZW).Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    {tm : WA → Nat → DeadlineViewA} {view : Fl4SpecA64.State Unit → Fl4SpecA64.Fl4TimerView} :=
  VppiBoundEntryHyps.ofJ (tm := tm) (view := view) O hCs (rich_entryIn (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha)
    (rich_hChargeG (c0 := c0) (r := r) (mt := mt) (uw := uw) O hsl a)
    (rich_vppiScope (c0 := c0) (uw := uw) (mt := mt) O hsl hr a ha 27#u64)


end

end Fl4ProofsA64.P3.Wit.RE
