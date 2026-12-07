/-
P4 (DESIGN.md §9), S1, AArch64: **`kernelEntryIrq_integrityA` is not vacuous.** At the interrupt witness of the P3 top
(`wit_top_irq`: the `w1` boot state with a running root thread and line 5 unmasked) all premises hold together for a
two-label policy: every object belongs to the bystander label `true`; the subject `false` owns nothing and has, over the
bystander, only `notify` (what the interrupt and timer flags require). The subject does not control the bystander
(`witAag_nontrivial`). Named premises: those of `wit_top_irq` (`OpaqueWA` [P], the oracle's line).
-/
import Fl4ProofsA64.P4.AcIrqBridge
import Fl4ProofsA64.P3.A64WitIrqA
import Fl4ProofsA64.P3.A64Wit2bBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-- The witness policy (module docstring). -/
def witPol : Set (Bool × Auth × Bool) :=
  {p | (p.1 = true ∧ (p.2.2 = true ∨ p.2.1 = .control)) ∨ (p.1 = false ∧ p.2.2 = false) ∨
    (p.1 = false ∧ p.2.1 = .notify ∧ p.2.2 = true)}

def witAag : PASA Bool :=
  { objAbs := fun _ => true, asidAbs := fun _ => true, irqAbs := fun _ => true, policy := witPol, subject := false,
    mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True, mayChangeDomains := False,
    domainAbs := fun _ => {true}, replyGrantLabels := Set.univ }

/-- Every authority but `control` and `notify` stays within a label. -/
theorem witPol_same {l l' : Bool} {a : Auth} (h : (l, a, l') ∈ witPol) (hc : a ≠ .control) (hn : a ≠ .notify) :
    l = l' := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · exact h1.trans h2.symm
  · exact absurd h2 hc
  · exact h1.trans h2.symm
  · exact absurd h2 hn

theorem witPol_refl {a : Auth} (l : Bool) : (l, a, l) ∈ witPol := by
  cases l
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem witPol_notify (l : Bool) : (false, Auth.notify, l) ∈ witPol := by
  cases l
  · exact witPol_refl _
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem witAag_wf : witAag.PolicyWf := by
  have same : ∀ {l l' : Bool} {a : Auth}, (l, a, l') ∈ witAag.policy → a ≠ .control → a ≠ .notify → l = l' :=
    fun h => witPol_same h
  refine ⟨fun a' h => ?_, fun a => witPol_refl _, fun s r ep hg hr => ?_, fun _ _ n _ => witPol_notify n,
    fun s ep h => ?_, fun s r ep hc hr => ?_, fun s r h => ?_, fun l1 l2 l3 h1 h2 => ?_, fun s r ep hc hr _ => ?_,
    fun t n sc hr hs => ?_, fun _ l n _ => witPol_notify n, fun h => absurd h id,
    fun s t ep sc h1 h2 h3 => ?_, fun t c sc h1 h2 => ?_, fun s n h => ?_,
    fun s t ep h1 h2 _ => ?_⟩
  · rcases h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩
    · cases h1
    · exact h2.symm
    · cases h2
  · obtain rfl := same hg (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact ⟨witPol_refl _, witPol_refl _⟩
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same hc (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same hc (by decide) (by decide)
    obtain rfl := same hr (by decide) (by decide)
    exact ⟨witPol_refl _, witPol_refl _⟩
  · obtain rfl := same hr (by decide) (by decide)
    obtain rfl := same hs (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    obtain rfl := same h3 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h (by decide) (by decide)
    exact witPol_refl _
  · obtain rfl := same h1 (by decide) (by decide)
    obtain rfl := same h2 (by decide) (by decide)
    exact ⟨witPol_refl _, fun _ => witPol_refl _⟩

theorem witAag_nontrivial : (witAag.subject, Auth.control, true) ∉ witAag.policy := by
  rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩) <;> cases h

theorem witAag_refined (σ : State Unit) : PasRefined witAag σ where
  wf := witAag_wf
  irqMap := fun _ => rfl
  domMap := fun _ _ _ => rfl
  replyCapLabel := fun _ _ _ _ => rfl
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _
  recvReplyLabel := fun _ _ _ _ _ _ _ => rfl
  objs := fun _ _ _ _ => witPol_refl true
  asids := fun _ _ _ h => by cases h <;> exact witPol_refl true
  irqs := fun _ _ _ h => by cases h <;> exact witPol_refl true

variable {mt sl : U64} {uw : U64 → U64}

/-- No TCB of the witness state runs a guest; there is no notification. -/
theorem witI_objs :
    Inv0 (witISA mt sl uw) ∧ ∀ n x, (witISA mt sl uw).kheap n ≠ some (.notification x) := by
  have hk : ∀ p ko, (witISA mt sl uw).kheap p = some ko →
      (∀ t, ko = .tcb t → t.tcbState ≠ .ext .runningVM) ∧ ∀ x, ko ≠ .notification x := by
    intro p ko hp
    change Function.update (w1KA KB IB 1 wNow mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA WitMsg.copy))) p =
      some ko at hp
    by_cases c : p = specPtr (bwv RTb)
    · subst c
      rw [Function.update_self] at hp
      cases hp
      refine ⟨fun t e => ?_, fun x e => by cases e⟩
      cases e
      exact fun h => by cases h
    rw [Function.update_of_ne c] at hp
    unfold w1KA bootKA at hp
    split_ifs at hp <;> cases hp <;> refine ⟨fun t e => ?_, fun x e => by cases e⟩ <;> cases e <;>
      exact fun h => by cases h
  exact ⟨fun p t h => (hk p _ h).1 t rfl, fun n x h => (hk n _ h).2 x rfl⟩

/-- **The S1 integrity top at the witness**: the policy is well formed and refines the state, the subject does not
control the bystander, and the conclusion of `kernelEntryIrq_integrityA` holds. **Scope**: this exercises only the
reserved-IRQ path at `w1` (the line the oracle delivers is the reserved one); it proves that the premises, the policy with a
non-trivial bystander and the conclusion are jointly satisfiable. **Not closed yet**: `hFv` ([J]) is a parameter until AcVcpuFinish's line lands. A richer witness covering signal, IPC and timer-wake
paths is an S3b deliverable. -/
theorem wit_irq_integrityA {r : U64} (hL : ∀ n, irqOracle n = BitVec.ofNat 13 wIrq.val) (O : OpaqueWA)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witISA mt sl uw).machineState)
    (hFv : ∀ x ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad Unit Unit) (witISA mt sl uw)).1,
      FinVm kLimitA (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
        (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) x.2) :
    witAag.PolicyWf ∧ PasRefined witAag (witISA mt sl uw) ∧
      (witAag.subject, Auth.control, true) ∉ witAag.policy ∧
      kCodeA bst AR1 (witS r wNow mt sl uw) a (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)) ⦃ out =>
        StepPostA (fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ ∧
            PasRefined witAag τ ∧ Integrity witAag (witISA mt sl uw) τ)
          (fl4CallKernel kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witS r wNow mt sl uw) a
              (.interrupt wIrq (fl4MaybeHandleInterrupt (Z := Unit) false)))) false .interrupt)
          (witISA mt sl uw) out ⦄ := by
  refine ⟨witAag_wf, witAag_refined _, witAag_nontrivial, ?_⟩
  obtain ⟨h, -⟩ := wit_top_irq hL O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have X := (wit_irqJ O hsl hr a (uw := uw) (mt := mt) (r := r)).toJStage3EntryA
  refine kernelEntryIrq_integrityA h.hA h.hPl h.IE h.h1 h.hCs h.hZ h.hmbA h.hag h.hmax h.htu h.v2 wIrq X h.sact
    h.noSwitch h.hvp h.P h.hClock h.hnd h.V h.C h.CI h.R h.Act h.hNow h.hAr h.hEnt h.hni h.hct h.hsch h.hCharge h.line
    h.hres h.orc h.arch h.PF h.hGap witAag trivial trivial trivial trivial (witAag_refined _) hFv
    (fun y hy => ?_)
  have eX := Sched.fl4UpdateTimestamp_eqA (witISA mt sl uw)
  rw [eX] at hy
  have e := Set.mem_singleton_iff.1 hy
  subst e
  refine ⟨fun z hz => ?_, fun _ => ?_⟩
  · rw [wit_hsufI O hsl eX] at hz
    have e := Set.mem_singleton_iff.1 hz
    rw [e]
  · rw [hL]
    exact wit_hres (by decide : wIrq.val < 5376)

end

end Fl4ProofsA64.P4
