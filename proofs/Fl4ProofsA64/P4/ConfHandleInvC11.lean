/-
P4 (DESIGN.md §9), confidentiality **C11 integration (1): `handleInvocation_rr11` / `syscallEvent_rr11`**, `rr9` with two arms replaced:
`invokeDomainSet` takes `DomSetPreV` (`perf_domainSetV`) and the architecture retype takes `arv_ArchRtPre` (`arv_perf_archRetype`),
neither asking "no current VCPU". Every other arm keeps `rr9`'s precondition (`c11h_W_old`).
`DomSetPreV` is **not** implied by `DomSetPre`: it trades "no current VCPU" for `VcpuLink` and the VCPU label fact. The retype premise is
implied by the old one (`arv_of_ArchRtPre`). Premises as in `rr9` (`hcb3`, `hKe` [P]); `NoSwitch` and the reset's `arv_CurV` are [S].
-/
import Fl4ProofsA64.P4.ConfHandleInvC9
import Fl4ProofsA64.P4.ConfInvDomSetV
import Fl4ProofsA64.P4.ConfInvUntypedArchV

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- The domain-set arm, which overrides the C7 one. -/
def c11h_dom (aag : PASA L) : Invocation → Option (State DetExt → Prop)
  | .invokeDomain (.invokeDomainSet p _) => some (DomSetPreV aag p)
  | _ => none

/-- `W` of `handleInvocation_rr5` with the C11 preconditions. -/
def c11h_W (aag : PASA L) (l : L) (K : State DetExt → Prop) (smcR : EightTuple Word → EightTuple Word) (st : IrqState) (n : Nat)
    (cv : Option (ObjRef × Bool)) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop :=
  fun inv s => (IsArchRt inv → arv_ArchRtPre aag K inv s) ∧
    (¬ IsArchRt inv → (c11h_dom aag inv).getD (Wc7 aag l (Wc8 smcR (Wc9 aag st n cv W)) inv) s)

/-- **Every arm of `performInvocation` below the reset layer.** -/
theorem c11h_perf (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (hcb3 : 3 ≤ resetChunkBits)
    (smcR : EightTuple Word → EightTuple Word) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)} (h64 : n ≤ 2 ^ 64)
    (hc : ∀ w en, cv = some (w, en) → aag.canRead w) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR st n cv W)
    (block call canDonate : Bool) (inv : Invocation) (h1 : ¬ TopCov4 aag inv) (h2 : ¬ IsRst inv) :
    PerfArm aag l (c11h_W aag l K smcR st n cv W inv) (performInvocation block call canDonate inv) := by
  intro s t hI hA hs ht
  by_cases h : IsArchRt inv
  · exact arv_perf_archRetype aag l ctx hcb3 block call canDonate h s t hI hA (hs.1 h) (ht.1 h)
  replace hs := hs.2 h
  replace ht := ht.2 h
  cases hd : c11h_dom aag inv with
  | some P =>
    rw [hd] at hs ht
    unfold c11h_dom at hd
    split at hd <;> cases hd
    exact perf_domainSetV aag l block call canDonate _ _ s t hI hA hs ht
  | none =>
    rw [hd] at hs ht
    simp only [Option.getD_none, Wc7] at hs ht
    cases h7 : c7Pre aag l inv with
    | some P =>
      rw [h7] at hs ht
      exact perf_c7 aag l ctx.wf block call canDonate h7 s t hI hA hs ht
    | none =>
      rw [h7] at hs ht
      exact hw7_c8 (hw8_c9 h64 hc hW) block call canDonate inv h1 h2 h h7 s t hI hA hs ht

/-- `handleInvocation_rr11`'s single-state precondition as a `HiQ`. -/
abbrev c11h_Q (aag : PASA L) (l : L) (K : State DetExt → Prop) (smcR : EightTuple Word → EightTuple Word) (st : IrqState) (n : Nat)
    (cv : Option (ObjRef × Bool)) (W : Invocation → State DetExt → Prop) : HiQ := fun calling blocking canDonate firstPhase cptr s =>
  HiTopP aag K (TopPre4 aag K (Wrst aag K (c11h_W aag l K smcR st n cv W)) blocking calling canDonate) blocking calling canDonate firstPhase cptr s

/-- **`handleInvocation` with domain set and architecture retype under a current VCPU**, over all the C7, C8 and C9 arms. -/
theorem handleInvocation_rr11 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)} (h64 : n ≤ 2 ^ 64)
    (hc : ∀ w en, cv = some (w, en) → aag.canRead w) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR st n cv W) :
    HInv aag l (c11h_Q aag l K smcR st n cv W) := fun calling blocking canDonate firstPhase cptr _ _ hI hA hR hs ht =>
  handleInvocation_rr5 aag l ctx c hcb3 hKe (c11h_W aag l K smcR st n cv W) blocking calling canDonate firstPhase cptr
    (fun inv => c11h_perf aag l ctx hcb3 smcR h64 hc hW blocking calling canDonate inv) hI hA hR hs ht

/-- **The `.syscallEvent` arm over `handleInvocation_rr11`.** -/
theorem syscallEvent_rr11 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)} (h64 : n ≤ 2 ^ 64)
    (hc : ∀ w en, cv = some (w, en) → aag.canRead w) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR st n cv W)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPreQ aag l (c11h_Q aag l K smcR st n cv W) call r.2 r'.2) :
    ERun aag l (handleEvent (.syscallEvent call) : PMonad DetExt Unit) s t :=
  syscallEvent_rrQ aag l (handleInvocation_rr11 aag l ctx c hcb3 hKe smcR h64 hc hW) hI hA call hC hCT hB

/-- Outside the two replaced arms the precondition is `rr9`'s. -/
theorem c11h_W_old (aag : PASA L) (l : L) (K : State DetExt → Prop) (smcR : EightTuple Word → EightTuple Word) (st : IrqState) (n : Nat)
    (cv : Option (ObjRef × Bool)) (W : Invocation → State DetExt → Prop) {inv : Invocation} (h : ¬ IsArchRt inv) (hd : c11h_dom aag inv = none)
    (s : State DetExt) : c11h_W aag l K smcR st n cv W inv s ↔ Wc7 aag l (Wc8 smcR (Wc9 aag st n cv W)) inv s := by
  simp [c11h_W, h, hd]

/-- **No architecture invocation is left to `W`**, and none is touched by the domain-set override. -/
theorem c11h_arch_in (aag : PASA L) (l : L) (smcR : EightTuple Word → EightTuple Word) (st : IrqState) (n : Nat) (cv : Option (ObjRef × Bool))
    (i : ArchInvocation) : c11h_dom aag (.invokeArchObject i) = none ∧ (c7Pre aag l (.invokeArchObject i) ≠ none ∨
      c8Pre smcR (.invokeArchObject i) ≠ none ∨ c9Pre aag st n cv (.invokeArchObject i) ≠ none) :=
  ⟨rfl, arch_in_c789 aag l smcR st n cv i⟩

/-- **`handleInvocation_rr11` without `DecRel`** (`decRel_of_hiTop`). -/
theorem handleInvocation_rr11_arch (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (smcR : EightTuple Word → EightTuple Word) {st : IrqState} {n : Nat} {cv : Option (ObjRef × Bool)} (h64 : n ≤ 2 ^ 64)
    (hc : ∀ w en, cv = some (w, en) → aag.canRead w) {W : Invocation → State DetExt → Prop} (hW : Hw9 aag l smcR st n cv W)
    (calling blocking canDonate firstPhase : Bool) (cptr : CapRef) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (R : ArchRd aag s t) (hs : c11h_Q aag l K smcR st n cv W calling blocking canDonate firstPhase cptr s)
    (ht : c11h_Q aag l K smcR st n cv W calling blocking canDonate firstPhase cptr t) :
    ERun aag l (handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t :=
  handleInvocation_rr11 aag l ctx c hcb3 hKe smcR h64 hc hW calling blocking canDonate firstPhase cptr s t hI hA
    (decRel_of_hiTop l hI hA R hs ht) hs ht

end

end Fl4ProofsA64.P4
