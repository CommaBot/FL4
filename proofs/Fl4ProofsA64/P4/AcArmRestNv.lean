/-
P4 (DESIGN.md §9), S3b-A3, AArch64: **the InjectIRQ label on an architecture cap that is not a VCPU cap** (the hook `hNV` of
`decPost_injArch`, which was false for an SGI-signal cap: `decodeSgiSignalInvocation` ignores the label). Such a decode is
read-only (`roe_fl4ArchDecodeInvocation_nv`, the VCPU branch being the only one that flushes); the performed invocation is
the `ArchInvOk` hook of the entry's environment. New module.
-/
import Fl4ProofsA64.P4.AcArmRestSf
import Fl4ProofsA64.P4.AcFrameNoWrapS3b

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {σ : State Unit}

/-- The architecture decoder is read-only for a cap that is not a VCPU cap, at every label. -/
theorem roe_fl4ArchDecodeInvocation_nv (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : CapRef)
    (cte : CslotPtr) (cap : ArchCap) (ex : List (Cap × CslotPtr)) (hc : ∀ v, cap ≠ .vcpuCap v) :
    IsROE (fl4ArchDecodeInvocation calling l args xSlot cte cap ex : SEMonad Unit Fl4ArchInvocation) := by
  unfold fl4ArchDecodeInvocation
  cases cap <;> first | exact absurd rfl (hc _) | (dsimp only; roe; all_goals (try (exfalso; contradiction)))

theorem roe_fl4DecodeInvocation_nv (calling first : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (a : ArchCap) (ex : List (Cap × CslotPtr)) (buffer : Option ObjRef)
    (hc : ∀ v, a ≠ .vcpuCap v) :
    IsROE (fl4DecodeInvocation calling first label args capIndex slot (.archObjectCap a) ex buffer :
      SEMonad Unit Fl4Invocation) := by
  unfold fl4DecodeInvocation
  dsimp only
  exact @roeLiftME _ _ _ _ _ _ _ (roe_fl4ArchDecodeInvocation_nv _ _ _ _ _ _ _ hc)

section
variable {blocking calling donate first : Bool} {label : Data} {args : List Data} {capIndex : CapRef}
  {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {buffer : Option ObjRef}
  {r : Except SyscallError Fl4Invocation} {s' : State Unit}
variable (F : ArmFacts aag σ) (LU : LookedUp aag σ slot cap ex)
  (hL : fl4LabelOf label = archL .armVCPUInjectIRQ)
  (h : (r, s') ∈ ((fl4DecodeInvocation calling first label args capIndex slot cap ex buffer :
    SEMonad Unit Fl4Invocation) σ).1)
include F LU hL h

/-- **An architecture cap other than a VCPU cap, under the InjectIRQ label**; `W` the entry's `ArchInvOk`. -/
theorem decPost_injNonVcpu (W : ArchInvOk aag) {a : ArchCap} (hv : ∀ v, a ≠ .vcpuCap v) (hc : cap = .archObjectCap a) :
    DecPost aag σ blocking calling donate r s' := by
  subst hc
  have es : s' = σ := (roe_fl4DecodeInvocation_nv calling first label args capIndex slot a ex buffer hv).ro σ _ h
  subst es
  refine ⟨Integrity.refl _ _, F.pas, rfl, F.buf, F.tcb, fun oper er σp C hcd hpp y hy => ?_⟩
  subst er
  refine ?_
  unfold fl4DecodeInvocation at h
  dsimp only at h
  obtain ⟨inv, eo, hi⟩ := liftME_ok h
  subst eo
  have R := perform_arch W F.entry F.pas hpp C hcd F.own LU.cap LU.extra hi hy
  refine ⟨R.1, R.2, fun rep hr => ?_⟩
  by_cases hs : IsSmc (Fl4Invocation.invokeArchObject inv)
  · obtain ⟨c, e⟩ := hs
    rw [e] at hy
    obtain ⟨ms, e'⟩ := smc_machine _ _ _ c hy
    obtain ⟨x, hx, al, nw⟩ := F.buf.carry C
    exact Or.inr ⟨x, by rw [e']; exact hx, al, nw⟩
  · exact Or.inl (fl4PerformInvocation_short _ _ _ _ hs σp y hy rep hr)

/-- **The InjectIRQ label on an architecture cap**, VCPU or not. -/
theorem decPost_injArchB (hFl : ∀ (vc : ObjRef) (τ : State Unit) (x : Unit × State Unit),
      x ∈ ((fl4VcpuFlush vc : SMonad Unit Unit) τ).1 → x.2.curThread = τ.curThread ∧
        ∀ q tc, τ.kheap q = some (.tcb tc) → x.2.kheap q = some (.tcb tc))
    (W : ArchInvOk aag) {a : ArchCap} (hc : cap = .archObjectCap a) : DecPost aag σ blocking calling donate r s' := by
  by_cases hv : ∃ v, a = .vcpuCap v
  · obtain ⟨v, rfl⟩ := hv
    exact decPost_injArch F LU hL h hFl (fun a' hv' hc' => by
      obtain rfl := Cap.archObjectCap.inj (hc.symm.trans hc')
      exact absurd rfl (hv' v)) hc
  · push_neg at hv
    exact decPost_injNonVcpu F LU hL h W hv hc


omit F LU hL h in
/-- **`ArmRest`** from the entry's facts, with no `hNtfn` (`decPost_schedContextB`, `hne`: no held cap names the idle context),
no `hNV` (`decPost_injArchB`, `W` the entry's `ArchInvOk`) and `hFl` discharged (`fl4VcpuFlush_tk`). Remaining hooks:
`TcbHooks` (`susp`/`restart`/`rr` **[S2f]**, `sched` **[S2f, InstKeeps]**), `hI0`/`hbs`/`hQ` (entry), `hYield` (line (b)). -/
theorem armRest_of_factsB (F : ArmFacts aag σ) {blocking calling donate first : Bool} {cptr : CapRef}
    (hm : aag.mayEditReadyQueues) (hFR : FinRest aag FinK'') (ha : ArchFinOk aag FinK'') (W : ArchInvOk aag)
    (HK : TcbHooks aag)
    (hI0 : Inv0 σ) (hbs : BoundShape (sigSet σ) σ) (hQ : NtfnQueueBlockedA (sigSet σ) σ)
    (hne : ∀ (sl : CslotPtr) (sc : ObjRef) (k : Nat), HolderOkA σ sl.1 → capsOfState σ sl = some (.schedContextCap sc k) →
      sc ≠ idleScPtr) (hYield : ∀ (σp : State Unit) sc', YieldPre aag sc' σp) :
    ArmRest aag σ blocking calling donate first cptr := by
  intro label args slot cap ex buffer LU hr r s' h
  by_cases hL : fl4LabelOf label = archL .armVCPUInjectIRQ
  · cases cap with
    | archObjectCap a => exact decPost_injArchB F LU hL h fl4VcpuFlush_tk W rfl
    | _ => exact decPost_injNonArch F LU hL h hm (fun a e => by cases e) hI0 hbs hQ
  · rcases hr with ⟨p, b, R, rfl⟩ | ⟨t, rfl⟩ | ⟨sc, k, rfl⟩ | e
    · exact decPost_notification F LU hL h hm hI0 hbs hQ rfl
    · obtain ⟨S, st, inst, A, ar, nA, AR, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, n, s, a, m, X⟩ := F.entry
      have W := frameNoWrap_both_of_entry X.toJStage3A
      exact decPost_thread F LU hL h hm hFR ha HK rfl
        (hnw_of_noWrap W.1 W.2 fun c hc => ⟨c.2, (LU.extra c hc).holder, (LU.extra c hc).cap⟩)
    · exact decPost_schedContextB F LU hL h hm rfl (hne slot sc k LU.cap.holder LU.cap.cap) hYield
    · exact absurd e hL

end

end

end Fl4ProofsA64.P4
