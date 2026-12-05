/-
P3 (aarch64, A64-P3 S3 gen 40, Step 5):
Unified AArch64 VSpace / ASID / Frame top at `syscall.decode_invocation` against
`Fl4SpecA64.fl4DecodeInvocation` + `Fl4SpecA64.fl4PerformInvocation` (`decInv_arch_jA`).

Covers the 7 VSpace / ASID / Frame cap kinds (`IsArchVsCapA`):
* `Cap::Pml4` (Stage-1 VSpace root, labels 42–45 + illegal): `VsFlushA.decInv_vspace_jA`
* `Cap::PageTable` (Stage-1, Stage-2, `ArmHighVSpace`, labels 47–48 + illegal): `ExtMapPtA.decInv_pt_all_jA`
* `Cap::Frame` (Stage-1, Stage-2, `ArmHighVSpace`, labels 49–57 + illegal): `FrSubframeA.decInv_frame_all_jA`
* `Cap::AsidPool` (Stage-1, Stage-2, `ArmHighVSpace`, label 59 + illegal): `VsAssignA.decInv_asidPool_jA`
* `Cap::AsidControl` (label 58 `ARMASIDControlMakePool` + illegal): `AsidCtrlTopA.decInv_asidControl_all_jA`
* `Cap::Ept` (level-0 Stage-2 VSpace root, labels 42–45 + illegal): `VsS2FlushA.decInv_s2Vspace_jA`
* `Cap::HighVSpace` (all labels `IllegalOperation`): `decInv_highVspace_jA`

`Cap::Vcpu` stays out of S3 (excluded from `IsArchVsCapA`).
Named premise (Architect 21:51Z D1): `hD` **[J] `DeadDrop4KA`** for a childless 4 KiB untyped (label 58's dead-object
drop, producer the Untyped line's `UtDropA`), passed to `decInv_asidControl_all_jA`.
-/
import Fl4ProofsA64.P3.VsFlushA
import Fl4ProofsA64.P3.ExtMapPtA
import Fl4ProofsA64.P3.FrSubframeA
import Fl4ProofsA64.P3.VsAssignA
import Fl4ProofsA64.P3.AsidCtrlTopA
import Fl4ProofsA64.P3.VsS2FlushA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Cap-kind predicate (`IsArchVsCapA`) and top-level postcondition (`ArchDecTopPostA`) -/

/-- The VSpace / ASID / Frame arch cap family covered by A64-P3 S3 (`Cap::Vcpu` excluded). -/
def IsArchVsCapA : capability.Cap → Prop
  | .Pml4 _ _ _ => True
  | .PageTable _ _ _ _ => True
  | .Frame _ _ _ _ _ _ _ _ => True
  | .AsidPool _ _ => True
  | .AsidControl => True
  | .Ept _ _ _ _ _ => True
  | .HighVSpace _ _ _ => True
  | _ => False

section post
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- Top-level `decode_invocation` postcondition against `Fl4SpecA64.fl4DecodeInvocation` and
`Fl4SpecA64.fl4PerformInvocation`, generalizing `ArchTopPostA` from `Fl4ArchInvocation` to
`Fl4Invocation`. -/
def ArchDecTopPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState)
    (block call cd : Bool) (σ : Fl4SpecA64.State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4Invocation × Fl4SpecA64.State Unit) × Prop)
    (s : S) (a : A) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ a' = a ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => ∃ inv, ((.ok inv, σ) ∈ D.1 ∧ ¬ D.2) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ (σ2 : Fl4SpecA64.State Unit) (rv : List Fl4SpecA64.Data),
        (.ok rv, σ2) ∈ ((Fl4SpecA64.fl4PerformInvocation (Z := Unit) block call cd inv).run σ1).1 ∧
        ((∃ Z' : XSetsA,
            JAtZAX (L := L) AR Z' s' a' σ2 m ∧
            TreeA st OS Z'.G.chains Z'.G.par s' ∧
            (CarryA Z (L.mem s) σ → CarryA Z' (L.mem s') σ2)) ∨
         (∃ σ3 : Fl4SpecA64.State Unit,
            ((), σ3) ∈ ((do
              Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, rv))
              Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
            JAtZAX (L := L) AR Z s' a' σ3 m ∧
            TreeA st OS Z.G.chains Z.G.par s' ∧
            (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ3)))

/-- Lift `ArchTopPostA` along `Fl4Invocation.invokeArchObject` to `ArchDecTopPostA`. -/
theorem ArchDecTopPostA.of_archTopA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64}
    {m : Fl4SpecA64.McState} {block call cd : Bool} {σ : Fl4SpecA64.State Unit}
    {d : Fl4SpecA64.SEMonad Unit Fl4SpecA64.Fl4ArchInvocation} {s : S} {a : A} :
    ∀ {res}, ArchTopPostA (L := L) AR Z OS m call σ (d.run σ) s a res →
      ArchDecTopPostA (L := L) AR Z OS m block call cd σ
        ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4Invocation.invokeArchObject d).run σ) s a res
  | (.Err _, _, _), ⟨hs, ha, e', hD, hEr⟩ =>
    ⟨hs, ha, e', run_liftME_errA hD, hEr⟩
  | (.Ok (), _, _), ⟨inv, ⟨hmem, hnf⟩, σ1, hst, σ2, rv, hperf, hrest⟩ => by
    refine ⟨.invokeArchObject inv, ⟨?_, ?_⟩, σ1, hst, σ2, rv, hperf, hrest⟩
    · unfold Fl4Spec.NonDetE.liftME
      exact ⟨(Except.ok inv, σ), hmem, rfl⟩
    · unfold Fl4Spec.NonDetE.liftME
      rintro (hf | ⟨⟨e | v, σ'⟩, -, hf⟩)
      · exact hnf hf
      · exact hf
      · exact hf

end post

theorem ArchDecTopPostA.errOnly {S A : Type} {st : machine.Store S} [L : LawfulStore st] {AR : A → HwRootA → Prop}
    {Z : XSetsA} {OS : Set U64} {m : Fl4SpecA64.McState} {block call cd : Bool} {σ : Fl4SpecA64.State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4Invocation × Fl4SpecA64.State Unit) × Prop}
    {s : S} {a : A} : ∀ {res}, ArchDecTopPostA (L := L) AR Z OS m block call cd σ D s a res → VsErrPostA σ D s a res
  | (.Err _, _, _), h => h
  | (.Ok (), _, _), _ => trivial

/-! ## Unified VSpace / ASID / Frame top (`decInv_arch_jA`) -/

section arch_top
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **Unified AArch64 VSpace / ASID / Frame top at `syscall.decode_invocation` against
`Fl4SpecA64.fl4DecodeInvocation`, error outcome only** (`VsErrPostA`; its callers are the two `DecErr` records, and
the Stage-2 table unmap's success is the dedicated arm `ptUnmapT2A`): covers all 7 VSpace / ASID / Frame cap kinds (`Pml4`,
`PageTable`, `Frame`, `AsidPool`, `AsidControl`, `Ept`, `HighVSpace`) across all labels (42–45,
47–59, and illegal labels). `Cap::Vcpu` is excluded (`IsArchVsCapA`). -/
theorem ArchTopErrA.liftVs {S A : Type} {st : machine.Store S} [L : LawfulStore st]
    {σ : Fl4SpecA64.State Unit} {d : Fl4SpecA64.SEMonad Unit Fl4SpecA64.Fl4ArchInvocation} {s : S} {a : A} :
    ∀ {res}, ArchTopErrA σ (d.run σ) s a res →
      VsErrPostA σ ((Fl4Spec.NonDetE.liftME Fl4SpecA64.Fl4Invocation.invokeArchObject d).run σ) s a res
  | (.Err _, _, _), ⟨hs, ha, e', hD, hEr⟩ => ⟨hs, ha, e', run_liftME_errA hD, hEr⟩
  | (.Ok (), _, _), _ => trivial

theorem decInv_arch_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hIpa : S2IpaE ar a)
    (hPC : PtCapInA Z (L.mem s)) (hFI : FinInvA Z.th (L.mem s) σ Z.G)
    (hTr : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hD : ∀ u frame fi, capA st s u = .Untyped frame 12#u64 fi false →
      cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()) → DeadDrop4KA Z H frame fi)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (cap : capability.Cap) (harch : IsArchVsCapA cap)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = cap)
    (lbl length buf : U64) (block call cd fpb : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (firstPhase : Bool) (bufOpt : Option Fl4SpecA64.ObjRef)
    (hPtMap : ∀ ptr mp asid va, cap = .PageTable ptr mp asid va →
      lbl = fl4_abi.label.ARMPageTableMap → mp = false →
      UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr ∧ ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
    (hFrMap : ∀ fp sz rt dev mp e asid va, cap = .Frame fp sz rt dev mp e asid va →
      lbl = fl4_abi.label.ARMPageMap → FrPlA sz fp mp asid)
    (hFrSub : ∀ fp sz rt dev mp e asid va, cap = .Frame fp sz rt dev mp e asid va →
      lbl = fl4_abi.label.ARMPageDeriveSubframe → sz = .Large → dev = false →
      fp.val % 2 ^ 21 = 0 ∧ CapRt.Canonical fp)
    (hAsidAssign : ∀ p base, cap = .AsidPool p base →
      lbl = fl4_abi.label.ARMASIDPoolAssign →
      ∀ u ∈ OS, ∀ k root oldAsid oldVa,
        capA st s u = assignUnmappedA k root oldAsid oldVa →
        UnmRootAssignA k (L.mem s) σ root)
    (hno : FinPtNoOtherA st Z OS s) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) cap block call cd fpb buf ex
      ⦃ res => VsErrPostA σ
        ((Fl4SpecA64.fl4DecodeInvocation (Z := Unit) call firstPhase lbl.bv (args.map UScalar.bv)
          xSlot cte (absCapA cap) exs bufOpt).run σ) s a res ⦄ := by
  cases cap with
  | Pml4 ptr mp asid =>
    exact WP.spec_mono
      (decInv_vspace_jA K E RS hTr cte hab ptr asid mp hcap lbl length buf block call cd fpb call ex
        args hlen hargs xSlot exs)
      fun _ h => ArchDecTopPostA.errOnly (block := block) (call := call) (cd := cd)
        (ArchDecTopPostA.of_archTopA (ArchTopPostA.of_vsTopA (calling := call) h))
  | PageTable ptr mp asid va =>
    exact WP.spec_mono
      (decInv_pt_all_jA K E RS hTO hEO hK hT hIpa hPC hFI hTr hnul cte hab hos ptr asid va mp hcap
        lbl length buf block call cd fpb call ex args hlen hargs (exAtA ex 0) (exAtA_idx0 ex)
        xSlot exs (hex.rel1 E.j.1.place) (hPtMap ptr mp asid va rfl) hno)
      fun _ h => VsErrPostA.liftME h
  | Frame fp sz rt dev mp e asid va =>
    exact WP.spec_mono
      (decInv_frame_all_jA K E RS hvcR hTO hEO hK hT hIpa hTr hnul hcO cte hab hos fp rt asid va sz
        dev mp e hcap lbl length buf block call cd fpb ex args hlen hargs (exAtA ex 0)
        (exAtA_idx0 ex) xSlot exs (hex.rel1 E.j.1.place)
        (hFrMap fp sz rt dev mp e asid va rfl) (hFrSub fp sz rt dev mp e asid va rfl))
      fun _ h => ArchTopErrA.liftVs (st := st) (s := s) (a := a) h
  | AsidPool p base =>
    exact WP.spec_mono
      (decInv_asidPool_jA ar E RS hTr hnul cte hab hcap lbl length buf block call cd fpb call ex
        args xSlot exs hex (hAsidAssign p base rfl))
      fun _ h => ArchDecTopPostA.errOnly (block := block) (call := call) (cd := cd)
        (ArchDecTopPostA.of_archTopA (ArchTopPostA.of_vsTopA (calling := call) h))
  | AsidControl =>
    exact WP.spec_mono
      (decInv_asidControl_all_jA ar E RS hT hYAs hTr hnul hcO hD lbl length buf cte block call cd fpb
        call ex args xSlot exs hlen hargs hex)
      fun _ h => ArchDecTopPostA.errOnly (block := block) (call := call) (cd := cd) (ArchDecTopPostA.of_archTopA h)
  | Ept ptr lvl mp asid va =>
    obtain ⟨_, _, hwf, _⟩ := StateRelA.getAbsA E.j.1.st hab
    change CapWfA (capAtA (L.mem s) (cslotAddrA cte)) at hwf
    rw [hcap] at hwf
    have hl0 : lvl = 0#u64 := UScalar.eq_of_val_eq hwf.1
    subst hl0
    exact WP.spec_mono
      (decInv_s2Vspace_jA (σ := σ) K E RS hTr hIpa cte hab ptr asid va mp hcap lbl length buf block call cd
        fpb call ex args hlen hargs xSlot exs)
      fun _ h => ArchDecTopPostA.errOnly (block := block) (call := call) (cd := cd)
        (ArchDecTopPostA.of_archTopA (ArchTopPostA.of_vsTopA (calling := call) h))
  | HighVSpace ptr mp asid =>
    exact WP.spec_mono
      (decInv_highVspace_jA (AR := AR) (Z := Z) (OS := OS) (m := m) (σ := σ) ar cte ptr asid mp lbl length buf block call cd fpb call ex args xSlot exs)
      fun _ h => ArchDecTopPostA.errOnly (block := block) (call := call) (cd := cd)
        (ArchDecTopPostA.of_archTopA (ArchTopPostA.of_vsTopA (calling := call) h))
  | _ => cases harch

end arch_top

end

end Fl4ProofsA64.P3
