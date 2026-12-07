/-
P4 (DESIGN.md §9), S3b / S4b, AArch64: **the `spec` arm of `ArchInvOk.arch`, assembled** (`archInv_spec_vs`).

For a decoded `.spec i` arch invocation with `VsInvocation i` (page, page-table, VSpace-flush, ASID-control and ASID-pool
invocations): the decoder gives `VsArchInvOk aag σ i` (`fl4ArchDecode_spec_ok`, with `hctl` / `hpool` filled by
`decodeAsidControl_ok` / `decodeAsidPool_ok`, `rootAligned_of_entry`, `lvUniq_of_entry`, `unmTbl_of_entry`,
`ptCapAligned_of_entry`); it carries to the perform state (`VsArchInvOk.carry`, `RootAlignedA.of_keep`); and
`archPerformInvocation_vs_step` gives `Integrity ∧ PasRefined`.

Premises (arguments): [P] `hI` (`s2IpaBits = 40`); the VCPU hooks `hvcpu`, `hvset` and the Stage-2 frame fall-through
`hs2f` (S4d / S4c). New module.
-/
import Fl4ProofsA64.P4.AcVsAsidOk
import Fl4ProofsA64.P4.AcVsSpec6
import Fl4ProofsA64.P4.AcVsSpec
import Fl4ProofsA64.P4.AcVsBridge4
import Fl4ProofsA64.P4.AcVsBridge2

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

/-- The ASID roots stay aligned along a step that keeps the VSpace objects and the ASID table. -/
theorem RootAlignedA.of_keep {σ σ' : State Unit} (hK : VsKeepA σ σ') (h : RootAlignedA σ) : RootAlignedA σ' := by
  intro hi pl ko r htab hk hpe hnx
  have hv : IsVsObj ko := hpe.vs
  refine h hi pl ko r (by rw [← hK.table]; exact htab) ((hK.obj pl hv).1 hk) hpe (fun e he => ?_)
  exact hnx e ((hK.obj r (by simp [IsVsObj])).2 he)

private theorem pb_asidRep : (2 : Nat) ^ asidRepLen = 65536 := rfl
private theorem pb_asidLow : (2 : Nat) ^ asidLowLen = 512 := rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState} {Lb : Type} {aag : PASA Lb}

/-- **A held ASID-pool cap's base is aligned to its pool** (`CapWfA` of the related Rust cap). -/
theorem poolBase_of_entry (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {p : ObjRef} {b : Asid} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.archObjectCap (.asidPoolCap p b))) : asidLowBitsOf b = 0 := by
  obtain ⟨b0, -, he⟩ := slotCapRel X hh hc
  generalize capAtA (L.mem s) b0 = c at he
  cases c
  case AsidPool p0 base0 =>
    obtain ⟨⟨h16, hmod⟩, heq⟩ := he
    have heq' : absCapA (.AsidPool p0 base0) = .archObjectCap (.asidPoolCap p b) := heq
    obtain ⟨-, hb⟩ : specPtr p0 = p ∧ asidOfA base0 = b := by simpa [absCapA] using heq'
    subst hb
    apply BitVec.eq_of_toNat_eq
    unfold asidLowBitsOf ucast asidOfA
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hz : (BitVec.toNat (0 : AsidLowIndex)) = 0 := rfl
    rw [hz]
    simp only [pb_asidLow, pb_asidRep, Nat.reducePow]
    omega
  case Frame p0 sz r dev m0 ept asid0 va0 => cases ept <;> simp [CapRelA, CapEqA, absCapA, absFrameE] at he
  all_goals (simp [CapRelA, CapWfA, CapEqA, absCapA] at he)

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {nA : U64}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ σp : State Unit} {m : McState} {Lb : Type} {aag : PASA Lb}

theorem archInv_spec_vs
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hI : fl4A64Platform.s2IpaBits = 40)
    (hvcpu : ∀ {label args v ex inv s'},
      (Except.ok inv, s') ∈ ((decodeVcpuInvocation label args (.vcpuCap v) ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ inv)
    (hvset : ∀ {cap ex i s'}, (Except.ok i, s') ∈ ((decodeVcpuSetTcb cap ex : SEMonad Unit ArchInvocation) σ).1 →
      VsArchInvOk aag σ i)
    (hp : PasRefined aag σ) (hown : aag.objAbs σ.curThread = aag.subject) (hp' : PasRefined aag σp)
    (C : Carry σ.curThread σ σp) (hcd : σp.curDomain = σ.curDomain)
    {calling : Bool} {l : Fl4Label} {args : List Data} {xSlot : CapRef} {cte : CslotPtr} {cap : ArchCap}
    {ex : List (Cap × CslotPtr)} {i : ArchInvocation} {s' : State Unit}
    (hs2f : ∀ p R sz d m, cap = .ext (.stage2FrameCap p R sz d m) →
      ∀ {i s'}, (Except.ok i, s') ∈ ((archDecodeInvocation (specLabelWord l) args xSlot cte (.frameCap p R sz d m) ex :
        SEMonad Unit ArchInvocation) σ).1 → VsArchInvOk aag σ i)
    (hc : HeldAt aag σ cte (.archObjectCap cap)) (hex : ∀ c ∈ ex, HeldAt aag σ c.2 c.1)
    (h : (Except.ok (Fl4ArchInvocation.spec i), s') ∈
      ((fl4ArchDecodeInvocation calling l args xSlot cte cap ex : SEMonad Unit Fl4ArchInvocation) σ).1)
    (hvs : VsInvocation i) :
    ∀ y ∈ ((fl4ArchPerformInvocation (.spec i) : PMonad Unit (List Data)) σp).1,
      Integrity aag σp y.2 ∧ PasRefined aag y.2 := by
  have ok := fl4ArchDecode_spec_ok hp (rootAligned_of_entry X) (fun q sh sh' => lvUniq_of_entry X hI)
    (fun cte p hh => unmTbl_of_entry X hI hh.holder hh.cap)
    (fun cte p t a v hh => ptCapAligned_of_entry X hh.holder hh.cap)
    (fun hc' hx' hm => by
      obtain ⟨-, i', hinv, hok⟩ := decodeAsidControl_ok X hp hown hc' hx' hm
      rw [hinv]; exact hok)
    (fun hc' hx' hm => by
      obtain ⟨-, i', hinv, hok⟩ := decodeAsidPool_ok X hp (poolBase_of_entry X.toJStage3A hc'.holder hc'.cap) hc' hx' hm
      rw [hinv]; exact hok)
    hvcpu hvset hs2f hc hex h
  have ok' := VsArchInvOk.carry C hcd ok
  intro y hy
  exact archPerformInvocation_vs_step hp' (RootAlignedA.of_keep (vsKeep_of_carry C) (rootAligned_of_entry X)) hvs ok' hy

end

end

end Fl4ProofsA64.P4
