/-
P3 (aarch64, A64-P3 Lift 1b, rest part A): **`DecErrSpecPA` for page-table caps** (`PtCapA`).

A mapped Stage-2 page table's spec cap may carry a mapped address differing from `absCapA cap`'s (`CapEqA`). No error
branch of the spec decode of a mapped normal page table depends on that address (**`ptDec_errLeA`**), so the error of
`decInv_arch_jA` at `absCapA cap` transfers to the record's cap (**`DecErrSpecPA.pageTable`**).

Premises as `DecErrSpecPA.archVs`: [P] `K` (`ArchKeepsA`), [P] `hIpa` (`S2IpaE`), [J] `hvcR`, `hYAs`, `hPC`, `hFI`,
`hcO`, `hD` (`DeadDrop4KA`), `hPtMap`. No new named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.SpecFrA
import Fl4ProofsA64.P3.CapRelA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- Every error `m1` can return, `m2` returns too (from the same state, with the same final state). -/
def ErrLeA {β γ : Type} (m1 : SEMonad Unit β) (m2 : SEMonad Unit γ) : Prop :=
  ∀ (σ τ : Fl4SpecA64.State Unit) (e : SyscallError), (.error e, τ) ∈ (m1.run σ).1 → (.error e, τ) ∈ (m2.run σ).1

theorem ErrLeA.refl {β : Type} (m : SEMonad Unit β) : ErrLeA m m := fun _ _ _ h => h

theorem ErrLeA.bind {α β γ : Type} (m : SEMonad Unit α) {f : α → SEMonad Unit β} {g : α → SEMonad Unit γ}
    (h : ∀ x, ErrLeA (f x) (g x)) : ErrLeA (m >>= f) (m >>= g) := by
  intro σ τ e hm
  rw [ExceptT.run_bind] at hm ⊢
  obtain ⟨⟨r, σ1⟩, h1, h2⟩ := mem_bindA.1 hm
  refine mem_bindA.2 ⟨(r, σ1), h1, ?_⟩
  cases r with
  | error x =>
    have h3 : ((.error e : Except SyscallError β), τ) = (.error x, σ1) := h2
    obtain ⟨hx, rfl⟩ := Prod.mk.inj h3
    cases hx
    exact rfl
  | ok x => exact h x _ _ _ h2

theorem ErrLeA.ret {β γ : Type} (x : β) (m : SEMonad Unit γ) :
    ErrLeA (Fl4Spec.NonDetE.returnOk x : SEMonad Unit β) m := by
  intro σ τ e h
  have h' := (Prod.mk.inj (show ((.error e : Except SyscallError β), τ) = (.ok x, σ) from h)).1
  cases h'

theorem ErrLeA.liftME {β γ : Type} (f : β → γ) {m1 m2 : SEMonad Unit β} (h : ErrLeA m1 m2) :
    ErrLeA (Fl4Spec.NonDetE.liftME f m1) (Fl4Spec.NonDetE.liftME f m2) := by
  intro σ τ e hm
  unfold Fl4Spec.NonDetE.liftME at hm ⊢
  rw [ExceptT.run_bind] at hm ⊢
  obtain ⟨⟨r, σ1⟩, h1, h2⟩ := mem_bindA.1 hm
  cases r with
  | error x => exact mem_bindA.2 ⟨(.error x, σ1), h _ _ _ h1, h2⟩
  | ok x =>
    have h3 : ((.error e : Except SyscallError γ), τ) = (.ok (f x), σ1) := h2
    cases (Prod.mk.inj h3).1

/-- The spec's decode of a mapped normal page table (`decode_page_table_invocation`): errors do not depend on the
mapped address. -/
theorem ptSpecDec_errLeA (label : Data) (args : List Data) (cte : Fl4SpecA64.CslotPtr) (p : Fl4SpecA64.ObjRef)
    (asid : Fl4SpecA64.Asid) (v1 v2 : Fl4SpecA64.VSpaceRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    ErrLeA (decodePageTableInvocation (Z := Unit) label args cte (.pageTableCap p .normalPtT (some (asid, v1))) exs)
      (decodePageTableInvocation (Z := Unit) label args cte (.pageTableCap p .normalPtT (some (asid, v2))) exs) := by
  unfold decodePageTableInvocation
  split
  · exact ErrLeA.refl _
  split
  · refine ErrLeA.bind _ fun final => ?_
    refine ErrLeA.bind _ fun _ => ?_
    exact ErrLeA.ret _ _
  · exact ErrLeA.refl _

/-- FL4's arch decode of a mapped normal page table: errors do not depend on the mapped address. -/
theorem ptDec_errLeA (calling : Bool) (l : Fl4Label) (args : List Data) (xSlot : Fl4SpecA64.CapRef)
    (cte : Fl4SpecA64.CslotPtr) (p : Fl4SpecA64.ObjRef) (asid : Fl4SpecA64.Asid) (v1 v2 : Fl4SpecA64.VSpaceRef)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) :
    ErrLeA (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte
        (.pageTableCap p .normalPtT (some (asid, v1))) exs)
      (fl4ArchDecodeInvocation (Z := Unit) calling l args xSlot cte
        (.pageTableCap p .normalPtT (some (asid, v2))) exs) := by
  have spec : ErrLeA (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec <| archDecodeInvocation (Z := Unit)
        (specLabelWord l) args xSlot cte (.pageTableCap p .normalPtT (some (asid, v1))) exs)
      (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec <| archDecodeInvocation (Z := Unit)
        (specLabelWord l) args xSlot cte (.pageTableCap p .normalPtT (some (asid, v2))) exs) :=
    ErrLeA.liftME _ (ptSpecDec_errLeA _ _ _ _ _ _ _ _)
  unfold fl4ArchDecodeInvocation
  dsimp only
  split
  · split
    · simp only [Fl4Spec.NonDetE.whenE, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
        Fl4Spec.NonDetE.throwError, ndE_throw_bindD]
      exact ErrLeA.refl _
    · exact spec
  split
  · refine ErrLeA.bind _ fun k => ?_
    cases k with
    | none => exact spec
    | some k =>
      refine ErrLeA.bind _ fun final => ?_
      refine ErrLeA.bind _ fun _ => ?_
      exact ErrLeA.ret _ _
  · exact spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 8000000 in
/-- **`DecErrSpecPA` for page-table caps** (module docstring). -/
theorem DecErrSpecPA.pageTable (K : ArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hIpa : S2IpaE ar a) (hPC : PtCapInA Z (L.mem s)) (hFI : FinInvA Z.th (L.mem s) σ Z.G)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hD : ∀ u frame fi, capA st s u = .Untyped frame 12#u64 fi false →
      cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()) → DeadDrop4KA Z H frame fi)
    (hPtMap : ∀ (cap : capability.Cap) (lbl ptr : U64) (mp : Bool) (asid va : U64), cap = .PageTable ptr mp asid va → lbl = fl4_abi.label.ARMPageTableMap →
      UnmPtA Z.S1 Z.Y OS H.tcbs (L.mem s) σ ptr ∧ ptr ∉ S2PgE Z.X Z.T2 ∧ ptr ∉ Z.Y)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr PtCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hP hlab hsl hcr hok hab hbv
    gmi ggc glb gex gmrs
  obtain ⟨-, argsU, hargsE, hlen, hargsU⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have J3 := J.toJStage3A
  have Je := J3.toJEntA
  have hslO : cslotAddrA sl ∈ OS := J3.j5.2.1 _ (hab.isSlot Je.j.1.place)
  have hcov : SlotCov st OS s (cslotAddrA sl) := by rw [← hsl]; exact Q.cov
  have hext : ∀ x ∈ e.val, x ≠ 0#u64 → x ∈ OS := Q.hext
  have RS := J3.rsSiteA hext hslO hcov J.actW J.running J.cur
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    Je.j.1.cdt.tree.grow J3.j5.2.1 (fun x hx hn => J3.j5.2.2 x hx hn)
  have hcap : capAtA (L.mem s) (cslotAddrA sl) = capA st s r1.slot := by rw [hsl]; rfl
  obtain ⟨ptr, mp, asid, va, hcp⟩ : ∃ ptr mp asid va, capA st s r1.slot = .PageTable ptr mp asid va := by
    revert hP
    cases capA st s r1.slot <;> intro hP <;> first | exact ⟨_, _, _, _, rfl⟩ | exact hP.elim
  rw [hcp] at hcap hcr hd
  have K1 := decInv_arch_jA K Je RS hvcR J.tabS1 J.tabExt J3.ksbAligned J3.offAsE hYAs hIpa hPC hFI hTr
    (fun y hy hn => J3.j5.2.2 y hy hn) hcO hD sl hab hslO (.PageTable ptr mp asid va) trivial hcap info.label
    (msgLenA info buf) buf blocking calling donate false e argsU hlen hargsU (Fl4SpecA64.toBl cptr.bv) excaps hok
    false buffer (hPtMap _ _) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ h => by cases h)
  have hd' : syscall.decode_invocation st ar s a info.label (msgLenA info buf) (cslotAddrA sl)
      (.PageTable ptr mp asid va) blocking calling donate false buf e = ok (.Err x, s', a') := by
    rw [← hsl]; exact hd
  rw [hd', WP.spec_ok] at K1
  obtain ⟨-, -, e', hD', hrel⟩ := K1
  obtain ⟨e2, hxe⟩ := sys_of_vsErrRelA hrel
  refine ⟨e2, e', hxe, hrel, ?_⟩
  have hm : (.error e', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false info.label.bv (argsU.map UScalar.bv)
      (Fl4SpecA64.toBl cptr.bv) sl (absCapA (.PageTable ptr mp asid va)) excaps buffer).run σ).1 := by
    rw [hD']; exact Set.mem_singleton _
  rw [hlab]
  rcases hcr.2.eq_or_pt with hc | ⟨p', asid', va', hc⟩
  · rw [hc]; exact hm
  cases mp
  · have : c = absCapA (.PageTable ptr false asid va) := hcr.2.symm
    rw [this]; exact hm
  obtain ⟨asid2, va2, hc2, has, -⟩ := CapEqA.pt_mapped_iff.mp hcr.2
  have le : ErrLeA
      (fl4DecodeInvocation (Z := Unit) calling false info.label.bv (argsU.map UScalar.bv)
        (Fl4SpecA64.toBl cptr.bv) sl (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT
          (some (asidOfA asid, va.bv)))) excaps buffer)
      (fl4DecodeInvocation (Z := Unit) calling false info.label.bv (argsU.map UScalar.bv)
        (Fl4SpecA64.toBl cptr.bv) sl (.archObjectCap (.pageTableCap (specPtr ptr) .normalPtT
          (some (asid2, va2)))) excaps buffer) := by
    subst has
    exact ErrLeA.liftME _ (ptDec_errLeA _ _ _ _ _ _ _ _ _ _)
  rw [hc2]
  exact le _ _ _ hm

end

end

end Fl4ProofsA64.P3.ReplyErr
