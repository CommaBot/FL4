/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`DecErrSpecPA` for the VSpace / ASID / Frame caps**, from `decInv_arch_jA`.

`decInv_arch_jA`'s `Err` branch (`VsErrPostA`) is the spec's error with the state kept: FL4's `Err x` is `VsErrRelA`-related
to an `e'` the spec decode of the same cap and message returns. The record supplies `JEntA`, `RsSiteA`, `TreeA`, `hnul`, the
slot facts and `ksbAligned`/`offAsE`/`tabS1`/`tabExt` as in `Stage3LiftFlushA`; everything the theorem asks beyond that is a
premise of this one (the same names as `decInv_arch_jA`'s): [P] `K` (`ArchKeepsA`), [P] `hIpa` (`S2IpaE`), [J] `hvcR`,
`hYAs`, `hPC`, `hFI`, `hcO`, `hD` (`DeadDrop4KA`), `hPtMap`, `hAsidAssign` (E0.5c: the subframe site's 2 MiB alignment / canonicality of a Large RAM frame
cap is derived here from `FrAt` + `HeapOK.align` and the cap decoder's `EncWf`, not a site premise).

New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.Stage3VsArmFactsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 8000000 in
/-- **`DecErrSpecPA` for the VSpace / ASID / Frame caps** (module docstring). -/
theorem DecErrSpecPA.archVs (K : ArchKeepsA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hvcR : ∀ v ∈ Z.V, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      wa (L.curW s) K ≠ v ∧ wa (L.curW s) K ≠ wa v 24#u64)
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j))
    (hIpa : S2IpaE ar a) (hPC : PtCapInA Z (L.mem s)) (hFI : FinInvA Z.th (L.mem s) σ Z.G)
    (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (hD : ∀ u frame fi, capA st s u = .Untyped frame 12#u64 fi false →
      cdt.ensure_no_children st s u = ok (core.result.Result.Ok ()) → DeadDrop4KA Z H frame fi)
    (hPtMap : PtMapSiteA st Z H OS σ s)
    (hAsidAssign : ∀ (cap : capability.Cap) (lbl p base : U64), cap = .AsidPool p base → lbl = fl4_abi.label.ARMASIDPoolAssign →
      ∀ u ∈ OS, ∀ k root oldAsid oldVa, capA st s u = assignUnmappedA k root oldAsid oldVa →
        UnmRootAssignA k (L.mem s) σ root)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr VsCapA := by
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
  have K1 := decInv_arch_jA K Je RS hvcR J.tabS1 J.tabExt J3.ksbAligned J3.offAsE hYAs hIpa hPC hFI hTr
    (fun y hy hn => J3.j5.2.2 y hy hn) hcO hD sl hab hslO (capA st s r1.slot) hP.1 hcap info.label (msgLenA info buf) buf
    blocking calling donate false e argsU hlen hargsU (Fl4SpecA64.toBl cptr.bv) excaps hok false buffer
    (fun ptr' mp' asid' va' hc _ hmp => hPtMap (cslotAddrA sl) hslO ptr' asid' va' (by subst hmp; rw [← hsl]; exact hc))
    (fun fp sz rt dev mp e asid va hc _ => J.frPlA hslO (by rw [← hsl]; exact hc)
      (J3.capWfA (hab.isSlot Je.j.1.place)))
    (fun fp sz rt dev mp e asid va hc _ hsz hdev => by
      subst hsz hdev
      have hc' : capA st s (cslotAddrA sl) = .Frame fp .Large rt false mp e asid va := by rw [← hsl]; exact hc
      obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits7, KLv, W⟩ := J7A.unp J3.j7
      have hH : FrAt H fp 21#u64 := W.cc.fo (cslotAddrA sl) hslO fp .Large rt mp e asid va hc' 21#u64 rfl
      have hal := hH.al J3.sys.ent.heap
      have hw : CapRt.EncWf (capAtA (L.mem s) (cslotAddrA sl)) := CapRt.decodeF_encWf _ _
      rw [show capAtA (L.mem s) (cslotAddrA sl) = .Frame fp .Large rt false mp e asid va from hc'] at hw
      refine ⟨by simpa using hal, ?_⟩
      cases e <;> exact hw.1)
    (hAsidAssign _ _)
    (fun sl' hab' ptr' asid' va' hc hf' => J.finPtOtherA hab' hc hf')
  have hd' : syscall.decode_invocation st ar s a info.label (msgLenA info buf) (cslotAddrA sl) (capA st s r1.slot)
      blocking calling donate false buf e = ok (.Err x, s', a') := by rw [← hsl]; exact hd
  rw [hd', WP.spec_ok] at K1
  obtain ⟨-, -, e', hD', hrel⟩ := K1
  obtain ⟨e2, hxe⟩ := sys_of_vsErrRelA hrel
  refine ⟨e2, e', hxe, hrel, ?_⟩
  have hc2 : c = absCapA (capA st s r1.slot) := by
    have hce := hcr.2
    have hnp := hP.2
    generalize capA st s r1.slot = cap at hce hnp ⊢
    cases cap <;> first | exact hce.symm | exact absurd trivial hnp
  rw [hc2, hlab, hD']
  exact Set.mem_singleton _

end

end

end Fl4ProofsA64.P3.ReplyErr
