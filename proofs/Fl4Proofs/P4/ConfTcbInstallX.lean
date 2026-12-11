/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `checkCapAt` and `installTcbCap`** (l4v `install_tcb_cap_reads_respects`; the A64
`ConfInvTcbInstall`). Unlike the A64 file the CDT parents after the deletion are not premised: `capDelete` keeps `PasRefined`
(`RdCtxX.good`), which gives them. Premises: `RdCtxX` (**[W]**/**[P]**) with `X86HwP`; **[S]** readability and labels. No [J].
-/
import Fl4Proofs.P4.ConfRevokeX
import Fl4Proofs.P4.ConfCsInsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **`checkCapAt` at a readable slot**: both runs take the same branch. -/
theorem xtcap_check_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {cap : Cap} {slot : CslotPtr} (hsl : aag.canRead slot.1) {m : SMonad DetExt Unit}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold checkCapAt at hx hy
  obtain ⟨⟨c1, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨c2, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsl h1 g1
  simp only at hc hs1 ht1
  rw [← hc, ht1] at hy1
  rw [hs1] at hx1
  rcases when_memS hx1 with ⟨hb, mx⟩ | ⟨hb, e⟩ <;> rcases when_memS hy1 with ⟨hb', my⟩ | ⟨hb', e'⟩
  · exact hm x mx y my
  · exact absurd hb hb'
  · exact absurd hb' hb
  · rw [e, e']; exact ⟨hI, hA⟩

/-- The guarded insertion of `installTcbCap` and of the buffer frame, at CSlot `n` of `target`. -/
theorem xtcap_insert_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : CdtLab aag s) (ht : CdtLab aag t) {target : ObjRef} {slot srcSlot : CslotPtr} {n : Nat} {newCap : Cap}
    (hsrc : aag.canRead srcSlot.1) (hslot : aag.canRead slot.1) (htgt : aag.canRead target)
    (hlab : aag.objAbs srcSlot.1 = aag.objAbs target) {x y : Unit × State DetExt}
    (hx : x ∈ ((checkCapAt newCap srcSlot (checkCapAt (.threadCap target) slot
      (capInsert newCap srcSlot (target, tcbCnodeIndex n))) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkCapAt newCap srcSlot (checkCapAt (.threadCap target) slot
      (capInsert newCap srcSlot (target, tcbCnodeIndex n))) : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  refine xtcap_check_rr hI hA hsrc (fun a ha b hb => ?_) hx hy
  refine xtcap_check_rr hI hA hslot (fun c hc d hd => ?_) ha hb
  exact (capInsert_rr hI hA newCap hsrc htgt hlab (hs.parent _) (hs.parent _) (ht.parent _) (ht.parent _) hc hd).2

/-- What installing a cap into CSlot `n` of `target` needs of the two start states: the deletion's premises and the new cap's source. -/
def XtcapPre (aag : PASX L) (l : L) (K : State DetExt → Prop) (s t : State DetExt) (target : ObjRef) (n : Nat)
    (slotOpt : Option (Cap × CslotPtr)) : Prop :=
  ∀ newCap src, slotOpt = some (newCap, src) → RdRX aag l K (.cTEDeleteCall (target, tcbCnodeIndex n) true) s t ∧
    aag.canRead src.1 ∧ aag.objAbs src.1 = aag.objAbs target

/-- **`install_tcb_cap_reads_respects`**. -/
theorem installTcbCap_rr [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {target : ObjRef} {slot : CslotPtr} {n : Nat}
    {slotOpt : Option (Cap × CslotPtr)} (h : XtcapPre aag l K s t target n slotOpt) (hslot : aag.canRead slot.1)
    (htgt : aag.canRead target) {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((installTcbCap target slot n slotOpt : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((installTcbCap target slot n slotOpt : PMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases slotOpt with
  | none =>
    rw [returnOkE_mem hx, returnOkE_mem hy]; exact ⟨rfl, hI, hA⟩
  | some p =>
    obtain ⟨newCap, src⟩ := p
    obtain ⟨R, hsrc, hlab⟩ := h newCap src rfl
    unfold installTcbCap at hx hy
    dsimp only at hx hy
    rcases bindE_mem hx with ⟨u, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
    swap
    · rcases bindE_mem hy with ⟨u', t1, g1, -⟩ | ⟨e', t1, g1, rfl⟩
      · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
      · exact capDelete_rr ctx R h1 g1
    rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    swap
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
    obtain ⟨-, hI1, hA1⟩ := capDelete_rr ctx R h1 g1
    have ps := capDelete_good ctx R.ps R.ks R.pre h1
    have pt := capDelete_good ctx R.pt R.kt R.pre g1
    unfold NonDetE.unlessE at hx1 hy1
    split_ifs at hx1 hy1
    · rw [returnOkE_mem hx1, returnOkE_mem hy1]; exact ⟨rfl, hI1, hA1⟩
    · obtain ⟨a, sa, ha, rfl⟩ := liftE_mem hx1
      obtain ⟨b, tb, hb, rfl⟩ := liftE_mem hy1
      exact ⟨show (Except.ok a : Except Unit Unit) = Except.ok b from congrArg _ (Subsingleton.elim a b),
        xtcap_insert_rr hI1 hA1 (CdtLab.ofPas ps.1 ctx.wf) (CdtLab.ofPas pt.1 ctx.wf) hsrc hslot htgt hlab ha hb⟩

end

end Fl4Proofs.P4
