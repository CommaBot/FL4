/-
P4 (DESIGN.md §9), confidentiality **C4 invoke, TCB: `checkCapAt`** (the cap-slot test inside `installTcbCap`; first piece of `threadControlCaps` / `threadControlSched`).

`checkCapAt cap slot m` reads the cap at `slot` and runs `m` when `sameObjectAs cap cap'`. At a readable slot both runs read the same cap and keep their states, so the same branch is taken
(`checkCapAt_rr`): the equivalences of `m` are those of the whole. The `installTcbCap` composition (`capDelete_rr`, `checkCapAt_rr`, `capInsert_rrD`) is next. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvCdtList
import Fl4ProofsA64.P4.ConfInvCapInsert
import Fl4ProofsA64.P4.ConfInvRecDel
import Fl4ProofsA64.P4.AcCsLookup

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L : Type}

/-- **`checkCapAt` at a readable slot.** -/
theorem checkCapAt_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {cap : Cap}
    {slot : CslotPtr} (hsl : aag.canRead slot.1) {m : SMonad DetExt Unit}
    (hm : ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((checkCapAt cap slot m : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold checkCapAt at hx hy
  obtain ⟨⟨c1, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨c2, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsl h1 g1
  simp only at hc hs1 ht1
  subst hc hs1 ht1
  unfold NonDet.when at hx1 hy1
  by_cases hsame : sameObjectAs cap c1
  · rw [if_pos hsame] at hx1 hy1
    exact hm x hx1 y hy1
  · rw [if_neg hsame] at hx1 hy1
    obtain rfl := pure_mem hx1
    obtain rfl := pure_mem hy1
    exact ⟨hI, hA⟩

/-- **`installTcbCap` of one slot** (l4v `install_tcb_cap_reads_respects`): `capDelete` of the TCB's slot, then, for a non-null new cap, the two `checkCapAt` tests and `capInsert`.
`hCP` [P]: the CDT parents of the source slot and of the TCB's slot stay in their labels through the deletion (`CdtLab` is kept by `capDelete`; `emptySlot_cdtLab` is its one-slot form). -/
theorem installTcbCap_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) {target : ObjRef} {slot : CslotPtr} {n : Nat}
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (R : RdR aag l K (.cTEDeleteCall (target, tcbCnodeIndex n) true) s t) {newCap : Cap} {srcSlot : CslotPtr}
    (hsrc : aag.canRead srcSlot.1) (hslot : aag.canRead slot.1) (htgt : aag.canRead target) (hlab : aag.objAbs srcSlot.1 = aag.objAbs target)
    (hCPs : ∀ s', (Except.ok (), s') ∈ ((capDelete (target, tcbCnodeIndex n)).run s).1 →
      CdtParentSame aag s' srcSlot ∧ CdtParentSame aag s' (target, tcbCnodeIndex n))
    (hCPt : ∀ t', (Except.ok (), t') ∈ ((capDelete (target, tcbCnodeIndex n)).run t).1 →
      CdtParentSame aag t' srcSlot ∧ CdtParentSame aag t' (target, tcbCnodeIndex n))
    {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((installTcbCap target slot n (some (newCap, srcSlot)) : PMonad DetExt Unit).run s).1)
    (hy : y ∈ ((installTcbCap target slot n (some (newCap, srcSlot)) : PMonad DetExt Unit).run t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold installTcbCap at hx hy
  rcases bindE_mem hx with ⟨u, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
  · rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · obtain ⟨-, hI1, hA1⟩ := capDelete_rr ctx R h1 g1
      obtain ⟨hps, hpd⟩ := hCPs s1 h1
      obtain ⟨hpts, hptd⟩ := hCPt t1 g1
      unfold NonDetE.unlessE at hx1 hy1
      by_cases hn : newCap = .nullCap
      · rw [if_pos hn] at hx1 hy1
        have ex := returnOkE_mem hx1
        have ey := returnOkE_mem hy1
        subst ex ey
        exact ⟨rfl, hI1, hA1⟩
      · rw [if_neg hn] at hx1 hy1
        obtain ⟨a, sa, ha, ex⟩ := liftE_mem hx1
        obtain ⟨b, tb, hb, ey⟩ := liftE_mem hy1
        subst ex ey
        refine ⟨rfl, ?_⟩
        refine checkCapAt_rr aag l hI1 hA1 hsrc (fun x' hx' y' hy' => ?_) ha hb
        exact checkCapAt_rr aag l hI1 hA1 hslot (fun x'' hx'' y'' hy'' =>
          capInsert_rrD aag l hI1 hA1 hsrc htgt hlab hps hpd hpts hptd hx'' hy'') hx' hy'
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
  · rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
    · exact ⟨rfl, (capDelete_rr ctx R h1 g1).2⟩

end

end Fl4ProofsA64.P4
