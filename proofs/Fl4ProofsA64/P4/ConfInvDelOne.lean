/-
P4 (DESIGN.md §9), confidentiality **C4, `capDeleteOne`** (l4v `cap_delete_one_reads_respects`).

`capDeleteOne slot` reads the cap, decides finality (`isFinalCap_agree`, under `[P] FinalObs`), runs `fastFinalise cap final` (a no-op for a non-final cap; for a final cap
the reply / endpoint / notification arm, supplied by the premise `hF`, discharged arm by arm in the following modules) and `emptySlot`. Between the two the CDT and every cap
are kept (`fastFinalise_presA`, `CE.fastFinalise`), so `emptySlot_rr` applies to the intermediate states.

Named premises: `[P] FinalObs` (see `ConfInvFinal1`); `hF`, the final-cap `fastFinalise` outcome. No `sorry`.
-/
import Fl4ProofsA64.P4.ConfInvFinal2
import Fl4ProofsA64.P4.AcFinCaps
import Fl4ProofsA64.P4.AcIpcPush
import Fl4ProofsA64.P3.DelEpRecA
import Fl4ProofsA64.P3.DelNtfnUnlinkA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

open Fl4ProofsA64.P3.Sched in
instance (g : Option ObjRef → Option ObjRef) : TcbSlotFn (tcbBoundNotificationUpdate g) := ⟨fun _ => ⟨rfl, rfl, rfl⟩⟩

open Fl4ProofsA64.P3.Sched in
instance (t : ObjRef) (v : Option ObjRef) : SPresInst (setTcbObjRef (Z := Unit) tcbBoundNotificationUpdate t v) :=
  ⟨threadSet_presA (tcbBoundNotificationUpdate fun _ => v) t⟩

open Fl4ProofsA64.P3.Sched in
/-- **`fastFinalise` is a scheduler step** (in particular it keeps the CDT and every IRQ state). -/
theorem fastFinalise_presA (cap : Cap) (f : Bool) : SPresA (fastFinalise (Z := Unit) cap f) := by
  cases cap with
  | nullCap => unfold fastFinalise; exact PresR.pure _
  | endpointCap p b r => unfold fastFinalise; exact PresR.when (cancelAllIpc_presA _)
  | notificationCap p b r =>
    unfold fastFinalise
    refine PresR.when ?_
    refine PresR.bind ?_ fun _ => PresR.bind ?_ fun _ => cancelAllSignals_presA _
    · unfold schedContextMaybeUnbindNtfn doUnbindNtfnSc
      spres
    · unfold unbindMaybeNotification doUnbindNotification
      spres
      all_goals (unfold NonDet.maybeM; split <;> spres)
  | replyCap r rr =>
    unfold fastFinalise
    refine PresR.when ?_
    unfold getReplyTcb NonDet.liftM
    spres
  | _ => unfold fastFinalise; exact PresR.fail

/-- A non-final cap is not finalised: `fastFinalise cap false` leaves the state alone (or has no outcome). -/
theorem fastFinalise_false {cap : Cap} {σ : State Unit} {x : Unit × State Unit}
    (h : x ∈ ((fastFinalise cap false : SMonad Unit Unit) σ).1) : x = ((), σ) := by
  cases cap with
  | nullCap => unfold fastFinalise at h; exact pure_mem h
  | endpointCap p b r =>
    unfold fastFinalise at h
    rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hc (by decide)
    · exact e
  | notificationCap p b r =>
    unfold fastFinalise at h
    rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hc (by decide)
    · exact e
  | replyCap r rr =>
    unfold fastFinalise at h
    rcases when_memS h with ⟨hc, -⟩ | ⟨-, e⟩
    · exact absurd hc (by decide)
    · exact e
  | _ => unfold fastFinalise at h; simp [NonDet.fail] at h

/-- **One run of `capDeleteOne`**: it reads the cap, and either does nothing (null cap) or finalises (`fastFinalise` with the finality flag) and empties the slot. -/
theorem capDeleteOne_decomp {σ : State Unit} {slot : CslotPtr} {x : Unit × State Unit}
    (h : x ∈ ((capDeleteOne slot : SMonad Unit Unit) σ).1) :
    ∃ cap, capsOfState σ slot = some cap ∧
      ((cap = .nullCap ∧ x = ((), σ)) ∨ (cap ≠ .nullCap ∧ ∃ s4, ((), s4) ∈ ((fastFinalise cap (decide (isFinalCap' cap σ)) : SMonad Unit Unit) σ).1 ∧
        x ∈ ((emptySlot slot .nullCap : SMonad Unit Unit) s4).1)) := by
  unfold capDeleteOne at h
  obtain ⟨⟨cap, s1⟩, w2, v2⟩ := bind_mem h
  obtain ⟨hsc, es⟩ := getCap_memC w2
  have es' : s1 = σ := es
  rw [es'] at v2
  refine ⟨cap, hsc, ?_⟩
  unfold NonDet.unless at v2
  split at v2
  · rename_i hn
    left
    exact ⟨by simpa using hn, pure_mem v2⟩
  · rename_i hn
    right
    refine ⟨by simpa using hn, ?_⟩
    obtain ⟨⟨f, s2⟩, w3, v3⟩ := bind_mem v2
    have e3 : (f, s2) = (decide (isFinalCap' cap σ), σ) := w3
    obtain ⟨hf1, hf2⟩ := Prod.mk.inj e3
    subst hf1 hf2
    obtain ⟨⟨u4, s4⟩, w4, v4⟩ := bind_mem v3
    exact ⟨s4, w4, v4⟩

/-- **`capDeleteOne` at an observed slot** (l4v `cap_delete_one_reads_respects`). `hF`: the final-cap `fastFinalise` arms respect the equivalence (the reply / endpoint /
notification arms, proved separately); a non-final cap changes nothing. -/
theorem capDeleteOne_rr (aag : PASA L) (l : L) {s t : State Unit} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {slot : CslotPtr}
    (hsl : aag.canRead slot.1) (hcs : CdtSame aag s slot) (hct : CdtSame aag t slot)
    (hfs : ∀ cap, capsOfState s slot = some cap → FinalObs aag s cap) (hft : ∀ cap, capsOfState t slot = some cap → FinalObs aag t cap)
    (hF : ∀ cap, capsOfState s slot = some cap → isFinalCap' cap s → ∀ x ∈ ((fastFinalise cap true : SMonad Unit Unit) s).1,
      ∀ y ∈ ((fastFinalise cap true : SMonad Unit Unit) t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    {x y : Unit × State Unit} (hx : x ∈ ((capDeleteOne slot : SMonad Unit Unit) s).1)
    (hy : y ∈ ((capDeleteOne slot : SMonad Unit Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨cap, hc, hx'⟩ := capDeleteOne_decomp hx
  obtain ⟨cap', hc', hy'⟩ := capDeleteOne_decomp hy
  have hkh : s.kheap slot.1 = t.kheap slot.1 := kheap_eq_of_obs hI hA (Or.inl hsl)
  have hcaps : capsOfState s slot = capsOfState t slot := by unfold capsOfState; rw [hkh]
  obtain rfl : cap = cap' := by
    rw [hcaps] at hc
    exact Option.some.inj (hc.symm.trans hc')
  rcases hx' with ⟨hn, rfl⟩ | ⟨hn, s4, h4, hx4⟩ <;> rcases hy' with ⟨hn', rfl⟩ | ⟨hn', t4, h4', hy4⟩
  · exact ⟨hI, hA⟩
  · exact absurd hn hn'
  · exact absurd hn' hn
  · have hag := isFinalCap_agree hI hA cap (hfs cap hc) (hft cap hc')
    have hnl : ∀ irq, Cap.nullCap ≠ .irqHandlerCap irq := fun _ h => by cases h
    have hcd1 : s4.cdt = s.cdt := (fastFinalise_presA cap _ s ((), s4) h4).1.cdt
    have hcd2 : t4.cdt = t.cdt := (fastFinalise_presA cap _ t ((), t4) h4').1.cdt
    have hc1 : CdtSame aag s4 slot := fun z hz => hcs z (by rw [← hcd1]; exact hz)
    have hc2 : CdtSame aag t4 slot := fun z hz => hct z (by rw [← hcd2]; exact hz)
    by_cases hfin : isFinalCap' cap s
    · have hfin' : isFinalCap' cap t := hag.mp hfin
      rw [decide_eq_true hfin] at h4
      rw [decide_eq_true hfin'] at h4'
      obtain ⟨hI4, hA4⟩ := hF cap hc hfin _ h4 _ h4'
      exact emptySlot_rr aag l hI4 hA4 hsl hnl hc1 hc2 hx4 hy4
    · have hfin' : ¬ isFinalCap' cap t := fun h => hfin (hag.mpr h)
      rw [decide_eq_false hfin] at h4
      rw [decide_eq_false hfin'] at h4'
      have e1 := fastFinalise_false h4
      have e2 := fastFinalise_false h4'
      have e1' : s4 = s := (Prod.mk.inj e1).2
      have e2' : t4 = t := (Prod.mk.inj e2).2
      subst e1' e2'
      exact emptySlot_rr aag l hI hA hsl hnl hc1 hc2 hx4 hy4

end

end Fl4ProofsA64.P4
