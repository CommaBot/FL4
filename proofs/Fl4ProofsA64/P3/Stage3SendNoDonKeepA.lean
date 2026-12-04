/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **spec facts of the non-donating reply-push call to a waiting receiver**
(`send_ipc_recv_pushNoDon_fpA`): a call with grant or grant-reply to a receiver blocked with a reply object that has
its own SC.

* **`replyPush_calleeScA`**: the spec `reply_push` with donation allowed to a callee with an SC is the one without.
* **`relIfBoundSc_noDonPushA`**: the receiver's `RelIfBoundSc` after the push (the body's `hReleased`): its own SC,
  released before the send (`RdA` of a waiting receiver), with the same refills and clock.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendDonateKeepA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

/-- **The spec `reply_push` with donation allowed, to a callee that already has an SC, donates nothing.** -/
theorem replyPush_calleeScA {σ : State Unit} {t d r : ObjRef} {x y : Tcb}
    (ht : σ.kheap t = some (.tcb x)) (hd : σ.kheap d = some (.tcb y)) (hsc : y.tcbSchedContext ≠ none) :
    replyPush (Z := Unit) t d r true σ = replyPush (Z := Unit) t d r false σ := by
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq _ ht), nd_bind_one (getTcbObjRef_eq _ ht)]
  rw [nd_bind_one (getTcbObjRef_eq _ hd), nd_bind_one (getTcbObjRef_eq _ hd)]
  simp [hsc]

section
open fl4_core_a64 Fl4ProofsA64.P1
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The receiver's `RelIfBoundSc` after the non-donating push** (module docstring). -/
theorem relIfBoundSc_noDonPushA {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb) (sf : S) {σ : State Unit}
    (hR : StateRelA th (L.mem sf) σ) (hV : SlotsValidA th (L.mem sf)) {t d : U64} {e : ObjRef} {z : Endpoint}
    (htr : th d = some .tcb) (hk : σ.kheap e = some (.endpoint z)) (z' : Endpoint)
    {xt xd : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hf : xt.tcbFault = none) (hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0)
    (hdsc : xd.tcbSchedContext ≠ none) (hrl : specPtr d ∉ σ.releaseQueue)
    (hRBd : RelIfBoundSc σ (specPtr d)) (badge : Badge) (g : Bool)
    (hcaps : g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) (r : ObjRef) :
    ∀ σ2 σ3 σ4,
      doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d)
        (updK σ e (.endpoint z')) = ({((), σ2)}, False) →
      replyUnlinkTcb (Z := Unit) (specPtr d) r σ2 = ({((), σ3)}, False) →
      replyPush (Z := Unit) (specPtr t) (specPtr d) r true σ3 = ({((), σ4)}, False) →
      RelIfBoundSc σ4 (specPtr d) := by
  intro σ2 σ3 σ4 hT hU hP
  set σ0 := updK σ e (.endpoint z') with hσ0
  have hte : specPtr t ≠ e := fun h => by rw [← h, hkt] at hk; cases hk
  have hde : specPtr d ≠ e := fun h => by rw [← h, hkd] at hk; cases hk
  have hkt0 : σ0.kheap (specPtr t) = some (.tcb xt) := by rw [hσ0, updK_kheap, Function.update_of_ne hte, hkt]
  have hkd0 : σ0.kheap (specPtr d) = some (.tcb xd) := by rw [hσ0, updK_kheap, Function.update_of_ne hde, hkd]
  have HS : SpecSchedA σ σ0 := by
    refine ⟨fun p => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases h : p = e
    · subst h
      exact Or.inr (Or.inr ⟨_, _, hk, by rw [hσ0, updK_kheap, Function.update_self],
        Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))⟩)
    · exact Or.inl (by rw [hσ0, updK_kheap, Function.update_of_ne h])
  have R0 : RfKA σ σ0 := RfKA.upd fun _ _ h => by cases h
  have m2 : ((), σ2) ∈ (doIpcTransfer (Z := Unit) (specPtr t) (some e) badge g (specPtr d) σ0).1 := by
    rw [hT]; exact Set.mem_singleton _
  have m3 : ((), σ3) ∈ (replyUnlinkTcb (Z := Unit) (specPtr d) r σ2).1 := by rw [hU]; exact Set.mem_singleton _
  have m4 : ((), σ4) ∈ (replyPush (Z := Unit) (specPtr t) (specPtr d) r true σ3).1 := by
    rw [hP]; exact Set.mem_singleton _
  have R2 : RfKA σ0 σ2 := doIpcTransfer_rfA hPl sf (hR.specSchedA HS) hV htr hkt0 hkd0 hf hal _ _ _ hcaps _ m2
  have R3 : RfKA σ2 σ3 := replyUnlinkTcb_rfA _ _ _ _ m3
  have R4 : RfKA σ3 σ4 := replyPush_rfA _ _ _ _ _ _ m4
  have RF : RfKA σ σ4 := PreO.trans R0 (PreO.trans R2 (PreO.trans R3 R4))
  -- the receiver's TCB keeps its SC along the transfer, the unlink and the (non-donating) push
  have K2 : SIKA σ.idleThread (fun p => p = specPtr d ∨ p = specPtr t) (fun _ => False) false σ0 σ2 :=
    doIpcTransfer_sikA hPl sf (hR.specSchedA HS) hV htr hkt0 hkd0 hf hal _ _ _ hcaps σ0 rfl _ m2
  have K3 : SIKA σ.idleThread (fun p => p = specPtr d ∨ p = specPtr t) (fun _ => False) false σ2 σ3 :=
    replyUnlinkTcb_sikA (i := σ.idleThread) (M := fun p => p = specPtr d ∨ p = specPtr t) (N := fun _ => False)
      (don := false) (specPtr d) r (Or.inl rfl) _ _ m3
  have K23 := K2.trans K3
  obtain ⟨xt3, hkt3, -⟩ := K23.tcbF hkt0
  obtain ⟨xd3, hkd3, gd⟩ := K23.tcbF hkd0
  have ed : xd3.tcbSchedContext = xd.tcbSchedContext := gd.sc.resolve_right fun c => by cases c.1
  have hP' : replyPush (Z := Unit) (specPtr t) (specPtr d) r false σ3 = ({((), σ4)}, False) :=
    (replyPush_calleeScA (r := r) hkt3 hkd3 (by rw [ed]; exact hdsc)).symm.trans hP
  have m4' : ((), σ4) ∈ (replyPush (Z := Unit) (specPtr t) (specPtr d) r false σ3).1 := by
    rw [hP']; exact Set.mem_singleton _
  have K4 : SIKA σ.idleThread (fun p => p = specPtr d ∨ p = specPtr t) (fun _ => False) false σ3 σ4 :=
    replyPush_noDon_sikA (specPtr t) (specPtr d) r (Or.inr rfl) σ3 _ m4'
  have K := K23.trans K4
  obtain ⟨xd4, hkd4, g4⟩ := K.tcbF hkd0
  have e4 : xd4.tcbSchedContext = xd.tcbSchedContext := g4.sc.resolve_right fun c => by cases c.1
  intro x scp y n hx hscp hy ha hnr
  have hxd : xd4 = x := KernelObject.tcb.inj (Option.some.inj (hkd4.symm.trans hx))
  subst hxd
  have hscp0 : xd.tcbSchedContext = some scp := e4.symm.trans hscp
  obtain ⟨y0, hy0, er, em⟩ := RF.2.2 _ _ _ hy
  have a0 : scActive y0 = true := by unfold scActive at ha ⊢; rw [← em]; exact ha
  have rel := hRBd xd scp y0 n hkd hscp0 hy0 a0 hrl
  unfold releasedSc at rel ⊢
  have eh : refillHd y = refillHd y0 := by unfold refillHd; rw [er]
  rw [RF.1, eh]
  exact rel

end

end

end Fl4ProofsA64.P3.Sched
