/-
P3 (AArch64): the reply link and caller block shared by both `reply_push` branches.
The endpoint scheduler interface supplies only its usual step and block laws.
-/
import Fl4ProofsA64.P3.EpSendBlkA
import Fl4ProofsA64.P3.EpCancelA
import Fl4ProofsA64.P1.QueueAppend

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}

private theorem blockOnReplyWrites (P : EPlaced T E R Bf) {s : S} {t r : U64} (ht : t ∈ T) :
    let s' := L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r
    Agree (L.mem s) (L.mem s') (fun b => EFoot T E R Bf b ∧ ¬ TF t b) ∧
      Agree (L.mem s) (L.mem s') (TStatA t) ∧
      (L.mem s' (stA t)).val = 5 ∧ L.mem s' (tReplyA t) = r ∧
      WritesIn st s s' (EWrite T E R Bf) := by
  intro s'
  have htA := P.tcb t ht
  have hs := a_st htA
  have hr := a_reply htA
  have vs := val_st htA
  have vr := val_reply htA
  have ha := agree_wr2A (L := L) (s := s) (v := sched.TS_BLOCKED_ON_REPLY) (w := r) hs.1 hr.1
  refine ⟨ha.mono (fun _ h => ⟨fun eq => h.2 (TF.of_val hs.2 eq), fun eq => h.2 (TF.of_val hr.2 eq)⟩),
    ha.mono (fun _ h => by have := h.2; rw [vs, vr]; omega), ?_, L.mem_wr_same hr.1, ?_⟩
  · change (L.mem (L.wr (L.wr s _ _) _ _) _).val = _
    rw [L.mem_wr_ne hr.1 hs.1 (by rw [vr, vs]; omega), L.mem_wr_same hs.1]
    unfold sched.TS_BLOCKED_ON_REPLY
    rfl
  · exact ((wr_ewrite (E := E) (R := R) (Bf := Bf) ht
      (twf_ofA 3328 vs (by unfold TWOffN; omega)) hs.1 s _).trans
      (wr_ewrite (E := E) (R := R) (Bf := Bf) ht
        (twf_ofA 3360 vr (by unfold TWOffN; omega)) hr.1 _ _)).mono (fun _ h => h.elim id id)

/-- Block the caller on a reply and update the scheduling action. -/
theorem blockOnReplyA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {s : S} {σ : State Unit} (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) (r : U64) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr t)) (hRB : RelIfBound σ (specPtr t))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t) (hIdle : specPtr t ≠ σ.idleThread) :
    sched.set_blocked_on_reply st s t r ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .blockedOnReply (specPtr r) })) (specPtr t)) ⦄ := by
  unfold sched.set_blocked_on_reply
  refine WP.spec_bind (obj.Tcb.set_state.spec (L := L) s t _) ?_
  rintro s1 rfl
  refine WP.spec_bind (obj.Tcb.set_reply_obj.wr (L := L) _ t r) ?_
  rintro s2 rfl
  obtain ⟨hAgree, hFields, hst, hrep, hW⟩ := blockOnReplyWrites (st := st) P (s := s) (r := r) ht
  let y : Tcb := { x with tcbState := .blockedOnReply (specPtr r) }
  have hX : TcbRelE R (L.mem (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_REPLY) (tReplyA t) r)) t y := by
    refine (hR.at_tcb ht hk).restateA (P.tcb t ht) hFields rfl rfl rfl rfl hst ?_ ?_ ?_ ?_
    · intro e h
      cases h
    · intro e d h
      cases h
    · intro e r d h
      cases h
    · intro r' h
      cases h
      rw [hrep]
  have hRel := hR.upd_tcb P ht y hAgree (Or.inl hEp) hX
  have hS := O.block _ _ _ _ t hSR hQ hRB hAct hIdle hW (EpStep.tcb hk y.tcbState x.tcbArch)
    (fun p x' y' h0 h1 hp => by
      rw [updK_kheap, Function.update_of_ne hp, h0] at h1
      cases h1
      exact ⟨rfl, id⟩)
  refine WP.spec_mono (O.scheduleTcb _ _ _ hRel hS ht) ?_
  rintro s' ⟨hf, hnew⟩
  exact ⟨hRel.frame P hf (KView.stsAct' _ _), hnew⟩

/-- Link the reply to the caller, keeping the scheduler relation. -/
theorem linkReplyA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    {s : S} {σ : State Unit} (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t r : U64} (ht : t ∈ T) (hr : r ∈ R) {x : Reply} (hk : σ.kheap (specPtr r) = some (.reply x)) :
    obj.Reply.set_tcb st r s t ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (updK σ (specPtr r) (.reply { x with replyTcb := some (specPtr t) })) ∧
      SR s' (updK σ (specPtr r) (.reply { x with replyTcb := some (specPtr t) })) ⦄ := by
  refine WP.spec_mono (obj.Reply.set_tcb.spec (L := L) s r t) ?_
  rintro s' rfl
  have ha := a_rtcb P hr
  have hA := agree_wr (L := L) (s := s) (v := t) ha.1
  have ht0 : t ≠ 0#u64 := fun h => (P.tcb t ht).ne0 (by rw [h]; rfl)
  have hW := (writesIn_wr (st := st) (s := s) (v := t) ha.1).mono
    (fun b eq => show EWrite T E R Bf b from Or.inr (Or.inl ⟨r, hr, by rw [eq, rTcbA_val]⟩))
  refine ⟨hR.upd_reply P hr _ (hA.mono (fun b h => by rw [rTcbA_val]; exact h.2)) ?_,
    O.stable _ _ _ _ hSR hW (EpStep.reply hk _) (NoBlockE.updO _ _ (by intro y eq; cases eq))⟩
  rw [L.mem_wr_same ha.1, optRef_ne ht0]

private theorem noDonationPushSpec {σ : State Unit} {t d r : ObjRef} {x y : Tcb} {xr : Reply}
    (ht : σ.kheap t = some (.tcb x)) (hd : σ.kheap d = some (.tcb y)) (hr : σ.kheap r = some (.reply xr))
    (ht' : (updK σ r (.reply { xr with replyTcb := some t })).kheap t = some (.tcb x)) :
    replyPush (Z := Unit) t d r false σ =
      ({((), stsAct (updK (updK σ r (.reply { xr with replyTcb := some t })) t
        (.tcb { x with tcbState := .blockedOnReply r })) t)}, False) := by
  unfold replyPush
  rw [nd_bind_one (getTcbObjRef_eq _ ht), nd_bind_one (getTcbObjRef_eq _ hd),
    nd_bind_one (setReplyTcb_eq _ hr), nd_bind_one (setThreadState_eq _ ht')]
  simp [Fl4Spec.NonDet.when, Fl4Spec.NonDet.pure]

/-- Non-donating `reply_push`, including the direct caller block and reply backlink. -/
theorem reply_push_noDonateA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t d r : U64} (ht : t ∈ T) (hd : d ∈ T) (hr : r ∈ R) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hEp : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hQ : NotQueued σ (specPtr t)) (hRB : RelIfBound σ (specPtr t))
    (hAct : ∀ u, σ.schedulerAction = .switchThread u → u ≠ specPtr t) (hIdle : specPtr t ≠ σ.idleThread) :
    ipc.reply_push st ar s a t d r false ⦃ out => out.2 = a ∧ ∃ σ',
      replyPush (Z := Unit) (specPtr t) (specPtr d) (specPtr r) false σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem out.1) σ' ∧ SR out.1 σ' ⦄ := by
  obtain ⟨xr, hkr, _⟩ := hR.reply r hr
  obtain ⟨xd, hkd, _⟩ := hR.tcb d hd
  have htr := kheap_ne hk hkr (by intro o e f; rw [← e] at f; cases f)
  let σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := some (specPtr t) })
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x) := by
    simp [σ1, htr, hk]
  have hEp1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    by_cases h : specPtr e = specPtr r
    · simp [σ1, h] at hz
    · exact hEp e he z (by simpa [σ1, h] using hz)
  have hRB1 : RelIfBound σ1 (specPtr t) :=
    RelIfBound.keep hRB rfl rfl (fun x' hx => by rw [hkt1] at hx; cases hx; exact ⟨x, hk, rfl⟩)
      (fun p y n hy => by
        by_cases e : p = specPtr r
        · simp [σ1, e] at hy
        · simpa [σ1, e] using hy)
  have hsp := noDonationPushSpec hk hkd hkr hkt1
  unfold ipc.reply_push
  refine WP.spec_bind (obj.Tcb.sc.spec (L := L) s t) ?_
  rintro sc _
  refine WP.spec_bind (linkReplyA O P hR hSR ht hr hkr) ?_
  rintro s1 ⟨hR1, hS1⟩
  refine WP.spec_bind (blockOnReplyA O P hR1 hS1 ht r hkt1 hEp1 hQ hRB1 hAct hIdle) ?_
  rintro s2 ⟨hR2, hS2⟩
  refine WP.spec_bind (obj.Sc.is_null.spec sc) ?_
  rintro b hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine WP.spec_bind (obj.Tcb.sc.spec (L := L) s2 d) ?_
    rintro dsc _
    split_ifs <;> exact (WP.spec_ok _).2 ⟨rfl, _, hsp, hR2, hS2⟩
  · exact (WP.spec_ok _).2 ⟨rfl, _, hsp, hR2, hS2⟩

end
end Fl4ProofsA64.P3.Endp
