/-
P3 (AArch64): the reply pop at the IPC and scheduler join.
The final TCB unlink is shared with reply removal below a stack head.
-/
import Fl4ProofsA64.P3.IpcScPopLinksA
import Fl4ProofsA64.P3.EpCancelIpcA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

/-- The spec state after clearing the reply's TCB and making that TCB inactive. -/
def replyUnlinkStateA (σ : State Unit) (t r : ObjRef) (x : Tcb) (xr : Reply) : State Unit :=
  stsAct (updK (updK σ r (.reply { xr with replyTcb := none })) t
    (.tcb { x with tcbState := .inactive })) t

private theorem unlinkTcbSpecA {σ : State Unit} {t r : ObjRef} {x : Tcb} {xr : Reply}
    (hk : σ.kheap t = some (.tcb x)) (hr : σ.kheap r = some (.reply xr))
    (hback : xr.replyTcb = some t)
    (hblock : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) :
    replyUnlinkTcb (Z := Unit) t r σ = ({((), replyUnlinkStateA σ t r x xr)}, False) := by
  have hrt : r ≠ t := by intro h; rw [h, hk] at hr; cases hr
  have hk' : (updK σ r (.reply { xr with replyTcb := none })).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, hk]
  unfold replyUnlinkTcb replyUnlinkStateA
  rw [nd_bind_one (getReply_eq hr), nd_bind_one (assert_true hback σ), nd_bind_one (getThreadState_eq hk),
    nd_bind_one (assert_true hblock σ), nd_bind_one (setReplyTcb_eq none hr)]
  exact setThreadState_eq .inactive hk'

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

theorem popStateWords {s : S} {σ : State Unit} (H : EpStateRel Z.T E R Bf (L.mem s) σ) :
    StEqA Z.T (L.mem s) σ :=
  fun _ ht _ hx => (H.at_tcb ht hx).st

theorem nextRawEq (s : S) (r : U64) :
    obj.Reply.next_raw st r s = ok (L.mem s (rNextA r)) := by
  unfold obj.Reply.next_raw
  simp [lift, bind_ok, L.read_eq, rNextA, layout.reply.NEXT]

theorem setNextRawEq (s : S) (r v : U64) :
    obj.Reply.set_next_raw st r s v = ok (L.wr s (rNextA r) v) := by
  unfold obj.Reply.set_next_raw
  simp [lift, bind_ok, L.write_eq, rNextA, layout.reply.NEXT]

theorem setNextZeroEq (s : S) (r : U64) :
    obj.Reply.set_next st r s 0#u64 false = ok (L.wr s (rNextA r) 0#u64) := by
  exact eq_of_spec_fd (WP.spec_mono (obj.Reply.set_next.val0 s r 0#u64) (fun _ h => h.trans (by rfl)))

theorem setPrevZeroEq (s : S) (r : U64) :
    obj.Reply.set_prev st r s 0#u64 = ok (L.wr s (rPrevA r) 0#u64) := by
  exact eq_of_spec_fd (WP.spec_mono (obj.Reply.set_prev.val s r 0#u64) (fun _ h => h.trans (by rfl)))

/-- The final unlink, including the state write, leaves the IPC stack words. -/
theorem unlinkReplyRelFrameA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack) {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R)
    (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (hblock : x.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    ipc.reply_unlink st s r t ⦃ s' => ∃ σ',
      replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧ ReplyIsolatedA (L.mem s') Z.C stack r ∧
      (∀ u ∈ Z.T, L.mem s' (core.num.U64.wrapping_add u 3664#u64) =
        L.mem s (core.num.U64.wrapping_add u 3664#u64)) ⦄ := by
  have hrt : specPtr r ≠ specPtr t := by intro e; rw [e, hk] at hkr; cases hkr
  have hta := PE.tcb t ht
  have hra := (a_rtcb PE hr).1
  set σ1 := updK σ (specPtr r) (.reply { xr with replyTcb := none }) with e1
  set σ2 := updK σ1 (specPtr t) (.tcb { x with tcbState := .inactive }) with e2
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x) := by
    rw [e1, updK_kheap, Function.update_of_ne hrt.symm, hk]
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb { x with tcbState := .inactive }) := by
    rw [e2, updK_kheap, Function.update_self]
  have hcase : runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState := by
    rcases hblock with h | ⟨ep, d, h⟩ <;> rw [h] <;> exact ⟨rfl, by intro e; cases e⟩
  unfold ipc.reply_unlink
  refine WP.spec_bind (obj.Reply.set_tcb.spec s r 0#u64) ?_
  rintro s1 rfl
  have he1 : EpStateRel Z.T E R Bf (L.mem (L.wr s (rTcbA r) 0#u64)) σ1 :=
    HE.upd_reply PE hr _ ((agree_wr (L := L) (s := s) (v := 0#u64) hra).mono fun b hb => by rw [rTcbA_val]; exact hb.2)
      (by rw [rd_wr_eq hra, optRef_zero])
  have hw1 : WritesIn st s (L.wr s (rTcbA r) 0#u64) (EWrite Z.T E R Bf) :=
    (writesIn_wr hra).mono fun b hb => by subst b; exact Or.inr (Or.inl ⟨r, hr, rTcbA_val r⟩)
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec _ t sched.TS_INACTIVE) ?_
  rintro s2 rfl
  obtain ⟨he2, hw2, hs2⟩ := write_state_rel PE _ σ1 he1 ht hkt1
    (notq_updR hq r { xr with replyTcb := none }) .inactive (by decide) sched.TS_INACTIVE
    (by rw [ts_inactive]; rfl)
  have hOnly : OnlyT σ σ2 (specPtr t) :=
    (OnlyT.refl σ _).updO _ (fun _ h => by cases h)
      |>.updP _
  have hNB := NoBlockE.only hk hkt2 hOnly (Or.inr (Or.inr ⟨rfl, hcase⟩))
  have H2 := H.stable (WritesIn.ew hw1 hw2) (fun _ hb => endpWriteOffRead H.toSchedSRN P hb)
    (endpSchedStep ((EpStep.reply hkr none).trans hs2)) hNB
  refine WP.spec_mono (schedule_tcb_refinesA H2 t (popStateWords he2)) ?_
  rintro s3 ⟨hwa, H3⟩
  have ep3 : EpStateRel Z.T E R Bf (L.mem s3) (stsAct σ2 (specPtr t)) :=
    he2.frame PE (fun b hb hf => hwa.mem_eq hb
      (fun eq => endpFootOffWrite H2.toSchedSRN P hf (eq.symm ▸ swAction H2))) (KView.stsAct' _ _)
  have hlinks : ∀ q ∈ R, L.mem s3 (rNextA q) = L.mem s (rNextA q) ∧ L.mem s3 (rPrevA q) = L.mem s (rPrevA q) := by
    intro q hq
    obtain ⟨ha, hv⟩ := replyNextPlaceA (Z := Z) PE hq
    obtain ⟨hb, hw⟩ := replyPrevPlaceA (Z := Z) PE hq
    have keep (k : U64) (hal : Aligned k) (hlo : q.val < k.val) (hhi : k.val < q.val + 32) :
        L.mem s3 k = L.mem s k :=
      (hwa.mem_eq hal (fun eq => (replyWordOffSchedA H2.toSchedSRN P hq (by omega) hhi).2
        (eq ▸ swAction H2))).trans ((WritesIn.ew hw1 hw2).mem_eq hal
          (fun h => replyLinkOffEp H.toSchedSRN P PE hq hlo hhi (EWrite.foot h)))
    exact ⟨keep _ ha (by omega) (by omega), keep _ hb (by omega) (by omega)⟩
  refine ⟨stsAct σ2 (specPtr t), unlinkTcbSpecA hk hkr hback hblock, H3, ep3, HS.frame hlinks ?_ ?_,
    ⟨hi.1, (hlinks r hr).1.trans hi.2.1, (hlinks r hr).2.trans hi.2.2⟩, ?_⟩
  · intro c hc y n hy
    have h1 : scNameA m c ≠ specPtr t := by intro e; rw [e, hk] at hy; cases hy
    have h2 : scNameA m c ≠ specPtr r := by intro e; rw [e, hkr] at hy; cases hy
    exact ⟨y, n, by rw [stsAct_kheap, e2, updK_kheap, Function.update_of_ne h1,
      e1, updK_kheap, Function.update_of_ne h2]; exact hy, rfl⟩
  · intro q hq y hy
    obtain ⟨z, hz, _⟩ := HE.reply q hq
    have h1 : specPtr q ≠ specPtr t := by intro e; rw [e, hk] at hz; cases hz
    rw [stsAct_kheap, e2, updK_kheap, Function.update_of_ne h1, e1, updK_kheap] at hy
    by_cases e : q = r
    · subst q
      rw [Function.update_self] at hy
      cases hy
      exact ⟨xr, hkr, rfl⟩
    · rw [Function.update_of_ne (fun ep => e (specPtr_inj ep))] at hy
      exact ⟨y, hy, rfl⟩

  · intro u hu
    have aligned : Aligned (core.num.U64.wrapping_add u 3664#u64) :=
      field_aligned (K := 3664#u64) (PE.tcb u hu) (by decide) (by decide)
    have off : ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add u 3664#u64) :=
      not_ew_offA PE hu (K := 3664#u64) (by decide) (by change ¬ TWOffN 3664; unfold TWOffN; omega) (by decide) (by decide)
    exact (hwa.mem_eq aligned (fun e => vcpuWordOffMcsA H2.toSchedSRN hu (e ▸ swAction H2))).trans
      ((WritesIn.ew hw1 hw2).mem_eq aligned off)

/-- Unlink a detached reply and retain the endpoint, scheduler, and stack relations. -/
theorem unlinkReplyRelA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack) {t r : U64} (ht : t ∈ Z.T) (hr : r ∈ R)
    (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    {x : Tcb} {xr : Reply} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hback : xr.replyTcb = some (specPtr t))
    (hblock : x.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, x.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    ipc.reply_unlink st s r t ⦃ s' => ∃ σ',
      replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
      ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack ∧ ReplyIsolatedA (L.mem s') Z.C stack r ⦄ :=
  WP.spec_mono (unlinkReplyRelFrameA H P PE HE HS ht hr hi hk hkr hback hblock hq)
    fun _ ⟨σ', h, H', HE', HS', hi', _⟩ => ⟨σ', h, H', HE', HS', hi'⟩

end Store
end
end Fl4ProofsA64.P3.Endp
