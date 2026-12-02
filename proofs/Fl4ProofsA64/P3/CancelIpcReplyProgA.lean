/-
P3 (AArch64): the spec equations, notification frames and program forms of the
`BlockedOnReply` arm of `cancel_ipc` (`CancelIpcReplyA`).

No named premise.
-/
import Fl4ProofsA64.P3.CancelSchedA
import Fl4ProofsA64.P3.CancelIpcFootA
import Fl4ProofsA64.P3.CancelIpcKeepA
import Fl4ProofsA64.P3.ReplyRemoveAllFootA
import Fl4ProofsA64.P3.ReplyStackPopAllA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

/-! ## Spec side -/

section Spec

theorem cancelIpc_replyEqA {σ : State Unit} {t r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) :
    cancelIpc (Z := Unit) t σ = replyRemoveTcb (Z := Unit) t r (updK σ t (.tcb { x with tcbFault := none })) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk), hs]

theorem replyRemoveTcb_noneA {σ : State Unit} {t r : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) (hf : scWithReply r σ = none) :
    replyRemoveTcb (Z := Unit) t r σ = replyUnlinkTcb (Z := Unit) t r σ := by
  unfold replyRemoveTcb
  rw [nd_bind_oneSc (getThreadState_eq hk), nd_bind_oneSc (assert_trueSc hs σ), nd_gets_bindSc, hf]
  all_goals exact nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ = ({((), σ)}, False) from rfl) _

theorem replySc_getRA {σ : State Unit} {r : ObjRef} {xr : Reply} (hk : σ.kheap r = some (.reply xr)) :
    getReplyObjRef (Z := Unit) Reply.replySc r σ = ({(xr.replySc, σ)}, False) := by
  unfold getReplyObjRef getSkObjRef
  exact nd_bind_oneSc (getReply_eq hk) _

theorem replyRemoveTcb_someA {σ σm : State Unit} {t r p : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hs : x.tcbState = .blockedOnReply r) (hf : scWithReply r σ = some p)
    {y : SchedContext} {n : Nat} (hy : σ.kheap p = some (.schedContext y n))
    {xr : Reply} (hkr : σ.kheap r = some (.reply xr))
    (hrs : if Fl4SpecA64.the y.scReplies.head? = r then xr.replySc = some p else xr.replySc = none)
    (hu : (updateSchedContext (Z := Unit) p (scRepliesUpdate (List.takeWhile fun d => decide (d ≠ r))) >>=
      fun _ => setReplyObjRef (Z := Unit) replyScUpdate r none) σ = ({((), σm)}, False)) :
    replyRemoveTcb (Z := Unit) t r σ = replyUnlinkTcb (Z := Unit) t r σm := by
  unfold replyRemoveTcb
  rw [nd_bind_oneSc (getThreadState_eq hk), nd_bind_oneSc (assert_trueSc hs σ), nd_gets_bindSc, hf]
  simp only [nd_bind_assocSc, nd_bind_oneSc (scReplies_getA hy), nd_bind_oneSc (replySc_getRA hkr)]
  rw [nd_bind_oneSc (assert_trueSc (σ := State Unit) hrs σ), ← nd_bind_assocSc]
  exact nd_bind_oneSc hu _

/-- `cancel_ipc`'s frame for a reply list change. -/
theorem CancelKeepA.updSc {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (l : List ObjRef) :
    CancelKeepA σ (updK σ p (.schedContext { y with scReplies := l } n)) := by
  refine ⟨fun q o hq _ b _ _ _ => ?_, fun q x' hq => ?_, fun q y' k hq => ?_, rfl⟩
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hq; cases hq; exact b y n rfl
    rw [updK_kheap, Function.update_of_ne e]; exact hq
  · have e : q ≠ p := fun e => by subst e; rw [hk] at hq; cases hq
    exact ⟨x', by rw [updK_kheap, Function.update_of_ne e]; exact hq, by cases x'; rfl⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact ⟨_, by rw [updK_kheap, Function.update_self], rfl⟩
    · exact ⟨y', by rw [updK_kheap, Function.update_of_ne e]; exact hq, by cases y'; rfl⟩

end Spec

/-! ## The notification frame of scheduler and reply writes -/

section Placement
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}

private theorem typedWordOffStateBlockR (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA}
    (hp : Z.th p = some k) (hne : k ≠ .cnode 0) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + k.size) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
  have h := H.place.ks p k hp (fun irq => hne (H.place.irqK hp irq))
  omega

private theorem typedWordOffScR (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA}
    (hp : Z.th p = some k) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + k.size) :
    ¬ ScFootA Z.C m σ b := by
  intro h
  have hd := H.scp.th_out h hp
  omega

private theorem tcbFieldOffDistinctR (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096) {u off : U64} (hu : u ∈ Z.T)
    (hof : off.val < 4096) (hd : b.val - t.val ≠ off.val) : b ≠ wa u off := by
  intro eq
  have hev := congrArg UScalar.val eq
  rw [Notif.tfield_val (H.core.tcbs u hu) hof] at hev
  by_cases htu : t = u
  · subst u
    omega
  · have h := H.place.apart t u .tcb .tcb ((H.thT t).2 ht) ((H.thT u).2 hu) htu
    change t.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ t.val at h
    omega

private theorem tcbFieldOffWriteR (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096)
    (hoff : ∀ k : Nat, k = 3464 ∨ k = 3480 ∨ k = 3488 ∨ k = 3592 → b.val - t.val ≠ k) :
    ¬ MWrA (st := st) Z m σ s b := by
  have hty := (H.thT t).2 ht
  refine not_mwrA (typedWordOffScR H hty hlo hhi) ?_ (typedWordOffStateBlockR H hty (by decide) hlo hhi)
  intro u hu
  exact ⟨tcbFieldOffDistinctR H ht hlo hhi hu (off := 3464#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinctR H ht hlo hhi hu (off := 3480#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinctR H ht hlo hhi hu (off := 3488#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinctR H ht hlo hhi hu (off := 3592#u64) (by decide) (hoff _ (by decide))⟩

/-- The notification footprint is outside the scheduler write footprint. -/
theorem notifFootOffMWrA {N : Set U64} (H : SchedSRN st Z m κ s σ)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NFoot N Z.T b) :
    ¬ MWrA (st := st) Z m σ s b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · have hp := hN n hn
    have hhi' : b.val < n.val + 64 := by omega
    have hK := typedWordOffStateBlockR H hp (by intro e; cases e) hlo hhi'
    have hS := typedWordOffScR H hp hlo hhi'
    refine H.not_mwr hS (fun t ht => ?_) hK
    have hty := (H.thT t).2 ht
    have hne : n ≠ t := by
      rintro rfl
      rw [hty] at hp
      cases hp
    have h := H.place.apart n t (.other 64) .tcb hp hty hne
    change n.val + 64 ≤ t.val ∨ t.val + 4096 ≤ n.val at h
    omega
  have hval : b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 256 ∨
      b.val = t.val + 3448 ∨ b.val = t.val + 3496 ∨ b.val = t.val + 3504 := by
    rcases h with h | h | h | h | h | h <;>
      rw [h] <;>
      simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
        Notif.prevEp_eq] <;>
      rw [Notif.tfield_val (H.core.tcbs t ht)] <;> simp
  exact tcbFieldOffWriteR H ht (by omega) (by omega) (by intro k hk; omega)

end Placement

/-- A reply object's words are outside the notification footprint. -/
theorem replyWordOffNFootA {N T E R : Set U64} {Bf : Set (U64 × Word)} (hP : IPlacedA N T E R Bf)
    {r b : U64} (hr : r ∈ R) (hlo : r.val ≤ b.val) (hhi : b.val < r.val + 32) : ¬ Notif.NFoot N T b := by
  rintro (⟨n, hn, h1, h2⟩ | ⟨t, ht, h⟩)
  · have := hP.nr n hn r hr; omega
  have hta := hP.n.tcb t ht
  have hval : b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 256 ∨
      b.val = t.val + 3448 ∨ b.val = t.val + 3496 ∨ b.val = t.val + 3504 := by
    rcases h with h | h | h | h | h | h <;>
      rw [h] <;>
      simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
        Notif.prevEp_eq] <;>
      rw [Notif.tfield_val hta] <;> simp
  have := hP.e.rt r hr t ht
  omega

/-! ## The program -/

section Program
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem splicePrepare_eqRA (s : S) (r nx pv : U64) :
    replySplicePrepareA (st := st) s r nx pv = (do
      let s1 ← clearLinkFA (st := st) s false nx
      let s2 ← clearLinkFA (st := st) s1 true pv
      let s3 ← obj.Reply.set_prev st r s2 0#u64
      obj.Reply.set_next st r s3 0#u64 false) := rfl

theorem replyRemoveTcbSpliceProgramA (s : S) (t r nx pv : U64) (hr : obj.Tcb.reply_obj st t s = ok r)
    (hn : obj.Reply.next st r s = ok nx) (hp : obj.Reply.prev st r s = ok pv)
    (hh : nx ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false) :
    ipc.reply_remove_tcb st s t = (do
      let s1 ← replySplicePrepareA (st := st) s r nx pv
      ipc.reply_unlink st s1 r t) := by
  unfold ipc.reply_remove_tcb
  rw [hr, bind_ok, hn, bind_ok, hp, bind_ok]
  by_cases h : (nx != 0#u64) = true
  · have h0 : nx ≠ 0#u64 := by simpa using h
    rw [if_pos h, eq_of_spec_fd (obj.Reply.next_is_head.spec s r), bind_ok, hh h0,
      if_neg Bool.false_ne_true]
    rw [splicePrepare_eqRA]
    unfold clearLinkFA
    simp only [h, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
  · rw [if_neg h]
    rw [splicePrepare_eqRA]
    unfold clearLinkFA
    simp only [h, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]

theorem replyRemoveTcbHeadProgramA (s : S) (t r sc pv : U64) (hr : obj.Tcb.reply_obj st t s = ok r)
    (hn : obj.Reply.next st r s = ok sc) (hp : obj.Reply.prev st r s = ok pv) (h0 : sc ≠ 0#u64)
    (hh : headBit (L.mem s (rNextA r)) = true) :
    ipc.reply_remove_tcb st s t = (do
      let s0 ← obj.Sc.set_reply st sc s 0#u64
      let s1 ← replySplicePrepareA (st := st) s0 r 0#u64 pv
      ipc.reply_unlink st s1 r t) := by
  unfold ipc.reply_remove_tcb
  rw [hr, bind_ok, hn, bind_ok, hp, bind_ok,
    if_pos (show (sc != 0#u64) = true by simpa using h0),
    eq_of_spec_fd (obj.Reply.next_is_head.spec s r), bind_ok, hh, if_pos rfl]
  simp only [splicePrepare_eqRA]
  unfold clearLinkFA
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, Std.bind_assoc]

end Program

end
end Fl4ProofsA64.P3.Endp
