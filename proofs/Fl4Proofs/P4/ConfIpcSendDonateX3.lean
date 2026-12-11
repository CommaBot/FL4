/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: `reply_push` that donates, up to the donation** (A64 `ConfCallDonate`,
first half): `bind_sc_reply` pushes `r` on the context's reply stack (`xcd_bindScReply_eq`; the stack may be non-empty, `XcdStackOk`),
and these writes respect the equivalence when the context is readable. `XsdFr` records what the writes keep (scheduling contexts of
threads, current thread, the action up to `chooseNewThread`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendDonateX2
import Fl4Proofs.P4.ConfIpcSendPartnerX2
import Fl4Proofs.P4.ConfIpcEvalScX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Writes that make no new thread, change no thread's context, keep the current thread and the action up to `chooseNewThread`. -/
structure XsdFr (σ σ' : State DetExt) : Prop where
  tcb : ∀ q y, σ'.kheap q = some (.tcb y) → ∃ y0, σ.kheap q = some (.tcb y0) ∧ y0.tcbSchedContext = y.tcbSchedContext
  act : σ'.schedulerAction = σ.schedulerAction ∨ σ'.schedulerAction = .chooseNewThread
  cur : σ'.curThread = σ.curThread

theorem XsdFr.trans {a b c : State DetExt} (h : XsdFr a b) (k : XsdFr b c) : XsdFr a c where
  tcb q y hy := by
    obtain ⟨y1, h1, e1⟩ := k.tcb q y hy
    obtain ⟨y0, h0, e0⟩ := h.tcb q y1 h1
    exact ⟨y0, h0, e0.trans e1⟩
  act := by
    rcases k.act with e | e
    · rw [e]; exact h.act
    · exact Or.inr e
  cur := k.cur.trans h.cur

theorem XsdFr.swok {aag : PASX L} {a b : State DetExt} (h : XsdFr a b) (s : SwOkX aag a) : SwOkX aag b := fun p hp => by
  rcases h.act with e | e
  · exact s p (e.symm.trans hp)
  · rw [e] at hp; cases hp

theorem XsdFr.swsc {aag : PASX L} {a b : State DetExt} (h : XsdFr a b) (s : XsdSwSc aag a) : XsdSwSc aag b := fun p y sc hp hk hy => by
  obtain ⟨y0, h0, e0⟩ := h.tcb p y hk
  rcases h.act with e | e
  · exact s p y0 sc (e.symm.trans hp) h0 (e0.trans hy)
  · rw [e] at hp; cases hp

/-- A write of an object that is not a thread. -/
theorem xsdFr_obj (σ : State DetExt) (p : ObjRef) (o : KernelObject) (ho : ∀ y, o ≠ .tcb y) : XsdFr σ (updK σ p o) where
  tcb q y hy := by
    rw [updK_kheap] at hy
    by_cases e : q = p
    · rw [e, Function.update_self] at hy
      exact absurd (Option.some.inj hy) (ho y)
    · rw [Function.update_of_ne e] at hy; exact ⟨y, hy, rfl⟩
  act := Or.inl rfl
  cur := rfl

/-- A write of a thread that keeps its context. -/
theorem xsdFr_tcb {σ : State DetExt} {p : ObjRef} {x x' : Tcb} (hk : σ.kheap p = some (.tcb x))
    (h : x.tcbSchedContext = x'.tcbSchedContext) : XsdFr σ (updK σ p (.tcb x')) where
  tcb q y hy := by
    rw [updK_kheap] at hy
    by_cases e : q = p
    · rw [e, Function.update_self] at hy
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hy
      exact ⟨x, e ▸ hk, h.trans (congrArg Tcb.tcbSchedContext hy)⟩
    · rw [Function.update_of_ne e] at hy; exact ⟨y, hy, rfl⟩
  act := Or.inl rfl
  cur := rfl

theorem xsdFr_block {σ : State DetExt} {p : ObjRef} {x : Tcb} (hk : σ.kheap p = some (.tcb x)) (ts : ThreadState) :
    XsdFr σ (xbl_blockStep σ p x ts) := by
  have w := xsdFr_tcb (x' := { x with tcbState := ts }) hk rfl
  unfold xbl_blockStep
  split_ifs
  · exact ⟨w.tcb, Or.inr rfl, w.cur⟩
  · exact w

/-- The reply stack of `c` is well-formed for pushing `r`: its head is another Reply object that exists. -/
def XcdStackOk (r : ObjRef) (c : SchedContext) (σ : State DetExt) : Prop :=
  ∀ r0 rs, c.scReplies = r0 :: rs → r0 ≠ r ∧ ∃ y0, σ.kheap r0 = some (.reply y0)

/-- `bind_sc_reply`: the old head loses its context link. -/
def xcdClear (σ : State DetExt) (c : SchedContext) : State DetExt :=
  match c.scReplies with
  | [] => σ
  | r0 :: _ => updK σ r0 (.reply { xspReplyD σ r0 with replySc := none })

def xcdBind (σ : State DetExt) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) : State DetExt :=
  updK (updK (xcdClear σ c) sc (.schedContext { c with scReplies := r :: c.scReplies } n)) r (.reply { y with replySc := some sc })

theorem xcdClear_kheap {σ : State DetExt} {c : SchedContext} {x : ObjRef} (hx : ∀ r0 rs, c.scReplies = r0 :: rs → x ≠ r0) :
    (xcdClear σ c).kheap x = σ.kheap x := by
  unfold xcdClear
  cases h : c.scReplies with
  | nil => rfl
  | cons r0 rs => dsimp only; rw [updK_kheap, Function.update_of_ne (hx r0 rs h)]

theorem xsdFr_bind (σ : State DetExt) (sc r : ObjRef) (c : SchedContext) (n : Nat) (y : Reply) : XsdFr σ (xcdBind σ sc r c n y) := by
  have a : XsdFr σ (xcdClear σ c) := by
    unfold xcdClear
    cases c.scReplies with
    | nil => exact ⟨fun _ y h => ⟨y, h, rfl⟩, Or.inl rfl, rfl⟩
    | cons r0 rs => exact xsdFr_obj _ _ _ (fun _ h => by cases h)
  exact (a.trans (xsdFr_obj _ _ _ (fun _ h => by cases h))).trans (xsdFr_obj _ _ _ (fun _ h => by cases h))

theorem xcd_bindScReply_eq {σ : State DetExt} {sc r : ObjRef} {c : SchedContext} {n : Nat} {y : Reply}
    (hsc : σ.kheap sc = some (.schedContext c n)) (hs : XcdStackOk r c σ) (hy : σ.kheap r = some (.reply y)) :
    bindScReply (Z := DetExt) sc r σ = ({((), xcdBind σ sc r c n y)}, False) := by
  have rsc : r ≠ sc := fun e => by rw [e, hsc] at hy; cases hy
  unfold bindScReply
  rw [nd_bind_one (xsc_getReplies hsc)]
  unfold xcdBind xcdClear
  cases hc : c.scReplies with
  | nil =>
    simp only [nd_pure_bind']
    refine (nd_bind_one (xsc_updScG hsc _) _).trans ?_
    have hy' : (updK σ sc (.schedContext (scRepliesUpdate (fun _ => r :: c.scReplies) c) n)).kheap r = some (.reply y) := by
      rw [updK_kheap, Function.update_of_ne rsc]; exact hy
    rw [hc] at hy'
    exact (xsc_setReplyObjRef hy' _ _).trans rfl
  | cons r0 rs =>
    obtain ⟨r0r, y0, hy0⟩ := hs r0 rs hc
    have r0sc : r0 ≠ sc := fun e => by rw [e, hsc] at hy0; cases hy0
    have hy0' : xspReplyD σ r0 = y0 := by simp only [xspReplyD, hy0]
    simp only [nd_pure_bind']
    rw [nd_bind_one (xsc_setReplyObjRef hy0 replyScUpdate none)]
    have hsc1 : (updK σ r0 (.reply (replyScUpdate (fun _ => none) y0))).kheap sc = some (.schedContext c n) := by
      rw [updK_kheap, Function.update_of_ne r0sc.symm]; exact hsc
    refine (nd_bind_one (xsc_updScG hsc1 _) _).trans ?_
    have hy' : (updK (updK σ r0 (.reply (replyScUpdate (fun _ => none) y0))) sc
        (.schedContext (scRepliesUpdate (fun _ => r :: c.scReplies) c) n)).kheap r = some (.reply y) := by
      rw [updK_kheap, Function.update_of_ne rsc, updK_kheap, Function.update_of_ne r0r.symm]; exact hy
    rw [hc] at hy'
    rw [hy0']
    exact (xsc_setReplyObjRef hy' _ _).trans rfl

theorem xcd_clear_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {c : SchedContext} (hs : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, s.kheap r0 = some (.reply y0))
    (ht : ∀ r0 rs, c.scReplies = r0 :: rs → ∃ y0, t.kheap r0 = some (.reply y0)) :
    ReadsEquivX aag (xcdClear s c) (xcdClear t c) ∧ AffectsEquivX aag l (xcdClear s c) (xcdClear t c) := by
  unfold xcdClear
  cases h : c.scReplies with
  | nil => exact ⟨hI, hA⟩
  | cons r0 rs =>
    obtain ⟨ys, hys⟩ := hs r0 rs h
    obtain ⟨yt, hyt⟩ := ht r0 rs h
    dsimp only
    have es : xspReplyD s r0 = ys := by simp only [xspReplyD, hys]
    have et : xspReplyD t r0 = yt := by simp only [xspReplyD, hyt]
    rw [es, et]
    exact xbl_write2 hI hA r0 (a := .reply { ys with replySc := none }) (b := .reply { yt with replySc := none })
      trivial trivial fun hh => by
        have e := xix_kheap_eq hI hA hh
        rw [hys, hyt] at e
        simp only [Option.some.injEq, KernelObject.reply.injEq] at e
        rw [e]

end

end Fl4Proofs.P4
