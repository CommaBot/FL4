/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, what `cancelIpc` keeps** (for `restart`; the A64 `CancelKeepA` premise, proved).

`XtrsKeep`: every thread's context pointer, every scheduling context but its reply list, and the current time are kept, and the scheduler
action is kept or becomes `chooseNewThread`. From the one-run forms of `cancelIpc` under `CxPre`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfSuspendX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What `cancelIpc` keeps of `s`. -/
structure XtrsKeep (s σ : State DetExt) : Prop where
  tcb : ∀ q z, σ.kheap q = some (.tcb z) → ∃ z0, s.kheap q = some (.tcb z0) ∧ z0.tcbSchedContext = z.tcbSchedContext
  sc : ∀ p c n, s.kheap p = some (.schedContext c n) → ∃ rs, σ.kheap p = some (.schedContext { c with scReplies := rs } n)
  time : σ.curTime = s.curTime
  act : σ.schedulerAction = s.schedulerAction ∨ σ.schedulerAction = .chooseNewThread

theorem XtrsKeep.refl (s : State DetExt) : XtrsKeep s s :=
  { tcb := fun _ z h => ⟨z, h, rfl⟩, sc := fun _ c _ h => ⟨c.scReplies, h⟩, time := rfl, act := Or.inl rfl }

theorem XtrsKeep.upd {s σ : State DetExt} (h : XtrsKeep s σ) {q : ObjRef} {o : KernelObject}
    (ht : ∀ z, o = .tcb z → ∃ z0, σ.kheap q = some (.tcb z0) ∧ z0.tcbSchedContext = z.tcbSchedContext)
    (hs : ∀ c n, σ.kheap q = some (.schedContext c n) → ∃ rs, o = .schedContext { c with scReplies := rs } n) :
    XtrsKeep s (updK σ q o) := by
  refine { tcb := fun p z hp => ?_, sc := fun p c n hp => ?_, time := h.time, act := h.act }
  · change Function.update σ.kheap q (some o) p = some (.tcb z) at hp
    by_cases e : p = q
    · rw [e, Function.update_self] at hp
      obtain ⟨z0, h0, e0⟩ := ht z (Option.some.inj hp)
      obtain ⟨z1, h1, e1⟩ := h.tcb q z0 h0
      exact ⟨z1, e ▸ h1, e1.trans e0⟩
    · rw [Function.update_of_ne e] at hp
      exact h.tcb p z hp
  · obtain ⟨rs, hr⟩ := h.sc p c n hp
    show ∃ rs, Function.update σ.kheap q (some o) p = _
    by_cases e : p = q
    · obtain ⟨rs', ho⟩ := hs _ n (e ▸ hr)
      exact ⟨rs', by rw [e, Function.update_self, ho]⟩
    · exact ⟨rs, by rw [Function.update_of_ne e]; exact hr⟩

/-- A write of a TCB over a TCB with the same context pointer. -/
theorem XtrsKeep.updTcb {s σ : State DetExt} (h : XtrsKeep s σ) {q : ObjRef} {z0 z : Tcb} (hk : σ.kheap q = some (.tcb z0))
    (e : z0.tcbSchedContext = z.tcbSchedContext) : XtrsKeep s (updK σ q (.tcb z)) :=
  h.upd (fun _ hz => by cases hz; exact ⟨z0, hk, e⟩) (fun c n hc => by rw [hk] at hc; cases hc)

/-- A write over an object that is neither a TCB nor a scheduling context, of one that is not a TCB. -/
theorem XtrsKeep.updOther {s σ : State DetExt} (h : XtrsKeep s σ) {q : ObjRef} {o old : KernelObject} (hk : σ.kheap q = some old)
    (ho : ∀ c n, old ≠ .schedContext c n) (hn : ∀ z, o ≠ .tcb z) : XtrsKeep s (updK σ q o) :=
  h.upd (fun z hz => absurd hz (hn z)) (fun c n hc => by rw [hk] at hc; exact absurd (Option.some.inj hc) (ho c n))

theorem XtrsKeep.block {s σ : State DetExt} (h : XtrsKeep s σ) {t : ObjRef} {z0 z : Tcb} (hk : σ.kheap t = some (.tcb z0))
    (e : z0.tcbSchedContext = z.tcbSchedContext) (ts : ThreadState) : XtrsKeep s (xbl_blockStep σ t z ts) := by
  have w := h.updTcb (z := { z with tcbState := ts }) hk e
  unfold xbl_blockStep
  split_ifs
  · exact { tcb := w.tcb, sc := w.sc, time := w.time, act := Or.inr rfl }
  · exact w

theorem xtrs_cancel_keep {aag : PASX L} {t : ObjRef} {s : State DetExt} (h : CxPre aag t s) {x : Tcb} (hk : s.kheap t = some (.tcb x))
    {y : Unit × State DetExt} (hy : y ∈ ((cancelIpc t : SMonad DetExt Unit) s).1) : XtrsKeep s y.2 := by
  have w1 : XtrsKeep s (updK s t (.tcb (cx_x1 x))) := (XtrsKeep.refl s).updTcb hk rfl
  have k1 : (updK s t (.tcb (cx_x1 x))).kheap t = some (.tcb (cx_x1 x)) := Function.update_self ..
  have bs : ∀ (σ : State DetExt) (q : ObjRef) (o : KernelObject), q ≠ t → σ.kheap t = some (.tcb (cx_x1 x)) →
      (updK σ q o).kheap t = some (.tcb (cx_x1 x)) := fun σ q o hq h => by
    show Function.update σ.kheap q (some o) t = _
    rw [Function.update_of_ne hq.symm]; exact h
  have at_ : ∀ (σ : State DetExt) (q p : ObjRef) (o : KernelObject), q ≠ p → (updK σ p o).kheap q = σ.kheap q := fun σ q p o h => by
    show Function.update σ.kheap p (some o) q = _
    rw [Function.update_of_ne h]
  rcases h with ⟨n, x0, q, k0, hs, kn, hm⟩ | ⟨e, x0, z, k0, hs, ke, hm⟩ | ⟨e, r, -, x0, z, xr, d, k0, hs, ke, hm, kr, hb⟩ |
    ⟨r, -, x0, xr, k0, hs, kr, hb, hsc⟩ | ⟨x0, k0, h4⟩
  all_goals
    have ex : x0 = x := KernelObject.tcb.inj (Option.some.inj (k0.symm.trans hk))
    subst ex
  · rw [cx_cancel_ntfn hk hs kn hm] at hy
    have hnt : n ≠ t := fun c => by rw [c, hk] at kn; cases kn
    rw [Set.mem_singleton_iff.mp hy]
    refine XtrsKeep.block (z0 := cx_x1 x0) (w1.updOther (old := .notification q) ((at_ _ _ _ _ hnt).trans kn)
      (fun _ _ h => by cases h) (fun _ h => by cases h)) (bs _ _ _ hnt k1) (by rfl) _
  · rw [cx_cancel_ep hk hs ke hm] at hy
    have het : e ≠ t := fun c => by rw [c, hk] at ke; cases ke
    rw [Set.mem_singleton_iff.mp hy]
    refine XtrsKeep.block (z0 := cx_x1 x0) (w1.updOther (old := .endpoint z) ((at_ _ _ _ _ het).trans ke)
      (fun _ _ h => by cases h) (fun _ h => by cases h)) (bs _ _ _ het k1) (by rfl) _
  · rw [cx_cancel_rcv hk hs ke hm kr hb] at hy
    have het : e ≠ t := fun c => by rw [c, hk] at ke; cases ke
    have hrt : r ≠ t := fun c => by rw [c, hk] at kr; cases kr
    have hre : r ≠ e := fun c => by rw [c, ke] at kr; cases kr
    rw [Set.mem_singleton_iff.mp hy]
    have w2 := w1.updOther (q := e) (o := .endpoint (cx_epDeq z t)) (old := .endpoint z) ((at_ _ _ _ _ het).trans ke)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
    have w3 := w2.updOther (q := r) (o := .reply { xr with replyTcb := none }) (old := .reply xr)
      ((at_ _ _ _ _ hre).trans ((at_ _ _ _ _ hrt).trans kr)) (fun _ _ h => by cases h) (fun _ h => by cases h)
    have w4 := w3.block (z := cx_x1 x0) (bs _ _ _ hrt (bs _ _ _ het k1)) rfl .inactive
    exact w4.block (z0 := { cx_x1 x0 with tcbState := .inactive }) (by rw [xbl_blockStep_kheap, Function.update_self]) (by rfl) _
  · have hrt : r ≠ t := fun c => by rw [c, hk] at kr; cases kr
    rcases hsc with hf | ⟨q, w, m, hf, hq, hass⟩
    · rw [cx_cancel_reply_none hk hs kr hb hf] at hy
      rw [Set.mem_singleton_iff.mp hy]
      refine XtrsKeep.block (z0 := cx_x1 x0) (w1.updOther (old := .reply xr) ((at_ _ _ _ _ hrt).trans kr)
        (fun _ _ h => by cases h) (fun _ h => by cases h)) (bs _ _ _ hrt k1) (by rfl) _
    · rw [cx_cancel_reply_some hk hs kr hb hf hq hass] at hy
      have hqt : q ≠ t := fun c => by rw [c, hk] at hq; cases hq
      have hrq : r ≠ q := fun c => by rw [c, hq] at kr; cases kr
      rw [Set.mem_singleton_iff.mp hy]
      have kq : (updK s t (.tcb (cx_x1 x0))).kheap q = some (.schedContext w m) := (at_ _ _ _ _ hqt).trans hq
      have w2 := w1.upd (q := q) (o := .schedContext (scRepliesUpdate (List.takeWhile fun r' => decide (r' ≠ r)) w) m)
        (fun _ h => by cases h) (fun c n hc => by rw [kq] at hc; cases hc; exact ⟨_, rfl⟩)
      have w3 := w2.updOther (q := r) (o := .reply (replyScUpdate (fun _ => none) xr)) (old := .reply xr)
        ((at_ _ _ _ _ hrq).trans ((at_ _ _ _ _ hrt).trans kr)) (fun _ _ h => by cases h) (fun _ h => by cases h)
      have w4 := w3.updOther (q := r) (o := .reply { replyScUpdate (fun _ => none) xr with replyTcb := none })
        (old := .reply (replyScUpdate (fun _ => none) xr)) (Function.update_self ..) (fun _ _ h => by cases h) (fun _ h => by cases h)
      exact w4.block (z0 := cx_x1 x0) (bs _ _ _ hrt (bs _ _ _ hrt (bs _ _ _ hqt k1))) (by rfl) _
  · rw [cx_cancel_other hk h4] at hy
    rw [Set.mem_singleton_iff.mp hy]
    exact w1

end

end Fl4Proofs.P4
