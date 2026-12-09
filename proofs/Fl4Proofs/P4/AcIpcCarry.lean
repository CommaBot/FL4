/-
P4 (DESIGN.md §9), S3b, AArch64: **carrying the entry invariants to the state a system call is performed in.** Between
the kernel entry and the perform step the kernel charges time (scheduling-context accounting only) and sets the current
thread to `restart`. `Carry c`: objects are unchanged, except charge fields of scheduling contexts and the state of
thread `c` between `running` / `restart` / `inactive`. The invariants the IPC tops use (`IpcInvA`) survive it.
No [J]/[P]/[W] premises.
-/
import Fl4Proofs.P4.AcVsAsid
import Fl4Proofs.P4.AcIpcInv

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {σ σ' σ'' : State Unit} {c : ObjRef}

/-- A thread state with no queue, Reply or notification link. -/
def IdleSt (st : ThreadState) : Prop := st = .running ∨ st = .restart ∨ st = .inactive

structure Carry (c : ObjRef) (σ σ' : State Unit) : Prop where
  other : ∀ q ko, (∀ t, ko ≠ KernelObject.tcb t) → (∀ s n, ko ≠ KernelObject.schedContext s n) →
    (σ'.kheap q = some ko ↔ σ.kheap q = some ko)
  scF : ∀ q s n, σ.kheap q = some (.schedContext s n) → ∃ s', σ'.kheap q = some (.schedContext s' n) ∧ ChargeEq s s'
  scB : ∀ q s' n, σ'.kheap q = some (.schedContext s' n) → ∃ s, σ.kheap q = some (.schedContext s n) ∧ ChargeEq s s'
  tcbF : ∀ q t, σ.kheap q = some (.tcb t) → ∃ st, σ'.kheap q = some (.tcb { t with tcbState := st }) ∧
    (st = t.tcbState ∨ (IdleSt st ∧ IdleSt t.tcbState))
  tcbB : ∀ q t', σ'.kheap q = some (.tcb t') → ∃ t, σ.kheap q = some (.tcb t) ∧
    ∃ st, t' = { t with tcbState := st } ∧ (st = t.tcbState ∨ (IdleSt st ∧ IdleSt t.tcbState))
  caps : capsOfState σ' = capsOfState σ
  cur : σ'.curThread = σ.curThread
  /-- (S4b) the ASID table is kept: the VSpace facts of the decode state carry to the perform state. -/
  arch : σ'.archState.x64AsidTable = σ.archState.x64AsidTable

theorem not_idle_keep {t : Tcb} {st : ThreadState} (h : st = t.tcbState ∨ (IdleSt st ∧ IdleSt t.tcbState))
    (n : ¬ IdleSt t.tcbState) : st = t.tcbState := h.resolve_right (fun a => n a.2)

theorem not_idle_back {t : Tcb} {st : ThreadState} (h : st = t.tcbState ∨ (IdleSt st ∧ IdleSt t.tcbState))
    (n : ¬ IdleSt st) : st = t.tcbState := h.resolve_right (fun a => n a.1)

theorem Carry.holder (C : Carry c σ σ') {p : ObjRef} (h : HolderOkA σ' p) : HolderOkA σ p := by
  rcases h with ⟨t, ht⟩ | ⟨r, cs, hk, hw⟩
  · obtain ⟨t0, h0, _⟩ := C.tcbB p t ht
    exact Or.inl ⟨t0, h0⟩
  · exact Or.inr ⟨r, cs, (C.other p _ (fun _ e => by cases e) (fun _ _ e => by cases e)).1 hk, hw⟩

theorem Carry.ep (C : Carry c σ σ') (q : ObjRef) (y : Endpoint) :
    σ'.kheap q = some (.endpoint y) ↔ σ.kheap q = some (.endpoint y) :=
  C.other q _ (fun _ e => by cases e) (fun _ _ e => by cases e)

theorem Carry.ntfn (C : Carry c σ σ') (q : ObjRef) (y : Notification) :
    σ'.kheap q = some (.notification y) ↔ σ.kheap q = some (.notification y) :=
  C.other q _ (fun _ e => by cases e) (fun _ _ e => by cases e)

theorem Carry.reply (C : Carry c σ σ') (q : ObjRef) (y : Reply) :
    σ'.kheap q = some (.reply y) ↔ σ.kheap q = some (.reply y) :=
  C.other q _ (fun _ e => by cases e) (fun _ _ e => by cases e)

theorem Carry.q (C : Carry c σ σ') (I : AcInvQA σ) : AcInvQA σ' where
  blkEp t x' e hk hb := by
    obtain ⟨x, h0, st, rfl, hs⟩ := C.tcbB t x' hk
    have es : st = x.tcbState := not_idle_back hs (fun i => by
      rcases i with i | i | i <;> (simp only [i] at hb; cases hb))
    obtain ⟨y, hy, hm⟩ := I.blkEp t x e h0 (es ▸ hb)
    exact ⟨y, (C.ep _ _).2 hy, hm⟩
  blkNtfn t x' n hk hb := by
    obtain ⟨x, h0, st, rfl, hs⟩ := C.tcbB t x' hk
    have es : st = x.tcbState := not_idle_back hs (fun i => by
      rcases i with i | i | i <;> (simp only [i] at hb; cases hb))
    obtain ⟨y, q, hy, ho, hm⟩ := I.blkNtfn t x n h0 (es ▸ hb)
    exact ⟨y, q, (C.ntfn _ _).2 hy, ho, hm⟩
  tcbBound t x' n hk hb := by
    obtain ⟨x, h0, st, rfl, _⟩ := C.tcbB t x' hk
    obtain ⟨y, hy, hm⟩ := I.tcbBound t x n h0 hb
    exact ⟨y, (C.ntfn _ _).2 hy, hm⟩
  tcbSc t x' sc hk hb := by
    obtain ⟨x, h0, st, rfl, _⟩ := C.tcbB t x' hk
    obtain ⟨y, k, hy, hm⟩ := I.tcbSc t x sc h0 hb
    obtain ⟨y', hy', ce⟩ := C.scF sc y k hy
    exact ⟨y', k, hy', ce.2.2.1.trans hm⟩
  scTcb sc y' k t hk ht := by
    obtain ⟨y, h0, ce⟩ := C.scB sc y' k hk
    obtain ⟨x, hx, hm⟩ := I.scTcb sc y k t h0 (ce.2.2.1 ▸ ht)
    obtain ⟨st, hx', _⟩ := C.tcbF t x hx
    exact ⟨_, hx', hm⟩
  scNtfn sc y' k n hk hi hn := by
    obtain ⟨y, h0, ce⟩ := C.scB sc y' k hk
    obtain ⟨z, hz, hm⟩ := I.scNtfn sc y k n h0 hi (ce.2.2.2.1 ▸ hn)
    exact ⟨z, (C.ntfn _ _).2 hz, hm⟩
  tcbReply t x' r hk hb := by
    obtain ⟨x, h0, st, rfl, hs⟩ := C.tcbB t x' hk
    have es : st = x.tcbState := not_idle_back hs (fun i => by
      rcases hb with hb | ⟨_, _, hb⟩ <;> rcases i with i | i | i <;> (simp only [i] at hb; cases hb))
    obtain ⟨z, hz, hm⟩ := I.tcbReply t x r h0 (es ▸ hb)
    exact ⟨z, (C.reply _ _).2 hz, hm⟩

theorem Carry.qr (C : Carry c σ σ') (I : AcInvQrA σ) : AcInvQrA σ' where
  scStack sc y' k hk := by
    obtain ⟨y, h0, ce⟩ := C.scB sc y' k hk
    obtain ⟨hn, hall⟩ := I.scStack sc y k h0
    rw [ce.2.2.2.2.2.2.1]
    refine ⟨hn, fun r hr => ?_⟩
    obtain ⟨z, hz, hs⟩ := hall r hr
    exact ⟨z, (C.reply _ _).2 hz, hs⟩
  scStackUniq sc y' k sc1 y1' k1 r hk hk1 hr hr1 := by
    obtain ⟨y, h0, ce⟩ := C.scB sc y' k hk
    obtain ⟨y1, h1, ce1⟩ := C.scB sc1 y1' k1 hk1
    exact I.scStackUniq sc y k sc1 y1 k1 r h0 h1 (ce.2.2.2.2.2.2.1 ▸ hr) (ce1.2.2.2.2.2.2.1 ▸ hr1)
  tcbReplySc t x' r z p hk hb hz hp := by
    obtain ⟨x, h0, st, rfl, hs⟩ := C.tcbB t x' hk
    have es : st = x.tcbState := not_idle_back hs (fun i => by
      rcases hb with hb | ⟨_, _, hb⟩ <;> rcases i with i | i | i <;> (simp only [i] at hb; cases hb))
    obtain ⟨y, k, hy, hh⟩ := I.tcbReplySc t x r z p h0 (es ▸ hb) ((C.reply _ _).1 hz) hp
    obtain ⟨y', hy', ce⟩ := C.scF p y k hy
    exact ⟨y', k, hy', by rw [ce.2.2.2.2.2.2.1]; exact hh⟩
  capReplySc sl r rr z p hh hc hz hp := by
    obtain ⟨y, k, hy, hd⟩ := I.capReplySc sl r rr z p (C.holder hh) (by rwa [C.caps] at hc) ((C.reply _ _).1 hz) hp
    obtain ⟨y', hy', ce⟩ := C.scF p y k hy
    exact ⟨y', k, hy', by rw [ce.2.2.2.2.2.2.1]; exact hd⟩

theorem vsKeep_of_carry {t : ObjRef} {σ σp : State Unit} (C : Carry t σ σp) : VsKeepA σ σp := by
  refine VsKeepA.of_diff (fun x => ?_) C.arch
  cases hx : σ.kheap x with
  | none =>
    left
    cases hx' : σp.kheap x with
    | none => rfl
    | some ko =>
      exfalso
      cases ko with
      | tcb t' =>
        obtain ⟨t0, h0, -⟩ := C.tcbB x t' hx'
        rw [hx] at h0; cases h0
      | schedContext s' n =>
        obtain ⟨s0, h0, -⟩ := C.scB x s' n hx'
        rw [hx] at h0; cases h0
      | _ =>
        have := (C.other x _ (fun _ e => by cases e) (fun _ _ e => by cases e)).1 hx'
        rw [hx] at this; cases this
  | some ko =>
    by_cases ht : ∃ t0, ko = .tcb t0
    · obtain ⟨t0, rfl⟩ := ht
      right
      obtain ⟨st, h1, -⟩ := C.tcbF x t0 hx
      exact ⟨_, _, rfl, h1, by simp [IsVsObj], by simp [IsVsObj]⟩
    by_cases hs : ∃ s0 n, ko = .schedContext s0 n
    · obtain ⟨s0, n, rfl⟩ := hs
      right
      obtain ⟨s', h1, -⟩ := C.scF x s0 n hx
      exact ⟨_, _, rfl, h1, by simp [IsVsObj], by simp [IsVsObj]⟩
    left
    have := (C.other x ko (fun t e => ht ⟨t, e⟩) (fun s n e => hs ⟨s, n, e⟩)).2 hx
    exact this

theorem Carry.k (C : Carry c σ σ') (I : FinK σ) : FinK σ' where
  rootAligned := I.rootAligned.of_keep (vsKeep_of_carry C)
  vsAligned := I.vsAligned.of_keep (vsKeep_of_carry C)
  capVa c := fun ⟨sl, hh, hc⟩ => I.capVa c ⟨sl, C.holder hh, by rwa [C.caps] at hc⟩
  epCap sl p b r hh hc := by
    obtain ⟨y, hy, hq⟩ := I.epCap sl p b r (C.holder hh) (by rwa [C.caps] at hc)
    refine ⟨y, (C.ep _ _).2 hy, fun u hu => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq u hu
    obtain ⟨st, hx', hst⟩ := C.tcbF u x hx
    have es : st = x.tcbState := not_idle_keep hst (fun i => by
      cases y <;> simp only [EpQueuedSt] at hs <;> rcases i with i | i | i <;> simp [i, epBlocked] at hs)
    exact ⟨_, hx', es ▸ hs⟩
  ntfnCap sl p b r hh hc := by
    obtain ⟨y, hy, hq, hbd⟩ := I.ntfnCap sl p b r (C.holder hh) (by rwa [C.caps] at hc)
    refine ⟨y, (C.ntfn _ _).2 hy, fun q hq' u hu => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, hs⟩ := hq q hq' u hu
      obtain ⟨st, hx', hst⟩ := C.tcbF u x hx
      have es : st = x.tcbState := not_idle_keep hst (fun i => by
        rcases i with i | i | i <;> (rw [i] at hs; cases hs))
      exact ⟨_, hx', es.trans hs⟩
    · obtain ⟨x, hx, hb⟩ := hbd t ht
      obtain ⟨st, hx', _⟩ := C.tcbF t x hx
      exact ⟨_, hx', hb⟩
  replyCap sl r rr hh hc := by
    obtain ⟨z, hz, hq⟩ := I.replyCap sl r rr (C.holder hh) (by rwa [C.caps] at hc)
    refine ⟨z, (C.reply _ _).2 hz, fun t ht => ?_⟩
    obtain ⟨x, hx, hs⟩ := hq t ht
    obtain ⟨st, hx', hst⟩ := C.tcbF t x hx
    have es : st = x.tcbState := not_idle_keep hst (fun i => by
      rcases hs with hs | ⟨_, _, hs⟩ <;> rcases i with i | i | i <;> (rw [i] at hs; cases hs))
    exact ⟨_, hx', es ▸ hs⟩
  frame sl dev p R mt sz md hh hc := I.frame sl dev p R mt sz md (C.holder hh) (by rwa [C.caps] at hc)

theorem Carry.inv (C : Carry σ.curThread σ σ') (I : IpcInvA σ) : IpcInvA σ' where
  q := C.q I.q
  qr := C.qr I.qr
  k := C.k I.k
  al t x' hk := by
    obtain ⟨x, h0, st, rfl, _⟩ := C.tcbB t x' hk
    exact I.al t x h0
  dv t x' dev p R mt sz md hk e hro := by
    obtain ⟨x, h0, st, rfl, _⟩ := C.tcbB t x' hk
    exact I.dv t x dev p R mt sz md h0 e hro
  dir p y hp := ⟨(I.dir p y ((C.ep p y).1 hp)).1, fun u hu => by
    obtain ⟨x0, hx0, hmatch⟩ := (I.dir p y ((C.ep p y).1 hp)).2 u hu
    obtain ⟨st, hx', hst⟩ := C.tcbF u x0 hx0
    refine ⟨_, hx', ?_⟩
    cases y with
    | idleEP => trivial
    | recvEP q =>
      obtain ⟨r, d, h⟩ := hmatch
      have es : st = x0.tcbState := not_idle_keep hst (fun i => by
        rcases i with i | i | i <;> (rw [i] at h; cases h))
      exact ⟨r, d, by rw [← h, es]⟩
    | sendEP q =>
      obtain ⟨d, h⟩ := hmatch
      have es : st = x0.tcbState := not_idle_keep hst (fun i => by
        rcases i with i | i | i <;> (rw [i] at h; cases h))
      exact ⟨d, by rw [← h, es]⟩⟩
  cur := by
    obtain ⟨t, sc, ht, hsc, hnq⟩ := I.cur.cur
    obtain ⟨st, ht', hst⟩ := C.tcbF _ t ht
    refine ⟨{ t with tcbState := st }, sc, by rw [C.cur]; exact ht', hsc, ?_⟩
    rcases hst with e | ⟨i, _⟩
    · show ipcQueuedThreadState st = false
      rw [e]; exact hnq
    · show ipcQueuedThreadState st = false
      rcases i with i | i | i <;> (rw [i]; rfl)
  cn := I.cn.of_caps C.caps (fun q r cs =>
    (C.other q _ (fun _ e => by cases e) (fun _ _ e => by cases e)).symm)

/-- Time accounting: a `FrameC` step that keeps the current thread. -/
theorem Carry.of_frameC (f : FrameC σ σ') (hc : σ'.curThread = σ.curThread) : Carry c σ σ' where
  other q ko ht hs := by
    refine ⟨fun h => ?_, fun h => f.keep_obj h hs⟩
    exact f.back h (fun ⟨s, n, e⟩ => hs s n e)
  scF _ _ _ h := f.keep_sc h
  scB q s' n h := by
    rcases f.kheap q with e | ⟨s, m, s1, a, b, ce⟩
    · exact ⟨s', by rw [← e]; exact h, ChargeEq.refl _⟩
    · rw [h] at b
      cases b
      exact ⟨s, a, ce⟩
  tcbF q t h := ⟨t.tcbState, f.keep_obj h (fun _ _ e => by cases e), Or.inl rfl⟩
  tcbB q t' h := ⟨t', f.back h (fun ⟨_, _, e⟩ => by cases e), t'.tcbState, rfl, Or.inl rfl⟩
  caps := capsOfState_frameC f
  cur := hc
  arch := by rw [f.arch]

/-- The current thread's state write between idle states (`setThreadState thread .restart`). -/
theorem Carry.of_setState {t : Tcb} (h : σ.kheap c = some (.tcb t)) {st : ThreadState} (hs : IdleSt st)
    (ho : IdleSt t.tcbState) (e : σ'.kheap = Function.update σ.kheap c (some (.tcb { t with tcbState := st })))
    (hc : σ'.curThread = σ.curThread) (ha : σ'.archState.x64AsidTable = σ.archState.x64AsidTable) : Carry c σ σ' where
  arch := ha
  other q ko ht _ := by
    by_cases hq : q = c
    · rw [e, hq, Function.update_self, h]
      exact ⟨fun a => absurd (Option.some.inj a).symm (ht _), fun a => absurd (Option.some.inj a).symm (ht _)⟩
    · rw [e, Function.update_of_ne hq]
  scF q s n hk := by
    have hq : q ≠ c := by
      intro hq
      rw [hq, h] at hk
      cases hk
    exact ⟨s, by rw [e, Function.update_of_ne hq]; exact hk, ChargeEq.refl _⟩
  scB q s n hk := by
    have hq : q ≠ c := by
      intro hq
      rw [e, hq, Function.update_self] at hk
      cases hk
    exact ⟨s, by rw [e, Function.update_of_ne hq] at hk; exact hk, ChargeEq.refl _⟩
  tcbF q t0 hk := by
    by_cases hq : q = c
    · rw [hq, h] at hk
      cases hk
      exact ⟨st, by rw [e, hq, Function.update_self], Or.inr ⟨hs, ho⟩⟩
    · exact ⟨t0.tcbState, by rw [e, Function.update_of_ne hq]; exact hk, Or.inl rfl⟩
  tcbB q t' hk := by
    by_cases hq : q = c
    · rw [e, hq, Function.update_self] at hk
      cases hk
      exact ⟨t, by rw [hq]; exact h, st, rfl, Or.inr ⟨hs, ho⟩⟩
    · rw [e, Function.update_of_ne hq] at hk
      exact ⟨t', hk, t'.tcbState, rfl, Or.inl rfl⟩
  caps := capsOfState_update_same h e rfl
  cur := hc

end

end Fl4Proofs.P4
