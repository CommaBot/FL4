/-
P4 (DESIGN.md §9), FinInv, AArch64: **`K` across single object writes**, reusable by finalisation and by the sequential
steps of IPC (S3a): `FinK.setEp` / `setNtfn` / `setReply` / `setTcb`. Each asks only for the obligations of the
object written (and only when a cap names it); a TCB write may change the state of a thread no named object refers to
(`Unqueued`) and the binding of a thread no named notification binds. No premises.
-/
import Fl4Proofs.P4.AcFinInv
import Fl4Proofs.P4.AcFinNtfn

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3
open Classical

noncomputable section

/-! ## Which objects `K` speaks of -/

/-- A cap names the endpoint `p`. -/
def NamedEp (σ : State Unit) (p : ObjRef) : Prop := ∃ b r, Avail σ (.endpointCap p b r)
/-- A cap names the notification `p`. -/
def NamedNtfn (σ : State Unit) (p : ObjRef) : Prop := ∃ b r, Avail σ (.notificationCap p b r)
/-- A cap names the Reply object `p`. -/
def NamedReply (σ : State Unit) (p : ObjRef) : Prop := ∃ rr, Avail σ (.replyCap p rr)

/-- No named object refers to the thread `t` as queued or linked. -/
structure Unqueued (σ : State Unit) (t : ObjRef) : Prop where
  ep : ∀ p y, NamedEp σ p → σ.kheap p = some (.endpoint y) → t ∉ y.epQueue
  ntfn : ∀ p y q, NamedNtfn σ p → σ.kheap p = some (.notification y) → y.ntfnObj = .waitingNtfn q → t ∉ q
  reply : ∀ r z, NamedReply σ r → σ.kheap r = some (.reply z) → z.replyTcb ≠ some t

namespace FinK

variable {σ : State Unit}

theorem ofEp (h : FinK σ) {p : ObjRef} (hn : NamedEp σ p) :
    ∃ y, σ.kheap p = some (.endpoint y) ∧ ∀ u ∈ y.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt y p x.tcbState := by
  obtain ⟨b, r, sl, hh, hc⟩ := hn
  exact h.epCap sl p b r hh hc

theorem ofNtfn (h : FinK σ) {p : ObjRef} (hn : NamedNtfn σ p) :
    ∃ y, σ.kheap p = some (.notification y) ∧
      (∀ q, y.ntfnObj = .waitingNtfn q → ∀ u ∈ q, ∃ x, σ.kheap u = some (.tcb x) ∧
        x.tcbState = .blockedOnNotification p) ∧
      (∀ t, y.ntfnBoundTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some p) := by
  obtain ⟨b, r, sl, hh, hc⟩ := hn
  exact h.ntfnCap sl p b r hh hc

theorem ofReply (h : FinK σ) {r : ObjRef} (hn : NamedReply σ r) :
    ∃ z, σ.kheap r = some (.reply z) ∧ ∀ t, z.replyTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧
      (x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) := by
  obtain ⟨rr, sl, hh, hc⟩ := hn
  exact h.replyCap sl r rr hh hc

theorem mk' (hf : FrameNoWrapA σ) (hra : PtOk σ) (hva : ∀ c, Avail σ c → VaBound c) (he : ∀ p, NamedEp σ p → ∃ y, σ.kheap p = some (.endpoint y) ∧
      ∀ u ∈ y.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt y p x.tcbState)
    (hn : ∀ p, NamedNtfn σ p → ∃ y, σ.kheap p = some (.notification y) ∧
      (∀ q, y.ntfnObj = .waitingNtfn q → ∀ u ∈ q, ∃ x, σ.kheap u = some (.tcb x) ∧
        x.tcbState = .blockedOnNotification p) ∧
      (∀ t, y.ntfnBoundTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbBoundNotification = some p))
    (hr : ∀ r, NamedReply σ r → ∃ z, σ.kheap r = some (.reply z) ∧
      ∀ t, z.replyTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧
        (x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d)) :
    FinK σ where
  frame := hf
  rootAligned := hra.1
  vsAligned := hra.2
  capVa := hva
  epCap sl p b r hh hc := he p ⟨b, r, sl, hh, hc⟩
  ntfnCap sl p b r hh hc := hn p ⟨b, r, sl, hh, hc⟩
  replyCap sl r rr hh hc := hr r ⟨rr, sl, hh, hc⟩

end FinK

/-! ## One write of a non-CNode object keeps the caps -/

/-- A write that keeps the object's cap slots and whether it is a TCB, of an object that is not a CNode. -/
structure CapSame (old new : KernelObject) : Prop where
  caps : capOf new = capOf old
  tcb : (∃ t, new = .tcb t) → ∃ t, old = .tcb t
  cnode : ∀ sz cn, new ≠ .cnode sz cn

theorem avail_write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (hc : CapSame old new) (c : Cap) (h : Avail (updHeap σ p new) c) : Avail σ c := by
  obtain ⟨⟨q, idx⟩, hh, hcap⟩ := h
  by_cases hq : q = p
  · subst hq
    have hcap' : capOf old idx = some c := by
      rw [← hc.caps]; simpa [capsOfState, updHeap] using hcap
    refine ⟨(q, idx), ?_, by simp [capsOfState, hold, hcap']⟩
    rcases hh with ⟨t, ht⟩ | ⟨sz, cn, ht, -⟩
    · have : new = .tcb t := by simpa [updHeap] using ht
      obtain ⟨t0, e⟩ := hc.tcb ⟨t, this⟩
      exact Or.inl ⟨t0, e ▸ hold⟩
    · have : new = .cnode sz cn := by simpa [updHeap] using ht
      exact absurd this (hc.cnode sz cn)
  · refine ⟨(q, idx), ?_, by simpa [capsOfState, updHeap, Function.update_of_ne hq] using hcap⟩
    simpa [HolderOkA, updHeap, Function.update_of_ne hq] using hh

theorem upd_ne {σ : State Unit} {p q : ObjRef} {new : KernelObject} (h : q ≠ p) :
    (updHeap σ p new).kheap q = σ.kheap q := by simp [updHeap, Function.update_of_ne h]

theorem upd_eq {σ : State Unit} {p : ObjRef} {new : KernelObject} : (updHeap σ p new).kheap p = some new := by
  simp [updHeap]

/-- A thread keeps its object across a write elsewhere. -/
theorem tcb_upd_ne {σ : State Unit} {p u : ObjRef} {old new : KernelObject} {x : Tcb} (hold : σ.kheap p = some old)
    (hnt : ∀ t, old ≠ .tcb t) (hx : σ.kheap u = some (.tcb x)) : (updHeap σ p new).kheap u = some (.tcb x) := by
  rw [upd_ne]
  · exact hx
  · rintro rfl
    rw [hold] at hx
    exact hnt x (Option.some.inj hx)

namespace FinK

variable {σ : State Unit}

theorem setEp (h : FinK σ) {p : ObjRef} {y0 y' : Endpoint} (hold : σ.kheap p = some (.endpoint y0))
    (hq : NamedEp σ p → ∀ u ∈ y'.epQueue, ∃ x, σ.kheap u = some (.tcb x) ∧ EpQueuedSt y' p x.tcbState) :
    FinK (updHeap σ p (.endpoint y')) := by
  have av : ∀ c, Avail (updHeap σ p (.endpoint y')) c → Avail σ c :=
    avail_write hold ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩
  have tk : ∀ u x, σ.kheap u = some (.tcb x) → (updHeap σ p (.endpoint y')).kheap u = some (.tcb x) :=
    fun u x => tcb_upd_ne hold (fun _ e => by cases e)
  refine FinK.mk' (frameNoWrap_keep h.frame fun c _ hav => av c hav)
    (PtOk.upd hold (by simp [IsVsObj]) (by simp [IsVsObj]) h.ptOk)
    (fun c hav => h.capVa c (av c hav)) (fun q hn => ?_) (fun q hn => ?_) fun q hn => ?_
  · have hn0 : NamedEp σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    by_cases e : q = p
    · subst e
      refine ⟨y', upd_eq, fun u hu => ?_⟩
      obtain ⟨x, hx, hs⟩ := hq hn0 u hu
      exact ⟨x, tk u x hx, hs⟩
    · obtain ⟨y, hy, hu⟩ := h.ofEp hn0
      refine ⟨y, by rw [upd_ne e]; exact hy, fun u hm => ?_⟩
      obtain ⟨x, hx, hs⟩ := hu u hm
      exact ⟨x, tk u x hx, hs⟩
  · have hn0 : NamedNtfn σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    obtain ⟨y, hy, h1, h2⟩ := h.ofNtfn hn0
    have e : q ≠ p := by rintro rfl; rw [hold] at hy; cases hy
    refine ⟨y, by rw [upd_ne e]; exact hy, fun qs hqs u hu => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, hs⟩ := h1 qs hqs u hu
      exact ⟨x, tk u x hx, hs⟩
    · obtain ⟨x, hx, hs⟩ := h2 t ht
      exact ⟨x, tk t x hx, hs⟩
  · have hn0 : NamedReply σ q := let ⟨rr, a⟩ := hn; ⟨rr, av _ a⟩
    obtain ⟨z, hz, h1⟩ := h.ofReply hn0
    have e : q ≠ p := by rintro rfl; rw [hold] at hz; cases hz
    refine ⟨z, by rw [upd_ne e]; exact hz, fun t ht => ?_⟩
    obtain ⟨x, hx, hs⟩ := h1 t ht
    exact ⟨x, tk t x hx, hs⟩

theorem setNtfn (h : FinK σ) {p : ObjRef} {y0 y' : Notification} (hold : σ.kheap p = some (.notification y0))
    (hq : NamedNtfn σ p → ∀ q, y'.ntfnObj = .waitingNtfn q → ∀ u ∈ q, ∃ x, σ.kheap u = some (.tcb x) ∧
      x.tcbState = .blockedOnNotification p)
    (hb : NamedNtfn σ p → ∀ t, y'.ntfnBoundTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧
      x.tcbBoundNotification = some p) :
    FinK (updHeap σ p (.notification y')) := by
  have av : ∀ c, Avail (updHeap σ p (.notification y')) c → Avail σ c :=
    avail_write hold ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩
  have tk : ∀ u x, σ.kheap u = some (.tcb x) → (updHeap σ p (.notification y')).kheap u = some (.tcb x) :=
    fun u x => tcb_upd_ne hold (fun _ e => by cases e)
  refine FinK.mk' (frameNoWrap_keep h.frame fun c _ hav => av c hav)
    (PtOk.upd hold (by simp [IsVsObj]) (by simp [IsVsObj]) h.ptOk)
    (fun c hav => h.capVa c (av c hav)) (fun q hn => ?_) (fun q hn => ?_) fun q hn => ?_
  · have hn0 : NamedEp σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    obtain ⟨y, hy, hu⟩ := h.ofEp hn0
    have e : q ≠ p := by rintro rfl; rw [hold] at hy; cases hy
    refine ⟨y, by rw [upd_ne e]; exact hy, fun u hm => ?_⟩
    obtain ⟨x, hx, hs⟩ := hu u hm
    exact ⟨x, tk u x hx, hs⟩
  · have hn0 : NamedNtfn σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    by_cases e : q = p
    · subst e
      refine ⟨y', upd_eq, fun qs hqs u hu => ?_, fun t ht => ?_⟩
      · obtain ⟨x, hx, hs⟩ := hq hn0 qs hqs u hu
        exact ⟨x, tk u x hx, hs⟩
      · obtain ⟨x, hx, hs⟩ := hb hn0 t ht
        exact ⟨x, tk t x hx, hs⟩
    · obtain ⟨y, hy, h1, h2⟩ := h.ofNtfn hn0
      refine ⟨y, by rw [upd_ne e]; exact hy, fun qs hqs u hu => ?_, fun t ht => ?_⟩
      · obtain ⟨x, hx, hs⟩ := h1 qs hqs u hu
        exact ⟨x, tk u x hx, hs⟩
      · obtain ⟨x, hx, hs⟩ := h2 t ht
        exact ⟨x, tk t x hx, hs⟩
  · have hn0 : NamedReply σ q := let ⟨rr, a⟩ := hn; ⟨rr, av _ a⟩
    obtain ⟨z, hz, h1⟩ := h.ofReply hn0
    have e : q ≠ p := by rintro rfl; rw [hold] at hz; cases hz
    refine ⟨z, by rw [upd_ne e]; exact hz, fun t ht => ?_⟩
    obtain ⟨x, hx, hs⟩ := h1 t ht
    exact ⟨x, tk t x hx, hs⟩

theorem setReply (h : FinK σ) {p : ObjRef} {z0 z' : Reply} (hold : σ.kheap p = some (.reply z0))
    (hq : NamedReply σ p → ∀ t, z'.replyTcb = some t → ∃ x, σ.kheap t = some (.tcb x) ∧
      (x.tcbState = .blockedOnReply p ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some p) d)) :
    FinK (updHeap σ p (.reply z')) := by
  have av : ∀ c, Avail (updHeap σ p (.reply z')) c → Avail σ c :=
    avail_write hold ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩
  have tk : ∀ u x, σ.kheap u = some (.tcb x) → (updHeap σ p (.reply z')).kheap u = some (.tcb x) :=
    fun u x => tcb_upd_ne hold (fun _ e => by cases e)
  refine FinK.mk' (frameNoWrap_keep h.frame fun c _ hav => av c hav)
    (PtOk.upd hold (by simp [IsVsObj]) (by simp [IsVsObj]) h.ptOk)
    (fun c hav => h.capVa c (av c hav)) (fun q hn => ?_) (fun q hn => ?_) fun q hn => ?_
  · have hn0 : NamedEp σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    obtain ⟨y, hy, hu⟩ := h.ofEp hn0
    have e : q ≠ p := by rintro rfl; rw [hold] at hy; cases hy
    refine ⟨y, by rw [upd_ne e]; exact hy, fun u hm => ?_⟩
    obtain ⟨x, hx, hs⟩ := hu u hm
    exact ⟨x, tk u x hx, hs⟩
  · have hn0 : NamedNtfn σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    obtain ⟨y, hy, h1, h2⟩ := h.ofNtfn hn0
    have e : q ≠ p := by rintro rfl; rw [hold] at hy; cases hy
    refine ⟨y, by rw [upd_ne e]; exact hy, fun qs hqs u hu => ?_, fun t ht => ?_⟩
    · obtain ⟨x, hx, hs⟩ := h1 qs hqs u hu
      exact ⟨x, tk u x hx, hs⟩
    · obtain ⟨x, hx, hs⟩ := h2 t ht
      exact ⟨x, tk t x hx, hs⟩
  · have hn0 : NamedReply σ q := let ⟨rr, a⟩ := hn; ⟨rr, av _ a⟩
    by_cases e : q = p
    · subst e
      refine ⟨z', upd_eq, fun t ht => ?_⟩
      obtain ⟨x, hx, hs⟩ := hq hn0 t ht
      exact ⟨x, tk t x hx, hs⟩
    · obtain ⟨z, hz, h1⟩ := h.ofReply hn0
      refine ⟨z, by rw [upd_ne e]; exact hz, fun t ht => ?_⟩
      obtain ⟨x, hx, hs⟩ := h1 t ht
      exact ⟨x, tk t x hx, hs⟩

/-- A TCB write keeping its cap slots. -/
theorem setTcb (h : FinK σ) {t : ObjRef} {x x' : Tcb} (hold : σ.kheap t = some (.tcb x))
    (hc : capOf (.tcb x') = capOf (.tcb x)) (hs : x'.tcbState = x.tcbState ∨ Unqueued σ t)
    (hb : x'.tcbBoundNotification = x.tcbBoundNotification ∨
      ∀ p y, NamedNtfn σ p → σ.kheap p = some (.notification y) → y.ntfnBoundTcb ≠ some t) :
    FinK (updHeap σ t (.tcb x')) := by
  have av : ∀ c, Avail (updHeap σ t (.tcb x')) c → Avail σ c :=
    avail_write hold ⟨hc, fun _ => ⟨x, rfl⟩, fun _ _ e => by cases e⟩
  have obj : ∀ q (o : KernelObject), (∀ y, o ≠ .tcb y) → σ.kheap q = some o →
      (updHeap σ t (.tcb x')).kheap q = some o := by
    intro q o hn hq
    rw [upd_ne]
    · exact hq
    · rintro rfl
      rw [hold] at hq
      exact hn x (Option.some.inj hq).symm
  have th : ∀ u (y : Tcb), σ.kheap u = some (.tcb y) → ∃ y', (updHeap σ t (.tcb x')).kheap u = some (.tcb y') ∧
      (y'.tcbState = y.tcbState ∨ (u = t ∧ Unqueued σ t)) ∧
      (y'.tcbBoundNotification = y.tcbBoundNotification ∨ (u = t ∧
        ∀ p z, NamedNtfn σ p → σ.kheap p = some (.notification z) → z.ntfnBoundTcb ≠ some t)) := by
    intro u y hy
    by_cases e : u = t
    · subst e
      rw [hold] at hy; cases hy
      exact ⟨x', upd_eq, hs.imp id fun u => ⟨rfl, u⟩, hb.imp id fun u => ⟨rfl, u⟩⟩
    · exact ⟨y, by rw [upd_ne e]; exact hy, Or.inl rfl, Or.inl rfl⟩
  refine FinK.mk' (frameNoWrap_keep h.frame fun c _ hav => av c hav)
    (PtOk.upd hold (by simp [IsVsObj]) (by simp [IsVsObj]) h.ptOk)
    (fun c hav => h.capVa c (av c hav)) (fun q hn => ?_) (fun q hn => ?_) fun q hn => ?_
  · have hn0 : NamedEp σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    obtain ⟨y, hy, hu⟩ := h.ofEp hn0
    refine ⟨y, obj q _ (fun _ e => by cases e) hy, fun u hm => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hu u hm
    obtain ⟨z', hk', hst, -⟩ := th u z hz
    rcases hst with e | ⟨rfl, uq⟩
    · exact ⟨z', hk', e ▸ hz'⟩
    · exact absurd hm (uq.ep q y hn0 hy)
  · have hn0 : NamedNtfn σ q := let ⟨b, r, a⟩ := hn; ⟨b, r, av _ a⟩
    obtain ⟨y, hy, h1, h2⟩ := h.ofNtfn hn0
    refine ⟨y, obj q _ (fun _ e => by cases e) hy, fun qs hqs u hu => ?_, fun v hv => ?_⟩
    · obtain ⟨z, hz, hz'⟩ := h1 qs hqs u hu
      obtain ⟨z', hk', hst, -⟩ := th u z hz
      rcases hst with e | ⟨rfl, uq⟩
      · exact ⟨z', hk', e.trans hz'⟩
      · exact absurd hu (uq.ntfn q y qs hn0 hy hqs)
    · obtain ⟨z, hz, hz'⟩ := h2 v hv
      obtain ⟨z', hk', -, hbd⟩ := th v z hz
      rcases hbd with e | ⟨rfl, nb⟩
      · exact ⟨z', hk', e.trans hz'⟩
      · exact absurd hv (nb q y hn0 hy)
  · have hn0 : NamedReply σ q := let ⟨rr, a⟩ := hn; ⟨rr, av _ a⟩
    obtain ⟨z, hz, h1⟩ := h.ofReply hn0
    refine ⟨z, obj q _ (fun _ e => by cases e) hz, fun u hu => ?_⟩
    obtain ⟨w, hw, hw'⟩ := h1 u hu
    obtain ⟨w', hk', hst, -⟩ := th u w hw
    rcases hst with e | ⟨rfl, uq⟩
    · exact ⟨w', hk', e ▸ hw'⟩
    · exact absurd hu (uq.reply q z hn0 hz)

end FinK

/-! ## Notification unbinding -/

theorem FinK.doUnbindNotification {σ : State Unit} (h : FinK σ) {n t : ObjRef}
    (hb : ∃ tc, σ.kheap t = some (.tcb tc) ∧ tc.tcbBoundNotification = some n) {x : Unit × State Unit}
    (hx : x ∈ ((Fl4Spec.doUnbindNotification n t : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold Fl4Spec.doUnbindNotification setNtfnObjRef updateSkObjRef setTcbObjRef at hx
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem hx
  obtain ⟨⟨nt, s0⟩, hg, h1'⟩ := bind_mem h1
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es h1'
  subst es
  obtain ⟨old, hk', e1⟩ := setNotification_mem h1'
  cases e1
  have K1 : FinK (updHeap s0 n (.notification (ntfnBoundTcbUpdate (fun _ => none) nt))) := by
    refine h.setNtfn hk (fun hn q hq u hu => ?_) fun _ v hv => by cases hv
    obtain ⟨y, hy, h1, -⟩ := h.ofNtfn hn
    rw [hk] at hy; cases hy
    exact h1 q hq u hu
  obtain ⟨tc, htc, hbn⟩ := hb
  have hne : t ≠ n := by
    rintro rfl
    rw [htc] at hk
    simp at hk
  have htc1 : (updHeap s0 n (.notification (ntfnBoundTcbUpdate (fun _ => none) nt))).kheap t = some (.tcb tc) := by
    rw [upd_ne hne]; exact htc
  obtain ⟨tc', htc', e2⟩ := threadSet_memF h2
  rw [htc1] at htc'; cases htc'
  rw [e2]
  refine K1.setTcb htc1 rfl (Or.inl rfl) (Or.inr fun p y hn hy hbt => ?_)
  by_cases e : p = n
  · subst e
    rw [upd_eq] at hy
    cases hy
    cases hbt
  · obtain ⟨y', hy', -, h2'⟩ := K1.ofNtfn hn
    rw [hy] at hy'; cases hy'
    obtain ⟨z, hz, hz'⟩ := h2' t hbt
    rw [htc1] at hz; cases hz
    rw [hbn] at hz'
    exact e (Option.some.inj hz').symm

theorem FinK.unbindNotification {σ : State Unit} (h : FinK σ) {t : ObjRef} {x : Unit × State Unit}
    (hx : x ∈ ((Fl4Spec.unbindNotification t : SMonad Unit Unit) σ).1) : FinK x.2 := by
  unfold Fl4Spec.unbindNotification getTcbObjRef at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  obtain ⟨tc, htc, e⟩ := threadGet_memF hy
  subst e
  dsimp only at h1
  cases hb : tc.tcbBoundNotification with
  | none =>
    rw [hb] at h1
    have e : x = ((), σ) := h1
    subst e
    exact h
  | some n =>
    rw [hb] at h1
    exact h.doUnbindNotification ⟨tc, htc, hb⟩ h1

theorem FinK.unbindMaybeNotification {σ : State Unit} (h : FinK σ) {n : ObjRef} (hn : NamedNtfn σ n)
    {x : Unit × State Unit} (hx : x ∈ ((Fl4Spec.unbindMaybeNotification n : SMonad Unit Unit) σ).1) :
    FinK x.2 := by
  unfold Fl4Spec.unbindMaybeNotification getNtfnObjRef getSkObjRef at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  obtain ⟨⟨nt, s0⟩, hg, hy'⟩ := bind_mem hy
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es hy'
  subst es
  have e := pure_mem hy'
  subst e
  dsimp only at h1
  cases hbt : nt.ntfnBoundTcb with
  | none =>
    rw [hbt] at h1
    have e : x = ((), s0) := h1
    subst e
    exact h
  | some t =>
    rw [hbt] at h1
    obtain ⟨y', hy', -, h2⟩ := h.ofNtfn hn
    rw [hk] at hy'; cases hy'
    exact h.doUnbindNotification (h2 t hbt) h1

end

end Fl4Proofs.P4
