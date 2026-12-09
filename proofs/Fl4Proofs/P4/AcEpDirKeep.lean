/-
P4 (DESIGN.md §9), X2 W4, x86: **the endpoint-queue direction fact `EpDirA` survives `cancelBadgedSends`**
(`removeBadged_keeps_EpDirA`, `cancelBadgedSends_keeps_EpDirA`). One badged removal dequeues the thread `t` from the queue of `p`
(the new queue is `removeAll t q`, a sub-list of a `Nodup` list, with the same constructor, or `idleEP` when empty) and writes its thread
state to `restart`/`inactive`; the scheduler steps after it change only scheduling contexts and, for a non-scheduling-context object,
nothing. `t` itself leaves every queue: it was in `p`'s queue, so by `EpDirA` its state names `p` and it cannot be queued on another
endpoint. No premises.
-/
import Fl4Proofs.P4.AcShellS3b
import Fl4Proofs.P4.AcFinInvIpc
import Fl4Proofs.P4.AcFinInvSched

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {σ σ1 σ2 : State Unit}

/-- What a step does to the objects other than a thread `t`'s own: `t` is a thread afterwards, non-scheduling-context objects
other than `t` are unchanged. -/
def OthersKept (t : ObjRef) (σ σ' : State Unit) : Prop :=
  (∃ tc, σ'.kheap t = some (.tcb tc)) ∧
    ∀ o ko, o ≠ t → ¬ IsSc ko → (σ.kheap o = some ko ↔ σ'.kheap o = some ko)

theorem OthersKept.refl {t : ObjRef} (σ : State Unit) (h : ∃ tc, σ.kheap t = some (.tcb tc)) : OthersKept t σ σ :=
  ⟨h, fun _ _ _ _ => Iff.rfl⟩

theorem OthersKept.trans {t : ObjRef} {a b c : State Unit} (h1 : OthersKept t a b) (h2 : OthersKept t b c) :
    OthersKept t a c :=
  ⟨h2.1, fun o ko ho hn => (h1.2 o ko ho hn).trans (h2.2 o ko ho hn)⟩

theorem OthersKept.of_frame {t : ObjRef} {a b : State Unit} {tc : Tcb} (ha : a.kheap t = some (.tcb tc))
    (f : FrameC a b) : OthersKept t a b :=
  ⟨⟨tc, f.fwd ha (fun ⟨_, _, e⟩ => by cases e)⟩, fun o ko _ hn =>
    ⟨fun h => f.fwd h hn, fun h => f.back h hn⟩⟩

theorem OthersKept.of_setState {t : ObjRef} {a : State Unit} {tc : Tcb} (ha : a.kheap t = some (.tcb tc))
    {st : ThreadState} {x : Unit × State Unit} (hx : x ∈ ((setThreadState t st : SMonad Unit Unit) a).1) :
    OthersKept t a x.2 := by
  obtain ⟨e, -⟩ := setThreadState_shape ha hx
  refine ⟨⟨{ tc with tcbState := st }, by rw [e]; simp⟩, fun o ko ho _ => ?_⟩
  rw [e]
  simp [Function.update_of_ne ho]

/-- `restartThreadIfNoFault t`: the thread `t` stays a thread, other non-scheduling-context objects are untouched. -/
theorem restartIfNoFault_others {t : ObjRef} {tc : Tcb} (ha : σ1.kheap t = some (.tcb tc)) {x : Unit × State Unit}
    (h : x ∈ ((restartThreadIfNoFault t : SMonad Unit Unit) σ1).1) : OthersKept t σ1 x.2 := by
  unfold restartThreadIfNoFault at h
  obtain ⟨⟨f, s0⟩, hf, g⟩ := bind_mem h
  obtain ⟨_, -, e⟩ := threadGet_memT hf
  have es : s0 = σ1 := (Prod.mk.inj e).2
  rw [es] at g
  split at g
  · obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem g
    have O1 := OthersKept.of_setState ha h1
    obtain ⟨tc1, htc1⟩ := O1.1
    obtain ⟨⟨o, s2⟩, h2, g2⟩ := bind_mem g1
    unfold getTcbObjRef at h2
    obtain ⟨_, -, e2⟩ := threadGet_memT h2
    have es2 : s2 = s1 := (Prod.mk.inj e2).2
    rw [es2] at g2
    obtain ⟨⟨u3, s3⟩, h3, h4⟩ := bind_mem g2
    have O3 := OthersKept.of_frame htc1
      ((inferInstance : IsFC (ifCondRefillUnblockCheck (Z := Unit) o (some false) (some true))).fc _ _ h3)
    obtain ⟨tc3, htc3⟩ := O3.1
    have O4 := OthersKept.of_frame htc3 ((inferInstance : IsFC (possibleSwitchTo (Z := Unit) t)).fc _ _ h4)
    exact O1.trans (O3.trans O4)
  · exact OthersKept.of_setState ha g

/-- **The pure heap argument.** `y` is the endpoint at `p`, `t` is in its queue, `σ1` is `σ` with the queue's new value, `σ2` keeps the
rest as `OthersKept` says. -/
theorem EpDirA.dequeue_restart {p t : ObjRef} {y : Endpoint} (hd : EpDirA σ) (hk : σ.kheap p = some (.endpoint y))
    (ht : t ∈ y.epQueue) {ep' : Endpoint}
    (hep' : ep' = match removeAll t y.epQueue with
      | [] => Endpoint.idleEP
      | _ => updateEpQueue y (removeAll t y.epQueue) true)
    (h1 : σ1.kheap = Function.update σ.kheap p (some (.endpoint ep'))) (O : OthersKept t σ1 σ2) :
    EpDirA σ2 := by
  have tcbKept : ∀ u x, σ.kheap u = some (.tcb x) → u ≠ t → σ2.kheap u = some (.tcb x) := by
    intro u x hx hu
    have hup : u ≠ p := by rintro rfl; rw [hk] at hx; cases hx
    refine (O.2 u _ hu (fun ⟨_, _, e⟩ => by cases e)).1 ?_
    rw [h1, Function.update_of_ne hup]; exact hx
  obtain ⟨hnd, hmem⟩ := hd p y hk
  obtain ⟨xt, hxt, hdirt⟩ := hmem t ht
  intro p' y' hk2
  have hp't : p' ≠ t := by
    rintro rfl
    obtain ⟨tc, h⟩ := O.1
    rw [h] at hk2; cases hk2
  have hk1 : σ1.kheap p' = some (.endpoint y') :=
    (O.2 p' _ hp't (fun ⟨_, _, e⟩ => by cases e)).2 hk2
  by_cases hpp : p' = p
  · subst hpp
    rw [h1] at hk1
    simp only [Function.update_self, Option.some.injEq, KernelObject.endpoint.injEq] at hk1
    subst hk1
    have hmemq : ∀ u ∈ (removeAll t y.epQueue), u ∈ y.epQueue ∧ u ≠ t := by
      intro u hu
      simp only [removeAll, List.mem_filter, decide_eq_true_eq] at hu
      exact ⟨hu.1, fun e => hu.2 e.symm⟩
    have hndq : (removeAll t y.epQueue).Nodup := List.Nodup.filter _ hnd
    by_cases hq : removeAll t y.epQueue = []
    · rw [hep', hq]; simp [Endpoint.epQueue]
    · have hshape : ep' = updateEpQueue y (removeAll t y.epQueue) true := by
        rw [hep']; cases hr : removeAll t y.epQueue with
        | nil => exact absurd hr hq
        | cons a r => rfl
      subst hshape
      cases y with
      | idleEP => simp [Endpoint.epQueue] at ht
      | recvEP q =>
        refine ⟨by simpa [updateEpQueue, Endpoint.epQueue] using hndq, fun u hu => ?_⟩
        simp only [updateEpQueue, Endpoint.epQueue] at hu
        obtain ⟨hu1, hu2⟩ := hmemq u hu
        obtain ⟨x, hx, hdir⟩ := hmem u hu1
        exact ⟨x, tcbKept u x hx hu2, hdir⟩
      | sendEP q =>
        refine ⟨by simpa [updateEpQueue, Endpoint.epQueue] using hndq, fun u hu => ?_⟩
        simp only [updateEpQueue, Endpoint.epQueue] at hu
        obtain ⟨hu1, hu2⟩ := hmemq u hu
        obtain ⟨x, hx, hdir⟩ := hmem u hu1
        exact ⟨x, tcbKept u x hx hu2, hdir⟩
  · have hks : σ.kheap p' = some (.endpoint y') := by
      rw [h1, Function.update_of_ne hpp] at hk1; exact hk1
    obtain ⟨hnd', hmem'⟩ := hd p' y' hks
    refine ⟨hnd', fun u hu => ?_⟩
    obtain ⟨x, hx, hdir⟩ := hmem' u hu
    have hut : u ≠ t := by
      rintro rfl
      rw [hxt] at hx
      cases hx
      have hdu : p = p' := by
        cases y with
        | idleEP => simp [Endpoint.epQueue] at ht
        | recvEP q =>
          cases y' with
          | idleEP => simp [Endpoint.epQueue] at hu
          | recvEP q' =>
            obtain ⟨r, d, h1⟩ := hdirt
            obtain ⟨r', d', h2⟩ := hdir
            rw [h1] at h2
            injection h2 with e1
          | sendEP q' =>
            obtain ⟨r, d, h1⟩ := hdirt
            obtain ⟨d', h2⟩ := hdir
            rw [h1] at h2
            cases h2
        | sendEP q =>
          cases y' with
          | idleEP => simp [Endpoint.epQueue] at hu
          | recvEP q' =>
            obtain ⟨d, h1⟩ := hdirt
            obtain ⟨r', d', h2⟩ := hdir
            rw [h1] at h2
            cases h2
          | sendEP q' =>
            obtain ⟨d, h1⟩ := hdirt
            obtain ⟨d', h2⟩ := hdir
            rw [h1] at h2
            injection h2 with e1
      exact hpp hdu.symm
    exact ⟨x, tcbKept u x hx hut, hdir⟩

/-- A frame step (only scheduling contexts may change) keeps `EpDirA`. -/
theorem EpDirA.of_frame (f : FrameC σ σ1) (hd : EpDirA σ) : EpDirA σ1 := by
  intro p y hk
  have hk0 : σ.kheap p = some (.endpoint y) := f.back hk (fun ⟨_, _, e⟩ => by cases e)
  obtain ⟨hnd, hm⟩ := hd p y hk0
  refine ⟨hnd, fun u hu => ?_⟩
  obtain ⟨x, hx, hdir⟩ := hm u hu
  exact ⟨x, f.fwd hx (fun ⟨_, _, e⟩ => by cases e), hdir⟩

/-- **One badged removal keeps `EpDirA`.** -/
theorem removeBadged_keeps_EpDirA {t p : ObjRef} {badge : Badge} (hd : EpDirA σ) {x : Unit × State Unit}
    (h : x ∈ ((removeAndRestartBadgedThread t p badge : SMonad Unit Unit) σ).1) : EpDirA x.2 := by
  unfold removeAndRestartBadgedThread at h
  obtain ⟨⟨st, s0⟩, hst, g⟩ := bind_mem h
  unfold getThreadState at hst
  obtain ⟨tc, htc, e⟩ := threadGet_memT hst
  have es : s0 = σ := (Prod.mk.inj e).2
  rw [es] at g
  unfold NonDet.when at g
  split at g
  swap
  · have ex : x = ((), σ) := g
    rw [ex]; exact hd
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem g
  unfold tcbEpDequeue at h1
  obtain ⟨⟨ep, s00⟩, hg, d1⟩ := bind_mem h1
  obtain ⟨hk, es0⟩ := getEndpoint_mem hg
  dsimp only at hk es0 d1
  subst es0
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, _, e1⟩ := setEndpoint_mem d5
  have es1 : s1 = _ := (Prod.mk.inj e1).2
  obtain ⟨xt, hxt, -⟩ := (hd _ _ hk).2 t hmem
  have hne : t ≠ p := by rintro rfl; rw [hk] at hxt; cases hxt
  have hs1t : s1.kheap t = some (.tcb xt) := by
    rw [es1]; simpa [updHeap, Function.update_of_ne hne] using hxt
  exact EpDirA.dequeue_restart hd hk hmem rfl (by rw [es1]; rfl) (restartIfNoFault_others hs1t h2)

/-- **`cancelBadgedSends` keeps `EpDirA`.** -/
theorem cancelBadgedSends_keeps_EpDirA {p : ObjRef} {badge : Badge} (hd : EpDirA σ) {x : Unit × State Unit}
    (h : x ∈ ((cancelBadgedSends p badge : SMonad Unit Unit) σ).1) : EpDirA x.2 := by
  unfold cancelBadgedSends at h
  obtain ⟨⟨ep, s0⟩, hg, h1⟩ := bind_mem h
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es h1
  subst es
  cases ep with
  | idleEP => have e : x = ((), s0) := h1
              rw [e]; exact hd
  | recvEP q => have e : x = ((), s0) := h1
                rw [e]; exact hd
  | sendEP q =>
    have loop : ∀ (l : List ObjRef) (s : State Unit) (y : Unit × State Unit), EpDirA s →
        y ∈ ((NonDet.mapMx (fun t => removeAndRestartBadgedThread t p badge) l : SMonad Unit Unit) s).1 → EpDirA y.2 := by
      intro l
      induction l with
      | nil => intro s y hs hy; have e : y = ((), s) := hy
               rw [e]; exact hs
      | cons a rest ih =>
        intro s y hs hy
        obtain ⟨⟨u, s1⟩, h1, h2⟩ := bind_mem (show y ∈ ((removeAndRestartBadgedThread a p badge >>= fun _ =>
          NonDet.mapMx (fun t => removeAndRestartBadgedThread t p badge) rest : SMonad Unit Unit) s).1 from hy)
        exact ih s1 y (removeBadged_keeps_EpDirA hs h1) h2
    obtain ⟨⟨u, s1⟩, h2, h3⟩ := bind_mem h1
    have E1 := loop _ _ _ hd h2
    exact EpDirA.of_frame ((inferInstance : IsFC (rescheduleRequired (Z := Unit))).fc _ _ h3) E1

end

end Fl4Proofs.P4
