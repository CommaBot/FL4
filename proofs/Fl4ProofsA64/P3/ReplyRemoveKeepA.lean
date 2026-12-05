/-
P3 (AArch64): the spec frame of a reply removal.

`RemKeepA σ σ'` is what `reply_remove` leaves untouched in the spec state:
the user memory, every object that is not an SC, a TCB or a reply, and
every TCB field except its state and SC. The concrete footprint
(`reply_remove_footA`) says which words are written; this says which spec
objects change. Together they carry the IPC buffers, caps and slots to
the transfer that follows the removal.
-/
import Fl4ProofsA64.P3.IpcScPopA
import Fl4ProofsA64.P3.ScSWrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

/-- What a reply removal or refill test keeps in the spec state. -/
def RemKeepA (σ σ' : State Unit) : Prop :=
  σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory ∧
  (∀ p o, σ.kheap p = some o → (∀ y n, o ≠ .schedContext y n) → (∀ x, o ≠ .tcb x) →
    (∀ x, o ≠ .reply x) → σ'.kheap p = some o) ∧
  (∀ p x, σ.kheap p = some (.tcb x) → ∃ y st sc, σ'.kheap p = some (.tcb y) ∧
    y = { x with tcbState := st, tcbSchedContext := sc })

theorem RemKeepA.refl (σ : State Unit) : RemKeepA σ σ :=
  ⟨rfl, fun _ _ h _ _ _ => h, fun _ x h => ⟨x, x.tcbState, x.tcbSchedContext, h, by cases x; rfl⟩⟩

theorem RemKeepA.trans {σ1 σ2 σ3 : State Unit} (h1 : RemKeepA σ1 σ2) (h2 : RemKeepA σ2 σ3) :
    RemKeepA σ1 σ3 := by
  obtain ⟨m1, o1, t1⟩ := h1
  obtain ⟨m2, o2, t2⟩ := h2
  refine ⟨m2.trans m1, fun p o hp a b c => ?_, fun p x hp => ?_⟩
  · exact o2 p o (o1 p o hp a b c) a b c
  · obtain ⟨y, st1, sc1, hy, rfl⟩ := t1 p x hp
    obtain ⟨z, st2, sc2, hz, rfl⟩ := t2 p _ hy
    exact ⟨_, st2, sc2, hz, rfl⟩

/-- An update of one SC to an SC of the same size. -/
theorem RemKeepA.updSc {σ σ' : State Unit} {p : ObjRef} {x y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hh : σ'.kheap = Function.update σ.kheap p (some (.schedContext y n))) : RemKeepA σ σ' := by
  refine ⟨hm, fun q o hq a b c => ?_, fun q x' hq => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact absurd rfl (a x n)
    · rw [hh, Function.update_of_ne e]
      exact hq
  · have e : q ≠ p := by
      intro e
      subst e
      rw [hk] at hq
      cases hq
    exact ⟨x', x'.tcbState, x'.tcbSchedContext, by rw [hh, Function.update_of_ne e]; exact hq,
      by cases x'; rfl⟩

/-- An update of one reply object to a reply object. -/
theorem RemKeepA.updRep {σ σ' : State Unit} {p : ObjRef} {x y : Reply}
    (hk : σ.kheap p = some (.reply x)) (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hh : σ'.kheap = Function.update σ.kheap p (some (.reply y))) : RemKeepA σ σ' := by
  refine ⟨hm, fun q o hq a b c => ?_, fun q x' hq => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact absurd rfl (c x)
    · rw [hh, Function.update_of_ne e]
      exact hq
  · have e : q ≠ p := by
      intro e
      subst e
      rw [hk] at hq
      cases hq
    exact ⟨x', x'.tcbState, x'.tcbSchedContext, by rw [hh, Function.update_of_ne e]; exact hq,
      by cases x'; rfl⟩

/-- A change of one TCB's state and SC. -/
theorem RemKeepA.updTcb {σ σ' : State Unit} {p : ObjRef} {x : Tcb} {st : ThreadState}
    {sc : Option ObjRef} (hk : σ.kheap p = some (.tcb x))
    (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hh : σ'.kheap = Function.update σ.kheap p
      (some (.tcb { x with tcbState := st, tcbSchedContext := sc }))) : RemKeepA σ σ' := by
  refine ⟨hm, fun q o hq a b c => ?_, fun q x' hq => ?_⟩
  · by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact absurd rfl (b x)
    · rw [hh, Function.update_of_ne e]
      exact hq
  · by_cases e : q = p
    · subst e
      rw [hk] at hq
      cases hq
      exact ⟨_, st, sc, by rw [hh, Function.update_self], rfl⟩
    · exact ⟨x', x'.tcbState, x'.tcbSchedContext, by rw [hh, Function.update_of_ne e]; exact hq,
        by cases x'; rfl⟩

theorem RemKeepA.of_kheap {σ σ' : State Unit} (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hh : σ'.kheap = σ.kheap) : RemKeepA σ σ' := by
  refine ⟨hm, fun q o hq _ _ _ => by rw [hh]; exact hq, fun q x hq => ?_⟩
  exact ⟨x, x.tcbState, x.tcbSchedContext, by rw [hh]; exact hq, by cases x; rfl⟩

theorem RemKeepA.of_stsAct (σ : State Unit) (t : ObjRef) : RemKeepA σ (stsAct σ t) :=
  RemKeepA.of_kheap (by unfold stsAct; split_ifs <;> rfl) (stsAct_kheap σ t)

/-- A scheduler step that keeps every TCB but its SC and every non-SC object, with the user memory. -/
theorem RemKeepA.of_skeep {σ σ' : State Unit} (h : SKeepA σ σ')
    (hm : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) : RemKeepA σ σ' := by
  refine ⟨hm, fun p o hp a b c => ?_, fun p x hp => ?_⟩
  · exact h.obj p o hp a b
  · obtain ⟨y, hy, sc, rfl⟩ := h.tcb p x hp
    exact ⟨_, x.tcbState, sc, hy, rfl⟩

theorem RemKeepA.of_rsc (σ : State Unit) (p : ObjRef) (v : Option ObjRef) : RemKeepA σ (rscA σ p v) := by
  unfold rscA
  split
  · rename_i x hx
    exact RemKeepA.updRep hx rfl rfl
  · exact RemKeepA.refl σ

theorem RemKeepA.of_fixHd (σ : State Unit) (N : ObjRef) (l : List ObjRef) : RemKeepA σ (fixHdA σ N l) := by
  cases l with
  | nil => exact RemKeepA.refl σ
  | cons h t => exact RemKeepA.of_rsc σ h (some N)

/-- The pop of the head reply off an SC's stack. -/
theorem RemKeepA.of_popSt {σ : State Unit} {N R : ObjRef} {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap N = some (.schedContext xs ns)) : RemKeepA σ (popStA σ N xs ns R) := by
  rw [popStA_def]
  refine RemKeepA.trans (RemKeepA.updSc (σ' := repStA σ N xs ns xs.scReplies.tail)
    (y := { xs with scReplies := xs.scReplies.tail }) hk rfl rfl) ?_
  refine RemKeepA.trans (RemKeepA.of_fixHd _ _ _) (RemKeepA.of_rsc _ _ _)

/-- The cut of a live stack. -/
theorem RemKeepA.of_repSt {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat} (l : List ObjRef)
    (hk : σ.kheap N = some (.schedContext xs ns)) : RemKeepA σ (repStA σ N xs ns l) :=
  RemKeepA.updSc (y := { xs with scReplies := l }) hk rfl rfl

/-- The unlink of the reply's TCB, as an explicit state. -/
theorem RemKeepA.of_unlink {σ : State Unit} {t r : ObjRef} {x : Tcb} {xr : Reply}
    (hk : σ.kheap t = some (.tcb x)) (hr : σ.kheap r = some (.reply xr)) :
    RemKeepA σ (replyUnlinkStateA σ t r x xr) := by
  have hrt : r ≠ t := by intro h; rw [h, hk] at hr; cases hr
  unfold replyUnlinkStateA
  have s1 : RemKeepA σ (updK σ r (.reply { xr with replyTcb := none })) :=
    RemKeepA.updRep (y := { xr with replyTcb := none }) hr rfl rfl
  have hk1 : (updK σ r (.reply { xr with replyTcb := none })).kheap t = some (.tcb x) := by
    rw [updK_kheap, Function.update_of_ne hrt.symm, hk]
  have s2 := RemKeepA.updTcb (σ := updK σ r (.reply { xr with replyTcb := none }))
    (σ' := updK (updK σ r (.reply { xr with replyTcb := none })) t (.tcb { x with tcbState := .inactive }))
    (st := .inactive) (sc := x.tcbSchedContext) hk1 rfl (by rw [updK_kheap])
  exact (s1.trans s2).trans (RemKeepA.of_stsAct _ _)

/-- The unlink's spec outcome (copy of the private lemma of the reply pop). -/
theorem unlinkTcbSpecFA {σ : State Unit} {t r : ObjRef} {x : Tcb} {xr : Reply}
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

/-- The unlink as a spec frame. -/
theorem replyUnlinkKeepA {σ : State Unit} {t r : ObjRef} {x : Tcb} {xr : Reply}
    (hk : σ.kheap t = some (.tcb x)) (hr : σ.kheap r = some (.reply xr))
    (hback : xr.replyTcb = some t)
    (hblock : x.tcbState = .blockedOnReply r ∨ ∃ ep d, x.tcbState = .blockedOnReceive ep (some r) d) :
    ∃ σ', replyUnlinkTcb (Z := Unit) t r σ = ({((), σ')}, False) ∧ RemKeepA σ σ' :=
  ⟨_, unlinkTcbSpecFA hk hr hback hblock, RemKeepA.of_unlink hk hr⟩

/-- Two outcomes of one spec operation agree. -/
theorem det_outA {a b : State Unit} {X : (Set (Unit × State Unit) × Prop)}
    (h1 : X = ({((), a)}, False)) (h2 : X = ({((), b)}, False)) : a = b := by
  have h := h1.symm.trans h2
  have h' := congrArg Prod.fst h
  have := Set.singleton_eq_singleton_iff.1 h'
  exact (Prod.mk.inj this).2

end
end Fl4ProofsA64.P3.Endp
