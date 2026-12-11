import Fl4ProofsA64.P1.S1aActUtEnd
import Fl4ProofsA64.P1.S1aActFlagsSet
import Fl4ProofsA64.P1.S1aActYieldPlace

/-!
P1 (aarch64, Wave 34 slot 4): **the Endpoint a Retype creates is idle and named by its cap, from the decode's end through the epilogue.**

`FreshEp st x e s`: slot `x` holds the full-rights, badge-`0` Endpoint cap on `e`, and every word of the endpoint object at `e` is `0` (idle: no thread queued).

* **`S1aRtEnd.freshEp`**: for each object `j` of an Endpoint creation (`dev = false`, `new_type = 2`), at the decode's end `q`: the object is an `ep` of the grown heap, its destination slot is a slot, and `FreshEp` holds.
* **`S1aRtEnd.epOff`**: the endpoint's words are outside the TCBs, the nodes and the `Ω` words.
* **`S1aRtEnd.freshEp_sts`**: `set_thread_state` of the current thread (the end of `handle_invocation`) keeps `FreshEp`.
* **`FreshEp.finish`**: `syscall::finish` keeps `FreshEp`, when it resumes the current thread with nothing due.

Not covered: the entry premises of a second syscall on the new cap (its budget, registers and lookups); `finish` when it switches thread or has a timer or a release due.

Premises: `FreshEp.finish` takes the chain and [J] `RunVcpuInv` at its start (for the slot words) and, [V?], the state facts of `finish.resumeW` (`SwOK`, action `RESUME_CURRENT`, no timer, no release head, not yielding, current thread running): no theorem here instantiates them after a Retype.
The other theorems are witnessed at the Retype state (`ut_freshEp`). No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P2.PathObl

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H H' : Heap} {Cs : Set U64}
  {OS OS1 Vc Ub U Ac0 Ac' : Set U64} {s s1 q : S} {ia ie lo hi : Nat}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi aligned nt us dest off win : U64}

/-- **Slot `x` holds the new Endpoint cap on `e`, and the endpoint object is idle** (all its words `0`). -/
def FreshEp (st : machine.Store S) [L : LawfulStore st] (x e : U64) (s : S) : Prop :=
  capA st s x = .Endpoint e 0#u64 true true true true ∧ ∀ b, Aligned b → InObj e .ep b → L.mem s b = 0#u64

section
variable
  (E : S1aRtEnd st H Cs OS Vc Ub U Ac0 s ia ie slot p sb fi false extra H' OS1 Ac' s1 q lo hi aligned nt us dest off win)
  (two : nt.val = 2) {j : Nat} (hj : j < win.val)
include E two hj

/-- **At the decode's end every new Endpoint is idle and its destination slot names it.** -/
theorem S1aRtEnd.freshEp : H' (bjA aligned (zA nt.val us) j) = some .ep ∧
    djA dest off j ∈ s1aRtSlots OS1 false nt us aligned win ∧
    FreshEp st (djA dest off j) (bjA aligned (zA nt.val us) j) q := by
  have U := E.rt.creation
  have obj : H' (bjA aligned (zA nt.val us) j) = some .ep := U.hn rfl j hj .ep (by rw [two]; rfl)
  have new := E.rt.newSlot hj
  refine ⟨obj, new.1, ?_, fun b al inside => ?_⟩
  · rw [new.2, two]; rfl
  · have zv : (zA nt.val us).val = 4 := by rw [two]; rfl
    have at_j := bj_facts hj (U.A.aw.trans U.A.pf)
    rw [zv] at at_j
    unfold InObj at inside
    have bits : HKind.ep.bits = 4 := by simp [HKind.bits]
    rw [bits] at inside
    refine U.E.zero rfl (by unfold WKA; omega) b al (by omega) ?_
    rw [zv]
    omega

/-- **The new endpoint's words are outside the TCBs, the nodes and the `Ω` words.** -/
theorem S1aRtEnd.epOff (b : U64) (al : Aligned b) (inside : InObj (bjA aligned (zA nt.val us) j) .ep b) :
    OutsideObjs st H'.tcbs Cs q b ∧ b ∉ H'.omega := by
  have obj := (E.freshEp two hj).1
  have bits : HKind.ep.bits = 4 := by simp [HKind.bits]
  have bounds := inside
  unfold InObj at bounds
  rw [bits] at bounds
  constructor
  · obtain ⟨⟨Q, R, sq⟩, -⟩ := E.blk
    obtain ⟨Es, EQ, w1, -, -, -, -, ty⟩ := sq.eps
    have member : bjA aligned (zA nt.val us) j ∈ Es := (ty.2.2.1 _).2 (Or.inl obj)
    obtain ⟨hE, hEN, -⟩ := w1 _ member
    have out := ep_out hE hEN
    have a0 := hE.align
    have a8 : b.val % 8 = 0 := al
    by_cases head : b.val = (bjA aligned (zA nt.val us) j).val
    · have e : b = epHeadA (bjA aligned (zA nt.val us) j) :=
        UScalar.eq_of_val_eq (by rw [epHeadA_val]; exact head)
      rw [e]; exact out.1
    · have e : b = epTSA (bjA aligned (zA nt.val us) j) :=
        UScalar.eq_of_val_eq (by rw [epTSA_val hE]; omega)
      rw [e]; exact out.2
  · rintro ⟨-, p0, k, hp, kind, other⟩
    by_cases same : p0 = bjA aligned (zA nt.val us) j
    · rw [same, obj] at hp
      cases hp
      rcases kind with h | ⟨z, h⟩ | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
    · have apart := E.rt.heapOK.disj p0 k _ .ep hp obj same
      unfold InObj at other
      rw [bits] at apart
      generalize (2 : Nat) ^ k.bits = W at apart other
      omega

/-- **`set_thread_state` of the current thread keeps the new endpoint and its cap.** -/
theorem S1aRtEnd.freshEp_sts (cur : L.curW s ∈ H.tcbs) (v : U64) :
    sched.set_thread_state st q (L.curW s) v ⦃ s3 =>
      FreshEp st (djA dest off j) (bjA aligned (zA nt.val us) j) s3 ⦄ := by
  have f := E.freshEp two hj
  have hct : L.curW s ∈ H'.tcbs := by rw [E.rt.tcbs_en (Or.inl two) rfl]; exact cur
  obtain ⟨⟨Q, R, sq⟩, -⟩ := E.blk
  have os := E.rt.osokEnd (fun _ => E.rt.sys.ly.ut0 slot E.rt.place.src p sb fi E.rt.sourceCap)
  refine WP.spec_mono (sts_fine q (L.curW s) v (sq.nodes _ sq.cur) (sq.tcbs _ hct)) fun s3 w => ?_
  have keep := stt_osk os sq hct w
  refine ⟨(keep.capA f.2.1).trans f.2.2.1, fun b al inside => ?_⟩
  have out := (E.epOff two hj b al inside).1
  refine (w.mem_eq al ?_).trans (f.2.2.2 b al inside)
  rintro (h | h)
  · rw [stA_eq] at h
    exact out_ne_field (K := 3328#u64) out hct (sq.tcbs _ hct) (by simp) (congrArg UScalar.val h.symm)
  · exact out_ne_node out sq.cur (sq.nodes _ sq.cur) (by simp) (congrArg UScalar.val h.symm)

end

/-- **`finish` keeps a fresh endpoint when it resumes the current thread with nothing due** (module docstring). -/
theorem FreshEp.finish {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {H2 : Heap}
    {OS2 Vc2 Uq Ub2 Pt Pp Tb Hr Te Kt Ac2 : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
    {K : capability.Cap → Prop} {Ty : S → Prop} {s3 s' : S} {a a' : A} {c x e : U64} {zc : Nat}
    (D3 : S1aChainD st ar H2 Cs OS2 Vc2 Uq Ub2 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac2 K Ty s3)
    (hRV3 : RunVcpuInv st H2.tcbs s3)
    (F : SwOK st H2.tcbs Cs H2.omega (fun _ => True) (fun _ => True) s3 c zc)
    (hact : L.actionW s3 = sched.ACTION_RESUME_CURRENT)
    (htm : L.mem s3 (L.nodeAt s3 (L.cpu s3) layout.node.TIMER_MIN) = 0#u64)
    (hrh : L.mem s3 (L.nodeAt s3 (L.cpu s3) layout.node.RELEASE_HEAD) = 0#u64)
    (hy : L.mem s3 (yieldA (L.curW s3)) = 0#u64) (hst : L.mem s3 (stA (L.curW s3)) = sched.TS_RUNNING)
    (fresh : FreshEp st x e s3) (hx : x ∈ OS2)
    (out : ∀ b, Aligned b → InObj e .ep b → OutsideObjs st H2.tcbs Cs s3 b ∧ b ∉ H2.omega)
    (run : syscall.finish st ar s3 a = ok (s', a')) : FreshEp st x e s' := by
  have keep : OSKeep st OS2 s3 s' := by
    have k := syscall.finish.osKeep hA a D3 hRV3
    rw [run, WP.spec_ok] at k
    exact k.1
  have w := syscall.finish.resumeW hA F hact htm hrh hy hst run
  refine ⟨(keep.capA hx).trans fresh.1, fun b al inside => ?_⟩
  refine (w.mem_eq al ?_).trans (fresh.2 b al inside)
  rintro (⟨o, ho, h⟩ | h)
  · exact out_ne_node (out b al inside).1 F.cpu F.np ho.lt.1 (congrArg UScalar.val h.symm)
  · exact (out b al inside).2 (F.q.2.1 b al h)

end Fl4ProofsA64.P1.W7.R.ST
