import Fl4ProofsA64.P1.S1aSchedYieldVal

/-!
P1 (aarch64, Wave 36 slot 5): **`handle_yield` on a round-robin current SC, with the values** (the entry-level piece of mainline step 8).

* **`syscall.handle_yield.rrV`**: `handle_yield` (the `charge_budget` of `S1aSchedYieldVal`, then `csc.set_consumed(total)`) from a state `x` whose current thread `ct` runs on the round-robin current SC `osc` (not the idle SC, `head ≠ tail`),
  is schedulable (runnable, `osc` active, not in the release queue, not queued), with `ACTION = RESUME_CURRENT`, `head.time ≤ now` and `min_budget ≤ head.amount + tail.amount`: it returns with the arch state unchanged, the same `ksb` and core,
  `ACTION = CHOOSE_NEW`, `REPROGRAM = 1`, the node's `CONSUMED = 0`, the SC's `consumed` word `old + c` (`c` = the node's `CONSUMED` before), the head amount `old_head + old_tail` and the tail amount `0`, `ct` at the tail of its ready queue
  (the queue invariant with the explicit `Q'`), the same current thread, `ct`'s `IN_QUEUES = old ||| Q_QUEUED`, and the write set `append`'s `QFoot`, the `ACTION` and `REPROGRAM` node words and the four words of `chg_vals`.
* **`outs_notQFoot` / `lowNode_notQFoot`**: a word outside the TCBs and the nodes (an SC word among `Ω`), and a node word of the current core below offset `120`, are no word of `append`'s footprint `QFoot`.
* **`chg_vals_sc`**: `chg_vals` at a round-robin SC's head, tail and `consumed` words; **`chgW_tcb` / `chgW_node` / `chgW_hdrs`**: a TCB word, a node word other than `CONSUMED`, and the SC header words the tail reads (`REFILL_MAX`, `REFILL_HEAD`, the head's `time`) are none of the words `charge_budget` writes;
  **`sched.is_schedulable.true_of`**, **`sporadic.ready.true_of`**: the `is_schedulable` / `ready` tests are `true` from the word values; **`qfoot_of_ksb`**: `QFoot` follows a state with the same `ksb` and core.

Premises: the queue, bound-thread and `SgOK` invariants and `Ω` outside the objects at `x`; word values. No [S]. Not covered: the `postpone` branch, a timeout fault, `head = tail`, a non-round-robin SC. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64}

theorem outs_notQFoot {y : S} {W : List U64} {c t w : U64} {P : Nat → Prop} (hT : TcbPlaced T)
    (hW : ∀ z ∈ W, z ∈ T) (hw : OutsideObjs st T Cs y w) (hc : c ∈ Cs) (hN : NodePlaced st T y c)
    (hcur : L.cpu y ∈ Cs) (hNc : NodePlaced st T y (L.cpu y)) (ht : t ∈ T) : ¬ L.QFoot y W c P t w := by
  rintro (⟨z, hz, e | e⟩ | ⟨o, -, ho, -, e⟩ | e | ⟨o, -, ho, -, e⟩)
  · have h1 := hw.2.1 z (hW z hz)
    have h2 := nextA_inside (hT z (hW z hz)) tcbqueue.Link.Sched
    rw [← e] at h2; omega
  · have h1 := hw.2.1 z (hW z hz)
    have h2 := prevA_inside (hT z (hW z hz)) tcbqueue.Link.Sched
    rw [← e] at h2; omega
  · exact out_ne_node hw hc hN ho (congrArg UScalar.val e).symm
  · exact out_ne_field hw ht (hT t ht) (K := 3592#u64) (by simp) (by rw [e, inqA_eq])
  · exact out_ne_node hw hcur hNc ho (congrArg UScalar.val e).symm

theorem lowNode_notQFoot {y : S} {W : List U64} {c t : U64} {o : U64} (hT : TcbPlaced T) (hW : ∀ z ∈ W, z ∈ T)
    (hc : c ∈ Cs) (hN : NodePlaced st T y c) (hNc : NodePlaced st T y (L.cpu y)) (ht : t ∈ T)
    (ho : o.val < 120) : ¬ L.QFoot y W c (136 ≤ ·) t (L.nodeAt y (L.cpu y) o) := by
  rintro (⟨z, hz, e | e⟩ | ⟨o', hP, ho', -, e⟩ | e | ⟨o', hP, ho', -, e⟩)
  · exact nodeAt_ne_nextA hNc (show o.val < 4288 by omega) (hW z hz) (hT z (hW z hz)) _ e
  · exact nodeAt_ne_prevA hNc (show o.val < 4288 by omega) (hW z hz) (hT z (hW z hz)) _ e
  · by_cases hcc : c = L.cpu y
    · subst hcc; exact nodeAt_ne hNc (show o.val < 4288 by omega) ho' (by have : 136 ≤ o'.val := hP; omega) e
    · exact nodeAt_ne_cpu hNc hN (show o.val < 4288 by omega) ho' (Ne.symm hcc) e
  · exact node_ne_field hNc (show o.val < 4288 by omega) ht (hT t ht) (K := 3592#u64) (by simp) (by rw [inqA_eq] at e; exact e)
  · exact nodeAt_ne hNc (show o.val < 4288 by omega) ho' (by rcases hP with h | h <;> omega) e

/-- `chg_vals` at the addresses of a round-robin SC's head, tail and `consumed` words. -/
theorem chg_vals_sc (s : S) {sc : obj.Sc} {sb : Nat} {hi ti used : U64} (hW : RefillsWF st s sc sb)
    (hhi : L.rhead s sc = hi) (hti : L.rtail s sc = ti) (hdist : hi ≠ ti)
    (hcons : Aligned (L.nodeA s layout.node.CONSUMED)) (hconsO : Outside (L.nodeA s layout.node.CONSUMED) sc sb) :
    WritesIn st s (chgState st s (rtA sc hi) (raA sc hi) (rtA sc ti) (raA sc ti)
        (core.num.U64.wrapping_add sc layout.sc.CONSUMED) (L.nodeA s layout.node.CONSUMED) used)
      (fun b => b = L.nodeA s layout.node.CONSUMED ∨ b = core.num.U64.wrapping_add sc layout.sc.CONSUMED ∨
        b = raA sc hi ∨ b = raA sc ti) ∧
    L.mem (chgState st s (rtA sc hi) (raA sc hi) (rtA sc ti) (raA sc ti)
        (core.num.U64.wrapping_add sc layout.sc.CONSUMED) (L.nodeA s layout.node.CONSUMED) used)
      (L.nodeA s layout.node.CONSUMED) = 0#u64 ∧
    L.mem (chgState st s (rtA sc hi) (raA sc hi) (rtA sc ti) (raA sc ti)
        (core.num.U64.wrapping_add sc layout.sc.CONSUMED) (L.nodeA s layout.node.CONSUMED) used)
      (raA sc hi) = core.num.U64.wrapping_add (L.mem s (raA sc hi)) (L.mem s (raA sc ti)) ∧
    L.mem (chgState st s (rtA sc hi) (raA sc hi) (rtA sc ti) (raA sc ti)
        (core.num.U64.wrapping_add sc layout.sc.CONSUMED) (L.nodeA s layout.node.CONSUMED) used)
      (raA sc ti) = 0#u64 := by
  have hm0 := hW.min_le; simp at hm0
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  have htl := hW.tail_lt
  rw [hhi] at hhl
  rw [hti] at htl
  have hne : hi.val ≠ ti.val := fun h => hdist (UScalar.eq_of_val_eq h)
  have nv : ∀ {x y : U64}, x.val ≠ y.val → x ≠ y := fun h e => h (congrArg UScalar.val e)
  have cwv : (core.num.U64.wrapping_add sc layout.sc.CONSUMED).val = sc.val + 8 := by
    simp [layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have a1 : Aligned (rtA sc hi) := by addr
  have a2 : Aligned (raA sc hi) := by addr
  have a3 : Aligned (rtA sc ti) := by addr
  have a4 : Aligned (raA sc ti) := by addr
  have acw : Aligned (core.num.U64.wrapping_add sc layout.sc.CONSUMED) := by unfold Aligned; rw [cwv]; omega
  have := chg_vals (st := st) s a1 a2 a3 a4 acw hcons (used := used) (nv (by addr)) (nv (by addr)) (nv (by addr)) (nv (by addr))
    (nv (by rw [cwv]; addr)) (nv (by rw [cwv]; addr)) (nv (by rw [cwv]; addr)) (nv (by rw [cwv]; addr))
    (nv (by unfold Outside at hconsO; addr)) (nv (by unfold Outside at hconsO; addr))
    (nv (by unfold Outside at hconsO; rw [cwv]; omega))
  exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2⟩

/-- The words `chg_vals_sc` writes: the node's `CONSUMED`, the SC's `consumed`, the head and tail amounts. -/
def YChgW (st : machine.Store S) [L : LawfulStore st] (x : S) (sc : obj.Sc) (hi ti : U64) (b : U64) : Prop :=
  b = L.nodeA x layout.node.CONSUMED ∨ b = core.num.U64.wrapping_add sc layout.sc.CONSUMED ∨
    b = raA sc hi ∨ b = raA sc ti

/-- A TCB word is none of the written words (the SC words are among `Ω`). -/
theorem chgW_tcb {x : S} {Ω Cs : Set U64} {sc : obj.Sc} {hi ti y K : U64} (hT : TcbPlaced T)
    (hN : NodePlaced st T x (L.cpu x)) (homega : ∀ a ∈ Ω, OutsideObjs st T Cs x a) (hy : y ∈ T) (hK : K.val < 4096)
    (hcw : core.num.U64.wrapping_add sc layout.sc.CONSUMED ∈ Ω) (ha : raA sc hi ∈ Ω) (hb : raA sc ti ∈ Ω) :
    ¬ YChgW st x sc hi ti (core.num.U64.wrapping_add y K) := by
  rintro (e | e | e | e)
  · exact node_ne_field hN (by simp [layout.node.CONSUMED]) hy (hT y hy) hK e.symm
  · exact out_ne_field (homega _ hcw) hy (hT y hy) hK (congrArg UScalar.val e)
  · exact out_ne_field (homega _ ha) hy (hT y hy) hK (congrArg UScalar.val e)
  · exact out_ne_field (homega _ hb) hy (hT y hy) hK (congrArg UScalar.val e)

/-- A node word other than `CONSUMED` is none of the written words. -/
theorem chgW_node {x : S} {Ω Cs : Set U64} {sc : obj.Sc} {hi ti o : U64} (hN : NodePlaced st T x (L.cpu x))
    (hc : L.cpu x ∈ Cs) (homega : ∀ a ∈ Ω, OutsideObjs st T Cs x a) (ho : o.val < 4288) (hne : o.val ≠ 40)
    (hcw : core.num.U64.wrapping_add sc layout.sc.CONSUMED ∈ Ω) (ha : raA sc hi ∈ Ω) (hb : raA sc ti ∈ Ω) :
    ¬ YChgW st x sc hi ti (L.nodeAt x (L.cpu x) o) := by
  rintro (e | e | e | e)
  · exact nodeAt_ne hN ho (show layout.node.CONSUMED.val < 4288 by simp [layout.node.CONSUMED])
      (by simp [layout.node.CONSUMED]; omega) e
  · exact out_ne_node (homega _ hcw) hc hN ho (congrArg UScalar.val e)
  · exact out_ne_node (homega _ ha) hc hN ho (congrArg UScalar.val e)
  · exact out_ne_node (homega _ hb) hc hN ho (congrArg UScalar.val e)

/-- `is_schedulable` is `true` for a runnable thread with an active SC outside the release queue. -/
theorem sched.is_schedulable.true_of (y : S) (t : obj.Tcb) (hr : Runnable (L.mem y (stA t)))
    (hsc : L.mem y (scA t) ≠ 0#u64) (hmax : L.rmax y (L.mem y (scA t)) ≠ 0#u64)
    (hrel : (L.mem y (inqA t) &&& sched.Q_RELEASE) = 0#u64) : sched.is_schedulable st y t = ok true := by
  unfold sched.is_schedulable
  obtain ⟨b, eb, hb⟩ := spec_ex_rr (sched.is_runnable.spec (L := L) y t)
  have hb' : b = true := by rw [hb]; exact decide_eq_true hr
  rw [eb, bind_ok, hb']
  simp only [↓reduceIte]
  obtain ⟨i, ei, hi⟩ := spec_ex_rr (obj.Tcb.sc.spec (L := L) y t)
  rw [ei, bind_ok]
  obtain ⟨b1, e1, h1⟩ := spec_ex_rr (obj.Sc.is_null.spec i)
  rw [e1, bind_ok]
  have h1' : b1 = false := by rw [h1]; simpa [hi] using hsc
  rw [h1']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b2, e2, h2⟩ := spec_ex_rr (sporadic.sc_active.true' (L := L) y i)
  rw [e2, bind_ok, h2 (by rw [hi]; exact hmax)]
  simp only [↓reduceIte]
  obtain ⟨b3, e3, h3⟩ := spec_ex_rr (sched.in_release_queue.spec (L := L) y t)
  rw [e3, bind_ok]
  have : b3 = false := by rw [h3]; simp [hrel]
  rw [this]; rfl

theorem qfoot_of_ksb {s s' : S} (hk : L.ksb s' = L.ksb s) (hc : L.cpu s' = L.cpu s) {W : List U64} {c t b : U64}
    {P : Nat → Prop} (h : L.QFoot s' W c P t b) : L.QFoot s W c P t b := by
  rcases h with h | ⟨o, hP, ho, h8, e⟩ | h | ⟨o, hP, ho, h8, e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨o, hP, ho, h8, by rw [e, nodeAt_of_ksb hk]⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨o, hP, ho, h8, by rw [e, hc, nodeAt_of_ksb hk]⟩))

/-- The SC words the tail reads (`REFILL_MAX`, `REFILL_HEAD`, the head's `time`) are none of the written words. -/
theorem chgW_hdrs {x : S} {sc : obj.Sc} {sb : Nat} {hi ti : U64} (hW : RefillsWF st x sc sb)
    (hhi : L.rhead x sc = hi) (hti : L.rtail x sc = ti) (hdist : hi ≠ ti)
    (hconsO : Outside (L.nodeA x layout.node.CONSUMED) sc sb) :
    ¬ YChgW st x sc hi ti (maxA sc) ∧ ¬ YChgW st x sc hi ti (headA sc) ∧ ¬ YChgW st x sc hi ti (rtA sc hi) ∧
      ¬ YChgW st x sc hi ti (tailA sc) ∧ ¬ YChgW st x sc hi ti (periodA sc) := by
  have hm0 := hW.min_le; simp at hm0
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  have htl := hW.tail_lt
  rw [hhi] at hhl
  rw [hti] at htl
  have hne : hi.val ≠ ti.val := fun h => hdist (UScalar.eq_of_val_eq h)
  unfold Outside at hconsO
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rintro (e | e | e | e)
  all_goals
    have hv := congrArg UScalar.val e
    simp [maxA, headA, tailA, periodA, rtA, raA, layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq,
      core.num.U64.wrapping_mul_val_eq, U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] at hv <;> omega

theorem sporadic.ready.true_of (y : S) (sc : obj.Sc)
    (h : (L.mem y (rtA sc (L.rhead y sc))).val ≤ (L.curTime y).val) : sporadic.ready st y sc = ok true := by
  obtain ⟨b, eb, hb⟩ := spec_ex_rr (sporadic.ready.spec (L := L) y sc)
  rw [eb]
  have : b = true := by rw [hb]; exact decide_eq_true h
  rw [this]

end

section hy
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Cs Ω Sg Ac : Set U64} {H : Heap} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 8000000 in
theorem syscall.handle_yield.rrV (hA : P0.ArchTotal ar) (x : S) (a : A) {Q : U64 → U64 → List U64} {R : U64 → List U64}
    {zo : Nat} {osc hi ti c m : U64} (h : SchedQueuesInv st T Cs Ω H x Q R) (hB : BoundInv st T Ac x)
    (hS : SgOK st Ω Sg x) (homega : ∀ y ∈ Ω, OutsideObjs st T Cs x y)
    (hosc : L.mem x (L.nodeA x layout.node.CUR_SC) = osc) (hq : SCq st x Ω osc zo) (hact : L.rmax x osc ≠ 0#u64)
    (hidle : L.mem x (L.nodeA x layout.node.IDLE_SC) ≠ osc) (hrr : L.rperiod x osc = 0#u64)
    (hhi : L.rhead x osc = hi) (hti : L.rtail x osc = ti) (hdist : hi ≠ ti)
    (hc : L.mem x (L.nodeA x layout.node.CONSUMED) = c)
    (hsc : L.mem x (scA (L.curW x)) = osc) (hosc0 : osc ≠ 0#u64)
    (hrel : (L.mem x (inqA (L.curW x)) &&& sched.Q_RELEASE) = 0#u64)
    (hnq : (L.mem x (inqA (L.curW x)) &&& sched.Q_QUEUED) = 0#u64)
    (hrun : Runnable (L.mem x (stA (L.curW x)))) (hact0 : L.actionW x = 0#u64)
    (hmin : sporadic.min_budget ar a = ok m)
    (hge : m.val ≤ (core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti))).val)
    (hba : osc ∈ Ac) (hready : (L.mem x (rtA osc hi)).val ≤ (L.curTime x).val) :
    syscall.handle_yield st ar x a ⦃ s' a' => a' = a ∧ L.ksb s' = L.ksb x ∧ L.cpu s' = L.cpu x ∧
      L.actionW s' = 1#u64 ∧ L.mem s' (L.nodeA s' layout.node.REPROGRAM) = 1#u64 ∧
      L.mem s' (L.nodeA x layout.node.CONSUMED) = 0#u64 ∧
      L.mem s' (core.num.U64.wrapping_add osc layout.sc.CONSUMED) =
        core.num.U64.wrapping_add (L.mem x (core.num.U64.wrapping_add osc layout.sc.CONSUMED)) c ∧
      L.mem s' (raA osc hi) = core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti)) ∧
      L.mem s' (raA osc ti) = 0#u64 ∧
      SchedQueuesInv st T Cs Ω H s' (Function.update Q (L.mem x (affA (L.curW x)))
        (Function.update (Q (L.mem x (affA (L.curW x)))) (L.mem x (prioA (L.curW x)))
          (Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))) ++ [L.curW x]))) R ∧
      L.curW s' = L.curW x ∧ L.mem s' (inqA (L.curW x)) = (L.mem x (inqA (L.curW x)) ||| sched.Q_QUEUED) ∧
      WritesIn st x s' (fun b => L.QFoot x (L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))))
        (L.mem x (affA (L.curW x))) (136 ≤ ·) (L.curW x) b ∨ b = L.nodeA x layout.node.SCHED_ACTION ∨
        b = L.nodeA x layout.node.REPROGRAM ∨ YChgW st x osc hi ti b) ⦄ := by
  have hW := hq.1 hact
  have hqS := hq.2.1
  have hN := h.nodes _ h.cur
  have hT := h.tcbs
  have hct : L.curW x ∈ T := h.curT
  have cnv : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  have aCN : Aligned (L.nodeA x layout.node.CONSUMED) := nodeAt_aligned hN (by rw [cnv]; omega) (by rw [cnv])
  have oCN : Outside (L.nodeA x layout.node.CONSUMED) osc zo :=
    node_out_place hqS homega h.cur hN (by rw [cnv]; omega) (by rw [cnv])
  have cwΩ : core.num.U64.wrapping_add osc layout.sc.CONSUMED ∈ Ω := hqS _ hq.2.2.1.2 hq.2.2.1.1
  obtain ⟨-, -, -, -, -, hin⟩ := hW.inside
  have raΩ : ∀ i : U64, i.val < (L.rmax x osc).val → raA osc i ∈ Ω := by
    intro i hi'
    obtain ⟨-, e2, e3⟩ := hin i hi'
    obtain ⟨h8o, -, -⟩ := hW.bounds
    exact hqS _ (by unfold Aligned; rw [e2]; omega) ⟨by omega, by omega⟩
  have hiΩ : raA osc hi ∈ Ω := raΩ hi (hhi ▸ hW.head_lt)
  have tiΩ : raA osc ti ∈ Ω := raΩ ti (hti ▸ hW.tail_lt)
  obtain ⟨cv1, cv2, cv3, cv4⟩ := chg_vals_sc x hW hhi hti hdist aCN oCN (used := L.mem x (raA osc hi))
  have hwF : WritesIn st x (chgState st x (rtA osc hi) (raA osc hi) (rtA osc ti) (raA osc ti)
      (core.num.U64.wrapping_add osc layout.sc.CONSUMED) (L.nodeA x layout.node.CONSUMED) (L.mem x (raA osc hi)))
      (L.Free x Ω Cs) := cv1.mono' fun b _ hb => by
    rcases hb with e | e | e | e
    · exact Or.inr ⟨_, h.cur, layout.node.CONSUMED, by simp [cnv, LowFree], e⟩
    · exact Or.inl (e ▸ cwΩ)
    · exact Or.inl (e ▸ hiΩ)
    · exact Or.inl (e ▸ tiΩ)
  set x1 := chgState st x (rtA osc hi) (raA osc hi) (rtA osc ti) (raA osc ti)
      (core.num.U64.wrapping_add osc layout.sc.CONSUMED) (L.nodeA x layout.node.CONSUMED) (L.mem x (raA osc hi))
    with hx1
  have n1 : ∀ o, L.nodeAt x1 (L.cpu x1) o = L.nodeAt x (L.cpu x) o := fun o => by rw [cv1.2.1, nodeAt_of_ksb cv1.1]
  have kp : ∀ b, Aligned b → ¬ YChgW st x osc hi ti b → L.mem x1 b = L.mem x b := fun b hb hn => cv1.mem_eq hb hn
  have hm0 := hW.min_le; simp at hm0
  obtain ⟨h8, hm, hfit⟩ := hW.bounds
  have hhl := hW.head_lt
  rw [hhi] at hhl
  have hnd := chgW_hdrs hW hhi hti hdist oCN
  have ecur : L.curW x1 = L.curW x := by
    unfold LawfulStore.curW; rw [n1]
    exact kp _ (nodeAt_aligned hN (by rw [curth0]; omega) (by rw [curth0]))
      (chgW_node hN h.cur homega (by rw [curth0]; omega) (by rw [curth0]; omega) cwΩ hiΩ tiΩ)
  have eact : L.actionW x1 = L.actionW x := by
    unfold LawfulStore.actionW; rw [n1]
    exact kp _ (nodeAt_aligned hN (by rw [act_val]; omega) (by rw [act_val]))
      (chgW_node hN h.cur homega (by rw [act_val]; omega) (by rw [act_val]; omega) cwΩ hiΩ tiΩ)
  have csv : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]
  have ecsc : L.cscW x1 = osc := by
    unfold LawfulStore.cscW LawfulStore.nodeA; rw [n1]
    rw [kp _ (nodeAt_aligned hN (by rw [csv]; omega) (by rw [csv]))
      (chgW_node hN h.cur homega (by rw [csv]; omega) (by rw [csv]; omega) cwΩ hiΩ tiΩ)]
    exact hosc
  have ctn : layout.node.CUR_TIME.val < 4288 ∧ layout.node.CUR_TIME.val % 8 = 0 ∧ layout.node.CUR_TIME.val ≠ 40 := by
    simp [layout.node.CUR_TIME]
  have ectime : L.curTime x1 = L.curTime x := by
    unfold LawfulStore.curTime LawfulStore.nodeA; rw [n1]
    exact kp _ (nodeAt_aligned hN ctn.1 ctn.2.1) (chgW_node hN h.cur homega ctn.1 ctn.2.2 cwΩ hiΩ tiΩ)
  have tc : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem x1 (core.num.U64.wrapping_add (L.curW x) K) = L.mem x (core.num.U64.wrapping_add (L.curW x) K) :=
    fun K hK hK8 => kp _ (field_aligned (hT _ hct) hK hK8) (chgW_tcb hT hN homega hct hK cwΩ hiΩ tiΩ)
  have est : L.mem x1 (stA (L.curW x)) = L.mem x (stA (L.curW x)) := by rw [stA_eq]; exact tc _ (by simp) (by simp)
  have esc2 : L.mem x1 (scA (L.curW x)) = L.mem x (scA (L.curW x)) := by rw [scA_eq]; exact tc _ (by simp) (by simp)
  have einq2 : L.mem x1 (inqA (L.curW x)) = L.mem x (inqA (L.curW x)) := by rw [inqA_eq]; exact tc _ (by simp) (by simp)
  have eaff : L.mem x1 (affA (L.curW x)) = L.mem x (affA (L.curW x)) := tc _ (by simp [affA]) (by simp [affA])
  have eprio : L.mem x1 (prioA (L.curW x)) = L.mem x (prioA (L.curW x)) := tc _ (by simp [prioA]) (by simp [prioA])
  have emax : L.rmax x1 osc = L.rmax x osc := kp _ (by addr) hnd.1
  have ehead : L.rhead x1 osc = hi := (kp _ (by addr) hnd.2.1).trans hhi
  have etime : L.mem x1 (rtA osc hi) = L.mem x (rtA osc hi) := kp _ (by addr) hnd.2.2.1
  have h1 := inv_of_free h hwF
  have hB1 := hB.free h hwF
  have hS1 : SgOK st Ω Sg x1 :=
    ⟨hS.sub, fun b hb => by rw [cv1.1]; exact hS.ks b hb, fun o ho h8 => by rw [cv1.1]; exact hS.ksΩ o ho h8⟩
  have tail := chargeTail.rr_append hA x1 a h1 hB1 hS1
    (sched.is_schedulable.true_of x1 _ (by rw [ecur, est]; exact hrun) (by rw [ecur, esc2, hsc]; exact hosc0)
      (by rw [ecur, esc2, hsc, emax]; exact hact) (by rw [ecur, einq2]; exact hrel))
    (by rw [ecsc]; exact sporadic.ready.true_of x1 osc (by rw [ehead, etime, ectime]; exact hready))
    (by rw [ecsc]; exact sporadic.sufficient.of_amount x1 a osc hmin (by rw [ehead, cv3]; exact hge))
    (by rw [ecur, einq2]; exact hnq) (by rw [ecur, est]; exact hrun) (by rw [ecur, esc2, hsc]; exact hosc0)
    (by rw [ecur, esc2, hsc]; exact hba) (eact.trans hact0)
  unfold syscall.handle_yield
  step with sched.cur_sc.spec as ⟨csc, csc_post⟩
  have ecs : osc = csc := (csc_post.trans hosc).symm
  subst ecs
  step with obj.Sc.consumed.val as ⟨i, i_post⟩
  step with sched.consumed.val as ⟨i1, i1_post⟩
  step as ⟨total, total_post⟩
  step with sporadic.head.spec as ⟨hd, hd_post⟩
  have hused : hd.amount = L.mem x (raA osc hi) := by rw [hd_post, hhi]; rfl
  rw [hused]
  refine WP.spec_bind (sched.charge_budget.rr_pre x a _ false hW hosc hidle hrr hhi hti hdist aCN oCN tail) ?_
  rintro ⟨s1, a1⟩ hr
  obtain ⟨ha1, hk1, hc1, hact1, hrep1, hinv1, hcur1, hinq1, hw1⟩ := hr
  step with obj.Sc.set_consumed.spec as ⟨s2, s2_post⟩
  have k1 : L.ksb s1 = L.ksb x := hk1.trans cv1.1
  have c1 : L.cpu s1 = L.cpu x := hc1.trans cv1.2.1
  have n1' : ∀ o, L.nodeAt s1 (L.cpu s1) o = L.nodeAt x (L.cpu x) o := fun o => by rw [c1, nodeAt_of_ksb k1]
  have n21 : ∀ o, L.nodeAt s2 (L.cpu s2) o = L.nodeAt s1 (L.cpu s1) o := fun o => by
    rw [s2_post]; simp [LawfulStore.nodeAt, L.ksb_wr, L.cpu_wr]
  have acw : Aligned (core.num.U64.wrapping_add osc layout.sc.CONSUMED) := hq.2.2.1.2
  have mnc : ∀ b, Aligned b → core.num.U64.wrapping_add osc layout.sc.CONSUMED ≠ b → L.mem s2 b = L.mem s1 b :=
    fun b hb hne => by rw [s2_post]; exact L.mem_wr_ne acw hb (fun e => hne (UScalar.eq_of_val_eq e))
  have nodeNe : ∀ o : U64, o.val < 4288 → core.num.U64.wrapping_add osc layout.sc.CONSUMED ≠ L.nodeAt s1 (L.cpu s1) o :=
    fun o ho e => out_ne_node (homega _ cwΩ) h.cur hN ho (by rw [e, n1' o])
  have tcbNe : ∀ K : U64, K.val < 4096 →
      core.num.U64.wrapping_add osc layout.sc.CONSUMED ≠ core.num.U64.wrapping_add (L.curW x) K :=
    fun K hK e => out_ne_field (homega _ cwΩ) hct (hT _ hct) hK (by rw [e])
  have cwv : (core.num.U64.wrapping_add osc layout.sc.CONSUMED).val = osc.val + 8 := by
    simp [layout.sc.CONSUMED, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have dh : core.num.U64.wrapping_add osc layout.sc.CONSUMED ≠ raA osc hi := fun e => by
    have := congrArg UScalar.val e; rw [cwv] at this; revert this; addr
  have dt : core.num.U64.wrapping_add osc layout.sc.CONSUMED ≠ raA osc ti := fun e => by
    have := congrArg UScalar.val e; rw [cwv] at this
    have htl := hW.tail_lt; rw [hti] at htl; revert this; addr
  have ah : Aligned (raA osc hi) := by addr
  have at' : Aligned (raA osc ti) := by have htl := hW.tail_lt; rw [hti] at htl; addr
  -- the tail's footprint, at `x`
  try dsimp only at ha1
  try dsimp only at hk1
  try dsimp only at hc1
  try dsimp only at hact1
  try dsimp only at hrep1
  try dsimp only at hinv1
  try dsimp only at hcur1
  try dsimp only at hinq1
  try dsimp only at hw1
  rw [ecur, eaff, eprio] at hw1 hinv1
  rw [ecur] at hcur1 hinq1
  have hcx : L.mem x (affA (L.curW x)) ∈ Cs := h.aff _ hct
  have hpx := h.prio _ hct
  have hWl : ∀ z ∈ L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))), z ∈ T := by
    intro z hz; rcases List.mem_cons.1 hz with rfl | hz
    · exact hct
    · exact h.memT hcx hpx hz
  have tailB : ∀ w, w ∈ Ω → ¬ (L.QFoot x1 (L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))))
      (L.mem x (affA (L.curW x))) (136 ≤ ·) (L.curW x) w ∨ w = L.nodeA x1 layout.node.SCHED_ACTION ∨
      w = L.nodeA x1 layout.node.REPROGRAM) := by
    intro w hw
    have hO := homega _ hw
    rintro (hq' | e | e)
    · exact outs_notQFoot hT hWl (hO.ksb cv1.1) hcx (h1.nodes _ hcx) (by rw [cv1.2.1]; exact h.cur)
        (h1.nodes _ h1.cur) hct hq'
    · exact out_ne_node hO h.cur hN (o := layout.node.SCHED_ACTION) (by rw [act_val]; omega)
        (congrArg UScalar.val ((n1 _).symm.trans e.symm))
    · exact out_ne_node hO h.cur hN (o := layout.node.REPROGRAM) (by simp [layout.node.REPROGRAM])
        (congrArg UScalar.val ((n1 _).symm.trans e.symm))
  have nB1 : ¬ (L.QFoot x1 (L.curW x :: Q (L.mem x (affA (L.curW x))) (L.mem x (prioA (L.curW x))))
      (L.mem x (affA (L.curW x))) (136 ≤ ·) (L.curW x) (L.nodeA x layout.node.CONSUMED) ∨
      L.nodeA x layout.node.CONSUMED = L.nodeA x1 layout.node.SCHED_ACTION ∨
      L.nodeA x layout.node.CONSUMED = L.nodeA x1 layout.node.REPROGRAM) := by
    have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    rintro (hq' | e | e)
    · exact lowNode_notQFoot (y := x1) (o := layout.node.CONSUMED) hT hWl hcx (h1.nodes _ hcx)
        (h1.nodes _ h1.cur) hct (by rw [cnv]; omega) (by rw [n1]; exact hq')
    · exact nodeAt_ne hN (by rw [cnv]; omega) (by rw [act_val]; omega) (by rw [cnv, act_val]; omega) (e.trans (n1 _))
    · exact nodeAt_ne hN (by rw [cnv]; omega) (by rw [rpv]; omega) (by rw [cnv, rpv]; omega) (e.trans (n1 _))
  have v_nc1 : L.mem s1 (L.nodeA x layout.node.CONSUMED) = 0#u64 := by rw [hw1.mem_eq aCN nB1]; exact cv2
  have v_h1 : L.mem s1 (raA osc hi) = core.num.U64.wrapping_add (L.mem x (raA osc hi)) (L.mem x (raA osc ti)) :=
    (hw1.mem_eq ah (tailB _ hiΩ)).trans cv3
  have v_t1 : L.mem s1 (raA osc ti) = 0#u64 := (hw1.mem_eq at' (tailB _ tiΩ)).trans cv4
  have hwc : WritesIn st s1 s2 (· = core.num.U64.wrapping_add osc layout.sc.CONSUMED) := by
    rw [s2_post]; exact writesIn_wr acw
  have rpv : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have ea2 : L.actionW s2 = L.actionW s1 := by
    unfold LawfulStore.actionW; rw [n21]
    exact mnc _ (nodeAt_aligned (hinv1.nodes _ hinv1.cur) (by rw [act_val]; omega) (by rw [act_val]))
      (nodeNe _ (by rw [act_val]; omega))
  have ec2 : L.curW s2 = L.curW s1 := by
    unfold LawfulStore.curW; rw [n21]
    exact mnc _ (nodeAt_aligned (hinv1.nodes _ hinv1.cur) (by rw [curth0]; omega) (by rw [curth0]))
      (nodeNe _ (by rw [curth0]; omega))
  refine ⟨ha1, by rw [s2_post, L.ksb_wr]; exact k1, by rw [s2_post, L.cpu_wr]; exact c1, by rw [ea2]; exact hact1,
    ?_, ?_, ?_, ?_, ?_, ?_, by rw [ec2]; exact hcur1, ?_, ?_⟩
  · unfold LawfulStore.nodeA; rw [n21]
    rw [mnc _ (nodeAt_aligned (hinv1.nodes _ hinv1.cur) (by rw [rpv]; omega) (by rw [rpv]))
      (nodeNe _ (by rw [rpv]; omega))]
    exact hrep1
  · rw [mnc _ aCN (fun e => nodeNe layout.node.CONSUMED (by rw [cnv]; omega) (e.trans (n1' _).symm))]; exact v_nc1
  · rw [s2_post, L.mem_wr_same acw, total_post, i_post, i1_post, hc]
  · rw [mnc _ ah dh]; exact v_h1
  · rw [mnc _ at' dt]; exact v_t1
  · exact inv_of_free hinv1 (hwc.mono' fun b _ hb => Or.inl (hb ▸ cwΩ))
  · rw [mnc _ (by rw [inqA_eq]; exact field_aligned (hT _ hct) (by simp) (by simp))
      (by rw [inqA_eq]; exact tcbNe _ (by simp))]
    exact hinq1.trans (by rw [einq2])
  · exact (cv1.mono' fun b _ hb => Or.inr (Or.inr (Or.inr hb))).trans1
      ((hw1.mono' fun b _ hb => by
        rcases hb with q | e | e
        · exact Or.inl (qfoot_of_ksb cv1.1 cv1.2.1 q)
        · exact Or.inr (Or.inl (e.trans (n1 _)))
        · exact Or.inr (Or.inr (Or.inl (e.trans (n1 _))))).trans1
      (hwc.mono' fun b _ hb => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))

end hy

end Fl4ProofsA64.P1
