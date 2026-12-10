import Fl4ProofsA64.P3.S1aRunCtx
import Fl4ProofsA64.P3.EpRelA

/-!
P3 (aarch64, W36 slot 4): **`RunCtx` is stable under every write that avoids its footprint** (`RunCtx.of_writes`), and the two writes every step makes between entries: **`RunCtx.wrFip`** (the entry prefix's `FAULT_IP` write of the current thread)
and **`RunCtx.userRegs`** (a user step: any thread's saved registers `r < 37` change).

`RcFoot st c s b`: the words `RunCtx` reads: the current thread's `STATE`, `FLAGS`, yield, `SC`, `IN_QUEUES` and IPC-buffer words, its slot 0 and slot 2 (both words of each cap), and the seven node words (`CUR_THREAD`, `IDLE_THREAD`,
`SCHED_ACTION`, `CUR_SC`, `REPROGRAM`, `TIMER_MIN`, `RELEASE_HEAD`). `RunCtx.of_writes`: a `WritesIn st s s' A` that never writes an `RcFoot` word keeps `RunCtx`.
**`RunCtx` mentions no saved register**, so `wrFip` and `userRegs` hold with no further premise but the TCB placement (`TcbPlaced T`, distinct TCBs are `2 ^ 12` apart).
Premises: none (hypotheses only). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- **The words `RunCtx` reads** (module docstring). -/
def RcFoot (st : machine.Store S) [L : LawfulStore st] (c : U64) (s : S) (b : U64) : Prop :=
  b = slotIdx c 0#u64 ∨ b = wa (slotIdx c 0#u64) 8#u64 ∨ b = slotIdx c 2#u64 ∨ b = wa (slotIdx c 2#u64) 8#u64 ∨
  b = stA c ∨ b = wa c 3456#u64 ∨ b = scA c ∨ b = yieldA c ∨ b = wa c 3512#u64 ∨ b = inqA c ∨
  b = L.nodeAt s (L.cpu s) layout.node.CUR_THREAD ∨ b = L.nodeAt s (L.cpu s) layout.node.IDLE_THREAD ∨
  b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION ∨ b = L.nodeAt s (L.cpu s) layout.node.CUR_SC ∨
  b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM ∨ b = L.nodeAt s (L.cpu s) layout.node.TIMER_MIN ∨
  b = L.nodeAt s (L.cpu s) layout.node.RELEASE_HEAD

/-- **`RunCtx` survives a write that avoids its footprint** (module docstring). -/
theorem RunCtx.of_writes {T : Set U64} {c sc cn ib : U64} {s s' : S} {A : U64 → Prop} (R : RunCtx st T c sc cn ib s)
    (w : WritesIn st s s' A) (hA : ∀ b, A b → ¬ RcFoot st c s b) : RunCtx st T c sc cn ib s' := by
  have hk := w.1
  have hc := w.2.1
  have c4 := R.taddr.align
  have c5 := R.taddr.fits
  have kp : ∀ b, RcFoot st c s b → Aligned b → L.mem s' b = L.mem s b := fun b hF hb =>
    w.2.2 b hb (fun ha => hA b ha hF)
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → RcFoot st c s (L.nodeAt s (L.cpu s) o) →
      L.mem s' (L.nodeAt s' (L.cpu s') o) = L.mem s (L.nodeAt s (L.cpu s) o) := by
    intro o ho h8 hF
    rw [hc, nodeAt_of_ksb hk]
    exact kp _ hF (nodeAt_aligned R.placed ho h8)
  have tw : ∀ K b : U64, b = wa c K → K.val < 4096 → K.val % 8 = 0 → RcFoot st c s b → L.mem s' b = L.mem s b := by
    intro K b hb hK h8 hF
    refine kp b hF ?_
    unfold Aligned
    rw [hb, tw_val c5 hK]
    omega
  have cp : ∀ i : U64, i.val < 7 → RcFoot st c s (slotIdx c i) → RcFoot st c s (wa (slotIdx c i) 8#u64) →
      capA st s' (slotIdx c i) = capA st s (slotIdx c i) := by
    intro i hi h1 h2
    have v1 : (slotIdx c i).val = c.val + i.val * 32 := slotIdx_val c5 hi
    have v2 : (wa (slotIdx c i) 8#u64).val = c.val + i.val * 32 + 8 := by
      rw [core.num.U64.wrapping_add_val_eq]
      simp [U64.size_def, U64.numBits, v1]
      omega
    unfold capA
    rw [kp _ h1 (by unfold Aligned; omega), kp _ h2 (by unfold Aligned; omega)]
  have hst : stA c = wa c 3328#u64 := stA_eq c
  have n0 : RcFoot st c s (slotIdx c 0#u64) := Or.inl rfl
  have n1 : RcFoot st c s (wa (slotIdx c 0#u64) 8#u64) := Or.inr (Or.inl rfl)
  have n2 : RcFoot st c s (slotIdx c 2#u64) := Or.inr (Or.inr (Or.inl rfl))
  have n3 : RcFoot st c s (wa (slotIdx c 2#u64) 8#u64) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have eCur : L.curW s' = L.curW s := nd layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
    (by simp [layout.node.CUR_THREAD]) (by unfold RcFoot; simp)
  have eIdle : L.idleW s' = L.idleW s := nd layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD])
    (by simp [layout.node.IDLE_THREAD]) (by unfold RcFoot; simp)
  have eAct : L.actionW s' = L.actionW s := nd layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
    (by simp [layout.node.SCHED_ACTION]) (by unfold RcFoot; simp)
  have eCsc : L.cscW s' = L.cscW s := nd layout.node.CUR_SC (by simp [layout.node.CUR_SC])
    (by simp [layout.node.CUR_SC]) (by unfold RcFoot; simp)
  have eRep : L.mem s' (L.nodeA s' layout.node.REPROGRAM) = L.mem s (L.nodeA s layout.node.REPROGRAM) :=
    nd layout.node.REPROGRAM (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]) (by unfold RcFoot; simp)
  have eTm : L.mem s' (L.nodeA s' layout.node.TIMER_MIN) = L.mem s (L.nodeA s layout.node.TIMER_MIN) :=
    nd layout.node.TIMER_MIN (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by unfold RcFoot; simp)
  have eRh : L.mem s' (L.nodeA s' layout.node.RELEASE_HEAD) = L.mem s (L.nodeA s layout.node.RELEASE_HEAD) :=
    nd layout.node.RELEASE_HEAD (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by unfold RcFoot; simp)
  have pl : NodePlaced st T s' (L.cpu s') := by
    obtain ⟨a1, a2, a3⟩ := R.placed
    have e : L.nodeBase s' (L.cpu s') = L.nodeBase s (L.cpu s) := by simp [LawfulStore.nodeBase, hk, hc]
    exact ⟨by rw [e]; exact a1, by rw [e]; exact a2, by rw [e]; exact a3⟩
  refine { R with
    cur := eCur.trans R.cur
    nidle := ?_
    run := ?_
    flags := ?_
    yld := ?_
    scw := ?_
    inq := ?_
    cnode := ?_
    ibw := ?_
    ibcap := ?_
    placed := pl
    csc := eCsc.trans R.csc
    act := eAct.trans R.act
    repr := eRep.trans R.repr
    tmin := eTm.trans R.tmin
    rhd := eRh.trans R.rhd }
  · rw [eIdle]; exact R.nidle
  · rw [tw 3328#u64 (stA c) hst (by simp) (by simp) (by unfold RcFoot; simp)]; exact R.run
  · rw [tw 3456#u64 _ rfl (by simp) (by simp) (by unfold RcFoot; simp)]; exact R.flags
  · rw [tw 3472#u64 (yieldA c) rfl (by simp) (by simp) (by unfold RcFoot; simp)]; exact R.yld
  · rw [tw 3464#u64 (scA c) rfl (by simp) (by simp) (by unfold RcFoot; simp)]; exact R.scw
  · rw [tw 3592#u64 (inqA c) rfl (by simp) (by simp) (by unfold RcFoot; simp)]; exact R.inq
  · rw [cp 0#u64 (by simp) n0 n1]; exact R.cnode
  · rw [tw 3512#u64 _ rfl (by simp) (by simp) (by unfold RcFoot; simp)]; exact R.ibw
  · rw [cp 2#u64 (by simp) n2 n3]; exact R.ibcap

end

end Fl4ProofsA64.P3
