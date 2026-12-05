/-
P3 (AArch64): a register write of a tracked TCB keeps every merged view.

* **`tcbRegWrite_viewsA`**: writing register `r` of the TCB at `t` (and the abstract user context
  at the same register) keeps `TcbIpcViewsA` with the same reply stacks.

No named premise.
-/
import Fl4ProofsA64.P3.TcbRegsContA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Fl4Spec Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- **A register write keeps the merged views** (module docstring). -/
theorem tcbRegWrite_viewsA (hP : IPlacedA N Z.T E R Bf) (P : IpcSchedPlacementA Z.th N E R Bf)
    {s : S} {σ : State Unit} {stack : U64 → List U64}
    (V : TcbIpcViewsA st Z m κ N E R Bf stack s σ) {t : U64} (ht : t ∈ Z.T) {x : Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (r : Register) (v : U64) :
    TcbIpcViewsA st Z m κ N E R Bf stack (L.wr s (regA t (regIdxA r)) v)
      (Notif.updK σ (specPtr t) (.tcb (Notif.setReg x r v.bv))) := by
  have PE := hP.e
  obtain ⟨hE, hW, hStep⟩ := write_reg_rel PE s σ V.ep ht hk r v
  have O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  have hRel := O.stable _ _ _ _ V.rel hW hStep (NoBlockE.tcbK hk (Notif.setReg x r v.bv) rfl rfl)
  have hta := hP.n.tcb t ht
  have hal : Aligned (regA t (regIdxA r)) := (a_reg hta r).1
  have hrv : (regA t (regIdxA r)).val = t.val + 256 + 8 * (regIdxA r).val := regA_val hta (regIdxA_lt r)
  have hlt := regIdxA_lt r
  have hag : ∀ b, Aligned b → b.val ≠ (regA t (regIdxA r)).val →
      L.mem (L.wr s (regA t (regIdxA r)) v) b = L.mem s b :=
    fun b hb hne => agree_wr (L := L) (s := s) (v := v) hal b hb hne
  -- words of any tracked TCB other than the written register
  have far : ∀ y ∈ Z.T, ∀ K : Nat, K < 4096 → (y = t → 552 ≤ K) →
      y.val + K ≠ (regA t (regIdxA r)).val := by
    intro y hy K hK hself
    rw [hrv]
    by_cases e : y = t
    · have := hself e
      subst e
      omega
    · have hne : y.val ≠ t.val := fun h => e (UScalar.eq_of_val_eq h)
      have h1 := (hP.n.tcb y hy).align
      have h2 := hta.align
      omega
  have tst : ∀ y ∈ Z.T, L.mem (L.wr s (regA t (regIdxA r)) v) (stA y) = L.mem s (stA y) := fun y hy =>
    hag _ (foot_st hP.n hy).1 (by rw [val_st (hP.n.tcb y hy)]; exact far y hy _ (by omega) (fun _ => by omega))
  have tblk : ∀ y ∈ Z.T, L.mem (L.wr s (regA t (regIdxA r)) v) (tBlockA y) = L.mem s (tBlockA y) := fun y hy =>
    hag _ (foot_blk hP.n hy).1 (by rw [val_blk (hP.n.tcb y hy)]; exact far y hy _ (by omega) (fun _ => by omega))
  have tprio : ∀ y ∈ Z.T, L.mem (L.wr s (regA t (regIdxA r)) v) (prioA y) = L.mem s (prioA y) := fun y hy =>
    hag _ (foot_prio hP.n hy).1 (by rw [val_prio (hP.n.tcb y hy)]; exact far y hy _ (by omega) (fun _ => by omega))
  have tprev : ∀ y ∈ Z.T, L.mem (L.wr s (regA t (regIdxA r)) v) (prevA .Ep y) = L.mem s (prevA .Ep y) :=
    fun y hy => hag _ (foot_prev hP.n hy).1
      (by rw [val_prev (hP.n.tcb y hy)]; exact far y hy _ (by omega) (fun _ => by omega))
  have tnext : ∀ y ∈ Z.T, L.mem (L.wr s (regA t (regIdxA r)) v) (nextA .Ep y) = L.mem s (nextA .Ep y) :=
    fun y hy => hag _ (foot_next hP.n hy).1
      (by rw [val_next (hP.n.tcb y hy)]; exact far y hy _ (by omega) (fun _ => by omega))
  have tbadge : ∀ y ∈ Z.T, y ≠ t →
      L.mem (L.wr s (regA t (regIdxA r)) v) (badgeRegA y) = L.mem s (badgeRegA y) := by
    intro y hy hne
    refine hag _ (foot_breg hP.n hy).1 ?_
    rw [badgeRegA_eq, tw_val (hP.n.tcb y hy) (by simp)]
    exact far y hy _ (by simp) (fun e => absurd e hne)
  have nfar : ∀ n ∈ N, ∀ K : U64, K.val < 64 →
      (wa n K).val ≠ (regA t (regIdxA r)).val := by
    intro n hn K hK
    rw [nfield_val (hP.n.ntfn n hn) hK, hrv]
    have := hP.n.disj n hn t ht
    omega
  have RN : Notif.NtfnStateRel N Z.T (L.mem (L.wr s (regA t (regIdxA r)) v))
      (Notif.updK σ (specPtr t) (.tcb (Notif.setReg x r v.bv))) := by
    have old := V.ntfn.at_tcb ht hk
    refine V.ntfn.upd_tcb ht (Notif.setReg x r v.bv) (fun n hn => ?_)
      (fun y hy hne => ⟨tst y hy, tblk y hy, tbadge y hy hne, tprio y hy⟩)
      (fun y hy => ⟨tprev y hy, tnext y hy⟩) (Or.inr ⟨tst t ht, tblk t ht⟩) ?_
    · refine ⟨hag _ (foot_head hP.n hn).1 ?_, hag _ (foot_ts hP.n hn).1 ?_,
        hag _ (foot_badge hP.n hn).1 ?_, hag _ (foot_bound hP.n hn).1 ?_, hag _ (foot_sc hP.n hn).1 ?_⟩
      · rw [Notif.epHeadA_eq]; exact nfar n hn _ (by simp)
      · rw [Notif.epTSA_eq]; exact nfar n hn _ (by simp)
      · rw [Notif.nBadgeA_eq]; exact nfar n hn _ (by simp)
      · rw [Notif.nBoundA_eq]; exact nfar n hn _ (by simp)
      · rw [Notif.nScA_eq]; exact nfar n hn _ (by simp)
    · refine ⟨?_, fun n hn => ?_, ?_, ?_⟩
      · rw [tst t ht]; exact old.st
      · rw [tblk t ht]; exact old.blk n hn
      · show _ = (Notif.setReg x r v.bv).tcbArch.tcbContext.userRegs badge_register
        rw [setReg_regs, badgeRegA_eq_regA]
        by_cases e : r = badge_register
        · subst e
          rw [L.mem_wr_same hal, Function.update_self]
        · rw [hag _ (a_reg hta badge_register).1 (regA_ne hta (Ne.symm e)),
            Function.update_of_ne (Ne.symm e), ← badgeRegA_eq_regA]
          exact old.badge
      · rw [tprio t ht]; exact old.prio
  have tcbKeep : ∀ q y, σ.kheap q = some (.tcb y) →
      ∃ y', (Notif.updK σ (specPtr t) (.tcb (Notif.setReg x r v.bv))).kheap q = some (.tcb y') ∧
        y'.tcbMcpriority = y.tcbMcpriority ∧ y'.tcbYieldTo = y.tcbYieldTo ∧ y'.tcbFlags = y.tcbFlags := by
    intro q y hy
    by_cases e : q = specPtr t
    · subst e
      rw [hk] at hy
      cases hy
      exact ⟨Notif.setReg x r v.bv, by rw [Notif.updK_kheap, Function.update_self], rfl, rfl, rfl⟩
    · exact ⟨y, by rw [Notif.updK_kheap, Function.update_of_ne e]; exact hy, rfl, rfl, rfl⟩
  have other : ∀ q o, σ.kheap q = some o → (∀ y, o ≠ .tcb y) →
      (Notif.updK σ (specPtr t) (.tcb (Notif.setReg x r v.bv))).kheap q = some o := by
    intro q o ho hne
    have e : q ≠ specPtr t := by
      intro e
      rw [e, hk] at ho
      exact hne x (Option.some.inj ho).symm
    rw [Notif.updK_kheap, Function.update_of_ne e]
    exact ho
  have HS : ReplyStackRelA (L.mem (L.wr s (regA t (regIdxA r)) v)) R Z.C
      (Notif.updK σ (specPtr t) (.tcb (Notif.setReg x r v.bv))) (scNameA m) stack := by
    refine V.stk.frame (fun q hq => ?_) (fun c _ y n hy => ?_) (fun q _ y hy => ?_)
    · obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hq
      obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hq
      have := PE.rt q hq t ht
      exact ⟨hag _ na (by rw [nv, hrv]; omega), hag _ pa (by rw [pv, hrv]; omega)⟩
    · exact ⟨y, n, other _ _ hy (by intro _ e; cases e), rfl⟩
    · have e : specPtr q ≠ specPtr t := by
        intro e
        rw [e, Notif.updK_kheap, Function.update_self] at hy
        cases hy
      rw [Notif.updK_kheap, Function.update_of_ne e] at hy
      exact ⟨y, hy, rfl⟩
  have word : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3456#u64) →
      L.mem (L.wr s (regA t (regIdxA r)) v) (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    have hK4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> simp
    have hK8 : K.val % 8 = 0 := by rcases hK with rfl | rfl | rfl <;> simp
    have hK5 : 552 ≤ K.val := by rcases hK with rfl | rfl | rfl <;> simp
    refine hag _ (field_aligned (hP.n.tcb u hu) hK4 hK8) ?_
    rw [tw_val (hP.n.tcb u hu) hK4]
    exact far u hu _ hK4 (fun _ => hK5)
  obtain ⟨Q, RR, H⟩ := id V.rel
  obtain ⟨M, Y⟩ := yieldFrameA V.mcp V.yld
    (mem' := L.mem (L.wr s (regA t (regIdxA r)) v))
    (σ' := Notif.updK σ (specPtr t) (.tcb (Notif.setReg x r v.bv)))
    (fun u hu => ⟨word u hu 3440#u64 (Or.inl rfl), word u hu 3456#u64 (Or.inr (Or.inr rfl))⟩)
    (fun u hu => word u hu 3472#u64 (Or.inr (Or.inl rfl)))
    (fun u _ y hy => tcbKeep _ y hy) (fun c hc => by
      obtain ⟨y, n, hy, -⟩ := H.toSchedSRN.scr.sc c hc
      exact ⟨y, n, y, hy, other _ _ hy (by intro _ e; cases e), rfl⟩)
  exact ⟨hRel, RN, hE, HS, M, Y⟩

end
end
end Fl4ProofsA64.P3.Endp
