/-
P3 (line mmuAD witness): **the scheduler spec facts of `JAtZB` at `σw`** (P3/VmWitSpec), on the plan of
P3/JBootQ1Spec's last part.

No sorry; no premises. New module; no existing statement changed.
-/
import Fl4Proofs.P3.VmWitMem
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.JBootQ.VWit
open Fl4Proofs.P3.JBoot
open fl4_core Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.Sched Fl4Proofs.P3.Notif

noncomputable section

set_option maxHeartbeats 1000000

theorem rS_memw : rS ∈ C1 := Or.inr rfl

theorem σw_nsc : Sched.NSC ∅ C1 σw := fun _ hn => hn.elim

theorem root_releasedw : released σw rootScV := by
  have e : (refillHd rootScV).rTime = 0 := rfl
  refine ⟨?_, Sched.suff0_of idleSc_rvs.2.1⟩
  simp [refillReady', e, σw, σ1, fInitASt, initASt] <;> simp [BitVec.le_def]

theorem σw_inv : Sched.Inv σw where
  rq _ _ _ h := (List.not_mem_nil h).elim
  rel _ h := (List.not_mem_nil h).elim
  sorted := List.Pairwise.nil
  rd u x hk hc := by
    rcases kh_tcb_of hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · intro x' scp y n hx hs hy _ _
      rw [σw_kheap, kh_rT] at hx; cases hx; cases hs
      rw [σw_kheap, kh_rS] at hy; cases hy
      exact root_releasedw
    · intro x' scp y n hx hs _ _ _
      rw [σw_kheap, kh_gT] at hx; cases hx; cases hs
    · exfalso
      rcases hc with h | ⟨n, h⟩ | ⟨e, d, h, -⟩ | ⟨e, r, d, h⟩
      · exact absurd h (by decide)
      all_goals simp [idleTcbV] at h
  refills p y n hk _ hper := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact absurd rfl hper
    · exact absurd rfl hper
  back u x p hk hp := by
    rcases kh_tcb_of hk with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · cases hp; exact ⟨rootScV, 0, kh_rS, rfl⟩
    · cases hp
    · cases hp; exact ⟨idleScV, 0, kh_idleS, rfl⟩
  ntfnSc _ _ _ h _ := (kh_no_ntfn h).elim
  ne p y n hk _ := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [rootScV, idleScV]
  rr p y n hk _ _ := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact idleSc_rrok
    · exact idleSc_rrok

theorem rootW_notIpcBlk : NotIpcBlk rootTcbW.tcbState := by
  unfold NotIpcBlk
  refine ⟨fun q h => ?_, fun e d h => ?_, fun e r d h => ?_⟩ <;> simp [rootTcbW, rootTcbV] at h

theorem σw_curInv : Sched.CurInv σw where
  tcb := ⟨rootTcbW, kh_rT, rfl, rootW_notIpcBlk⟩
  sc := ⟨rootScV, 0, kh_rS⟩
  active _ x n hk := by
    have hk' : khW rS.bv = some (.schedContext x n) := hk
    rw [kh_rS] at hk'; cases hk'; exact idleSc_active
  notRel := List.not_mem_nil

theorem σw_own : Sched.CurOwnW Tw C1 σw := by
  refine Or.inl ⟨rT, rT_mem, rootTcbW, kh_rT, rfl, fun x n hk => ?_, fun h => absurd h (by decide)⟩
  have hk' : khW rS.bv = some (.schedContext x n) := hk
  rw [kh_rS] at hk'; cases hk'; rfl

theorem σw_off : Sched.OffOK σw := fun h => absurd h (by decide)

theorem σw_act : Sched.ActIdle σw := by
  unfold ActIdle ActSched IdleOK
  exact ⟨fun _ h => by simp [σw, σ1, fInitASt, initASt] at h, ⟨idleTcbV, kh_idleT, rfl, rfl, List.not_mem_nil⟩⟩

theorem σw_sv : Sched.SchedValid σw where
  epQ _ _ h := (kh_no_ep h).elim
  ntfnQ _ _ h := (kh_no_ntfn h).elim
  recvQ t x ep ro d hk hs := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hs
  sendQ t x ep pl hk hs := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hs
  ntfnW t x n hk hs := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hs
  recvReply t x ep r d hk hs := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hs
  onReply t x r hk hs := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hs
  replyTcb r x t h _ := by
    rcases kh_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | h'
    · cases e
    · cases e
    · cases e
    · cases e
    · cases e
    · rcases bootHeap_fInit.obj _ _ h' with h1 | h1 | e | e | e | e
      · subst h1; rw [bootHeap_fInit.tcb] at h'; cases h'
      · subst h1; rw [bootHeap_fInit.sc] at h'; cases h'
      all_goals cases e
  replies sc y k r hk hr := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [rootScV, idleScV, defaultSchedContext] at hr
  scTcb sc y k f hk hf := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · cases hf; exact ⟨rootTcbW, kh_rT⟩
    · cases hf; exact ⟨idleTcbV, kh_idleT⟩
  scNtfn sc y k n hk hf := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [rootScV, idleScV, defaultSchedContext] at hf
  scYieldFrom sc y k t hk hf := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [rootScV, idleScV, defaultSchedContext] at hf
  tcbYieldTo t x p hk hy := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hy
  tcbNtfn t x n hk hn := by
    rcases kh_tcb_of hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbW, rootTcbV, guestTcbV, idleTcbV] at hn
  ntfnTcb _ _ _ h _ := (kh_no_ntfn h).elim
  scSpor sc y k hk hs := by
    rcases kh_sc_of hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [rootScV, idleScV, defaultSchedContext] at hs

theorem σw_bsa : Sched.BlockedScActive σw := w_bsa

theorem σw_isorted : Sched.IpcSorted σw :=
  ⟨fun _ _ h => (kh_no_ep h).elim, fun _ _ h => (kh_no_ntfn h).elim⟩

theorem σw_slink : Sched.ScLinkHyp σw := σw_sv.toLink

theorem σw_curRun : CurRunM σw := by
  refine Or.inr (Or.inl fun x hx => ?_)
  have hx' : khW rT.bv = some (.tcb x) := hx
  rw [kh_rT] at hx'; cases hx'; rfl

theorem σw_obj : Sched.ObjCover ∅ Tw ∅ ∅ C1 σw where
  tcb o x h := by
    rcases kh_tcb_of h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨rT, rT_mem, rfl⟩
    · exact ⟨gT, gT_mem, rfl⟩
    · exact ⟨idT, idT_mem, idT_bv⟩
  ntfn _ _ h := (kh_no_ntfn h).elim
  ep _ _ h := (kh_no_ep h).elim
  reply r x h := by
    rcases kh_some h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | h'
    · cases e
    · cases e
    · cases e
    · cases e
    · cases e
    · rcases bootHeap_fInit.obj _ _ h' with h1 | h1 | e | e | e | e
      · subst h1; rw [bootHeap_fInit.tcb] at h'; cases h'
      · subst h1; rw [bootHeap_fInit.sc] at h'; cases h'
      all_goals cases e
  sc o y k h := by
    rcases kh_sc_of h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨rS, rS_memw, rfl⟩
    · exact ⟨idS, idS_mem, idS_bv⟩

end

end Fl4Proofs.P3.JBootQ.VWit
