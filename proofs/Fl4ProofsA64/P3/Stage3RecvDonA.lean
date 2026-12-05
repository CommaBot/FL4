/-
P3 (aarch64, A64-P3 line RecvPreA): **the record across an active receive's notification write followed by the
receive tail** (`maybe_donate_sc` with the notification's SC, `sched_context_resume`, the sporadic unblock check).

* **`JStage3A.of_recvDonA`**: `JStage3A` at the tail's end state, from the record before the write, the write
  (`ntfnObj_factsA`), the tail's frame (`MFrA`), the scheduler relation and spec invariants at the end, and the P1 facts
  there.

Shared by `waitActiveA` (`recv_tail_frameA`) and `recvBoundActiveA` (`complete_tail_frameA`). No named premise.
New module.
-/
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3WkKeepA
import Fl4ProofsA64.P3.CancelIpcReplyProgA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.Stage3SigWakeRecA
import Fl4ProofsA64.P3.Stage3SendNarrowA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s2 s3 : S} {a : A} {σ σ3 : State Unit} {m : McState}

set_option maxHeartbeats 2000000 in
/-- **The record across a notification write and the receive tail** (module docstring). -/
theorem JStage3A.of_recvDonA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : ∀ q, x.ntfnObj ≠ .waitingNtfn q) {x' : Notification} (hsub : x'.ntfnObj.ntfnQueue = [])
    (hbt : x'.ntfnBoundTcb = x.ntfnBoundTcb) (hsc : x'.ntfnSc = x.ntfnSc)
    (w : WritesIn st s s2 (NObjW p))
    (R2 : NtfnStateRel N Z.T (L.mem s2) (updK σ (specPtr p) (.notification x')))
    {Q1 : U64 → U64 → List U64} {Rl1 R' : U64 → List U64}
    (F : MFrA (st := st) { Z with Q := Q1, R := Rl1 } m s2 s3 (updK σ (specPtr p) (.notification x')) σ3)
    (sr3 : SchedSRA st { Z with Q := Q1, R := R' } m κ s3 σ3)
    (SF : SchedFrameA (updK σ (specPtr p) (.notification x')) σ3)
    (Qk3 : QKeepA (updK σ (specPtr p) (.notification x')) σ3)
    (Wk : WkKeepA (updK σ (specPtr p) (.notification x')) σ3)
    (hL : LoopInvA σ3 m n) (sv3 : SchedValidA σ3) (rv2 : RunVcpuInv st Z.T s2)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3)
    (sysl : SysL st H Z.Cs OS ia ie s3) (symL : SymL st H Z.Cs s3)
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3)
    (j7 : J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    JStage3A st AR { Z with Q := Q1, R := R' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s3 a σ3 m := by
  obtain ⟨-, HS2, SSz2, Qk2, ep2, reply2, K2, tcbW, -, -, blkQ2, -⟩ :=
    J.ntfnObj_factsA hc hmb hmax htu hp hk hq hsub hbt hsc w R2
  set σ2 := updK σ (specPtr p) (.notification x') with hσ2
  have hP := J.iplaced
  have back : ∀ b, MWrA (st := st) { Z with Q := Q1, R := Rl1 } m σ2 s2 b → MWrA (st := st) Z m σ s b :=
    fun b h => mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := Rl1 }) rfl rfl SSz2 w.1 h
  have keep23 : ∀ b, Aligned b → ¬ MWrA (st := st) Z m σ s b → L.mem s3 b = L.mem s2 b :=
    fun b hb h => F.wr.mem_eq hb fun c => h (back b c)
  have tw23 : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s3 (wa t K) = L.mem s2 (wa t K) :=
    fun t ht K k1 k2 k3 => keep23 _ (field_aligned (J.sr.core.tcbs t ht) k1 k2) (J.tcbWord_offMwrA ht k1 k3)
  have hN : ∀ n' ∈ N, Z.th n' = some (.other 64) := J.ipcPlace.notification
  have ntfn : NtfnStateRel N Z.T (L.mem s3) σ3 :=
    R2.frame hP.n (fun b hb hf => keep23 b hb (notifFootOffMWrA J.sr.toSchedSRN hN hf)) (notifKView F.keep)
  have ep : EpStateRel Z.T E Rp Bf (L.mem s3) σ3 :=
    ep2.frame hP.e (fun b hb hf => keep23 b hb (endpFootOffWrite J.sr.toSchedSRN J.ipcPlace hf))
      (endpKView F.keep SF.2.2)
  have NK : NtfnSpecKeepA σ2 σ3 := Wk.1
  have reply : ReplyStackRelA (L.mem s3) Rp Z.C σ3 (scNameA m) stack := by
    refine reply2.ntfnFr NK fun r' hr' => ?_
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r' hr'
    have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s3 (wa r' o) = L.mem s2 (wa r' o) := by
      intro o o1 o2
      have v : (wa r' o).val = r'.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine keep23 _ ?_ (replyWordOffSchedA J.sr.toSchedSRN J.ipcPlace hr' (by omega) (by omega)).2
      show (wa r' o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
  have K23 : IpcKeepA σ2 σ3 := by
    refine ⟨fun t xq h => ?_, fun p0 y k h => ?_, fun p0 y' k' h => ?_⟩
    · obtain ⟨y, hy, e⟩ := Wk.2.2.2.1 t xq h
      refine ⟨y, hy, ?_⟩
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨z, hz, -, k2⟩ := NK.sc h
      exact ⟨z, k, hz, k2⟩
    · obtain ⟨z, hz, -, k2⟩ := NK.sc_back h
      exact ⟨z, k', hz, k2⟩
  have K : IpcKeepA σ σ3 := by
    refine ⟨fun t xq h => ?_, fun p0 y k h => ?_, fun p0 y' k' h => ?_⟩
    · obtain ⟨y, hy, a1, a2, a3, a4, a5, a6⟩ := K2.tcb t xq h
      obtain ⟨z, hz, b1, b2, b3, b4, b5, b6⟩ := K23.tcb t y hy
      exact ⟨z, hz, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
    · obtain ⟨y1, k1, h1, e1⟩ := K2.scF p0 y k h
      obtain ⟨y2, k2, h2, e2⟩ := K23.scF p0 y1 k1 h1
      exact ⟨y2, k2, h2, e2.trans e1⟩
    · obtain ⟨y1, k1, h1, e1⟩ := K23.scB p0 y' k' h
      obtain ⟨y2, k2, h2, e2⟩ := K2.scB p0 y1 k1 h1
      exact ⟨y2, k2, h2, e1.trans e2⟩
  have blkQ : BlkQueuedA Z.T E N (L.mem s3) σ3 := by
    refine blkQ2.keepA (fun t ht => ?_) (fun t _ x3 hx3 => Or.inr ?_)
      (fun q y h => Wk.2.1 q _ h (fun _ _ e => by cases e) (fun _ e => by cases e))
      (fun q y h => Wk.2.1 q _ h (fun _ _ e => by cases e) (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact tw23 t ht 3336#u64 (by simp) (by simp) (by simp)
    · obtain ⟨x2, hx2⟩ := Wk.2.2.2.2.1 _ _ hx3
      obtain ⟨y, hy, e⟩ := Wk.2.2.2.1 _ _ hx2
      rw [hx3] at hy
      cases hy
      exact ⟨x2, hx2, by rw [e]⟩
  have rv : RunVcpuInv st Z.T s3 := fun t ht h => by
    have e1 : L.mem s3 (runVcpuA t) = L.mem s2 (runVcpuA t) :=
      tw23 t ht 3672#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem s3 (stA t) = L.mem s2 (stA t) := by
      rw [stA_eq]; exact tw23 t ht 3328#u64 (by simp) (by simp) (by simp)
    rw [e2]
    exact rv2 t ht (e1 ▸ h)
  have wN : WritesIn st s s3 (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    (w.trans F.wr).mono fun b h => h.elim
      (fun h => Or.inr (Or.inl ⟨p, hp, h.1, by unfold NObjW at h; omega⟩))
      (fun h => Or.inl (Or.inl (back b h)))
  have SF2 : SchedFrameA σ σ2 := ⟨HS2, SSz2, rfl⟩
  have SF3 : SchedFrameA σ σ3 := PreO.trans SF2 SF
  exact J.of_ipcStepA (Q := Q1) (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) wN SF3.1 SF3.2.1 (Qk2.trans Qk3)
    SF3.2.2 (fun _ _ => rfl) bxi sysl symL userOK j7 sr3 ep ntfn reply K
    (fun t ht O h h8 => (tw23 t ht O (by omega) h8 (by omega)).trans (tcbW t ht O (by omega) h8))
    hL.sinv hL.sidle rv blkQ sv3

end

end

end Fl4ProofsA64.P3
