import Fl4ProofsA64.P1.S1aActEntTcbWrAct
import Fl4ProofsA64.P1.QueueCaiFr
import Fl4ProofsA64.P1.S1aActEntTcbCaiAct
import Fl4ProofsA64.P1.S1aActBindG

/-!
P1 (aarch64, Wave 36 slot 2, leaf 2): **the step hooks of `ssp_postE` for `SchedAct`** (the `SetSchedParams` arm's `InvDec`): `SspE.stall` / `.restart` / `.install` (`SchedAct.ofCaiFr`) / `.mcp` / `.prio` / `.unb` / `.bind` (`bind_tcb.schedActG`).

Premises: none (hypotheses only). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

/-! ## The `SetSchedParams` step hooks for `SchedAct` -/

namespace W7.R.ST
open Fl4ProofsA64.P1

section hooks
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs Sg Rp Scs Nt U Ac Vc : Set U64} {Z : U64 → Nat} {A : Type _} {ar : machine.Arch A}

theorem SspE.stall (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} {t : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (er : smp.remote_tcb_stall st ar s a t = ok (s1, a1))
    (e : SchedAct st s) : SchedAct st s1 :=
  (spec_at (smp.remote_tcb_stall.schedAct hA s a t Dp.bxi e) er).1

theorem SspE.restart {s s1 s2 : S}
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (er : tcb.restart_caller st s1 = ok s2) (e : SchedAct st s1) : SchedAct st s2 := by
  obtain ⟨Q1, R1, q1⟩ := h1.bxi.1
  have RA : tcb.restart_caller st s1 ⦃ s2 => SchedAct st s2 ⦄ := by
    unfold tcb.restart_caller
    refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
    rw [ect]
    exact sched.set_thread_state.schedAct s1 _ sched.TS_RESTART q1 q1.curT e
  exact spec_at RA er

theorem SspE.install {s2 s3 : S} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2)
    (F : CaiFr st H.tcbs H.scs 0#u64 s2 s3) (ha : L.actionW s3 = L.actionW s2 ∨ L.actionW s3 = 1#u64)
    (e : SchedAct st s2) : SchedAct st s3 :=
  SchedAct.ofCaiFr e hB.1.choose_spec.choose_spec.tcbs hB.1.choose_spec.choose_spec.curT F ha

theorem SspE.mcp {x y : S} {t m : U64} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (er : obj.Tcb.set_mcp st t x m = ok y) (e : SchedAct st x) : SchedAct st y := by
  have hy := spec_at (obj.Tcb.set_mcp.wr x t m) er
  subst hy
  obtain ⟨Q, R, q⟩ := hB.1
  exact e.wrTcb q.tcbs q.curT ht (q.nodes _ q.cur) (K := 3440#u64) (by simp) (by simp) (by simp) (by simp)

theorem SspE.prio {x y : S} {t p : U64} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (hv : p.val < 256)
    (hcur : t = L.curW x → (L.mem x (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem x (scA t) ≠ 0#u64 ∧ L.mem x (scA t) ∈ Ac)
    (er : sched.set_priority st x t p = ok y) (e : SchedAct st x) : SchedAct st y := by
  obtain ⟨⟨Q, R, q⟩, hB', hX, hS, hSg⟩ := hB
  exact spec_at (sched.set_priority.schedAct x t p Q R q ht hv (fun h => (hcur h).1) (fun h => (hcur h).2.1)
    (fun h => (hcur h).2.2) hB' hX hSg hS e) er

theorem SspE.unb {x y : S} {t c : U64} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (hc : c ∈ H.scs) (hc0 : c ≠ 0#u64) (hct : L.mem x (scTcbA c) = t)
    (hna : ∀ z ∈ H.tcbs, L.actionW x ≠ z) (hid : L.idleW x ≠ t) (er : schedcontext.unbind_tcb st x c = ok y)
    (e : SchedAct st x) : SchedAct st y :=
  spec_at (schedcontext.unbind_tcb.schedAct x c hB hc hc0 (fun _ => by rw [hct]; exact hna t ht)
    (fun _ => by rw [hct]; exact hid) e) er

theorem SspE.bind (hA : P0.ArchTotal ar) {x y : S} {a2 a3 : A} {t c : U64}
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs x) (VR : ValidReplies st H x)
    (ht : t ∈ H.tcbs) (hc : c ∈ H.scs) (hc0 : c ≠ 0#u64) (ht0 : L.mem x (scA t) = 0#u64)
    (hct : L.mem x (scTcbA c) = 0#u64) (hbA : BlockedR (L.mem x (stA t)) → c ∈ Ac) (hid : L.idleW x ≠ t)
    (hrv : L.mem x (runVcpuA t) ≠ 0#u64 → L.mem x (runVcpuA t) ∈ Vc) (hVc : ∀ v ∈ Vc, VcWords H.omega H.frame v)
    (er : schedcontext.bind_tcb st ar x a2 c t = ok (y, a3)) (e : SchedAct st x) : SchedAct st y := by
  have h := spec_at (schedcontext.bind_tcb.schedActG hA a2 c t hB h0 Y VR ht hc hc0 ht0 hct hbA hid hrv hVc e) er
  exact h

end hooks

end W7.R.ST

end Fl4ProofsA64.P1
