import Fl4ProofsA64.P1.S1aActEntTcbWrAct
import Fl4ProofsA64.P1.QueueCaiFr

/-!
P1 (aarch64, Wave 36 slot 2, leaf 2): **`SchedAct` for the fault-handler install of `thread_control_sched`** (the building blocks of the `SetSchedParams` / `Configure` arms' `InvDec`).

* **`SchedAct.ofCaiFr`**: `SchedAct` follows a `CaiFr` step (QueueCaiFr: the scheduling words `cancel_all_ipc` keeps) whose scheduler action is kept or `CHOOSE_NEW`
  (`install_tcb_cap.cai` / `.delRI`'s conclusions).

Premises: none (hypotheses only). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Scs : Set U64}

/-- **`SchedAct` follows a `CaiFr` step with the action kept or `CHOOSE_NEW`** (module docstring). -/
theorem SchedAct.ofCaiFr {s s' : S} (hs : SchedAct st s) (hT : TcbPlaced T) (hct : L.curW s ∈ T)
    (F : CaiFr st T Scs 0#u64 s s') (ha : L.actionW s' = L.actionW s ∨ L.actionW s' = 1#u64) : SchedAct st s' := by
  intro h0 hn
  have h0' : L.actionW s = 0#u64 := by
    rcases ha with e | e
    · rw [← e]; exact h0
    · rw [e] at h0; exact absurd h0 (by decide)
  rw [F.idle, F.cur] at hn
  obtain ⟨hr, hq1, hq2⟩ := hs h0' hn
  have hc0 : L.curW s ≠ 0#u64 := fun e => (hT _ hct).ne0 (by rw [e]; rfl)
  have hnb : ¬ Blocked (L.mem s (stA (L.curW s))) := fun hb => not_runnable_of_blocked hb hr
  have e1 := F.nb _ hct hc0 hnb
  have e2 := F.inq _ hct hc0 hnb (by rw [h0']; exact hc0)
  rw [F.cur, e1, e2]
  exact ⟨hr, hq1, hq2⟩

end



/-! ## The `SetSchedParams` step hooks for `SchedAct` -/

namespace W7.R.ST
open Fl4ProofsA64.P1

section hooks
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs Sg Rp Scs Nt U Ac : Set U64} {Z : U64 → Nat} {A : Type _} {ar : machine.Arch A}

variable (st) in
/-- **The slot `E`** of `ssp_postE` for `SchedAct`: `SchedAct`, and the target runs no VCPU (the arm's per-run fact). -/
def SspE (t : U64) (x : S) : Prop := SchedAct st x ∧ L.mem x (runVcpuA t) = 0#u64

theorem SspE.stall (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} {t : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (er : smp.remote_tcb_stall st ar s a t = ok (s1, a1))
    (hk : ∀ z ∈ H.tcbs, L.mem s1 (runVcpuA z) = L.mem s (runVcpuA z)) (e : SspE st t s) : SspE st t s1 :=
  ⟨(spec_at (smp.remote_tcb_stall.schedAct hA s a t Dp.bxi e.1) er).1, (hk t (Dp.cap.2.1 t rfl)).trans e.2⟩

theorem SspE.restart {s s1 s2 : S} {t : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (er : tcb.restart_caller st s1 = ok s2) (hk : ∀ z ∈ H.tcbs, L.mem s2 (runVcpuA z) = L.mem s1 (runVcpuA z))
    (e : SspE st t s1) : SspE st t s2 := by
  refine ⟨?_, (hk t (Dp.cap.2.1 t rfl)).trans e.2⟩
  obtain ⟨Q1, R1, q1⟩ := h1.bxi.1
  have RA : tcb.restart_caller st s1 ⦃ s2 => SchedAct st s2 ⦄ := by
    unfold tcb.restart_caller
    refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
    rw [ect]
    exact sched.set_thread_state.schedAct s1 _ sched.TS_RESTART q1 q1.curT e.1
  exact spec_at RA er

theorem SspE.install {s2 s3 : S} {t : U64} (hT : TcbPlaced H.tcbs) (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2)
    (F : CaiFr st H.tcbs H.scs 0#u64 s2 s3) (ha : L.actionW s3 = L.actionW s2 ∨ L.actionW s3 = 1#u64)
    (hk : L.mem s3 (runVcpuA t) = L.mem s2 (runVcpuA t)) (e : SspE st t s2) : SspE st t s3 :=
  ⟨SchedAct.ofCaiFr e.1 hT hB.1.choose_spec.choose_spec.curT F ha, hk.trans e.2⟩

theorem SspE.mcp {x y : S} {t m : U64} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (er : obj.Tcb.set_mcp st t x m = ok y)
    (hk : ∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) (e : SspE st t x) : SspE st t y := by
  refine ⟨?_, (hk t ht).trans e.2⟩
  have hy := spec_at (obj.Tcb.set_mcp.wr x t m) er
  subst hy
  obtain ⟨Q, R, q⟩ := hB.1
  exact e.1.wrTcb q.tcbs q.curT ht (q.nodes _ q.cur) (K := 3440#u64) (by simp) (by simp) (by simp) (by simp)

theorem SspE.prio {x y : S} {t p : U64} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (hv : p.val < 256)
    (hcur : t = L.curW x → (L.mem x (inqA t) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem x (scA t) ≠ 0#u64 ∧ L.mem x (scA t) ∈ Ac)
    (er : sched.set_priority st x t p = ok y)
    (hk : ∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) (e : SspE st t x) : SspE st t y := by
  refine ⟨?_, (hk t ht).trans e.2⟩
  obtain ⟨⟨Q, R, q⟩, hB', hX, hS, hSg⟩ := hB
  exact spec_at (sched.set_priority.schedAct x t p Q R q ht hv (fun h => (hcur h).1) (fun h => (hcur h).2.1)
    (fun h => (hcur h).2.2) hB' hX hSg hS e.1) er

theorem SspE.unb {x y : S} {t c : U64} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (hc : c ∈ H.scs) (hc0 : c ≠ 0#u64) (hct : L.mem x (scTcbA c) = t)
    (hna : ∀ z ∈ H.tcbs, L.actionW x ≠ z) (hid : L.idleW x ≠ t) (er : schedcontext.unbind_tcb st x c = ok y)
    (hk : ∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) (e : SspE st t x) : SspE st t y := by
  refine ⟨?_, (hk t ht).trans e.2⟩
  exact spec_at (schedcontext.unbind_tcb.schedAct x c hB hc hc0 (fun _ => by rw [hct]; exact hna t ht)
    (fun _ => by rw [hct]; exact hid) e.1) er

theorem SspE.bind (hA : P0.ArchTotal ar) {x y : S} {a2 a3 : A} {t c : U64}
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (ht : t ∈ H.tcbs) (hc : c ∈ H.scs) (hc0 : c ≠ 0#u64) (ht0 : L.mem x (scA t) = 0#u64)
    (hct : L.mem x (scTcbA c) = 0#u64) (hbA : BlockedR (L.mem x (stA t)) → c ∈ Ac)
    (er : schedcontext.bind_tcb st ar x a2 c t = ok (y, a3))
    (hk : ∀ z ∈ H.tcbs, L.mem y (runVcpuA z) = L.mem x (runVcpuA z)) (e : SspE st t x) : SspE st t y :=
  have h := spec_at (schedcontext.bind_tcb.schedAct hA x a2 c t hB ht hc hc0 ht0 hct hbA e.2 e.1) er
  ⟨h, (hk t ht).trans e.2⟩

end hooks

end W7.R.ST

end Fl4ProofsA64.P1
