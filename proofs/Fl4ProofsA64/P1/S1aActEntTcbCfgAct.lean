import Fl4ProofsA64.P1.S1aActEntTcbSspAct
import Fl4ProofsA64.P1.S1aEntryW22S5TmoOk

/-!
P1 (aarch64, Wave 36 slot 2, leaf 3a): **the `Configure` step hooks for `SchedAct`** (the state predicate `E := SchedAct` of `cfg_postE`).

One lemma per call of `tcb.decode_configure`: the stall, the caller's restart, the two `install_tcb_cap` (CSpace / VSpace root, over a `Null` slot: `SchedAct.ofCaiFr`), the buffer slot's deletion (a `Null` slot: the identity,
`cdt.delete.null`), `set_ipc_buffer` (the `IPC_BUFFER` word), the buffer's `insert_with_cap` (a `CapW` footprint: `SchedAct.capw`) and `reschedule_required`.

Premises: none (hypotheses only). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section hooks
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {Cs Sg Rp Scs Nt U Ac : Set U64} {Z : U64 → Nat} {A : Type _} {ar : machine.Arch A}

theorem CfgAct.stall (hA : P0.ArchTotal ar) {s s1 : S} {a a1 : A} {t : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (er : smp.remote_tcb_stall st ar s a t = ok (s1, a1)) (e : SchedAct st s) : SchedAct st s1 :=
  (spec_at (smp.remote_tcb_stall.schedAct hA s a t Dp.bxi e) er).1

theorem CfgAct.restart {s s1 s2 : S}
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (er : tcb.restart_caller st s1 = ok s2) (e : SchedAct st s1) : SchedAct st s2 := by
  obtain ⟨Q1, R1, q1⟩ := h1.bxi.1
  have RA : tcb.restart_caller st s1 ⦃ s2 => SchedAct st s2 ⦄ := by
    unfold tcb.restart_caller
    refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
    rw [ect]
    exact sched.set_thread_state.schedAct s1 _ sched.TS_RESTART q1 q1.curT e
  exact spec_at RA er

theorem CfgAct.install {s2 s3 : S} (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2)
    (F : CaiFr st H.tcbs H.scs 0#u64 s2 s3) (ha : L.actionW s3 = L.actionW s2 ∨ L.actionW s3 = 1#u64)
    (e : SchedAct st s2) : SchedAct st s3 :=
  SchedAct.ofCaiFr e hB.1.choose_spec.choose_spec.tcbs hB.1.choose_spec.choose_spec.curT F ha

theorem CfgAct.bufdel {x y : S} {a a' : A} {t : U64} {r : core.result.Result Unit error.Exc}
    (hb : capA st x (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (er : cdt.delete st ar x a (slotIdx t layout.tcb.SLOT_BUFFER) true = ok (r, y, a')) (e : SchedAct st x) :
    SchedAct st y := by
  rw [cdt.delete.null (ar := ar) x a hb] at er
  cases ok_inj_ff er
  exact e

theorem CfgAct.setbuf {x y : S} {t baddr : U64}
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x) (ht : t ∈ H.tcbs)
    (er : obj.Tcb.set_ipc_buffer st t x baddr = ok y) (e : SchedAct st x) : SchedAct st y := by
  have hy := spec_at (obj.Tcb.set_ipc_buffer.wr x t baddr) er
  subst hy
  obtain ⟨Q, R, q⟩ := hB.1
  exact e.wrTcb q.tcbs q.curT ht (q.nodes _ q.cur) (K := 3512#u64) (by simp) (by simp) (by simp) (by simp)

theorem CfgAct.ins {q q' : S}
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q)
    (w : WritesIn st q q' (W7.CapW H.tcbs H.omega H.frame)) (e : SchedAct st q) : SchedAct st q' :=
  e.capw hB w fun _ h => h

theorem CfgAct.resched {x y : S}
    (hB : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac x)
    (er : sched.reschedule_required st x = ok y) : SchedAct st y := by
  obtain ⟨⟨Q, R, q⟩, hB', hX, hS, hSg⟩ := hB
  exact spec_at (sched.reschedule_required.schedAct x Q R q hB' hSg) er

end hooks

end Fl4ProofsA64.P1.W7.R.ST
