/-
P3 (AArch64): the same-core thread Bind still has an AArch64 VCPU stall
branch in the decoder before restart. In the binding operation itself,
migration is a no-op under the same-core scope (x86 ScBind.bind_tcb_refines,
seL4 src/object/schedcontext.c:320 at c98d70ad).

The branch equations below expose the architectural call and IPI update.
The read equalities select concrete cases and introduce no named premises.
-/
import Fl4ProofsA64.P3.ScSWrA
import Fl4ProofsA64.P3.ScSporA
import Fl4ProofsA64.P1.QueueDecSc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

/-- [S] A migration to the TCB's existing core is the identity. -/
theorem sc_migrate_same_coreA {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
    {s : S} {a : A} {t cpu : U64} (haff : obj.Tcb.affinity st t s = ok cpu) :
    smp.migrate_tcb st ar s a t cpu = ok (s, a) := by
  unfold smp.migrate_tcb
  simp only [haff, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- A TCB with local affinity can have a bound VCPU whose RUN_CALLER is
current on a remote core. This branch stalls the remote core and updates
its pending reschedule bit. -/
theorem sc_stall_local_guest_eqA {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
    {s : S} {a : A} {t cpu v caller remote : U64}
    (haff : obj.Tcb.affinity st t s = ok cpu) (hcpu : st.cur_cpu s = ok cpu)
    (hv : vcpu.bound st s t = ok v) (hv0 : v ≠ 0#u64)
    (hcaller : st.read s (core.num.U64.wrapping_add v vcpu.RUN_CALLER) = ok caller)
    (hcaller0 : caller ≠ 0#u64) (hcaff : obj.Tcb.affinity st caller s = ok remote)
    (hremote : remote ≠ cpu)
    (hrun : obj.node_get st s remote layout.node.CUR_THREAD = ok caller) :
    smp.remote_tcb_stall st ar s a t = (do
      let a' ← ar.remote_stall a remote
      let s' ← smp.add_pending st s remote
      ok (s', a')) := by
  unfold smp.remote_tcb_stall smp.remote_reschedule
  simp only [haff, hcpu, hv, hcaller, hcaff, hrun, lift, bind_ok, uncurry_apply_pair,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, hv0, hcaller0, hremote, ↓reduceIte]

/-- The successful Bind decoder arm for a thread that is neither bound
nor blocked. The target stall precedes restart and the binding operation. -/
theorem sc_decode_bind_thread_unblocked_eqA {S A : Type}
    {st : machine.Store S} {ar : machine.Arch A} {s : S} {a : A} {sc t ct : U64}
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hs : obj.Sc.tcb st sc s = ok 0#u64) (hc : sched.cur_thread st s = ok ct)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)))
    (ht : obj.Tcb.sc st t s = ok 0#u64)
    (hb : sched.is_blocked st s t = ok false) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextBind sc call extra = (do
      let (s1, a1) ← smp.remote_tcb_stall st ar s a t
      let s2 ← sched.set_thread_state st s1 ct sched.TS_RESTART
      let (s3, a2) ← schedcontext.bind_tcb st ar s2 a1 sc t
      ok (core.result.Result.Ok (), s3, a2)) := by
  unfold schedcontext.decode
  simp (config := { decide := true }) only [fl4_abi.label.SchedContextBind,
    fl4_abi.label.SchedContextConsumed, hs, hc, he, ht, hb, bind_ok,
    uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- A witnessed architecture change at the guest's remote RUN_CALLER
rules out reducing the same-core decoder's stall to identity. -/
theorem sc_stall_local_guest_neA {S A : Type} {st : machine.Store S} {ar : machine.Arch A}
    {s : S} {a a' : A} {t remote : U64}
    (hstall : smp.remote_tcb_stall st ar s a t = (do
      let a1 ← ar.remote_stall a remote
      let s1 ← smp.add_pending st s remote
      ok (s1, a1)))
    (ha : ar.remote_stall a remote = ok a') (hne : a' ≠ a) :
    smp.remote_tcb_stall st ar s a t ≠ ok (s, a) := by
  rw [hstall, ha, bind_ok]
  intro h
  obtain ⟨s', _, hp⟩ := bind_eq_ok h
  exact hne (congrArg Prod.snd (ok_inj_ff hp))

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

end

end

end Fl4ProofsA64.P3.Sched
