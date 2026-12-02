/-
P3 (AArch64): connect the accepted SetTimer dispatch to the Store-only post.
[S] No effective stall and no removal from a remote CPU.
-/
import Fl4ProofsA64.P3.TcbInvokeSetTimerA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Cs : Set U64}

attribute [local irreducible] tdA thA fl4SetTcbTimer

set_option trace.profiler true in
/-- The accepted SetTimer invocation includes the caller's Restart and
the Store-only tree operation. The architectural state is the input state. -/
theorem tcbSetTimer_queueA {A : Type} {ar : machine.Arch A} {s s1 : S} {a : A}
    {t d bd : U64} {ctx : tcb.Ctx} {W : TRB.RBT}
    (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ ctx.length < 2#u64) (hd : tcb.arg st s ctx 0#u64 = ok d)
    (hb : tcb.arg st s ctx 1#u64 = ok bd) (hr : tcb.restart_caller st s = ok s1)
    (hT : TcbPlaced T) (ht : t ∈ T) (hR : TimerRB st T Cs s1)
    (hN : ∀ cpu ∈ Cs, NodePlaced st T s1 cpu) (hcpu : L.cpu s1 ∈ Cs)
    (hW : CoreTree st T s1 (L.cpu s1) W)
    (hlocal : L.mem s1 (tdA t) ≠ 0#u64 → (L.mem s1 (thA t)).val >>> 8 = (L.cpu s1).val) :
    tcb.decode st ar s a fl4_abi.label.TCBSetTimer t ctx ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧
        TcbTimerStorePostA st T s1 r.2.1
          (fl4SetTcbTimer (tcbTimerQueueOfA st s1 W) (specPtr t) d.bv bd.bv) ⦄ := by
  have run : tcb.decode st ar s a fl4_abi.label.TCBSetTimer t ctx = (do
      let s2 ← timer.insert st s1 t d bd
      ok (.Ok (), s2, a)) := by
    rw [decode_set_timer ar hst hlen]
    simp only [hd, hb, hr, bind_ok, Std.bind_tc_ok]
  rw [run]
  refine WP.spec_bind (tcbTimerInsert_queueA (T := T) (Cs := Cs) s1 t d bd hT ht hR hN hcpu hW hlocal)
    fun s' h => ?_
  exact (WP.spec_ok _).2 ⟨rfl, rfl, h⟩

end
end Fl4ProofsA64.P3
