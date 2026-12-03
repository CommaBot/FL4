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

private theorem SchedSRA.ipiWriteA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64}
    {s s' : S} {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ)
    (hst : StEqA Z.T (L.mem s) σ) (hw : IpiW st s s') :
    SchedSRA st Z m κ s' σ ∧ StEqA Z.T (L.mem s') σ ∧ MFrA (st := st) Z m s s' σ σ := by
  rcases hw with rfl | ⟨o, v, ho, rfl⟩
  · exact ⟨H, hst, MFrA.refl _ _ _ _⟩
  let b := L.nodeAt s (L.cpu s) o
  have hN := H.core.nodes _ H.sch.cpuCs
  have w : WritesIn st s (L.wr s b v) (· = b) :=
    writesIn_wr (nodeAt_aligned hN (by omega) (by omega))
  obtain ⟨nK, gK, tK⟩ := H.keepW w (o0 := o) (by omega) (fun _ hb => Or.inr hb)
  obtain ⟨n, -, hn, hcs⟩ := H.csN
  have hc : (L.cpu s).val < 128 := lt_of_lt_of_le ((hcs _).1 H.sch.cpuCs) hn
  have hb : b.val = (L.ksb s).val + 223488 + (L.cpu s).val * 4288 + o.val :=
    nodeAt_valSc H.ksFit hc (by omega)
  have hbks : (L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + ksSizeA := by
    unfold ksSizeA
    rw [hb]
    omega
  have hbsk : SKsA (L.ksb s) b := by
    unfold SKsA
    rw [hb]
    right
    omega
  have sK : ∀ a, Aligned a → ScFootA Z.C m σ a → L.mem (L.wr s b v) a = L.mem s a := by
    intro a ha hfa
    exact w.mem_eq ha (fun e => by rw [e] at hfa; have := H.scp.ks_out hfa; omega)
  have hcore : SchedCoreA st Z.T Z.Cs (L.wr s b v) Z.Q Z.R :=
    H.core.agree w.1
      (fun t ht => ⟨tK t ht 3480#u64 (by simp) (by simp), tK t ht 3488#u64 (by simp) (by simp)⟩)
      (fun c hc k hk hal hd => nK c hc k hk hal (by omega))
      (fun t ht => tK t ht 3592#u64 (by simp) (by simp))
      (fun t ht => tK t ht 3520#u64 (by simp) (by simp))
      (fun t ht => tK t ht 3448#u64 (by simp) (by simp))
  refine ⟨H.rebuild (Q' := Z.Q) w.1 w.2.1
    (fun c hc k hk hal _ => nK c hc k (by omega) hal (by omega))
    (fun k hk => gK k (by rcases hk with rfl | rfl <;> simp) (by rcases hk with rfl | rfl <;> simp))
    (fun t ht k hk => tK t ht k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)
      (by rcases hk with rfl | rfl | rfl | rfl <;> simp))
    sK (fun _ _ => rfl) (fun _ _ x hx => ⟨x, hx, rfl, rfl, rfl⟩) (SFixA.refl σ) ?_
    H.actOn H.rd H.inv hcore H.rest.rq H.rest.rqDom rfl H.run, ?_, ?_⟩
  · show σ.schedulerAction = actOfA (L.mem (L.wr s b v) (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))
    rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]; omega)]
    exact H.sch.act
  · intro t ht x hx
    rw [stA_eq, tK t ht 3328#u64 (by simp) (by simp), ← stA_eq]
    exact hst t ht x hx
  · exact ⟨w.mono (fun _ e => e ▸ Or.inr (Or.inl hbsk)), SKeepA.refl σ, SSzA.refl σ⟩

/-- AArch64's stall changes only the pending-IPI words in the extracted
store. This gives a stuttering step for the scheduler relation even if the
architecture state changes. -/
theorem sc_stall_schedA {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A) (t : U64) :
    smp.remote_tcb_stall st ar s a t ⦃ r =>
      SchedSRA st Z m κ r.1 σ ∧ StEqA Z.T (L.mem r.1) σ ∧ MFrA (st := st) Z m s r.1 σ σ ⦄ := by
  refine WP.spec_mono (smp.remote_tcb_stall.ipi hA s a t) ?_
  rintro ⟨s', a'⟩ h
  obtain ⟨s1, hw1, hw2⟩ := h
  obtain ⟨H1, hs1, F1⟩ := H.ipiWriteA hst hw1
  obtain ⟨H2, hs2, F2⟩ := H1.ipiWriteA hs1 hw2
  exact ⟨H2, hs2, F1.trans F2 rfl rfl⟩

end

end

end Fl4ProofsA64.P3.Sched
