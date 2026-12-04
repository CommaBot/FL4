/-
P3 (AArch64): successful local decoder and execution arms, with the
initial stall, caller Restart, and invocation kept at separate states.
-/
import Fl4ProofsA64.P3.ScDecodeOpA
import Fl4ProofsA64.P3.ScInvokeRestartA
import Fl4ProofsA64.P3.ScBindStallA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem sc_stall_entryA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) {a a1 : A} {t : U64}
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a)) :
    SchedSRA st Z m κ s1 σ ∧ StEqA Z.T (L.mem s1) σ ∧ MFrA (st := st) Z m s s1 σ σ := by
  by_cases ht : t != 0#u64
  · have e := hq ht
    rw [if_pos ht, e] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff he)
    exact ⟨H, hst, MFrA.refl Z m s σ⟩
  · rw [if_neg ht] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff he)
    exact ⟨H, hst, MFrA.refl Z m s σ⟩

/-- The successful local-thread UnbindObject decoder, from its entry
state through the initial stall, Restart and the scheduling updates. -/
theorem sc_decode_unbind_object_threadA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {a a1 : A} {sc t ct : U64} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64)
    (ht : t ∈ Z.T) (hct : ct ∈ Z.T) (hne : t ≠ ct)
    {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (htSc : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hc' : sched.cur_thread st s1 = ok ct) (htSc' : obj.Sc.tcb st sc s1 = ok t)
    (hb : L.mem s1 (scA t) = sc) (hon : L.mem s1 (affA t) = L.cpu s1)
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hcap : schedcontext.extra_cap st s1 extra 0#usize = ok (some (.Thread t)))
    {label : Data} (hl : genInvocationType label = .schedContextUnbindObject) (rest : List Cap) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextUnbindObject sc call extra ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a1 ∧ ∃ σ1 σ' Q' R',
        (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) (.threadCap (specPtr t) :: rest)).run σ =
          ({(.ok (.invokeSchedContextUnbindObject (scNameA m sc) (.threadCap (specPtr t))), σ)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (scNameA m sc) (.threadCap (specPtr t))) σ1 =
          ({([], σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ r.2.1 σ' ∧
        WritesIn st s r.2.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct) ⦄ := by
  obtain ⟨H1, hst1, F⟩ := sc_stall_entryA hA H hst he hq
  have ht0 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  have hd := ok_inj_ff ((eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s1 sc)).symm.trans htSc')
  have hct1 : L.curW s1 = ct := ok_inj_ff ((eq_of_spec_fd (sched.cur_thread.spec (L := L) s1)).symm.trans hc')
  obtain ⟨xs, n, hk, hx⟩ := H1.scr.sc sc hc
  have hsc : xs.scTcb = some (specPtr t) := by rw [hx.tcb, ← scTcbA_eqSc, hd, optRefS_ne ht0]
  have htn : specPtr t ≠ σ.curThread := by rw [H1.sch.curThread, hct1]; exact fun e => hne (specPtr_inj e)
  have hD := decodeUnbindObject_threadA hk hsc htn rest
  rw [sc_decode_unbind_object_thread_eqA htSc he hc' hcap htSc' hne]
  obtain ⟨sf, hF, σ1, σ', Q', R', hR, hI, H', w⟩ :=
    spec_ex_fd (sc_unbind_object_restartA H1 hst1 hct hc h0 ht hkc hr hne hd hb hon)
  obtain ⟨sr, hsR, hsF⟩ := bind_eq_ok hF
  rw [hsR, bind_ok, hsF, bind_ok, WP.spec_ok]
  refine ⟨rfl, rfl, σ1, σ', Q', R', ?_, hR, hI, H', ?_⟩
  · unfold decodeSchedContextInvocation
    rw [hl]
    exact hD
  · exact (F.wr.trans w).mono fun b h => h.elim Or.inl fun h => h.imp (mwr_back rfl rfl F.sz F.wr.1) id

/-- The successful notification Bind and UnbindObject paths through the
concrete decoder, the abstract decoder, Restart and both link writes. -/
theorem sc_decode_ntfn_invokeA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {a a1 : A} {sc t ct n badge : U64} {send recv : Bool} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64) (hn0 : n ≠ 0#u64)
    (hct : ct ∈ Z.T) {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (htSc : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hcur : sched.cur_thread st s1 = ok ct)
    (hN : NtfnScEqA m n (L.mem s1) σ)
    (hal : Aligned (nScSc n)) (hout : ¬ SReadA st Z m s1 σ (nScSc n))
    (b : Bool) (hni : b = true → NotIdleScA m (scNameA m sc))
    (hn : L.mem s1 (scWA sc 40#u64) = if b then 0#u64 else n)
    (hns : b = true → L.mem s1 (nScSc n) = 0#u64)
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hcap : schedcontext.extra_cap st s1 extra 0#usize = ok (some (.Notification n badge send recv)))
    {label : Data} (hl : genInvocationType label = if b then .schedContextBind else .schedContextUnbindObject)
    (rest : List Cap) :
    let cap := Cap.notificationCap (specPtr n) badge.bv (rightsOfA send recv false false)
    let iv : SchedContextInvocation := if b then .invokeSchedContextBind (scNameA m sc) cap else .invokeSchedContextUnbindObject (scNameA m sc) cap
    schedcontext.decode st ar s a (if b then fl4_abi.label.SchedContextBind else fl4_abi.label.SchedContextUnbindObject)
      sc call extra ⦃ r => r.1 = .Ok () ∧ r.2.2 = a1 ∧ ∃ σ1 σ',
        (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) (cap :: rest)).run σ =
          ({(.ok iv, σ)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
        invokeSchedContext (Z := Unit) iv σ1 = ({([], σ')}, False) ∧
        SchedSRA st Z m κ r.2.1 σ' ∧ NtfnScEqA m n (L.mem r.2.1) σ' ∧
        WritesIn st s r.2.1 (fun w => MWrA (st := st) Z m σ s w ∨ w = stA ct ∨ w = nScSc n) ⦄ := by
  intro cap iv
  obtain ⟨H1, hst1, F⟩ := sc_stall_entryA hA H hst he hq
  obtain ⟨xs, ns, hks, hx⟩ := H1.scr.sc sc hc
  obtain ⟨xn, hkn, hxn⟩ := hN
  have hd : (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) (cap :: rest)).run σ =
      ({(.ok iv, σ)}, False) := by
    unfold decodeSchedContextInvocation
    rw [hl]
    cases b
    · exact decodeUnbindObject_ntfn_eqA hks (by simp [hx.ntfn, hn, optRefS, hn0]) _ _ rest
    · exact decodeBind_ntfn_eqA hks hkn (by simp [hx.ntfn, hn, optRefS])
        (by simp [hxn, hns rfl, optScA]) _ _ rest
  have hP : schedcontext.decode st ar s a
      (if b then fl4_abi.label.SchedContextBind else fl4_abi.label.SchedContextUnbindObject) sc call extra =
      (do
        let sr ← sched.set_thread_state st s1 ct sched.TS_RESTART
        let sf ← if b then schedcontext.bind_ntfn st sr sc n else schedcontext.unbind_ntfn st sr sc
        ok (core.result.Result.Ok (), sf, a1)) := by
    have hNr := (eq_of_spec_fd (obj.Sc.ntfn.valA (L := L) s1 sc)).trans (congrArg ok hn)
    cases b
    · exact sc_decode_unbind_object_ntfn_eqA htSc he hcur hcap hNr
    · have hN0 := (eq_of_spec_fd (ntfn_sc_specSc (L := L) s1 n)).trans (congrArg ok (hns rfl))
      exact sc_decode_bind_ntfn_eqA htSc he hcur hcap hNr hN0
  rw [hP]
  obtain ⟨sf, hF, σ1, σ', hR, hI, H', hN', w⟩ :=
    spec_ex_fd (sc_ntfn_invokeA H1 hst1 hct hc h0 hn0 hkc hr hkn hal hout b hni
      (fun hb => by rw [hn, hb]; rfl) badge.bv (rightsOfA send recv false false))
  obtain ⟨sr, hsR, hsF⟩ := bind_eq_ok hF
  rw [hsR, bind_ok, hsF, bind_ok, WP.spec_ok]
  exact ⟨rfl, rfl, σ1, σ', hd, hR, hI, H', hN',
    (F.wr.trans w).mono fun q h => h.elim Or.inl fun h => h.imp (mwr_back rfl rfl F.sz F.wr.1) id⟩

end

end

end Fl4ProofsA64.P3.Sched
