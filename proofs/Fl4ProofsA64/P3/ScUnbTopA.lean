/-
P3 (AArch64): Unbind through the concrete and abstract decoders.
The TCB scope is gen 15's local no-op-stall case. The earlier decoder
stall is framed by the existing pending-IPI proof and may change the
architecture state.
-/
import Fl4ProofsA64.P3.ScUnbComposeA
import Fl4ProofsA64.P3.ScInvokeTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

private theorem restart_objectA {σ σ' : State Unit} {p : ObjRef} {xc : Tcb}
    (hc : σ.kheap p = some (.tcb xc))
    (hk : σ'.kheap = (updKSc σ p (.tcb { xc with tcbState := .restart })).kheap)
    {q : ObjRef} {o : KernelObject} (ho : ∀ x, o ≠ .tcb x) :
    σ'.kheap q = some o ↔ σ.kheap q = some o := by
  rw [hk, updKSc_kheap]
  by_cases h : q = p
  · subst q
    rw [Function.update_self, hc]
    constructor <;> intro e <;> exact (ho _ (Option.some.inj e).symm).elim
  · rw [Function.update_of_ne h]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
local notation "wa" => core.num.U64.wrapping_add

private theorem restart_vcpu_wordA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s s' : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {t ct : U64} (ht : t ∈ Z.T) (hc : ct ∈ Z.T)
    (w : WritesIn st s s' (fun a => SWrA (st := st) Z s a ∨ a = stA ct)) :
    L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) := by
  have htA := H.core.tcbs t ht
  have hfit := htA.fits
  have hk := H.tcb_ks ht
  have hval : (wa t 3664#u64).val = t.val + 3664 := by
    rw [wa_valm]
    have : (3664#u64 : U64).val = 3664 := by simp
    omega
  refine w.mem_eq (field_aligned htA (by simp) (by simp)) ?_
  intro h
  change SWrA (st := st) Z s (wa t 3664#u64) ∨ wa t 3664#u64 = stA ct at h
  unfold SWrA at h
  rcases h with (h | ⟨u, hu, h⟩) | he
  · obtain ⟨h1, h2⟩ := h.ks
    rw [hval] at h1 h2
    omega
  · have huA := H.core.tcbs u hu
    rcases h with e | e | e | e
    · change wa t 3664#u64 = wa u 3464#u64 at e
      exact field_ne htA huA (by simp) (by simp) (fun _ => by simp) e
    · change wa t 3664#u64 = wa u 3480#u64 at e
      exact field_ne htA huA (by simp) (by simp) (fun _ => by simp) e
    · change wa t 3664#u64 = wa u 3488#u64 at e
      exact field_ne htA huA (by simp) (by simp) (fun _ => by simp) e
    · change wa t 3664#u64 = wa u 3592#u64 at e
      exact field_ne htA huA (by simp) (by simp) (fun _ => by simp) e
  · rw [stA_eq] at he
    exact field_ne htA (H.core.tcbs ct hc) (by simp) (by simp) (fun _ => by simp) he

/-- Full successful local Unbind through decode, Restart and all three
unlink steps. The bound-TCB branch uses the existing local/non-VCPU scope. -/
theorem sc_decode_unbind_localA (hA : P0.ArchTotal ar)
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {a a1 : A} {sc t ct : U64} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64) (hni : scNameA m sc ≠ idleScPtr)
    (hct : ct ∈ Z.T) {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (htSc : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hcur : sched.cur_thread st s1 = ok ct)
    (hne : L.mem s1 (scTcbA sc) ≠ ct)
    (hbind : ∀ u, L.mem s1 (scTcbA sc) = u → u ≠ 0#u64 → u ∈ Z.T ∧
      L.mem s1 (scA u) = sc ∧ L.mem s1 (affA u) = L.cpu s1 ∧ L.mem s1 (wa u 3664#u64) = 0#u64)
    (hn : let n := L.mem s1 (scWA sc 40#u64); n ≠ 0#u64 →
      (∃ x, σ.kheap (specPtr n) = some (.notification x)) ∧
        Aligned (nScSc n) ∧ ¬ SReadA st Z m s1 σ (nScSc n))
    (hkr : ∀ x k, σ.kheap (scNameA m sc) = some (.schedContext x k) → ∀ r,
      x.scReplies.head? = some r → ∃ xr, σ.kheap r = some (.reply xr))
    (hrr : let r := L.mem s1 (scReplyA sc); r ≠ 0#u64 →
      Aligned (rNextA r) ∧ ¬ SReadA st Z m s1 σ (rNextA r))
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {label : Data}
    (hl : genInvocationType label = .schedContextUnbind) (caps : List Cap) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextUnbind sc call extra ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a1 ∧ ∃ σ2 σ' Q' R',
        (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) caps).run σ =
          ({(.ok (.invokeSchedContextUnbind (scNameA m sc)), σ)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ2)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (scNameA m sc)) σ2 = ({([], σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ r.2.1 σ' ∧
        WritesIn st s r.2.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct ∨
          (L.mem s1 (scWA sc 40#u64) ≠ 0#u64 ∧ b = nScSc (L.mem s1 (scWA sc 40#u64))) ∨
          (L.mem s1 (scReplyA sc) ≠ 0#u64 ∧ b = rNextA (L.mem s1 (scReplyA sc)))) ⦄ := by
  obtain ⟨H1, hst1, F0⟩ := sc_stall_entryA hA H hst he hq
  have hct1 : L.curW s1 = ct := ok_inj_ff ((eq_of_spec_fd (sched.cur_thread.spec (L := L) s1)).symm.trans hcur)
  obtain ⟨xs, k, hks, hx⟩ := H1.scr.sc sc hc
  have hD := decodeUnbind_eqA hks (show xs.scTcb ≠ some σ.curThread from by
    rw [hx.tcb, ← scTcbA_eqSc, H1.sch.curThread, hct1]
    by_cases e : L.mem s1 (scTcbA sc) = 0#u64
    · rw [e, optRefS_zero]
      simp
    · rw [optRefS_ne e]
      exact fun h => hne (specPtr_inj (Option.some.inj h))) hl caps
  rw [sc_decode_unbind_eqA htSc he hcur (eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s1 sc)) hne]
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA H1 hst1 hct hkc hr (ts := .restart) rfl hv) ?_
  rintro s2 ⟨σ2, hR, H2, hst2, hk2, w1⟩
  have hsc2 := (restart_objectA hkc hk2 (q := scNameA m sc) (o := .schedContext xs k) (fun _ e => by cases e)).2 hks
  obtain ⟨y, k₂, hks2, hx2⟩ := H2.scr.sc sc hc
  rw [hsc2] at hks2
  cases hks2
  have ht2 : L.mem s2 (scTcbA sc) = L.mem s1 (scTcbA sc) := by
    apply scOpt_injA
    rw [scTcbA_eqSc, ← hx2.tcb, hx.tcb]
  have hn2 : L.mem s2 (scWA sc 40#u64) = L.mem s1 (scWA sc 40#u64) :=
    scOpt_injA (hx2.ntfn.symm.trans hx.ntfn)
  have hp2 : L.mem s2 (scReplyA sc) = L.mem s1 (scReplyA sc) := by
    rw [scReplyA_eqS]
    exact scOpt_injA (hx2.reply.symm.trans hx.reply)
  have hct2 : L.curW s2 = L.curW s1 := by
    apply specPtr_inj
    rw [← H2.sch.curThread, ← H1.sch.curThread, ← H2.sch.cur, ← H1.sch.cur]
  have hsz : SSzA σ σ2 := fun p x n h =>
    ⟨x, (restart_objectA hkc hk2 (fun _ e => by cases e)).1 h⟩
  have hb2 : ∀ u, L.mem s2 (scTcbA sc) = u → u ≠ 0#u64 → u ∈ Z.T ∧
      L.mem s2 (scA u) = sc ∧ L.mem s2 (affA u) = L.cpu s2 ∧ L.mem s2 (wa u 3664#u64) = 0#u64 := by
    intro u h1 h0'
    have e : L.mem s1 (scTcbA sc) = u := ht2.symm.trans h1
    obtain ⟨hu, hsc, hon, hvc⟩ := hbind u e h0'
    refine ⟨hu, ?_, by rw [H1.aff_eq H2 hu hu, H1.cpu_eq H2]; exact hon,
      (restart_vcpu_wordA H1 hu hct w1).trans hvc⟩
    obtain ⟨xu, hk1u, hS⟩ := H1.sch.tcb u hu
    obtain ⟨yu, hk2u, hS'⟩ := H2.sch.tcb u hu
    have hneU : specPtr u ≠ specPtr ct := fun p => hne (e.trans (specPtr_inj p))
    rw [hk2, updKSc_kheap, Function.update_of_ne hneU, hk1u] at hk2u
    cases hk2u
    have h := hS'.symm.trans (hS.trans (congrArg (optScA m) hsc))
    unfold optScA at h
    rw [if_neg h0] at h
    by_cases hz : L.mem s2 (scA u) = 0#u64
    · rw [if_pos hz] at h
      cases h
    · rw [if_neg hz] at h
      exact scRenA_inj m (H2.sch.scOff _ (H2.rest.scMem u hu hz)) (H1.sch.scOff _ hc) (Option.some.inj h)
  have hrun := sc_unbind_invokeA (ar := ar) H2 hst2 a1 hc h0 hni (by rwa [ht2, hct2, hct1]) hb2
    (by
      dsimp only
      rw [hn2]
      intro e
      obtain ⟨⟨x, hk⟩, hal, hout⟩ := hn e
      exact ⟨⟨x, (restart_objectA hkc hk2 (fun _ e => by cases e)).2 hk⟩, hal,
        fun h => hout (scRead_back_szA w1.1 hsz h)⟩)
    (fun x n hx r hr => by
      have hx0 := (restart_objectA hkc hk2 (fun _ e => by cases e)).1 hx
      obtain ⟨xr, hk⟩ := hkr x n hx0 r hr
      exact ⟨xr, (restart_objectA hkc hk2 (fun _ e => by cases e)).2 hk⟩)
    (by
      rw [hp2]
      intro e
      exact ⟨(hrr e).1, fun h => (hrr e).2 (scRead_back_szA w1.1 hsz h)⟩)
  obtain ⟨⟨sf, af⟩, hF, hAf, σ', Q', R', hI, H', w, -⟩ := spec_ex_fd hrun
  obtain ⟨⟨s3, a3⟩, hU, hRest⟩ := bind_eq_ok hF
  obtain ⟨s4, hN, hReply⟩ := bind_eq_ok hRest
  obtain ⟨s5, hRp, hOk⟩ := bind_eq_ok hReply
  have ho := ok_inj_ff hOk
  rcases Prod.mk.inj ho with ⟨rfl, rfl⟩
  rw [hU, bind_ok]
  change (do
    let u ← schedcontext.unbind_ntfn st s3 sc
    let v ← schedcontext.unbind_reply st u sc
    ok (core.result.Result.Ok (), v, a3)) ⦃ _ => _ ⦄
  rw [hN, bind_ok, hRp, bind_ok, WP.spec_ok]
  refine ⟨rfl, hAf, σ2, σ', Q', R', hD, hR, hI, H', ?_⟩
  have w02 := F0.wr.trans w1
  refine (w02.trans w).mono fun b h => ?_
  rcases h with (h | h | e) | h | e | e
  · exact Or.inl h
  · exact Or.inl (Or.inr (swr_ksb rfl F0.wr.1 h))
  · exact Or.inr (Or.inl e)
  · exact Or.inl (mwr_back rfl rfl hsz w02.1 h)
  · exact Or.inr (Or.inr (Or.inl (by rwa [hn2] at e)))
  · exact Or.inr (Or.inr (Or.inr (by rwa [hp2] at e)))

end

end

end Fl4ProofsA64.P3.Sched
