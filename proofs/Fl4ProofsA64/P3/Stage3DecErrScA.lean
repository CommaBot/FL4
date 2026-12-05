/-
P3 (aarch64, A64-P3 Lift 1b, batch a): **`DecErrSpecPA` for SchedControl caps**, from `cfg_decode_sched_controlA`.

The decoder's `Err` is the spec's `decodeFl4SchedControlInvocation` error (`ScCfgErrA` is `VsErrRelA`); the `Q` of the
refinement is `res.1 = .Ok ()` (FL4 returns `Ok` after the configure step), so no `Err` comes from there.

Named premises: [P] `ScCfgTimeAgreeA` (timer agreement), [J] `hsb` (a SchedContext cap's size is below 64); P0's
`ArchTotal`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrBaseA
import Fl4ProofsA64.P3.ScCfgDecodeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

set_option maxRecDepth 8000 in
/-- FL4's label number 36 is `SchedControlConfigureFlags`, and no other number is. -/
theorem labNA_scCfgA : ∀ n, n < 74 →
    (labNA n = .spec (.genInvocationLabel .schedControlConfigureFlags) → n = 36) := by
  decide

theorem labNA_scCfg36A : labNA 36 = .spec (.genInvocationLabel .schedControlConfigureFlags) := by
  decide

/-- **The label hypothesis of `cfg_decode_sched_controlA`** at the word `fl4DecodeInvocation` passes on. -/
theorem scCfg_labelA (lbl : U64) :
    genInvocationType (specLabelWord (fl4LabelOf lbl.bv)) = .schedControlConfigureFlags ↔
      lbl = fl4_abi.label.SchedControlConfigureFlags := by
  rw [genIff_labelA _ (by decide) 36 (by decide) labNA_scCfg36A labNA_scCfgA, u64_eq_iffA,
    Fl4ProofsA64.P0.Consts.fl4_abi.label.SchedControlConfigureFlags.val_eq]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`DecErrSpecPA` for SchedControl caps** (module docstring). -/
theorem DecErrSpecPA.schedCtl (hA : P0.ArchTotal ar) (hT : ScCfgTimeAgreeA ar a)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hsb : ∀ x0 : U64, x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb → sb.val < 64)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr SchedCtlCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hP hlab hsl hcr hok hab hbv
    gmi ggc glb gex gmrs
  obtain ⟨cpu, hc⟩ : ∃ cpu, capA st s r1.slot = .SchedControl cpu := by
    revert hP
    generalize capA st s r1.slot = c0
    intro h
    cases c0 <;> first | exact ⟨_, rfl⟩ | exact h.elim
  rw [hc] at hcr
  have hc2 : c = .schedControlCap := hcr.2.symm
  subst hc2
  obtain ⟨-, argsU, hargsE, hlen, hargsU⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  have hdc : schedcontext.decode_sched_control st ar s a info.label cpu (msgLenA info buf) buf e =
      ok (.Err x, s', a') := by
    rw [hc] at hd
    simpa only [syscall.decode_invocation, cur_thread_ok, bind_ok, Bool.false_eq_true, ↓reduceIte] using hd
  have hex := hok.rel1 J.j.1.place
  have hl : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedControlConfigureFlags ↔
      info.label = fl4_abi.label.SchedControlConfigureFlags := by
    rw [hlab]; exact scCfg_labelA info.label
  have K := cfg_decode_sched_controlA (st := st) (ar := ar) Z.th s a hT σ info.label
    (specLabelWord (fl4LabelOf mi.miLabel)) hl cpu (msgLenA info buf) buf (L.curW s) (cur_thread_ok s) argsU hlen
    hargsU e (exAtA e 0) (exAtA_idx0 e) (excaps.map Prod.fst) hex (hsb _) (fun _ res => res.1 = .Ok ()) ?_
  · rw [hdc, WP.spec_ok] at K
    rcases K with ⟨e0, e', hres, hrun, hrel⟩ | ⟨inv, -, hq⟩
    · obtain ⟨h1, -, -⟩ := Prod.mk.inj hres
      have hx : x = e0 := by injection h1
      have hrel' : VsErrRelA x e' := by rw [hx]; exact hrel
      obtain ⟨e2, hxe⟩ := sys_of_vsErrRelA hrel'
      refine ⟨e2, e', hxe, hrel', ?_⟩
      have hd' : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
          (Fl4SpecA64.toBl cptr.bv) sl .schedControlCap excaps buffer =
          Fl4Spec.NonDetE.liftME Fl4Invocation.invokeSchedControl
            (decodeFl4SchedControlInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel))
              (argsU.map UScalar.bv) (excaps.map Prod.fst)) := rfl
      rw [hd', run_liftME_errA hrun]
      exact Set.mem_singleton _
    · cases hq
  · intro p sb bu pu er bd fl budget period _ _ _ _ _ _ _ _ _ _ _ _
    have hS : P0.StoreTotal st := L.total
    step*
    all_goals first | rfl | (simp only [WP.spec_ok]; done) | (trace_state; done)

end

end

end Fl4ProofsA64.P3.ReplyErr
