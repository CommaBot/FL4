/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, the deletion premise bundle is satisfiable**: `RdCtxX` holds for the witness policy
`wAagSX` with the loop invariant `xwdel_K` (every slot holds a null cap or the untyped cap `xwu_cap`, the running context is `xwp_s1`).
Scope: under `xwdel_K` the finaliser returns null and no state is changed by it, so the clauses about Zombies (`good` of a `reduceZombie`
call, `setCap`) and about the object finalisers' premises (`pre`, `irq`) hold because their guards are false; they are **not**
witnessed. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRevokeX
import Fl4Proofs.P4.AcUtKeep
import Fl4Proofs.P4.AcUtIVE
import Fl4Proofs.P4.ConfUtResetX
import Fl4Proofs.P4.ConfWitUtX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

/-- A cap with nothing to finalise. -/
def XwdelQuiet (c : Cap) : Prop := c = .nullCap ∨ c = xwu_cap

/-- The loop invariant of the witness. -/
def xwdel_K (σ : State DetExt) : Prop := (∀ slot cap, capsOfState σ slot = some cap → XwdelQuiet cap) ∧ σ.curSc = xwp_s1

theorem xwdel_notFinal {c : Cap} (h : XwdelQuiet c) (σ : State DetExt) : ¬ isFinalCap' c σ := by
  rintro ⟨cref, e⟩
  have hc : cref ∈ ({cref} : Set CslotPtr) := rfl
  rw [← e] at hc
  obtain ⟨c', -, ne⟩ := hc
  have z : genObjRefs c = ∅ := by
    rcases h with rfl | rfl <;> simp [xwu_cap, genObjRefs, objRefs, capIrqs, capIrqOpt, archGenRefs, archCapSetMap]
  exact ne (by rw [z, Set.empty_inter])

theorem xwdel_finalise {c : Cap} (h : XwdelQuiet c) (f : Bool) {σ : State DetExt} {x : (Cap × Cap) × State DetExt}
    (hx : x ∈ ((finaliseCap c f : SMonad DetExt (Cap × Cap)) σ).1) : x = ((.nullCap, .nullCap), σ) := by
  rcases h with rfl | rfl <;> exact pure_mem hx

theorem xwdel_emptySlot {σ : State DetExt} (hk : xwdel_K σ) {slot : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((emptySlot slot .nullCap : SMonad DetExt Unit) σ).1) : xwdel_K x.2 := by
  obtain ⟨cap, -, h'⟩ := emptySlot_decomp h
  rcases h' with ⟨-, e⟩ | ⟨-, s2, h2, hz⟩
  · rw [e]; exact hk
  rw [postCapDeletion_null] at hz
  rw [Set.mem_singleton_iff.mp hz]
  obtain ⟨p, cref⟩ := slot
  obtain ⟨ko, ko', hko, hu, e⟩ := setCap_mem h2
  have es : s2 = updHeap (emS σ (p, cref)) p ko' := (Prod.mk.inj e).2
  refine ⟨fun ptr c hc => ?_, by rw [es]; exact hk.2⟩
  change capsOfState s2 ptr = some c at hc
  rw [es, capsOfState_updHeap] at hc
  split_ifs at hc with hp
  · rcases hu.capOf_cases hc with ⟨-, rfl⟩ | hold
    · exact Or.inl rfl
    · refine hk.1 (p, ptr.2) c ?_
      show (match σ.kheap p with | some ko => capOf ko ptr.2 | none => none) = some c
      rw [show σ.kheap p = some ko from hko]; exact hold
  · exact hk.1 ptr c hc

/-- A `finaliseSlot` call under `xwdel_K` returns "removable" and changes nothing. -/
theorem xwdel_finSlot {σ : State DetExt} (hk : xwdel_K σ) {slot : CslotPtr} {ex : Bool} {y : Except Unit (Bool × Cap) × State DetExt}
    (hy : y ∈ ((recDel (.finaliseSlotCall slot ex)).run σ).1) : y = (.ok (true, .nullCap), σ) := by
  have h := (lfp_unfoldX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.finaliseSlotCall slot ex) σ).1 hy
  change y ∈ ((recDelF recDel (.finaliseSlotCall slot ex)).run σ).1 at h
  simp only [recDelF, withoutPreemption] at h
  rcases bindE_mem h with ⟨cap, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
  swap
  · exact (liftE_err h1).elim
  obtain ⟨hc, e1⟩ := getCap_memC (liftE_okD h1)
  obtain rfl : s1 = σ := e1
  have q := hk.1 slot cap hc
  split_ifs at hx1 with hn
  · exact returnOkE_mem hx1
  rcases bindE_mem hx1 with ⟨fin, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
  swap
  · exact (liftE_err h2).elim
  obtain ⟨-, es2⟩ := Prod.mk.inj (show (fin, s2) = (decide (isFinalCap' cap s1), s1) from liftE_okD h2)
  rw [es2] at hx2
  rcases bindE_mem hx2 with ⟨res, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
  swap
  · exact (liftE_err h3).elim
  obtain ⟨er, es3⟩ := Prod.mk.inj (xwdel_finalise q _ (liftE_okD h3))
  rw [er, es3] at hx3
  dsimp only at hx3
  rw [if_pos (show capRemoveable .nullCap slot from trivial)] at hx3
  exact returnOkE_mem hx3

/-- **`RdCtxX` is satisfiable.** -/
theorem xwdel_ctx : RdCtxX wAagSX xwdel_K where
  wf := xwp_wfNI
  good := by
    intro c σ y hy hp hk hpre hz
    cases c with
    | finaliseSlotCall slot ex =>
      rw [xwdel_finSlot hk hy]
      exact ⟨⟨hp, hk⟩, fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
    | cTEDeleteCall slot ex =>
      have h := (lfp_unfoldX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.cTEDeleteCall slot ex) σ).1 hy
      change y ∈ ((recDelF recDel (.cTEDeleteCall slot ex)).run σ).1 at h
      simp only [recDelF, withoutPreemption] at h
      rcases bindE_mem h with ⟨a, s1, h1, hx1⟩ | ⟨e, s1, h1, -⟩
      swap
      · cases (Prod.mk.inj (xwdel_finSlot hk h1)).1
      obtain ⟨ea, es⟩ := Prod.mk.inj (xwdel_finSlot hk h1)
      obtain rfl := Except.ok.inj ea
      rw [es] at hx1
      dsimp only at hx1
      rcases bindE_mem hx1 with ⟨u, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
      swap
      · exact (liftE_err h2).elim
      rw [returnOkE_mem hx2]
      refine ⟨?_, trivial⟩
      rcases when_memS (liftE_okD h2) with ⟨-, hm⟩ | ⟨-, e⟩
      · exact ⟨(emptySlot_fin hp hpre ⟨fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩ hm).2, xwdel_emptySlot hk hm⟩
      · obtain ⟨-, es2⟩ := Prod.mk.inj e
        change PasRefined wAagSX s2 ∧ xwdel_K s2
        rw [es2]; exact ⟨hp, hk⟩
    | reduceZombieCall z slot ex =>
      have h := (lfp_unfoldX (fun r c => recDelF r c) (fun f g h i s => recDelF_mono h i s) (.reduceZombieCall z slot ex) σ).1 hy
      change y ∈ ((recDelF recDel (.reduceZombieCall z slot ex)).run σ).1 at h
      rcases hk.1 slot z (hz z slot ex rfl) with rfl | rfl <;> simp only [xwu_cap, recDelF] at h <;> exact (liftE_fail h).elim
  fin := by
    intro cap σ slot hp hk _ hc _ x hx
    rw [xwdel_finalise (hk.1 slot cap hc) _ hx]
    exact ⟨hp, hk, Or.inl rfl, CapPolicyOk.nullCap σ slot.1⟩
  setCap := by
    intro cap σ slot _ hk hc _ x hx hrm
    rw [xwdel_finalise (hk.1 slot cap hc) _ hx] at hrm
    exact absurd (show capRemoveable .nullCap slot from trivial) hrm
  pp := by
    intro σ y hp hk h
    refine ⟨(preemptionPoint_pive (aag := wAagSX) σ hp y h).2, ?_, preemptionPoint_curSc _ σ hk.2 y h⟩
    have e : y.2.kheap = σ.kheap :=
      preemptionPoint_kve (K := fun τ : State DetExt => τ.kheap = σ.kheap) (fun _ _ h1 _ h2 => h1.trans h2) σ rfl y h
    intro slot cap hc
    exact hk.1 slot cap (by unfold capsOfState at hc ⊢; rw [← e]; exact hc)
  finAgree := by
    intro s t _ _ _ ks kt ptr c _ hc
    have q := ks.1 ptr c hc
    exact iff_of_false (xwdel_notFinal q s) (xwdel_notFinal q t)
  curSc := by
    intro σ _ hk
    rw [hk.2]
    exact canRead_of_owned (xwp_lo (by decide))
  pre := by
    intro σ cap slot _ hk hc _
    rcases hk.1 slot cap hc with rfl | rfl <;> exact trivial
  irq := by
    intro s t i slot _ _ ks _ hc _
    rcases ks.1 slot _ hc with h | h <;> cases h

end

end Fl4Proofs.P4
