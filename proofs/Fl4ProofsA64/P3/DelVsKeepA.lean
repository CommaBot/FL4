/-
P3 (AArch64, delete hooks W1): **what a VSpace word write keeps**, for the premises of `JStage3TA.of_vsWrite`.

* **`JStage3TA.vsW_osKeepA`**: no `OS` slot word is written.
* **`JStage3TA.j5_vsWriteA`**: the concrete J5 slot (`J5A`: CDT ghost, IRQ handlers, slot sets) at the new state, any
  hardware root and spec state: the `j5` premise of the lift.

The write set is any set of `VsR` words, given as for `of_vsWrite`. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3VsWriteTA
import Fl4ProofsA64.P3.Stage3J5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section zeroTy
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {s s' : S}

/-- **A step that keeps or zeroes every reachable VSpace word keeps the narrowed typing and shrinks the reachable
set** (the ASID table may lose pools: `PoolSet` shrinks; `utVsTyR_keepA` is the case of an equal `PoolSet`). -/
theorem utVsZero_keepA (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (hk : L.ksb s' = L.ksb s)
    (k : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s s') :
    VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' ∧ utVsPtA st Pp Tb Lv s' ⊆ utVsPtA st Pp Tb Lv s := by
  have hP : PoolSet st Pp s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_left
  have hT : VsRt st (PoolSet st Pp s) ∅ Tb Lv s ⊆ utVsPtA st Pp Tb Lv s := Set.subset_union_right
  have old' : VsTy st (L.ksb s) (PoolSet st Pp s) (VsRt st (PoolSet st Pp s) ∅ Tb Lv s) Lv s' :=
    h.sub.keepZ hP hT k
  -- the entry words are kept or zero
  have ent : ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → o.val % 8 = 0 →
      L.mem s' (wa (L.ksb s) o) = L.mem s (wa (L.ksb s) o) ∨ L.mem s' (wa (L.ksb s) o) = 0#u64 :=
    fun o h1 h2 h8 => k _ (Or.inr ⟨o, h1, h2, h8, rfl⟩)
  have hps : PoolSet st Pp s' ⊆ PoolSet st Pp s := by
    rintro p ⟨hp, o, h1, h2, h8, hm, hn⟩
    rw [hk] at hm
    rcases ent o h1 h2 h8 with e | e
    · exact ⟨hp, o, h1, h2, h8, e.symm.trans hm, hn⟩
    · exact absurd (hm.symm.trans e) hn
  have reach : ∀ p, VsReach st (PoolSet st Pp s') ∅ Lv s' p → VsReach st (PoolSet st Pp s) ∅ Lv s p := by
    intro p hr
    induction hr with
    | hr hR => exact .hr hR
    | @root0 q o hq ho h8 hne h0 =>
      have hqS := hps hq
      rcases k _ (Or.inl ⟨q, hP hqS, o, ho, h8, rfl⟩) with e | e
      · rw [e] at hne h0 ⊢; exact .root0 hqS ho h8 hne h0
      · exact absurd e hne
    | @root2 q o hq ho h8 h2 =>
      have hqS := hps hq
      have hne : L.mem s' (wa q o) ≠ 0#u64 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
      rcases k _ (Or.inl ⟨q, hP hqS, o, ho, h8, rfl⟩) with e | e
      · rw [e] at h2 ⊢; exact .root2 hqS ho h8 h2
      · exact absurd e hne
    | @step q o _ hl ho h8 h3 ih =>
      have hqR : q ∈ VsRt st (PoolSet st Pp s) ∅ Tb Lv s := ⟨(h.sub.reach (Set.empty_subset _) ih).1, ih⟩
      rcases k _ (Or.inl ⟨q, hT hqR, o, ho, h8, rfl⟩) with e | e
      · rw [e] at h3 ⊢; exact .step ih hl ho h8 h3
      · rw [e] at h3; exact absurd h3 (by decide)
  rw [hk]
  refine ⟨⟨fun o h1 h2 h8 hne => ?_, fun p hp o ho h8 hne => ?_, fun p hp hr hl o ho h8 h3 => ?_⟩, ?_⟩
  · rcases ent o h1 h2 h8 with e | e
    · rw [e] at hne ⊢
      exact ⟨(h.tbl o h1 h2 h8 hne).1, o, h1, h2, h8, by rw [hk]; exact e, hne⟩
    · exact absurd e hne
  · have hpS := hps hp
    obtain ⟨a, b⟩ := old'.pool p hpS o ho h8 hne
    exact ⟨fun h0 => by obtain ⟨c, d⟩ := a h0; exact ⟨c.1, d⟩, fun h2 => by obtain ⟨c, d⟩ := b h2; exact ⟨c.1, d⟩⟩
  · have hpR : p ∈ VsRt st (PoolSet st Pp s) ∅ Tb Lv s := ⟨hp, reach p hr⟩
    obtain ⟨a, b⟩ := old'.desc p hpR hl o ho h8 h3
    exact ⟨a.1, b⟩
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inl (hps hp)
    · exact Or.inr ⟨hp.1, reach p hp.2⟩

/-- `UtVsOkA` across such a step. -/
theorem utVsOk_zeroA {H : Heap} {OS V : Set U64} (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s)
    (hk : L.ksb s' = L.ksb s) (k : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s s')
    (o : UtVsOkA st H OS V Pp Tb Lv s) : UtVsOkA st H OS V Pp Tb Lv s' := by
  unfold UtVsOkA at o ⊢
  rw [hk]
  exact vrOK_monoPtA o (utVsZero_keepA h hk k).2

end zeroTy

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState} {P : U64 → Prop}

/-- No `OS` slot word is written. -/
theorem JStage3TA.vsW_osKeepA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st Rj) s a σ m)
    (w : WritesIn st s s' P)
    (hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b) : OSKeep st OS s s' := by
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
  intro y hy
  have al0 := J.ent.os.al0 hy
  have hfit := J.ent.os.fit y hy
  have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
    intro o o1 o2
    have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact w.mem_eq (J.ent.os.al hy o1 o2)
      (fun h => vr.os _ (hP Pt Ub vr link _ h) ⟨y, hy, by omega, by omega⟩)
  have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
    key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩

/-- **The `j5` premise of `of_vsWrite` at the concrete slot `J5A`.** -/
theorem JStage3TA.j5_vsWriteA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st Rj) s a σ m)
    (w : WritesIn st s s' P)
    (hP : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ p, SchedPageA st Z OS s p → p ∈ Pt) → ∀ b, P b → VsR (L.ksb s) Pt b)
    (hw : HwRootA) (σ' : Fl4SpecA64.State Unit) : J5A st { Z with hw := hw } H OS s' σ' m := by
  have osk := J.vsW_osKeepA w hP
  obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
  obtain ⟨⟨mdb, irq, act⟩, sub, nul⟩ := J.j5
  have tr := J.j.1.cdt.tree
  have osk' : OSKeep st {a | IsSlotA Z.th a} s s' := fun y hy => osk y (sub y hy)
  have hk : L.ksb s' = L.ksb s := w.1
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
  have irqW : ∀ i : U64, i.val < 5376 →
      L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) := by
    intro i hi
    have ho : (wa 224#u64 (core.num.U64.wrapping_mul i 8#u64)).val = 224 + 8 * i.val := by
      have h8 : (core.num.U64.wrapping_mul i 8#u64).val = 8 * i.val := by
        simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
      have e : (224#u64 : U64).val = 224 := rfl
      rw [wa_valm, h8, e]
      exact Nat.mod_eq_of_lt (by omega)
    have hv : (irqStAddrA (L.ksb s) i).val = (L.ksb s).val + (224 + 8 * i.val) := by
      unfold irqStAddrA
      rw [wa_valm, ho]; exact Nat.mod_eq_of_lt (by omega)
    have hkb := J.sr.toSchedSRN.ksb_al
    refine w.mem_eq (by unfold Aligned; rw [hv]; omega) (fun h => ?_)
    exact vr.ks _ (hP Pt Ub vr link _ h) _ (by rw [ho]; omega) rfl
  exact ⟨⟨MdbInvA.keepO tr.lk tr.tree mdb osk', irq.keepO tr.lk osk', act.keepO tr.lk osk' hk irqW⟩, sub,
    fun y hy hn => (osk.capA hy).trans (nul y hy hn)⟩

end

end

end Fl4ProofsA64.P3
