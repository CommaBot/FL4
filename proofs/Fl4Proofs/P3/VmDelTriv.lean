/-
P3 (line mmuAD, gen 42b59, the Architect's order 02:11Z item 7b and ruling 04:32Z): **a non-final object cap's
finalisation at the record `VmEptDelSt`** — P3/DelW's `FinObjHypWRcZG finaliseCapVF` post (P3/VmDelFin's `FinPostVE`)
for a non-final cap but a frame, an IO port or a mapped EPT cap (P3/XTopJointWJLFin's native `jFin_nonfinalLO` at the
record): FL4 and the spec do nothing (P3/DelObj's `fin_idle`).

* **`mem_finaliseCapVF_nonfinal`**: on such a cap `finaliseCapVF … false` has `finaliseCap … false`'s idle outcome (a
  `Vcpu` cap: P3/EptDelVcpu's `finCapVF_vcpu_false`; a thread cap: no detach; every other cap is unhooked,
  P3/VirtF13's `finaliseCapVF_eq`).
* **`rdThrVE_nonfinal`** (the ruling's twin fact, standalone): a non-final `Thread t` cap at a slot has a twin
  `y ≠ x` holding `Thread t` (P3/XTopJointDel's `other_key`: the twin has the same `okey`).
* **`VmEptDelSt.finNonfinL`**: the finalisation, by P3/VmDelFin's `finLiftR` at the state itself; `RdLX` by
  P3/XTopJointWJLFin's `JAtZB.rdLX_key` (the twin's cover and key), `RdVcpuVE`'s twin and `RdThrVE` by the twin's
  `okey`; the state kept (for P3/VmDelIrq's node `delete_one`).

* **`postHypVE`** (P3/DelW's `PostDelHypW` at the record, the order's `post`): an IRQ handler or IO-port cleanup cap's
  `post_cap_deletion`, P3/EptDelIo's `VmEptState.postIrqK` / `postIoK`, `NoSwitch`, `SpecGlob` and `PPR0` across the
  spec's `KsStep`. From `ARMask` [P] and the platform's `mask_irq` / `irq_free` totality (as P3/XTopJointWJLPP's
  `jPostDelHypL`).

No named premise. New file (root import after P3/VmDelEmpty).
-/
import Fl4Proofs.P3.VmDelEmpty
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-- **`finaliseCapVF … false` of a non-final cap but a frame, an IO port or a mapped EPT cap has `finaliseCap`'s idle
outcome** (module docstring). -/
theorem mem_finaliseCapVF_nonfinal {c : capability.Cap} (hfi : ¬ FrIoK c)
    (hE : ∀ p l a v, c ≠ .Ept p l true a v) {σ : Fl4Spec.State Unit}
    (h : ((absCap .Null, absCap .Null), σ) ∈ (Fl4Spec.finaliseCap (Z := Unit) (absCap c) false σ).1) :
    ((absCap .Null, absCap .Null), σ) ∈ (Fl4Spec.finaliseCapVF (Z := Unit) (absCap c) false σ).1 := by
  by_cases hh : Fl4Spec.FinaliseHooked (absCap c)
  · cases c with
    | Vcpu v => exact finCapVF_vcpu_false v σ
    | Thread t => exact mem_bind_nd (x := ((), σ)) (Set.mem_singleton _) h
    | Ept p l m a v =>
      cases m
      · simp [absCap, Fl4Spec.FinaliseHooked] at hh
      · exact absurd rfl (hE p l a v)
    | Frame _ _ _ _ _ _ _ _ => exact absurd (Or.inl rfl) hfi
    | IoPort f l o => exact absurd (Or.inr ⟨f, l, o, rfl⟩) hfi
    | _ => simp [absCap, Fl4Spec.FinaliseHooked] at hh
  · rw [VirtF13.finaliseCapVF_eq _ _ hh]; exact h

/-- `okey` names a thread cap's or a `Vcpu` cap's object exactly. -/
theorem okey_eq_thread {d : capability.Cap} {t : U64} (h : okey d = okey (.Thread t)) : d = .Thread t := by
  cases d <;> simp_all [okey]

theorem okey_eq_vcpu {d : capability.Cap} {v : U64} (h : okey d = okey (.Vcpu v)) : d = .Vcpu v := by
  cases d <;> simp_all [okey]

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **The ruling's twin fact** (module docstring): a non-final thread cap at a slot has a twin. -/
theorem rdThrVE_nonfinal {th : TypedHeap} (hP : Placed th) {s : S} {a : A} {σ : Fl4Spec.State Unit}
    {G : MdbGhost} (hDS : DState (L := L) th s σ G) {sl : Fl4Spec.CslotPtr} (hA : AbsSlot th sl)
    (hfin : ∀ t, capV (L.mem s) (cslotAddr sl) = .Thread t → ¬ Fl4Spec.isFinalCap' (absCap (.Thread t)) σ) :
    RdThrVE (L := L) (A := A) th s a σ G (cslotAddr sl) := by
  intro t ht
  obtain ⟨y, hy, hne, hky⟩ := other_key hP hDS hA ht trivial rfl (hfin t ht)
  exact ⟨y, hne, ((hDS.1.2.2.1.members y).1 hy).1, okey_eq_thread hky⟩

variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **A non-final object cap's finalisation at the record** (module docstring), but a frame's, an IO port's or a
mapped EPT cap's: nothing done, the state kept. -/
theorem VmEptDelSt.finNonfinL [Fl4Proofs.P1.PlainStore st] {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {c : capability.Cap}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hk : FinObjKind c) (hfi : ¬ FrIoK c)
    (hE : ∀ p l a' v, c ≠ .Ept p l true a' v) (hfin : ¬ Fl4Spec.isFinalCap' (absCap c) σ) :
    objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r ∧ r = ((.Null, .Null), s, a) ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hP : Placed Z.th := B.xtop.rel.1
  have hcv := capV_of_capAt hc
  have hf : isFrame c = false := by
    cases h : isFrame c
    · rfl
    · exact absurd (Or.inl h) hfi
  have hio : ∀ f l o, c ≠ .IoPort f l o := fun f l o e => hfi (Or.inr ⟨f, l, o, e⟩)
  have ed : decide (Fl4Spec.isFinalCap' (absCap c) σ) = false := decide_eq_false hfin
  obtain ⟨cl, he, hmem, -, hrem, hnio⟩ := fin_idle (st := st) (L := L) arI s a σ c hk false (by
    rintro (⟨h | ⟨f, l, o, e, -⟩, -⟩ | ⟨p, sz, r, d, ep, asid, va, e⟩)
    · cases h
    · exact hio _ _ _ e
    · subst e; simp [isFrame] at hf)
  have hcl0 : cl = .Null := hnio (fun f l e => hio f l 0#u64 e)
  subst hcl0
  obtain ⟨y, hy, hne, hky⟩ := other_key hP hDS hAs hcv hk hf hfin
  have hyS : IsSlot Z.th y := ((hDS.1.2.2.1.members y).1 hy).1
  rw [ed, he, WP.spec_ok]
  refine ⟨J.finLiftR arI hkb hAs hc (by rw [ed]; exact hrem) rfl trivial trivial
    (by rw [ed]; exact mem_finaliseCapVF_nonfinal hfi hE hmem) J.st (SlotsSame.refl _ _) rfl J.pp
    (B.rdLX_key arI B.live.1 hDS hcv hk hy hne hky)
    ⟨fun p l a' v h _ => absurd (hcv.symm.trans h) (hE p l a' v),
      fun p l a' v h _ => absurd (hcv.symm.trans h) (hE p l a' v)⟩
    (fun v e _ => by subst e; exact ⟨y, hyS, hne, okey_eq_vcpu hky⟩)
    (fun t e => by subst e; exact ⟨y, hne, hyS, okey_eq_thread hky⟩), rfl⟩

set_option maxHeartbeats 4000000 in
/-- **A cleanup cap's `post_cap_deletion` keeps `WVE`** (P3/DelW's `PostDelHypW` at the record; module docstring). -/
theorem postHypVE (hAM : ARMask arI AR)
    (hmask : ∀ (a : A) (irq : U64) (b : Bool), ∃ a', arI.mask_irq a irq b = ok a')
    (hfree : ∀ (a : A) (irq : U64), ∃ a', arI.irq_free a irq = ok a') (Z : XSets) (H : P1.Heap) (Cs : Set U64)
    (kb : U64) : PostDelHypW (L := L) arI (WVE (L := L) arI AR Z H Cs kb) Z.th := by
  intro s a σ G cl hDS ⟨V, X, XL, Vv, Ac, Lst, D, J, hkb⟩ hcl hcln hclw
  have hK : ∀ σ' : Fl4Spec.State Unit, KsStep σ σ' → Vs.NoSwitch σ' ∧ SpecGlob σ' ∧ PPR0 σ' := fun σ' hO =>
    ⟨fun u e => J.ns u (by rw [← hO.act]; exact e), J.sg.of_eq hO.kh hO.inode hO.idle, J.pp.of_ppk (PPK.of_ksStep hO)⟩
  cases cl <;> simp only [CleanCap] at hcl
  · exact absurd rfl hcln
  · refine WP.spec_mono (VmEptState.postIrqK hAM hmask hfree J.st hclw) ?_
    rintro r ⟨hSS, hks, σ', hm, hCR, hO, Ac', Lst', J'⟩
    obtain ⟨h1, h2, h3⟩ := hK σ' hO
    exact ⟨hSS, σ', hm, hCR, V, X, XL, Vv, Ac', Lst', D, ⟨J', h1, h2, h3⟩, hks.trans hkb⟩
  · have ⟨_, hl, hfl⟩ := hclw
    refine WP.spec_mono (VmEptState.postIoK J.st hfl hl) ?_
    rintro r ⟨hSS, hks, σ', hm, hCR, hO, Ac', Lst', J'⟩
    obtain ⟨h1, h2, h3⟩ := hK σ' hO
    exact ⟨hSS, σ', hm, hCR, V, X, XL, Vv, Ac', Lst', D, ⟨J', h1, h2, h3⟩, hks.trans hkb⟩

end

end

end Fl4Proofs.P3
