/-
P1 (aarch64, gen 93): **the revoke loop keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-29 00:42Z, item 2).

* **`DelQ … I Is s0 s`** (record): the deletion tops' state facts at `s` — `JV` from the revoke's start `s0`, the typing
  `Ty`, `SysL`, `SymL`, the domain class `DomQ`, the idle word `I` and its `SC` field `Is`, `IrqN`. MdbLiveW's
  generalised tops return all of it (gen 93: their posts carry `DomQ`, the idle facts, `IrqN` and `IrqK`).
* **`same_region_null`**, **`cdt.is_mdb_parent_of.null`**: no cap is the MDB parent of a `Null` slot
  (objects.rs `same_region_as` has no `Null` arm on the right; cdt.rs:106–112).
* Steps: **`cdt.delete.delQ`** (MdbLiveW's `zqIGTsysL` on a `DelQ` state: the deleted slot in `OS`, off the IRQ node,
  `XQ` from the domain), **`sched.preemption_point.delQ`** (QueueZombieQ's `ztailQT` facts: `OSKeep`, idle word, `SC`
  fields, `VsKeep`; `SysL` through `DelS.fieldL`'s `pre`).
* (gen 94, ruling item 1) **The IRQ-node slot's deletion**: **`zl_irqNt`** / **`zq_irqNt`** (a notification or `Null`
  is a leaf of every domain class), **`IrqN.emp`** / **`IrqK.emp`** (one IRQ-node slot emptied, the other `OS` caps
  kept); **`cdt.finalise_slot_immediate.irqME`** (one round: `Null` exits, a notification is finalised to
  `(Null, Null)` by QueueZombieV's `finL` and is removable; `finXQG` and the field's `fin` for the facts),
  **`cdt.delete.irqME`** (then `empty_slot`; the facts of QueueZombieQ's `cdt.delete.zqIGTMEQ`, without its
  `¬ IslN`), **`cdt.delete.irqQ`** (on a `DelQ` state, field MdbLiveW's `DelS.fieldL`). An IRQ-node slot holds only a
  notification or `Null` (`IrqN`), never a container or a `Zombie`, so its deletion is one round.
* Top **`cdt.revoke.delQ`**: `cdt.revoke` of an `OS` slot from a `DelQ` state keeps `DelQ` (so `SysL ∧ SymL`) — the
  loop by `loop.spec_decr_nat` as QueueDelVsB's `cdt.revoke.cur0`; each child `next` (a non-null `NEXT` link) is an
  `OS` slot (`MdbS.lnk`); an IRQ-node child (`SetIRQHandler` inserts the notification cap into the IRQ node as a child
  of the invoked slot, interrupt.rs:81–83) is deleted by `cdt.delete.irqQ`, any other child by `cdt.delete.delQ`
  (in the domain, `XQ` by `DomQ`). (gen 94: the gen-93 restriction `IrqZ` — every IRQ-node slot `Null` at the start
  — is dropped, with `IrqZ` / `IrqZ.of_k` / `IrqZ.not_isl`.)
* (gen 145) **`cdt.revoke.gen`**: the revoke loop with an extra predicate `Pr` carried by each child's deletion and
  each preemption point from a `DelQ` state (MdbRvPool's pool carry); `cdt.revoke.delQ` is now its `Pr := True`
  instance (body changed, statement unchanged).

Named premises: none. **Case fact (reported)** of `cdt.revoke.delQ`:
* **`hDall`**: the deletion domain `D` holds every `OS` slot off the IRQ node (with `DelS.irq`'s `IrqOK`, `D` is
  exactly `OS` minus the IRQ node), so `DomQ` gives every child's `XQ`. State-free; the price is `DomQ` over all of
  them at the revoke's start (every cap of a non-IRQ `OS` slot in the class `ZQ`). Gen 94 (ruling item 2): this
  `DomQ` was not derivable from `SysL` — `ZQ`'s old `ObjOut Fp` clause fails at reachable states (a CNode whose slot 0
  holds a frame cap; handoff §98). Gen 100: `ZQ` is over `BufS H.tcbs` (QueueZombieQ); deriving `DomQ` from `SysL`
  still needs the idle-thread / idle-SC / `IoPort` cap exclusion (handoff §104).
-/
import Fl4ProofsA64.P1.MdbLiveX
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat}

/-! ## The loop's state facts -/

/-- **The deletion tops' state facts** (module docstring). -/
structure DelQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS D Vc Ub Ac : Set U64)
    (K : capability.Cap → Prop) (Ty : S → Prop) (ia ie : Nat) (I Is : U64) (s0 s : S) : Prop where
  jv : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s
  ty : Ty s
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  dom : DomQ st K Vc D H.scs H.tcbs I Is s
  idle : L.idleW s = I
  isc : L.mem s (scA I) = Is
  irq : IrqN st (L.ksb s0) s

/-! ## No cap is the parent of a `Null` slot -/

theorem same_region_null (c : capability.Cap) : objects.same_region_as c .Null = ok false := by
  cases c <;> simp [objects.same_region_as, objects.cap_is_physical]

theorem cdt.is_mdb_parent_of.null {s : S} {x y : U64} (hy : obj.Slot.cap st y s = ok .Null) :
    cdt.is_mdb_parent_of st s x y ⦃ b => b = false ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.is_mdb_parent_of
  refine WP.spec_bind (P0.obj.Slot.revocable.p0 st x s hS) fun b1 _ => ?_
  split
  · obtain ⟨ca, hca⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st x s hS)
    rw [hca, bind_ok, hy, bind_ok, same_region_null, bind_ok]
    simp
  · exact (WP.spec_ok _).2 rfl

/-! ## Deleting an IRQ-node slot (gen 94) -/

/-- An IRQ-node cap (notification or `Null`) is a leaf. -/
theorem zl_irqNt {c : capability.Cap} (h : IrqNt c) : ZL c := by
  rcases h with ⟨n, b0, b1, b2, rfl⟩ | rfl
  exacts [Or.inr (Or.inr (Or.inl ⟨n, b0, b1, b2, rfl⟩)), zl_null]

/-- An IRQ-node cap is in every domain class. -/
theorem zq_irqNt {K : capability.Cap → Prop} {Vc D Scs T : Set U64} {I Is y : U64} {c : capability.Cap}
    (h : IrqNt c) : ZQ K Vc D Scs T I Is y c := by
  refine Or.inl ⟨Or.inl (Or.inl (Or.inl (zl_irqNt h))), ?_⟩
  rcases h with ⟨n, b0, b1, b2, rfl⟩ | rfl
  · rintro p' (⟨r, g, b, e⟩ | e | ⟨t', n', e⟩) <;> cases e
  · exact fun _ hp => (objptr_null hp).elim

/-- The IRQ-node slots after emptying one of them, the other `OS` caps kept: `IrqN`. -/
theorem IrqN.emp {D : Set U64} {kb x : U64} {s s' : S} (hIO : IrqOK OS D kb) (h : IrqN st kb s)
    (k : ∀ y ∈ OS, y ≠ x → obj.Slot.cap st y s' = obj.Slot.cap st y s) (hx : obj.Slot.cap st x s' = ok .Null) :
    IrqN st kb s' := fun i hi c hc => by
  by_cases e : irqSlotA kb i = x
  · rw [e, hx] at hc; rw [← okinj hc]; exact Or.inr rfl
  · rw [k _ (hIO.1 i hi) e] at hc; exact h i hi c hc

/-- The IRQ-node slots after emptying one of them, the other `OS` caps kept: `IrqK`. -/
theorem IrqK.emp {D : Set U64} {kb x : U64} {s s' : S} (hIO : IrqOK OS D kb)
    (k : ∀ y ∈ OS, y ≠ x → obj.Slot.cap st y s' = obj.Slot.cap st y s) (hx : obj.Slot.cap st x s' = ok .Null) :
    IrqK st kb s s' := fun i hi => by
  by_cases e : irqSlotA kb i = x
  · rw [e]; exact Or.inr hx
  · exact Or.inl (k _ (hIO.1 i hi) e)

section irq
variable {A : Type _} {ar : machine.Arch A} {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 2000000 in
/-- (A64-S1A gen 41) **`finalise_slot_immediate.irqME` with a pending window** (`LoopMP`; the proof, moved here). -/
theorem cdt.finalise_slot_immediate.irqMPQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hxI : IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Pn : S → U64 → Prop}
    (hM : LoopMP st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Pn M) (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        ((∀ v, r.1 ≠ .Ok v) → M r.2.1) ∧ (∀ v, r.1 = .Ok v → ClOK v.cleanup ∧ Pn r.2.1 x) ∧ DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧
        L.idleW r.2.1 = I ∧ L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  obtain ⟨i, hi, rfl⟩ := hxI
  have hx := E.irq.1 i hi
  unfold cdt.finalise_slot_immediate cdt.finalise_slot_immediate_loop
  apply loop.spec_decr_nat (measure := fun y => y.2.2.val) (inv := fun y => y.1 = s)
  · rintro ⟨s1, a1, fuel⟩ e1
    simp only at e1
    subst s1
    dsimp only
    unfold cdt.finalise_slot_immediate_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 ⟨h, hY, (fun _ => hm), (by intro v hv; simp_all), hD, hI, hIs, hN, IrqK.refl s⟩
    step as ⟨fuel1, hf1⟩
    obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st (irqSlotA (L.ksb s0) i) s hS)
    rw [hc, bind_ok]
    refine WP.spec_bind (spec_eqv (P0.capability.Cap.is_null.p0 c)) fun bn hbn => ?_
    split
    · rename_i hbt
      have hc0 : obj.Slot.cap st (irqSlotA (L.ksb s0) i) s = ok .Null := by
        rw [hc]; congr 1; subst hbt; cases c <;> first | rfl | (simp [capability.Cap.is_null] at hbn)
      exact (WP.spec_ok _).2 ⟨h, hY, (fun h => absurd rfl (h _)), (fun v hv => by cases hv; exact ⟨Or.inl rfl, hM.en s _ hm hc0⟩), hD, hI, hIs,
        hN, IrqK.refl s⟩
    have hnt : IrqNt c := hN i hi c hc
    refine WP.spec_bind (spec_eqv (P0.cdt.is_final_capability_with_cap.p0 st s _ c hS)) fun fin hfe => ?_
    refine WP.spec_bind (WP.spec_and (WP.spec_and (finXQG E.arch E.os E.sca E.vc E.vr hK hTy h E.irq hN hY h.ksb hx hc
      (zq_irqNt hnt) a1 fin) (hM.fin s a1 _ c fin h hm hx hc ⟨zq_irqNt hnt, hY, hN⟩ hfe.1))
      (finL E.arch E.os E.sca E.vc h hx hc (zl_irqNt hnt) a1 fin)) ?_
    rintro ⟨⟨rem, cl⟩, s2, a2⟩ ⟨⟨⟨hcl, h2, k2, -, j2', sc2, y2⟩, -, e2, -⟩, e0, -⟩
    simp only [Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    simp only at hcl h2 k2 j2' sc2 y2 e2
    have d2 : DomQ st K Vc D H.scs H.tcbs I Is s2 := hD.oka E.irq.2 E.dom k2
    have j2 : L.idleW s2 = I := j2'.trans hI
    have js2 : L.mem s2 (scA I) = Is := by rw [hI] at sc2; exact sc2.trans hIs
    have e2' := e2 rfl
    simp [cdt.cap_removable, WP.spec_ok]
    exact ⟨h2, y2, hcl, e2', d2, j2, js2, hN.oka E.irq k2, IrqK.oka E.irq k2⟩
  · rfl

set_option maxHeartbeats 2000000 in
/-- **The immediate finalisation of an IRQ-node slot** (a notification or `Null`, `IrqN`): one round — `Null` exits at
once; a notification is finalised to `(Null, Null)` (QueueZombieV's `finL`), removable, so the loop exits with the
`Null` cleanup. Facts as QueueZombieQ's `zqGTMEQ` (finalisation by `finXQG` and the field's `fin`). -/
theorem cdt.finalise_slot_immediate.irqME {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hxI : IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M) (hm : M s) :
    cdt.finalise_slot_immediate st ar s a x ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        M r.2.1 ∧ (∀ v, r.1 = .Ok v → ClOK v.cleanup ∧ Em r.2.1 x) ∧ DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧
        L.idleW r.2.1 = I ∧ L.mem r.2.1 (scA I) = Is ∧ IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  refine WP.spec_mono (cdt.finalise_slot_immediate.irqMPQ (a := a) E hK hTy h hxI hD hI hIs hN hY hM.toP hm) ?_
  rintro r ⟨h1, y1, m1, v1, d1, j1, js1, N1, q1⟩
  refine ⟨h1, y1, ?_, fun v hv => ⟨(v1 v hv).1, (v1 v hv).2.2⟩, d1, j1, js1, N1, q1⟩
  by_cases ok : ∃ v, r.1 = .Ok v
  · obtain ⟨v, hv⟩ := ok
    exact (v1 v hv).2.1
  · exact m1 fun v hv => ok ⟨v, hv⟩

set_option maxHeartbeats 2000000 in
/-- (A64-S1A gen 41) **`delete.irqME` with a pending window** (`LoopMP`; the proof, moved here). -/
theorem cdt.delete.irqMPQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hxI : IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Pn : S → U64 → Prop}
    (hM : LoopMP st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Pn M) (hm : M s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        M r.2.1 ∧ DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧ L.idleW r.2.1 = I ∧ L.mem r.2.1 (scA I) = Is ∧
        IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  have hx : x ∈ OS := by obtain ⟨i, hi, rfl⟩ := hxI; exact E.irq.1 i hi
  have hxD : x ∉ D := fun hd => E.irq.2 x hd hxI
  unfold cdt.delete
  simp only [↓reduceIte]
  refine WP.spec_bind (cdt.finalise_slot_immediate.irqMPQ (a := a) E hK hTy h hxI hD hI hIs hN hY hM hm) ?_
  rintro ⟨r, s1, a1⟩ ⟨h1, y1, m1, hv1, d1, j1, js1, N1, q1⟩
  try simp only [uncurry_apply_pair] at h1 y1 m1 hv1 d1 j1 js1 N1 q1 ⊢
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_bind (WP.spec_and (WP.spec_and (cdt.empty_slot.zs E.arch E.os E.vc h1 hx (hv1 v rfl).1 E.irqSt)
      (cdt.empty_slot.vk E.arch E.os E.vr h1 hx (hv1 v rfl).1 h1.ksb))
      (hM.emp s1 a1 x _ h1 (hv1 v rfl).2 hx (hv1 v rfl).1)) ?_
    rintro ⟨s2, a2⟩ ⟨⟨h2, v2⟩, m2⟩
    try simp only [uncurry_apply_pair] at h2 v2 m2 ⊢
    obtain ⟨h2, k2, c2, i2, sc2⟩ := h2
    have kc : ∀ y ∈ OS, y ≠ x → obj.Slot.cap st y s2 = obj.Slot.cap st y s1 := fun y hy e => by
      rw [DPF.slot_cap_dec, DPF.slot_cap_dec, (k2 y hy e).1, (k2 y hy e).2]
    refine (WP.spec_ok _).2 ⟨h2, hTy _ _ y1 v2, m2, DomQ.upd d1 fun z hz => Or.inl (kc z (E.dom hz) fun e =>
      hxD (e ▸ hz)), i2.trans j1, (sc2 I (j1 ▸ h1.idleT)).trans js1, N1.emp E.irq kc c2,
      q1.trans (IrqK.emp E.irq kc c2)⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨h1, y1, m1 (fun _ h => by cases h), d1, j1, js1, N1, q1⟩

set_option maxHeartbeats 2000000 in
/-- **The exposed deletion of an IRQ-node slot** (`finalise_slot_immediate.irqME`, then `empty_slot` of the slot:
the other `OS` caps kept, the slot `Null`); facts as QueueZombieQ's `cdt.delete.zqIGTMEQ`. -/
theorem cdt.delete.irqME {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hxI : IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M) (hm : M s) :
    cdt.delete st ar s a x true ⦃ r =>
      JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 r.2.1 ∧ Ty r.2.1 ∧
        M r.2.1 ∧ DomQ st K Vc D H.scs H.tcbs I Is r.2.1 ∧ L.idleW r.2.1 = I ∧ L.mem r.2.1 (scA I) = Is ∧
        IrqN st (L.ksb s0) r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  exact cdt.delete.irqMPQ (a := a) E hK hTy h hxI hD hI hIs hN hY hM.toP hm

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion of an IRQ-node slot on a `DelQ` state keeps `DelQ`** (`cdt.delete.irqME`, field
MdbLiveW's `DelS.fieldL`; (gen 99) `DelS.fieldB`). -/
theorem cdt.delete.irqQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    {a : A} {x I Is : U64} (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hxI : IslN (L.ksb s0) x) :
    cdt.delete st ar s a x true ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.irqME (a := a) E hK hTy Q.jv hxI Q.dom Q.idle Q.isc Q.irq Q.ty
      (E.fieldI hK hTy hKL s I Is)
      ⟨⟨⟨⟨⟨⟨⟨⟨Q.sys.sys.start, ⟨Q.sym, Q.sys.vr, Q.sys.ly⟩⟩, Q.sys.ln⟩, BufInv.of Q.sys.cn Q.sys.bh⟩,
        (Q.sys.ci.idleAt Q.idle Q.isc).idSc Q.sys.sc⟩, CtOff.ks Q.jv.ksb.symm Q.sys.ct⟩, FrOff.ks Q.jv.ksb.symm Q.sys.fo⟩,
        Q.sys.ep⟩, Q.sys.ipc⟩)
    fun _ ⟨j, y, ⟨⟨⟨⟨⟨⟨⟨⟨m, v⟩, ln⟩, bi⟩, ci⟩, ct⟩, fo⟩, ep⟩, ia⟩, d, i, is, n, k⟩ =>
      ⟨⟨j, y, ⟨Q.sys.sys.fin E.heap Q.jv j E.ub m, ln, v.vr, v.ly, bi.cn, bi.bh, ci.idP.idle i is, ci.scP,
        CtOff.ks j.ksb ct, FrOff.ks j.ksb fo, ep, ia⟩, v.sym, d, i, is, n⟩, k⟩

end irq

/-! ## The loop's steps -/

section rv
variable {A : Type _} {ar : machine.Arch A} {D Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **One deletion on a `DelQ` state** (MdbLiveW's `zqIGTsysL`). -/
theorem cdt.delete.delQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    {a : A} {x I Is : U64} (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hxD : x ∈ D) :
    cdt.delete st ar s a x true ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTsysL E hK hTy hKL Q.jv hx hxI Q.dom (fun c hc => Q.dom x hxD c hc) Q.idle Q.isc
      Q.irq Q.ty Q.sys Q.sym)
    fun _ ⟨j, y, b, yy, d, i, is, n, k⟩ => ⟨⟨j, y, b, yy, d, i, is, n⟩, k⟩

set_option maxHeartbeats 1000000 in
/-- **The preemption point on a `DelQ` state** (QueueZombieQ's `ztailQT` facts; `SysL` by `DelS.fieldL`'s `pre`). -/
theorem sched.preemption_point.delQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    {a : A} {I Is : U64} (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) :
    sched.preemption_point st ar s a ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  have h := Q.jv
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (sched.preemption_point.jv E.arch E.os E.vc h (by
    rw [h.ksb]; exact E.wu)) (sched.preemption_point.si E.arch h)) (sched.preemption_point.vk E.arch E.vr h h.ksb))
    ((E.fieldI hK hTy hKL s I Is).pre s a h
      ⟨⟨⟨⟨⟨⟨⟨⟨Q.sys.sys.start, ⟨Q.sym, Q.sys.vr, Q.sys.ly⟩⟩, Q.sys.ln⟩, BufInv.of Q.sys.cn Q.sys.bh⟩,
        (Q.sys.ci.idleAt Q.idle Q.isc).idSc Q.sys.sc⟩, CtOff.ks h.ksb.symm Q.sys.ct⟩, FrOff.ks h.ksb.symm Q.sys.fo⟩,
        Q.sys.ep⟩, Q.sys.ipc⟩)) ?_
  rintro ⟨rr, s6, a6⟩ ⟨⟨⟨⟨h6, k6, i6⟩, K6⟩, v6⟩, ⟨⟨⟨⟨⟨⟨⟨m, v⟩, ln⟩, bi⟩, ci⟩, ct⟩, fo⟩, ep⟩, ia⟩
  have i7 : L.idleW s6 = I := i6.trans Q.idle
  have is7 : L.mem s6 (scA I) = Is := (K6 I (Q.idle ▸ h.idleT)).trans Q.isc
  exact ⟨⟨h6, hTy _ _ Q.ty v6, ⟨Q.sys.sys.fin E.heap h h6 E.ub m, ln, v.vr, v.ly, bi.cn, bi.bh, ci.idP.idle i7 is7, ci.scP,
    CtOff.ks h6.ksb ct, FrOff.ks h6.ksb fo, ep, ia⟩,
    v.sym, DomQ.oka Q.dom E.irq.2 E.dom (OKA.of_osk k6), i7, is7, IrqN.oka E.irq Q.irq (OKA.of_osk k6)⟩,
    IrqK.oka E.irq (OKA.of_osk k6)⟩

/-! ## The revoke loop -/

set_option maxHeartbeats 2000000 in
/-- (gen 145) **The revoke loop with an extra predicate `Pr`**, carried by each child's deletion and each preemption
point from a `DelQ` state (`cdt.revoke.delQ` is its `Pr := True` instance). -/
theorem cdt.revoke.gen {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {Pr : S → Prop} {I Is : U64}
    (hdel : ∀ (s1 : S) (a1 : A) (y : U64), DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s1 → Pr s1 → y ∈ OS →
      cdt.delete st ar s1 a1 y true ⦃ r => Pr r.2.1 ⦄)
    (hpre : ∀ (s1 : S) (a1 : A), DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s1 → Pr s1 →
      sched.preemption_point st ar s1 a1 ⦃ r => Pr r.2.1 ⦄) {a : A} {x : U64}
    (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hP : Pr s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r =>
      (DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1) ∧ Pr r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.revoke cdt.revoke_loop
  apply loop.spec_decr_nat (measure := fun y => y.2.2.val)
    (inv := fun y => (DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 y.1 ∧ IrqK st (L.ksb s0) s y.1) ∧ Pr y.1)
  · rintro ⟨s1, a1, fuel⟩ ⟨⟨Q1, k1⟩, p1⟩
    simp only at Q1 k1 p1
    dsimp only
    unfold cdt.revoke_loop.body
    split
    swap
    · first | exact (WP.spec_ok _).2 ⟨⟨Q1, k1⟩, p1⟩ | exact (WP.spec_ok _).2 ⟨Q1, k1, p1⟩
    rename_i hf
    have hf' : 0 < fuel.val := by simpa using hf
    step as ⟨fuel1, hf1⟩
    rw [next_eq, bind_ok]
    simp only [obj.Slot.is_null, bind_ok]
    split
    · first | exact (WP.spec_ok _).2 ⟨⟨Q1, k1⟩, p1⟩ | exact (WP.spec_ok _).2 ⟨Q1, k1, p1⟩
    rename_i hn0
    have hn0' : NxA st s1 x ≠ 0#u64 := by simpa using hn0
    have hnx : NxA st s1 x ∈ OS := (MdbS.lnk E.os Q1.sys.sys.stz.1.1.mdbS hx).2 hn0'
    refine WP.spec_bind (P0.cdt.is_mdb_parent_of.p0 st s1 x (NxA st s1 x) hS) fun bp _ => ?_
    split
    · have hdel' : cdt.delete st ar s1 a1 (NxA st s1 x) true ⦃ r =>
          DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s1 r.2.1 ⦄ := by
        by_cases hnI : IslN (L.ksb s0) (NxA st s1 x)
        · exact cdt.delete.irqQ E hK hTy hKL Q1 hnI
        · exact cdt.delete.delQ E hK hTy hKL Q1 hnx hnI (hDall _ hnx hnI)
      refine WP.spec_bind (WP.spec_and hdel' (hdel s1 a1 _ Q1 p1 hnx)) ?_
      rintro ⟨r, s2, a2⟩ ⟨⟨Q2, k2⟩, p2⟩
      try simp only [uncurry_apply_pair] at Q2 k2 p2 ⊢
      rcases r with _ | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine WP.spec_bind (WP.spec_and (sched.preemption_point.delQ E hK hTy hKL Q2) (hpre s2 a2 Q2 p2)) ?_
        rintro ⟨rr, s3, a3⟩ ⟨⟨Q3, k3⟩, p3⟩
        try simp only [uncurry_apply_pair] at Q3 k3 p3 ⊢
        rcases rr with _ | ee
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hlt : fuel1.val < fuel.val := by omega
          first
          | exact (WP.spec_ok _).2 ⟨⟨⟨Q3, (k1.trans k2).trans k3⟩, p3⟩, hlt⟩
          | exact (WP.spec_ok _).2 ⟨Q3, (k1.trans k2).trans k3, p3, hlt⟩
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
            bind_tc_ok]
          first
          | exact (WP.spec_ok _).2 ⟨⟨Q3, (k1.trans k2).trans k3⟩, p3⟩
          | exact (WP.spec_ok _).2 ⟨Q3, (k1.trans k2).trans k3, p3⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          bind_tc_ok]
        first | exact (WP.spec_ok _).2 ⟨⟨Q2, k1.trans k2⟩, p2⟩ | exact (WP.spec_ok _).2 ⟨Q2, k1.trans k2, p2⟩
    · first | exact (WP.spec_ok _).2 ⟨⟨Q1, k1⟩, p1⟩ | exact (WP.spec_ok _).2 ⟨Q1, k1, p1⟩
  · exact ⟨⟨Q, IrqK.refl s⟩, hP⟩

set_option maxHeartbeats 2000000 in
/-- **`cdt.revoke` of an `OS` slot keeps `DelQ`** (hence `SysL ∧ SymL`), the IRQ-node slots kept or emptied; case
fact `hDall` (module docstring). -/
theorem cdt.revoke.delQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A} {x I Is : U64}
    (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.revoke.gen (Pr := fun _ => True) E hK hTy hKL hDall (fun s1 a1 y Q1 _ hy => by
      by_cases hnI : IslN (L.ksb s0) y
      · exact WP.spec_mono (cdt.delete.irqQ E hK hTy hKL Q1 hnI) fun _ _ => trivial
      · exact WP.spec_mono (cdt.delete.delQ E hK hTy hKL Q1 hy hnI (hDall _ hy hnI)) fun _ _ => trivial)
    (fun s1 a1 Q1 _ => WP.spec_mono (sched.preemption_point.delQ E hK hTy hKL Q1) fun _ _ => trivial) Q trivial hx)
    fun _ h => h.1

/-- **`cdt.revoke` keeps `SysL ∧ SymL`** (`cdt.revoke.delQ`). -/
theorem cdt.revoke.sysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A} {x I Is : U64}
    (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ :=
  WP.spec_mono (cdt.revoke.delQ E hK hTy hKL hDall Q hx) fun _ h => ⟨h.1.sys, h.1.sym⟩

end rv

end ST
end R
end W7

end

end Fl4ProofsA64.P1
