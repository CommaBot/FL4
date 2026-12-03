/-
P3 (aarch64, A64-P3 Untyped, full-record post, part B): **the record's IPC placement and coverage fields when new
objects join the sets**: `iplaced`, `ipcPlace`, `ipcTh`, `ipcHeapCov`, `scCov`.

The new objects are free in the old typed heap and have their kind in the new one (`PlaceA`); the tracked buffers are
words of old objects.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtFullIpcA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The IPC sets of the new typed heap**: `Q` holds the addresses new in `th'`. -/
structure UtIpcGrowA (th th' : TypedHeapA) (N E Rp T Nn En Rn Tn : Set U64) (Q : U64 → Prop) : Prop where
  old : ∀ p k, th p = some k → th' p = some k
  fresh : ∀ p, Q p → th p = none
  newN : ∀ p ∈ Nn, Q p ∧ th' p = some (.other 64)
  newE : ∀ p ∈ En, Q p ∧ th' p = some (.other 16)
  newR : ∀ p ∈ Rn, Q p ∧ th' p = some (.other 32)
  newT : ∀ p ∈ Tn, Q p ∧ th' p = some .tcb
  oldT : ∀ t ∈ T, th t = some .tcb

section
variable {th th' : TypedHeapA} {N E Rp T Nn En Rn Tn : Set U64} {Q : U64 → Prop} {Bf : Set (U64 × Word)}
  (G : UtIpcGrowA th th' N E Rp T Nn En Rn Tn Q) (I : IpcSchedPlacementA th N E Rp Bf)
include G I

theorem utRt_thN : ∀ n ∈ N ∪ Nn, th' n = some (.other 64) := by
  rintro n (h | h)
  · exact G.old _ _ (I.notification n h)
  · exact (G.newN n h).2

theorem utRt_thE : ∀ e ∈ E ∪ En, th' e = some (.other 16) := by
  rintro n (h | h)
  · exact G.old _ _ (I.endpoint n h)
  · exact (G.newE n h).2

theorem utRt_thR : ∀ r ∈ Rp ∪ Rn, th' r = some (.other 32) := by
  rintro n (h | h)
  · exact G.old _ _ (I.reply n h)
  · exact (G.newR n h).2

omit I in
theorem utRt_thTc : ∀ t ∈ T ∪ Tn, th' t = some .tcb := by
  rintro n (h | h)
  · exact G.old _ _ (G.oldT n h)
  · exact (G.newT n h).2

theorem utRt_ipcPlaceA : IpcSchedPlacementA th' (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) Bf :=
  ⟨utRt_thN G I, utRt_thE G I, utRt_thR G I, fun b hb => by
    obtain ⟨p, len, hp, h⟩ := I.buffer b hb
    exact ⟨p, len, G.old _ _ hp, h⟩⟩

theorem utRt_ipcThA : IpcThA th' (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) :=
  ⟨utRt_thN G I, utRt_thE G I, utRt_thR G I⟩

set_option maxHeartbeats 2000000 in
/-- **`IPlacedA` with new IPC objects and TCBs** (module docstring). -/
theorem utRt_iplacedA {ksb : U64} (P : PlaceA th' ksb) (J : IPlacedA N T E Rp Bf) :
    IPlacedA (N ∪ Nn) (T ∪ Tn) (E ∪ En) (Rp ∪ Rn) Bf := by
  have hN := utRt_thN G I
  have hE := utRt_thE G I
  have hR := utRt_thR G I
  have hT := utRt_thTc G
  -- two typed objects of `th'` are apart
  have ap : ∀ (p q : U64) (kp kq : ObjKindA), th' p = some kp → th' q = some kq → p ≠ q →
      p.val + kp.size ≤ q.val ∨ q.val + kq.size ≤ p.val := fun p q kp kq h1 h2 ne => P.apart p q kp kq h1 h2 ne
  have kne : ∀ (p q : U64) (kp kq : ObjKindA), th' p = some kp → th' q = some kq → kp ≠ kq → p ≠ q := by
    intro p q kp kq h1 h2 ne e
    rw [e, h2] at h1
    exact ne (Option.some.inj h1).symm
  have tcbP : TcbPlaced (T ∪ Tn) := fun t ht =>
    ⟨fun h => P.nz t _ (hT t ht) (UScalar.eq_of_val_eq (by rw [h]; rfl)), P.align t _ (hT t ht),
      P.fit t _ (hT t ht)⟩
  have tn : ∀ n ∈ N ∪ Nn, ∀ t ∈ T ∪ Tn, t.val + 4096 ≤ n.val ∨ n.val + 64 ≤ t.val := fun n hn t ht =>
    ap t n _ _ (hT t ht) (hN n hn) (kne t n _ _ (hT t ht) (hN n hn) (fun h => by cases h))
  have nz : ∀ p k, th' p = some k → p.val ≠ 0 := fun p k h g =>
    P.nz p k h (UScalar.eq_of_val_eq (by rw [g]; rfl))
  have et : ∀ e ∈ E ∪ En, ∀ t ∈ T ∪ Tn, t.val + 4096 ≤ e.val ∨ e.val + 16 ≤ t.val := fun e he t ht =>
    ap t e _ _ (hT t ht) (hE e he) (kne t e _ _ (hT t ht) (hE e he) (fun h => by cases h))
  have rt : ∀ r ∈ Rp ∪ Rn, ∀ t ∈ T ∪ Tn, t.val + 4096 ≤ r.val ∨ r.val + 32 ≤ t.val := fun r hr t ht =>
    ap t r _ _ (hT t ht) (hR r hr) (kne t r _ _ (hT t ht) (hR r hr) (fun h => by cases h))
  have er : ∀ e ∈ E ∪ En, ∀ r ∈ Rp ∪ Rn, r.val + 32 ≤ e.val ∨ e.val + 16 ≤ r.val := fun e he r hr =>
    ap r e _ _ (hR r hr) (hE e he) (kne r e _ _ (hR r hr) (hE e he) (fun h => by cases h))
  -- a tracked buffer word is off every new object
  have bnew : ∀ a, BufW Bf a → ∀ (q : U64) (k : ObjKindA), Q q → th' q = some k →
      a.val < q.val ∨ q.val + k.size ≤ a.val := by
    intro a ha q k hq hk
    obtain ⟨p, len, hp, g1, g2⟩ := I.buffer a ha
    have ne : p ≠ q := fun e => by
      rw [e, G.fresh q hq] at hp; cases hp
    rcases ap p q _ _ (G.old _ _ hp) hk ne with g | g <;> simp only [ObjKindA.size] at g ⊢ <;> omega
  have bt : ∀ a, BufW Bf a → ∀ t ∈ T ∪ Tn, a.val < t.val ∨ t.val + 4096 ≤ a.val := by
    rintro a ha t (h | h)
    · exact J.e.bt a ha t h
    · exact bnew a ha t _ (G.newT t h).1 (G.newT t h).2
  have be : ∀ a, BufW Bf a → ∀ e ∈ E ∪ En, a.val < e.val ∨ e.val + 16 ≤ a.val := by
    rintro a ha e (h | h)
    · exact J.e.be a ha e h
    · exact bnew a ha e _ (G.newE e h).1 (G.newE e h).2
  have br : ∀ a, BufW Bf a → ∀ r ∈ Rp ∪ Rn, a.val < r.val ∨ r.val + 32 ≤ a.val := by
    rintro a ha r (h | h)
    · exact J.e.br a ha r h
    · exact bnew a ha r _ (G.newR r h).1 (G.newR r h).2
  refine ⟨⟨tcbP, fun n hn => ⟨P.align n _ (hN n hn), P.fit n _ (hN n hn)⟩, tn⟩,
    ⟨tcbP, fun e he => ⟨P.align e _ (hE e he), nz e _ (hE e he), P.fit e _ (hE e he)⟩,
      fun r hr => ⟨P.align r _ (hR r hr), nz r _ (hR r hr), P.fit r _ (hR r hr)⟩, et, rt, er, J.e.balign, bt, be,
      br, J.e.binj⟩, fun n hn e he => ?_, fun n hn r hr => ?_, ?_⟩
  · exact ap n e _ _ (hN n hn) (hE e he) (kne n e _ _ (hN n hn) (hE e he) (fun h => by cases h))
  · exact ap n r _ _ (hN n hn) (hR r hr) (kne n r _ _ (hN n hn) (hR r hr) (fun h => by cases h))
  · rintro n (h | h) a ha
    · exact J.nb n h a ha
    · exact bnew a ha n _ (G.newN n h).1 (G.newN n h).2

end

/-- **`IpcHeapCovA` over the grown heap.** -/
theorem utRt_ipcHeapCovA {H H' : Heap} {N E Rp Nn En Rn : Set U64} (h : IpcHeapCovA H N E Rp)
    (hN : ∀ q, H' q = some .ntfn → H q = some .ntfn ∨ q ∈ Nn)
    (hE : ∀ q, H' q = some .ep → H q = some .ep ∨ q ∈ En)
    (hR : ∀ q, H' q = some .reply → H q = some .reply ∨ q ∈ Rn) :
    IpcHeapCovA H' (N ∪ Nn) (E ∪ En) (Rp ∪ Rn) :=
  ⟨fun p g => (hN p g).imp (h.ntfn p) id, fun p g => (hE p g).imp (h.ep p) id,
    fun p g => (hR p g).imp (h.reply p) id⟩

/-- Only type 3 makes notifications, type 2 endpoints, type 6 replies. -/
theorem utNewKind_ipcA {n us : Nat} {k : HKind} (h : newKind n us = some k) :
    (k = .ntfn → n = 3) ∧ (k = .ep → n = 2) ∧ (k = .reply → n = 6) := by
  have key : ∀ k' : HKind, some k' = some k → (k' = .ntfn → n = 3) → (k' = .ep → n = 2) →
      (k' = .reply → n = 6) → (k = .ntfn → n = 3) ∧ (k = .ep → n = 2) ∧ (k = .reply → n = 6) := by
    intro k' e a b c
    cases e
    exact ⟨a, b, c⟩
  unfold newKind at h
  by_cases h1 : n = 1
  · rw [ite_eq_left h1] at h
    exact key _ h (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 2
  · rw [ite_eq_left h2] at h
    exact key _ h (fun e => by cases e) (fun _ => h2) (fun e => by cases e)
  rw [ite_eq_right h2] at h
  by_cases h3 : n = 3
  · rw [ite_eq_left h3] at h
    exact key _ h (fun _ => h3) (fun e => by cases e) (fun e => by cases e)
  rw [ite_eq_right h3] at h
  by_cases h4 : n = 4
  · rw [ite_eq_left h4] at h
    exact key _ h (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)
  rw [ite_eq_right h4] at h
  by_cases h5 : n = 5
  · rw [ite_eq_left h5] at h
    exact key _ h (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)
  rw [ite_eq_right h5] at h
  by_cases h6 : n = 6
  · rw [ite_eq_left h6] at h
    exact key _ h (fun e => by cases e) (fun e => by cases e) (fun _ => h6)
  rw [ite_eq_right h6] at h
  split_ifs at h
  all_goals exact key _ h (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)

/-- **`ScCovA` with new SCs.** -/
theorem utRt_scCovA {C Cn : Set U64} {m m' : McState} {σ σ' : State Unit} {P : ObjRef → Prop} {d : KernelObject}
    (h : ScCovA C m σ) (O : UtNewObjA σ σ' P d) (hname : ∀ c, scNameA m' c = scNameA m c)
    (hn : ∀ p, P p → ∀ x n, d = .schedContext x n → ∃ c ∈ Cn, p = scNameA m c) : ScCovA (C ∪ Cn) m' σ' := by
  intro p x n hk
  rcases O.back p _ hk (fun _ _ e => by cases e) with g | ⟨hp, e⟩
  · obtain ⟨c, hc, e⟩ := h p x n g
    exact ⟨c, Or.inl hc, by rw [hname]; exact e⟩
  · obtain ⟨c, hc, e'⟩ := hn p hp x n e.symm
    exact ⟨c, Or.inr hc, by rw [hname]; exact e'⟩

end

end Fl4ProofsA64.P3
