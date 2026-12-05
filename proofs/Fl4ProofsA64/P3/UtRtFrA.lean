/-
P3 (aarch64, A64-P3 Untyped W3): **record fields Retype keeps, outside VSpace** (Architect 01:13Z): `scSize`,
`utIpc` (`UtIpcHeapA`), `FrBaseApartA`, `DevFrDisjA`, closure item D (`thPos`) and the Retype side of item E
(`DeadExtA.tvcpu`).

Each lemma takes the old fact at the pre-state (heap `H`, slots `OS`) and a split of the post-state's objects or caps
into old ones, kept, and new ones. The splits are what A64 P1's `UtEnd` (`grow`, `ex`, `hn`) and the cap writes give;
they are hypotheses here, discharged at composition.

* `utRt_scSizeA`, `utRt_scSize_newA`: old SCs keep their spec object and heap size; a new one is `ut_scSizeA`.
* `utRt_ipcHeapA`, `utRt_ipcHeap_newA`: old IPC objects are kept; the new ones are in the grown heap at their kind.
* `utRt_frBaseA`: new frame and range-key caps lie in the untyped's free part, where no old one does
  (`UtInvA.noov`); one Retype makes one type, so no new frame shares its base with a new range key.
* `utRt_devFrDisjA`: old frames lie off the free part; new device frames have no heap object or a data page.
* `utNewKind_other_posA`, `utRt_thPosA`: every new `other` object is nonempty.
* `utRt_deadMonoA`, `utRt_tvcpuA`, `ut_createTcb_vcpuA`: a thread dead after Retype was dead before, and a new
  TCB's VCPU word is the zero it was created from.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtClosA
import Fl4ProofsA64.P3.UtTcbScA
import Fl4ProofsA64.P3.UtTcbCreateA
import Fl4ProofsA64.P3.CnodeFinalA
import Fl4ProofsA64.P3.DevFrDisjA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## `scSize` -/

/-- **`JStage3A.scSize` after Retype**: old SCs keep their spec object, new ones have `default_sched_context`'s size
in a heap object of the user size. -/
theorem utRt_scSizeA {C C' : Set U64} {m : Fl4SpecA64.McState} {σ σ' : Fl4SpecA64.State Unit} {H H' : Heap}
    (h : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H.scBits c))
    (hC : C ⊆ H.scs) (hg : ∀ c k, H c = some k → H' c = some k)
    (hsplit : ∀ c ∈ C', (c ∈ C ∧ σ'.kheap (scNameA m c) = σ.kheap (scNameA m c)) ∨
      ∃ us, H' c = some (.sc us) ∧ Fl4SpecA64.minSchedContextBits ≤ us ∧
        σ'.kheap (scNameA m c) =
          some (.schedContext Fl4SpecA64.defaultSchedContext (us - Fl4SpecA64.minSchedContextBits))) :
    ∀ c ∈ C', ∀ x n, σ'.kheap (scNameA m c) = some (.schedContext x n) →
      n + Fl4SpecA64.minSchedContextBits ≤ H'.scBits c ∧
        (NotIdleScA m (scNameA m c) → n + Fl4SpecA64.minSchedContextBits = H'.scBits c) := by
  intro c hc
  rcases hsplit c hc with ⟨hold, hk⟩ | ⟨us, hH, hus, hk⟩
  · obtain ⟨z, hz⟩ := hC hold
    have e : H'.scBits c = H.scBits c := by unfold Heap.scBits; rw [hz, hg c _ hz]
    intro x n hx
    rw [hk] at hx
    rw [e]; exact h c hold x n hx
  · intro x n hx
    have e := ut_scSizeA hH hus hk x n hx
    exact ⟨e.le, fun _ => e⟩

/-- A new SC of a RAM Retype is in the grown heap at the user size (`UtEnd.hn`'s shape). -/
theorem utRt_scSize_newA {H' : Heap} {nt us : Nat} {win : Nat} {at_ : Nat → U64}
    (hn : ∀ j, j < win → ∀ k, newKind nt us = some k → H' (at_ j) = some k) (h5 : nt = 5) {j : Nat} (hj : j < win) :
    H' (at_ j) = some (.sc us) := hn j hj _ (by subst h5; rfl)

/-! ## `UtIpcHeapA` -/

theorem utRt_ipcHeapA {H H' : Heap} {N E Rp N' E' Rp' : Set U64} (h : UtIpcHeapA H N E Rp)
    (hg : ∀ c k, H c = some k → H' c = some k)
    (hN : ∀ n ∈ N', n ∈ N ∨ H' n = some .ntfn) (hE : ∀ e ∈ E', e ∈ E ∨ H' e = some .ep)
    (hR : ∀ r ∈ Rp', r ∈ Rp ∨ H' r = some .reply) : UtIpcHeapA H' N' E' Rp' :=
  ⟨fun n hn => (hN n hn).elim (fun o => hg n _ (h.ntfn n o)) id,
    fun e he => (hE e he).elim (fun o => hg e _ (h.ep e o)) id,
    fun r hr => (hR r hr).elim (fun o => hg r _ (h.reply r o)) id⟩

/-- The ghosts after a RAM Retype of type `nt`: the old ones and, at the matching type, the new objects. -/
theorem utRt_ipcHeap_newA {H H' : Heap} {N E Rp : Set U64} (h : UtIpcHeapA H N E Rp)
    (hg : ∀ c k, H c = some k → H' c = some k) {nt us win : Nat} {at_ : Nat → U64}
    (hn : ∀ j, j < win → ∀ k, newKind nt us = some k → H' (at_ j) = some k) :
    UtIpcHeapA H' (N ∪ {q | nt = 3 ∧ ∃ j < win, q = at_ j}) (E ∪ {q | nt = 2 ∧ ∃ j < win, q = at_ j})
      (Rp ∪ {q | nt = 6 ∧ ∃ j < win, q = at_ j}) := by
  refine utRt_ipcHeapA h hg (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  all_goals
    rcases hq with hq | ⟨rfl, j, hj, rfl⟩
    · exact Or.inl hq
    · exact Or.inr (hn j hj _ rfl)

/-! ## `FrBaseApartA`, `DevFrDisjA` -/

section caps
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem utFr_physA {c : capability.Cap} (h : isFrA c = true) : physA c = true ∧ isUtA c = false := by
  cases c <;> try (simp [isFrA] at h; done)
  rename_i q sz r dev m ept a v
  have e := physA_eq (.Frame q sz r dev m ept a v)
  simp only [objects.cap_is_physical] at e
  exact ⟨(okinj e).symm, rfl⟩

/-- **An old non-untyped physical cap's base is not in an untyped's free part** (`UtInvA.noov`, `reg`). -/
theorem utRt_baseOffA {OS : Set U64} {par : U64 → Option U64} {s : S} (U : UtInvA st OS par s) {x p b i : U64}
    {d : Bool} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p b i d) {y : U64} (hy : y ∈ OS)
    (hp : physA (capA st s y) = true) (hu : isUtA (capA st s y) = false) :
    ¬ (p.val + i.val ≤ (ptrA (capA st s y)).val ∧ (ptrA (capA st s y)).val < p.val + 2 ^ b.val) := by
  rintro ⟨h1, h2⟩
  rcases U.noov x hx p b i d hcx y hy hp with (h | h) | ⟨h, -⟩
  · have := U.reg y hy hp
    unfold baseA at this
    omega
  · unfold baseA at h; omega
  · rw [hu] at h; cases h

/-- **An old non-untyped physical cap is disjoint from an untyped's free part** (`UtInvA.noov`). -/
theorem utRt_disjA {OS : Set U64} {par : U64 → Option U64} {s : S} (U : UtInvA st OS par s) {x p b i : U64}
    {d : Bool} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p b i d) {y : U64} (hy : y ∈ OS)
    (hp : physA (capA st s y) = true) (hu : isUtA (capA st s y) = false) :
    DisjRA (capA st s y) (p.val + i.val) (p.val + 2 ^ b.val) := by
  rcases U.noov x hx p b i d hcx y hy hp with h | ⟨h, -⟩
  · exact h
  · rw [hu] at h; cases h

/-- **The top of a new cap lies below the untyped's end** (the window `[aligned, aligned + win·2^z)` is inside it). -/
theorem utRt_newTopA {n : Nat} (hn : n < 15) {aligned us p sb : U64} {win j : Nat} (hj : j < win)
    (hsb : sb.val < 64) (h1 : p.val ≤ aligned.val)
    (h2 : aligned.val + win * 2 ^ (zA n us).val ≤ p.val + 2 ^ sb.val)
    (hfit : aligned.val + win * 2 ^ (zA n us).val ≤ 2 ^ 64) (d : Bool) :
    topA (newCapA n (bjA aligned (zA n us) j) us d) < p.val + 2 ^ sb.val := by
  have hpos := Nat.two_pow_pos (zA n us).val
  have hs1 : j * 2 ^ (zA n us).val + 2 ^ (zA n us).val ≤ win * 2 ^ (zA n us).val := by
    have := Nat.mul_le_mul_right (2 ^ (zA n us).val) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hz : (zA n us).val < 64 := by
    by_contra hz
    push_neg at hz
    have e1 : 2 ^ 64 ≤ 2 ^ (zA n us).val := Nat.pow_le_pow_right (by norm_num) hz
    have e2 : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hsb
    omega
  have hbj : (bjA aligned (zA n us) j).val = aligned.val + j * 2 ^ (zA n us).val := bjA_val (by omega)
  obtain ⟨-, ht⟩ := newCapA_range hn (bjA aligned (zA n us) j) us d hz (by omega)
  rw [ht]
  omega

/-- **`FrLamA` after Retype** (E0.5b): an old physical cap is disjoint from an untyped's free part or an untyped
containing it (`UtInvA.noov`), the new caps lie in the free part and are pairwise disjoint or the same slot. -/
theorem utRt_lamA {OS OS' : Set U64} {s s' : S} (h : FrLamA st OS s) {par : U64 → Option U64}
    (U : UtInvA st OS par s) {x p b i : U64} {d : Bool} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p b i d)
    (New : U64 → Prop)
    (hOldY : ∀ y ∈ OS', ¬ New y → ∀ (p0 rt : U64) (mp e : Bool) (asid va : U64),
      capA st s' y = .Frame p0 .Large rt false mp e asid va →
      ∃ y0 ∈ OS, ∃ (q0 rt0 : U64) (mp0 e0 : Bool) (a0 v0 : U64),
        capA st s y0 = .Frame q0 .Large rt0 false mp0 e0 a0 v0 ∧
        baseA (capA st s' y) = baseA (capA st s y0) ∧ topA (capA st s' y) = topA (capA st s y0))
    (hOldZ : ∀ z ∈ OS', ¬ New z → physA (capA st s' z) = true →
      ∃ z0 ∈ OS, physA (capA st s z0) = true ∧ baseA (capA st s' z) = baseA (capA st s z0) ∧
        topA (capA st s' z) = topA (capA st s z0) ∧
        (isFrA (capA st s z0) = true → Fl4ProofsA64.P1.W7.R.ST.revA st s z0 = false →
          isFrA (capA st s' z) = true ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s' z = false))
    (hNewR : ∀ y ∈ OS', New y → physA (capA st s' y) = true →
      p.val + i.val ≤ baseA (capA st s' y) ∧ topA (capA st s' y) < p.val + 2 ^ b.val)
    (hNewS : ∀ y ∈ OS', ∀ z ∈ OS', New y → New z → y ≠ z → physA (capA st s' y) = true →
      physA (capA st s' z) = true → DisjA (capA st s' y) (capA st s' z) ∨ WithinA (capA st s' y) (capA st s' z)) :
    FrLamA st OS' s' := by
  have hr := U.reg x hx (by rw [hcx]; exact physA_ut _ _ _ _)
  rw [hcx] at hr
  obtain ⟨r1, r2, -⟩ := ut_rangeA (capA_ut_b hcx) hr
  have bx : baseA (capA st s x) = p.val := by rw [hcx]; exact r1
  have tx : topA (capA st s x) = p.val + 2 ^ b.val - 1 := by rw [hcx]; exact r2
  have h2 : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
  intro y hy p0 rt mp e asid va hc z hz pz
  have fy : isFrA (capA st s' y) = true := by rw [hc]; rfl
  have py : physA (capA st s' y) = true := (utFr_physA fy).1
  by_cases ny : New y
  · obtain ⟨ylo, yhi⟩ := hNewR y hy ny py
    by_cases nz : New z
    · by_cases yz : y = z
      · subst yz; exact Or.inr (Or.inr ⟨le_refl _, le_refl _⟩)
      · exact (hNewS y hy z hz ny nz yz py pz).elim (fun d => Or.inl (Or.symm d)) fun w => Or.inr (Or.inr w)
    · obtain ⟨z0, hz0, pz0, bz, tz, -⟩ := hOldZ z hz nz pz
      rcases U.noov x hx p b i d hcx z0 hz0 pz0 with dj | ⟨-, wi⟩
      · left
        unfold DisjRA at dj
        unfold DisjA
        rw [bz, tz]
        omega
      · right; right
        unfold WithinA at wi ⊢
        rw [bx, tx] at wi
        rw [bz, tz]
        omega
  · obtain ⟨y0, hy0, q0, rt0, mp0, e0, a0, v0, hc0, b1, t1⟩ := hOldY y hy ny p0 rt mp e asid va hc
    have f0 : isFrA (capA st s y0) = true := by rw [hc0]; rfl
    have p0' : physA (capA st s y0) = true := (utFr_physA f0).1
    by_cases nz : New z
    · obtain ⟨zlo, zhi⟩ := hNewR z hz nz pz
      rcases U.noov x hx p b i d hcx y0 hy0 p0' with dj | ⟨hu, -⟩
      · left
        unfold DisjRA at dj
        unfold DisjA
        rw [b1, t1]
        omega
      · rw [(utFr_physA f0).2] at hu; cases hu
    · obtain ⟨z0, hz0, pz0, bz, tz, fr⟩ := hOldZ z hz nz pz
      rcases h y0 hy0 q0 rt0 mp0 e0 a0 v0 hc0 z0 hz0 pz0 with dj | ⟨f, r⟩ | w
      · left; unfold DisjA at dj ⊢; rw [b1, t1, bz, tz]; exact dj
      · right; left; exact fr f r
      · right; right; unfold WithinA at w ⊢; rw [b1, t1, bz, tz]; exact w

/-- **`FrBaseApartA` after Retype** (the base clause and the containment clause). -/
theorem utRt_frBaseA {OS OS' : Set U64} {s s' : S} (h : FrBaseApartA st OS s) {par : U64 → Option U64}
    (U : UtInvA st OS par s) {x p b i : U64} {d : Bool} (hx : x ∈ OS) (hcx : capA st s x = .Untyped p b i d)
    (New : U64 → Prop)
    (hsplit : ∀ y ∈ OS', isFrA (capA st s' y) = true ∨ RngKeyA (capA st s' y) →
      (∃ y0 ∈ OS, capA st s y0 = capA st s' y) ∨
        (New y ∧ p.val + i.val ≤ (ptrA (capA st s' y)).val ∧ (ptrA (capA st s' y)).val < p.val + 2 ^ b.val ∧
          (isFrA (capA st s' y) = true → topA (capA st s' y) < p.val + 2 ^ b.val)))
    (huni : ∀ y z, New y → New z → isFrA (capA st s' y) = true → ¬ RngKeyA (capA st s' z))
    (hl : FrLamA st OS' s') :
    FrBaseApartA st OS' s' := by
  refine ⟨fun y hy z hz fy kz e => ?_, fun y hy z hz fy kz => ?_, hl⟩
  · rcases hsplit y hy (Or.inl fy) with ⟨y0, hy0, ey⟩ | ⟨ny, y1, y2, -⟩ <;>
      rcases hsplit z hz (Or.inr kz) with ⟨z0, hz0, ez⟩ | ⟨nz, z1, z2, -⟩
    · exact h.1 y0 hy0 z0 hz0 (ey ▸ fy) (ez ▸ kz) (by rw [ey, ez]; exact e)
    · have f0 : isFrA (capA st s y0) = true := ey ▸ fy
      have := utRt_baseOffA U hx hcx hy0 (utFr_physA f0).1 (utFr_physA f0).2
      rw [ey, ← e] at this
      exact this ⟨z1, z2⟩
    · have k0 : RngKeyA (capA st s z0) := ez ▸ kz
      have := utRt_baseOffA U hx hcx hz0 k0.1 k0.2.1
      rw [ez, e] at this
      exact this ⟨y1, y2⟩
    · exact huni y z ny nz fy kz
  · rintro ⟨c1, c2⟩
    rcases hsplit y hy (Or.inl fy) with ⟨y0, hy0, ey⟩ | ⟨ny, y1, y2, yt⟩ <;>
      rcases hsplit z hz (Or.inr kz) with ⟨z0, hz0, ez⟩ | ⟨nz, z1, z2, -⟩
    · refine h.2.1 y0 hy0 z0 hz0 (ey ▸ fy) (ez ▸ kz) ⟨?_, ?_⟩
      · rw [ey, ez]; exact c1
      · rw [ey, ez]; exact c2
    · have f0 : isFrA (capA st s y0) = true := ey ▸ fy
      have hd := utRt_disjA U hx hcx hy0 (utFr_physA f0).1 (utFr_physA f0).2
      rw [ey] at hd
      unfold DisjRA at hd
      have hb : baseA (capA st s' z) = (ptrA (capA st s' z)).val := rfl
      omega
    · have k0 : RngKeyA (capA st s z0) := ez ▸ kz
      have := utRt_baseOffA U hx hcx hz0 k0.1 k0.2.1
      rw [ez] at this
      have hy1 : baseA (capA st s' y) = (ptrA (capA st s' y)).val := rfl
      have hz1 : baseA (capA st s' z) = (ptrA (capA st s' z)).val := rfl
      have ht := yt fy
      exact this ⟨by omega, by omega⟩
    · exact huni y z ny nz fy kz

/-- **`DevFrDisjA` after Retype.** -/
theorem utRt_devFrDisjA {H H' : Heap} {OS OS' : Set U64} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (h : DevFrDisjA st H OS s σ) {par : U64 → Option U64} (U : UtInvA st OS par s) {x p b i : U64} {d : Bool}
    (hx : x ∈ OS) (hcx : capA st s x = .Untyped p b i d)
    (hsplit : ∀ y ∈ OS', ∀ q size rights mapped ept asid va,
      capA st s' y = .Frame q size rights true mapped ept asid va →
      (∃ y0 ∈ OS, capA st s y0 = capA st s' y) ∨
        ∀ k, H' q = some k → (∃ bits, k = .other bits) ∧
          ∃ dev pg, σ'.kheap (specPtr q) = some (.archObj (.dataPage dev pg)))
    (hkeep : ∀ q : U64, ¬ (p.val + i.val ≤ q.val ∧ q.val < p.val + 2 ^ b.val) →
      H' q = H q ∧ ∀ dev pg, σ.kheap (specPtr q) = some (.archObj (.dataPage dev pg)) →
        σ'.kheap (specPtr q) = some (.archObj (.dataPage dev pg))) :
    DevFrDisjA st H' OS' s' σ' := by
  intro y hy q size rights mapped ept asid va hc k hk
  rcases hsplit y hy q size rights mapped ept asid va hc with ⟨y0, hy0, e⟩ | hnew
  · have hc0 : capA st s y0 = .Frame q size rights true mapped ept asid va := e.trans hc
    have f0 : isFrA (capA st s y0) = true := by rw [hc0]; rfl
    have off := utRt_baseOffA U hx hcx hy0 (utFr_physA f0).1 (utFr_physA f0).2
    have eq : ptrA (capA st s y0) = q := by
      have := ptrA_eq (capA st s y0)
      rw [hc0] at this ⊢
      simpa [capability.Cap.ptr] using this.symm
    rw [eq] at off
    obtain ⟨eH, ks⟩ := hkeep q off
    obtain ⟨hb, dev, pg, hp⟩ := h y0 hy0 q size rights mapped ept asid va hc0 k (eH ▸ hk)
    exact ⟨hb, dev, pg, ks dev pg hp⟩
  · exact hnew k hk

end caps

/-! ## Closure item D -/

/-- Every `other` object a Retype adds is nonempty. -/
theorem utNewKind_other_posA {n us z : Nat} (h : newKind n us = some (.other z)) : 0 < z := by
  unfold newKind at h
  split_ifs at h <;> simp at h <;> omega

theorem utRt_thPosA {th th' : TypedHeapA} (h : ∀ p z, th p = some (.other z) → 0 < z)
    (hsplit : ∀ p z, th' p = some (.other z) → th p = some (.other z) ∨ ∃ n us, newKind n us = some (.other z)) :
    ∀ p z, th' p = some (.other z) → 0 < z := fun p z hz => by
  rcases hsplit p z hz with k | ⟨n, us, k⟩
  · exact h p z k
  · exact utNewKind_other_posA k

/-! ## Closure item E, Retype side -/

section dead
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- Retype keeps every non-null cap's object named: a slot of `OS` stays in `OS'` with the same cap, or is the
untyped itself (whose base is unchanged). So an object dead after was dead before. -/
theorem utRt_deadMonoA {OS OS' : Set U64} {s s' : S} {x p b i i' : U64} {d : Bool}
    (hcx : capA st s x = .Untyped p b i d) (hcx' : capA st s' x = .Untyped p b i' d)
    (hx : x ∈ OS')
    (hk : ∀ u ∈ OS, u ≠ x → capA st s u ≠ .Null → u ∈ OS' ∧ capA st s' u = capA st s u) {k : DKindA} {q : U64}
    (h : DeadA st OS' k s' q) : DeadA st OS k s q := by
  intro u hu hp
  by_cases e : u = x
  · rw [e, hcx] at hp; exact not_namesD_untypedA _ _ _ _ _ _ hp
  · have hnn : capA st s u ≠ .Null := fun hn => by
      rw [hn] at hp; exact not_namesD_nullA _ _ hp
    obtain ⟨hu', ec⟩ := hk u hu e hnn
    exact h u hu' (ec ▸ hp)

theorem utRt_tvcpuA {T T' OS OS' : Set U64} {s s' : S}
    (h : ∀ t ∈ T, DeadA st OS .tcb s t → L.mem s (wa t 3664#u64) = 0#u64)
    (mono : ∀ t ∈ T, DeadA st OS' .tcb s' t → DeadA st OS .tcb s t)
    (hsplit : ∀ t ∈ T', (t ∈ T ∧ L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∨
      L.mem s' (wa t 3664#u64) = 0#u64) :
    ∀ t ∈ T', DeadA st OS' .tcb s' t → L.mem s' (wa t 3664#u64) = 0#u64 := fun t ht hd => by
  rcases hsplit t ht with ⟨old, e⟩ | z
  · rw [e]; exact h t old (mono t old hd)
  · exact z

/-- **A new TCB has no VCPU**: `create_object` does not write the VCPU word (`ut_createTcbA`'s write set). -/
theorem ut_createTcb_vcpuA {s s' : S} {t nb hd : U64} (ht : TcbAddr t)
    (hw : WritesIn st s s' (fun b => utTcbInitA t b ∨ b = wa nb 88#u64 ∨ (hd ≠ 0#u64 ∧ b = wa hd 3584#u64)))
    (hN : utOffTcbA t (wa nb 88#u64)) (hH : hd ≠ 0#u64 → utOffTcbA t (wa hd 3584#u64))
    (h0 : L.mem s (wa t 3664#u64) = 0#u64) : L.mem s' (wa t 3664#u64) = 0#u64 := by
  have hv : (wa t 3664#u64).val = t.val + 3664 := ut_tcbWordA ht (by decide)
  have hal : Aligned (wa t 3664#u64) := by
    have := ht.align
    show _ % 8 = 0
    rw [hv]; omega
  have inT : ¬ utOffTcbA t (wa t 3664#u64) := fun h => by unfold utOffTcbA at h; omega
  rw [hw.mem_eq hal ?_]
  · exact h0
  rintro (hi | e | ⟨hz, e⟩)
  · have ne : ∀ c : U64, c.val < 4096 → c.val ≠ 3664 → wa t 3664#u64 ≠ wa t c := fun c hc hne e => by
      have := congrArg UScalar.val e
      rw [hv, ut_tcbWordA ht hc] at this
      omega
    rcases hi with ⟨j, hj, e⟩ | e | ⟨w, hw8, e⟩ | e | e
    · have := congrArg UScalar.val e
      rw [hv, regA_val ht hj] at this
      omega
    · exact ne _ (by simp) (by simp) e
    · have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
        show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ne _ (by rw [hk]; omega) (by rw [hk]; omega) e
    · exact ne _ (by simp) (by simp) e
    · exact ne _ (by simp) (by simp) e
  · exact inT (by rw [e]; exact hN)
  · exact inT (by rw [e]; exact hH hz)

end dead

end

end Fl4ProofsA64.P3
