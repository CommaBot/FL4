/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **the `J5A` window loop of a creation** (`cdt.insert`s).

* **`utJ5_sraPhysA`**, **`utJ5_sraMeetA`**: caps that are `same_region_as` agree on being physical, and the second
  starts where the first does or inside it.
* **`utJ5_afterSrcA`**: no cap after the source in its chain is in a new cap's region (`hc_bdg`, `hdest_after`,
  `hdest_ca`).
* **`utRetype_j5A`**: after a non-reset Retype, `MdbInvA` at the grown ghost (`utGA` / `utPA`), `IrqRunA`, and every
  `IrqHandler` cap in the grown chains was there before. Per insert: `utJ5_insA`.

Facts about the old caps come from the old tree (`TreeA`: `UtInvA.noov` / `drange` / `inc` / `anc`). No named
premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtJ5InsA
import Fl4ProofsA64.P3.UtJ5SraA
import Fl4ProofsA64.P3.UtRtCdtA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST Classical

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 4000000 in
theorem utJ5_sraPhysA {a b : capability.Cap} (h : sraA a b = true) : physA a = physA b := by
  have e : objects.cap_is_physical a = objects.cap_is_physical b := by
    cases a <;> cases b
    all_goals try rfl
    all_goals try (rw [sraA_of_eq (v := false) rfl] at h; exact Bool.noConfusion h)
    all_goals
      exfalso
      rw [sraA_of_eq (v := false) (by simp [objects.same_region_as, objects.cap_is_physical])] at h
      exact Bool.noConfusion h
  rw [physA_eq, physA_eq] at e
  exact okinj e

theorem utJ5_capPtrA {a b : capability.Cap} (h : capability.Cap.ptr a = capability.Cap.ptr b) : ptrA a = ptrA b := by
  rw [ptrA_eq, ptrA_eq] at h
  exact okinj h

set_option maxHeartbeats 4000000 in
theorem utJ5_sraMeetA {a b : capability.Cap} (h : sraA a b = true) (hb : physA b = true) :
    baseA b = baseA a ∨ (baseA a ≤ baseA b ∧ baseA b ≤ topA a) := by
  by_cases hu : isUtA a = true
  · cases a <;> simp [isUtA] at hu
    case Untyped p sb fi d =>
      rw [sraA_ut] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, h2, h3, h4⟩ := h
      refine Or.inr ⟨?_, ?_⟩
      · show (ptrA (capability.Cap.Untyped p sb fi d)).val ≤ (ptrA b).val
        rw [ptrA_ut]; exact h2
      · show (ptrA b).val ≤ (wa (ptrA (capability.Cap.Untyped p sb fi d)) (mskA (sizeA (.Untyped p sb fi d)))).val
        rw [ptrA_ut, sizeA_ut]
        exact le_trans (show (ptrA b).val ≤ (wa (ptrA b) (mskA (sizeA b))).val from h4) h3
  · have hpb : objects.cap_is_physical b = ok true := by rw [physA_eq, hb]
    rcases utJ5_sraNonUtA (by simpa using hu) hpb h with e | ⟨fa, fb⟩
    · refine Or.inl ?_
      unfold baseA; rw [utJ5_capPtrA e]
    · cases a <;> simp [isFrA] at fa
      cases b <;> simp [isFrA] at fb
      rename_i pa za c1 c2 c3 c4 c5 c6 pb zb d1 d2 d3 d4 d5 d6
      obtain ⟨ia, hia⟩ : ∃ i, capability.FrameSize.bits za = ok i := by
        cases za <;> exact ⟨_, rfl⟩
      obtain ⟨ib, hib⟩ : ∃ i, capability.FrameSize.bits zb = ok i := by
        cases zb <;> exact ⟨_, rfl⟩
      have ea : sizeA (.Frame pa za c1 c2 c3 c4 c5 c6) = ia := sizeA_of (by simp [objects.cap_size_bits, hia])
      have p1 : ptrA (.Frame pa za c1 c2 c3 c4 c5 c6) = pa := ptrA_of rfl
      have p2 : ptrA (.Frame pb zb d1 d2 d3 d4 d5 d6) = pb := ptrA_of rfl
      have key : pa ≤ pb ∧ wa pa (mskA ia) ≥ wa pb (mskA ib) ∧ pb ≤ wa pb (mskA ib) := by
        have e := sraA_eq (.Frame pa za c1 c2 c3 c4 c5 c6) (.Frame pb zb d1 d2 d3 d4 d5 d6)
        rw [h] at e
        simp only [objects.same_region_as, hia, hib, mskA_eq, bind_ok, lift] at e
        split_ifs at e with g1 g2
        · refine ⟨g1, g2, ?_⟩
          simpa using okinj e
        all_goals exact absurd (okinj e) (by simp)
      refine Or.inr ⟨?_, ?_⟩
      · unfold baseA
        rw [p1, p2]
        exact key.1
      · unfold baseA topA
        rw [ea, p1, p2]
        exact le_trans (show pb.val ≤ (wa pb (mskA ib)).val from key.2.2) key.2.1

/-- An untyped that is `same_region_as` a cap spans it. -/
theorem utJ5_sraUtSpanA {a b : capability.Cap} (hu : isUtA a = true) (h : sraA a b = true) :
    baseA a ≤ baseA b ∧ topA b ≤ topA a := by
  cases a <;> simp [isUtA] at hu
  case Untyped p sb fi d =>
    rw [sraA_ut] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, h2, h3, -⟩ := h
    refine ⟨?_, ?_⟩
    · show (ptrA (capability.Cap.Untyped p sb fi d)).val ≤ (ptrA b).val
      rw [ptrA_ut]; exact h2
    · show (wa (ptrA b) (mskA (sizeA b))).val ≤
        (wa (ptrA (capability.Cap.Untyped p sb fi d)) (mskA (sizeA (.Untyped p sb fi d)))).val
      rw [ptrA_ut, sizeA_ut]
      exact h3

/-- ... and an untyped spanning a physical, non-wrapping cap is `same_region_as` it. -/
theorem utJ5_sraUtOfA {p sb fi : U64} {d : Bool} {c : capability.Cap} (hp : physA c = true)
    (h1 : p.val ≤ baseA c) (h2 : topA c ≤ topA (.Untyped p sb fi d)) (h3 : baseA c ≤ topA c) :
    sraA (.Untyped p sb fi d) c = true := by
  rw [sraA_ut, hp, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have e : topA (.Untyped p sb fi d) = (wa p (mskA sb)).val := by unfold topA; rw [ptrA_ut, sizeA_ut]
  rw [e] at h2
  exact ⟨h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- A new cap of any type but a zombie is in its own region. -/
theorem utJ5_selfA {n : Nat} (hn : n < 15) (base us : U64) (dev : Bool)
    (hb : baseA (newCapA n base us dev) ≤ topA (newCapA n base us dev)) :
    sraA (newCapA n base us dev) (newCapA n base us dev) = true := by
  by_cases hu : isUtA (newCapA n base us dev) = true
  · have e := (newCapA_ut hu).2
    rw [e] at hb ⊢
    refine utJ5_sraUtOfA (physA_ut _ _ _ _) ?_ (le_refl _) hb
    unfold baseA; rw [ptrA_ut]
  · have fr : ∀ (p : U64) (z : capability.FrameSize) (r : U64) (d x y : Bool) (m a : U64),
        baseA (.Frame p z r d x y m a) ≤ topA (.Frame p z r d x y m a) →
        sraA (.Frame p z r d x y m a) (.Frame p z r d x y m a) = true := by
      intro p z r d x y m a h
      obtain ⟨i, hi⟩ : ∃ i, capability.FrameSize.bits z = ok i := by cases z <;> exact ⟨_, rfl⟩
      have es : sizeA (.Frame p z r d x y m a) = i := sizeA_of (by simp [objects.cap_size_bits, hi])
      have ep : ptrA (.Frame p z r d x y m a) = p := ptrA_of rfl
      unfold baseA topA at h
      rw [es, ep] at h
      apply sraA_of_eq
      simp only [objects.same_region_as, hi, mskA_eq, bind_ok, lift]
      have h' : p ≤ wa p (mskA i) := h
      simp [h']
    revert hu hb
    apply newCapA_ind (fun c => baseA c ≤ topA c → ¬ isUtA c = true → sraA c c = true)
    all_goals intros
    all_goals rename_i hb hu
    all_goals first
      | exact absurd rfl hu
      | (with_reducible exact fr _ _ _ _ _ _ _ _ hb)
      | (apply sraA_of_eq; simp [objects.same_region_as, objects.cap_is_physical])

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

/-- The old tree's facts a creation window `[A, A + w·k)` in the free part of `src` needs, and the new caps. -/
structure UtWinA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (par : U64 → Option U64) (s : S)
    (src p sb fi : U64) (dev : Bool) (A k w : Nat) (cj : Nat → capability.Cap) : Prop where
  U : UtInvA st OS par s
  hP : ParIn OS par
  hsrc : src ∈ OS
  hcs : capA st s src = .Untyped p sb fi dev
  hfi : fi.val < 2 ^ sb.val
  hA : p.val + fi.val ≤ A
  hAw : A + w * k ≤ p.val + 2 ^ sb.val
  hk : 1 ≤ k
  cphys : ∀ j, j < w → physA (cj j) = true
  cbase : ∀ j, j < w → baseA (cj j) = A + j * k
  ctop : ∀ j, j < w → topA (cj j) = A + j * k + k - 1

namespace UtWinA
variable {par : U64 → Option U64} {s : S} {src p sb fi : U64} {dev : Bool} {A k w : Nat}
  {cj : Nat → capability.Cap} (h : UtWinA st OS par s src p sb fi dev A k w cj)
include h

theorem srcR : baseA (capability.Cap.Untyped p sb fi dev) = p.val ∧
    topA (capability.Cap.Untyped p sb fi dev) = p.val + 2 ^ sb.val - 1 ∧ p.val + 2 ^ sb.val ≤ 2 ^ 64 := by
  have hr := h.U.reg src h.hsrc (by rw [h.hcs]; exact physA_ut _ _ _ _)
  rw [h.hcs] at hr
  exact ut_rangeA (capA_ut_b h.hcs) hr

theorem inW {j : Nat} (hj : j < w) : p.val + fi.val ≤ A + j * k ∧ A + j * k + k ≤ p.val + 2 ^ sb.val := by
  have h1 : (j + 1) * k ≤ w * k := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at h1
  have := h.hA
  have := h.hAw
  omega

theorem apart {j l : Nat} (hj : j < w) (hl : l < w) (ne : j ≠ l) :
    ¬ (A + j * k ≤ A + l * k ∧ A + l * k ≤ A + j * k + k - 1) := by
  rintro ⟨h1, h2⟩
  have hk := h.hk
  rcases Nat.lt_or_gt_of_ne ne with g | g
  · have : (j + 1) * k ≤ l * k := Nat.mul_le_mul_right _ g
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · have : (l + 1) * k ≤ j * k := Nat.mul_le_mul_right _ g
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Two new caps are in different regions. -/
theorem newNew {j l : Nat} (hj : j < w) (hl : l < w) (ne : j ≠ l) : sraA (cj j) (cj l) = false := by
  cases e : sraA (cj j) (cj l)
  · rfl
  have hk := h.hk
  refine absurd ?_ (h.apart hj hl ne)
  rcases utJ5_sraMeetA e (h.cphys l hl) with g | g
  · rw [h.cbase l hl, h.cbase j hj] at g
    omega
  · rw [h.cbase l hl, h.cbase j hj, h.ctop j hj] at g
    exact g

/-- A new cap is not `same_region_as` the source (the window holds two). -/
theorem newSrc {j l : Nat} (hj : j < w) (hl : l < w) (ne : j ≠ l) (i : U64) :
    sraA (cj j) (.Untyped p sb i dev) = false := by
  cases hu : isUtA (cj j)
  · exact utJ5_sraNonUt_utA hu _ _ _ _
  cases e : sraA (cj j) (.Untyped p sb i dev)
  · rfl
  have s1 := utJ5_sraUtSpanA hu e
  have r : baseA (capability.Cap.Untyped p sb i dev) = p.val ∧
      topA (capability.Cap.Untyped p sb i dev) = p.val + 2 ^ sb.val - 1 := by
    obtain ⟨e1, e2, -⟩ := ut_rng p sb i fi dev dev
    exact ⟨e1.trans h.srcR.1, e2.trans h.srcR.2.1⟩
  rw [r.1, r.2, h.cbase j hj, h.ctop j hj] at s1
  have a := h.inW hj
  have b := h.inW hl
  have hk := h.hk
  refine absurd ?_ (h.apart hj hl ne)
  omega

/-- **An old physical cap against the window**: apart from the free part, or an untyped spanning the source. -/
theorem old {y : U64} (hy : y ∈ OS) (hp : physA (capA st s y) = true) :
    (DisjRA (capA st s y) (p.val + fi.val) (p.val + 2 ^ sb.val) ∨
      (isUtA (capA st s y) = true ∧ WithinA (capA st s src) (capA st s y))) ∧
      baseA (capA st s y) ≤ topA (capA st s y) :=
  ⟨h.U.noov src h.hsrc p sb fi dev h.hcs y hy hp, h.U.reg y hy hp⟩

/-- **An old cap that is `same_region_as` the source is, against a new cap, as against the source.** -/
theorem oldLeft {y : U64} (hy : y ∈ OS) {j : Nat} (hj : j < w) (i : U64)
    (hsub : sraA (.Untyped p sb i dev) (cj j) = true) :
    sraA (capA st s y) (cj j) = sraA (capA st s y) (.Untyped p sb i dev) := by
  have r : baseA (capability.Cap.Untyped p sb i dev) = p.val ∧
      topA (capability.Cap.Untyped p sb i dev) = p.val + 2 ^ sb.val - 1 := by
    obtain ⟨e1, e2, -⟩ := ut_rng p sb i fi dev dev
    exact ⟨e1.trans h.srcR.1, e2.trans h.srcR.2.1⟩
  have a := h.inW hj
  have hk := h.hk
  have hfi := h.hfi
  have e0 : p ≤ p := le_refl _
  by_cases hp : physA (capA st s y) = true
  swap
  · have f : ∀ b, physA b = true → sraA (capA st s y) b = false := fun b hb => by
      cases e : sraA (capA st s y) b
      · rfl
      exact absurd ((utJ5_sraPhysA e).trans hb) hp
    rw [f _ (h.cphys j hj), f _ (physA_ut _ _ _ _)]
  obtain ⟨c, reg⟩ := h.old hy hp
  rcases c with dis | ⟨hu, wi⟩
  · have f1 : sraA (capA st s y) (cj j) = false := by
      cases e : sraA (capA st s y) (cj j)
      · rfl
      have m := utJ5_sraMeetA e (h.cphys j hj)
      rw [h.cbase j hj] at m
      rcases dis with d | d <;> rcases m with m | m <;> omega
    have f2 : sraA (capA st s y) (.Untyped p sb i dev) = false := by
      cases hu : isUtA (capA st s y)
      · exact utJ5_sraNonUt_utA hu _ _ _ _
      cases e : sraA (capA st s y) (.Untyped p sb i dev)
      · rfl
      have sp := utJ5_sraUtSpanA hu e
      rw [r.1, r.2] at sp
      rcases dis with d | d <;> omega
    rw [f1, f2]
  · obtain ⟨w1, w2⟩ := wi
    rw [h.hcs, h.srcR.1] at w1
    rw [h.hcs, h.srcR.2.1] at w2
    obtain ⟨q, qb, qi, qd, e⟩ : ∃ q qb qi qd, capA st s y = .Untyped q qb qi qd := by
      revert hu
      cases capA st s y <;> simp [isUtA]
    rw [e] at w1 w2 reg ⊢
    have bq : baseA (capability.Cap.Untyped q qb qi qd) = q.val := by unfold baseA; rw [ptrA_ut]
    have f1 : sraA (.Untyped q qb qi qd) (cj j) = true := by
      refine utJ5_sraUtOfA (h.cphys j hj) ?_ ?_ ?_
      · rw [h.cbase j hj]; omega
      · rw [h.ctop j hj]; omega
      · rw [h.cbase j hj, h.ctop j hj]; omega
    have f2 : sraA (.Untyped q qb qi qd) (.Untyped p sb i dev) = true := by
      refine utJ5_sraUtOfA (physA_ut _ _ _ _) ?_ ?_ ?_
      · rw [r.1]; omega
      · rw [r.2]; omega
      · rw [r.1, r.2]; omega
    rw [f1, f2]

/-- **An old cap other than the source that is no ancestor of it is in no new cap's region** (`hc_bdg`,
`hdest_after`, `hdest_ca`). -/
theorem newOld {y : U64} (hy : y ∈ OS) (ne : y ≠ src) (hanc : ¬ Mdb.Desc par src y) {j : Nat} (hj : j < w) :
    sraA (cj j) (capA st s y) = false := by
  cases e : sraA (cj j) (capA st s y)
  · rfl
  exfalso
  have hp : physA (capA st s y) = true := (utJ5_sraPhysA e).symm.trans (h.cphys j hj)
  have a := h.inW hj
  have hk := h.hk
  obtain ⟨c, reg⟩ := h.old hy hp
  have m := utJ5_sraMeetA e hp
  rw [h.cbase j hj, h.ctop j hj] at m
  have m' : A + j * k ≤ baseA (capA st s y) ∧ baseA (capA st s y) ≤ A + j * k + k - 1 := by
    rcases m with m | m
    · omega
    · exact m
  rcases c with dis | ⟨hu, wi⟩
  · rcases dis with d | d <;> omega
  obtain ⟨w1, w2⟩ := wi
  rw [h.hcs, h.srcR.1] at w1
  rw [h.hcs, h.srcR.2.1] at w2
  have fi0 : fi.val = 0 := by omega
  have by0 : baseA (capA st s y) = p.val := by omega
  have cu : isUtA (cj j) = true := by
    cases cu : isUtA (cj j)
    · obtain ⟨q, qb, qi, qd, eq⟩ : ∃ q qb qi qd, capA st s y = .Untyped q qb qi qd := by
        revert hu
        cases capA st s y <;> simp [isUtA]
      rw [eq, utJ5_sraNonUt_utA cu] at e
      exact Bool.noConfusion e
    · rfl
  have ndis : ¬ DisjA (capA st s y) (capA st s src) := by
    unfold DisjA
    rw [h.hcs, h.srcR.1, h.srcR.2.1]
    omega
  rcases h.U.drange src h.hsrc p sb fi dev h.hcs y hy ne hp ndis with d | d
  · have i := (h.U.inc src h.hsrc p sb fi dev h.hcs y d).2.2
    omega
  · exact hanc d

end UtWinA

/-- A cap after `src` in its chain is no ancestor of `src`. -/
theorem utJ5_afterNotAncA {par : U64 → Option U64} {G : List (List U64)} (hOk : Mdb.MdbOK par G)
    {ch A B : List U64} (hch : ch ∈ G) {src v : U64} (e : ch = A ++ src :: B) (hv : v ∈ B) :
    v ≠ src ∧ ¬ Mdb.Desc par src v := by
  have nd := (List.nodup_flatten.1 hOk.nodup).1 ch hch
  obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hv
  have nd' := nd
  rw [e] at nd'
  have x := List.nodup_append.1 nd'
  have x2 := List.nodup_cons.1 x.2.1
  refine ⟨fun q => x2.1 (by rw [← q]; simp), fun d => ?_⟩
  have e' : ch = (A ++ src :: B1) ++ v :: B2 := by rw [e]; simp
  have m := Mdb.desc_after (hOk.seg ch hch) e' d
  rw [e'] at nd
  exact (List.nodup_append.1 nd).2.2 src (by simp) src (List.mem_cons_of_mem _ m) rfl

variable {A : Type} {ar : machine.Arch A}

/-- **One insert of the window loop keeps `MdbInvA`** (module docstring). -/
theorem utJ5_stepA (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64} {s s1 s' : S}
    {src p sb fi : U64} {dev : Bool} (hT : TreeA st OS G par s) (hsrc : src ∈ OS)
    (hcs : capA st s src = .Untyped p sb fi dev) (hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s src = true)
    {base z : U64} {w i : Nat} {dslot : Nat → U64} {cj : Nat → capability.Cap}
    (W : UtWinA st OS par s src p sb fi dev base.val (2 ^ z.val) w cj)
    {nfi : U64} (h1c : capA st s1 src = .Untyped p sb nfi dev)
    (h1k : ∀ x ∈ OS, x ≠ src → capA st s1 x = capA st s x)
    (h1r : ∀ y ∈ OS, L.mem s1 (wa y 24#u64) = L.mem s (wa y 24#u64))
    (hi : i < w) (h : UtLoopA st OS G par s1 src dslot cj s' i)
    (hI : MdbInvA st (utGA src dslot G i) (utPA src dslot par i) s')
    (hdO : ∀ j, j < w → dslot j ∈ OS) (hdn : ∀ j, j < w → capA st s (dslot j) = .Null)
    (hdc : ∀ j, j < w → obj.sext48 (dslot j) = ok (dslot j))
    (hinj : ∀ j l, j < w → l < w → dslot j = dslot l → j = l) (hsn : ∀ j, j < w → src ≠ dslot j)
    (hwf : ∀ j, j < w → CapRt.EncWf (cj j))
    (hself : isZbA (cj i) = false → sraA (cj i) (cj i) = true)
    (hin : sraA (.Untyped p sb nfi dev) (cj i) = true) :
    cdt.insert_new_cap st s' src (dslot i) (cj i) ⦃ s'' =>
      MdbInvA st (utGA src dslot G (i + 1)) (utPA src dslot par (i + 1)) s'' ⦄ := by
  obtain ⟨hM, hOk, hsG, h1, h2, h3, h4, -⟩ := h
  have hs1n : ∀ j, j < w → capA st s1 (dslot j) = .Null := fun j hj => by
    rw [h1k _ (hdO j hj) (fun e => hsn j hj e.symm)]; exact hdn j hj
  have hne : ∀ j, j < i → dslot i ≠ dslot j := fun j hj e => by
    have := hinj i j hi (by omega) e; omega
  have hd0 : capA st s' (dslot i) = .Null := by rw [h1 _ (hdO i hi) hne]; exact hs1n i hi
  -- the source at the loop state
  have hsrc1 : capA st s' src = .Untyped p sb nfi dev :=
    (h1 src hsrc fun j hj => hsn j (by omega)).trans h1c
  have hrv' : Fl4ProofsA64.P1.W7.R.ST.revA st s' src = true := by
    unfold Fl4ProofsA64.P1.W7.R.ST.revA at hrev ⊢
    rw [show (281474976710656#u64 : U64) = RVB from rfl] at hrev ⊢
    rw [h4 src hsrc fun j hj => hsn j (by omega), h1r src hsrc]
    exact hrev
  -- a member is a new cap or an old one
  have mem : ∀ a ∈ (utGA src dslot G i).flatten, (∃ j, j < i ∧ a = dslot j ∧ capA st s' a = cj j) ∨
      (a ∈ OS ∧ (∀ j, j < i → a ≠ dslot j) ∧ (a ≠ src → capA st s' a = capA st s a)) := by
    intro a ha
    obtain ⟨aOS, an⟩ := (hM.members a).1 ha
    by_cases ex : ∃ j, j < i ∧ a = dslot j
    · obtain ⟨j, hj, e⟩ := ex
      exact Or.inl ⟨j, hj, e, e ▸ h2 j hj⟩
    · have nd : ∀ j, j < i → a ≠ dslot j := fun j hj e => ex ⟨j, hj, e⟩
      exact Or.inr ⟨aOS, nd, fun ns => (h1 a aOS nd).trans (h1k a aOS ns)⟩
  have hdesc : ∀ x, Mdb.Desc (utPA src dslot par i) src x ↔ Mdb.Desc par src x := fun x => by
    rw [h3]
    constructor
    · rintro (g | ⟨j, hj, e, -⟩)
      · exact g
      · exact absurd e (hsn j (by omega))
    · exact Or.inl
  -- no cap after the source is in the new cap's region
  have after : ∀ ch ∈ utGA src dslot G i, ∀ P B : List U64, ch = P ++ src :: B → ∀ v ∈ B,
      sraA (cj i) (capA st s' v) = false := by
    intro ch hch P B e v hv
    obtain ⟨vs, va⟩ := utJ5_afterNotAncA hOk hch e hv
    have vm : v ∈ (utGA src dslot G i).flatten :=
      List.mem_flatten.2 ⟨ch, hch, by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩
    rcases mem v vm with ⟨j, hj, -, c⟩ | ⟨vOS, -, c⟩
    · rw [c]; exact W.newNew hi (by omega) (by omega)
    · rw [c vs]
      exact W.newOld vOS vs (fun d => va ((hdesc v).2 d)) hi
  have nxt : NxA st s' src ≠ 0#u64 → sraA (cj i) (capA st s' (NxA st s' src)) = false := by
    intro hn
    obtain ⟨ch, hch, hs⟩ := List.mem_flatten.1 hsG
    obtain ⟨P, B, e⟩ := List.append_of_mem hs
    cases B with
    | nil => exact absurd (hM.last ch hch src (by rw [e]; simp)) hn
    | cons b B =>
      rw [nx_split hM hch e]
      exact after ch hch P (b :: B) e b List.mem_cons_self
  have R := utJ5_insA hO hM hOk hI (src := src) (dest := dslot i) (nc := cj i) hsG (hdO i hi) hd0 (hdc i hi)
    (hwf i hi) hrv' (by rw [hsrc1]; rfl) (fun _ hn => nxt hn) hself (by rw [hsrc1]; exact hin)
    (fun a ha => by
      unfold srMA
      rw [hsrc1]
      rcases mem a ha with ⟨j, hj, -, c⟩ | ⟨aOS, -, c⟩
      · rw [c, W.newNew (by omega) hi (by omega), W.newSrc (by omega) hi (by omega) nfi]
      · by_cases asr : a = src
        · rw [asr, hsrc1, hin, sraA_self hin]
        · rw [c asr]
          exact W.oldLeft aOS hi nfi hin)
    (fun a ha d => by
      rw [hdesc] at d
      have aOS := (desc_in W.hP d).2
      have ut : isUtA (capA st s a) = true := W.U.anc a src d (by rw [hcs]; rfl)
      have e : isUtA (capA st s' a) = true := by
        rcases mem a ha with ⟨j, hj, e, -⟩ | ⟨-, -, c⟩
        · rw [e, hdn j (by omega)] at ut
          exact absurd ut (by simp [isUtA])
        · by_cases asr : a = src
          · rw [asr, hsrc1]; rfl
          · rw [c asr]; exact ut
      revert e
      cases capA st s' a <;> simp [isUtA, isBadgedA])
    (fun hn => by
      unfold isPFA
      rw [nxt hn]
      simp)
    (fun s'' kp ec ch hch P B e => by
      have nm : ∀ v ∈ B, srMA st s'' (dslot i) v = false := fun v hv => by
        have vm : v ∈ (utGA src dslot G i).flatten :=
          List.mem_flatten.2 ⟨ch, hch, by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩
        unfold srMA
        rw [ec, (kp v vm).1]
        exact after ch hch P B e v hv
      have ca : ∀ l : List U64, (∀ v ∈ l, v ∈ B) → Mdb.CA (srFA st s'') (dslot i) l := by
        intro l
        induction l with
        | nil => intro _; trivial
        | cons v l ih =>
          intro sub
          refine ⟨fun h0 x hx => ?_, ih fun y hy => sub y (List.mem_cons_of_mem _ hy)⟩
          unfold srFA at h0 ⊢
          rw [nm v (sub v List.mem_cons_self)] at h0
          rw [nm x (sub x (List.mem_cons_of_mem _ hx))]
          exact h0
      exact ca B fun _ h => h)
  rw [utPA_succ] at R
  exact R

/-- **The window loop of a creation keeps J5's MDB facts** (module docstring). -/
theorem utRetype_j5A (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hT : TreeA st OS G par s) (hI : MdbInvA st G par s) (hR : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s) (a : A) {src p sb fi : U64}
    {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev) (hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s src = true)
    (nt us dcn off len base : U64) (device : Bool) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hfi : fi.val < 2 ^ sb.val) (hA : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    {Zq : S → Nat → Prop}
    (hCOZ : ∀ (s' : S) (a' : A) (j : Nat), j < len.val → Zq s' j →
      objects.create_object st ar s' a' nt (bjA base (zA nt.val us) j) us device ⦃ r =>
        r.1 = newCapA nt.val (bjA base (zA nt.val us) j) us device ∧ OSKeep st OS s' r.2.1 ∧ Zq r.2.1 (j + 1) ⦄)
    (hZW : ∀ (s1 s2 : S) (j : Nat), Zq s1 j → WritesIn st s1 s2 (W7.CapW T Ω Sg) → Zq s2 j)
    (hZ0 : ∀ s1 : S, WritesIn st s s1 (fun b => b = src ∨ b = wa src 8#u64) → Zq s1 0)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r =>
      (MdbInvA st (utGA src (djA dcn off) G len.val) (utPA src (djA dcn off) par len.val) r.2.1 ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA src (djA dcn off) G len.val) r.2.1 ∧
      (∀ y ∈ (utGA src (djA dcn off) G len.val).flatten, ∀ k, capA st r.2.1 y = .IrqHandler k →
        y ∈ G.flatten ∧ capA st s y = .IrqHandler k)) ∧
      (∀ y ∈ OS, (∀ j, j < len.val → y ≠ djA dcn off j) →
        Fl4ProofsA64.P1.W7.R.ST.revA st r.2.1 y = Fl4ProofsA64.P1.W7.R.ST.revA st s y) ⦄ := by
  have hU := hT.ut
  have hM := hT.lk
  set z := zA nt.val us with hzdef
  have hk1 : 1 ≤ 2 ^ z.val := Nat.one_le_two_pow
  obtain ⟨-, -, hpfit⟩ := ut_rangeA (capA_ut_b hcs) (by
    have := hU.reg src hsrc (by rw [hcs]; exact physA_ut _ _ _ _); rwa [hcs] at this)
  have hsb : 2 ^ sb.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (capA_ut_b hcs)
  have hs0 : capA st s src ≠ .Null := by rw [hcs]; exact fun h => by cases h
  have hsG : src ∈ G.flatten := (hM.members src).2 ⟨hsrc, hs0⟩
  have hsn : ∀ j, j < len.val → src ≠ djA dcn off j := fun j hj e => hs0 (by rw [e]; exact hdn j hj)
  have hwf : ∀ j, j < len.val → CapRt.EncWf (newCapA nt.val (bjA base z j) us device) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) hus
  have hfit : base.val + len.val * 2 ^ z.val ≤ 2 ^ 64 := by omega
  have hb : ∀ j, j < len.val → (bjA base z j).val = base.val + j * 2 ^ z.val ∧
      (bjA base z j).val + 2 ^ z.val ≤ p.val + 2 ^ sb.val := fun j hj => by
    have h1 : (j + 1) * 2 ^ z.val ≤ len.val * 2 ^ z.val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have e : (bjA base z j).val = base.val + j * 2 ^ z.val := bjA_val (by omega)
    exact ⟨e, by omega⟩
  have rng : ∀ j, j < len.val → baseA (newCapA nt.val (bjA base z j) us device) = base.val + j * 2 ^ z.val ∧
      topA (newCapA nt.val (bjA base z j) us device) = base.val + j * 2 ^ z.val + 2 ^ z.val - 1 := fun j hj => by
    have r := newCapA_range hn (bjA base z j) us device hz (by rw [← hzdef]; have := (hb j hj).2; omega)
    rw [← hzdef, (hb j hj).1] at r
    exact r
  have W : UtWinA st OS par s src p sb fi dev base.val (2 ^ z.val) len.val
      (fun j => newCapA nt.val (bjA base z j) us device) :=
    ⟨hU, hT.parIn, hsrc, hcs, hfi, hA, hAw, hk1, fun j _ => newCapA_phys _ _ _ _, fun j hj => (rng j hj).1,
      fun j hj => (rng j hj).2⟩
  have hdn1 : ∀ s1, RtSrc st s src p sb dev base.val (base.val + len.val * 2 ^ z.val) s1 →
      ∀ j, j < len.val → capA st s1 (djA dcn off j) = .Null := fun s1 h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts hO hsrc
    rw [hc1 _ (hdO j hj) (fun e => hsn j hj e.symm)]; exact hdn j hj
  have noirq : ∀ j k, newCapA nt.val (bjA base z j) us device ≠ .IrqHandler k := fun j k e => by
    have := newCapA_phys nt.val (bjA base z j) us device
    have f : physA (.IrqHandler k) = false := physA_of rfl
    rw [e, f] at this
    exact Bool.noConfusion this
  refine WP.spec_mono (untyped.retype.genJK ar a hcs nt us dcn off len base device hn hz hfit
    (J := fun s1 s' i => UtLoopA st OS G par s1 src (djA dcn off)
      (fun j => newCapA nt.val (bjA base z j) us device) s' i ∧
      MdbInvA st (utGA src (djA dcn off) G i) (utPA src (djA dcn off) par i) s' ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA src (djA dcn off) G i) s' ∧ Zq s' i)
    (K := fun s1 s' i => UtLoopA st OS G par s1 src (djA dcn off)
      (fun j => newCapA nt.val (bjA base z j) us device) s' i ∧
      MdbInvA st (utGA src (djA dcn off) G i) (utPA src (djA dcn off) par i) s' ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA src (djA dcn off) G i) s' ∧ Zq s' (i + 1))
    (fun _ _ s' a' j hj h => WP.spec_mono (hCOZ s' a' j hj h.2.2.2) fun r hr =>
      ⟨hr.1, h.1.keep hO (fun l hl => hdO l (by omega)) hr.2.1,
        MdbInvA.keepO h.1.1 h.1.2.1 h.2.1 hr.2.1, Fl4ProofsA64.P1.W7.R.ST.IrqRunA.keepO h.1.1 h.2.2.1 hr.2.1, hr.2.2⟩)
    (fun s1 h1 s' i hi h => ?_) (fun s1 h1 => ?_)) ?_
  · obtain ⟨hL, hI', hR', hZ⟩ := h
    obtain ⟨nfi, -, h1c, h1k, h1l, -⟩ := h1.facts hO hsrc
    have hin : sraA (.Untyped p sb nfi dev) (newCapA nt.val (bjA base z i) us device) = true := by
      refine utJ5_inSrcA hn (capA_ut_b hcs) hz ?_ (hb i hi).2 hpfit
      rw [(hb i hi).1]; omega
    have step := utJ5_stepA hO hT hsrc hcs hrev W h1c h1k (fun y hy => (h1l y hy).2) hi hL hI' hdO hdn hdc hinj hsn
      hwf (fun _ => utJ5_selfA hn _ _ _ (by rw [(rng i hi).1, (rng i hi).2]; omega)) hin
    have loop := UtLoopA.step hO hi hL hdO (hdn1 s1 h1) hdc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _)
    have zq := cdt.insert_new_cap.zqW hO hZW (src := src) (nc := newCapA nt.val (bjA base z i) us device)
      (hdO i hi) (by exact MdbLk.nxG hO hL.1 hL.2.2.1) hZ
    refine WP.spec_mono (spec_andL loop (spec_andL step zq)) ?_
    rintro s'' ⟨hL', hI'', hZ'⟩
    refine ⟨hL', hI'', ?_, hZ'⟩
    obtain ⟨hMi, -, hsGi, k1, k2, -⟩ := hL
    obtain ⟨-, -, -, k1', k2', -⟩ := hL'
    have dG : djA dcn off i ∉ (utGA src (djA dcn off) G i).flatten := fun hm => by
      refine ((hMi.members _).1 hm).2 ?_
      rw [k1 _ (hdO i hi) fun j hj e => by have := hinj i j hi (by omega) e; omega]
      exact hdn1 s1 h1 i hi
    have same : ∀ y ∈ (utGA src (djA dcn off) G i).flatten, capA st s'' y = capA st s' y := fun y hy => by
      obtain ⟨yOS, yn⟩ := (hMi.members y).1 hy
      by_cases ex : ∃ j, j < i ∧ y = djA dcn off j
      · obtain ⟨j, hj, e⟩ := ex
        rw [e, k2' j (by omega), k2 j hj]
      · have ne : y ≠ djA dcn off i := fun e => dG (e ▸ hy)
        have nd : ∀ j, j < i → y ≠ djA dcn off j := fun j hj e => ex ⟨j, hj, e⟩
        rw [k1' y yOS fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
          exacts [nd j g, ne], k1 y yOS nd]
    have srcI : ∀ k, capA st s' src ≠ .IrqHandler k := fun k e => by
      rw [k1 src hsrc fun j hj => hsn j (by omega), h1c] at e
      cases e
    refine Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ins hR' hMi.nodup hsGi dG (fun y hy k => by rw [same y hy]) (fun k e => ?_)
      (fun k e => absurd e (srcI k))
    rw [k2' i (by omega)] at e
    exact absurd e (noirq i k)
  · obtain ⟨nfi, -, h1c, h1k, h1l, -⟩ := h1.facts hO hsrc
    have L0 := h1.lk hO hsrc hM hs0
    have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
    have alike : ∀ y ∈ G.flatten, Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s1 y) = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s y) ∧
        Fl4ProofsA64.P1.W7.R.ST.badgeA (capA st s1 y) = Fl4ProofsA64.P1.W7.R.ST.badgeA (capA st s y) := fun y hy => by
      by_cases e : y = src
      · rw [e, h1c, hcs]; exact ⟨rfl, rfl⟩
      · rw [h1k y (inOS y hy) e]; exact ⟨rfl, rfl⟩
    have I1 : MdbInvA st G par s1 := MdbInvA.recap_alike hM hT.tree hI (fun y hy => (alike y hy).1)
      (fun y hy => (alike y hy).2) (fun y hy => by unfold NxA; rw [(h1l y (inOS y hy)).2])
      (fun y hy => Fl4ProofsA64.P1.W7.R.ST.revA_congr (h1l y (inOS y hy)).2) (fun y hy => fbA_congr (h1l y (inOS y hy)).2)
    have R1 : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s1 := hR.keepIrq fun y hy k => by
      by_cases e : y = src
      · rw [e, h1c, hcs]; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · rw [h1k y (inOS y hy) e]
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩, by rw [utPA_zero]; exact I1, R1,
      hZ0 s1 (by obtain ⟨-, -, -, -, -, hW⟩ := h1.facts hO hsrc; exact hW)⟩
    rw [utPA_zero]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  rintro r ⟨-, s1, h1, ⟨hM', -, -, k1, k2, -, h4, -⟩, hI', hR', -⟩
  obtain ⟨nfi, -, h1c, h1k, h1l, -⟩ := h1.facts hO hsrc
  have rv : ∀ y ∈ OS, (∀ j, j < len.val → y ≠ djA dcn off j) →
      Fl4ProofsA64.P1.W7.R.ST.revA st r.2.1 y = Fl4ProofsA64.P1.W7.R.ST.revA st s y := fun y hy nd => by
    unfold Fl4ProofsA64.P1.W7.R.ST.revA
    rw [show (281474976710656#u64 : U64) = RVB from rfl, h4 y hy nd, (h1l y hy).2]
  refine ⟨⟨hI', hR', fun y hy k e => ?_⟩, rv⟩
  obtain ⟨nfi, -, h1c, h1k, -, -⟩ := h1.facts hO hsrc
  obtain ⟨yOS, -⟩ := (hM'.members y).1 hy
  by_cases ex : ∃ j, j < len.val ∧ y = djA dcn off j
  · obtain ⟨j, hj, ey⟩ := ex
    rw [ey, k2 j hj] at e
    exact absurd e (noirq j k)
  have nd : ∀ j, j < len.val → y ≠ djA dcn off j := fun j hj ey => ex ⟨j, hj, ey⟩
  rw [k1 y yOS nd] at e
  have ys : y ≠ src := fun q => by rw [q, h1c] at e; cases e
  rw [h1k y yOS ys] at e
  exact ⟨(hM.members y).2 ⟨yOS, by rw [e]; exact fun h => by cases h⟩, e⟩

end

end Fl4ProofsA64.P3
