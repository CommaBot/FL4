/-
# P2 (AArch64): runs from two states equal on a read set

A generic tool for `PathObl.dec_alt` / `PathSide` / `ReadOnce` (any local path): a trait-call tree whose run
from `x` reads only `R` words (`Within`) runs the same way from any `y` equal to `x` on `R` (`Agr`), and
leaves states again equal on `R`.

* `Agr st R x y`: same core, kernel base and frame masks, and equal on `R`; `Agr.wr`: an aligned write of
  the same value at both keeps it;
* **`interp_agr`**: `Within st ar R W p x a` (`R`, `W` aligned words, `p` without `zero` / `clr`) and
  `Agr st R x y`: a successful run from `x` is matched by one from `y` with the same result value and Arch
  state, final states again `Agr`, and the same accesses (`Within` at `y`);
* **`read_congr`**: for a read-only callee `G` with its tree `p` (a `R.<f>_eq` lemma of `P2/ProgGenVf*.lean`)
  and its guard lemma at `x`, `G st x = ok v` gives `G st y = ok v` at every `y` with `Agr st R x y`;
* `interp_of_within`: a run whose accesses lie in `R` / `W` is the run on any store answering as `st` on
  them; `interp_mguard_of` (on `mguard st Q`, each `W` write passing `Q`), `interp_guard_of` (on
  `guard st R W`, the converse of `interp_guard`); `np_of_ksb`: node placement depends on the kernel base only;
* `agr_ut`: `update_timestamp`'s two writes (`utW`, one domain) keep `Agr` when `R` holds the two node words.

Premise: `MasksWr` [P] (`P2/E2E.lean`, a hypothesis: a word write keeps the frame masks).
-/
import Fl4ProofsA64.P2.AccessSched
import Fl4ProofsA64.P2.E2E
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st] {ar : machine.Arch A}

/-- `x` and `y` are equal on `R` (and in their core, kernel base and frame masks). -/
structure Agr (st : machine.Store S) [L : LawfulStore st] (R : U64 → Prop) (x y : S) : Prop where
  cpu : L.cpu y = L.cpu x
  ksb : L.ksb y = L.ksb x
  masks : st.frame_masks y = st.frame_masks x
  mem : ∀ b, R b → L.mem y b = L.mem x b

theorem Agr.wr (hmk : E2E.MasksWr st) {R : U64 → Prop} (hRa : ∀ b, R b → Aligned b) {x y : S}
    (G : Agr st R x y) {q v : U64} (hq : Aligned q) : Agr st R (L.wr x q v) (L.wr y q v) :=
  ⟨by rw [L.cpu_wr, L.cpu_wr, G.cpu], by rw [L.ksb_wr, L.ksb_wr, G.ksb], by rw [hmk, hmk, G.masks],
    fun b hb => by rw [L.mem_wr _ _ _ _ hq (hRa b hb), L.mem_wr _ _ _ _ hq (hRa b hb), G.mem b hb]⟩

theorem Agr.node {R : U64 → Prop} {x y : S} (G : Agr st R x y) (o : U64) :
    L.nodeAt y (L.cpu y) o = L.nodeAt x (L.cpu x) o := by
  rw [G.cpu, nodeAt_of_ksb G.ksb]

/-- **Runs from states equal on the read set agree**: the same result value and Arch state, final states
again `Agr`, and the run from `y` reads and writes the same words (`Within` at `y`). -/
theorem interp_agr (hmk : E2E.MasksWr st) {R W : U64 → Prop} (hRa : ∀ b, R b → Aligned b)
    (hWa : ∀ b, W b → Aligned b) {X : Type} (p : SProg X) : NoZero p →
    ∀ (x y : S) (a : A) (r : X × S × A), Agr st R x y → Within st ar R W p x a →
      interp st ar p x a = ok r → ∃ y', interp st ar p y a = ok (r.1, y', r.2.2) ∧ Agr st R r.2.1 y' ∧
        Within st ar R W p y a := by
  induction p with
  | ret v =>
    intro _ x y a r G _ h
    simp only [interp] at h
    obtain rfl := ok_inj_ff h
    exact ⟨y, rfl, G, trivial⟩
  | err e => intro _ x y a r _ _ h; exact absurd h fail_not_ok
  | rd q k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have ev : v = L.mem x q := ok_inj_ff (hv.symm.trans (L.read_eq x q))
    subst ev
    obtain ⟨y', h1, h2, h3⟩ := ih _ (hz _) x y a r G (hW.2 _ hv) hk
    have hy : st.read y q = ok (L.mem x q) := by rw [L.read_eq, G.mem q hW.1]
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨L.mem x q, hy, h1⟩
    · simp only [Within]
      exact ⟨hW.1, fun v' hv' => by obtain rfl := ok_inj_ff (hy.symm.trans hv'); exact h3⟩
  | rdp q k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have ev : v = (L.mem x q, L.mem x (core.num.U64.wrapping_add q 8#u64)) :=
      ok_inj_ff (hv.symm.trans (L.read_pair_eq x q))
    subst ev
    obtain ⟨y', h1, h2, h3⟩ := ih _ (hz _) x y a r G (hW.2.2 _ hv) hk
    have hy : st.read_pair y q = ok (L.mem x q, L.mem x (core.num.U64.wrapping_add q 8#u64)) := by
      rw [L.read_pair_eq, G.mem q hW.1, G.mem _ hW.2.1]
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨_, hy, h1⟩
    · simp only [Within]
      exact ⟨hW.1, hW.2.1, fun v' hv' => by obtain rfl := ok_inj_ff (hy.symm.trans hv'); exact h3⟩
  | wr q v k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨x1, hv, hk⟩ := bok.mp h
    have ev : x1 = L.wr x q v := ok_inj_ff (hv.symm.trans (L.write_eq x q v))
    subst ev
    obtain ⟨y', h1, h2, h3⟩ := ih hz _ _ a r (G.wr hmk hRa (hWa q hW.1)) (hW.2 _ hv) hk
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨_, L.write_eq y q v, h1⟩
    · simp only [Within]
      exact ⟨hW.1, fun y1 hy1 => by obtain rfl := ok_inj_ff ((L.write_eq y q v).symm.trans hy1); exact h3⟩
  | zero q n k _ => intro hz; exact (hz : False).elim
  | clr q n k _ => intro hz; exact (hz : False).elim
  | ksb k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv0 : st.ks_base x = ok v := hv
    have ev : v = L.ksb x := ok_inj_ff (hv0.symm.trans (L.ks_base_eq x))
    subst ev
    obtain ⟨y', h1, h2, h3⟩ := ih _ (hz _) x y a r G (hW _ hv0) hk
    have hy : st.ks_base y = ok (L.ksb x) := by rw [L.ks_base_eq, G.ksb]
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨L.ksb x, hy, h1⟩
    · simp only [Within]
      exact fun v' hv' => by obtain rfl := ok_inj_ff (hy.symm.trans hv'); exact h3
  | cpu k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv0 : st.cur_cpu x = ok v := hv
    have ev : v = L.cpu x := ok_inj_ff (hv0.symm.trans (L.cur_cpu_eq x))
    subst ev
    obtain ⟨y', h1, h2, h3⟩ := ih _ (hz _) x y a r G (hW _ hv0) hk
    have hy : st.cur_cpu y = ok (L.cpu x) := by rw [L.cur_cpu_eq, G.cpu]
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨L.cpu x, hy, h1⟩
    · simp only [Within]
      exact fun v' hv' => by obtain rfl := ok_inj_ff (hy.symm.trans hv'); exact h3
  | masks k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    have hv0 : st.frame_masks x = ok v := hv
    obtain ⟨y', h1, h2, h3⟩ := ih _ (hz _) x y a r G (hW _ hv0) hk
    have hy : st.frame_masks y = ok v := by rw [G.masks]; exact hv0
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨v, hy, h1⟩
    · simp only [Within]
      exact fun v' hv' => by obtain rfl := ok_inj_ff (hy.symm.trans hv'); exact h3
  | arch op k ih =>
    intro hz x y a r G hW h
    simp only [interp] at h
    simp only [Within] at hW
    obtain ⟨⟨b, a'⟩, hv, hk⟩ := bok.mp h
    obtain ⟨y', h1, h2, h3⟩ := ih _ (hz _) x y a' r G (hW b a' hv) hk
    refine ⟨y', ?_, h2, ?_⟩
    · simp only [interp]; exact bok.mpr ⟨(b, a'), hv, h1⟩
    · simp only [Within]
      intro b' a'' hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff (hv.symm.trans hv'))
      exact h3

/-- **A read-only callee answers the same at states equal on what it reads** (its tree `p`, its guard lemma
at `x`). -/
theorem read_congr (hmk : E2E.MasksWr st) {R : U64 → Prop} (hRa : ∀ b, R b → Aligned b)
    {V : Type} {G : machine.Store S → S → Result V} {p : SProg V} {a : A}
    (hp : ∀ (m : machine.Store S) (Y : S), interp m ar p Y a = (G m Y >>= fun r => ok (r, Y, a)))
    (hz : NoZero p) {x y : S} {v : V}
    (hg : G (guard st R (fun _ => False)) x = G st x) (hx : G st x = ok v) (hA : Agr st R x y) :
    G st y = ok v := by
  have h1 : interp (guard st R (fun _ => False)) ar p x a = ok (v, x, a) := by
    rw [hp]; exact bok.mpr ⟨v, hg.trans hx, rfl⟩
  obtain ⟨-, hW⟩ := interp_guard p x a _ h1
  have h2 : interp st ar p x a = ok (v, x, a) := by
    rw [hp]; exact bok.mpr ⟨v, hx, rfl⟩
  obtain ⟨y', h3, -, -⟩ := interp_agr hmk hRa (fun _ h => h.elim) p hz x y a _ hA hW h2
  rw [hp] at h3
  obtain ⟨v', hv', e⟩ := bok.mp h3
  have := (Prod.mk.inj (ok_inj_ff e)).1
  rw [hv', this]

/-- **A run on another store**: a store `m` answering reads of `R` words and the constants as `st`, and
writing each `W` word as `st` does, runs a tree whose accesses lie in `R` / `W` (`Within`) as `st`. -/
theorem interp_of_within {m : machine.Store S} {R W : U64 → Prop}
    (hrd : ∀ s q, R q → m.read s q = st.read s q)
    (hrp : ∀ s q, R q → R (core.num.U64.wrapping_add q 8#u64) → m.read_pair s q = st.read_pair s q)
    (hwr : ∀ s q v, W q → m.write s q v = ok (L.wr s q v))
    (hks : m.ks_base = st.ks_base) (hcc : m.cur_cpu = st.cur_cpu) (hfm : m.frame_masks = st.frame_masks)
    {X : Type} (p : SProg X) : NoZero p →
    ∀ (x : S) (a : A) (r : X × S × A), Within st ar R W p x a → interp st ar p x a = ok r →
      interp m ar p x a = ok r := by
  induction p with
  | ret v => intro _ x a r _ h; exact h
  | err e => intro _ x a r _ h; exact h
  | rd q k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, (hrd x q hW.1).trans hv, ih v (hz v) x a r (hW.2 v hv) hk⟩
  | rdp q k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, (hrp x q hW.1 hW.2.1).trans hv, ih v (hz v) x a r (hW.2.2 v hv) hk⟩
  | wr q v k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨x1, hv, hk⟩ := bok.mp h
    have ev : x1 = L.wr x q v := ok_inj_ff (hv.symm.trans (L.write_eq x q v))
    subst ev
    exact bok.mpr ⟨_, hwr x q v hW.1, ih hz _ a r (hW.2 _ hv) hk⟩
  | zero q n k _ => intro hz; exact (hz : False).elim
  | clr q n k _ => intro hz; exact (hz : False).elim
  | ksb k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, by rw [hks]; exact hv, ih v (hz v) x a r (hW v hv) hk⟩
  | cpu k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, by rw [hcc]; exact hv, ih v (hz v) x a r (hW v hv) hk⟩
  | masks k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨v, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨v, by rw [hfm]; exact hv, ih v (hz v) x a r (hW v hv) hk⟩
  | arch op k ih =>
    intro hz x a r hW h
    simp only [interp] at h ⊢
    simp only [Within] at hW
    obtain ⟨⟨b, a'⟩, hv, hk⟩ := bok.mp h
    exact bok.mpr ⟨(b, a'), hv, ih b (hz b) x a' r (hW b a' hv) hk⟩

/-- `interp_of_within` for `mguard st Q`, every write of a `W` word passing `Q`. -/
theorem interp_mguard_of {Q : S → S → Prop} {R W : U64 → Prop} (hQ : ∀ x b v, W b → Q x (L.wr x b v))
    {X : Type} (p : SProg X) (hz : NoZero p) (x : S) (a : A) (r : X × S × A)
    (hW : Within st ar R W p x a) (h : interp st ar p x a = ok r) : interp (mguard st Q) ar p x a = ok r :=
  interp_of_within (st := st) (m := mguard st Q) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun s q v hq => mguard_write (L.write_eq s q v) (hQ s q v hq)) rfl rfl rfl p hz x a r hW h

/-- `interp_of_within` for `guard st R W` (the converse of `interp_guard`). -/
theorem interp_guard_of {R W : U64 → Prop} {X : Type} (p : SProg X) (hz : NoZero p) (x : S) (a : A)
    (r : X × S × A) (hW : Within st ar R W p x a) (h : interp st ar p x a = ok r) :
    interp (guard st R W) ar p x a = ok r :=
  interp_of_within (st := st) (m := guard st R W) (fun _ _ hq => guard_read hq) (fun _ _ hq h8 => guard_read_pair hq h8)
    (fun s q v hq => (guard_write hq).trans (L.write_eq s q v)) rfl rfl rfl p hz x a r hW h

/-- Core `c`'s node placement depends on the kernel base only. -/
theorem np_of_ksb {T : Set U64} {x y : S} {c : U64} (h : NodePlaced st T x c) (e : L.ksb y = L.ksb x) :
    NodePlaced st T y c := by
  have e' : L.nodeBase y c = L.nodeBase x c := by simp [LawfulStore.nodeBase, e]
  exact ⟨by rw [e']; exact h.align, by rw [e']; exact h.fits, by rw [e']; exact h.disj⟩

/-- **`update_timestamp`'s writes keep `Agr`** (the same clock reading at both states). -/
theorem agr_ut (hmk : E2E.MasksWr st) {R : U64 → Prop} (hRa : ∀ b, R b → Aligned b) {x y : S}
    (G : Agr st R x y) (hct : R (ctA (L := L) x)) (hcn : R (cnA (L := L) x)) (n : U64) :
    Agr st R (utW (L := L) x n) (utW (L := L) y n) := by
  have eT : ctA (L := L) y = ctA (L := L) x := G.node _
  have eN : cnA (L := L) y = cnA (L := L) x := G.node _
  have G1 := G.wr hmk hRa (q := ctA (L := L) x) (v := n) (hRa _ hct)
  unfold utW
  rw [eT, eN]
  have e1 : L.mem y (cnA (L := L) x) = L.mem x (cnA (L := L) x) := G.mem _ hcn
  have e2 : L.mem y (ctA (L := L) x) = L.mem x (ctA (L := L) x) := G.mem _ hct
  rw [e1, e2]
  exact G1.wr hmk hRa (hRa _ hcn)

end

end Fl4ProofsA64.P2.PathObl
