/-
P1 (aarch64): finalising a VSpace root capability leaves R2 over the other slots (A64-S1A gen 41).

`Pml4`, `HighVSpace` and level-0 `Ept` caps. A non-final cap has an exact copy. A final mapped one is the
only namer of its root: `delete_asid` clears its ASID entry, after which no walk reaches the root (or a
`HighVSpace` root's private level-1 granule). Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FinPt
import Fl4ProofsA64.P1.S1aR2RetypeNew

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub T Ω Sg Scs : Set U64} {Z : U64 → Nat} {Lv Re bits : U64 → Nat}
  {n x ptr asid tag raw : U64} {s q : S}

/-- `delete_asid` of an active entry's own root clears exactly that entry. -/
theorem vspace.delete_asid.exact (hA : P0.ArchTotal ar) (a : A) {i o pool root : U64} (width : o.val < 4096)
    (al : o.val % 8 = 0) (index : asid.val = i.val * 512 + o.val / 8)
    (entry : L.mem s (wa (L.ksb s) (AtOff i)) = pool) (small : i.val < 128) (nz : pool ≠ 0#u64)
    (word : L.mem s (wa pool o) = root) :
    vspace.delete_asid st ar s a asid root ⦃ r => r.1 = L.wr s (wa pool o) 0#u64 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have shift : (asid >>> vspace.ASID_LOW_BITS : Result U64) ⦃ z => z = i ⦄ := by
    refine WP.spec_mono (U64.ShiftRight_spec asid vspace.ASID_LOW_BITS (by simp)) fun z hz => ?_
    apply UScalar.eq_of_val_eq
    rw [hz.1]
    simp only [vspace.ASID_LOW_BITS.val_eq, Nat.shiftRight_eq_div_pow, index]
    omega
  have low : core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64 = o := UScalar.eq_of_val_eq (by
    rw [mul8_val (and511 asid), UScalar.val_and, show (511#u64 : U64).val = 2 ^ 9 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, index]
    omega)
  unfold vspace.delete_asid
  refine WP.spec_bind shift fun j hj => ?_
  subst j
  rw [vspace.asid_table.eq, bind_ok, entry]
  rw [if_neg nz]
  simp only [lift, bind_ok, L.read_eq, low, word, ↓reduceIte]
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun a1 _ => ?_
  · split
    · exact hA.invalidate_stage2_vmid a asid
    · split
      · exact hA.invalidate_high_vspace a _
      · exact hA.invalidate_asid a asid
  step with LawfulStore.write_spec as ⟨s1, e1⟩
  step with sched.cur_thread.spec as ⟨ct, _⟩
  refine WP.spec_mono (vspace.set_vm_root.same hA s1 a1 ct) fun r e => ?_
  rw [e, e1]

/-- After `delete_asid` of a mapped root capability's ASID, no active entry names its object: every
other root capability of the object records the same ASID. -/
theorem vspace.delete_asid.rootGone (hA : P0.ArchTotal ar) (a : A)
    (vr : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s) Pt) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (hx : x ∈ OS) {root : U64}
    (mapped : MappedAsidRoot (capA st s x) ptr asid tag)
    (rootPtr : root &&& ~~~3#u64 = ptr) (rootTag : root &&& 3#u64 = tag)
    (split : ∀ w : U64, w &&& ~~~3#u64 = ptr → w &&& 3#u64 = tag → w = root)
    (kinds : KindA st OS s) :
    vspace.delete_asid st ar s a asid root ⦃ r => TabKeep st s r.1 ∧ VsZ st (L.ksb s) Pt s r.1 ∧
      Wr0 st (PoolSet st Pp s) s r.1 ∧ ∀ a' w, ActiveAsidRoot st Pp r.1 a' w → w &&& ~~~3#u64 ≠ ptr ⦄ := by
  have pools : ∀ p ∈ PoolSet st Pp s, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → PtW Pt (wa p o) :=
    fun p hp o ho al => ⟨p, h.place.pools hp, o, ho, al, rfl⟩
  have ptPool : PtPool st (PoolSet st Pp s) s asid := fun i => by
    refine WP.spec_mono (vspace.asid_table.w s i) fun pool ⟨o, lo, hi, al, e⟩ nz => ?_
    obtain ⟨j, ej⟩ := atOff_of_off lo hi al
    have word : L.mem s (wa (L.ksb s) (AtOff (j &&& 127#u64))) = pool := by
      rw [AtOff.mask, ej, e]
    have small : (j &&& 127#u64).val < 128 := by
      rw [UScalar.val_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have listed := (h.poolCaps.present _ small pool word nz).1
    have member : pool ∈ PoolSet st Pp s := ⟨listed, o, lo, hi, al, e.symm, nz⟩
    refine ⟨pool, member, _, ?_, ?_, rfl⟩
    · rw [mul8_val (and511 asid)]; have := and511 asid; omega
    · rw [mul8_val (and511 asid)]; omega
  have owns : ∀ a' w, ActiveAsidRoot st Pp s a' w → w &&& ~~~3#u64 = ptr → a' = asid ∧ w = root := by
    intro a' w entry named
    obtain ⟨y, hy, backed⟩ := h.core.root.backed a' w entry
    rw [named] at backed
    have facts {c : capability.Cap} {p a'' t : U64} (m : MappedAsidRoot c p a'' t) :
        RngKeyA c ∧ ptrA c = p ∧ ((t = 0#u64 ∧ kindA c = kindA (.Pml4 p true a'')) ∨
          (t = 1#u64 ∧ kindA c = kindA (.Ept p 0#u64 true a'' 0#u64)) ∨
          (t = 2#u64 ∧ kindA c = kindA (.HighVSpace p true a''))) := by
      rcases m with ⟨e, rfl⟩ | ⟨e, v, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨RngKeyA.pml4 _ _ _, ptrA_pml4 _ _ _, Or.inl ⟨e, rfl⟩⟩
      · exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _, Or.inr (Or.inl ⟨e, rfl⟩)⟩
      · exact ⟨RngKeyA.hv _ _ _, ptrA_hv _ _ _, Or.inr (Or.inr ⟨e, rfl⟩)⟩
    obtain ⟨keyY, ptrY, kindY⟩ := facts backed
    obtain ⟨keyX, ptrX, kindX⟩ := facts mapped
    have equal := kinds.kind x hx y hy keyX keyY (ptrX.trans ptrY.symm)
    have kind : w &&& 3#u64 = tag := by
      rcases kindY with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨e1, k1⟩ <;> rcases kindX with ⟨e2, k2⟩ | ⟨e2, k2⟩ | ⟨e2, k2⟩ <;>
        first
        | exact e1.trans e2.symm
        | (rw [k1, k2] at equal; simp [kindA] at equal)
    exact ⟨(h.core.root.agree x hx y hy ptr asid a' tag _ mapped backed).symm, split w named kind⟩
  have writes := vspace.delete_asid.z (st := st) hA s a asid root ptPool
  have cleared : ∀ i o pool : U64, i.val < 128 → o.val < 4096 → o.val % 8 = 0 → asid.val = i.val * 512 + o.val / 8 →
      L.mem s (wa (L.ksb s) (AtOff i)) = pool → pool ∈ PoolSet st Pp s → L.mem s (wa pool o) = root →
      vspace.delete_asid st ar s a asid root ⦃ r => L.mem r.1 (wa pool o) = 0#u64 ⦄ := by
    intro i o pool small width al index entry member word
    have nz : pool ≠ 0#u64 := by
      obtain ⟨_, _, _, _, _, _, nz⟩ := member
      exact nz
    refine WP.spec_mono (vspace.delete_asid.exact hA a width al index entry small nz word) fun r e => ?_
    rw [e]
    exact L.mem_wr_same (vr.al _ (Or.inl (pools pool member o width al)))
  obtain ⟨r, result⟩ := DPF.spec_tot (WP.spec_mono writes fun _ _ => trivial)
  rw [result, WP.spec_ok]
  rw [result, WP.spec_ok] at writes
  have inside : PoolSet st Pp s ⊆ Pt := fun _ hp => h.place.pools hp
  have words := (Wr0.w (fun b hb => vr.al b (Or.inl (ptw_mono inside hb))) writes).mono fun _ hb => ptw_mono inside hb
  have table : TabKeep st s r.1 := ⟨words.1, fun i => by
    rw [words.1]
    exact words.mem_eq (vr.al _ (Or.inr (asW_at _ i))) (fun p => ptKs _ p (asW_at _ i))⟩
  have mem : VsZ st (L.ksb s) Pt s r.1 := Wr0.vsz vr.al inside writes
  refine ⟨table, mem, writes, fun a' w entry named => ?_⟩
  have prior := entry.back table.toDel (fun p hp o ho al => mem _ (Or.inl (pools p hp o ho al)))
  obtain ⟨same, whole⟩ := owns a' w prior named
  have nonzero : w ≠ 0#u64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, nz⟩ := prior
    exact nz
  obtain ⟨i, o, small, width, al, index, pool, member, tableWord, word, _⟩ := prior
  obtain ⟨i', o', small', width', al', index', pool', _, tableWord', word', _⟩ := entry
  have ei : i' = i := UScalar.eq_of_val_eq (by omega)
  have eo : o' = o := UScalar.eq_of_val_eq (by omega)
  rw [table.2, ei, tableWord] at tableWord'
  subst pool'
  rw [eo] at word'
  have zero := cleared i o pool small width al (same ▸ index) tableWord member (word.trans whole)
  rw [result, WP.spec_ok] at zero
  exact nonzero (word'.symm.trans zero)


/-- The root objects of the three VSpace root capability kinds. -/
def S1aRootCap (c : capability.Cap) (p : U64) : Prop :=
  (∃ m a, c = .Pml4 p m a) ∨ (∃ m a, c = .HighVSpace p m a) ∨ (∃ m a v, c = .Ept p 0#u64 m a v)

private theorem S1aPath.childShift {sh : Nat} {tag' asid' t : U64} {va : Nat}
    (path : S1aPath st Pp n s tag' asid' sh va t) : sh - 9 < s1aTopShift tag' n ∨ ¬ 12 < sh := by
  by_cases deep : 12 < sh
  · have hi := path.geometry.2.elim (fun h => h.1.le) (fun h => h.1.le)
    exact Or.inl (by omega)
  · exact Or.inr deep

/-- After the ASID entries naming a root object are gone, no walk reaches any table the root maps. -/
theorem S1aR2.rootUnreached (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (heap : HeapOK H)
    (kinds : KindA st OS s) (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s))
    (table : TabKeep st s q) (mem : VsZ st (L.ksb s) Pt s q) (hx : x ∈ OS)
    (root : S1aRootCap (capA st s x) ptr)
    (gone : ∀ a w, ActiveAsidRoot st Pp q a w → w &&& ~~~3#u64 ≠ ptr)
    {t : U64} (mapped : MapV (capA st s x) t) :
    ¬ VsReach st (PoolSet st Pp q) ∅ Lv q t ∧ ¬ S2Reach st (PoolSet st Pp q) Re bits q t := by
  have tab := table.toDel
  have poolWord (p : U64) (hp : p ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem q (wa p o) = L.mem s (wa p o) ∨ L.mem q (wa p o) = 0#u64 :=
    mem _ (Or.inl ⟨p, h.place.pools hp, o, ho, al, rfl⟩)
  have shape : ∃ k : HKind, H ptr = some k ∧ (k = .other 12 ∨ k = .other 13) := by
    rcases root with ⟨m, a, e⟩ | ⟨m, a, e⟩ | ⟨m, a, v, e⟩
    · exact ⟨_, (h.nativeRoots x hx ptr m a e).1, Or.inl rfl⟩
    · exact ⟨_, h.highObjects x hx ptr m a e, Or.inr rfl⟩
    · exact ⟨_, (h.eptRoots x hx ptr 0#u64 m a v e).1, Or.inr rfl⟩
  have kx : RngKeyA (capA st s x) ∧ ptrA (capA st s x) = ptr := by
    rcases root with ⟨m, a, e⟩ | ⟨m, a, e⟩ | ⟨m, a, v, e⟩ <;> rw [e]
    · exact ⟨RngKeyA.pml4 _ _ _, ptrA_pml4 _ _ _⟩
    · exact ⟨RngKeyA.hv _ _ _, ptrA_hv _ _ _⟩
    · exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _⟩
  have notTable (y : U64) (hy : y ∈ OS) (a v : U64) (cap : capA st s y = .PageTable ptr true a v) : False := by
    have key : RngKeyA (capA st s y) ∧ ptrA (capA st s y) = ptr := by
      rw [cap]
      exact ⟨RngKeyA.pt _ _ _ _, ptrA_pt _ _ _ _⟩
    have same := kinds.kind x hx y hy kx.1 key.1 (kx.2.trans key.2.symm)
    rw [cap] at same
    rcases root with ⟨m, a', e⟩ | ⟨m, a', e⟩ | ⟨m, a', v', e⟩ <;> rw [e] at same <;> cases same
  let bad : U64 → Prop := fun u => u = ptr ∨ (u = wa ptr 4096#u64 ∧ ∃ m a, capA st s x = .HighVSpace ptr m a)
  have target : bad t := by
    rcases root with ⟨m, a, e⟩ | ⟨m, a, e⟩ | ⟨m, a, v, e⟩ <;> rw [e] at mapped <;>
      rcases mapped with ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, c, d⟩ | ⟨_, _, _, c⟩ <;> cases c
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨d, _, _, e⟩
    · exact Or.inl rfl
  have outside (u : U64) (is : bad u) : u ∉ Kt := fun hk => by
    refine h.core.lookup.kt u hk x hx ?_
    rcases is with rfl | ⟨rfl, m, a, e⟩
    · rcases root with ⟨m, a, e⟩ | ⟨m, a, e⟩ | ⟨m, a, v, e⟩
      · exact Or.inr (Or.inl ⟨m, a, e⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨m, a, e⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, m, a, v, e⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ptr, m, a, e, rfl⟩)))
  -- another object cannot start at the private level-1 granule
  have second (u y : U64) (k : HKind) (obj : H y = some k) (large : 0 < 2 ^ k.bits)
      (at4096 : u = wa ptr 4096#u64) (high : H ptr = some (.other 13)) (eq : y = u) : False := by
    have differs : ptr ≠ y := by
      intro e
      have value := congrArg UScalar.val (e.trans (eq.trans at4096))
      have fit := heap.fits ptr _ high
      change ptr.val + 2 ^ 13 ≤ 2 ^ 64 at fit
      rw [wadd_val (by change ptr.val + 4096 < 2 ^ 64; omega)] at value
      change ptr.val = ptr.val + 4096 at value
      omega
    refine heap_wa_ne (o := 4096#u64) (o' := 0#u64) heap high obj differs (by change 4096 < 2 ^ 13; norm_num)
      (by simpa using large) ?_
    rw [SFF.wadd0', eq, at4096]
  have table' (u : U64) (is : bad u) (y : U64) (hy : y ∈ OS) (a v : U64) (cap : capA st s y = .PageTable u true a v) :
      False := by
    rcases is with e | ⟨e, m, b, c⟩
    · exact notTable y hy a v (e ▸ cap)
    · exact second u u _ (h.pageObjects y hy u true a v cap) (Nat.two_pow_pos _) e (h.highObjects x hx ptr m b c) rfl
  have entry (u : U64) (is : bad u) (a w : U64) (active : ActiveAsidRoot st Pp q a w)
      (points : w &&& ~~~3#u64 = u) : False := by
    rcases is with e | ⟨e, m, b, c⟩
    · exact gone a w active (points.trans e)
    have high := h.highObjects x hx ptr m b c
    obtain ⟨y, hy, backed⟩ := h.core.root.backed a w (active.back tab poolWord)
    rw [points] at backed
    rcases backed with ⟨_, c⟩ | ⟨_, v, c⟩ | ⟨_, c⟩
    · exact second u u _ (h.nativeRoots y hy u true a c).1 (Nat.two_pow_pos _) e high rfl
    · exact second u u _ (h.eptRoots y hy u 0#u64 true a v c).1 (Nat.two_pow_pos _) e high rfl
    · exact second u u _ (h.highObjects y hy u true a c) (Nat.two_pow_pos _) e high rfl
  constructor
  · intro reach
    have general : ∀ u, VsReach st (PoolSet st Pp q) ∅ Lv q u → bad u → False := by
      intro u reached
      induction reached with
      | hr member => exact fun _ => member
      | @root0 p o pool width al nz tag =>
        intro is
        obtain ⟨a, active⟩ := ActiveAsidRoot.forWord pool width al nz
        exact entry _ is a _ active (maskedRoot tag)
      | @root2 p o pool width al tag =>
        intro is
        have nz : L.mem q (wa p o) ≠ 0#u64 := fun z => by rw [z] at tag; contradiction
        obtain ⟨a, active⟩ := ActiveAsidRoot.forWord pool width al nz
        exact entry _ is a _ active rfl
      | @step p o prev level width al edge ih =>
        intro is
        have old := prev.activeZero h.core.stage1 place.pools place.tables tab mem
        have word : PtW Pt (wa p o) :=
          ⟨p, place.tables (h.core.stage1.sub.reach (hr_rt (by simp)) old).1, o, width, al, rfl⟩
        have keep : L.mem q (wa p o) = L.mem s (wa p o) :=
          (mem _ (Or.inl word)).resolve_right (fun z => by rw [z] at edge; contradiction)
        rw [keep] at edge is
        have out := outside _ is
        generalize child : wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE = u at is out
        rcases h.routeFacts.classifyEdge1 old level width al edge child out with
          ⟨y, hy, a, cap, link, _⟩ | ⟨tag', asid', sh, va, _, path, deep, inWidth, range⟩
        · rcases is with same | ⟨same, m', a', c⟩
          · have object := h.highObjects y hy p true a cap
            have differs : p ≠ ptr := by
              intro c
              have value := congrArg UScalar.val (link.trans (same.trans c.symm))
              have fit := heap.fits p _ object
              change p.val + 2 ^ 13 ≤ 2 ^ 64 at fit
              rw [wadd_val (by change p.val + 4096 < 2 ^ 64; omega)] at value
              change p.val + 4096 = p.val at value
              omega
            obtain ⟨k, obj, _⟩ := shape
            refine heap_wa_ne (o := 4096#u64) (o' := 0#u64) heap object obj differs
              (by change 4096 < 2 ^ 13; norm_num) (by simp) ?_
            rw [SFF.wadd0', link, same]
          · refine ih (Or.inl (UScalar.eq_of_val_eq ?_))
            have v := congrArg UScalar.val (link.trans same)
            have fitP := heap.fits p _ (h.highObjects y hy p true a cap)
            have fitPtr := heap.fits ptr _ (h.highObjects x hx ptr m' a' c)
            change p.val + 2 ^ 13 ≤ 2 ^ 64 at fitP
            change ptr.val + 2 ^ 13 ≤ 2 ^ 64 at fitPtr
            rw [wadd_val (by change p.val + 4096 < 2 ^ 64; omega),
              wadd_val (by change ptr.val + 4096 < 2 ^ 64; omega)] at v
            change p.val + 4096 = ptr.val + 4096 at v
            omega
        · have next := path.child deep inWidth al range edge
          rw [child] at next
          have below := (S1aPath.childShift path).resolve_right (fun no => no deep)
          obtain ⟨y, hy, v, cap, _⟩ := h.paths.children _ _ _ _ _ next below
          exact table' u is y hy _ v cap
    exact general t reach target
  · intro reach
    have general : ∀ u, S2Reach st (PoolSet st Pp q) Re bits q u → bad u → False := by
      intro u reached
      cases reached with
      | @root p o pool width al tag =>
        intro is
        have nz : L.mem q (wa p o) ≠ 0#u64 := fun z => by rw [z] at tag; contradiction
        obtain ⟨a, active⟩ := ActiveAsidRoot.forWord pool width al nz
        exact entry _ is a _ active rfl
      | @step p o prev level width al edge =>
        intro is
        have old := prev.activeZero h.core.stage2 place.pools place.granules place.stage2 tab mem
        have word : PtWb (S2Rt st (PoolSet st Pp s) Te Re bits s) bits (wa p o) :=
          ⟨p, ⟨(h.core.stage2.sub.reach old).1, old⟩, o, width, al, rfl⟩
        have keep : L.mem q (wa p o) = L.mem s (wa p o) :=
          (mem _ (Or.inl (ptw_mono place.granules (ptwb_gran place.stage2.sz
            (ptwb_mono S2Rt_sub word))))).resolve_right (fun z => by rw [z] at edge; contradiction)
        rw [keep] at edge is
        obtain ⟨asid', sh, va, p', o', path, deep, inWidth, al', same, range⟩ :=
          h.routeFacts.classifyPageTableParent2 (ptr := wa (L.mem s (wa p o) &&& ept.ADDR_MASK) layout.PPTR_BASE)
            ⟨p, o, old, level, width, al, rfl, edge, rfl⟩
        have masks : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
          simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
        have edge' : L.mem s (wa p' o') &&& 3#u64 = 3#u64 := same ▸ edge
        have next := path.child deep inWidth al' range edge'
        rw [← same, ← masks] at next
        have below : sh - 9 < s1aTopShift 1#u64 n := (S1aPath.childShift path).resolve_right (fun no => no deep)
        obtain ⟨y, hy, v, cap, _⟩ := h.paths.children _ _ _ _ _ next below
        exact table' _ is y hy _ v cap
    exact general t reach target

set_option hygiene false in
local macro "soaInv" : tactic => `(tactic|
  (rcases so with so | so <;> cases d <;> simp only [objects.same_object_as, objects.same_region_as] at so <;>
    (try (simp at so; done)) <;> (repeat' (split at so)) <;> (try (simp at so; done)) <;> (try subst_vars)))

private theorem so_pml4 {p a : U64} {m : Bool} {d : capability.Cap}
    (so : objects.same_object_as d (.Pml4 p m a) = ok true ∨ objects.same_object_as (.Pml4 p m a) d = ok true) :
    ∃ m' a', d = .Pml4 p m' a' := by
  soaInv <;> exact ⟨_, _, rfl⟩

private theorem so_high {p a : U64} {m : Bool} {d : capability.Cap}
    (so : objects.same_object_as d (.HighVSpace p m a) = ok true ∨
      objects.same_object_as (.HighVSpace p m a) d = ok true) : ∃ m' a', d = .HighVSpace p m' a' := by
  soaInv <;> exact ⟨_, _, rfl⟩

private theorem so_ept {p l a v : U64} {m : Bool} {d : capability.Cap}
    (so : objects.same_object_as d (.Ept p l m a v) = ok true ∨ objects.same_object_as (.Ept p l m a v) d = ok true) :
    ∃ m' a' v', d = .Ept p l m' a' v' := by
  soaInv <;> simp_all

/-- A non-final root capability has an exact copy in another slot. -/
theorem is_final.root_copy (hO : OSOK T Ω Sg OS) (mdb : MdbS st OS s) (refs : S1aTableCaps st OS s) (hx : x ∈ OS)
    {c : capability.Cap} (cap : capA st s x = c) (root : S1aRootCap c ptr)
    (nonfinal : cdt.is_final_capability_with_cap st s x c = ok false) :
    ∃ y ∈ OS, y ≠ x ∧ capA st s y = capA st s x := by
  obtain ⟨G, hM, -, -, -, -⟩ := mdb
  have nonnull : c ≠ .Null := by
    rcases root with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fun e => by cases e
  obtain ⟨y, hy, ne, so⟩ := nonfinal_nb hO.nz hM hx cap nonnull nonfinal
  refine ⟨y, hy, ne, ?_⟩
  have shared (k : Nat × U64) (kx : s1aTableKey (capA st s x) = some k) (ky : s1aTableKey (capA st s y) = some k) :
      s1aTableRef (capA st s x) = s1aTableRef (capA st s y) ∧ s1aTableRef (capA st s x) ≠ none :=
    ⟨refs.references x hx y hy k kx ky, fun none => ne (refs.unique x hx y hy k kx ky none)⟩
  rcases root with ⟨m, a, rfl⟩ | ⟨m, a, rfl⟩ | ⟨m, a, v, rfl⟩
  · obtain ⟨m', a', other⟩ := so_pml4 so
    obtain ⟨same, live⟩ := shared (1, ptr) (by rw [cap]; rfl) (by rw [other]; rfl)
    rw [cap] at same live ⊢
    rw [other] at same ⊢
    cases m
    · exact (live rfl).elim
    cases m'
    · cases same
    injection same with same
    injection same with asids _
    rw [asids]
  · obtain ⟨m', a', other⟩ := so_high so
    obtain ⟨same, live⟩ := shared (3, ptr) (by rw [cap]; rfl) (by rw [other]; rfl)
    rw [cap] at same live ⊢
    rw [other] at same ⊢
    cases m
    · exact (live rfl).elim
    cases m'
    · cases same
    injection same with same
    injection same with asids _
    rw [asids]
  · obtain ⟨m', a', v', other⟩ := so_ept so
    obtain ⟨same, live⟩ := shared (2, ptr) (by rw [cap]; rfl) (by rw [other]; rfl)
    rw [cap] at same live ⊢
    rw [other] at same ⊢
    cases m
    · exact (live rfl).elim
    cases m'
    · cases same
    injection same with same
    injection same with asids vas
    rw [asids, vas]

/-- A mapped root's own `delete_asid` leaves R2 over the other slots. -/
theorem S1aFin.deleteRoot (hA : P0.ArchTotal ar) (a : A) (hO : OSOK T Ω Sg OS)
    (vr : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s) Pt) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb (HvRt st OS s) Te Lv bits (L.ksb s)) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits n s) (kinds : KindA st OS s) (hx : x ∈ OS)
    (root : S1aRootCap (capA st s x) ptr) (mapped : MappedAsidRoot (capA st s x) ptr asid tag)
    (small : tag = 0#u64 ∨ tag = 1#u64 ∨ tag = 2#u64) {word : U64} (whole : word = ptr ||| tag) :
    vspace.delete_asid st ar s a asid word ⦃ r => S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.1 x ⦄ := by
  have aligned : ptr &&& 3#u64 = 0#u64 := by
    have page : ptr.val % 4096 = 0 := by
      rcases root with ⟨m, a', e⟩ | ⟨m, a', e⟩ | ⟨m, a', v, e⟩
      · have al := heap.align ptr _ (R.nativeRoots x hx ptr m a' e).1
        change ptr.val % 2 ^ 12 = 0 at al
        omega
      · have al := heap.align ptr _ (R.highObjects x hx ptr m a' e)
        change ptr.val % 2 ^ 13 = 0 at al
        omega
      · have al := heap.align ptr _ (R.eptRoots x hx ptr 0#u64 m a' v e).1
        change ptr.val % 2 ^ 13 = 0 at al
        omega
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (3#u64 : U64).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change ptr.val % 4 = 0
    omega
  have low : ptr &&& ~~~3#u64 = ptr := maskedRoot aligned
  have join (w g : U64) (high : w &&& ~~~3#u64 = ptr) (kind : w &&& 3#u64 = g) : w = ptr ||| g := by
    apply UScalar.eq_of_val_eq
    have h1 := congrArg UScalar.bv high
    have h2 := congrArg UScalar.bv kind
    change w.bv &&& ~~~3#64 = ptr.bv at h1
    change w.bv &&& 3#64 = g.bv at h2
    change w.bv.toNat = (ptr.bv ||| g.bv).toNat
    congr 1
    rw [← h1, ← h2, ← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]
  have split : (ptr ||| tag) &&& ~~~3#u64 = ptr ∧ (ptr ||| tag) &&& 3#u64 = tag := by
    have l1 := congrArg UScalar.bv low
    have a1 := congrArg UScalar.bv aligned
    change ptr.bv &&& ~~~3#64 = ptr.bv at l1
    change ptr.bv &&& 3#64 = 0#64 at a1
    have tags : tag.bv &&& ~~~3#64 = 0#64 ∧ tag.bv &&& 3#64 = tag.bv := by
      rcases small with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    constructor <;> apply UScalar.eq_of_val_eq
    · change ((ptr.bv ||| tag.bv) &&& ~~~3#64).toNat = ptr.bv.toNat
      rw [BitVec.and_or_distrib_right, l1, tags.1, BitVec.or_zero]
    · change ((ptr.bv ||| tag.bv) &&& 3#64).toNat = tag.bv.toNat
      rw [BitVec.and_or_distrib_right, a1, tags.2, BitVec.zero_or]
  subst whole
  refine WP.spec_mono (vspace.delete_asid.rootGone hA a vr ptKs R hx mapped split.1 split.2
    (fun w high kind => join w tag high kind) kinds) fun r ⟨table, mem, writes, gone⟩ => ?_
  have inside : PoolSet st Pp s ⊆ Pt := fun _ hp => R.place.pools hp
  have words := (Wr0.w (fun b hb => vr.al b (Or.inl (ptw_mono inside hb))) writes).mono fun _ hb => ptw_mono inside hb
  have caps : ∀ y ∈ OS, capA st r.1 y = capA st s y := fun y hy => by
    have keep := capk_vsr vr hO (words.mono fun _ hw => Or.inl hw) y hy
    rw [capA_eq, capA_eq] at keep
    exact okinj keep
  have headers : HrW st (HvRt st OS s) s r.1 := by
    refine Wr0.hrw (fun b hb => vr.al b (Or.inl (ptw_mono inside hb)))
      (fun h hh => vr.al _ (Or.inl ⟨h, R.place.tables (R.place.high.sub hh), 4088#u64, by decide, by decide, rfl⟩))
      (fun b hb h hh => ?_) writes
    obtain ⟨p, hp, o, ho, al, rfl⟩ := hb
    exact place.high.pp p hp.1 o ho al h hh
  have tab := table.toDel
  have lookup := VsLk.activeZero R.core place tab mem caps (R.eptRoots.unmZ R.core heap R.pageTables)
  have rootAgree := R.core.root.activeZero place.pools tab mem caps
  have stage1 := R.core.stage1.activeZero place.pools place.tables tab mem
  have stage2 := R.core.stage2.activeZero place.pools place.granules place.stage2 tab mem headers
  have unreached (t : U64) (m : MapV (capA st s x) t) := R.rootUnreached heap kinds place table mem hx root gone m
  have rooted : (∀ p b, capA st s x ≠ .AsidPool p b) ∧
      ∀ p sz r' d m e a' v, capA st s x ≠ .Frame p sz r' d m e a' v := by
    rcases root with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] <;>
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ h => (by cases h)⟩
  exact (R.dropSlot heap kinds table mem headers caps lookup rootAgree stage1 stage2 rooted
    (fun t m reach => (reach.elim (unreached t m).1 (unreached t m).2).elim)
    (fun a' w active backed => by
      have named : w &&& ~~~3#u64 = ptr := by
        rcases root with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] at backed <;>
          rcases backed with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h <;> rfl
      exact gone a' w active named)
    (fun _ _ _ _ _ _ _ _ _ e => by
      rcases root with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at e <;> cases e)).toDelM

/-- Finalising a VSpace root capability: `(Null, Null)`, and R2 over the other slots. -/
theorem S1aFin.root (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS)
    (vr : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s) Pt) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (high : HvRt st OS s ⊆ Hr)
    (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s) b)
    (M : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) (mdb : MdbS st OS s) (hx : x ∈ OS)
    {c : capability.Cap} (cap : capA st s x = c) (root : S1aRootCap c ptr) {f : Bool}
    (final : cdt.is_final_capability_with_cap st s x c = ok f) (a : A) :
    objects.finalise_cap st ar s a c f false ⦃ r => r.1.1 = .Null ∧
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.2.1 x ⦄ := by
  have R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits n s := M
  have kinds : KindA st OS s := by
    obtain ⟨_, _, _, hK, _, _⟩ := mdb
    exact hK
  have here : S1aR2Place Pt Pp Tb (HvRt st OS s) Te Lv bits (L.ksb s) := place.monoHigh high
  have copy (no : f = false) : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x := by
    obtain ⟨y, hy, ne, same⟩ := is_final.root_copy hO mdb R.capRefs hx cap root (no ▸ final)
    exact M.dropCopy hy ne same
  have rootX : S1aRootCap (capA st s x) ptr := by rw [cap]; exact root
  -- a final cap with nothing to clear leaves the state
  have idle (plain : (∀ p b, c ≠ .AsidPool p b) ∧ (∀ p sz r d m e a' v, c ≠ .Frame p sz r d m e a' v) ∧
        ∀ t m a' v, c ≠ .PageTable t m a' v)
      (maps : ∀ t, MapV c t → VsReach st (PoolSet st Pp s) ∅ Lv s t ∨ S2Reach st (PoolSet st Pp s) Re bits s t →
        (∀ R' a', c ≠ .HighVSpace R' true a') ∧ ∃ y ∈ OS, y ≠ x ∧ MapV (capA st s y) t)
      (entries : ∀ r' a' t, ¬ MappedAsidRoot c r' a' t) :
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x :=
    (R.dropSlot heap kinds (TabKeep.refl s) (VsZ.refl s) (fun _ _ => rfl) (fun _ _ => rfl) R.core.lookup
      R.core.root R.core.stage1 R.core.stage2
      ⟨fun p b => cap ▸ plain.1 p b, fun p sz r d m e a' v => cap ▸ plain.2.1 p sz r d m e a' v⟩
      (fun t m reach => cap ▸ maps t (cap ▸ m) reach) (fun a' w _ => cap ▸ entries _ _ _)
      (fun _ _ _ _ _ t _ _ address => cap ▸ plain.2.2 t true _ address)).toDelM
  have run (asid tag word : U64) (mapped : MappedAsidRoot c ptr asid tag)
      (small : tag = 0#u64 ∨ tag = 1#u64 ∨ tag = 2#u64) (whole : word = ptr ||| tag) :
      vspace.delete_asid st ar s a asid word ⦃ r => S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.1 x ⦄ :=
    S1aFin.deleteRoot hA a hO vr heap here ptKs R kinds hx rootX (by rw [cap]; exact mapped) small whole
  rcases root with ⟨m, asid, rfl⟩ | ⟨m, asid, rfl⟩ | ⟨m, asid, v, rfl⟩
  · rw [fin_cap_eq_obj (by simp)]
    unfold objects.finalise_cap_object
    dsimp only
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, copy rfl⟩
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (WP.spec_ok _).2 ⟨rfl, idle ⟨fun _ _ e => (by cases e), fun _ _ _ _ _ _ _ _ e => (by cases e),
        fun _ _ _ _ e => (by cases e)⟩ (fun t mapV _ => ?_) (fun _ _ _ e => ?_)⟩
      · rcases mapV with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e
      · rcases e with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
    simp only [↓reduceIte]
    refine WP.spec_bind (run asid 0#u64 ptr (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) ?_) ?_
    · apply UScalar.eq_of_val_eq
      rw [UScalar.val_or]
      exact (Nat.or_zero _).symm
    rintro ⟨s', a'⟩ pending
    exact (WP.spec_ok _).2 ⟨rfl, pending⟩
  · rw [fin_cap_eq_obj (by simp)]
    unfold objects.finalise_cap_object
    dsimp only
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, copy rfl⟩
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (WP.spec_ok _).2 ⟨rfl, idle ⟨fun _ _ e => (by cases e), fun _ _ _ _ _ _ _ _ e => (by cases e),
        fun _ _ _ _ e => (by cases e)⟩ (fun t mapV _ => ?_) (fun _ _ _ e => ?_)⟩
      · rcases mapV with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e
      · rcases e with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
    simp only [↓reduceIte, lift, bind_ok]
    refine WP.spec_bind (run asid 2#u64 _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr (Or.inr rfl)) ?_) ?_
    · rw [show vspace.ROOT_HIGH = 2#u64 from UScalar.eq_of_val_eq (by simp)]
    rintro ⟨s', a'⟩ pending
    exact (WP.spec_ok _).2 ⟨rfl, pending⟩
  · rw [fin_cap_eq_obj (by simp)]
    unfold objects.finalise_cap_object
    dsimp only
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 ⟨rfl, copy rfl⟩
    simp only [↓reduceIte]
    refine WP.spec_bind (Pₘ := fun r : S × A => S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.1 x) ?_ ?_
    swap
    · rintro ⟨s', a'⟩ pending
      exact (WP.spec_ok _).2 ⟨rfl, pending⟩
    have plain : (∀ p b, capability.Cap.Ept ptr 0#u64 m asid v ≠ .AsidPool p b) := fun _ _ e => by cases e
    unfold ept.finalise
    dsimp only
    cases m
    · have none : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x :=
        idle ⟨plain, fun _ _ _ _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
          (fun t mapV _ => by
            rcases mapV with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, _, e⟩ <;> cases e)
          (fun _ _ _ e => by rcases e with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 none
    simp only [↓reduceIte, lift, bind_ok]
    exact run asid 1#u64 _ (Or.inr (Or.inl ⟨rfl, v, rfl⟩)) (Or.inr (Or.inl rfl))
      (by rw [show vspace.ROOT_S2 = 1#u64 from UScalar.eq_of_val_eq (by simp)])

/-- Finalising a Stage-2 cap above level 0: nothing is written, and each table it maps that is still
reached has another namer. -/
theorem S1aFin.eptInner (hO : OSOK T Ω Sg OS) (heap : HeapOK H)
    (M : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) (mdb : MdbS st OS s) (hx : x ∈ OS)
    {level asid v : U64} {m : Bool} (cap : capA st s x = .Ept ptr level m asid v) (inner : level ≠ 0#u64) {f : Bool}
    (final : cdt.is_final_capability_with_cap st s x (.Ept ptr level m asid v) = ok f) (a : A) :
    objects.finalise_cap st ar s a (.Ept ptr level m asid v) f false ⦃ r => r.1.1 = .Null ∧
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.2.1 x ⦄ := by
  have R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits n s := M
  have kinds : KindA st OS s := by
    obtain ⟨_, _, _, hK, _, _⟩ := mdb
    exact hK
  rw [fin_cap_eq_obj (by simp)]
  unfold objects.finalise_cap_object
  dsimp only
  have pending : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x := by
    refine (R.dropSlot heap kinds (TabKeep.refl s) (VsZ.refl s) (fun _ _ => rfl) (fun _ _ => rfl) R.core.lookup
      R.core.root R.core.stage1 R.core.stage2
      ⟨fun _ _ e => (by rw [cap] at e; cases e), fun _ _ _ _ _ _ _ _ e => (by rw [cap] at e; cases e)⟩
      (fun t mapV reach => ?_) (fun _ _ _ e => ?_)
      (fun _ _ _ _ _ _ _ _ _ e => (by rw [cap] at e; cases e))).toDelM
    swap
    · rw [cap] at e
      rcases e with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
      exact inner rfl
    refine ⟨fun _ _ e => (by rw [cap] at e; cases e), ?_⟩
    have outside : t ∉ Kt := fun hk => R.core.lookup.kt t hk x hx mapV.names
    have other {y : U64} (differs : capA st s y ≠ .Ept ptr level m asid v) : y ≠ x :=
      fun e => differs (e ▸ cap)
    have rooted (a' w : U64) (entry : ActiveAsidRoot st Pp s a' w) (points : w &&& ~~~3#u64 = t) :
        ∃ y ∈ OS, y ≠ x ∧ MapV (capA st s y) t := by
      obtain ⟨y, hy, backed⟩ := R.core.root.backed a' w entry
      rw [points] at backed
      rcases backed with ⟨_, e⟩ | ⟨_, v', e⟩ | ⟨_, e⟩
      · exact ⟨y, hy, other (by rw [e]; exact fun h => by cases h), Or.inr (Or.inl ⟨_, e⟩)⟩
      · refine ⟨y, hy, other ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, e⟩)))⟩
        rw [e]
        intro h
        injection h with _ levels
        exact inner levels.symm
      · exact ⟨y, hy, other (by rw [e]; exact fun h => by cases h), Or.inr (Or.inr (Or.inl ⟨_, e⟩))⟩
    have child {tag' asid' u : U64} {sh va : Nat} (path : S1aPath st Pp n s tag' asid' sh va u)
        (below : sh < s1aTopShift tag' n) (same : u = t) : ∃ y ∈ OS, y ≠ x ∧ MapV (capA st s y) t := by
      obtain ⟨y, hy, v', e, _⟩ := R.paths.children _ _ _ _ _ path below
      rw [same] at e
      exact ⟨y, hy, other (by rw [e]; exact fun h => by cases h), Or.inl ⟨_, _, e⟩⟩
    rcases reach with reach | reach
    · cases reach with
      | hr member => exact member.elim
      | @root0 p o pool width al nz tag =>
        obtain ⟨a', active⟩ := ActiveAsidRoot.forWord pool width al nz
        exact rooted a' _ active (maskedRoot tag)
      | @root2 p o pool width al tag =>
        have nz : L.mem s (wa p o) ≠ 0#u64 := fun z => by rw [z] at tag; contradiction
        obtain ⟨a', active⟩ := ActiveAsidRoot.forWord pool width al nz
        exact rooted a' _ active rfl
      | @step p o prev level' width al edge =>
        rcases R.routeFacts.classifyEdge1 prev level' width al edge rfl outside with
          ⟨y, hy, a', e, link, _⟩ | ⟨tag', asid', sh, va, _, path, deep, inWidth, range⟩
        · exact ⟨y, hy, other (by rw [e]; exact fun h => by cases h),
            Or.inr (Or.inr (Or.inr (Or.inl ⟨p, a', e, link.symm⟩)))⟩
        · exact child (path.child deep inWidth al range edge)
            ((S1aPath.childShift path).resolve_right (fun no => no deep)) rfl
    · cases reach with
      | @root p o pool width al tag =>
        have nz : L.mem s (wa p o) ≠ 0#u64 := fun z => by rw [z] at tag; contradiction
        obtain ⟨a', active⟩ := ActiveAsidRoot.forWord pool width al nz
        exact rooted a' _ active rfl
      | @step p o prev level' width al edge =>
        obtain ⟨asid', sh, va, p', o', path, deep, inWidth, al', same, range⟩ :=
          R.routeFacts.classifyPageTableParent2 (ptr := wa (L.mem s (wa p o) &&& ept.ADDR_MASK) layout.PPTR_BASE)
            ⟨p, o, prev, level', width, al, rfl, edge, rfl⟩
        have masks : ept.ADDR_MASK = vspace.ADDR_MASK := UScalar.eq_of_val_eq (by
          simp only [P0.Consts.ept.ADDR_MASK.val_eq, P0.Consts.vspace.ADDR_MASK.val_eq])
        have next := path.child deep inWidth al' range (same ▸ edge)
        rw [← same, ← masks] at next
        exact child next ((S1aPath.childShift path).resolve_right (fun no => no deep)) rfl
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).2 ⟨rfl, pending⟩
  simp only [↓reduceIte]
  unfold ept.finalise
  dsimp only
  refine WP.spec_bind (Pₘ := fun r : S × A => r = (s, a)) ?_ (fun r e => ?_)
  · split
    · exact absurd rfl (by assumption : (0#u64 : U64) ≠ 0#u64)
    · exact (WP.spec_ok _).2 rfl
  · subst e
    exact (WP.spec_ok _).2 ⟨rfl, pending⟩

end Fl4ProofsA64.P1.W7.R.ST
