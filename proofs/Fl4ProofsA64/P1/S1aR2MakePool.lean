/-
P1 (aarch64): full R2 at the concrete ASIDControl MakePool dispatcher, on the returned heap and slots.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2AddPool
import Fl4ProofsA64.P1.MdbPoolA
import Fl4ProofsA64.P1.S1aKtUt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64} {s : S} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- MakePool keeps R2 and the separation, with the pool end named (the arm's source, slot and pool post). -/
theorem syscall.decode_invocation.makePoolEndR2 {U Ac Vc Ub : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (covered : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hks : HeapKsOff H (L.ksb s))
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) {lbl : U64} (label : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ _ q _ =>
      (q = s ∧ S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ∧ S1aKtUt st OS Kt q) ∨
      ∃ (x v p sb fi i base : U64) (Pp' Tb' Te' : Set U64), x ∈ OS ∧ capA st s x = .Untyped p sb fi false ∧
        sb = fl4_abi.consts.bits.ASID_POOL ∧ cdt.ensure_no_children st s x = ok (core.result.Result.Ok ()) ∧
        PoolPost st H OS s q x v p sb i base ∧
        (∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
          capA st q y = capA st s y ∨ ∃ p' b' i' d', capA st q y = .Untyped p' b' i' d') ∧
        ArmQIEnd st H Cs OS Vc ia ie s (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
          (OffR p.val (p.val + 2 ^ sb.val) OS) q ∧
        S1aR2 st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) (OffR p.val (p.val + 2 ^ sb.val) OS)
          (insert p (s1aKeptPt (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Pt)) Pp' Tb' (HvRt st (OffR p.val (p.val + 2 ^ sb.val) OS) q) Te' Kt Lv Re bits n q ∧
        S1aKtUt st (OffR p.val (p.val + 2 ^ sb.val) OS) Kt q ⦄ := by
  refine WP.spec_mono (syscall.decode_invocation.makePoolLIEAtX D P B Y vr covered a label len blk call don fp buf) ?_
  rintro ⟨_, q, _⟩ (⟨same, _⟩ | ⟨x, hx, _, p, sb, fi, source, size, childless, v, i, base, small, low, free, post,
    E, kept, sourceAfter, sourceKept, empty⟩)
  · change q = s at same
    subst q
    exact Or.inl ⟨rfl, h, sep⟩
  have page : sb.val = 12 := by rw [size]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
  have width : (2 : Nat) ^ sb.val = 4096 := by rw [page]; norm_num
  have region := B.sys.ur.rin hx source
  have drop {t : U64} {k : HKind} (obj : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) t = some k) :
      ¬ RegionD H p.val (p.val + 2 ^ sb.val) t ∧ H t = some k := Heap.drop_eq_some.1 obj
  have outside {t : U64} {k : HKind} (obj : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) t = some k) :
      t.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ t.val := by
    obtain ⟨away, found⟩ := drop obj
    by_contra overlap
    apply away
    unfold RegionD MeetsR
    rw [found]
    change ¬ (t.val + 2 ^ k.bits ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val)
    rw [width]
    exact overlap
  have survive : ∀ t k, H t = some k →
      (t ∈ Kt ∨ ∃ y ∈ OS, RngKeyA (capA st s y) ∧ ptrA (capA st s y) = t) →
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) t = some k := by
    intro t k obj held
    refine Heap.drop_eq_some.2 ⟨fun meets => ?_, obj⟩
    obtain ⟨above, below⟩ := RegionD.inside region obj meets
    have positive := Nat.two_pow_pos k.bits
    rcases held with kernel | held
    · have off := sep t kernel x hx p sb fi false source
      have table := h.kernelTables.2 t kernel
      rw [obj] at table
      obtain rfl := Option.some.inj table
      change p.val + 2 ^ sb.val ≥ t.val + 4096 at below
      omega
    · obtain ⟨y, hy, key, ptr⟩ := held
      obtain ⟨G, par, tree, _, _⟩ := B.sys.stz.1.1.tree
      have off := cdt.ensure_no_children.noKey P.os tree.utRangeOrd B.sys.stz.1.2.1 hx source childless y hy key
      rw [ptr] at off
      exact off ⟨above, by omega⟩
  have nonnull : ∀ y ∈ OS, capA st s y ≠ .Null → y ∈ OffR p.val (p.val + 2 ^ sb.val) OS := by
    intro y hy live
    by_cases first : y = x
    · exact first.symm ▸ sourceKept
    by_cases second : y = v
    · exact second.symm ▸ post.vR
    exact (post.kept y hy first second live).1
  have restriction : S1aRestrict st H (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) OS
      (OffR p.val (p.val + 2 ^ sb.val) OS) Kt s :=
    ⟨P.heap, fun t k obj => (drop obj).2, fun _ member => member.1, nonnull, survive⟩
  have frames : FrameOK st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (OffR p.val (p.val + 2 ^ sb.val) OS) s :=
    FrameOK.reset_start B.sys.stz.1.1 B.sys.fr hx source (fun G par tree =>
      tree.noDescN hx source (cdt.ensure_no_children.out P.os source
        (B.sys.stz.1.2.1 x hx (by rw [source]; rfl)) childless)) region
  obtain ⟨_, _, _, kinds, _, _⟩ := B.sys.stz.1.1.mdbS
  have shrunk := h.restrict restriction kinds frames
  have after : SysL st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Cs
      (OffR p.val (p.val + 2 ^ sb.val) OS) ia ie q := E.1
  obtain ⟨_, _, _, kindsAfter, _, _⟩ := after.sys.stz.1.1.mdbS
  have positive : 0 < p.val := B.ly.ut0 x hx p sb fi source
  have separated : ∀ b, PtW (s1aKeptPt (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Pt) b → L.mem q b = L.mem s b := by
    rintro b ⟨t, ⟨member, placed⟩, o, bound, al, rfl⟩
    have notAs : ¬ AsW (L.ksb s) (wa t o) :=
      HeapKsOff.ptAsWG hks h.footprint B.ly.ksw (h.footprint.fit P.heap) _ ⟨t, member, o, bound, al, rfl⟩
    rcases post.vs Vc Ub Pt vr _ (Or.inl ⟨t, member, o, bound, al, rfl⟩) with same | inside | table
    · exact same
    · obtain ⟨_, base', z, obj, start, finish⟩ := placed t rfl
      have off := outside obj
      have fit := P.heap.fits base' _ (drop obj).2
      change base'.val + 2 ^ z ≤ 2 ^ 64 at fit
      change base'.val + 2 ^ z ≤ p.val ∨ p.val + 4096 ≤ base'.val at off
      have value : (wa t o).val = t.val + o.val := wadd_val (by omega)
      omega
    · exact (notAs (table ▸ asW_at (L.ksb s) i)).elim
  have added : S1aPoolAdded st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val)))
      (OffR p.val (p.val + 2 ^ sb.val) OS) (s1aKeptPt (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Pt)
      s q x v p sb fi base i := by
    refine {
      before := restriction.heapOK
      after := post.heap
      page := page
      off := fun t k obj => outside obj
      nonzero := fun zero => by rw [zero] at positive; exact (by decide : ¬ 0 < (0#u64 : U64).val) positive
      ksb := post.ksb
      index := small
      low := low
      free := free
      written := post.tabI
      table := post.tab
      words := separated
      zero := fun o bound al => ?_
      source := source
      sourceAfter := sourceAfter
      empty := empty
      published := post.capV
      target := post.vR
      other := kept }
    have align := post.heap.align p (.other sb.val) (Heap.add_eq_some.2 (Or.inl ⟨rfl, rfl⟩))
    have fit := post.heap.fits p (.other sb.val) (Heap.add_eq_some.2 (Or.inl ⟨rfl, rfl⟩))
    change p.val % 2 ^ sb.val = 0 at align
    change p.val + 2 ^ sb.val ≤ 2 ^ 64 at fit
    rw [width] at align fit
    have value : (wa p o).val = p.val + o.val := wadd_val (by omega)
    exact post.zr _ (by unfold Aligned; rw [value]; omega) (by rw [value]; omega) (by rw [value, width]; omega)
  have final := shrunk.addPool added kindsAfter after.sys.fr
  have others : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st q y = capA st s y ∨ ∃ p' b' i' d', capA st q y = .Untyped p' b' i' d' := fun y hy second => by
    by_cases first : y = x
    · exact Or.inr (first.symm ▸ ⟨_, _, _, _, sourceAfter⟩)
    · exact Or.inl (kept y hy first second)
  refine Or.inr ⟨x, v, p, sb, fi, i, base, _, _, _, hx, source, size, childless, post, others, E, final, ?_⟩
  intro t member u hu p' b' i' d' cap
  by_cases first : u = x
  · rw [first, sourceAfter] at cap
    cases cap
    exact sep t member x hx p sb fi false source
  by_cases second : u = v
  · rw [second, post.capV] at cap
    cases cap
  rw [kept u hu first second] at cap
  exact sep t member u hu.1 p' b' i' d' cap

set_option maxHeartbeats 4000000 in
/-- MakePool returns R2 and the kernel-table separation on every outcome. The success post is over
the pool heap and the slots outside the consumed region, with the new page in both ghost sets. -/
theorem syscall.decode_invocation.makePoolExactR2 {U Ac Vc Ub : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (covered : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hks : HeapKsOff H (L.ksb s))
    (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s) (sep : S1aKtUt st OS Kt s)
    (a : A) {lbl : U64} (label : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ _ q _ =>
      (q = s ∧ S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q ∧ S1aKtUt st OS Kt q) ∨
      ∃ (H' : Heap) (OS' Pt' Pp' Tb' Te' : Set U64), ArmQIEnd st H Cs OS Vc ia ie s H' OS' q ∧
        S1aR2 st H' OS' Pt' Pp' Tb' (HvRt st OS' q) Te' Kt Lv Re bits n q ∧ S1aKtUt st OS' Kt q ⦄ := by
  refine WP.spec_mono (syscall.decode_invocation.makePoolEndR2 D P B Y vr covered hks h sep a label len blk call
    don fp buf) ?_
  rintro ⟨_, q, _⟩ (same | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, E, final, kt⟩)
  · exact Or.inl same
  · exact Or.inr ⟨_, _, _, _, _, _, E, final, kt⟩

end Fl4ProofsA64.P1.W7.R.ST
