/-
P1 (aarch64, A64-S1A): Heap objects for table capabilities and the Stage-2 footprint.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Keep
import Fl4ProofsA64.P1.S1aBootW1
import Fl4ProofsA64.P1.S1aHiRetype

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {OS Cs Pt Rp Nt : Set U64} {ia ie : Nat} {s s' : S}

private theorem alikeEpt {p l a va : U64} {m : Bool} {c : capability.Cap}
    (h : AlikeA (.Ept p l m a va) c) : ∃ l' m' a' va', c = .Ept p l' m' a' va' := by
  obtain ⟨cls, kind⟩ := h.2 (h.1.1 (RngKeyA.ept p l m a va))
  cases c
  all_goals try (exfalso; simp [kindA] at kind; done)
  rename_i q l' m' a' va'
  have same := ptrA_of_cls cls
  rw [ptrA_ept, ptrA_ept] at same
  exact ⟨l', m', a', va', by rw [same]⟩

/-- An Ept capability names an 8 KiB object with both granules in the VSpace footprint. -/
def EptPlaceP (H : Heap) (Pt : Set U64) (c : capability.Cap) : Prop :=
  ∀ p l m a v, c = .Ept p l m a v → H p = some (.other 13) ∧ Gran {p} (fun _ => 13) ⊆ Pt

def EptPlaced (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt : Set U64) (s : S) : Prop :=
  CapInv st (EptPlaceP H Pt) OS s

theorem EptPlaceP.closed : CapSrcClosed (EptPlaceP H Pt) where
  null := fun _ _ _ _ _ e => by cases e
  zombie := fun _ _ _ _ _ _ _ _ e => by cases e
  ut := fun _ _ _ _ _ _ _ _ _ e => by cases e
  irq := fun _ _ _ _ _ _ e => by cases e
  sub := fun _ _ _ _ _ _ _ _ e => by cases e
  der := by
    intro d c hc _ valid p l m a va he
    subst d
    rcases hc with alike | impossible
    · obtain ⟨l', m', a', va', ec⟩ := alikeEpt alike
      exact valid p l' m' a' va' ec
    · cases impossible
  remap := by
    intro d c hm valid p l m a va hd
    subst d
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, ed⟩ | ⟨_, _, _, _, _, _, _, -, ed⟩ |
      ⟨_, _, _, _, _, -, ed⟩ | ⟨_, _, _, _, _, -, ed⟩ | ⟨q, level, old, asid, v, _, _, _, ec, ed⟩ <;> cases ed
    exact valid _ _ old asid v ec

theorem ArmQIAt.eptPlaced {Vc : Set U64} (h : ArmQIAt st H Cs OS Vc ia ie s s')
    (pre : EptPlaced st H OS Pt s) : EptPlaced st H OS Pt s' :=
  h.capInv EptPlaceP.closed pre

theorem AsgPost.eptPlaced (h : AsgPost st H OS s s') (pre : EptPlaced st H OS Pt s) :
    EptPlaced st H OS Pt s' := by
  intro x hx p l m a v cap
  rcases h.al x hx with same | alike
  · rw [same] at cap
    exact pre x hx p l m a v cap
  · rw [cap] at alike
    obtain ⟨l', m', a', v', old⟩ := alikeEpt alike
    exact pre x hx p l' m' a' v' old

theorem EptPlaced.mono {Pt' : Set U64} (h : EptPlaced st H OS Pt s) (sub : Pt ⊆ Pt') :
    EptPlaced st H OS Pt' s := fun x hx p l m a v cap =>
  let ⟨obj, granules⟩ := h x hx p l m a v cap
  ⟨obj, granules.trans sub⟩

theorem EptPlaced.unmZ {Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
    (h : EptPlaced st H OS Pt s) (r2 : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (pt : PtCap st Pt OS s) :
    UnmZ st OS Pt (S2Rt st (PoolSet st Pp s) Te Re bits s) bits s :=
  r2.lookup.unmZPlaced heap pt fun x hx p a v eq => (h x hx p 0#u64 false a v eq).2

/-- Each PageTable cap names a 4 KiB heap object, including after detachment. -/
def PtObjects (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  PtCap st {p | H p = some (.other 12)} OS s

/-- A HighVSpace cap names an exact 8 KiB object, including before ASID assignment. -/
def HvObjects (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  CapInv st (fun c => ∀ p m a, c = .HighVSpace p m a → H p = some (.other 13)) OS s

theorem ArmQIAt.hvObjects {Vc : Set U64} (h : ArmQIAt st H Cs OS Vc ia ie s s')
    (pre : HvObjects st H OS s) : HvObjects st H OS s' :=
  h.capInv (HvRootP.closed _) pre

theorem AsgPost.hvObjects (h : AsgPost st H OS s s') (pre : HvObjects st H OS s) :
    HvObjects st H OS s' := by
  intro x hx p m a cap
  rcases h.al x hx with kept | alike
  · rw [kept] at cap
    exact pre x hx p m a cap
  · rw [cap] at alike
    obtain ⟨m', a', old⟩ := al_hv alike
    exact pre x hx p m' a' old

theorem PtObjects.poolEnd {x v p sb fi i base slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hx : x ∈ OS) (src : capA st s x = .Untyped p sb fi false)
    (empty : cdt.ensure_no_children st s x = ok (.Ok ()))
    (post : PoolPost st H OS s s' x v p sb i base)
    (caps : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (pre : PtObjects st H OS s) :
    PtObjects st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
      (OffR p.val (p.val + 2 ^ sb.val) OS) s' := by
  have geom : PtHG H {p | H p = some (.other 12)} := PtHG.ofVcH P.heap fun _ hp => hp
  have kept := pre.keptR (fun y hy t m a va cap => by
    have obj : H t = some (.other 12) := pre y hy t m a va cap
    have outside := PtHG.keyOffNC P B hx src empty geom hy
      (by rw [cap]; exact RngKeyA.pt _ _ _ _) (by rw [cap, ptrA_pt]) obj
    intro rem
    obtain ⟨lo, hi⟩ := RegionD.inside (B.sys.ur.rin hx src) obj rem
    simp only [HKind.bits] at hi
    norm_num at hi
    omega)
  intro y hy t m a va cap
  obtain ⟨obj, off⟩ := (PtCap.poolEnd post caps kept) y hy t m a va cap
  have diff : t ≠ p := by
    rintro rfl
    apply off
    simp only [RegionD, obj, Option.elim, MeetsR, HKind.bits]
    norm_num
  exact (Heap.add_of_not (N := (· = p)) (kd := .other sb.val) diff).trans ((Heap.drop_of_not off).trans obj)


private theorem vsCapObject {x p : U64} {size : Nat}
    (tables : PtObjects st H OS s) (ept : EptPlaced st H OS Pt s) (hx : x ∈ OS)
    (cap : VsC st x p size s) :
    ∃ z, size = 2 ^ z ∧ H p = some (.other z) ∧ RngKeyA (capA st s x) ∧
      ptrA (capA st s x) = p ∧ kindA (capA st s x) ≠ 21 := by
  rcases cap with ⟨rfl, m, a, v, hc⟩ | ⟨rfl, m, a, v, hc⟩
  · have eq := okinj ((capA_eq s x).symm.trans hc)
    refine ⟨12, by norm_num, tables x hx p m a v eq, ?_⟩
    rw [eq]
    exact ⟨RngKeyA.pt _ _ _ _, ptrA_pt _ _ _ _, by change 14 ≠ 21; decide⟩
  · have eq := okinj ((capA_eq s x).symm.trans hc)
    refine ⟨13, by norm_num, (ept x hx p 0#u64 m a v eq).1, ?_⟩
    rw [eq]
    exact ⟨RngKeyA.ept _ _ _ _ _, ptrA_ept _ _ _ _ _, by change 19 ≠ 21; decide⟩

private theorem tableWordsNe (heap : HeapOK H) {p q o o' : U64} {z z' : Nat}
    (hp : H p = some (.other z)) (hq : H q = some (.other z')) (ne : p ≠ q)
    (lo : o.val < 2 ^ z) (lo' : o'.val < 2 ^ z') :
    wa p o ≠ wa q o' := by
  have pf := heap.fits p _ hp
  have qf := heap.fits q _ hq
  have sep := heap.disj p _ q _ hp hq ne
  simp only [HKind.bits] at pf qf sep
  intro eq
  have hv := congrArg UScalar.val eq
  rw [wadd_val (by omega : p.val + o.val < 2 ^ 64),
    wadd_val (by omega : q.val + o'.val < 2 ^ 64)] at hv
  rcases sep with h | h <;> omega

/-- An exact PageTable object cannot overlap the second granule of a live HighVSpace. -/
theorem HvObjects.second_ne (high : HvObjects st H OS s) (heap : HeapOK H)
    {x r p : U64} {m : Bool} {a : U64} (hx : x ∈ OS)
    (cap : capA st s x = .HighVSpace r m a) (table : H p = some (.other 12)) :
    wa r 4096#u64 ≠ p := by
  have root := high x hx r m a cap
  have distinct : r ≠ p := by
    rintro rfl
    rw [table] at root
    cases root
  have separate := tableWordsNe heap root table distinct (o := 4096#u64) (o' := 0#u64)
    (by decide) (by decide)
  simpa [SFF.wadd0'] using separate

/-- Exact table objects and active pool placement supply the two separation
clauses of the existing unmap case fact. -/
theorem UnmU.ofTableObjects {Pp : Set U64}
    (heap : HeapOK H) (tables : PtObjects st H OS s) (ept : EptPlaced st H OS Pt s)
    (pools : PoolObj st H s) (named : PoolNamed st OS s) (kinds : KindA st OS s)
    (unique : ∀ x ∈ OS, ∀ y ∈ OS, ∀ p size, UnmC st x p size s → NmC st y p s → y = x) :
    UnmU st OS (PoolSet st Pp s) s where
  one := unique
  dis x hx y hy p q size size' c d ne o o' ho _ ho' _ := by
    obtain ⟨z, rfl, hp, _⟩ := vsCapObject tables ept hx c
    obtain ⟨z', rfl, hq, _⟩ := vsCapObject tables ept hy d
    exact tableWordsNe heap hp hq ne ho ho'
  pool x hx p size c o ho _ := by
    rintro ⟨q, hq, o', ho', _, eq⟩
    obtain ⟨_, off, low, high, align, entry, nz⟩ := hq
    obtain ⟨i, asidOff⟩ := atOff_of_off low high align
    have poolCap := named i
    rw [vspace.asid_table.eq, asidOff, entry, WP.spec_ok] at poolCap
    obtain ⟨y, hy, base, hc⟩ := poolCap nz
    obtain ⟨z, rfl, hp, key, ptr, kind⟩ := vsCapObject tables ept hx c
    have hobj := pool_of_poolObjO pools low high align (by rwa [entry])
    rw [entry] at hobj
    have key' : RngKeyA (capA st s y) := by rw [hc]; exact RngKeyA.ap _ _
    have neq : p ≠ q := by
      intro same
      apply kind
      have sameKind := kinds.kind x hx y hy key key' (by rw [ptr, hc, ptrA_ap, same])
      rw [hc] at sameKind
      exact sameKind
    exact tableWordsNe heap hp hobj neq ho (by simpa using ho') eq


/-- A nonzero pool appears at most once among the real ASID-table indices. -/
theorem PoolIdx.activeInjective (idx : PoolIdx st OS s) (named : PoolNamed st OS s)
    {i j p : U64} (hi : i.val < 128) (hj : j.val < 128) (hn : p ≠ 0#u64)
    (left : L.mem s (wa (L.ksb s) (AtOff i)) = p) (right : L.mem s (wa (L.ksb s) (AtOff j)) = p) :
    i = j := by
  have poolCap := named i
  rw [vspace.asid_table.eq, left, WP.spec_ok] at poolCap
  obtain ⟨slot, member, base, cap⟩ := poolCap hn
  have sameIndex := (idx.get member cap).2
  exact UScalar.eq_of_val_eq ((sameIndex i hi left hn).trans (sameIndex j hj right hn).symm)

/-- The allocation bases of Stage-2 VSpace objects in a retype. -/
def NewEpt (nt aligned us win : U64) : Set U64 :=
  {p | nt.val = 13 ∧ ∃ j, j < win.val ∧ p = bjA aligned (zA nt.val us) j}

private theorem newCapA_ept {nt : Nat} (bound : nt < 15) {base us p l a v : U64}
    {dev m : Bool} (h : newCapA nt base us dev = .Ept p l m a v) :
    nt = 13 ∧ p = base := by
  interval_cases nt <;> simp [newCapA] at h ⊢
  exact h.1.symm

private theorem eptOffNC {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot x p sb fi y t : U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (src : capA st s x = .Untyped p sb fi false)
    (empty : cdt.ensure_no_children st s x = ok (.Ok ())) (hy : y ∈ OS)
    (key : RngKeyA (capA st s y)) (base : ptrA (capA st s y) = t) (obj : H t = some (.other 13)) :
    t.val + 8192 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
  obtain ⟨_, _, ht, _, _⟩ := B.sys.stz.1.1.tree
  have outside := cdt.ensure_no_children.noKey P.os ht.utRangeOrd B.sys.stz.1.2.1 hx src empty y hy key
  rw [base] at outside
  have inside := B.sys.ur.rin hx src t _ obj
  simp only [HKind.bits, MeetsR] at inside
  norm_num at inside
  by_contra hh
  have contained := inside (by omega) (by omega)
  exact outside ⟨contained.1, by omega⟩

private theorem poolKeeps8K {x p sb fi t : U64}
    (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (src : capA st s x = .Untyped p sb fi false) (size : sb = fl4_abi.consts.bits.ASID_POOL)
    (obj : H t = some (.other 13)) :
    PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val t = some (.other 13) := by
  have sb12 : sb.val = 12 := by rw [size]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
  have off : ¬ RegionD H p.val (p.val + 2 ^ sb.val) t := by
    intro rem
    obtain ⟨lo, hi⟩ := RegionD.inside (B.sys.ur.rin hx src) obj rem
    simp only [HKind.bits, sb12] at hi
    norm_num at hi
    omega
  have diff : t ≠ p := by
    rintro rfl
    apply off
    simp only [RegionD, obj, Option.elim, MeetsR, HKind.bits, sb12]
    norm_num
  exact (Heap.add_of_not (N := (· = p)) (kd := .other sb.val) diff).trans ((Heap.drop_of_not off).trans obj)

/-- MakePool's 4 KiB region cannot contain a live 8 KiB Stage-2 root. -/
theorem EptPlaced.poolEnd {x v p sb fi i base : U64}
    (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (src : capA st s x = .Untyped p sb fi false) (size : sb = fl4_abi.consts.bits.ASID_POOL)
    (post : PoolPost st H OS s s' x v p sb i base)
    (caps : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (pre : EptPlaced st H OS Pt s) :
    EptPlaced st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
      (OffR p.val (p.val + 2 ^ sb.val) OS) Pt s' := by
  intro y hy t l m a va cap
  have ne : y ≠ v := fun eq => by subst y; rw [post.capV] at cap; cases cap
  rcases caps y hy ne with kept | ⟨_, _, _, _, unt⟩
  swap
  · rw [unt] at cap
    cases cap
  rw [kept] at cap
  obtain ⟨obj, granules⟩ := pre y hy.1 t l m a va cap
  exact ⟨poolKeeps8K B hx src size obj, granules⟩

theorem HvObjects.poolEnd {x v p sb fi i base : U64}
    (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (src : capA st s x = .Untyped p sb fi false) (size : sb = fl4_abi.consts.bits.ASID_POOL)
    (post : PoolPost st H OS s s' x v p sb i base)
    (caps : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (pre : HvObjects st H OS s) :
    HvObjects st (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val)
      (OffR p.val (p.val + 2 ^ sb.val) OS) s' := by
  have before : HvPt st {t | H t = some (.other 13)} OS s := pre
  intro y hy t m a cap
  exact poolKeeps8K B hx src size (HvPt.poolEnd post caps before y hy t m a cap)

section retype

variable {U Ac : Set U64} {s0 s1 endState : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
  {aligned nt us dest off win : U64}
  (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0
    (.Untyped p sb fi dev) extra)
  (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot)
  (B : SysL st H Cs OS ia ie s0) (source : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
  (E : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 endState lo hi aligned nt us dest off win)
  (X : UtX H H1 lo hi us)
  (reset : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧
    lo = p.val ∧ hi = p.val + 2 ^ sb.val))
  (window : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)

include D P B source E X reset window

omit X window in
private theorem eptOldOff {t y : U64} (hy : y ∈ OS) (obj : H t = some (.other 13))
    (key : RngKeyA (capA st s0 y)) (base : ptrA (capA st s0 y) = t) :
    t.val + 8192 ≤ lo ∨ hi ≤ t.val := by
  rcases reset with same | ⟨ram, ⟨v, empty⟩, rfl, rfl⟩
  · have outside := E.hole t _ (same.symm ▸ obj)
    simpa [HKind.bits] using outside
  · subst dev
    cases v
    have pre := UtDecP.of_live D B.sys P source B.ln B.vr B.ly
    exact eptOffNC P B pre.src pre.cap empty hy key base obj

omit X reset in
private theorem eptNewGeom {j : Nat} (hj : j < win.val) (kind : nt.val = 13) :
    H' (bjA aligned (zA nt.val us) j) = some (.other 13) ∧
      (bjA aligned (zA nt.val us) j).val % 4096 = 0 ∧
      (bjA aligned (zA nt.val us) j).val + 8192 ≤ 2 ^ 64 := by
  rcases window with no | ⟨_, args⟩
  · omega
  have ram : dev = false := by
    cases dev
    · rfl
    · exfalso
      rcases UtArgs.devK args with h | h | h | h <;> omega
  have typed := E.hn ram j hj (.other 13) (by rw [kind]; simp [newKind])
  have align := UtEnd.bjAl D P B source E args hj (by rw [kind]; simp [zA])
  have fit := (bj_facts hj (E.A.aw.trans E.A.pf)).2
  have exponent : (zA nt.val us).val = 13 := by rw [kind]; simp [zA]
  have total := E.A.aw.trans E.A.pf
  rw [exponent] at fit total
  norm_num at fit total
  exact ⟨typed, align, fit.trans total⟩

/-- A retype preserves old Ept objects and adds the two granules of each new Stage-2 root. -/
theorem UtEnd.eptPlaced (old : EptPlaced st H OS Pt s0) :
    EptPlaced st H' (OS1 ∪ NewSl dev nt us aligned win)
      (PtOffR Pt lo hi ∪ Gran (NewEpt nt aligned us win) (fun _ => 13)) endState := by
  have ksb : (L.ksb endState).val + 788736 ≤ 2 ^ 64 := by rw [E.E.fr.1.trans E.w1.1]; exact B.ly.ksw
  apply CapInv.growN (P := EptPlaceP H' _) _ (EptPlaceP.closed.null) (E.freshN X ksb)
  intro x hx t l m a v cap
  by_cases same : x = slot
  · subst x
    obtain ⟨_, write⟩ := E.E.src
    rw [write] at cap
    cases cap
  by_cases new : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := new
    rw [E.E.new j hj] at cap
    obtain ⟨kind, rfl⟩ := newCapA_ept E.A.hn cap
    refine ⟨(eptNewGeom D P B source E window hj kind).1, ?_⟩
    rintro q ⟨t, ht, granule⟩
    have same : t = bjA aligned (zA nt.val us) j := Set.mem_singleton_iff.mp ht
    subst t
    exact Or.inr ⟨_, ⟨kind, j, hj, rfl⟩, granule⟩
  rw [E.E.keep x hx same (fun j hj eq => new ⟨j, hj, eq⟩), E.k1 x hx same] at cap
  obtain ⟨obj, granules⟩ := old x (E.os x hx) t l m a v cap
  have outside := eptOldOff D P B source E reset (E.os x hx) obj
    (by rw [cap]; exact RngKeyA.ept _ _ _ _ _) (by rw [cap, ptrA_ept])
  have kept : H1 t = some (.other 13) := by
    rcases X.kept t _ obj with kept | gone
    · exact kept
    · simp only [HKind.bits] at gone
      norm_num at gone
      omega
  have fit := P.heap.fits t _ obj
  have upper : (wa t 4096#u64).val = t.val + 4096 := by
    change t.val + 8192 ≤ 2 ^ 64 at fit
    exact wadd_val (by change t.val + 4096 < 2 ^ 64; omega)
  refine ⟨E.grow t _ kept, fun q hq => Or.inl ⟨granules hq, ?_⟩⟩
  obtain ⟨t', mem, same | ⟨_, same⟩⟩ := hq
  · obtain rfl : t' = t := Set.mem_singleton_iff.mp mem
    rw [same]
    omega
  · obtain rfl : t' = t := Set.mem_singleton_iff.mp mem
    rw [same, upper]
    omega

omit X reset in
/-- The new Ept granules satisfy the existing typed footprint condition. -/
theorem UtEnd.newEptPtHG :
    PtHG H' (Gran (NewEpt nt aligned us win) (fun _ => 13)) := by
  intro q hq
  obtain ⟨t, ⟨kind, j, hj, rfl⟩, same | ⟨_, same⟩⟩ := hq <;> subst q
  · obtain ⟨obj, align, _⟩ := eptNewGeom D P B source E window hj kind
    exact ⟨align, _, 13, obj, le_rfl, by norm_num⟩
  · obtain ⟨obj, align, fit⟩ := eptNewGeom D P B source E window hj kind
    have upper : (wa (bjA aligned (zA nt.val us) j) 4096#u64).val =
        (bjA aligned (zA nt.val us) j).val + 4096 := by
      exact wadd_val (by change (bjA aligned (zA nt.val us) j).val + 4096 < 2 ^ 64; omega)
    exact ⟨by rw [upper]; omega, _, 13, obj, by rw [upper]; omega, by rw [upper]; norm_num⟩

/-- Retype preserves exact PageTable objects and creates the new ones at type 11's bases. -/
theorem UtEnd.ptObjects (old : PtObjects st H OS s0) :
    PtObjects st H' (OS1 ∪ NewSl dev nt us aligned win) endState := by
  have ksb : (L.ksb endState).val + 788736 ≤ 2 ^ 64 := by rw [E.E.fr.1.trans E.w1.1]; exact B.ly.ksw
  obtain ⟨cap, obj⟩ := UtEnd.ptCapH D P B source E X window reset old (fun _ h => h)
  exact CapInv.growN (P := PtCapP {p | H' p = some (.other 12)})
    (fun y hy t m a v eq => obj t (cap y hy t m a v eq)) (PtCapP.null _) (E.freshN X ksb)

/-- Retype preserves live HighVSpace objects and adds exactly the type 14 objects. -/
theorem UtEnd.hvObjects (old : HvObjects st H OS s0) :
    HvObjects st H' (OS1 ∪ NewSl dev nt us aligned win) endState := by
  have ksb : (L.ksb endState).val + 788736 ≤ 2 ^ 64 := by
    rw [E.E.fr.1.trans E.w1.1]
    exact B.ly.ksw
  apply CapInv.growN (P := fun c => ∀ t m a, c = .HighVSpace t m a → H' t = some (.other 13))
    _ (fun _ _ _ e => by cases e) (E.freshN X ksb)
  intro x hx t m a cap
  by_cases same : x = slot
  · subst x
    obtain ⟨_, write⟩ := E.E.src
    rw [write] at cap
    cases cap
  by_cases new : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := new
    rw [E.E.new j hj] at cap
    obtain ⟨kind, rfl⟩ := newCapA_hv E.A.hn cap
    rcases window with zero | ⟨_, args⟩
    · omega
    have ram : dev = false := by
      cases dev
      · rfl
      · exfalso
        rcases UtArgs.devK args with h | h | h | h <;> omega
    exact E.hn ram j hj (.other 13) (by rw [kind]; simp [newKind])
  rw [E.E.keep x hx same (fun j hj eq => new ⟨j, hj, eq⟩), E.k1 x hx same] at cap
  have obj := old x (E.os x hx) t m a cap
  have outside := eptOldOff D P B source E reset (E.os x hx) obj
    (by rw [cap]; exact RngKeyA.hv _ _ _) (by rw [cap, ptrA_hv])
  apply E.grow
  rcases X.kept t _ obj with kept | gone
  · exact kept
  · simp only [HKind.bits] at gone
    norm_num at gone
    omega

/-- The ordinary and Stage-2 retype footprints share one post-state heap and slot set. -/
theorem UtEnd.eptAndPt (old : EptPlaced st H OS Pt s0) (pt : PtCap st Pt OS s0) (heap : PtHG H Pt)
    (hv : HvPt st Pt OS s0) :
    ∃ Pt' : Set U64, EptPlaced st H' (OS1 ∪ NewSl dev nt us aligned win) Pt' endState ∧
      PtCap st Pt' (OS1 ∪ NewSl dev nt us aligned win) endState ∧
      HvPt st Pt' (OS1 ∪ NewSl dev nt us aligned win) endState ∧ PtHG H' Pt' := by
  let stage2 := Gran (NewEpt nt aligned us win) (fun _ => 13)
  let base := PtOffR Pt lo hi
  let stage1 := NewPt nt aligned us win
  let all := (base ∪ stage1) ∪ stage2
  have incl1 : base ∪ stage1 ⊆ all := fun _ hg => Or.inl hg
  have incl2 : base ∪ stage2 ⊆ all := fun _ hg => hg.elim (fun hb => Or.inl (Or.inl hb)) Or.inr
  obtain ⟨placed, typed⟩ := UtEnd.ptCapHG D P B source E X window reset pt heap
  exact ⟨all, (UtEnd.eptPlaced D P B source E X reset window old).mono incl2,
    (fun x hx p m a v hc => incl1 (placed x hx p m a v hc)),
    HvPt.mono incl1 (UtEnd.hvPtN D P B source E X reset heap hv),
    PtHG.union typed (UtEnd.newEptPtHG D P B source E window)⟩

end retype

/-- Retype exports Stage-2 root placement over the same heap, slots and footprint
as the ordinary table and reserved HighVSpace facts. -/
theorem syscall.decode_invocation.retype_eptPlaced {A : Type _} {ar : machine.Arch A}
    (hA : P0.ArchTotal ar) {U Ac Sg Scs Vq Uq Vc Ub : Set U64} {Z : U64 → Nat}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (source : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (masks : A64FrameMasks st s)
    (vr : VrOK H.omega Sg Scs Z OS Vq Uq (L.ksb s) Pt) (pools : PoolNamed st OS s)
    (C : S1aArmCol st H Cs OS Vc Ub s) (K : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (vc : VcCap st Vc OS s) (pt : PtCap st Pt OS s) (ptHeap : PtHG H Pt)
    (ept : EptPlaced st H OS Pt s) (frame : DevFrAl st OS s)
    (hv : HvPt st Pt OS s) (hi : HiCap511 st OS s) (objects : PtObjects st H OS s)
    (highObjects : HvObjects st H OS s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ _ s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc' Pt' : Set U64), ArmQIVAt st H Cs OS ia ie s H' OS' Vn s' ∧ TabKeep st s s' ∧
        Vc' ⊆ Vc ∪ Vn ∧ VcCap st Vc' OS' s' ∧ S1aArmCol st H' Cs OS' Vc' Ub s' ∧ S1aCapCol st H' OS' Ub s' ∧
        EptPlaced st H' OS' Pt' s' ∧ PtCap st Pt' OS' s' ∧ HvPt st Pt' OS' s' ∧ PtHG H' Pt' ∧ DevFrAl st OS' s' ∧
        HiCap511 st OS' s' ∧ PtObjects st H' OS' s' ∧ HvObjects st H' OS' s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  refine WP.spec_mono (WP.spec_and
    (untyped.decode.s1aRtVJH hA D P B Y source masks vr pools C K hal vc a lbl len buf
      (fun H' O endState =>
        (∃ Pt' : Set U64, EptPlaced st H' O Pt' endState ∧ PtCap st Pt' O endState ∧ HvPt st Pt' O endState ∧
          PtHG H' Pt' ∧ DevFrAl st O endState) ∧
        (HrW st (HvRt st OS s) s endState → HiCap511 st O endState) ∧ PtObjects st H' O endState ∧ HvObjects st H' O endState)
      ⟨⟨Pt, ept, pt, hv, ptHeap, frame⟩, fun _ => hi, objects, highObjects⟩ ?_)
    (untyped.decode.keepOldHi hA D P B source masks vr ptHeap hv a lbl len buf)) ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ E X hw hp init
    obtain ⟨_, e1, e2, e3, e4⟩ := UtEnd.eptAndPt D P B source E X hp hw ept pt ptHeap hv
    exact ⟨⟨_, e1, e2, e3, e4, UtEnd.devFrN D P B source E X hw frame⟩,
      fun keep => E.hiCap511 X B.ly.ksw init keep hi, UtEnd.ptObjects D P B source E X hp hw objects,
      UtEnd.hvObjects D P B source E X hp hw highObjects⟩
  · rintro _ ⟨⟨H', OS', Vn, Vc', ⟨h1, h2, h3, h4, h5, h6⟩, ⟨Pt', e1, e2, e3, e4, e5⟩, finish, objects', highObjects'⟩, keep⟩
    exact ⟨H', OS', Vn, Vc', Pt', h1, h2, h3, h4, h5, h6, e1, e2, e3, e4, e5, finish keep, objects', highObjects'⟩

namespace BootWit

theorem w0_hvObjects {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) :
    HvObjects bst (bootH kb ib nc) (bootOS kb ib nc) (bootS kb ib nc r now mt) := by
  intro x hx _ _ _ cap
  rw [boot_null P x hx] at cap
  cases cap

theorem w1_hvObjects {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc) :
    HvObjects bst (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) :=
  fun _ hx p m a cap => ((w1_ptCapK P hx).2 p m a cap).elim

theorem w0_ptObjects {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) :
    PtObjects bst (bootH kb ib nc) (bootOS kb ib nc) (bootS kb ib nc r now mt) := by
  intro x hx _ _ _ _ cap
  rw [boot_null P x hx] at cap
  cases cap

theorem w1_ptObjects {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc) :
    PtObjects bst (w1H kb ib nc) (w1OS kb ib nc) (w1S kb ib nc r now mt sl uw) :=
  fun _ hx t m a v cap => w1_pt t ((w1_ptCapK P hx).1 t m a v cap)

theorem w0_eptPlaced {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc) (Pt : Set U64) :
    EptPlaced bst (bootH kb ib nc) (bootOS kb ib nc) Pt (bootS kb ib nc r now mt) := by
  intro x hx _ _ _ _ _ hc
  rw [boot_null P x hx] at hc
  cases hc

set_option maxHeartbeats 2000000 in
theorem w1_eptPlaced {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc) (Pt : Set U64) :
    EptPlaced bst (w1H kb ib nc) (w1OS kb ib nc) Pt (w1S kb ib nc r now mt sl uw) := by
  intro x hx p l m a v cap
  rcases w1_capS P hx with e | ⟨i, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;>
    rw [e] at cap <;> try cases cap
  all_goals (revert cap; capsplit (intro cap; cases cap))

end BootWit

end Fl4ProofsA64.P1.W7.R.ST
