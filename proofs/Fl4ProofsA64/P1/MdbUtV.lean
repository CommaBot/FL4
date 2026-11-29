/-
P1 (aarch64, gen 70): **the untyped caps' validity and region containment as a carried invariant** (Architect ruling of
2026-11-28 11:32Z, item 2) — `UtRV H OS s`: every live untyped cap `Untyped p sb fi dev` of `OS` is aligned to its
size and at most `untyped_max_bits` (47) bits (l4v `valid_cap` of an untyped cap), and for a RAM untyped every ghost
heap object meeting its region lies inside it (MdbRstD's `RegionIn`, l4v `valid_untyped`). It is MdbCapI's cap-local
`CapInv` at **`UtCP H`**, carried flatly beside `StZ ∧ FrameOK ∧ CoverZ` (no change to `StZ` / `HeapOK`). The free
index part of l4v's untyped validity, `fi ≤ 2^sb`, is `UtInvA.fib`, already in `StZ`'s `MdbST`: **`UtRV.utv`** gives
gen 69's `utv` triple from the two.

* `H` holds RAM heap objects only (ruling item 1): a device retype leaves `(H, OS)`'s ghost heap unchanged (MdbUtR's
  `UtAr` asks for the new objects in the grown heap only for a RAM retype), so a device untyped needs no region fact.
* Boot **`UtRV.empty`**; restart / any `OSKeep` **`UtRV.keepO`**; heap shrink (the reset's `H.drop`) **`UtRV.mono`**;
  the CNode decode by `FE` (**`UtCP.fe`**: MdbFrE's `FE` keeps an untyped's base, size and device bit); deletion by
  MdbCapI's `LoopMZ.ciM` (`UtCP.null`, `UtCP.zombie`).
* **Retype**: **`LoopV.ur`** (after the retype loop: the source keeps its `(p, sb, dev)`, each new slot holds
  `newCapA`, every other slot keeps its cap); old caps over the grown heap by **`UtCP.grow`** (new objects lie in the
  parent's free part `[p + fi, p + 2^sb)`, MdbUtW's `utGrow.inR` shape) with **`ut_side`** (`UtInvA.noov` at the
  parent: an old RAM untyped's region is disjoint from the free part or contains the parent's region); a new untyped
  child (`newCapA_utE`: only type 0) at `aligned + j·2^us` is aligned (**`UtArgs.zalA`**: `align_up` to the object size)
  and at most 47 bits (**`untyped.retype_size.le47`**: `retype_size`'s `MAX_UNTYPED` check), and no heap object meets
  its region (it lies in the parent's free part, `ValidUntypedA`). Tops **`untyped.retype.ur`** (`untyped.retype.fr`'s
  hypotheses), **`untyped.retype.urQ`** (node facts from the scheduler invariant and debug lists), **`untyped.retype.urU`**
  (a decode-checked non-reset retype from the decode's start, MdbFrU's `stZFU` shape).

No named premise; new definitions and theorems only.

(gen 71, ruling of 2026-11-28 12:02Z) `UtCP` (def body, in place) also asks `4 ≤ sb` (l4v `valid_cap`'s
`untyped_min_bits`; the decode's `MIN_UNTYPED` check, MdbUtW's `untyped.retype_size.ge4`), so that QueueUtRetype's
`UtSize` at the reset follows from the carried invariant (**`UtRV.ge4`**); `untyped.retype.ur` / `urQ` take the new
objects' size `4 ≤ zA` beside `≤ 47` (statements changed in place, `urU` supplies it from `retype_size`).
-/
import Fl4ProofsA64.P1.MdbRstD
import Fl4ProofsA64.P1.MdbUtW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {Sg : Set U64}
variable {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The invariant -/

/-- **One untyped cap's validity and region containment** (module docstring). -/
def UtCP (H : Heap) (c : capability.Cap) : Prop :=
  ∀ p sb fi dev, c = .Untyped p sb fi dev →
    (p.val % 2 ^ sb.val = 0 ∧ sb.val ≤ 47 ∧ 4 ≤ sb.val) ∧ (dev = false → RegionIn H p.val (p.val + 2 ^ sb.val))

/-- **Every live untyped cap of `OS` valid, RAM ones containing the heap objects they meet** (module docstring). -/
def UtRV (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop :=
  CapInv st (UtCP H) OS s

theorem UtCP.null (H : Heap) : UtCP H .Null := fun _ _ _ _ h => by cases h

theorem UtCP.zombie (H : Heap) (p t n : U64) : UtCP H (.Zombie p t n) := fun _ _ _ _ h => by cases h

/-- `UtCP` is closed along MdbFrE's `FE`. -/
theorem UtCP.fe {d c : capability.Cap} (e : FE d c) (h : UtCP H c) : UtCP H d := by
  intro p sb fi dev hd
  obtain ⟨i0, hc⟩ := e.2.2.1 p sb fi dev hd
  exact h p sb i0 dev hc

/-- `UtCP` does not see the free index. -/
theorem UtCP.fi {p sb fi fi' : U64} {dev : Bool} (h : UtCP H (.Untyped p sb fi dev)) :
    UtCP H (.Untyped p sb fi' dev) :=
  UtCP.fe (FE.utI p sb fi' fi dev) h

theorem RegionIn.mono {H' : Heap} {lo hi : Nat} (h : RegionIn H lo hi)
    (hs : ∀ q k, H' q = some k → H q = some k) : RegionIn H' lo hi :=
  fun q k hq hm => h q k (hs q k hq) hm

theorem UtCP.mono {H' : Heap} {c : capability.Cap} (h : UtCP H c) (hs : ∀ q k, H' q = some k → H q = some k) :
    UtCP H' c :=
  fun p sb fi dev e => ⟨(h p sb fi dev e).1, fun hd => ((h p sb fi dev e).2 hd).mono hs⟩

/-- **Boot**: null `OS` slots. -/
theorem UtRV.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : UtRV st H OS s :=
  CapInv.empty (UtCP.null H) h

theorem UtRV.keepO {s s' : S} (h : UtRV st H OS s) (k : OSKeep st OS s s') : UtRV st H OS s' :=
  CapInv.keepO (P := UtCP H) h k

/-- **A smaller heap** (the reset's drop). -/
theorem UtRV.mono {H' : Heap} {s : S} (h : UtRV st H OS s) (hs : ∀ q k, H' q = some k → H q = some k) :
    UtRV st H' OS s :=
  fun y hy => UtCP.mono (h y hy) hs

/-- **Gen 69's `utv`** of a live untyped cap: `UtRV` and `UtInvA.fib` (in `MdbST`). -/
theorem UtRV.utv {s : S} (hR : UtRV st H OS s) (hm : MdbST st OS s) {y p sb fi : U64} {dev : Bool} (hy : y ∈ OS)
    (hc : capA st s y = .Untyped p sb fi dev) : p.val % 2 ^ sb.val = 0 ∧ sb.val ≤ 47 ∧ fi.val ≤ 2 ^ sb.val := by
  obtain ⟨G, par, -, -, -, -, -, -, hU⟩ := hm
  have h := hR y hy p sb fi dev hc
  exact ⟨h.1.1, h.1.2.1, hU.fib y hy p sb fi dev hc⟩

/-- (gen 71) **A live untyped cap has at least `MIN_UNTYPED` = 4 bits** (l4v `valid_cap`'s `untyped_min_bits`). -/
theorem UtRV.ge4 {s : S} (hR : UtRV st H OS s) {y p sb fi : U64} {dev : Bool} (hy : y ∈ OS)
    (hc : capA st s y = .Untyped p sb fi dev) : 4 ≤ sb.val :=
  (hR y hy p sb fi dev hc).1.2.2

/-- **`RegionIn` of a live RAM untyped cap.** -/
theorem UtRV.rin {s : S} (hR : UtRV st H OS s) {y p sb fi : U64} (hy : y ∈ OS)
    (hc : capA st s y = .Untyped p sb fi false) : RegionIn H p.val (p.val + 2 ^ sb.val) :=
  (hR y hy p sb fi false hc).2 rfl

/-! ## Retype -/

/-- `newCapA` makes an untyped only for type 0, at its base, of the user size and the retype's device bit. -/
theorem newCapA_utE {n : Nat} {base us p b i : U64} {dev e : Bool} (h : newCapA n base us dev = .Untyped p b i e) :
    n = 0 ∧ p = base ∧ b = us ∧ e = dev := by
  obtain ⟨h0, h1⟩ := newCapA_ut (n := n) (base := base) (us := us) (dev := dev) (by rw [h]; rfl)
  rw [h] at h1
  injection h1 with a1 a2 a3 a4
  exact ⟨h0, a1, a2, a4⟩

/-- **`retype_size`'s object size is at most `MAX_UNTYPED` = 47 bits.** -/
theorem untyped.retype_size.le47 {nt us val : U64} (h : untyped.retype_size nt us = ok (.Ok val)) :
    val.val ≤ 47 := by
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA h
  have c4 : ¬ nt >= fl4_abi.consts.object.Count := fun hc => by
    have : (fl4_abi.consts.object.Count).val ≤ nt.val := hc
    simp [fl4_abi.consts.object.Count] at this; omega
  have c1 : ¬ us >= 64#u64 := fun hc => by
    have : (64#u64 : U64).val ≤ us.val := hc
    simp at this; omega
  by_contra hc
  have c2 : zA nt.val us > fl4_abi.consts.bits.MAX_UNTYPED := by
    show (fl4_abi.consts.bits.MAX_UNTYPED).val < (zA nt.val us).val
    rw [← hval]; simp [fl4_abi.consts.bits.MAX_UNTYPED]; omega
  unfold untyped.retype_size at h
  rw [if_neg c4, object_size_eqA nt us hn, bind_ok] at h
  dsimp only at h
  rw [if_neg c1, if_pos c2] at h
  simp only [error.range] at h
  exact absurd (okinj h) (by simp)

/-- **The creation's start is aligned to the object size, of at most 47 bits** (`align_up` in `UtArgs`). -/
theorem UtArgs.zalA {s0 : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s0) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {slot p sb fi aligned nt us dest off win : U64} {dev reset : Bool}
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hv : p.val % 2 ^ sb.val = 0 ∧ sb.val ≤ 47 ∧ fi.val ≤ 2 ^ sb.val)
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    aligned.val % 2 ^ (zA nt.val us).val = 0 ∧ (zA nt.val us).val ≤ 47 := by
  obtain ⟨-, -, -, hA0, hAw, -, -, hPM⟩ := UtArgs.arithA hT hx hcs hv hU
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -, -, eal, -, -⟩ := hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hw1 : 1 ≤ win.val := by
    have := untyped.retype_dest.win1 (st := st) s0 x idx dep off win
    rw [erd, WP.spec_ok] at this; exact this dest rfl
  rw [← hval] at hAw ⊢
  generalize (if reset then 0#u64 else fi) = f at eal hA0
  have hk : 1 * 2 ^ val.val ≤ win.val * 2 ^ val.val := Nat.mul_le_mul_right _ hw1
  have hal' : aligned.val < 2 ^ 64 := aligned.bv.isLt
  have hpf : (wa p f).val = p.val + f.val := by rw [wa_val, Nat.mod_eq_of_lt (by omega)]
  have hal := align_up_valA hv64 (by rw [hpf]; omega) eal
  exact ⟨by rw [hal]; simp, untyped.retype_size.le47 ers⟩

/-- **An old cap over the grown heap**: new objects lie in `[lo, hi)`, which the cap's RAM region misses or
contains. -/
theorem UtCP.grow {H' : Heap} {lo hi : Nat} {c : capability.Cap} (h : UtCP H c)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨ (lo ≤ q.val ∧ q.val + 2 ^ k.bits ≤ hi))
    (hD : ∀ p b i, c = .Untyped p b i false →
      p.val + 2 ^ b.val ≤ lo ∨ hi ≤ p.val ∨ (p.val ≤ lo ∧ hi ≤ p.val + 2 ^ b.val)) : UtCP H' c := by
  intro p b i d e
  refine ⟨(h p b i d e).1, fun hd q k hq hm => ?_⟩
  subst hd
  rcases hH' q k hq with ho | ⟨h1, h2⟩
  · exact (h p b i false e).2 rfl q k ho hm
  · unfold MeetsR at hm
    rcases hD p b i e with g | g | ⟨g1, g2⟩ <;> omega

/-- **`UtInvA.noov` at the parent**: an old RAM untyped's region misses the parent's free part or contains the
parent's region. -/
theorem ut_side {s : S} {par : U64 → Option U64} (hU : UtInvA st OS par s) {x y : U64} (hx : x ∈ OS) (hy : y ∈ OS)
    {p sb fi : U64} {dev : Bool} (hcx : capA st s x = .Untyped p sb fi dev) :
    ∀ p' b' i', capA st s y = .Untyped p' b' i' false →
      p'.val + 2 ^ b'.val ≤ p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ p'.val ∨
        (p'.val ≤ p.val + fi.val ∧ p.val + 2 ^ sb.val ≤ p'.val + 2 ^ b'.val) := by
  intro p' b' i' hcy
  have rx := ut_rangeA (capA_ut_b hcx) (by
    have := hU.reg x hx (by rw [hcx]; exact physA_ut _ _ _ _); rwa [hcx] at this)
  have ry := ut_rangeA (capA_ut_b hcy) (by
    have := hU.reg y hy (by rw [hcy]; exact physA_ut _ _ _ _); rwa [hcy] at this)
  have h1 : 1 ≤ 2 ^ b'.val := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  rcases hU.noov x hx p sb fi dev hcx y hy (by rw [hcy]; exact physA_ut _ _ _ _) with hd | ⟨-, hw⟩
  · unfold DisjRA at hd
    rw [hcy, ry.1, ry.2.1] at hd
    omega
  · unfold WithinA at hw
    rw [hcx, hcy, rx.1, rx.2.1, ry.1, ry.2.1] at hw
    omega

/-- **`UtRV` after the retype loop** (module docstring). -/
theorem LoopV.ur {H' : Heap} {s sf : S} {src p sb fi : U64} {dev : Bool} {F w : Nat} {dslot : Nat → U64}
    {cj : Nat → capability.Cap} (hold : ∀ y ∈ OS, UtCP H' (capA st s y)) (hnew : ∀ j, j < w → UtCP H' (cj j))
    (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (h : LoopV st OS s src p sb dev F dslot cj sf w) : UtRV st H' OS sf := by
  obtain ⟨⟨G, -, -, -, hk, ⟨nfi, hsf⟩, hn⟩, -⟩ := h
  intro y hy
  by_cases ys : y = src
  · rw [ys, hsf]
    have h0 := hold src hsrc
    rw [hcs] at h0
    exact h0.fi
  by_cases hyd : ∃ j, j < w ∧ y = dslot j
  · obtain ⟨j, hj, rfl⟩ := hyd
    rw [hn j hj]; exact hnew j hj
  · rw [hk y hy ys fun j hj e => hyd ⟨j, hj, e⟩]; exact hold y hy

section arch
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **Retype (no reset) carries `UtRV` into the grown heap** (module docstring; `untyped.retype.fr`'s hypotheses, the
grown heap `H'` the old one plus objects in the creation's window, the window aligned to the object size of at most
47 bits). -/
theorem untyped.retype.ur (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} {H' : Heap} (hSt : StZ st H Cs OS s) (hR : UtRV st H OS s) (a : A)
    {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (nt us dcn off len base : U64) (device : Bool) (hdv : device = dev) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : base.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ base.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ base.val + len.val * 2 ^ (zA nt.val us).val))
    (hzal : base.val % 2 ^ (zA nt.val us).val = 0) (h47 : (zA nt.val us).val ≤ 47) (h4 : 4 ≤ (zA nt.val us).val)
    (h0 : 0#u64 ∈ Cs) (hN0 : NodePlaced st H.tcbs s 0#u64)
    (hnC : ¬ W7.CapW H.tcbs H.omega Sg (nwA st s))
    (hhd0 : L.mem s (nwA st s) = 0#u64 ∨ H (L.mem s (nwA st s)) = some .tcb)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => UtRV st H' OS r.2.1 ⦄ := by
  obtain ⟨hSA, -, hK⟩ := hSt
  have hnA := nodeAt_aligned hN0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK h0 hN0 (by rw [debug_val]; omega)
  obtain ⟨hS, -, hV, hUZ, -⟩ := id hSA
  obtain ⟨G, par, hM, -, -, hN, -, hTr, hU⟩ := id hS
  have hT : TreeA st OS G par s := ⟨hM, hTr, hU⟩
  have hpfit := (ut_rangeA (capA_ut_b hcs) (by
    have := hU.reg src hsrc (by rw [hcs]; exact physA_ut _ _ _ _); rwa [hcs] at this)).2.2
  have hold : ∀ y ∈ OS, UtCP H' (capA st s y) := fun y hy =>
    UtCP.grow (lo := p.val + fi.val) (hi := p.val + 2 ^ sb.val) (hR y hy)
      (fun q k hq => (hH' q k hq).imp_right fun ⟨_, g1, g2⟩ => ⟨by omega, by omega⟩)
      (fun p' b' i' e => ut_side hU hsrc hy hcs p' b' i' e)
  have hnew : ∀ j, j < len.val → UtCP H' (newCapA nt.val (bjA base (zA nt.val us) j) us device) := by
    intro j hj p' b' i' d' e
    obtain ⟨e0, ep, eb, ed⟩ := newCapA_utE e
    rw [ep, eb, ed]
    have hz0 : zA nt.val us = us := by rw [e0]; rfl
    rw [hz0] at hzal h47 h4 hAw hH' ⊢
    have a1 : (j + 1) * 2 ^ us.val ≤ len.val * 2 ^ us.val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at a1
    have hk1 : 1 ≤ 2 ^ us.val := Nat.one_le_two_pow
    have hb := bjA_val (base := base) (z := us) (j := j) (by omega)
    refine ⟨⟨by rw [hb, Nat.add_mul_mod_self_right]; exact hzal, h47, h4⟩, fun hd q k hq hm => ?_⟩
    have hcs' : capA st s src = .Untyped p sb fi false := by rw [hcs, ← hdv, hd]
    rcases hH' q k hq with ho | ⟨hne, -⟩
    · rw [hb] at hm ⊢
      unfold MeetsR at hm
      rcases hV src hsrc p sb fi hcs' q k ho with g | g <;> omega
    · exact absurd e0 hne
  cases dev
  · exact WP.spec_mono (untyped.retype.lvR hA hH hO hT hN hV hUZ a hsrc hcs nt us dcn off len base device hdv hn hz
      hal hfi hA0 hAw hnA hnC hnF hhd0 hdO hdn hdc hinj hcan hus) fun r ⟨_, hLV, _⟩ =>
        LoopV.ur hold hnew hsrc hcs hLV
  · exact WP.spec_mono (untyped.retype.lvD hH hO hT hN hV hUZ a hsrc hcs nt us dcn off len base device hdv hn hz
      (hdev rfl) hfi hA0 hAw hnF hdO hdn hdc hinj hcan hus) fun r ⟨_, hLV, _⟩ =>
        LoopV.ur hold hnew hsrc hcs hLV

/-- **`untyped.retype.ur` with `hnC` / `hhd0` from the scheduler invariant and the debug lists** (MdbFrU's `frQ`
shape). -/
theorem untyped.retype.urQ (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} {H' : Heap} (hSt : StZ st H Cs OS s) (hR : UtRV st H OS s)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hDb : DbgTz st H.tcbs Cs s) (h0 : 0#u64 ∈ Cs) (a : A)
    {src p sb fi : U64} {dev : Bool} (hsrc : src ∈ OS) (hcs : capA st s src = .Untyped p sb fi dev)
    (nt us dcn off len base : U64) (device : Bool) (hdv : device = dev) (hn : nt.val < 15)
    (hz : (zA nt.val us).val < 64) (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : base.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ base.val)
    (hAw : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ base.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ base.val + len.val * 2 ^ (zA nt.val us).val))
    (hzal : base.val % 2 ^ (zA nt.val us).val = 0) (h47 : (zA nt.val us).val ≤ 47) (h4 : 4 ≤ (zA nt.val us).val)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len device ⦃ r => UtRV st H' OS r.2.1 ⦄ :=
  untyped.retype.ur hA hH hO hSt hR a hsrc hcs nt us dcn off len base device hdv hn hz hdev hal hfi hA0 hAw hH' hzal
    h47 h4 h0 (q.nodes _ h0) (fun hb => capw_ne_node q hb h0 (by rw [debug_val]; omega) rfl) (hDb.dh _ h0) hdO hdn
    hdc hinj hcan hus

set_option maxHeartbeats 1000000 in
/-- **A non-reset retype the decode checked carries `UtRV`, the facts taken at the decode's start** (MdbFrU's
`stZFU` shape; the alignment and size of the creation from `UtArgs.zalA`). -/
theorem untyped.retype.urU (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) (hW : WinOK H.tcbs H.omega) {s0 s2 : S} {H' : Heap}
    (hT0 : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s0) (hSt : StZ st H Cs OS s0) (hR : UtRV st H OS s0)
    {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (hDb : DbgTz st H.tcbs Cs s0)
    (hrun : Runnable (L.mem s0 (Fl4ProofsA64.P1.stA (L.curW s0))))
    (e : sched.set_thread_state st s0 (L.curW s0) sched.TS_RESTART = ok s2) (h0 : 0#u64 ∈ Cs) (a : A)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    {slot p sb fi aligned nt us dest off win : U64} {dev : Bool} (hsrc : slot ∈ OS)
    (hcs : capA st s0 slot = .Untyped p sb fi dev)
    (hU : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win)
    (hdev : dev = true → nt.val ≠ 1 ∧ nt.val ≠ 12 ∧ nt.val ≠ 14)
    (hal : aligned.val % 8 = 0)
    (hfi : fi.val < 2 ^ sb.val) (hA0 : p.val + fi.val ≤ aligned.val)
    (hAw : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hH' : ∀ q k, H' q = some k → H q = some k ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + 2 ^ k.bits ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val))
    (hinj : ∀ j l, j < win.val → l < win.val → djA dest off j = djA dest off l → j = l)
    (hcan : ∀ j, j < win.val → CapRt.Canonical (bjA aligned (zA nt.val us) j)) :
    untyped.retype st ar s2 a slot false aligned nt us dest off win dev ⦃ r => UtRV st H' OS r.2.1 ⦄ := by
  obtain ⟨k, w⟩ := restart_frame (OS := OS) hO q e
  obtain ⟨q2, hDb2⟩ := restart_qd q hDb (runnable_ok hrun).1 e
  have hSt2 := StZ.restart hH hO q hSt k w
  have hzl := UtArgs.zalA hT0 hx hcs (hR.utv hSt.1.1 hsrc hcs) hU
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, -⟩ := id hU
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hdn := UtArgs.hdn hT0 hx hU
  have hdO : ∀ j, j < win.val → djA dest off j ∈ OS := fun j hj =>
    (untyped.retype_dest.cov hO hT0 hSt.1.1 (hx x hxm hx0) erd j hj).1
  exact untyped.retype.urQ hA hH hO hSt2 (hR.keepO k) q2 hDb2 h0 a hsrc (by rw [k.capA hsrc]; exact hcs)
    nt us dest off win aligned dev rfl hn (by rw [← hval]; exact hv64) hdev hal hfi hA0 hAw hH' hzl.1 hzl.2
    (by rw [← hval]; exact untyped.retype_size.ge4 ers) hdO
    (fun j hj => by rw [k.capA (hdO j hj)]; exact hdn j hj) (fun j hj => hO.canon hW (hdO j hj)) hinj hcan hus

end arch

end ST
end R
end W7

end

end Fl4ProofsA64.P1
