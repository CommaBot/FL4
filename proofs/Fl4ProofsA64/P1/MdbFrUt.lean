/-
P1 (aarch64, gen 139): **`FrUtOrd` and `UserOffFr` from the derivation tree** (Architect 04:01Z R1 route: the
narrow sibling `FrUtOrd` of MdbUt's `UtRangeOrd`, then R1's `UserOffFr`).

Finding (route): MdbTreeA's `TreeA.utRangeOrd` reads its key cap only through `physA = true` and `isUtA = false`
(`UtInvA.drange` relates an untyped cap to **every** physical cap whose range meets it, `UtInvA.anc` excludes the
untyped-below-non-untyped direction). Frames are physical and not untyped, so the same derivation gives the frame
sibling **as a theorem of the carried tree** (`MdbST`, inside `SysL`), not as a new invariant field: it holds at every
state where `SysL` holds, so its preservation across boot / CNode Copy-Mint-Move-Mutate-Rotate / UntypedRetype /
Delete-Revoke is that of `SysL` (already proved by every `*_sysL` top). Stronger than the ruled form: every
`Untyped` (revocable or not), every frame cap (device or not), base in the region.

* `cap_rangeA` (any cap's range when it does not wrap, x86 `ut_range` generalised), `isFrA_phys`, `frA_size`.
* **`TreeA.desc_of_meet`**: a physical non-untyped cap whose range meets an untyped cap's is its descendant;
  `TreeA.path_of_desc` (a descendant is reached along `NEXT` through the region).
* **`FrUtOrd st OS s`** (the ruled statement): every `Untyped p b i d` slot `u`, every frame-cap slot `c` with base in
  `[p, p + 2^b)`: `c` is reached from `u` along `NEXT`, every slot after `u` up to `c` in `u`'s region.
  **`TreeA.frUtOrd`**, `MdbST.frUtOrd`, **`SysL.frUtOrd`**.
* **R1: `TreeA.userOffFr`** — S1aFrW's `UserOffFr` (= S1aUser's `UserOffUt` at MdbFrK's `FrameWords`) holds at every
  tree state: (i) from `UtInvA.noov` (a frame meeting a free region would be untyped), (ii) from `desc_of_meet`
  (a frame meeting a childless untyped's region would be its descendant, the first of which is `NEXT u`, in the
  region). `MdbST.userOffFr`, **`SysL.userOffFr`**, `SysL.userOffUb` (any `Ub` covered by live frames, `UbFr`).
  So the R1 preservation across the arms is the arms' `SysL` posts: `spec_userOffFr` (any `SysL` post),
  `untyped.decode.userOffFr` (retype, at the grown `OS1 ∪ NewSl`, over MdbGrowN's `sysLN`).
* `syscall.decode_invocation.untyped_ntOffF`: S1aUser's `untyped_ntOffU` with its `UserOffUt` hypothesis discharged
  for every word set covered by live frames.

Named premises: none. Case facts: **S1aUser's `UserOffUt` is no longer needed at `FrameWords` (or any `UbFr` word
set)** — it is the theorem `SysL.userOffFr` / `SysL.userOffUb`.
-/
import Fl4ProofsA64.P1.S1aFrW
import Fl4ProofsA64.P1.MdbGrowN
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## Ranges -/

/-- **Any cap's range when it does not wrap** (x86 `ut_range`, any cap). -/
theorem cap_rangeA {c : capability.Cap} (hb : (sizeA c).val < 64) (hr : baseA c ≤ topA c) :
    topA c = (ptrA c).val + 2 ^ (sizeA c).val - 1 ∧ (ptrA c).val + 2 ^ (sizeA c).val ≤ 2 ^ 64 := by
  have hm := mskA_val hb
  have h1 : 1 ≤ 2 ^ (sizeA c).val := Nat.one_le_two_pow
  have hp : 2 ^ (sizeA c).val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  have ht : topA c = ((ptrA c).val + (2 ^ (sizeA c).val - 1)) % 2 ^ 64 := by
    unfold topA; rw [wa_val, hm]
  have hb' : baseA c = (ptrA c).val := rfl
  rw [hb', ht] at hr
  have hpv : (ptrA c).val < 2 ^ 64 := (ptrA c).hBounds
  have hnw : (ptrA c).val + (2 ^ (sizeA c).val - 1) < 2 ^ 64 := by
    by_contra hc
    have : ((ptrA c).val + (2 ^ (sizeA c).val - 1)) % 2 ^ 64 = (ptrA c).val + (2 ^ (sizeA c).val - 1) - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, by omega⟩
  rw [ht, Nat.mod_eq_of_lt hnw]; omega

theorem isFrA_phys {c : capability.Cap} (h : isFrA c = true) : physA c = true ∧ isUtA c = false := by
  cases c with
  | Frame ptr sz r d x1 x2 x3 x4 =>
    refine ⟨?_, rfl⟩
    have e := physA_eq (.Frame ptr sz r d x1 x2 x3 x4)
    simp only [objects.cap_is_physical] at e
    exact (okinj e).symm
  | _ => simp [isFrA] at h

/-- A frame cap's base and size bits. -/
theorem frA_size {ptr rights x3 x4 bits : U64} {size : capability.FrameSize} {dv x1 x2 : Bool}
    (hb : size.bits = ok bits) :
    ptrA (.Frame ptr size rights dv x1 x2 x3 x4) = ptr ∧ sizeA (.Frame ptr size rights dv x1 x2 x3 x4) = bits ∧
      bits.val < 64 ∧ physA (.Frame ptr size rights dv x1 x2 x3 x4) = true ∧
      isUtA (.Frame ptr size rights dv x1 x2 x3 x4) = false := by
  obtain ⟨b', hb', h64⟩ : ∃ b' : U64, size.bits = ok b' ∧ b'.val < 64 := by
    cases size <;> exact ⟨_, rfl, by simp⟩
  have e0 : b' = bits := okinj (hb'.symm.trans hb)
  subst e0
  have p1 := ptrA_eq (.Frame ptr size rights dv x1 x2 x3 x4)
  simp only [capability.Cap.ptr] at p1
  have s1 := sizeA_eq (.Frame ptr size rights dv x1 x2 x3 x4)
  simp only [objects.cap_size_bits] at s1
  rw [hb'] at s1
  exact ⟨(okinj p1).symm, (okinj s1).symm, h64, (isFrA_phys rfl).1, rfl⟩

/-! ## The tree relates every physical cap meeting an untyped -/

section gen
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64}

/-- **A physical non-untyped cap whose range meets an untyped cap's is its descendant** (`drange` + `anc`). -/
theorem TreeA.desc_of_meet {s : S} (h : TreeA st OS G par s) {u p b i : U64} {d : Bool} (hu : u ∈ OS)
    (hcu : capA st s u = .Untyped p b i d) {c : U64} (hc : c ∈ OS) (hpc : physA (capA st s c) = true)
    (hnu : isUtA (capA st s c) = false) (hnd : ¬ DisjA (capA st s c) (capA st s u)) : Mdb.Desc par c u := by
  have hU := h.ut
  have hcu' : c ≠ u := fun e => by rw [e, hcu] at hnu; simp [isUtA] at hnu
  rcases hU.drange u hu p b i d hcu c hc hcu' hpc hnd with hD | hD
  · exact hD
  · have := hU.anc c u hD (by rw [hcu]; rfl)
    rw [hnu] at this; cases this

/-- A descendant of an `Untyped` slot is reached from it along `NEXT` through its region. -/
theorem TreeA.path_of_desc {s : S} (h : TreeA st OS G par s) {u p b i : U64} {d : Bool} (hu : u ∈ OS)
    (hcu : capA st s u = .Untyped p b i d) {c : U64} (hD : Mdb.Desc par c u) :
    UtAbs.Path (NxA st s) (InU st OS s (.Untyped p b i d)) u c := by
  have huG : u ∈ G.flatten := (h.lk.members u).2 ⟨hu, by rw [hcu]; exact fun e => by cases e⟩
  exact h.path_desc huG hD fun z hz => h.inU_desc hu hcu hz

/-- **The physical-cap form of `UtRangeOrd`** (`TreeA.utRangeOrd` without the key restriction). -/
theorem TreeA.physOrd {s : S} (h : TreeA st OS G par s) {u p b i : U64} {d : Bool} (hu : u ∈ OS)
    (hcu : capA st s u = .Untyped p b i d) {c : U64} (hc : c ∈ OS) (hpc : physA (capA st s c) = true)
    (hnu : isUtA (capA st s c) = false) (h1 : p.val ≤ (ptrA (capA st s c)).val)
    (h2 : (ptrA (capA st s c)).val < p.val + 2 ^ b.val) :
    UtAbs.Path (NxA st s) (InU st OS s (.Untyped p b i d)) u c := by
  have hU := h.ut
  have hru := hU.reg u hu (by rw [hcu]; exact physA_ut _ _ _ _)
  rw [hcu] at hru
  obtain ⟨r1, r2, -⟩ := ut_rangeA (capA_ut_b hcu) hru
  have hrc := hU.reg c hc hpc
  have hbc : baseA (capA st s c) = (ptrA (capA st s c)).val := rfl
  have hnd : ¬ DisjA (capA st s c) (capA st s u) := by
    unfold DisjA; rw [hcu, r1, r2]; have : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow; omega
  exact h.path_of_desc hu hcu (h.desc_of_meet hu hcu hc hpc hnu hnd)

end gen

/-! ## `FrUtOrd` -/

/-- **`FrUtOrd`** (module docstring; the frame sibling of MdbUt's `UtRangeOrd`, ruled 04:01Z). -/
structure FrUtOrd (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop where
  ord : ∀ u ∈ OS, ∀ p b i d, capA st s u = .Untyped p b i d → ∀ c ∈ OS, isFrA (capA st s c) = true →
    p.val ≤ (ptrA (capA st s c)).val → (ptrA (capA st s c)).val < p.val + 2 ^ b.val →
    UtAbs.Path (NxA st s) (InU st OS s (.Untyped p b i d)) u c

section fr
variable {OS : Set U64} {G : List (List U64)} {par : U64 → Option U64}

theorem TreeA.frUtOrd {s : S} (h : TreeA st OS G par s) : FrUtOrd st OS s :=
  ⟨fun _ hu _ _ _ _ hcu _ hc hf h1 h2 =>
    h.physOrd hu hcu hc (isFrA_phys hf).1 (isFrA_phys hf).2 h1 h2⟩

theorem MdbST.frUtOrd {s : S} (h : MdbST st OS s) : FrUtOrd st OS s := by
  obtain ⟨G, par, hT, -, -⟩ := h.tree
  exact hT.frUtOrd

/-! ## R1: `UserOffFr` from the tree -/

/-- **R1: the live frame words are off every RAM untyped's free region and off a childless one's full region**
(module docstring). -/
theorem TreeA.userOffFr {s : S} (h : TreeA st OS G par s) : UserOffFr st OS s := by
  have hU := h.ut
  -- a frame word's cap: physical, not untyped, its range `[ptr, ptr + 2^bits)`
  have FW : ∀ w ∈ FrameWords st OS s, ∃ y ∈ OS, physA (capA st s y) = true ∧ isUtA (capA st s y) = false ∧
      baseA (capA st s y) ≤ w.val ∧ w.val ≤ topA (capA st s y) := by
    rintro w ⟨-, y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hcy, hb, hw1, hw2⟩
    obtain ⟨e1, e2, h64, hph, hnu⟩ := frA_size (rights := rights) (dv := false) (x1 := x1) (x2 := x2)
      (x3 := x3) (x4 := x4) (ptr := ptr) hb
    have hr := hU.reg y hy (by rw [hcy]; exact hph)
    rw [hcy] at hr
    have hs : (sizeA (.Frame ptr size rights false x1 x2 x3 x4)).val < 64 := by rw [e2]; exact h64
    obtain ⟨t1, -⟩ := cap_rangeA hs hr
    refine ⟨y, hy, by rw [hcy]; exact hph, by rw [hcy]; exact hnu, ?_, ?_⟩
    · rw [hcy]; show (ptrA _).val ≤ w.val; rw [e1]; exact hw1
    · rw [hcy, t1, e1, e2]; omega
  refine ⟨fun u hu p b i hcu w hw ⟨h1, h2⟩ => ?_, fun u hu p b i hcu hn w hw ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨y, hy, hph, hnu, g1, g2⟩ := FW w hw
    rcases hU.noov u hu p b i false hcu y hy hph with g | ⟨g, -⟩
    · unfold DisjRA at g; omega
    · rw [hnu] at g; cases g
  · obtain ⟨y, hy, hph, hnu, g1, g2⟩ := FW w hw
    have hru := hU.reg u hu (by rw [hcu]; exact physA_ut _ _ _ _)
    rw [hcu] at hru
    obtain ⟨r1, r2, -⟩ := ut_rangeA (capA_ut_b hcu) hru
    have hnd : ¬ DisjA (capA st s y) (capA st s u) := by
      unfold DisjA; rw [hcu, r1, r2]; have : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow; omega
    exact hn (h.path_of_desc hu hcu (h.desc_of_meet hu hcu hy hph hnu hnd)).first

theorem MdbST.userOffFr {s : S} (h : MdbST st OS s) : UserOffFr st OS s := by
  obtain ⟨G, par, hT, -, -⟩ := h.tree
  exact hT.userOffFr

end fr

section sys
variable {H : Heap} {Cs OS : Set U64} {ia ie : Nat}

theorem SysL.frUtOrd {s : S} (B : SysL st H Cs OS ia ie s) : FrUtOrd st OS s := B.sys.stz.1.1.frUtOrd

/-- **R1 at every `SysL` state.** -/
theorem SysL.userOffFr {s : S} (B : SysL st H Cs OS ia ie s) : UserOffFr st OS s := B.sys.stz.1.1.userOffFr

/-- **`UserOffUt` at any aligned word set covered by live frames** (`UbFr`, the entry ghost `Ub`). -/
theorem SysL.userOffUb {s : S} (B : SysL st H Cs OS ia ie s) {Ub : Set U64} (hU : UbFr st OS Ub s)
    (hal : ∀ b ∈ Ub, Aligned b) : UserOffUt st OS Ub s :=
  B.userOffFr.toUb hU hal

/-- **R1 preservation along any step with a `SysL` post.** -/
theorem spec_userOffFr {α : Type _} {m : Result α} {Hf : α → Heap} {OSf : α → Set U64} {sf : α → S}
    (h : m ⦃ r => SysL st (Hf r) Cs (OSf r) ia ie (sf r) ⦄) :
    m ⦃ r => SysL st (Hf r) Cs (OSf r) ia ie (sf r) ∧ UserOffFr st (OSf r) (sf r) ⦄ :=
  WP.spec_mono h fun _ B => ⟨B, B.userOffFr⟩

end sys

section top
variable {H : Heap} {Cs Rp Nt OS : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- **R1 across retype**: `UserOffFr` at the grown slot set `OS1 ∪ NewSl …` of every creation's end (MdbGrowN's
`sysLN`; at the error exits the slot set `OS ∪ ∅`). -/
theorem untyped.decode.userOffFr (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ UserOffFr st OS' s' ⦄ := by
  refine WP.spec_mono (untyped.decode.sysLN hA D P B hcap hfm a lbl len buf (fun _ _ _ => True) trivial
    (by intros; trivial)) ?_
  rintro ⟨_, _, _⟩ ⟨H', OS', B', -⟩
  exact ⟨H', OS', B', B'.userOffFr⟩

/-- **The untyped arm carries `NtOffU` for any word set covered by live frames** (S1aUser's `untyped_ntOffU`, its
`UserOffUt` hypothesis discharged by `SysL.userOffUb`). -/
theorem syscall.decode_invocation.untyped_ntOffF (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) {Uw : Set U64} (hU : UbFr st OS Uw s0)
    (hal : ∀ b ∈ Uw, Aligned b) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (NtOffU H Uw → NtOffU H' Uw) ⦄ :=
  syscall.decode_invocation.untyped_ntOffU hA D P B hcap hfm a lbl len blk call don fp buf (B.userOffUb hU hal)

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
