/-
P1 (aarch64): active VSpace paths and exact backing capabilities.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Ept

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- The width selected by the concrete Stage-2 walker. -/
def s1aIpaWidth (n : U64) : Nat := if n.val ≤ 42 then 40 else if n.val = 44 then 44 else 48

def s1aTopShift (tag n : U64) : Nat :=
  if tag = 0#u64 then 39 else if tag = 2#u64 then 30 else if n.val ≤ 42 then 30 else 39

/-- Bytes occupied by the usable descriptor slots at this level. -/
def s1aTableWidth (tag n : U64) (shift : Nat) : Nat :=
  if shift = s1aTopShift tag n then
    if tag = 1#u64 then 8 * 2 ^ (s1aIpaWidth n - shift)
    else if tag = 0#u64 then 2048 else 4096
  else 4096

def s1aUserRange (tag n : U64) (first size : Nat) : Prop :=
  if tag = 0#u64 then first + size ≤ fl4_abi.consts.USER_TOP.val + 1
  else if tag = 2#u64 then fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ first ∧ first + size ≤ fl4_abi.consts.HIGH_VSPACE_TOP.val
  else first + size ≤ 2 ^ s1aIpaWidth n

/-- PageTable caps sign-extend bit 47 on decode. Stage 2 consumes the IPA bits only. -/
def s1aCapAddress (tag n va : U64) : Nat :=
  if tag = 1#u64 then va.val % 2 ^ s1aIpaWidth n else va.val

/-- Exact active paths to translation tables. The HighVSpace walk starts at
the header's private L1 table. Kernel TTBR1 entries 0–510 are outside this walk. -/
inductive S1aPath (st : machine.Store S) [L : LawfulStore st] (Pp : Set U64) (n : U64) (s : S) :
    U64 → U64 → Nat → Nat → U64 → Prop
  | native {asid raw : U64} : ActiveAsidRoot st Pp s asid raw → raw &&& 3#u64 = 0#u64 →
      S1aPath st Pp n s 0#u64 asid 39 0 raw
  | high {asid raw : U64} : ActiveAsidRoot st Pp s asid raw → raw &&& 3#u64 = 2#u64 →
      (L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) &&& 3#u64) = 3#u64 →
      S1aPath st Pp n s 2#u64 asid 30 (2 ^ 64 - 2 ^ 39)
        (wa (L.mem s (wa (raw &&& ~~~3#u64) 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE)
  | stage2 {asid raw : U64} : ActiveAsidRoot st Pp s asid raw → raw &&& 3#u64 = 1#u64 →
      S1aPath st Pp n s 1#u64 asid (s1aTopShift 1#u64 n) 0 (raw &&& ~~~3#u64)
  | child {tag asid t o : U64} {shift vaBase : Nat} :
      S1aPath st Pp n s tag asid shift vaBase t →
      12 < shift → o.val < s1aTableWidth tag n shift → o.val % 8 = 0 →
      s1aUserRange tag n (vaBase + o.val / 8 * 2 ^ shift) (2 ^ shift) →
      (L.mem s (wa t o) &&& 3#u64) = 3#u64 →
      S1aPath st Pp n s tag asid (shift - 9) (vaBase + o.val / 8 * 2 ^ shift)
        (wa (L.mem s (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE)

/-- The page or block target, with the level's low output-address bits removed. -/
def s1aLeafTarget (entry : U64) (shift : Nat) : U64 :=
  wa (entry &&& vspace.ADDR_MASK &&& ~~~(⟨BitVec.ofNat 64 (2 ^ shift - 1)⟩ : U64)) layout.PPTR_BASE

def s1aLeafValid (entry : U64) (shift : Nat) : Prop :=
  (shift = 12 ∧ entry &&& 3#u64 = 3#u64) ∨
    (shift ≠ 12 ∧ entry &&& 3#u64 = 1#u64)

/-- Metadata shared by caps to a table. Roots and ordinary tables have distinct keys.
The saved PageTable address is compared to a path using `s1aCapAddress`. -/
def s1aTableKey : capability.Cap → Option (Nat × U64)
  | .PageTable p .. => some (0, p)
  | .Pml4 p .. => some (1, p)
  | .Ept p .. => some (2, p)
  | .HighVSpace p .. => some (3, p)
  | _ => none

def s1aTableRef : capability.Cap → Option (U64 × U64)
  | .PageTable _ true a v => some (a, v)
  | .Pml4 _ true a | .HighVSpace _ true a => some (a, 0#u64)
  | .Ept _ _ true a v => some (a, v)
  | _ => none

structure S1aPoolCaps (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp : Set U64) (s : S) : Prop where
  present : ∀ i : U64, i.val < 128 → ∀ p, L.mem s (wa (L.ksb s) (AtOff i)) = p → p ≠ 0#u64 →
    p ∈ Pp ∧ p ∈ Pt ∧ H p = some (.other 12) ∧
      ∃ x ∈ OS, ∃ base : U64, capA st s x = .AsidPool p base ∧ base.val = i.val * 512
  cap : ∀ x ∈ OS, ∀ p base, capA st s x = .AsidPool p base →
    ∃ i : U64, i.val < 128 ∧ base.val = i.val * 512 ∧ p ≠ 0#u64 ∧ L.mem s (wa (L.ksb s) (AtOff i)) = p
  index : ∀ i j p : U64, i.val < 128 → j.val < 128 → p ≠ 0#u64 →
    L.mem s (wa (L.ksb s) (AtOff i)) = p → L.mem s (wa (L.ksb s) (AtOff j)) = p → i = j
  noZero : ∀ raw, ¬ ActiveAsidRoot st Pp s 0#u64 raw

structure S1aTableCaps (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop where
  references : ∀ x ∈ OS, ∀ y ∈ OS, ∀ k, s1aTableKey (capA st s x) = some k →
    s1aTableKey (capA st s y) = some k → s1aTableRef (capA st s x) = s1aTableRef (capA st s y)
  unique : ∀ x ∈ OS, ∀ y ∈ OS, ∀ k, s1aTableKey (capA st s x) = some k →
    s1aTableKey (capA st s y) = some k → s1aTableRef (capA st s x) = none → y = x
  nativeEmpty : ∀ x ∈ OS, ∀ p a, capA st s x = .Pml4 p false a →
    ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) = 0#u64
  highEmpty : ∀ x ∈ OS, ∀ p a, capA st s x = .HighVSpace p false a →
    ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa (wa p 4096#u64) o) = 0#u64

structure S1aPathBacking (st : machine.Store S) [L : LawfulStore st]
    (H : Heap) (OS Pp Tb Te : Set U64) (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop where
  tables : ∀ tag asid shift vaBase t, S1aPath st Pp n s tag asid shift vaBase t →
    (if tag = 1#u64 then t ∈ Te ∧ shift = 12 + 9 * Re t ∧ s1aTableWidth tag n shift ≤ 2 ^ bits t
     else t ∈ Tb ∧ shift + 9 * Lv t = 39)
  children : ∀ tag asid shift vaBase t, S1aPath st Pp n s tag asid shift vaBase t →
    shift < s1aTopShift tag n →
    ∃ x ∈ OS, ∃ va, capA st s x = .PageTable t true asid va ∧ s1aCapAddress tag n va = vaBase
  leaves : ∀ tag asid shift vaBase t, S1aPath st Pp n s tag asid shift vaBase t →
    ∀ o : U64, o.val < s1aTableWidth tag n shift → o.val % 8 = 0 →
    s1aUserRange tag n (vaBase + o.val / 8 * 2 ^ shift) (2 ^ shift) →
    s1aLeafValid (L.mem s (wa t o)) shift →
    let p := s1aLeafTarget (L.mem s (wa t o)) shift
    ∃ x ∈ OS, ∃ sz rights dev va, sz.bits = ok (⟨BitVec.ofNat 64 shift⟩ : U64) ∧
      capA st s x = .Frame p sz rights dev true (tag == 1#u64) asid va ∧
      s1aCapAddress tag n va = vaBase + o.val / 8 * 2 ^ shift ∧
      (dev = true ∨ ∃ base z, H base = some (.other z) ∧ base.val ≤ p.val ∧
        p.val + 2 ^ shift ≤ base.val + 2 ^ z)

/-- The aligned words of a root outside its executable walk. -/
def S1aRootZero (st : machine.Store S) [L : LawfulStore st] (s : S) (p : U64)
    (unused : Nat → Prop) : Prop :=
  ∀ o : U64, unused o.val → o.val % 8 = 0 → L.mem s (wa p o) = 0#u64

/-- A HighVSpace header's copied table descriptors enter the kernel subtree. -/
def S1aHighCopies (st : machine.Store S) [L : LawfulStore st] (Kt : Set U64) (s : S) (p : U64) : Prop :=
  ∀ o : U64, o.val < 4088 → o.val % 8 = 0 →
    (L.mem s (wa p o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt

/-- The words beyond the HighVSpace window in its private level-1 granule. -/
def s1aHighUnused (o : Nat) : Prop := o < 4096 ∧ (o < 384 * 8 ∨ 496 * 8 ≤ o)

/-- The root domains hold for live caps including detached mapped roots. -/
structure S1aRootSlots (st : machine.Store S) [L : LawfulStore st] (OS Kt : Set U64)
    (n : U64) (s : S) : Prop where
  native : ∀ x ∈ OS, ∀ p m a, capA st s x = .Pml4 p m a →
    S1aRootZero st s p (fun o => 2048 ≤ o ∧ o < 4096)
  stage2 : ∀ x ∈ OS, ∀ p m a v, capA st s x = .Ept p 0#u64 m a v →
    S1aRootZero st s p (fun o => s1aTableWidth 1#u64 n (s1aTopShift 1#u64 n) ≤ o ∧ o < 8192)
  highCopies : ∀ x ∈ OS, ∀ p m a, capA st s x = .HighVSpace p m a →
    S1aHighCopies st Kt s p
  highPrivate : ∀ x ∈ OS, ∀ p m a, capA st s x = .HighVSpace p m a →
    S1aRootZero st s (wa p 4096#u64) s1aHighUnused

/-- The common R2 witness shares the heap, cap slots and VSpace footprint.
The concrete path domain and all-live HighVSpace headers serve different walks. -/
structure S1aR2 (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop where
  core : S1aR2Core st H OS Pp Tb Hr Te Kt Lv Re bits n s
  place : S1aR2Place Pt (PoolSet st Pp s) Tb Hr Te Lv bits (L.ksb s)
  poolCaps : S1aPoolCaps st H OS Pt Pp s
  capRefs : S1aTableCaps st OS s
  paths : S1aPathBacking st H OS Pp Tb Te Lv Re bits n s
  pageTables : PtCap st Pt OS s
  footprint : PtHG H Pt
  pageObjects : PtObjects st H OS s
  nativeRoots : ∀ x ∈ OS, ∀ p m a, capA st s x = .Pml4 p m a → H p = some (.other 12) ∧ p ∈ Pt
  eptRoots : EptPlaced st H OS Pt s
  highObjects : HvObjects st H OS s
  highHeaders : HiCap511 st OS s
  highLink : ∀ p ∈ Hr,
    wa (L.mem s (wa p 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE = wa p 4096#u64
  highRoots : Hr = HvRt st OS s
  highFootprint : Gran Hr (fun _ => 13) ⊆ Pt
  kernelTables : Kt ⊆ Tb ∧ ∀ t ∈ Kt, H t = some (.other 12)
  kernelClosed : ∀ t ∈ Kt, Lv t < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
    (L.mem s (wa t o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa t o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt
  rootSlots : S1aRootSlots st OS Kt n s

end Fl4ProofsA64.P1.W7.R.ST
