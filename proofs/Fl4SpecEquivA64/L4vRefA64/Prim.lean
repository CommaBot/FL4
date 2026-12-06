/-
Minimal-TCB shallow embedding of Isabelle/HOL + l4v library primitives used by
the mechanically emitted `L4vRefA64.Spec.*` theories (from `aspec-full.jsonl`).

Every combinator mirrors its Isabelle/HOL definition literally:
- `HOL.bool` is `Bool` (using `Classical.propDecidable` for `=`, `∀`, `∃`, `∈`, `<`, `≤`, `∣`).
- `Nondet_Monad` is literally `σ → Set (α × σ) × Bool` (and exception monad uses `Sum ε α`).
- `Reader_Option_Monad` is literally `σ → Option α`.
- `Word.word n` is `BitVec n`; `Numeral_Type.5` is `Fin 5`.
- `THE` / `THE_default` / `Eps` / `undefined` use `Classical.choice`.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Order.CompleteLattice.Basic

namespace L4vRefA64
namespace Prim

open Classical

noncomputable section

/-! ## Core HOL logic & choice -/

abbrev HolNonDet (σ α : Type) := σ → Set (α × σ) × Bool
abbrev HolLookup (σ α : Type) := σ → Option α

def holUndefined {α : Type} [h : Nonempty α] : α := Classical.choice h

def holThe {α : Type} [Nonempty α] (P : α → Bool) : α :=
  if h : ∃! x, P x = true then Classical.choose h else holUndefined

def holTheDefault {α : Type} (d : α) (P : α → Bool) : α :=
  if h : ∃! x, P x = true then Classical.choose h else d

def holEps {α : Type} [Nonempty α] (P : α → Bool) : α :=
  if h : ∃ x, P x = true then Classical.choose h else holUndefined

def holEq {α : Type} (a b : α) : Bool := decide (a = b)
def holNotEq {α : Type} (a b : α) : Bool := decide (a ≠ b)
def holAll {α : Type} (P : α → Bool) : Bool := decide (∀ x, P x = true)
def holEx {α : Type} (P : α → Bool) : Bool := decide (∃ x, P x = true)
def holEx1 {α : Type} (P : α → Bool) : Bool := decide (∃! x, P x = true)
def holConj (a b : Bool) : Bool := a && b
def holDisj (a b : Bool) : Bool := a || b
def holNot (a : Bool) : Bool := !a
def holImp (a b : Bool) : Bool := (!a) || b
def holIf {α : Type} (c : Bool) (t e : α) : α := if c = true then t else e
def holLet {α β : Type} (x : α) (f : α → β) : β := f x

/-! ## Inductive / Wellfounded (`lfp`, `accp`) -/

/-- Complete-lattice `lfp` on Bool-valued predicates (`α → Bool`, `α → β → Bool`, etc.). -/
class HolCompleteLattice (α : Type) where
  holLe : α → α → Prop
  holInfSet : Set α → α
  holLfp : (α → α) → α
  holBot : α
  holTop : α
  holInf : α → α → α
  holSup : α → α → α

instance : HolCompleteLattice Bool where
  holLe x y := x = true → y = true
  holInfSet S := decide (∀ x ∈ S, x = true)
  holLfp F := decide (∀ x : Bool, (F x = true → x = true) → x = true)
  holBot := false
  holTop := true
  holInf := (· && ·)
  holSup := (· || ·)

instance {α : Type} : HolCompleteLattice (Set α) where
  holLe S T := S ⊆ T
  holInfSet := sInf
  holLfp F := sInf {S : Set α | F S ⊆ S}
  holBot := ∅
  holTop := Set.univ
  holInf := (· ∩ ·)
  holSup := (· ∪ ·)

instance {α β : Type} [HolCompleteLattice β] : HolCompleteLattice (α → β) where
  holLe f g := ∀ a, HolCompleteLattice.holLe (f a) (g a)
  holInfSet S := fun a => HolCompleteLattice.holInfSet {b | ∃ f ∈ S, f a = b}
  holLfp F := fun a =>
    HolCompleteLattice.holInfSet {b | ∃ f : α → β, (∀ x, HolCompleteLattice.holLe (F f x) (f x)) ∧ f a = b}
  holBot := fun _ => HolCompleteLattice.holBot
  holTop := fun _ => HolCompleteLattice.holTop
  holInf f g := fun a => HolCompleteLattice.holInf (f a) (g a)
  holSup f g := fun a => HolCompleteLattice.holSup (f a) (g a)

/-- Exact Tarski `lfp` for unary Bool-valued predicates `α → Bool`. -/
def holLfp1 {α : Type} (F : (α → Bool) → α → Bool) : α → Bool :=
  fun x => decide (∀ P : α → Bool, (∀ a, F P a = true → P a = true) → P x = true)

/-- Exact Tarski `lfp` for binary Bool-valued relations `α → β → Bool` (used by `*_graph`, `*_rel`). -/
def holLfp2 {α β : Type} (F : (α → β → Bool) → α → β → Bool) : α → β → Bool :=
  fun x y => decide (∀ P : α → β → Bool, (∀ a b, F P a b = true → P a b = true) → P x y = true)

/-- Isabelle `Wellfounded.accp r x`: accessible part of relation `r : α → α → Bool`. -/
def holAccp {α : Type} (r : α → α → Bool) (x : α) : Bool :=
  decide (Acc (fun a b => r a b = true) x)

/-! ## Functions, Products, Options, Sums -/

def holId {α : Type} (x : α) : α := x
def holComp {α β γ : Type} (f : β → γ) (g : α → β) (x : α) : γ := f (g x)
def holFunUpd {α β : Type} (f : α → β) (a : α) (b : β) : α → β := Function.update f a b
def holMapFun {α β γ δ : Type} (f : β → α) (g : γ → δ) (h : α → γ) (x : β) : δ := g (h (f x))
def holK {α β : Type} (x : α) (_ : β) : α := x
def holFunApp {α β : Type} (f : α → β) (x : α) : β := f x
def holSwp {α β γ : Type} (f : α → β → γ) (y : β) (x : α) : γ := f x y

def holCaseProd {α β γ : Type} (f : α → β → γ) (p : α × β) : γ := f p.1 p.2
def holCaseBool {α : Type} (t f : α) (b : Bool) : α := if b = true then t else f

def holCaseOption {α β : Type} (n : β) (s : α → β) : Option α → β
  | none => n
  | some a => s a

def holTheOpt {α : Type} [Nonempty α] : Option α → α
  | some a => a
  | none => holUndefined

def holMapOption {α β : Type} (f : α → β) : Option α → Option β
  | none => none
  | some a => some (f a)

def holSetOption {α : Type} : Option α → Set α
  | none => ∅
  | some a => {a}

def holCaseSum {α β γ : Type} (fl : α → γ) (fr : β → γ) : Sum α β → γ
  | .inl a => fl a
  | .inr b => fr b

def holIsl {α β : Type} : Sum α β → Bool
  | .inl _ => true
  | .inr _ => false

def holProjl {α β : Type} [Nonempty α] : Sum α β → α
  | .inl a => a
  | .inr _ => holUndefined

def holProjr {α β : Type} [Nonempty β] : Sum α β → β
  | .inr b => b
  | .inl _ => holUndefined

/-! ## Sets, Maps, Relations -/

def holCollect {α : Type} (P : α → Bool) : Set α := {x | P x = true}
def holMember {α : Type} (x : α) (S : Set α) : Bool := decide (x ∈ S)
def holInsert {α : Type} (x : α) (S : Set α) : Set α := Set.insert x S
def holImage {α β : Type} (f : α → β) (S : Set α) : Set β := f '' S
def holDom {α β : Type} (m : α → Option β) : Set α := {a | m a ≠ none}
def holRan {α β : Type} (m : α → Option β) : Set β := {b | ∃ a, m a = some b}
def holTrancl {α : Type} (r : Set (α × α)) : Set (α × α) :=
  {p | Relation.TransGen (fun x y => (x, y) ∈ r) p.1 p.2}
def holRtrancl {α : Type} (r : Set (α × α)) : Set (α × α) :=
  {p | Relation.ReflTransGen (fun x y => (x, y) ∈ r) p.1 p.2}

/-! ## Polymorphic Numerals, Arithmetic, Orders, BitVecs -/

class HolNumeral (α : Type) where
  ofNatVal : Nat → α

instance : HolNumeral Nat where ofNatVal n := n
instance : HolNumeral Int where ofNatVal n := Int.ofNat n
instance {w : Nat} : HolNumeral (BitVec w) where ofNatVal n := BitVec.ofNat w n
instance {n : Nat} [NeZero n] : HolNumeral (Fin n) where ofNatVal k := Fin.ofNat n k

class HolZero (α : Type) where
  zeroVal : α

instance : HolZero Nat where zeroVal := 0
instance : HolZero Int where zeroVal := 0
instance {w : Nat} : HolZero (BitVec w) where zeroVal := 0
instance {n : Nat} [NeZero n] : HolZero (Fin n) where zeroVal := 0

class HolOne (α : Type) where
  oneVal : α

instance : HolOne Nat where oneVal := 1
instance : HolOne Int where oneVal := 1
instance {w : Nat} : HolOne (BitVec w) where oneVal := 1
instance {n : Nat} [NeZero n] : HolOne (Fin n) where oneVal := Fin.ofNat n 1

class HolAdd (α : Type) where addVal : α → α → α
instance : HolAdd Nat where addVal := Nat.add
instance : HolAdd Int where addVal := Int.add
instance {w : Nat} : HolAdd (BitVec w) where addVal := BitVec.add
instance {n : Nat} : HolAdd (Fin n) where addVal := Fin.add

class HolSub (α : Type) where subVal : α → α → α
instance : HolSub Nat where subVal := Nat.sub
instance : HolSub Int where subVal := Int.sub
instance {w : Nat} : HolSub (BitVec w) where subVal := BitVec.sub
instance {n : Nat} : HolSub (Fin n) where subVal := Fin.sub
instance {α : Type} : HolSub (Set α) where subVal := (· \ ·)

class HolMul (α : Type) where mulVal : α → α → α
instance : HolMul Nat where mulVal := Nat.mul
instance : HolMul Int where mulVal := Int.mul
instance {w : Nat} : HolMul (BitVec w) where mulVal := BitVec.mul
instance {n : Nat} : HolMul (Fin n) where mulVal := Fin.mul

class HolDiv (α : Type) where divVal : α → α → α
instance : HolDiv Nat where divVal := Nat.div
instance : HolDiv Int where divVal := Int.ediv
instance {w : Nat} : HolDiv (BitVec w) where divVal := BitVec.udiv

class HolNeg (α : Type) where negVal : α → α
instance : HolNeg Int where negVal := Int.neg
instance {w : Nat} : HolNeg (BitVec w) where negVal := BitVec.neg
instance {n : Nat} : HolNeg (Fin n) where negVal a := -a
instance {α : Type} : HolNeg (Set α) where negVal S := Sᶜ

class HolPow (α : Type) where powVal : α → Nat → α
instance : HolPow Nat where powVal := Nat.pow
instance : HolPow Int where powVal a n := a ^ n
instance {w : Nat} : HolPow (BitVec w) where powVal a n := BitVec.ofNat w (a.toNat ^ n)

class HolOrd (α : Type) where
  ltVal : α → α → Prop
  leVal : α → α → Prop

instance : HolOrd Nat where ltVal := (· < ·); leVal := (· ≤ ·)
instance : HolOrd Int where ltVal := (· < ·); leVal := (· ≤ ·)
instance {w : Nat} : HolOrd (BitVec w) where ltVal := (· < ·); leVal := (· ≤ ·)
instance {n : Nat} : HolOrd (Fin n) where ltVal := (· < ·); leVal := (· ≤ ·)
instance {α : Type} : HolOrd (Set α) where ltVal := (· ⊂ ·); leVal := (· ⊆ ·)
/-- Isabelle `List.prefixeq` (`xs ≤ ys` on lists is prefix order, used in `resolve_address_bits'`). -/
instance {α : Type} : HolOrd (List α) where
  ltVal xs ys := xs <+: ys ∧ xs ≠ ys
  leVal xs ys := xs <+: ys

def holLt {α : Type} [HolOrd α] (a b : α) : Bool := decide (HolOrd.ltVal a b)
def holLe {α : Type} [HolOrd α] (a b : α) : Bool := decide (HolOrd.leVal a b)
def holMin {α : Type} [HolOrd α] (a b : α) : α := if HolOrd.leVal a b then a else b

def holAtLeastAtMost {α : Type} [HolOrd α] (a b : α) : Set α :=
  {x | HolOrd.leVal a x ∧ HolOrd.leVal x b}

def holAtLeastLessThan {α : Type} [HolOrd α] (a b : α) : Set α :=
  {x | HolOrd.leVal a x ∧ HolOrd.ltVal x b}

def holMax {α : Type} [HolOrd α] [Nonempty α] (S : Set α) : α :=
  holThe fun m => decide (m ∈ S ∧ ∀ x ∈ S, HolOrd.leVal x m)

def holLeast (P : Nat → Bool) : Nat :=
  if h : ∃ n, P n = true then Nat.find h else holUndefined

class HolDvd (α : Type) where
  dvdVal : α → α → Bool

instance : HolDvd Nat where dvdVal a b := decide (a ∣ b)
instance : HolDvd Int where dvdVal a b := decide (a ∣ b)

def holDvd {α : Type} [HolDvd α] (a b : α) : Bool := HolDvd.dvdVal a b

def holOfNat {α : Type} [HolNumeral α] (n : Nat) : α := HolNumeral.ofNatVal n
def holOfInt {w : Nat} (i : Int) : BitVec w := BitVec.ofInt w i
def holIntToNat (i : Int) : Nat := i.toNat

/-! ## Bit operations on `BitVec` (and `Nat` where used) -/

def holWordAnd {w : Nat} (a b : BitVec w) : BitVec w := a &&& b
def holWordOr {w : Nat} (a b : BitVec w) : BitVec w := a ||| b
def holWordNot {w : Nat} (a : BitVec w) : BitVec w := ~~~a
def holWordShiftl {w : Nat} (a : BitVec w) (n : Nat) : BitVec w := a <<< n
def holWordShiftr {w : Nat} (a : BitVec w) (n : Nat) : BitVec w := a >>> n
def holWordMask {w : Nat} (n : Nat) : BitVec w := (1 <<< n) - 1
def holWordBit {w : Nat} (a : BitVec w) (n : Nat) : Bool := a.getLsbD n
class HolTakeBit (α : Type) where
  takeBitVal : Nat → α → α

instance : HolTakeBit Nat where takeBitVal n a := a % (2 ^ n)
instance : HolTakeBit Int where takeBitVal n a := a % ((2 : Int) ^ n)
instance {w : Nat} : HolTakeBit (BitVec w) where takeBitVal n a := a &&& holWordMask n

def holWordTakeBit {α : Type} [HolTakeBit α] (n : Nat) (a : α) : α := HolTakeBit.takeBitVal n a
def holHaskellBit {w : Nat} (n : Nat) : BitVec w := (1 : BitVec w) <<< n
def holUnsigned {w : Nat} (a : BitVec w) : Nat := a.toNat
def holUcast {v w : Nat} (a : BitVec v) : BitVec w := a.setWidth w
def holMaxWord {w : Nat} : BitVec w := BitVec.allOnes w
def holToBl {w : Nat} (a : BitVec w) : List Bool := (List.range w).reverse.map a.getLsbD
def holOfBl {w : Nat} (bs : List Bool) : BitVec w :=
  bs.foldl (fun acc b => (acc <<< 1) ||| (if b then 1 else 0)) 0
def holWordRcat {m n : Nat} (ws : List (BitVec m)) : BitVec n :=
  ws.foldl (fun acc b => (acc <<< m) ||| b.setWidth n) 0
def holWordRsplit {n m : Nat} (w : BitVec n) : List (BitVec m) :=
  (List.range ((n + m - 1) / m)).reverse.map fun k => (w >>> (k * m)).setWidth m

/-- Isabelle `Word.rep`: unsigned integer representation `word → Int` (`uint`). -/
def holWordRep {w : Nat} (a : BitVec w) : Int := Int.ofNat a.toNat

/-! ## Lists -/

def holCaseList {α β : Type} (n : β) (c : α → List α → β) : List α → β
  | [] => n
  | x :: xs => c x xs

def holHd {α : Type} [Nonempty α] : List α → α
  | x :: _ => x
  | [] => holUndefined

def holTl {α : Type} : List α → List α
  | _ :: xs => xs
  | [] => []

def holLast {α : Type} [Nonempty α] (xs : List α) : α :=
  holTheOpt xs.getLast?

def holButlast {α : Type} (xs : List α) : List α := xs.dropLast

def holNth {α : Type} [Nonempty α] (xs : List α) (i : Nat) : α :=
  holTheOpt xs[i]?

def holListSet {α : Type} (xs : List α) : Set α := {x | x ∈ xs}
def holListMap {α β : Type} (f : α → β) (xs : List α) : List β := xs.map f
def holListAppend {α : Type} (xs ys : List α) : List α := xs ++ ys
def holListTake {α : Type} (n : Nat) (xs : List α) : List α := xs.take n
def holListDrop {α : Type} (n : Nat) (xs : List α) : List α := xs.drop n
def holListFilter {α : Type} (P : α → Bool) (xs : List α) : List α := xs.filter P
def holListTakeWhile {α : Type} (P : α → Bool) (xs : List α) : List α := xs.takeWhile P
def holListDropWhile {α : Type} (P : α → Bool) (xs : List α) : List α := xs.dropWhile P
def holListFind {α : Type} (P : α → Bool) (xs : List α) : Option α := xs.find? P
def holListReplicate {α : Type} (n : Nat) (x : α) : List α := List.replicate n x
def holListRev {α : Type} (xs : List α) : List α := xs.reverse
def holListZip {α β : Type} (xs : List α) (ys : List β) : List (α × β) := xs.zip ys
def holListRemoveAll {α : Type} (x : α) (xs : List α) : List α := xs.filter (fun y => decide (y ≠ x))
def holListUpdate {α : Type} (xs : List α) (i : Nat) (v : α) : List α := xs.set i v
def holListFold {α β : Type} (f : α → β → β) (xs : List α) (acc : β) : β := xs.foldl (fun b a => f a b) acc
def holListFoldr {α β : Type} (f : α → β → β) (xs : List α) (acc : β) : β := xs.foldr f acc
def holListUpt (i j : Nat) : List Nat := List.range' i (j - i)
def holListUpto (i j : Int) : List Int := (List.range (j - i + 1).toNat).map fun k : Nat => i + (k : Int)
def holListDistinct {α : Type} : List α → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && holListDistinct xs
def holSumList {α : Type} [HolZero α] [HolAdd α] (xs : List α) : α :=
  xs.foldr HolAdd.addVal HolZero.zeroVal
class HolSize (α : Type) where
  sizeVal : α → Nat

instance {α : Type} : HolSize (List α) where sizeVal := List.length
instance {n : Nat} : HolSize (Fin n) where sizeVal := Fin.val
instance {w : Nat} : HolSize (BitVec w) where sizeVal _ := w
instance : HolSize Nat where sizeVal := id

def holSize {α : Type} [HolSize α] (x : α) : Nat := HolSize.sizeVal x

/-! ## Enumeration (`enum`, `fromEnum`, `toEnum`, `upto_enum`, `upto_enum_step`, `assocs`, `the_index`) -/

class HolEnum (α : Type) where
  enumList : List α

instance {w : Nat} : HolEnum (BitVec w) where
  enumList := (List.range (2 ^ w)).map (BitVec.ofNat w)

instance {n : Nat} [NeZero n] : HolEnum (Fin n) where
  enumList := (List.range n).map (Fin.ofNat n)

def holTheIndex {α : Type} : List α → α → Nat
  | [], _ => holUndefined
  | x :: xs, y => if x = y then 0 else holTheIndex xs y + 1

def holFromEnum {α : Type} [HolEnum α] (x : α) : Nat := holTheIndex (HolEnum.enumList (α := α)) x
def holToEnum {α : Type} [HolEnum α] [Nonempty α] (n : Nat) : α := holNth (HolEnum.enumList (α := α)) n
def holMinBound {α : Type} [HolEnum α] [Nonempty α] : α := holHd (HolEnum.enumList (α := α))
def holMaxBound {α : Type} [HolEnum α] [Nonempty α] : α := holLast (HolEnum.enumList (α := α))

def holUptoEnum {α : Type} [HolEnum α] [Nonempty α] (a b : α) : List α :=
  (holListUpt (holFromEnum a) (holFromEnum b + 1)).map holToEnum

def holUptoEnumStep {w : Nat} (a b c : BitVec w) : List (BitVec w) :=
  if c < a then [] else (holUptoEnum (0 : BitVec w) ((c - a) / (b - a))).map fun x => a + x * (b - a)

def holAssocs {α β : Type} [HolEnum α] (f : α → β) : List (α × β) :=
  (HolEnum.enumList (α := α)).map fun x => (x, f x)

/-! ## Nondet_Monad (38 ops) + Nondet_Empty_Fail + Reader_Option_Monad (9 ops) -/

def holReturn {σ α : Type} (a : α) : HolNonDet σ α := fun s => ({(a, s)}, false)

def holBind {σ α β : Type} (m : HolNonDet σ α) (f : α → HolNonDet σ β) : HolNonDet σ β := fun s =>
  ({r | ∃ x ∈ (m s).1, r ∈ (f x.1 x.2).1},
   decide ((m s).2 = true ∨ ∃ x ∈ (m s).1, (f x.1 x.2).2 = true))

def holKBind {α β : Type} (x : α) (_ : β) : α := x

def holGet {σ : Type} : HolNonDet σ σ := fun s => ({(s, s)}, false)
def holPut {σ : Type} (s : σ) : HolNonDet σ Unit := fun _ => ({((), s)}, false)
def holGets {σ α : Type} (f : σ → α) : HolNonDet σ α := fun s => ({(f s, s)}, false)
def holModify {σ : Type} (f : σ → σ) : HolNonDet σ Unit := fun s => ({((), f s)}, false)
def holSelect {σ α : Type} (A : Set α) : HolNonDet σ α := fun s => ({x | x.1 ∈ A ∧ x.2 = s}, false)
def holSelectF {σ α : Type} (S : Set α × Bool) : HolNonDet σ α := fun s => ({x | x.1 ∈ S.1 ∧ x.2 = s}, S.2)
def holMkEf {α : Type} (S : Set α × Bool) : Set α × Bool := (S.1, decide (S.1 = ∅ ∨ S.2 = true))
def holFail {σ α : Type} : HolNonDet σ α := fun _ => (∅, true)
def holAssert {σ : Type} (b : Bool) : HolNonDet σ Unit := fun s => ({x | b = true ∧ x = ((), s)}, !b)
def holStateAssert {σ : Type} (P : σ → Bool) : HolNonDet σ Unit := fun s => holAssert (P s) s
def holAssertOpt {σ α : Type} : Option α → HolNonDet σ α
  | some a => holReturn a
  | none => holFail
def holGetsThe {σ α : Type} (f : σ → Option α) : HolNonDet σ α := fun s => holAssertOpt (f s) s
def holGetsMap {σ γ α : Type} (f : σ → γ → Option α) (p : γ) : HolNonDet σ α :=
  holBind (holGets f) fun m => holAssertOpt (m p)
def holWhen {σ : Type} (b : Bool) (m : HolNonDet σ Unit) : HolNonDet σ Unit :=
  if b = true then m else holReturn ()
def holUnless {σ : Type} (b : Bool) (m : HolNonDet σ Unit) : HolNonDet σ Unit :=
  if b = true then holReturn () else m
def holLiftM {σ α β : Type} (f : α → β) (m : HolNonDet σ α) : HolNonDet σ β :=
  holBind m fun x => holReturn (f x)
def holMaybeM {σ α : Type} (f : α → HolNonDet σ Unit) : Option α → HolNonDet σ Unit
  | some x => f x
  | none => holReturn ()
def holMapM {σ α β : Type} (f : α → HolNonDet σ β) : List α → HolNonDet σ (List β)
  | [] => holReturn []
  | a :: as => holBind (f a) fun b => holBind (holMapM f as) fun bs => holReturn (b :: bs)
def holMapMx {σ α β : Type} (f : α → HolNonDet σ β) : List α → HolNonDet σ Unit
  | [] => holReturn ()
  | a :: as => holBind (f a) fun _ => holMapMx f as
def holZipWithM {σ α β γ : Type} (f : α → β → HolNonDet σ γ) : List α → List β → HolNonDet σ (List γ)
  | a :: as, b :: bs => holBind (f a b) fun c => holBind (holZipWithM f as bs) fun cs => holReturn (c :: cs)
  | _, _ => holReturn []
def holZipWithMx {σ α β γ : Type} (f : α → β → HolNonDet σ γ) : List α → List β → HolNonDet σ Unit
  | a :: as, b :: bs => holBind (f a b) fun _ => holZipWithMx f as bs
  | _, _ => holReturn ()

inductive HolWhileResults {σ α : Type} (C : α → σ → Bool) (B : α → HolNonDet σ α) : α → σ → α × σ → Prop
  | done {r s} : C r s = false → HolWhileResults C B r s (r, s)
  | step {r s r' s' x} : C r s = true → (r', s') ∈ (B r s).1 → HolWhileResults C B r' s' x → HolWhileResults C B r s x

inductive HolWhileReach {σ α : Type} (C : α → σ → Bool) (B : α → HolNonDet σ α) (r₀ : α) (s₀ : σ) : α → σ → Prop
  | start : HolWhileReach C B r₀ s₀ r₀ s₀
  | step {r s r' s'} : HolWhileReach C B r₀ s₀ r s → C r s = true → (r', s') ∈ (B r s).1 → HolWhileReach C B r₀ s₀ r' s'

def holWhileLoop {σ α : Type} (C : α → σ → Bool) (B : α → HolNonDet σ α) (r : α) : HolNonDet σ α := fun s =>
  ({x | HolWhileResults C B r s x},
   decide ((∃ r' s', HolWhileReach C B r s r' s' ∧ C r' s' = true ∧ (B r' s').2 = true) ∨
           (∃ f : Nat → α × σ, f 0 = (r, s) ∧ ∀ n, C (f n).1 (f n).2 = true ∧ f (n + 1) ∈ (B (f n).1 (f n).2).1)))

/-! ### Exception monad (`HolNonDet σ (Sum ε α)`) -/

def holReturnOk {σ ε α : Type} (a : α) : HolNonDet σ (Sum ε α) := holReturn (.inr a)
def holThrowError {σ ε α : Type} (e : ε) : HolNonDet σ (Sum ε α) := holReturn (.inl e)
def holLiftE {σ ε α : Type} (m : HolNonDet σ α) : HolNonDet σ (Sum ε α) := holLiftM Sum.inr m
def holBindE {σ ε α β : Type} (m : HolNonDet σ (Sum ε α)) (f : α → HolNonDet σ (Sum ε β)) : HolNonDet σ (Sum ε β) :=
  holBind m fun
    | .inl e => holThrowError e
    | .inr a => f a
def holWhenE {σ ε : Type} (b : Bool) (m : HolNonDet σ (Sum ε Unit)) : HolNonDet σ (Sum ε Unit) :=
  if b = true then m else holReturnOk ()
def holUnlessE {σ ε : Type} (b : Bool) (m : HolNonDet σ (Sum ε Unit)) : HolNonDet σ (Sum ε Unit) :=
  if b = true then holReturnOk () else m
def holAssertE {σ ε : Type} (b : Bool) : HolNonDet σ (Sum ε Unit) := holLiftE (holAssert b)
def holThrowOpt {σ ε α : Type} (e : ε) : Option α → HolNonDet σ (Sum ε α)
  | some a => holReturnOk a
  | none => holThrowError e
def holCatch {σ ε α : Type} (m : HolNonDet σ (Sum ε α)) (h : ε → HolNonDet σ α) : HolNonDet σ α :=
  holBind m fun
    | .inl e => h e
    | .inr a => holReturn a
def holHandleE' {σ ε ε' α : Type} (m : HolNonDet σ (Sum ε α)) (h : ε → HolNonDet σ (Sum ε' α)) : HolNonDet σ (Sum ε' α) :=
  holBind m fun
    | .inl e => h e
    | .inr a => holReturnOk a
def holHandleE {σ ε α : Type} (m : HolNonDet σ (Sum ε α)) (h : ε → HolNonDet σ (Sum ε α)) : HolNonDet σ (Sum ε α) :=
  holHandleE' m h
def holLiftME {σ ε α β : Type} (f : α → β) (m : HolNonDet σ (Sum ε α)) : HolNonDet σ (Sum ε β) :=
  holBindE m fun x => holReturnOk (f x)
def holMapME {σ ε α β : Type} (f : α → HolNonDet σ (Sum ε β)) : List α → HolNonDet σ (Sum ε (List β))
  | [] => holReturnOk []
  | a :: as => holBindE (f a) fun b => holBindE (holMapME f as) fun bs => holReturnOk (b :: bs)
def holMapMEx {σ ε α β : Type} (f : α → HolNonDet σ (Sum ε β)) : List α → HolNonDet σ (Sum ε Unit)
  | [] => holReturnOk ()
  | a :: as => holBindE (f a) fun _ => holMapMEx f as

/-! ### Reader_Option_Monad (`σ → Option α`) -/

def holOReturn {σ α : Type} (a : α) : HolLookup σ α := fun _ => some a
def holOFail {σ α : Type} : HolLookup σ α := fun _ => none
def holOBind {σ α β : Type} (f : HolLookup σ α) (g : α → HolLookup σ β) : HolLookup σ β :=
  fun s => match f s with | none => none | some a => g a s
def holOAssert {σ : Type} (b : Bool) : HolLookup σ Unit := if b = true then holOReturn () else holOFail
def holOAssertOpt {σ α : Type} : Option α → HolLookup σ α
  | none => holOFail
  | some a => holOReturn a
def holOLiftM {σ α β : Type} (f : α → β) (m : HolLookup σ α) : HolLookup σ β :=
  holOBind m fun a => holOReturn (f a)
def holAsks {σ α : Type} (f : σ → α) : HolLookup σ α := fun s => some (f s)
def holOptMap {σ α β : Type} (f : σ → Option α) (g : α → Option β) : σ → Option β :=
  fun s => match f s with | none => none | some x => g x
def holOptMapSome {σ α β : Type} (f : σ → Option α) (g : α → β) : σ → Option β :=
  fun s => (f s).map g
def holOptPred {α β : Type} (P : α → Bool) (proj : β → Option α) : β → Bool :=
  fun x => match proj x with | none => false | some y => P y

/-! ### Isabelle `itself` dummy carrier -/
inductive HolItself (α : Type) where
  | type : HolItself α
deriving Inhabited

end
end Prim
end L4vRefA64
