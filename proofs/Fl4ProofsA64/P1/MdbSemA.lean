/-
P1 (aarch64, A64-P1-MDB wave 1): **the meaning of FL4's MDB tests as pure functions of the slot contents**
(x86 counterpart: `Fl4Proofs.P3.MdbSem`; l4v source: `CSpace_AI.thy` `cdt_parent_defs`, `same_region_as`,
`is_cap_revocable`).

* `revA` / `fbA`: the `MDB_REVOCABLE` and `MDB_FIRST_BADGED` bits of a slot's `NEXT` word (`slot_rev_eqA`,
  `slot_fb_eqA`).
* `shapeA`: resets every cap field ignored by `objects.same_region_as` (incl. AArch64 `HighVSpace`);
  `sraA_shape`, `sraA_congr`.
* `sraA_ut_of_ua`: explicitly verifies against extracted `objects.same_region_as` that
  `same_region_as (Untyped ..) d` agrees with `same_region_as (Untyped ..) c` whenever `UA d c` holds
  (needed for `MdbInvA.set_zombie`).
* `badgeA`, `isBadgedA`, `isZbA`, `revFA` (`objects.is_cap_revocable`).
* `isPFA` / `isPMA`: pure form of `cdt.is_mdb_parent_of` (`is_mdb_parent_of_eqA`).
* `srMA` / `srFA`: same-region and chunk relation (allowing non-revocable `Frame` caps, for `DeriveSubframe`).

No named premise. New P1 module; zero edits to existing files.
-/
import Fl4ProofsA64.P1.MdbTreeA
import Fl4Proofs.P3.MdbChunk
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Classical

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

noncomputable section

/-! ## MDB flag bits -/

/-- `MDB_REVOCABLE` bit of slot `x`. -/
def revA (st : machine.Store S) [L : LawfulStore st] (s : S) (x : U64) : Bool :=
  (L.mem s (wa x 24#u64) &&& 281474976710656#u64) != 0#u64

/-- `MDB_FIRST_BADGED` bit of slot `x`. -/
def fbA (st : machine.Store S) [L : LawfulStore st] (s : S) (x : U64) : Bool :=
  (L.mem s (wa x 24#u64) &&& 562949953421312#u64) != 0#u64

theorem mdb_rev_eq : obj.MDB_REVOCABLE = ok 281474976710656#u64 := by
  have h := P0.Consts.obj.MDB_REVOCABLE.spec
  revert h; cases obj.MDB_REVOCABLE <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

theorem mdb_fb_eq : obj.MDB_FIRST_BADGED = ok 562949953421312#u64 := by
  have h := P0.Consts.obj.MDB_FIRST_BADGED.spec
  revert h; cases obj.MDB_FIRST_BADGED <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

theorem slot_rev_eqA (s : S) (x : U64) : obj.Slot.revocable st x s = ok (revA st s x) := by
  unfold obj.Slot.revocable obj.Slot.next_word revA
  simp only [cte_next, L.read_eq, mdb_rev_eq, lift, bind_ok]

theorem slot_fb_eqA (s : S) (x : U64) : obj.Slot.first_badged st x s = ok (fbA st s x) := by
  unfold obj.Slot.first_badged obj.Slot.next_word fbA
  simp only [cte_next, L.read_eq, mdb_fb_eq, lift, bind_ok]

theorem revA_congr {s s' : S} {x x' : U64} (h : L.mem s' (wa x' 24#u64) = L.mem s (wa x 24#u64)) :
    revA st s' x' = revA st s x := by
  unfold revA; rw [h]

theorem fbA_congr {s s' : S} {x x' : U64} (h : L.mem s' (wa x' 24#u64) = L.mem s (wa x 24#u64)) :
    fbA st s' x' = fbA st s x := by
  unfold fbA; rw [h]

theorem revA_of_eq {s : S} {x : U64} {b : Bool} (h : obj.Slot.revocable st x s = ok b) :
    revA st s x = b := by
  rw [slot_rev_eqA] at h; exact okinj h

theorem fbA_of_eq {s : S} {x : U64} {b : Bool} (h : obj.Slot.first_badged st x s = ok b) :
    fbA st s x = b := by
  rw [slot_fb_eqA] at h; exact okinj h

/-! ## Cap shapes and `same_region_as` -/

/-- A cap with the fields `same_region_as` ignores reset (x86 `shape`, plus AArch64 `HighVSpace`). -/
def shapeA : capability.Cap → capability.Cap
  | .Untyped p sb _ _ => .Untyped p sb 0#u64 false
  | .Endpoint p _ _ _ _ _ => .Endpoint p 0#u64 false false false false
  | .Notification p _ _ _ => .Notification p 0#u64 false false
  | .Reply p _ => .Reply p false
  | .CNode p r _ _ => .CNode p r 0#u64 0#u64
  | .SchedControl _ => .SchedControl 0#u64
  | .Frame p sz _ _ _ _ _ _ => .Frame p sz 0#u64 false false false 0#u64 0#u64
  | .PageTable p _ _ _ => .PageTable p false 0#u64 0#u64
  | .PageDirectory p _ _ _ => .PageDirectory p false 0#u64 0#u64
  | .Pdpt p _ _ _ => .Pdpt p false 0#u64 0#u64
  | .Pml4 p _ _ => .Pml4 p false 0#u64
  | .Ept p level _ _ _ => .Ept p level false 0#u64 0#u64
  | .IoPort f l _ => .IoPort f l 0#u64
  | .AsidPool p _ => .AsidPool p 0#u64
  | .HighVSpace p _ _ => .HighVSpace p false 0#u64
  | c => c

theorem sr_shapeA (a b : capability.Cap) :
    objects.same_region_as a b = objects.same_region_as (shapeA a) (shapeA b) := by
  cases a <;> cases b <;> rfl

theorem sraA_shape (a b : capability.Cap) : sraA a b = sraA (shapeA a) (shapeA b) := by
  have h1 := sraA_eq a b
  rw [sr_shapeA, sraA_eq] at h1
  exact (okinj h1).symm

theorem sraA_of_eq {a b : capability.Cap} {v : Bool} (h : objects.same_region_as a b = ok v) :
    sraA a b = v := by
  rw [sraA_eq] at h; exact okinj h

theorem sraA_congr {a a' b b' : capability.Cap} (ha : shapeA a = shapeA a') (hb : shapeA b = shapeA b') :
    sraA a b = sraA a' b' := by
  rw [sraA_shape, ha, hb, ← sraA_shape]

/-- Explicit check (Architect note 1): `same_region_as (Untyped ..) d` agrees with `UA d c`. -/
theorem sraA_ut_of_ua (p b i : U64) (dev : Bool) {d c : capability.Cap} (h : UA d c) :
    sraA (.Untyped p b i dev) d = sraA (.Untyped p b i dev) c :=
  sra_ut_congr p b i i dev dev h.phys h.ptr h.size

theorem sraA_zombie_left (p t n : U64) (b : capability.Cap) : sraA (.Zombie p t n) b = false := by
  apply sraA_of_eq; cases b <;> rfl

theorem sraA_null_left (b : capability.Cap) : sraA .Null b = false := by
  apply sraA_of_eq; cases b <;> rfl

theorem sraA_ep (p b : U64) (w r g gr : Bool) (x : capability.Cap) :
    sraA (.Endpoint p b w r g gr) x = (match x with | .Endpoint q .. => decide (q = p) | _ => false) := by
  apply sraA_of_eq
  cases x <;> simp [objects.same_region_as]
  split <;> simp_all

theorem sraA_ntfn (p b : U64) (w r : Bool) (x : capability.Cap) :
    sraA (.Notification p b w r) x = (match x with | .Notification q .. => decide (q = p) | _ => false) := by
  apply sraA_of_eq
  cases x <;> simp [objects.same_region_as]
  split <;> simp_all

theorem sraA_irqH_left (i : U64) (b : capability.Cap) : sraA (.IrqHandler i) b = decide (b = .IrqHandler i) := by
  apply sraA_of_eq; cases b <;> simp [objects.same_region_as]
  split_ifs <;> simp_all [eq_comm]

theorem sraA_irqH_right (a : capability.Cap) (i : U64) :
    sraA a (.IrqHandler i) = (decide (a = .IrqControl) || decide (a = .IrqHandler i)) := by
  apply sraA_of_eq; cases a <;> simp [objects.same_region_as, objects.cap_is_physical]
  split_ifs <;> simp_all [eq_comm]

theorem sraA_irqC_right (a : capability.Cap) : sraA a .IrqControl = decide (a = .IrqControl) := by
  apply sraA_of_eq; cases a <;> simp [objects.same_region_as, objects.cap_is_physical]

/-! ## Badges, kinds and `is_cap_revocable` -/

/-- The badge of an endpoint or notification cap (else 0). -/
def badgeA : capability.Cap → U64
  | .Endpoint _ b _ _ _ _ => b
  | .Notification _ b _ _ => b
  | _ => 0#u64

/-- Endpoint or notification (the badged kinds). -/
def isBadgedA : capability.Cap → Bool
  | .Endpoint .. => true
  | .Notification .. => true
  | _ => false

/-- Zombie caps. -/
def isZbA : capability.Cap → Bool
  | .Zombie .. => true
  | _ => false

/-- Pure form of `objects.is_cap_revocable`. -/
def revFA : capability.Cap → capability.Cap → Bool
  | .Endpoint _ b .., .Endpoint _ b' .. => b != b'
  | .Endpoint .., _ => true
  | .Notification _ b .., .Notification _ b' .. => b != b'
  | .Notification .., _ => true
  | .IrqHandler _, .IrqControl => true
  | .Untyped .., _ => true
  | .IoPort .., .IoPortControl => true
  | _, _ => false

theorem revFA_eq (d s : capability.Cap) : objects.is_cap_revocable d s = ok (revFA d s) := by
  cases d <;> cases s <;> rfl

theorem isBadgedA_of_shape {c c' : capability.Cap} (h : shapeA c = shapeA c') : isBadgedA c = isBadgedA c' := by
  cases c <;> cases c' <;> simp_all [shapeA, isBadgedA]

theorem isUtA_of_shape {c c' : capability.Cap} (h : shapeA c = shapeA c') : isUtA c = isUtA c' := by
  cases c <;> cases c' <;> simp_all [shapeA, isUtA]

theorem isZbA_of_shape {c c' : capability.Cap} (h : shapeA c = shapeA c') : isZbA c = isZbA c' := by
  cases c <;> cases c' <;> simp_all [shapeA, isZbA]

theorem isFrA_of_shape {c c' : capability.Cap} (h : shapeA c = shapeA c') : isFrA c = isFrA c' := by
  cases c <;> cases c' <;> simp_all [shapeA, isFrA]

theorem isFrA_of_badged {c : capability.Cap} (h : isBadgedA c = true) : isFrA c = false := by
  cases c <;> simp_all [isBadgedA, isFrA]

theorem revFA_frame {c : capability.Cap} (h : isFrA c = true) (d : capability.Cap) : revFA c d = false := by
  cases c <;> simp [isFrA] at h; cases d <;> rfl

theorem revFA_badged {c s : capability.Cap} (hs : shapeA c = shapeA s) (hb : isBadgedA c = true) :
    revFA c s = (badgeA c != badgeA s) := by
  cases c <;> cases s <;> simp_all [shapeA, isBadgedA, revFA, badgeA]

theorem revFA_ut {c s : capability.Cap} (h : isUtA c = true) : revFA c s = true := by
  cases c <;> simp_all [isUtA, revFA]

theorem revFA_cases {c s : capability.Cap} (hs : shapeA c = shapeA s) (h : revFA c s = true) :
    (isBadgedA c = true ∧ badgeA c ≠ badgeA s) ∨ isUtA c = true := by
  cases c <;> cases s <;> simp_all [shapeA, isBadgedA, revFA, badgeA, isUtA]

theorem sraA_badged {a b : capability.Cap} (ha : isBadgedA a = true) (h : sraA a b = true) :
    isBadgedA b = true ∧ shapeA b = shapeA a := by
  cases a <;> simp [isBadgedA] at ha
  · rw [sraA_ep] at h; cases b <;> simp at h; subst h; simp [isBadgedA, shapeA]
  · rw [sraA_ntfn] at h; cases b <;> simp at h; subst h; simp [isBadgedA, shapeA]

theorem sraA_badged_trans {a b c : capability.Cap} (ha : isBadgedA a = true) (hb : sraA a b = true)
    (hc : sraA a c = true) : sraA b c = true := by
  have h1 := (sraA_badged ha hb).2
  rw [sraA_congr h1 rfl]; exact hc

/-! ## `is_mdb_parent_of` as a pure function -/

/-- `is_mdb_parent_of a b`, from `a`'s revocable bit and cap and `b`'s cap and first-badged bit. -/
def isPFA (rev : Bool) (ca cb : capability.Cap) (fb : Bool) : Bool :=
  rev && sraA ca cb && (if isBadgedA ca then badgeA ca == 0#u64 || (badgeA cb == badgeA ca && !fb) else true)

/-- FL4's parent test between two slots, from memory. -/
def isPMA (st : machine.Store S) [L : LawfulStore st] (s : S) (x y : U64) : Bool :=
  isPFA (revA st s x) (capA st s x) (capA st s y) (fbA st s y)

theorem is_mdb_parent_of_eqA (s : S) (a b : U64) :
    cdt.is_mdb_parent_of st s a b = ok (isPMA st s a b) := by
  unfold cdt.is_mdb_parent_of isPMA
  rw [slot_rev_eqA]
  simp only [bind_ok]
  cases hr : revA st s a
  · simp [isPFA]
  simp only [↓reduceIte, capA_eq, bind_ok, sraA_eq]
  cases hs : sraA (capA st s a) (capA st s b)
  · simp [isPFA, hs]
  simp only [↓reduceIte]
  generalize capA st s a = ca at hs ⊢
  generalize capA st s b = cb at hs ⊢
  cases ca
  case Endpoint p bd w r g gr =>
    rw [sraA_ep] at hs
    cases cb <;> simp at hs
    by_cases h0 : bd = 0#u64
    · simp [isPFA, isBadgedA, badgeA, h0, sraA_ep, hs]
    · simp [isPFA, isBadgedA, badgeA, h0, sraA_ep, hs, slot_fb_eqA]
      split <;> simp_all
  case Notification p bd w r =>
    rw [sraA_ntfn] at hs
    cases cb <;> simp at hs
    by_cases h0 : bd = 0#u64
    · simp [isPFA, isBadgedA, badgeA, h0, sraA_ntfn, hs]
    · simp [isPFA, isBadgedA, badgeA, h0, sraA_ntfn, hs, slot_fb_eqA]
      split <;> simp_all
  all_goals simp [isPFA, isBadgedA, hs]

theorem isPFA_congr {r f : Bool} {a a' b b' : capability.Cap} (ha : shapeA a = shapeA a') (hba : badgeA a = badgeA a')
    (hb : shapeA b = shapeA b') (hbb : badgeA b = badgeA b') : isPFA r a b f = isPFA r a' b' f := by
  unfold isPFA; rw [sraA_congr ha hb, isBadgedA_of_shape ha, hba, hbb]

theorem isPFA_fb_or {r : Bool} {a b : capability.Cap} {f g : Bool} (h : isPFA r a b f = false) :
    isPFA r a b (f || g) = false := by
  unfold isPFA at h ⊢; cases f <;> cases g <;> simp_all

theorem isPFA_self {ca : capability.Cap} (hs : sraA ca ca = true) : isPFA true ca ca false = true := by
  unfold isPFA; simp [hs]

theorem isPFA_child {rv : Bool} {ca cs c : capability.Cap} {fs : Bool} (h : isPFA rv ca cs fs = true)
    (hsh : shapeA c = shapeA cs) (hbd : badgeA c = badgeA cs ∨ badgeA cs = 0#u64) :
    isPFA rv ca c (revFA c cs) = true := by
  unfold isPFA at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2' : sraA ca c = true := by rw [sraA_congr rfl hsh]; exact h2
  refine ⟨⟨h1, h2'⟩, ?_⟩
  by_cases hbca : isBadgedA ca = true
  · simp only [hbca, ↓reduceIte] at h3 ⊢
    by_cases h0 : badgeA ca = 0#u64
    · simp [h0]
    · have e0 : (badgeA ca == 0#u64) = false := by simpa using h0
      simp only [e0, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3 ⊢
      obtain ⟨hb1, -⟩ := h3
      have hcs0 : badgeA cs ≠ 0#u64 := by rw [hb1]; exact h0
      have hbc : badgeA c = badgeA cs := hbd.resolve_right hcs0
      have hbad : isBadgedA c = true := by
        rw [isBadgedA_of_shape hsh]; exact (sraA_badged hbca h2).1
      refine ⟨by rw [hbc, hb1], ?_⟩
      rw [revFA_badged hsh hbad, hbc]; simp
  · simp [hbca]

/-! ## Same-region and chunk relation -/

/-- Same region, between the caps of two slots. -/
def srMA (st : machine.Store S) [L : LawfulStore st] (s : S) (x y : U64) : Bool :=
  sraA (capA st s x) (capA st s y)

/-- The relation the chains are chunked by (x86 `srF`): same region, except that a non-revocable `Frame` cap
is unconstrained (`DeriveSubframe`). -/
def srFA (st : machine.Store S) [L : LawfulStore st] (s : S) (x y : U64) : Bool :=
  srMA st s x y || (isFrA (capA st s x) && !revA st s x)

theorem srFA_of_srMA {s : S} {x y : U64} (h : srMA st s x y = true) : srFA st s x y = true := by
  simp [srFA, h]

theorem srFA_nf {s : S} {x y : U64} (h : isFrA (capA st s x) = false) : srFA st s x y = srMA st s x y := by
  simp [srFA, h]

theorem srFA_rev {s : S} {x y : U64} (h : revA st s x = true) : srFA st s x y = srMA st s x y := by
  simp [srFA, h]

theorem srFA_congr {s s' : S} {u v u' v' : U64} (hs : srMA st s' u' v' = srMA st s u v)
    (hf : isFrA (capA st s' u') = isFrA (capA st s u)) (hr : revA st s' u' = revA st s u) :
    srFA st s' u' v' = srFA st s u v := by
  simp only [srFA, hs, hf, hr]

theorem ca_trueA {R : U64 → U64 → Bool} {a : U64} (h : ∀ v, R a v = true) : ∀ L, Mdb.CA R a L
  | [] => trivial
  | v :: L => ⟨fun h0 => (by rw [h v] at h0; cases h0), ca_trueA h L⟩

theorem chunkL_srFA {s : S} {L : List U64} (h : Mdb.ChunkL (srMA st s) L) : Mdb.ChunkL (srFA st s) L := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    refine ⟨?_, ih h.2⟩
    cases hf : (isFrA (capA st s a) && !revA st s a)
    · exact Mdb.ca_congr h.1 (fun v _ => by simp [srFA, hf])
    · exact ca_trueA (fun v => by simp [srFA, hf]) L

/-- The chunk condition at a slot that is not an unconstrained frame. -/
theorem ca_srMA {s : S} {a : U64} {L : List U64} (h : Mdb.CA (srFA st s) a L)
    (hf : isFrA (capA st s a) = false ∨ revA st s a = true) : Mdb.CA (srMA st s) a L :=
  Mdb.ca_congr h (fun v _ => by rcases hf with hf | hf <;> simp [srFA, hf])

end

end ST
end R
end W7

end

end Fl4ProofsA64.P1
