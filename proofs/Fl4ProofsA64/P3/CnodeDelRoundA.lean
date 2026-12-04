/-
P3 (AArch64, A64-P3 CNode wave 2): **one finalisation round** (x86 `P3/DelRound` / `DelFinStep`).

* **`fin_stepA`**: `objects::finalise_cap … f false` of a non-null slot cap refines the spec finaliser `Fn`, for every
  kind: the caps the CSpace alone sees by `finalise_cap_trivA` (no effect), the objects' by the hook `FinHookA`.
* **`zombie_factsA`**: when a `Zombie` remains, what the loop's zombie write (`set_zombie_sA`) asks of it, at any
  state after the finalisation: its pointer canonical, well formed, over the object of the old cap (key, base and
  class), and either the only range key of that base or the same zombie as before.

No named premise.
-/
import Fl4ProofsA64.P3.CnodeDelHookA
import Fl4ProofsA64.P1.FastFault
import Fl4ProofsA64.P1.MdbFin
import Fl4ProofsA64.P1.QueueZombieEnc

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The pointer of a slot's CNode or zombie cap is canonical. -/
theorem capA_canonA (s : S) (x : U64) :
    (∀ q r g b, capA st s x = .CNode q r g b → Canon q) ∧ (∀ q, capA st s x = .Thread q → Canon q) ∧
      (∀ q t n, capA st s x = .Zombie q t n → Canon q) := by
  have h := decode_canon' (L.mem s x) (L.mem s (wa x 8#u64))
  rw [CapRt.decode_eq, WP.spec_ok] at h
  exact ⟨h.2.1, h.1, h.2.2⟩

variable {th : TypedHeapA} {OS : Set U64} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- **A final range key cap is the only range key of its base.** -/
theorem final_uniqueA (D : DStateA st th OS s σ G) {sl : CslotPtr} (hsl : AbsSlotA th sl) {c : capability.Cap}
    (hc : capA st s (cslotAddrA sl) = c) (hk : RngKeyA c) (hf : isFinalCap' (absCapA c) σ) :
    ∀ y ∈ OS, y ≠ cslotAddrA sl → RngKeyA (capA st s y) → ptrA (capA st s y) ≠ ptrA c := by
  have hxO : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hwf : CapWfA c := hc ▸ D.wf hxO
  let Q : capability.Cap → Prop := fun d => (RngKeyA d ∨ isFrA d = true) ∧ specPtr (ptrA d) = specPtr (ptrA c)
  have hov : ∀ y ∈ OS, (genObjRefs (absCapA c) ∩ genObjRefs (absCapA (capA st s y)) ≠ ∅ ↔ Q (capA st s y)) := by
    intro y hy
    rw [genRefs_keyA hk hwf]
    exact overlap_objA (D.wf hy)
  have hnull : ¬ Q .Null := fun h => by
    rcases h.1 with h | h
    · exact RngKeyA.not_null h
    · exact Bool.false_ne_true h
  have alone := (isFinalCap_iffA D.toFinStA hsl hc Q hov ⟨Or.inl hk, rfl⟩ hnull).1 hf
  intro y hy hne ky e
  exact alone y hy hne ⟨Or.inl ky, by rw [e]⟩

theorem zombieBitsTcbA : capability.ZOMBIE_TCB.val = 65 := by simp [capability.ZOMBIE_TCB]

/-- **What the loop's zombie write asks of a `Zombie` remainder** (module docstring). -/
theorem zombie_factsA (D : DStateA st th OS s σ G) {sl : CslotPtr} (hsl : AbsSlotA th sl) {c : capability.Cap}
    (hc : capA st s (cslotAddrA sl) = c) {f : Bool}
    (hf : NeedsFinCA c → (f = true ↔ isFinalCap' (absCapA c) σ)) {p zt n : U64}
    (hr : finRemA c f = .Zombie p zt n) {s' : S}
    (hk : ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y ∨ capA st s' y = .Null) :
    Canon p ∧ CapWfA (.Zombie p zt n) ∧ ZOKA th p zt n ∧ RngKeyA c ∧ ptrA c = p ∧
      clsA (.Zombie p zt n) = clsA c ∧
      ((∀ y ∈ OS, y ≠ cslotAddrA sl → RngKeyA (capA st s' y) → ptrA (capA st s' y) ≠ p) ∨
        ∃ n0, c = .Zombie p zt n0) := by
  have hxO : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hwf : CapWfA c := hc ▸ D.wf hxO
  have hxs : IsSlotA th (cslotAddrA sl) := hsl.isSlot D.place
  have hcv : CapValidA th c := hc ▸ D.cv _ hxO
  have canon := capA_canonA (st := st) s (cslotAddrA sl)
  rw [hc] at canon
  -- a final cap's uniqueness, carried to `s'`
  have uniq : RngKeyA c → ptrA c = p → isFinalCap' (absCapA c) σ →
      ∀ y ∈ OS, y ≠ cslotAddrA sl → RngKeyA (capA st s' y) → ptrA (capA st s' y) ≠ p := by
    intro kc pc fin y hy hne ky e
    rcases hk y hy hne with k | k
    · rw [k] at ky e
      exact final_uniqueA D hsl hc kc fin y hy hne ky (e.trans pc.symm)
    · rw [k] at ky; exact RngKeyA.not_null ky
  have key : ∀ d : capability.Cap, keyCtorA d = true → RngKeyA d := fun d h => (rngKeyA_iffA d).2 h
  have pt : ∀ (d : capability.Cap) (q : U64), capability.Cap.ptr d = ok q → ptrA d = q := fun d q h =>
    okinj ((ptrA_eq d).symm.trans h)
  cases c with
  | CNode q r g b =>
    simp only [finRemA] at hr
    by_cases hft : f = true
    swap
    · rw [if_neg hft] at hr; cases hr
    rw [if_pos hft, capability.Cap.Zombie.injEq] at hr
    obtain ⟨e1, e2, e3⟩ := hr
    rw [← e2, ← e3]
    have hr64 : r.val < 64 := hwf.1
    have fin : isFinalCap' (absCapA (.CNode q r g b)) σ := (hf trivial).1 hft
    have kc := key (.CNode q r g b) rfl
    have pc : ptrA (.CNode q r g b) = p := (pt _ q rfl).trans e1
    have hv : (⟨BitVec.ofNat 64 (2 ^ r.val)⟩ : U64).val = 2 ^ r.val := by
      show (BitVec.ofNat 64 (2 ^ r.val)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hr64)]
    have hz65 : r ≠ capability.ZOMBIE_TCB := fun e => by
      have := congrArg (fun x : U64 => x.val) e
      simp only [zombieBitsTcbA] at this
      omega
    have hcan : Canon p := by rw [← e1]; exact canon.1 q r g b rfl
    have hth : th p = some (.cnode r.val) := by rw [← e1]; exact hcv.1
    refine ⟨hcan, Or.inl (by omega), Or.inr ⟨by omega, hth, by omega⟩, kc, pc, ?_, Or.inl (uniq kc pc fin)⟩
    have h : objects.cap_size_bits (.Zombie p r ⟨BitVec.ofNat 64 (2 ^ r.val)⟩) =
        objects.cap_size_bits (.CNode q r g b) := by simp only [objects.cap_size_bits, if_neg hz65]
    have e : sizeA (.Zombie p r ⟨BitVec.ofNat 64 (2 ^ r.val)⟩) = sizeA (.CNode q r g b) :=
      okinj ((sizeA_eq _).symm.trans (h.trans (sizeA_eq _)))
    unfold clsA; rw [ptrA_zombie, pc, e]
  | Thread t =>
    simp only [finRemA] at hr
    by_cases hft : f = true
    swap
    · rw [if_neg hft] at hr; cases hr
    rw [if_pos hft, capability.Cap.Zombie.injEq] at hr
    obtain ⟨e1, e2, e3⟩ := hr
    rw [← e2, ← e3]
    have fin : isFinalCap' (absCapA (.Thread t)) σ := (hf trivial).1 hft
    have kc := key (.Thread t) rfl
    have pc : ptrA (.Thread t) = p := (pt _ t rfl).trans e1
    have hcan : Canon p := by rw [← e1]; exact canon.2.1 t rfl
    have hth : th p = some .tcb := by rw [← e1]; exact hcv
    refine ⟨hcan, Or.inr zombieBitsTcbA, Or.inl ⟨zombieBitsTcbA, hth, by decide⟩, kc, pc, ?_,
      Or.inl (uniq kc pc fin)⟩
    have h : objects.cap_size_bits (.Zombie p capability.ZOMBIE_TCB 7#u64) = objects.cap_size_bits (.Thread t) := by
      simp only [objects.cap_size_bits, ↓reduceIte]
    have e : sizeA (.Zombie p capability.ZOMBIE_TCB 7#u64) = sizeA (.Thread t) :=
      okinj ((sizeA_eq _).symm.trans (h.trans (sizeA_eq _)))
    unfold clsA; rw [ptrA_zombie, pc, e]
  | Zombie q t m =>
    simp only [finRemA, capability.Cap.Zombie.injEq] at hr
    obtain ⟨e1, e2, e3⟩ := hr
    have kc := key (.Zombie q t m) rfl
    have pc : ptrA (.Zombie q t m) = p := (pt _ q rfl).trans e1
    have h := D.zw _ hxs q t m hc
    refine ⟨by rw [← e1]; exact canon.2.2 q t m rfl, by rw [← e2]; exact hwf, by rw [← e1, ← e2, ← e3]; exact h,
      kc, pc, by rw [← e1, ← e2, ← e3], Or.inr ⟨m, by rw [e1, e2]⟩⟩
  | _ => simp [finRemA] at hr

/-- What `finalise_cap`'s outcome says of an IRQ-handler cleanup: it is the final handler cap's own. -/
def ClIrqOKA (c : capability.Cap) (f : Bool) {T : Type} (m : Result ((capability.Cap × capability.Cap) × T)) : Prop :=
  ∀ r, m = ok r → ∀ i, r.1.2 = .IrqHandler i → c = .IrqHandler i ∧ f = true

theorem ClIrqOKA.ret {c : capability.Cap} {f : Bool} {T : Type} {x : (capability.Cap × capability.Cap) × T}
    (h : ∀ i, x.1.2 = .IrqHandler i → c = .IrqHandler i ∧ f = true) : ClIrqOKA c f (ok x) := by
  intro r e
  cases ok_inj_ff e
  exact h

theorem ClIrqOKA.bind {c : capability.Cap} {f : Bool} {T V : Type} {m : Result V}
    {g : V → Result ((capability.Cap × capability.Cap) × T)} (h : ∀ v, ClIrqOKA c f (g v)) :
    ClIrqOKA c f (Std.bind m g) := by
  intro r e
  obtain ⟨x, -, hx⟩ := bind_eq_ok e
  exact h x r hx

theorem ClIrqOKA.ite {c : capability.Cap} {f : Bool} {T : Type} {p : Prop} [Decidable p]
    {m n : Result ((capability.Cap × capability.Cap) × T)} (h : p → ClIrqOKA c f m) (h' : ClIrqOKA c f n) :
    ClIrqOKA c f (if p then m else n) := by
  split
  · next hp => exact h hp
  · exact h'

/-- **`finalise_cap`'s IRQ-handler cleanup is the final handler cap's own** (`objects.rs` `finalise_cap`'s
`IrqHandler` arm; `ioport` cleanups are of another kind). -/
theorem finalise_cap_clA {ar : machine.Arch A} (s : S) (a : A) (c : capability.Cap) (f e : Bool) :
    ClIrqOKA c f (objects.finalise_cap st ar s a c f e) := by
  unfold objects.finalise_cap
  refine ClIrqOKA.bind fun ⟨s1, a1⟩ => ?_
  unfold objects.finalise_cap_object
  cases c <;> dsimp only <;>
    repeat' first
      | exact ClIrqOKA.ret (fun _ h => by first | (cases h; done) | (cases h; exact ⟨rfl, by assumption⟩))
      | refine ClIrqOKA.ite (fun _ => ?_) ?_
      | refine ClIrqOKA.bind (fun _ => ?_)

/-- A total-correctness post with a fact of every `ok` outcome. -/
theorem spec_and_okA {T : Type} {m : Result T} {P Q : T → Prop} (h : m ⦃ r => P r ⦄) (h' : ∀ r, m = ok r → Q r) :
    m ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨v, e, hv⟩ : ∃ v, m = ok v ∧ P v := by
    revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]
  rw [e, WP.spec_ok]
  exact ⟨hv, h' v e⟩

/-- **One finalisation round** (module docstring): the shape of `FinHookA`'s conclusion, for every kind; and an
IRQ-handler cleanup leaves no other slot with that handler (`finalHypA`: the cap was final). -/
theorem fin_stepA0 {ar : machine.Arch A} {T : Set U64} {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz) (D : DStateA st th OS s σ G) {a : A} (hW : W s a σ G)
    {sl : CslotPtr} (hsl : AbsSlotA th sl) {c : capability.Cap} (hc : capA st s (cslotAddrA sl) = c)
    (hcn : c ≠ .Null) {ac : Fl4SpecA64.Cap} (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False))
    (hac : CapEqA c ac) {f : Bool} (hf : NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) :
    objects.finalise_cap st ar s a c f false ⦃ r =>
      r.1.1 = finRemA c f ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (Fn ac d σ).1) ∧
        DStateA st th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = c ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA W Wx r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → Rd r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q, c = .Thread q → ∀ p zt n, r.1.1 = .Zombie p zt n → Rz r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ⦄ := by
  by_cases hk : FinObjKindA c
  · refine WP.spec_mono (H.fin s a σ G sl c ac f D hW hsl hc hk hg hac hf) ?_
    rintro r ⟨h1, h2, h3, σ', G', h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h3, σ', G', h4, h5, h6, h7, h8, h9, fun _ _ => h10⟩
  · have hxO : cslotAddrA sl ∈ OS := D.mem_slot hsl
    have hwf : CapWfA c := hc ▸ D.wf hxO
    have hae : absCapA c = ac := hac.eq_abs fun p asid va e => hk (by rw [e]; trivial)
    subst hae
    let d : Bool := open Classical in decide (isFinalCap' (absCapA c) σ)
    have hd : d = true ↔ isFinalCap' (absCapA c) σ := by classical exact decide_eq_true_iff
    obtain ⟨e, hspec, -⟩ := finalise_cap_trivA (st := st) ar D a hsl hc hk hf hd
    rw [e, WP.spec_ok]
    have hag := H.agree c hk hwf
    refine ⟨rfl, trivial, trivial, σ, G, ⟨d, hd, by rw [hag]; exact hspec⟩, D, hc, fun _ _ _ => Or.inl rfl,
      ⟨fun _ => hW, fun _ => H.wx _ _ _ _ hW⟩, fun hrm => ?_, fun q hq => ?_⟩
    · refine H.triv s a σ G sl c D hW hsl hc hcn hk (fun p r gs g e' fin => ?_) (fun p zt n e' => ?_)
      · subst e'
        have hft : f = true := (hf trivial).2 fin
        have hr64 : r.val < 64 := hwf.1
        have hv : (⟨BitVec.ofNat 64 (2 ^ r.val)⟩ : U64).val = 2 ^ r.val := by
          show (BitVec.ofNat 64 (2 ^ r.val)).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hr64)]
        simp only [finRemA, hft, ↓reduceIte] at hrm
        rcases hrm with h | ⟨p', zt', n', h, h'⟩
        · cases h
        · cases h
          rw [hv] at h'
          have hpos : 0 < 2 ^ r.val := Nat.two_pow_pos _
          rcases h' with h' | ⟨h1, h2⟩
          · omega
          · refine ⟨?_, h2⟩
            rcases Nat.eq_zero_or_pos r.val with h0 | h0
            · exact h0
            · have : 2 ≤ 2 ^ r.val := by
                calc 2 = 2 ^ 1 := rfl
                  _ ≤ 2 ^ r.val := Nat.pow_le_pow_right (by decide) h0
              omega
      · subst e'
        simp only [finRemA] at hrm
        rcases hrm with h | ⟨p', zt', n', h, h'⟩
        · cases h
        · cases h; exact h'
    · subst hq; exact (hk trivial).elim


theorem fin_stepA {ar : machine.Arch A} {T : Set U64} {Fn : FinFnA} {W Wx Wp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (H : DelHypsA st ar T th OS Fn W Wx Wp Rd Rz) (D : DStateA st th OS s σ G) {a : A} (hW : W s a σ G)
    {sl : CslotPtr} (hsl : AbsSlotA th sl) {c : capability.Cap} (hc : capA st s (cslotAddrA sl) = c)
    (hcn : c ≠ .Null) {ac : Fl4SpecA64.Cap} (hg : getCap (Z := Unit) sl σ = ({(ac, σ)}, False))
    (hac : CapEqA c ac) {f : Bool} (hf : NeedsFinCA c → (f = true ↔ isFinalCap' ac σ)) :
    objects.finalise_cap st ar s a c f false ⦃ r =>
      r.1.1 = finRemA c f ∧ CleanCapA r.1.2 ∧ CapWfA r.1.2 ∧
      ∃ σ' G', (∃ d : Bool, (d = true ↔ isFinalCap' ac σ) ∧
          ((absCapA r.1.1, absCapA r.1.2), σ') ∈ (Fn ac d σ).1) ∧
        DStateA st th OS r.2.1 σ' G' ∧ capA st r.2.1 (cslotAddrA sl) = c ∧
        (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y = capA st s y ∨
          (capA st r.2.1 y = .Null ∧ ¬ IsZombieA (capA st s y))) ∧
        WFA W Wx r.1.1 (cslotAddrA sl) r.2.1 r.2.2 σ' G' ∧
        (RmOKA r.1.1 (cslotAddrA sl) → Rd r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ q, c = .Thread q → ∀ p zt n, r.1.1 = .Zombie p zt n → Rz r.2.1 r.2.2 σ' G' (cslotAddrA sl)) ∧
        (∀ i, r.1.2 = .IrqHandler i → ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st r.2.1 y ≠ .IrqHandler i) ⦄ := by
  refine WP.spec_mono (spec_and_okA (fin_stepA0 H D hW hsl hc hcn hg hac hf) (finalise_cap_clA (st := st) s a c f false)) ?_
  rintro r ⟨⟨h1, h2, h3, σ', G', h4, h5, h6, h7, h8, h9, h10⟩, hcl⟩
  refine ⟨h1, h2, h3, σ', G', h4, h5, h6, h7, h8, h9, h10, fun i hi y hy hne => ?_⟩
  obtain ⟨ec, ef⟩ := hcl i hi
  subst ec
  have hxO : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have hwf : CapWfA (.IrqHandler i) := hc ▸ D.wf hxO
  have hae : absCapA (.IrqHandler i) = ac := hac.eq_abs fun p asid va e => by cases e
  have fin : isFinalCap' (absCapA (.IrqHandler i)) σ := hae ▸ (hf trivial).1 ef
  have F := D.toFinStA
  have others : ∀ w ∈ OS, w ≠ cslotAddrA sl → capA st s w ≠ .IrqHandler i := by
    refine (isFinalCap_iffA F hsl hc (fun d => d = .IrqHandler i) (fun z hz => ?_) rfl (by simp)).1 fin
    rw [genRefs_irqA]
    exact overlap_irqA hwf (F.wf hz)
  rcases h7 y hy hne with e | ⟨e, -⟩
  · rw [e]; exact others y hy hne
  · rw [e]; simp

end

end

end Fl4ProofsA64.P3
