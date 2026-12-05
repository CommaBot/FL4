/-
P3 (aarch64): ARMASIDPoolAssign from syscall decode through the cap and pool writes.
The common search returns the concrete first free offset. The abstract decoder
may select that offset, and the shared perform proof keeps JAtZAX and CarryA.
The three arms are Pml4, level-zero Ept and HighVSpace. The cap-kind top also
covers missing or ineligible extras and illegal labels.

Modelled on x86 P3/VsAssign and P3/VsAssignRel. No new named premises.
-/
import Fl4ProofsA64.P3.VsTopRootA
import Fl4ProofsA64.P3.VsUniqAssignA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section Search
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- FL4's search for a free pool entry: the first `i < 512` with
`base + i ≠ 0` and entry `i` empty, or 512. -/
theorem assign_searchA (s : S) (base pool : U64) :
    vspace.decode_loop1 st s base pool 0#u64 ⦃ i1 => i1.val ≤ 512 ∧
      (∀ j : U64, j.val < i1.val → core.num.U64.wrapping_add base j = 0#u64 ∨ L.mem s (peAF pool j) ≠ 0#u64) ∧
      (i1.val < 512 → core.num.U64.wrapping_add base i1 ≠ 0#u64 ∧ L.mem s (peAF pool i1) = 0#u64) ⦄ := by
  unfold vspace.decode_loop1
  apply loop.spec_decr_nat (measure := fun i => 512 - i.val)
    (inv := fun i => i.val ≤ 512 ∧
      ∀ j : U64, j.val < i.val → core.num.U64.wrapping_add base j = 0#u64 ∨ L.mem s (peAF pool j) ≠ 0#u64)
  · rintro i ⟨hi5, hall⟩
    unfold vspace.decode_loop1.body
    by_cases h1 : i < 512#u64
    · have hi : i.val < 512 := by have := (gt_iff_val).1 h1; simpa using this
      simp only [h1, ↓reduceIte]
      simp only [lift, bind_ok, bind_tc_ok]
      have ext : ∀ j : U64, j.val < i.val + 1 → j.val < i.val ∨ j = i := fun j hj => by
        by_cases e : j.val = i.val
        · exact Or.inr (UScalar.eq_of_val_eq e)
        · exact Or.inl (by omega)
      by_cases h0 : core.num.U64.wrapping_add base i = 0#u64
      · simp only [h0, ↓reduceIte]
        step as ⟨i2, hi2⟩
        have hi2' : i2.val = i.val + 1 := by simpa using hi2
        refine ⟨by omega, fun j hj => ?_, by omega⟩
        rcases ext j (by omega) with h | rfl
        · exact hall j h
        · exact Or.inl h0
      · simp only [h0, ↓reduceIte]
        step as ⟨i2, hi2⟩
        step as ⟨v, hv⟩
        have he : core.num.U64.wrapping_add pool i2 = peAF pool i := by
          unfold peAF
          congr 1
          exact UScalar.eq_of_val_eq (by rw [hi2, wm8_valA hi]; omega)
        rw [he] at hv
        by_cases hv0 : v = 0#u64
        · simp only [hv0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨hi5, hall, fun _ => ⟨h0, hv ▸ hv0⟩⟩
        · have hne : (v != 0#u64) = true := by simp [hv0]
          simp only [hne, ↓reduceIte]
          step as ⟨i5, hi5'⟩
          have hi5v : i5.val = i.val + 1 := by simpa using hi5'
          refine ⟨by omega, fun j hj => ?_, by omega⟩
          rcases ext j (by omega) with h | rfl
          · exact hall j h
          · exact Or.inr (hv ▸ hv0)
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have hi : i.val = 512 := by
        have : ¬ i.val < 512 := fun h => h1 ((gt_iff_val).2 (by simpa using h))
        omega
      exact ⟨hi5, hall, fun h => by omega⟩
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- The Stage-2 and high-window branches perform the same search as Stage 1. -/
theorem assign_searchLoopsA (s : S) (base pool start : U64) :
    vspace.decode_loop2 st s base pool start = vspace.decode_loop1 st s base pool start ∧
    vspace.decode_loop3 st s base pool start = vspace.decode_loop1 st s base pool start :=
  ⟨rfl, rfl⟩

end Search

/-- The selected ASID fits l4v's 16 bits and its low nine bits recover the offset FL4 searched. -/
theorem assign_sumA {p base i : U64} (hbase : CapWfA (.AsidPool p base)) (hi : i.val < 512) :
    (wa base i).val = base.val + i.val ∧ (wa base i).val < 2 ^ 16 ∧ (wa base i &&& 511#u64) = i := by
  obtain ⟨hb, hal⟩ := hbase
  have hb16 : base.val < 65536 := hb
  have hv : base.val + i.val < 65536 := by omega
  have hsum := wadd_val (x := base) (y := i) (by omega : base.val + i.val < 2 ^ 64)
  refine ⟨hsum, by rw [hsum]; exact hv, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [and_maskA _ 9 _ rfl, hsum]
  change (base.val + i.val) % 512 = i.val
  omega

/-- l4v computes the same ASID as FL4 for a free offset of an aligned pool. -/
theorem assign_asidA {p base i : U64} (hbase : CapWfA (.AsidPool p base)) (hi : i.val < 512) :
    Fl4SpecA64.ucast Fl4SpecA64.asidRepLen (BitVec.ofNat 9 i.val) + asidOfA base = asidOfA (wa base i) := by
  have ⟨hsum, _, _⟩ := assign_sumA hbase hi
  have hb : base.val < 65536 := hbase.1
  apply BitVec.eq_of_toNat_eq
  simp only [Fl4SpecA64.ucast, asidOfA, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change ((i.val % 512) % 65536 + base.val % 65536) % 65536 = (wa base i).val % 65536
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show i.val < 65536 by omega),
    Nat.mod_eq_of_lt hb, hsum, Nat.add_comm i.val]

section Select
open Fl4SpecA64

/-- l4v's eligible offsets in a pool. -/
def assignFreeA (f : AsidPool) (base : Asid) : Set AsidLowIndex :=
  (dom f)ᶜ ∩ {x | (ucast asidRepLen x : Asid) + base ≠ 0}

/-- Both decoders accept the same offset when the pool entries agree. -/
theorem assign_free_iffA {p base i : U64} {mem : U64 → U64} {f : AsidPool}
    (hbase : CapWfA (.AsidPool p base)) (hi : i.val < 512)
    (hpool : f (BitVec.ofNat 9 i.val) = poolEntA (mem (peAF p i))) :
    BitVec.ofNat 9 i.val ∈ assignFreeA f (asidOfA base) ↔
      wa base i ≠ 0#u64 ∧ mem (peAF p i) = 0#u64 := by
  change (¬ f (BitVec.ofNat 9 i.val) ≠ none ∧
      ucast asidRepLen (BitVec.ofNat 9 i.val) + asidOfA base ≠ 0) ↔ _
  rw [assign_asidA hbase hi, hpool]
  have h16 := (assign_sumA hbase hi).2.1
  have ha : asidOfA (wa base i) ≠ 0 ↔ wa base i ≠ 0#u64 := by
    constructor
    · intro h e
      apply h
      rw [e]
      rfl
    · intro h e
      apply h
      apply UScalar.eq_of_val_eq
      have he := congrArg BitVec.toNat e
      change (BitVec.ofNat 16 (wa base i).val).toNat = 0 at he
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16] at he
  rw [ha]
  unfold poolEntA
  by_cases e : mem (peAF p i) = 0#u64 <;> simp [e]

/-- If FL4 exhausts the pool, l4v's selection set is empty. -/
theorem assign_free_emptyA {p base : U64} {mem : U64 → U64} {f : AsidPool}
    (hbase : CapWfA (.AsidPool p base))
    (hp : ∀ i : U64, i.val < 512 → f (BitVec.ofNat 9 i.val) = poolEntA (mem (peAF p i)))
    (hall : ∀ j : U64, j.val < 512 → wa base j = 0#u64 ∨ mem (peAF p j) ≠ 0#u64) :
    assignFreeA f (asidOfA base) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro off hoff
  let i : U64 := ⟨BitVec.ofNat 64 off.toNat⟩
  have hlt : off.toNat < 512 := off.isLt
  have hv : i.val = off.toNat := by
    change (BitVec.ofNat 64 off.toNat).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hi : i.val < 512 := hv ▸ hlt
  have he : BitVec.ofNat 9 i.val = off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hv, Nat.mod_eq_of_lt hlt]
  have ⟨ha, hw⟩ := (assign_free_iffA hbase hi (hp i hi)).1 (by rw [he]; exact hoff)
  exact (hall i hi).elim ha (fun h => h hw)

end Select

section Write
open Fl4SpecA64
variable {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem mem' : U64 → U64}
  {ksb p i word : U64} {σ : State Unit}

/-- The spec's matching pool write. -/
def poolSetA (σ : State Unit) (p : U64) (f : AsidPool) : State Unit :=
  setObjA σ (specPtr p) (.archObj (.asidPool f))

theorem poolSetA_get {f : AsidPool} {q : U64} (h : q ≠ p) :
    (poolSetA σ p f).kheap (specPtr q) = σ.kheap (specPtr q) := by
  simp [poolSetA, setObjA, Function.update_of_ne (fun e => h (specPtr_inj e))]

theorem getPool_runA {p : ObjRef} {f : AsidPool} (hk : σ.kheap p = some (.archObj (.asidPool f))) :
    getAsidPool (Z := Unit) p σ = ({(f, σ)}, False) := by
  show (Fl4Spec.NonDet.gets (asidPoolsOf (Z := Unit)) >>= fun m => Fl4Spec.NonDet.assertOpt (m p)) σ = _
  rw [lfA_bind_one (s' := σ) (a := asidPoolsOf σ) rfl]
  show Fl4Spec.NonDet.assertOpt (asidPoolsOf σ p) σ = _
  rw [asidPoolsOf_eqA hk]
  rfl

theorem storePool_runA {f : AsidPool} (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (asid : Asid) (ent : Option AsidPoolEntry) :
    storeAsidPoolEntry (Z := Unit) (specPtr p) asid ent σ =
      ({((), poolSetA σ p (Function.update f (asidLowBitsOf asid) ent))}, False) := by
  unfold storeAsidPoolEntry
  rw [lfA_bind_one (getPool_runA hk)]
  try beta_reduce
  rw [lfA_pure_bind]
  try beta_reduce
  unfold setAsidPool
  rw [lfA_bind_one (getPool_runA hk)]
  try beta_reduce
  unfold setObject
  rw [lfA_bind_one (getObject_runA hk)]
  try beta_reduce
  rw [lfA_bind_one (lfA_assert (show aType (.archObj (.asidPool f)) =
      aType (.archObj (.asidPool (Function.update f (asidLowBitsOf asid) ent))) from rfl) σ)]
  try beta_reduce
  rw [lfA_bind_one (show (Fl4Spec.NonDet.get : Fl4Spec.NonDet (State Unit) _) σ = ({(σ, σ)}, False) from rfl)]
  rfl

/-- A pool entry cannot be a stage-1 table word, a window word or a table-index word. -/
theorem VsRelA.pool_offA (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    (hY : ∀ y ∈ Y, wa y 4096#u64 ∉ Pp) (hp : p ∈ Pp)
    (hi : i.val < 512) (hA : ¬ AsW ksb (peAF p i)) :
    ∀ b, VsFootA ∅ Tb Y ksb b → b ≠ peAF p i := by
  have ha := Nat.mod_eq_zero_of_dvd (R.pal p hp)
  intro b hb he
  cases hb with
  | asid j hj => exact hA (he ▸ atAF_asWA hj)
  | pool q j hq hj => exact Set.notMem_empty q hq
  | pt q j hq hj =>
    have e := (peAF_injA (R.al_mod hq) ha hj hi he).1
    obtain ⟨f, hf, _⟩ := R.pool p hp
    obtain ⟨t, ht, _, _⟩ := R.pt q hq
    rw [e, hf] at ht
    cases ht
  | high y j hy hj =>
    have e := (peAF_injA (waWin_modA (R.yal y hy)) ha hj hi he).1
    exact hY y hy (e ▸ hp)

/-- Unmapped VSpace root hypothesis for `ARMASIDPoolAssign` (discharged at kernel entry by `UnmPtSpecA`'s `.vs`, `.s2`,
and `.hv` fields). -/
def UnmRootAssignA (k : ExtRootKind) (mem : U64 → U64) (σ : State Unit) (root : U64) : Prop :=
  match k with
  | .stage1 =>
    (∀ i : U64, i.val < 512 → dBitA (mem (peAF root i)) 0 = false) ∧
    ∃ t, σ.kheap (specPtr root) = some (.archObj (.pageTable t)) ∧
      ∀ i : U64, i.val < 512 → ptApply t i.bv = .invalidPTE
  | .stage2 =>
    (∀ i : U64, i.val < 1024 → dBitA (mem (peAF root i)) 0 = false) ∧
    ∃ es, σ.kheap (specPtr root) = some (.archObj (.ext (.stage2Root es))) ∧
      ∀ i : Fin 1024, es i = .invalidPTE
  | .high =>
    (∀ i : U64, i.val < 512 → dBitA (mem (peAF (wa root 4096#u64) i)) 0 = false) ∧
    ∃ l1, σ.kheap (specPtr root) = some (.archObj (.ext (.highVSpace l1))) ∧
      ∀ i : Fin 512, l1 i = .invalidPTE

/-- Pool update preserves the VSpace relation when the write avoids the reserved zero entry and any newly installed root
is empty. -/
theorem VsRelA.of_storePoolA (R : VsRelA Pp Tb Lv X Y mem ksb σ) {f : AsidPool}
    (hp : p ∈ Pp) (hi : i.val < 512) (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hKind : EntKindA Tb Lv X Y word)
    (hZero : mem (atAF ksb 0#u64) = p → i ≠ 0#u64)
    (hY : ∀ y ∈ Y, wa y 4096#u64 ∉ Pp) (hA : ¬ AsW ksb (peAF p i))
    (hm : ∀ b, VsFootA Pp Tb Y ksb b → b ≠ peAF p i → mem' b = mem b)
    (hwrite : mem' (peAF p i) = word)
    (hunm : (tagA word = 0 → word ≠ 0#u64 →
        ((∀ j : U64, j.val < 512 → dBitA (mem (peAF (untagA word) j)) 0 = false) ∧
        ∀ t, σ.kheap (specPtr (untagA word)) = some (.archObj (.pageTable t)) →
          ∀ j : U64, j.val < 512 → ptApply t j.bv = .invalidPTE)) ∧
      (tagA word = 2 →
        ((∀ j : U64, j.val < 512 → dBitA (mem (peAF (wa (untagA word) 4096#u64) j)) 0 = false) ∧
        ∀ l1, σ.kheap (specPtr (untagA word)) = some (.archObj (.ext (.highVSpace l1))) →
          ∀ j : Fin 512, l1 j = .invalidPTE))) :
    VsRelA Pp Tb Lv X Y mem' ksb (poolSetA σ p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))) := by
  have ha := Nat.mod_eq_zero_of_dvd (R.pal p hp)
  have hword : ∀ q ∈ Pp, ∀ j : U64, j.val < 512 → peAF q j = peAF p i → q = p ∧ j = i :=
    fun q hq j hj => peAF_injA (Nat.mod_eq_zero_of_dvd (R.pal q hq)) ha hj hi
  have htab : ∀ j : U64, j.val < 128 → mem' (atAF ksb j) = mem (atAF ksb j) :=
    fun j hj => hm _ (.asid j hj) (R.pool_offA hY hp hi hA _ (.asid j hj))
  have hActP : ∀ {q}, ActivePoolA mem' ksb q → ActivePoolA mem ksb q := by
    rintro q ⟨hqne, hj, hhj, htab'⟩
    rw [htab hj hhj] at htab'
    exact ⟨hqne, hj, hhj, htab'⟩
  have hActR : ∀ {asid raw}, ActiveAsidRootA mem' ksb Pp asid raw →
      ActiveAsidRootA mem ksb Pp asid raw ∨ (raw = word ∧ word ≠ 0#u64) := by
    rintro asid raw ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
    rw [htab hj hhj] at htab'
    by_cases he : peAF pool lo = peAF p i
    · rw [he, hwrite] at hpe
      exact Or.inr ⟨hpe.symm, hpe ▸ hrne⟩
    · rw [hm _ (.pool pool lo hpool hlo) he] at hpe
      exact Or.inl ⟨hj, lo, hhj, hlo, ha', pool, hpool, hpne, htab', hpe, hrne⟩
  have hActH : ∀ {y}, ActiveHighRootA mem' ksb Pp y →
      ActiveHighRootA mem ksb Pp y ∨ (tagA word = 2 ∧ y = untagA word) := by
    rintro y ⟨asid, raw, ha', htag, hy⟩
    rcases hActR ha' with ha0 | ⟨rfl, -⟩
    · exact Or.inl ⟨asid, raw, ha0, htag, hy⟩
    · exact Or.inr ⟨htag, hy.symm⟩
  have hPath : ∀ {tag sh q}, VsPathA Pp Tb Y mem' ksb tag sh q →
      VsPathA Pp Tb Y mem ksb tag sh q ∨
        (tagA word = 0 ∧ word ≠ 0#u64 ∧ q = untagA word) ∨
        (tagA word = 2 ∧ q = wa (untagA word) 4096#u64) := by
    intro tag sh q hpth
    induction hpth with
    | native ha' htag htb =>
      rcases hActR ha' with ha0 | ⟨rfl, hwne⟩
      · exact Or.inl (.native ha0 htag htb)
      · exact Or.inr (Or.inl ⟨htag, hwne, (untagA_of htag).symm⟩)
    | high ha' htag hy' =>
      rcases hActR ha' with ha0 | ⟨rfl, -⟩
      · exact Or.inl (.high ha0 htag hy')
      · exact Or.inr (Or.inr ⟨htag, rfl⟩)
    | @child tag tb j sh _ htY h12 hj h3 ih =>
      have hfoot : VsFootA ∅ Tb Y ksb (peAF tb j) := by
        rcases htY with htb | ⟨y, hy', rfl⟩
        · exact .pt tb j htb hj
        · exact .high y j hy' hj
      have hfootP : VsFootA Pp Tb Y ksb (peAF tb j) := by
        rcases htY with htb | ⟨y, hy', rfl⟩
        · exact .pt tb j htb hj
        · exact .high y j hy' hj
      rw [hm _ hfootP (R.pool_offA hY hp hi hA _ hfoot)] at h3 ⊢
      rcases ih with hpar | ⟨ht0, hwne, rfl⟩ | ⟨ht2, rfl⟩
      · exact Or.inl (.child hpar htY h12 hj h3)
      · have hb0 := ((and3_bitsA _).1 h3).1
        exact absurd ((hunm.1 ht0 hwne).1 j hj) (by rw [hb0]; decide)
      · have hb0 := ((and3_bitsA _).1 h3).1
        exact absurd ((hunm.2 ht2).1 j hj) (by rw [hb0]; decide)
  refine { R with
    table := fun j hj => by rw [htab j hj]; exact R.table j hj
    tmem := fun j hj hn => by rw [htab j hj] at hn ⊢; exact R.tmem j hj hn
    pool := ?_, kind := ?_, asid0 := ?_, pt := ?_, high := ?_ }
  · intro q hq
    obtain ⟨g, hkg, hg⟩ := R.pool q hq
    by_cases eq : q = p
    · subst q
      have eqg : g = f := by rw [hk] at hkg; cases hkg; rfl
      subst g
      refine ⟨Function.update f (BitVec.ofNat 9 i.val) (poolEntA word), ?_, fun ha' j hj => ?_⟩
      · simp [poolSetA, setObjA]
      · by_cases e : j = i
        · subst j
          rw [Function.update_self, hwrite]
        · have ec : BitVec.ofNat 9 j.val ≠ BitVec.ofNat 9 i.val := by
            intro he
            have h := congrArg BitVec.toNat he
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h
            exact e (UScalar.eq_of_val_eq h)
          rw [Function.update_of_ne ec, hg (hActP ha') j hj, hm _ (.pool p j hp hj)
            (fun he => e (hword p hp j hj he).2)]
    · exact ⟨g, (poolSetA_get eq).trans hkg, fun ha' j hj => by
        rw [hm _ (.pool q j hq hj) (fun he => eq (hword q hq j hj he).1)]
        exact hg (hActP ha') j hj⟩
  · intro q hq ha' j hj
    by_cases e : peAF q j = peAF p i
    · rw [e, hwrite]; exact hKind
    · rw [hm _ (.pool q j hq hj) e]; exact R.kind q hq (hActP ha') j hj
  · intro h0
    rw [htab 0#u64 (by decide)] at h0 ⊢
    have hq := R.tmem 0#u64 (by decide) h0
    rw [hm _ (.pool _ 0#u64 hq (by decide)) (fun e => by
      obtain ⟨eq, ei⟩ := hword _ hq _ (by decide) e
      exact hZero eq ei.symm)]
    exact R.asid0 h0
  · intro q hq
    obtain ⟨t, ht, hty, he⟩ := R.pt q hq
    have hn : q ≠ p := fun h => by rw [h, hk] at ht; cases ht
    refine ⟨t, (poolSetA_get hn).trans ht, hty, fun hrc j hj => ?_⟩
    rw [hm _ (.pt q j hq hj) (R.pool_offA hY hp hi hA _ (.pt q j hq hj))]
    obtain ⟨tag, sh, htag, hpth⟩ := hrc
    rcases hPath hpth with hpar | ⟨ht0, hwne, rfl⟩ | ⟨ht2, rfl⟩
    · exact he ⟨tag, sh, htag, hpar⟩ j hj
    · rw [(hunm.1 ht0 hwne).2 t ht j hj]
      exact (hunm.1 ht0 hwne).1 j hj
    · exfalso
      rcases hKind with rfl | ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, hy⟩
      · simp [tagA] at ht2
      · omega
      · omega
      · exact R.ytb _ hy hq
  · intro y hy
    obtain ⟨t, ht, he⟩ := R.high y hy
    have hn : y ≠ p := fun h => by rw [h, hk] at ht; cases ht
    refine ⟨t, (poolSetA_get hn).trans ht, fun ha' j hj => ?_⟩
    rw [hm _ (.high y j hy hj) (R.pool_offA hY hp hi hA _ (.high y j hy hj))]
    rcases hActH ha' with ha0 | ⟨ht2, rfl⟩
    · exact he ha0 j hj
    · rw [(hunm.2 ht2).2 t ht ⟨j.val, hj⟩]
      exact (hunm.2 ht2).1 j hj

/-- Pool update preserves `ExtVsRelA` when any newly installed Stage-2 root is empty. -/
theorem ExtVsRelA.of_storePoolE {T2 : Set U64} {Sh2 : U64 → Nat}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {f : AsidPool}
    (hp : p ∈ Pp) (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hKind : EntKindA Tb Lv X Y word)
    (hm : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (hs2 : tagA word = 1 →
      ((∀ j : U64, j.val < 1024 → dBitA (mem (peAF (untagA word) j)) 0 = false) ∧
      ∀ es, σ.kheap (specPtr (untagA word)) = some (.archObj (.ext (.stage2Root es))) →
        ∀ j : Fin 1024, es j = .invalidPTE)) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (poolSetA σ p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))) := by
  have hActS2 : ∀ {r},
      ActiveS2RootA Pp X (poolSetA σ p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))) r →
      ActiveS2RootA Pp X σ r ∨ (tagA word = 1 ∧ r = untagA word) := by
    rintro r ⟨hrX, asid, q, g, ha0, hqP, htab, hkhg, hfg⟩
    change σ.archState.armAsidTable _ = _ at htab
    by_cases hqp : q = p
    · subst hqp
      simp only [poolSetA, setObjA, Function.update_self] at hkhg
      cases hkhg
      by_cases hlo : asidLowBitsOf asid = BitVec.ofNat 9 i.val
      · rw [hlo, Function.update_self] at hfg
        have hwne : word ≠ 0#u64 := by
          intro hz; rw [hz, poolEntA_zero] at hfg; cases hfg
        rw [poolEntA_ne hwne] at hfg
        injection hfg with hfg; injection hfg with hfg
        have hrEq : r = untagA word := (specPtr_inj hfg).symm
        subst hrEq
        rcases hKind with rfl | ⟨-, htb, -⟩ | ⟨ht1, -⟩ | ⟨-, hy⟩
        · exact absurd rfl hwne
        · exact absurd (Or.inr (Or.inl htb)) (E.pgd _ (Or.inr ⟨_, hrX, Or.inl rfl⟩)).1
        · exact Or.inr ⟨ht1, rfl⟩
        · exact absurd hy (E.pgd _ (Or.inr ⟨_, hrX, Or.inl rfl⟩)).2
      · rw [Function.update_of_ne hlo] at hfg
        exact Or.inl ⟨hrX, asid, q, f, ha0, hqP, htab, hk, hfg⟩
    · rw [poolSetA_get hqp] at hkhg
      exact Or.inl ⟨hrX, asid, q, g, ha0, hqP, htab, hkhg, hfg⟩
  have hReachS2 : ∀ {q},
      S2ReachA Pp X T2 Sh2 mem' (poolSetA σ p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))) q →
      S2ReachA Pp X T2 Sh2 mem σ q ∨ (tagA word = 1 ∧ q = untagA word) := by
    intro q hq
    induction hq with
    | root ha' =>
      rcases hActS2 ha' with ha0 | hnew
      · exact Or.inl (.root ha0)
      · exact Or.inr hnew
    | @stepRoot r j ha' hj h3 ht2 =>
      have hj1k : j.val < 1024 := by
        unfold s2Geom s2GeomOf at hj
        split_ifs at hj <;> dsimp only at hj <;> omega
      rw [hm _ (rootFootE ha'.1 (E.xal r ha'.1) hj1k)] at h3 ht2 ⊢
      rcases hActS2 ha' with ha0 | ⟨ht1, rfl⟩
      · exact Or.inl (.stepRoot ha0 hj h3 ht2)
      · have hb0 := ((and3_bitsA _).1 h3).1
        exact absurd ((hs2 ht1).1 j hj1k) (by rw [hb0]; decide)
    | @stepPt t j _ ht h12 hj h3 ht2 ih =>
      rw [hm _ (.s2pt t j ht hj)] at h3 ht2 ⊢
      rcases ih with hpar | ⟨ht1, rfl⟩
      · exact Or.inl (.stepPt hpar ht h12 hj h3 ht2)
      · exfalso
        rcases hKind with rfl | ⟨h0, -⟩ | ⟨-, hx⟩ | ⟨h2, -⟩
        · simp [tagA] at ht1
        · omega
        · exact (E.t2x _ ht _ hx).1 rfl
        · omega
  refine ⟨?_, ?_, E.tsh, fun y hy => by rw [hm _ (.wl0 y hy)]; exact E.wl0 y hy,
    fun y hy j hj => by rw [hm _ (.wlo y j hy hj)]; exact E.wlo y hy j hj,
    E.xal, E.tal, E.pgd, E.t2x, E.ypg, E.ypp⟩
  · intro r hr
    obtain ⟨es, hkes, he⟩ := E.s2root r hr
    have hne : r ≠ p := fun e => (E.pgd r (Or.inr ⟨r, hr, Or.inl rfl⟩)).1 (Or.inl (e ▸ hp))
    refine ⟨es, (poolSetA_get hne).trans hkes, fun ha' j hj hmj => ?_⟩
    rw [hm _ (rootFootE hr (E.xal r hr) hj)]
    rcases hActS2 ha' with ha0 | ⟨ht1, rfl⟩
    · exact he ha0 j hj hmj
    · rw [(hs2 ht1).2 es hkes ⟨j.val, hj⟩]
      exact ⟨(hs2 ht1).1 j hj, trivial⟩
  · intro t ht
    obtain ⟨pt, hkpt, hty, he⟩ := E.s2pt t ht
    have hne : t ≠ p := fun e => (E.pgd t (Or.inl ht)).1 (Or.inl (e ▸ hp))
    refine ⟨pt, (poolSetA_get hne).trans hkpt, hty, fun hrc j hj => ?_⟩
    rw [hm _ (.s2pt t j ht hj)]
    rcases hReachS2 hrc with hrc0 | ⟨ht1, rfl⟩
    · exact he hrc0 j hj
    · exfalso
      rcases hKind with rfl | ⟨h0, -⟩ | ⟨-, hx⟩ | ⟨h2, -⟩
      · simp [tagA] at ht1
      · omega
      · exact (E.t2x _ ht _ hx).1 rfl
      · omega

end Write

section Decode
open Fl4Spec Fl4SpecA64
variable {σ : State Unit}

/-- Common part of the specification's Assign decoder after recognizing the root cap. -/
def assignDecA {α : Type} (wrap : Asid → α) (p : ObjRef) (base : Asid) : SEMonad Unit α := do
  let tab ← NonDetE.liftE (NonDet.gets fun s : State Unit => asidTable s)
  let q := tab (asidHighBitsOf base)
  NonDetE.whenE (q = none) (NonDetE.throwError (.failedLookup false .invalidRoot))
  NonDetE.whenE (p ≠ the q) (NonDetE.throwError (.invalidCapability 0))
  let f ← NonDetE.liftE (getAsidPool p)
  let S := assignFreeA f base
  NonDetE.whenE (S = ∅) (NonDetE.throwError .deleteFirst)
  let off ← NonDetE.liftE (selectExt (fun _ => freeAsidPoolSelect f base) S)
  NonDetE.returnOk (wrap (ucast asidRepLen off + base))

theorem assignDec_noPoolA {α : Type} (wrap : Asid → α) {p : ObjRef} {base : Asid}
    (h : asidTable σ (asidHighBitsOf base) = none) :
    (assignDecA wrap p base).run σ = ({(.error (.failedLookup false .invalidRoot), σ)}, False) := by
  unfold assignDecA
  rw [run_bind_okD (run_liftE_stD (m := NonDet.gets _) rfl), h]
  unfold NonDetE.whenE
  try dsimp only
  rw [if_pos rfl]
  exact run_bind_errorD (run_throwErrorD _ σ) _

theorem assignDec_wrongA {α : Type} (wrap : Asid → α) {p q : ObjRef} {base : Asid}
    (h : asidTable σ (asidHighBitsOf base) = some q) (hne : p ≠ q) :
    (assignDecA wrap p base).run σ = ({(.error (.invalidCapability 0), σ)}, False) := by
  unfold assignDecA
  rw [run_bind_okD (run_liftE_stD (m := NonDet.gets _) rfl), h]
  unfold NonDetE.whenE
  try dsimp only
  rw [if_neg (by simp : some q ≠ (none : Option ObjRef))]
  rw [ndE_pure_bindD]
  rw [if_pos (show p ≠ the (some q) from hne)]
  exact run_bind_errorD (run_throwErrorD _ σ) _

theorem assignDec_tailA {α : Type} (wrap : Asid → α) {p : ObjRef} {base : Asid} {f : AsidPool}
    (ht : asidTable σ (asidHighBitsOf base) = some p) (hk : σ.kheap p = some (.archObj (.asidPool f))) :
    (assignDecA wrap p base).run σ = (do
      NonDetE.whenE (assignFreeA f base = ∅) (NonDetE.throwError SyscallError.deleteFirst)
      let off ← NonDetE.liftE (selectExt (fun _ => freeAsidPoolSelect f base) (assignFreeA f base))
      NonDetE.returnOk (wrap (ucast asidRepLen off + base)) : SEMonad Unit α).run σ := by
  unfold assignDecA
  rw [run_bind_okD (run_liftE_stD (m := NonDet.gets _) rfl), ht]
  unfold NonDetE.whenE
  try dsimp only
  rw [if_neg (by simp : some p ≠ (none : Option ObjRef)), ndE_pure_bindD]
  rw [if_neg (show ¬ p ≠ the (some p) from not_not_intro rfl), ndE_pure_bindD]
  rw [run_bind_okD (run_liftE_stD (getPool_runA hk))]

theorem assignDec_fullA {α : Type} (wrap : Asid → α) {p : ObjRef} {base : Asid} {f : AsidPool}
    (ht : asidTable σ (asidHighBitsOf base) = some p) (hk : σ.kheap p = some (.archObj (.asidPool f)))
    (h : assignFreeA f base = ∅) :
    (assignDecA wrap p base).run σ = ({(.error .deleteFirst, σ)}, False) := by
  rw [assignDec_tailA wrap ht hk]
  unfold NonDetE.whenE
  try dsimp only
  rw [if_pos h]
  exact run_bind_errorD (run_throwErrorD _ σ) _

theorem assignDec_memA {α : Type} (wrap : Asid → α) {p : ObjRef} {base : Asid} {f : AsidPool}
    (ht : asidTable σ (asidHighBitsOf base) = some p) (hk : σ.kheap p = some (.archObj (.asidPool f)))
    {off : AsidLowIndex} (h : off ∈ assignFreeA f base) :
    (.ok (wrap (ucast asidRepLen off + base)), σ) ∈ ((assignDecA wrap p base).run σ).1 ∧
      ¬ ((assignDecA wrap p base).run σ).2 := by
  rw [assignDec_tailA wrap ht hk]
  unfold NonDetE.whenE
  try dsimp only
  rw [if_neg (fun he => by rw [he] at h; exact Set.notMem_empty off h), ndE_pure_bindD]
  refine ⟨mem_bindE_okD (mem_liftED (selectExt_memA _ h σ)) (by rfl), ?_⟩
  simp [ExceptT.run_bind, liftE_runD, selectExt, nd_bind_applyD, NonDet.get, NonDet.select, NonDet.assert,
    StateExt.selectSwitch, NonDet.pure, pure, NonDetE.returnOk]
  exact fun _ _ hfail => hfail

end Decode

section Frame
open Fl4ProofsA64.P1.W7.R.ST
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- P1 placement, the heap relation, and the VCPU frame place a pool word off the non-VSpace footprint. -/
theorem JEntA.poolWord_offA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {p i : U64} (hp : p ∈ Z.Pp) (hi : i.val < 512)
    (w : PoolW st H Z.Cs OS s (peAF p i)) :
    ¬ FootA (L := L) { extZA Z with Pp := ∅ } s (peAF p i) := by
  have hpf := E.ap.vs _ (.pool p i hp hi)
  have hfit : (L.ksb s).val + 788736 ≤ 2 ^ 64 := E.sys.ent.ksw
  have hKs (off : U64) (ho : off.val < 788736) : peAF p i ≠ wa (L.ksb s) off := by
    intro e
    have h := w.ks.2
    rw [e, wadd_val (by omega)] at h
    omega
  have hNode (c : U64) (hc : c ∈ Z.Cs) (off : U64) (ho : off.val < 4288) :
      peAF p i ≠ L.nodeAt s c off := by
    intro e
    have h := w.ks.1 c hc
    rw [e, nodeAt_val (E.sq.nodes c hc) ho] at h
    omega
  have hTcb (t : U64) (ht : t ∈ Z.T) (off : U64) (ho : off.val < 4096) : peAF p i ≠ wa t off := by
    rw [← E.tcbs] at ht
    intro e
    have h := hpf.2 t ht
    have hf := (E.sq.tcbs t ht).fits
    simp only [Nat.reducePow] at hf
    rw [e, wadd_val (by omega)] at h
    omega
  have hSc (c : U64) (hc : c ∈ Z.C) (off : U64) (ho : off.val < 128) : peAF p i ≠ wa c off := by
    rw [← E.scs] at hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨q, z, hq, hle, hpg⟩ := E.ptH p (Or.inl hp)
    have hne : q ≠ c := fun e => by rw [e, hb] at hq; cases hq
    have hdis := E.sys.ent.heap.disj q _ c _ hq hb hne
    have hqfit := E.sys.ent.heap.fits q _ hq
    have hcfit := E.sys.ent.heap.fits c _ hb
    have hs : 128 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (E.sys.ent.heap.scmin c _ hb)
    simp only [HKind.bits] at hdis hqfit hcfit
    intro e
    have hv := congrArg UScalar.val e
    rw [peAF_valA (by omega) hi, wadd_val (by omega)] at hv
    omega
  have hSlot (y : U64) (hy : SlotWA Z.th y) (off : U64) (ho : off.val < 32) : peAF p i ≠ wa y off := by
    have hy0 : IsSlotA Z.th y := by
      rcases hy with hy | ⟨q, r, hq, idx, hl, rfl⟩
      · exact hy
      · have hab : AbsSlotA Z.th (specPtr q, idx) := ⟨q, rfl, Or.inl (by rw [hl]; exact hq)⟩
        exact hab.isSlot E.j.1.place
    obtain ⟨q, k, j, hq, hSize, hv, _⟩ := slotW_valA E.j.1.place hy
    have hf := E.j.1.place.fit q k hq
    intro e
    exact w.os y (RS.sub y hy0) (by rw [e, wadd_val (by omega)]; omega)
  intro h
  generalize heq : peAF p i = waddr at h
  cases h with
  | slot y _ hy he =>
    rw [← heq] at he
    rcases he with e | e | e | e
    · have hh := hSlot y hy 0#u64 (by decide)
      exact hh (e.trans (by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp))
    · exact hSlot y hy 8#u64 (by decide) e
    · exact hSlot y hy 16#u64 (by decide) e
    · exact hSlot y hy 24#u64 (by decide) e
  | nslot b h =>
    cases h with
    | node c _ hc he =>
      rw [← heq] at he
      rcases he with h | h | h | h
      · exact hNode c hc _ (by simp [layout.node.CUR_THREAD]) h
      · exact hNode c hc _ (by simp [layout.node.IDLE_THREAD]) h
      · exact hNode c hc _ (by simp [layout.node.CUR_SC]) h
      · exact hNode c hc _ (by simp [layout.node.IDLE_SC]) h
    | cur _ he =>
      rw [← heq] at he
      rcases he with h | h
      · exact hNode _ E.sq.cur _ (by simp [layout.node.SCHED_ACTION]) h
      · exact hNode _ E.sq.cur _ (by simp [layout.node.CUR_TIME]) h
    | tcb t _ ht he =>
      rw [← heq] at he
      rcases he with h | h | h | h | h
      · rw [stA_eq] at h; exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
      · exact hTcb t ht _ (by decide) h
    | sc c hc => exact hSc c hc 24#u64 (by decide) heq
    | vcpu v _ hv he =>
      rw [← heq] at he
      apply E.vsVc _ (.pool p i hp hi)
      rcases he with e | e
      · exact ⟨v, hv, 0#u64, by decide, by decide, e.trans (by
          apply UScalar.eq_of_val_eq; rw [wa_valm]; simp)⟩
      · exact ⟨v, hv, 24#u64, by decide, by decide, e⟩
    | irq j hj =>
      have e := irqWordA_val (kb := L.ksb s) hfit hj
      have h := w.ks.2
      rw [heq, e] at h
      omega
    | cur2 _ he =>
      rw [← heq] at he
      rcases he with e | e
      · exact hNode _ E.sq.cur _ (by simp [layout.node.CONSUMED]) e
      · exact hNode _ E.sq.cur _ (by simp [layout.node.REPROGRAM]) e
    | glob _ he =>
      rw [← heq] at he
      rcases he with e | e
      · exact hKs 8#u64 (by decide) e
      · exact hKs 16#u64 (by decide) e
    | tcb2 t _ ht he =>
      rw [← heq] at he
      rcases he with e | e
      · exact hTcb t ht _ (by decide) e
      · exact hTcb t ht _ (by decide) e
    | sc2 c hc => exact hSc c hc 72#u64 (by decide) heq
    | vs _ he =>
      cases he with
      | asid j hj => exact E.vsLeafA.2.2 p hp i hi (by rw [heq]; exact atAF_asWA hj)
      | pool q _ hq _ => exact Set.notMem_empty q hq
      | pt q _ hq _ => exact Set.notMem_empty q hq
      | high q _ hq _ => exact Set.notMem_empty q hq
    | ext _ he => exact extFoot_emptyE he


set_option maxHeartbeats 1000000 in
/-- The physical and abstract pool writes preserve the joint relation and the existing CDT. -/
theorem assign_write_jointA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J : JAtZAX (L := L) AR Z s2 a σ2 m) (hks : L.ksb s2 = L.ksb s) (hc : L.cpu s2 = L.cpu s)
    {p i word : U64} (hp : p ∈ Z.Pp) (hi : i.val < 512) (w : PoolW st H Z.Cs OS s (peAF p i))
    {f : Fl4SpecA64.AsidPool} (hk : σ2.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hkind : EntKindA Z.S1 Z.Lv Z.X Z.Y word)
    (hzero : L.mem s2 (atAF (L.ksb s2) 0#u64) = p → i ≠ 0#u64)
    (hunmVs : (tagA word = 0 → word ≠ 0#u64 →
        ((∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (untagA word) j)) 0 = false) ∧
        ∀ t, σ2.kheap (specPtr (untagA word)) = some (.archObj (.pageTable t)) →
          ∀ j : U64, j.val < 512 → Fl4SpecA64.ptApply t j.bv = .invalidPTE)) ∧
      (tagA word = 2 →
        ((∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (wa (untagA word) 4096#u64) j)) 0 = false) ∧
        ∀ l1, σ2.kheap (specPtr (untagA word)) = some (.archObj (.ext (.highVSpace l1))) →
          ∀ j : Fin 512, l1 j = .invalidPTE)))
    (hunmS2 : tagA word = 1 →
      ((∀ j : U64, j.val < 1024 → dBitA (L.mem s2 (peAF (untagA word) j)) 0 = false) ∧
      ∀ es, σ2.kheap (specPtr (untagA word)) = some (.archObj (.ext (.stage2Root es))) →
        ∀ j : Fin 1024, es j = .invalidPTE))
    (hact : ActivePoolA (L.mem s2) (L.ksb s2) p) (hold : L.mem s2 (peAF p i) = 0#u64)
    (htabInj : ∀ a b q, σ2.archState.armAsidTable a = some q → σ2.archState.armAsidTable b = some q → a = b)
    (hnoU : ∀ y, IsSlotA Z.th y → ¬ RootUnmA (untagA word) (capAtA (L.mem s2) y))
    (hinst : ¬ RootInstA Z.Pp Z.X (L.mem s2) (L.ksb s2) σ2 (untagA word)) :
    let σ3 := poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))
    let s3 := L.wr s2 (peAF p i) word
    JAtZAX (L := L) AR Z s3 a σ3 m ∧ OSKeep st OS s2 s3 ∧ TyKeepA σ2 σ3 := by
  dsimp only
  have hOff := E.poolWord_offA RS hp hi w
  have hall := FootA.aligned J.1 (fun c hc' off ho hal => by
    rw [nodeAt_ksb hks]; exact bxi_nodes E.sys.ent.bxi c hc' off ho hal) E.scAl E.ap.vcAl
  have hmem : ∀ b, Aligned b → b ≠ peAF p i → L.mem (L.wr s2 (peAF p i) word) b = L.mem s2 b :=
    fun b hb hn => mem_wr_ne' w.al hb hn.symm
  have Hm : SameA (L := L) { extZA Z with Pp := ∅ } s2 (L.wr s2 (peAF p i) word) :=
    ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun b hb => hmem b (hall b
      (FootA.monoA (Z := { extZA Z with Pp := ∅ }) (Z' := Z) rfl rfl
        (fun _ e => e) (fun _ e => e) (fun _ e => e)
        (fun _ e => (Set.notMem_empty _ e).elim) (fun _ e => (Set.notMem_empty _ e).elim)
        (fun _ e => (Set.notMem_empty _ e).elim) (fun _ e => (Set.notMem_empty _ e).elim)
        (fun _ e => (Set.notMem_empty _ e).elim) hb)) (fun e =>
      hOff (e ▸ hb.of_ksA hks.symm hc.symm))⟩
  have hn : ¬ AsW (L.ksb s2) (peAF p i) := by rw [hks]; exact E.vsLeafA.2.2 p hp i hi
  have hVR := J.1.vs.of_storePoolA hp hi hk hkind hzero J.1.ext.ypp hn
    (fun b hb => hmem b (hall b (.nslot b (.vs b hb)))) (L.mem_wr_same w.al) hunmVs
  have pal := Nat.mod_eq_zero_of_dvd (J.1.vs.pal p hp)
  have hExt (b : U64) (hb : ExtFootE Z.X Z.Y Z.T2 b) : b ≠ peAF p i := by
    obtain ⟨q, j, hj, rfl, hq, htype⟩ := hb.pgE J.1.ext J.1.vs.yal
    intro h
    have e := (peAF_injA (Nat.mod_eq_zero_of_dvd hq) pal hj hi h).1
    subst q
    rcases htype with hq' | hq'
    · exact (J.1.ext.pgd p hq').1 (Or.inl hp)
    · exact J.1.ext.ypg p hq' (Or.inl hp)
  have hkh (q : Fl4SpecA64.ObjRef) (hq : q ≠ specPtr p) :
      (poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word))).kheap q = σ2.kheap q := by
    simp [poolSetA, setObjA, Function.update_of_ne hq]
  have hnot (q : Fl4SpecA64.ObjRef) {o : Fl4SpecA64.KernelObject} (hq : σ2.kheap q = some o)
      (hn' : o ≠ .archObj (.asidPool f)) : q ≠ specPtr p :=
    fun e => hn' (Option.some.inj (hq.symm.trans (e ▸ hk)))
  have hVU := VsUniqA.of_assign (mem' := L.mem (L.wr s2 (peAF p i) word))
    (σ' := poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word)))
    J.1.vsu J.1.vs J.1.ext hp hi hk hact hold (J.1.vs.pool_offA J.1.ext.ypp hp hi hn)
    (by simp [poolSetA, setObjA]) (fun q hq => poolSetA_get hq) rfl hkind
    (fun b hb hne => hmem b (hall b (.nslot b (.vs b hb))) hne)
    (fun b hb => hmem b (hall b (.nslot b (.ext b hb))) (hExt b hb))
    (L.mem_wr_same w.al) htabInj (fun h0 hw => (hunmVs.1 h0 hw).1) (fun h2 => (hunmVs.2 h2).1)
    (fun h1 => (hunmS2 h1).1) (fun y hy => Hm.cap (Or.inl hy)) hnoU hinst
  have hER := J.1.ext.of_storePoolE (Lv := Z.Lv) (i := i) hp hk hkind
    (fun b hb => hmem b (hall b (.nslot b (.ext b hb))) (hExt b hb)) hunmS2
  refine ⟨J.of_sameVsA (σ' := poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA word)))
      (P0 := ∅) Hm (by constructor <;> first | rfl | exact DomKeepA.ofKey rfl)
      (fun q r hq => ?_) (fun q hq => ?_) (fun t ht => ?_) (fun c hc' => ?_) (fun v hv => ?_)
      rfl rfl (fun q v h => ?_) (fun q es h => ?_) (fun q l1 h => ?_)
      (fun _ h1 h2 => ⟨h1, h2⟩) (by rw [L.ksb_wr]; exact hVR) hER (by rw [L.ksb_wr]; exact hVU),
    osKeep_tabWriteA E.sys.ent.os (fun ⟨y, hy, ho⟩ => w.os y hy ho) hmem,
    TyKeepA.upd hk (fun _ _ e => by cases e) (fun _ e => by cases e)⟩
  · obtain ⟨cs, he, _, _⟩ := J.1.st.cnode q r hq
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, he, _⟩ := J.1.st.tcb q hq
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, he, _, _⟩ := J.1.sch.tcb t ht
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, n, he, _⟩ := J.1.sch.sc c hc'
    exact hkh _ (hnot _ he (by intro e; cases e))
  · obtain ⟨x, he, _, _⟩ := J.2.1.obj v hv
    exact hkh _ (hnot _ he (by intro e; cases e))
  · by_cases e : q = specPtr p
    · rw [e] at h
      simp [poolSetA, setObjA] at h
    · rwa [hkh q e] at h
  · by_cases e : q = specPtr p
    · rw [e] at h
      simp [poolSetA, setObjA] at h
    · exact J.2.2.1.back q es (by rwa [hkh q e] at h)
  · by_cases e : q = specPtr p
    · rw [e] at h
      simp [poolSetA, setObjA] at h
    · exact J.2.2.2.back q l1 (by rwa [hkh q e] at h)

end Frame


section AssignRoots
open Fl4Spec Fl4SpecA64

/-- An aligned root address leaves the low tag bits free, and stripping the tag recovers the root. -/
theorem assignTagA {root tag : U64} (hr : root.val % 4096 = 0) (ht : tag.val < 4) :
    tagA (root ||| tag) = tag.val ∧ untagA (root ||| tag) = root := by
  have hl := orC_lowA (C := tag.val) hr
  rw [Nat.mod_eq_of_lt (show tag.val < 4096 by omega)] at hl
  have hlo : (root.val ||| tag.val) % 4 = tag.val := by
    rw [← Nat.mod_mod_of_dvd (root.val ||| tag.val) (by decide : 4 ∣ 4096), hl,
      Nat.mod_eq_of_lt ht]
  refine ⟨by rw [tagA, UScalar.val_or, hlo], ?_⟩
  apply UScalar.eq_of_val_eq
  rw [untagA, UScalar.val_and, show (18446744073709551612#u64 : U64).val =
    2 ^ 64 - 1 - (2 ^ 2 - 1) from rfl, nat_and_hiA (root ||| tag).val 2 (root ||| tag).bv.isLt (by decide),
    UScalar.val_or]
  have he : (root.val ||| tag.val) / 4 = root.val / 4 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
    have hn : 2 ≤ j + 2 := by omega
    have hp : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hn
    have hb : tag.val < 2 ^ (j + 2) := lt_of_lt_of_le ht hp
    have ht' : tag.val.testBit (j + 2) = false := Nat.testBit_lt_two_pow hb
    rw [ht', Bool.or_false]
  change 4 * ((root.val ||| tag.val) / 4) = root.val
  rw [he]
  omega

def assignRootCapA (k : ExtRootKind) (root : ObjRef) (m : Option Asid) : ArchCap :=
  match k with
  | .stage1 => .pageTableCap root .vsRootPtT (m.map fun asid => (asid, 0))
  | .stage2 => .ext (.stage2VSpaceCap root m)
  | .high => .ext (.highVSpaceCap root m)

def assignInvA (k : ExtRootKind) (p : ObjRef) (dst : CslotPtr) (asid : Asid) : Fl4ArchInvocation :=
  match k with
  | .stage1 => .spec (.invokeASIDPool (.assign asid p dst))
  | .stage2 | .high => .extVSpace (.assign asid p dst)


private theorem assignNdAssocA {s α β γ : Type} (m : NonDet s α) (f : α → NonDet s β) (g : β → NonDet s γ) :
    ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := by
  funext σ
  apply Prod.ext
  · ext r
    simp only [nd_bind_applyD, Set.mem_setOf_eq]
    aesop
  · simp only [nd_bind_applyD, Set.mem_setOf_eq]
    apply propext
    aesop

private theorem assignEAssocA {s ε α β γ : Type} (m : NonDetE s ε α)
    (f : α → NonDetE s ε β) (g : β → NonDetE s ε γ) :
    ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := by
  change ExceptT.mk ((m.run >>= ExceptT.bindCont f) >>= ExceptT.bindCont g) =
    ExceptT.mk (m.run >>= ExceptT.bindCont fun x => f x >>= g)
  rw [assignNdAssocA]
  congr 1
  congr 1
  funext x
  cases x with
  | error e =>
    change (pure (Except.error e) >>= ExceptT.bindCont g) = _
    rw [nd_pure_bindD]
    rfl
  | ok a => rfl

private theorem liftME_assignDecA {α β : Type} (g : α → β) (wrap : Asid → α) (p : ObjRef) (base : Asid)
    (σ : State Unit) :
    (NonDetE.liftME g (assignDecA wrap p base)).run σ =
      (assignDecA (g ∘ wrap) p base).run σ := by
  unfold assignDecA NonDetE.liftME
  simp only [assignEAssocA, NonDetE.returnOk, ndE_pure_bindD, Function.comp_apply]


theorem specDecodeAssignA (k : ExtRootKind) (calling : Bool) (args : List Data) (xSlot : CapRef)
    (cte dst : CslotPtr) (p root : ObjRef) (base : Asid) (rest : List (Cap × CslotPtr)) (σ : State Unit) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armASIDPoolAssign) args xSlot cte (.asidPoolCap p base)
      ((.archObjectCap (assignRootCapA k root none), dst) :: rest)).run σ =
      (assignDecA (assignInvA k p dst) p base).run σ := by
  have hl : invocationType (specLabelWord (archL .armASIDPoolAssign)) = .archInvocationLabel .armASIDPoolAssign :=
    by rw [invType_specA]; rfl
  cases k with
  | stage1 =>
    have he : archDecodeInvocation (Z := Unit) (specLabelWord (archL .armASIDPoolAssign)) args xSlot cte
        (.asidPoolCap p base) ((.archObjectCap (.pageTableCap root .vsRootPtT none), dst) :: rest) =
        assignDecA (fun asid => .invokeASIDPool (.assign asid p dst)) p base := by
      unfold archDecodeInvocation decodeAsidPoolInvocation assignDecA
      simp only [hl, ↓reduceIte, List.length_cons, Nat.zero_lt_succ, List.getElem?_cons_zero,
        the, ArchCap.acapObj, ArchCap.acapAsidBase, assignFreeA]
      simp only [show ∀ (T : Type) (x : T), (NonDetE.returnOk x : SEMonad Unit T) = pure x from fun _ _ => rfl,
        ndE_pure_bindD]
      rfl
    dsimp only [assignRootCapA, Option.map]
    change (NonDetE.liftME Fl4ArchInvocation.spec _).run σ = _
    rw [he, liftME_assignDecA]
    rfl
  | stage2 =>
    change (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (assignDecA (fun asid => .assign asid p dst) p base)).run σ = _
    rw [liftME_assignDecA]
    rfl
  | high =>
    change (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (assignDecA (fun asid => .assign asid p dst) p base)).run σ = _
    rw [liftME_assignDecA]
    rfl

end AssignRoots

section ConcreteAssign
open Fl4SpecA64
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

def assignMappedA (k : ExtRootKind) (root asid : U64) : capability.Cap :=
  match k with
  | .stage1 => .Pml4 root true asid
  | .stage2 => .Ept root 0#u64 true asid 0#u64
  | .high => .HighVSpace root true asid

def assignTagWordA : ExtRootKind → U64
  | .stage1 => 0#u64
  | .stage2 => 1#u64
  | .high => 2#u64

def assignFl4A (k : ExtRootKind) (s : S) (a : A) (ct x root p base : U64) :
    Result (core.result.Result Unit error.Exc × S × A) := do
  let hi ← base >>> vspace.ASID_LOW_BITS
  let pool ← vspace.asid_table st s hi
  if pool = 0#u64 then
    ok (.Err (.Sys (.FailedLookup false .InvalidRoot)), s, a)
  else if pool != p then
    let r ← error.invalid_cap Unit 0#u64
    ok (r, s, a)
  else
    let i ← vspace.decode_loop1 st s base pool 0#u64
    if i = 512#u64 then
      ok (.Err (.Sys .DeleteFirst), s, a)
    else
      let asid ← lift (wa base i)
      let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
      let s2 ← obj.Slot.set_cap st x s1 (assignMappedA k root asid)
      let off ← (asid &&& 511#u64) * 8#u64
      let s3 ← st.write s2 (wa pool off) (root ||| assignTagWordA k)
      ok (.Ok (), s3, a)


def assignUnmappedA (k : ExtRootKind) (root oldAsid oldVa : U64) : capability.Cap :=
  match k with
  | .stage1 => .Pml4 root false oldAsid
  | .stage2 => .Ept root 0#u64 false oldAsid oldVa
  | .high => .HighVSpace root false oldAsid

/-- **Assigning a root**: the mapped cap is a root-kind cap of `root` only (unmapped ones: none), as the unmapped cap
it replaces (`RootSetA`: the explicit proof the cap-write lemmas ask for a root-kind `c`). -/
theorem RootSetA.assign (k : ExtRootKind) (root oldAsid oldVa asid : U64) :
    RootSetA (assignUnmappedA k root oldAsid oldVa) (assignMappedA k root asid) := by
  cases k
  · refine ⟨fun r hk => ?_, fun r hu => ?_⟩
    · rcases hk with ⟨mp, a, h⟩ | ⟨mp, a, v, h⟩ | ⟨mp, a, h⟩
      · cases h; exact Or.inl ⟨_, _, rfl⟩
      · cases h
      · cases h
    · rcases hu with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h
  · refine ⟨fun r hk => ?_, fun r hu => ?_⟩
    · rcases hk with ⟨mp, a, h⟩ | ⟨mp, a, v, h⟩ | ⟨mp, a, h⟩
      · cases h
      · cases h; exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
      · cases h
    · rcases hu with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h
  · refine ⟨fun r hk => ?_, fun r hu => ?_⟩
    · rcases hk with ⟨mp, a, h⟩ | ⟨mp, a, v, h⟩ | ⟨mp, a, h⟩
      · cases h
      · cases h
      · cases h; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
    · rcases hu with ⟨a, h⟩ | ⟨a, v, h⟩ | ⟨a, h⟩ <;> cases h

theorem decodeAssignRunA (ar : machine.Arch A) (s : S) (a : A) (k : ExtRootKind)
    (root p base oldAsid oldVa : U64) (cte dst : CslotPtr) (length buf : U64) (block call cd fp : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (hex : vspace.extra ex 0#usize = ok (some (cslotAddrA dst)))
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
      (.AsidPool p base) block call cd fp buf ex =
      assignFl4A (st := st) k s a (L.curW s) (cslotAddrA dst) root p base := by
  have h01 : vspace.ROOT_S1 ≠ vspace.ROOT_S2 := by unfold vspace.ROOT_S1 vspace.ROOT_S2; decide
  have h02 : vspace.ROOT_S1 ≠ vspace.ROOT_HIGH := by unfold vspace.ROOT_S1 vspace.ROOT_HIGH; decide
  have h21 : vspace.ROOT_HIGH ≠ vspace.ROOT_S2 := by unfold vspace.ROOT_HIGH vspace.ROOT_S2; decide
  cases k <;> simp only [syscall.decode_invocation, cur_thread_ok, bind_ok, vspace.decode,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hex, capA_eq, hcap, assignUnmappedA, assignFl4A,
    assignMappedA, (assign_searchLoopsA (st := st) s base _ 0#u64).1,
    (assign_searchLoopsA (st := st) s base _ 0#u64).2, h01, h02, h21,
    vspace.ROOT_S1, vspace.ROOT_S2, vspace.ROOT_HIGH, assignTagWordA, lift, bind_tc_ok,
    show (0#u64 : U64) ≠ 1#u64 by decide, show (0#u64 : U64) ≠ 2#u64 by decide,
    show (2#u64 : U64) ≠ 1#u64 by decide]
  rfl

theorem assignCapFactsA (k : ExtRootKind) {root oldAsid oldVa asid : U64}
    (hOld : CapRt.EncWf (assignUnmappedA k root oldAsid oldVa)) (h16 : asid.val < 2 ^ 16) :
    CapRt.EncWf (assignMappedA k root asid) ∧
      CapRelA (assignMappedA k root asid) (.archObjectCap (assignRootCapA k (specPtr root) (some (asidOfA asid)))) ∧
      absCapA (assignUnmappedA k root oldAsid oldVa) = .archObjectCap (assignRootCapA k (specPtr root) none) ∧
      shapeA (assignMappedA k root asid) = shapeA (assignUnmappedA k root oldAsid oldVa) ∧
      CapFinEqA (assignMappedA k root asid) (assignUnmappedA k root oldAsid oldVa) := by
  have hb : asid.val < 2 ^ 20 := by omega
  cases k with
  | stage1 =>
    exact ⟨hOld, ⟨h16, rfl⟩, rfl, rfl,
      ⟨Set.ext fun _ => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩⟩
  | stage2 =>
    exact ⟨⟨hOld.1, by decide, hb, by decide⟩, ⟨⟨rfl, h16⟩, rfl⟩, rfl, rfl,
      ⟨Set.ext fun _ => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩⟩
  | high =>
    exact ⟨hOld, ⟨h16, rfl⟩, rfl, rfl,
      ⟨Set.ext fun _ => by rw [genObjRefs_absA, genObjRefs_absA]; exact Iff.rfl, rfl, rfl, rfl⟩⟩

theorem assignRootWordA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A}
    {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {dst : CslotPtr} (hab : AbsSlotA Z.th dst)
    (k : ExtRootKind) {root oldAsid oldVa : U64} (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa) :
    EntKindA Z.S1 Z.Lv Z.X Z.Y (root ||| assignTagWordA k) ∧
      poolEntA (root ||| assignTagWordA k) = some (.asidPoolVSpace (specPtr root)) := by
  have hok := E.j.capObj (hab.isSlot E.j.1.place)
  change CapObjOkA Z (capA st s (cslotAddrA dst)) at hok
  rw [hcap] at hok
  cases k with
  | stage1 =>
    have ⟨hm, hl⟩ := hok.2.2.2.1 root false oldAsid rfl
    have hn : root ≠ 0#u64 := by
      intro e
      have ⟨q, z, hq, hle, _⟩ := E.ptH root (Or.inr hm)
      have eq : q = 0#u64 := UScalar.eq_of_val_eq (by rw [e] at hle; simpa using hle)
      rw [eq, E.sys.sysl.ly.h0] at hq
      cases hq
    obtain ⟨ht, hu⟩ := assignTagA (tag := assignTagWordA .stage1) (E.j.1.vs.al_mod hm) (by decide)
    have hn' : (root ||| assignTagWordA .stage1) ≠ 0#u64 := fun e =>
      hn (hu.symm.trans (by rw [e]; rfl))
    exact ⟨Or.inr (Or.inl ⟨ht, by rw [hu]; exact hm, by rw [hu]; exact hl⟩), (poolEntA_ne hn').trans (by rw [hu])⟩
  | stage2 =>
    have hm := hok.2.1 root 0#u64 false oldAsid oldVa rfl
    have hr : root.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.j.1.ext.xal root hm))
    obtain ⟨ht, hu⟩ := assignTagA (tag := assignTagWordA .stage2) hr (by decide)
    have hn : (root ||| assignTagWordA .stage2) ≠ 0#u64 := fun e => by rw [e] at ht; contradiction
    exact ⟨Or.inr (Or.inr (Or.inl ⟨ht, by rw [hu]; exact hm⟩)), (poolEntA_ne hn).trans (by rw [hu])⟩
  | high =>
    have hm := hok.2.2.1 root false oldAsid rfl
    have hr : root.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.j.1.vs.yal root hm))
    obtain ⟨ht, hu⟩ := assignTagA (tag := assignTagWordA .high) hr (by decide)
    have hn : (root ||| assignTagWordA .high) ≠ 0#u64 := fun e => by rw [e] at ht; contradiction
    exact ⟨Or.inr (Or.inr (Or.inr ⟨ht, by rw [hu]; exact hm⟩)), (poolEntA_ne hn).trans (by rw [hu])⟩

end ConcreteAssign

section SpecPerform
open Fl4Spec Fl4SpecA64

theorem assignPerformA (k : ExtRootKind) (p root : ObjRef) (dst : CslotPtr) (asid : Asid)
    {σ1 σ2 σ3 : State Unit}
    (hg : (.archObjectCap (assignRootCapA k root none), σ1) ∈ (getCap (Z := Unit) dst σ1).1)
    (hs : ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap (assignRootCapA k root (some asid))) dst σ1).1)
    (hw : ((), σ3) ∈ (storeAsidPoolEntry (Z := Unit) p asid (some (.asidPoolVSpace root)) σ2).1) :
    (.ok ([] : List Data), σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit) (assignInvA k p dst asid)).run σ1).1 := by
  cases k with
  | stage1 =>
    apply mem_liftED
    change (([] : List Data), σ3) ∈
      (archNoReturn (performAsidPoolInvocation (.assign asid p dst)) σ1).1
    unfold archNoReturn
    refine mem_bind_ndD (x := ((), σ3)) ?_ rfl
    unfold performAsidPoolInvocation
    refine mem_bind_ndD hg ?_
    dsimp only [assignRootCapA, Cap.theArchCap, isArchCap, ArchCap.isPageTableCap, ArchCap.acapObj,
      updateMapData, Option.map]
    refine mem_bind_ndD (x := ((), σ1)) (assert_memA rfl σ1) ?_
    rw [nd_pure_bindD]
    refine mem_bind_ndD (x := ((), σ1)) (assert_memA rfl σ1) ?_
    exact mem_bind_ndD hs (by rw [nd_pure_bindD]; exact hw)
  | stage2 =>
    apply mem_archExtA
    unfold performExtVSpace
    refine mem_bind_ndD hg ?_
    exact mem_bind_ndD hs (mem_bind_ndD hw rfl)
  | high =>
    apply mem_archExtA
    unfold performExtVSpace
    refine mem_bind_ndD hg ?_
    exact mem_bind_ndD hs (mem_bind_ndD hw rfl)

end SpecPerform

section Finish
open Fl4Spec Fl4SpecA64
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem assignBankZeroA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {p base hi i : U64} (hbase : CapWfA (.AsidPool p base)) (hhi : hi.val < 128) (hv : hi.val = base.val / 512)
    (hp : p ≠ 0#u64) (hword : L.mem s (atAF (L.ksb s) hi) = p) (hfree : wa base i ≠ 0#u64)
    {s2 : S} {σ2 : State Unit} (R : VsRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y (L.mem s2) (L.ksb s2) σ2)
    (htab : σ2.archState.armAsidTable = σ.archState.armAsidTable)
    (hz : L.mem s2 (atAF (L.ksb s2) 0#u64) = p) : i ≠ 0#u64 := by
  have ht2 := R.table 0#u64 (by decide)
  rw [htab, hz, optPtrA_ne hp] at ht2
  have ht0 := E.j.1.vs.table 0#u64 (by decide)
  rw [ht2] at ht0
  have hh : L.mem s (atAF (L.ksb s) 0#u64) = p := by
    by_cases e : L.mem s (atAF (L.ksb s) 0#u64) = 0#u64
    · rw [e, optPtrA_zero] at ht0
      cases ht0
    · rw [optPtrA_ne e] at ht0
      exact specPtr_inj (Option.some.inj ht0.symm)
  have hh0 := E.poolTable_injA hhi (by decide) hp hword hh
  have hv0 : hi.val = 0 := by rw [hh0]; rfl
  have hal := hbase.2
  have hb : base = 0#u64 := UScalar.eq_of_val_eq (by change base.val = 0; omega)
  intro e
  apply hfree
  rw [hb, e]
  rfl

private theorem assignFinishA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (T : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (k : ExtRootKind) (dst : CslotPtr) (hab : AbsSlotA Z.th dst) {root oldAsid oldVa p base hi i : U64}
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
    (hbase : CapWfA (.AsidPool p base)) (hhi : hi.val < 128) (hv : hi.val = base.val / 512)
    (hp : p ≠ 0#u64) (hword : L.mem s (atAF (L.ksb s) hi) = p)
    (hi512 : i.val < 512) (hfree : wa base i ≠ 0#u64) (hentry : L.mem s (peAF p i) = 0#u64)
    (w : PoolW st H Z.Cs OS s (peAF p i))
    (hpP : p ∈ Z.Pp) {f : AsidPool} (hk : σ.kheap (specPtr p) = some (.archObj (.asidPool f)))
    (hunm : UnmRootAssignA k (L.mem s) σ root) :
    ∃ s' σ' σ1,
      (do
        let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
        let s2 ← obj.Slot.set_cap st (cslotAddrA dst) s1 (assignMappedA k root (wa base i))
        let s3 ← st.write s2 (peAF p i) (root ||| assignTagWordA k)
        ok (.Ok (), s3, a) : Result (core.result.Result Unit error.Exc × S × A)) = ok (.Ok (), s', a) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok ([] : List Data), σ') ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (assignInvA k (specPtr p) dst (asidOfA (wa base i)))).run σ1).1 ∧
      JAtZAX (L := L) AR Z s' a σ' m ∧ TreeA st OS Z.G.chains Z.G.par s' ∧
      (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ') := by
  have hA := hab.isSlot E.j.1.place
  have hos := RS.sub _ hA
  have hOld : CapRt.EncWf (assignUnmappedA k root oldAsid oldVa) :=
    hcap ▸ (CapRt.decodeF_encWf _ _ : CapRt.EncWf (capA st s (cslotAddrA dst)))
  obtain ⟨_, h16, hmask⟩ := assign_sumA hbase hi512
  obtain ⟨hEnc, hrel, habs, hshape, hfin⟩ := assignCapFactsA k hOld h16
  have hOldObj := E.j.capObj hA
  change CapObjOkA Z (capA st s (cslotAddrA dst)) at hOldObj
  rw [hcap] at hOldObj
  have hObj := CapObjOkA.of_shapeA hshape hOldObj (fun _ => by cases k <;> trivial)
  have hUA := UA.of_shapeA hshape (fun h => by cases k <;> cases h)
  have hn1 : assignMappedA k root (wa base i) ≠ .Null := by cases k <;> intro h <;> cases h
  have hn0 : assignUnmappedA k root oldAsid oldVa ≠ .Null := by cases k <;> intro h <;> cases h
  obtain ⟨x, s2, σ2, hx, hrestart, hrestartS, hs, hsS, Hs, hks, R, hcpu, hw2, hJ, Fr⟩ :=
    restart_setcapJA E RS dst hab hos hEnc hrel (by rw [show capAtA (L.mem s) (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa from hcap]; exact RootSetA.assign k root oldAsid oldVa _) (by cases k <;> pt_nr)
  obtain ⟨J, T2⟩ := hJ T hnul hn1 (by rw [hcap]; exact hn0) (by rw [hcap]; exact hUA) hObj
    (PtSrcA.nopt fun _ _ _ _ h => by cases k <;> cases h)
  have htyR := TyKeepA.stUpdA (ts := .restart) hx
  have hk1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr p) = some (.archObj (.asidPool f)) := by
    have hn : specPtr p ≠ σ.curThread := fun e => by rw [e, hx] at hk; cases hk
    simp [stUpdA, setObjA, Function.update_of_ne hn, hk]
  have hk2 := Hs.keep hk1 (fun _ _ e => by cases e) (fun _ e => by cases e)
  obtain ⟨hkind, hent⟩ := assignRootWordA E hab k hcap
  have hzero := assignBankZeroA E hbase hhi hv hp hword hfree R Hs.asid
  have ⟨⟨Rp, Nt, ex, sp, P⟩, Y, hrun, hcur, hvs, hvc, hsub⟩ := RS
  obtain ⟨x', hx', _, _, E1, _, OK1, _, _⟩ := E.restartA P Y hrun hcur hvs hvc
  have exx : x' = x := by rw [hx] at hx'; cases hx'; rfl
  subst x'
  have halN := FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl
  have sA : Aligned (stA (L.curW s)) := by
    rw [stA_eq]; exact field_aligned (E.sq.tcbs _ E.sq.curT) (by simp) (by simp)
  have hOSt := E.stOffA hvc
  have hVsMem : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s2 b = L.mem s b := fun b hb => by
    rw [hw2.2.2 b (halN _ (.vs b hb)) (footN_offA E1 b (.vs b (by rw [L.ksb_wr]; exact hb))),
      mem_wr_ne' sA (halN _ (.vs b hb)) (Ne.symm (hOSt.vs b hb))]
  have hExtMem : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s2 b = L.mem s b := fun b hb => by
    rw [hw2.2.2 b (halN _ (.ext b hb)) (footN_offA E1 b (.ext b hb)),
      mem_wr_ne' sA (halN _ (.ext b hb)) (Ne.symm (hOSt.ext b hb))]
  have hunmVs2 : (tagA (root ||| assignTagWordA k) = 0 → (root ||| assignTagWordA k) ≠ 0#u64 →
      ((∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (untagA (root ||| assignTagWordA k)) j)) 0 = false) ∧
      ∀ t, σ2.kheap (specPtr (untagA (root ||| assignTagWordA k))) = some (.archObj (.pageTable t)) →
        ∀ j : U64, j.val < 512 → ptApply t j.bv = .invalidPTE)) ∧
    (tagA (root ||| assignTagWordA k) = 2 →
      ((∀ j : U64, j.val < 512 → dBitA (L.mem s2 (peAF (wa (untagA (root ||| assignTagWordA k)) 4096#u64) j)) 0 = false) ∧
      ∀ l1, σ2.kheap (specPtr (untagA (root ||| assignTagWordA k))) = some (.archObj (.ext (.highVSpace l1))) →
        ∀ j : Fin 512, l1 j = .invalidPTE)) := by
    cases k with
    | stage1 =>
      have hrootS1 : root ∈ Z.S1 := (hOldObj.2.2.2.1 root false oldAsid rfl).1
      obtain ⟨ht, hu⟩ := assignTagA (tag := assignTagWordA .stage1) (E.j.1.vs.al_mod hrootS1) (by decide)
      obtain ⟨hinv0, t0, hkt0, het0⟩ := hunm
      have hkt2 := Hs.keep (stUpd_keep hx hkt0 (fun _ h => by cases h)) (fun _ _ h => by cases h) (fun _ h => by cases h)
      refine ⟨fun _ _ => ?_, fun ht2 => by rw [ht] at ht2; cases ht2⟩
      rw [hu]
      refine ⟨fun j hj => by rw [hVsMem _ (.pt root j hrootS1 hj)]; exact hinv0 j hj, fun t hkt => ?_⟩
      rw [hkt2] at hkt; cases hkt; exact het0
    | stage2 =>
      have hrootX : root ∈ Z.X := hOldObj.2.1 root 0#u64 false oldAsid oldVa rfl
      have hr : root.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.j.1.ext.xal root hrootX))
      obtain ⟨ht, -⟩ := assignTagA (tag := assignTagWordA .stage2) hr (by decide)
      exact ⟨fun ht0 _ => (by rw [ht] at ht0; cases ht0), fun ht2 => (by rw [ht] at ht2; cases ht2)⟩
    | high =>
      have hrootY : root ∈ Z.Y := hOldObj.2.2.1 root false oldAsid rfl
      have hr : root.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.j.1.vs.yal root hrootY))
      obtain ⟨ht, hu⟩ := assignTagA (tag := assignTagWordA .high) hr (by decide)
      obtain ⟨hinv0, l1, hkl0, hel0⟩ := hunm
      have hkl2 := Hs.keep (stUpd_keep hx hkl0 (fun _ h => by cases h)) (fun _ _ h => by cases h) (fun _ h => by cases h)
      refine ⟨fun ht0 _ => (by rw [ht] at ht0; cases ht0), fun _ => ?_⟩
      rw [hu]
      refine ⟨fun j hj => by rw [hVsMem _ (.high root j hrootY hj)]; exact hinv0 j hj, fun l1' hkl => ?_⟩
      rw [hkl2] at hkl; cases hkl; exact hel0
  have hunmS2' : tagA (root ||| assignTagWordA k) = 1 →
      ((∀ j : U64, j.val < 1024 → dBitA (L.mem s2 (peAF (untagA (root ||| assignTagWordA k)) j)) 0 = false) ∧
      ∀ es, σ2.kheap (specPtr (untagA (root ||| assignTagWordA k))) = some (.archObj (.ext (.stage2Root es))) →
        ∀ j : Fin 1024, es j = .invalidPTE) := by
    cases k with
    | stage1 =>
      have hrootS1 : root ∈ Z.S1 := (hOldObj.2.2.2.1 root false oldAsid rfl).1
      obtain ⟨ht, -⟩ := assignTagA (tag := assignTagWordA .stage1) (E.j.1.vs.al_mod hrootS1) (by decide)
      exact fun ht1 => by rw [ht] at ht1; cases ht1
    | stage2 =>
      have hrootX : root ∈ Z.X := hOldObj.2.1 root 0#u64 false oldAsid oldVa rfl
      have hr : root.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.j.1.ext.xal root hrootX))
      obtain ⟨-, hu⟩ := assignTagA (tag := assignTagWordA .stage2) hr (by decide)
      obtain ⟨hinv0, es0, hke0, hee0⟩ := hunm
      have hke2 := Hs.keep (stUpd_keep hx hke0 (fun _ h => by cases h)) (fun _ _ h => by cases h) (fun _ h => by cases h)
      intro _
      rw [hu]
      refine ⟨fun j hj => by rw [hExtMem _ (rootFootE hrootX (E.j.1.ext.xal root hrootX) hj)]; exact hinv0 j hj,
        fun es hke => ?_⟩
      rw [hke2] at hke; cases hke; exact hee0
    | high =>
      have hrootY : root ∈ Z.Y := hOldObj.2.2.1 root false oldAsid rfl
      have hr : root.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (E.j.1.vs.yal root hrootY))
      obtain ⟨ht, -⟩ := assignTagA (tag := assignTagWordA .high) hr (by decide)
      exact fun ht1 => by rw [ht] at ht1; cases ht1
  have hasidE : σ2.archState.armAsidTable = σ.archState.armAsidTable := Hs.asid
  have hroot4k : root.val % 4096 = 0 := by
    cases k with
    | stage1 => exact E.j.1.vs.al_mod (hOldObj.2.2.2.1 root false oldAsid rfl).1
    | stage2 =>
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192)
        (E.j.1.ext.xal root (hOldObj.2.1 root 0#u64 false oldAsid oldVa rfl)))
    | high =>
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192)
        (E.j.1.vs.yal root (hOldObj.2.2.1 root false oldAsid rfl)))
  have hurt : untagA (root ||| assignTagWordA k) = root :=
    (assignTagA (tag := assignTagWordA k) hroot4k (by cases k <;> decide)).2
  have hcxA : capAtA (L.mem s2) (cslotAddrA dst) = assignMappedA k root (wa base i) := Fr.1
  have hcoA : ∀ y ∈ OS, y ≠ cslotAddrA dst → capAtA (L.mem s2) y = capAtA (L.mem s) y := fun y hy e => ((Fr.2 y hy).1 e)
  have hunmOld : RootUnmA root (capAtA (L.mem s) (cslotAddrA dst)) := by
    have e : capAtA (L.mem s) (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa := hcap
    rw [e]
    cases k
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  obtain ⟨hnI0, hK0⟩ := E.j.1.vsu.rootOnce _ hA root hunmOld
  have hnoU : ∀ y, IsSlotA Z.th y →
      ¬ RootUnmA (untagA (root ||| assignTagWordA k)) (capAtA (L.mem s2) y) := by
    intro y hy hRU
    rw [hurt] at hRU
    by_cases e : y = cslotAddrA dst
    · subst e
      rw [hcxA] at hRU
      cases k <;> simp [RootUnmA, assignMappedA] at hRU
    · have hyO : y ∈ OS := RS.sub _ hy
      have e2 : capAtA (L.mem s2) y = capA st s y := hcoA y hyO e
      rw [e2] at hRU
      exact e (hK0 y hy hRU.kind)
  have hinst : ¬ RootInstA Z.Pp Z.X (L.mem s2) (L.ksb s2) σ2 (untagA (root ||| assignTagWordA k)) := by
    rw [hurt]
    rintro (⟨a, raw, hact, e⟩ | ⟨a, hS⟩)
    · rw [hks] at hact
      exact hnI0 (Or.inl ⟨a, raw, ActiveAsidRootA.of_mem (fun b hb => hVsMem b hb) hact, e⟩)
    · refine hnI0 (Or.inr ⟨a, S2RootOfAsidA.of_spec (σ := σ2) (σ' := σ) hasidE.symm (fun q hq => ?_) hS⟩)
      obtain ⟨g, hkg, -⟩ := E.j.1.vs.pool q hq
      have hn : specPtr q ≠ σ.curThread := fun e => by rw [e, hx] at hkg; cases hkg
      have hk1 : (stUpdA σ σ.curThread x .restart).kheap (specPtr q) = some (.archObj (.asidPool g)) := by
        simp [stUpdA, setObjA, Function.update_of_ne hn, hkg]
      rw [hkg, Hs.keep hk1 (fun _ _ e => by cases e) (fun _ e => by cases e)]
  obtain ⟨J3, OK3, HT3⟩ := assign_write_jointA E RS J hks hcpu hpP hi512 w hk2 hkind hzero hunmVs2 hunmS2'
    ⟨hp, hi, hhi, by rw [hks, hVsMem _ (.asid hi hhi)]; exact hword⟩
    (by rw [hVsMem _ (.pool p i hpP hi512)]; exact hentry)
    (fun a b q h1 h2 => E.tabInj a b q (by rw [← hasidE]; exact h1) (by rw [← hasidE]; exact h2))
    hnoU hinst
  obtain ⟨ac, hg, heq⟩ := getCap_eqA E1.j.1.st hab
  change CapEqA (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA dst)) ac at heq
  rw [OK1.capA hos, hcap] at heq
  have hac : ac = .archObjectCap (assignRootCapA k (specPtr root) none) := by
    rw [← habs]; exact (heq.eq_abs (by cases k <;> simp [assignUnmappedA])).symm
  subst hac
  have hget : (.archObjectCap (assignRootCapA k (specPtr root) none), stUpdA σ σ.curThread x .restart) ∈
      (getCap (Z := Unit) dst (stUpdA σ σ.curThread x .restart)).1 := by rw [hg]; rfl
  have hlo : asidLowBitsOf (asidOfA (wa base i)) = BitVec.ofNat 9 i.val := by
    have hh := congrArg UScalar.val hmask
    rw [and_maskA _ 9 _ rfl] at hh
    exact (asidLo_eqA h16).trans (congrArg (BitVec.ofNat 9) hh)
  have hstore := storePool_runA hk2 (asidOfA (wa base i)) (some (.asidPoolVSpace (specPtr root)))
  rw [hlo] at hstore
  refine ⟨L.wr s2 (peAF p i) (root ||| assignTagWordA k),
    poolSetA σ2 p (Function.update f (BitVec.ofNat 9 i.val) (poolEntA (root ||| assignTagWordA k))),
    _, ?_, hrestartS, assignPerformA k (specPtr p) (specPtr root) dst (asidOfA (wa base i))
      hget hsS (by rw [hstore, hent]; rfl), J3,
    T2.keepO OK3, fun C => ?_⟩
  · rw [hrestart, bind_ok, hs, bind_ok, L.write_eq, bind_ok]
  · exact C.of_slotFrA hsub T (Fr.keepR hos OK3) rfl rfl (fun _ h => h) (fun _ h => h)
      (fun _ _ _ e => by cases k <;> cases e) (by change CapFinEqA _ (capA st s _); rw [hcap]; exact hfin)
      (htyR.trans ((setCap_tyA _ _ _ _ hsS).trans HT3))

end Finish

section AssignRefinement
open Fl4Spec Fl4SpecA64
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

private theorem assignRootRelA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (T : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (k : ExtRootKind) (dst : CslotPtr) (hab : AbsSlotA Z.th dst) {root oldAsid oldVa p base : U64}
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
    (hbase : CapWfA (.AsidPool p base))
    (hunm : UnmRootAssignA k (L.mem s) σ root) :
    assignFl4A (st := st) k s a (L.curW s) (cslotAddrA dst) root p base
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((assignDecA (assignInvA k (specPtr p) dst)
        (specPtr p) (asidOfA base)).run σ) s a res ⦄ := by
  have hb : base.val < 65536 := hbase.1
  obtain ⟨hi, hshr, hv⟩ := shrA base 9#u64 512 (by decide) rfl
  have hhi : hi.val < 128 := by omega
  have hm : hi &&& 127#u64 = hi :=
    UScalar.eq_of_val_eq (by rw [and_maskA _ 7 _ rfl]; exact Nat.mod_eq_of_lt hhi)
  have hread := asid_table_eq (st := st) s hi
  rw [hm] at hread
  have ht := E.j.1.vs.table hi hhi
  rw [hv, ← asidHi_eqA hb] at ht
  change asidTable σ (asidHighBitsOf (asidOfA base)) = _ at ht
  unfold assignFl4A
  rw [asidLowA, hshr, bind_ok, hread, bind_ok]
  by_cases h0 : L.mem s (atAF (L.ksb s) hi) = 0#u64
  · rw [h0, optPtrA_zero] at ht
    rw [if_pos h0, assignDec_noPoolA _ ht]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .failedLookup false .invalidRoot, rfl, Or.inl ⟨rfl, trivial⟩⟩
  rw [if_neg h0]
  rw [optPtrA_ne h0] at ht
  by_cases hq : L.mem s (atAF (L.ksb s) hi) = p
  · have hp : p ≠ 0#u64 := hq ▸ h0
    have hpP : p ∈ Z.Pp := hq ▸ E.j.1.vs.tmem hi hhi h0
    have hactP : ActivePoolA (L.mem s) (L.ksb s) p := ⟨hp, hi, hhi, hq⟩
    rw [hq] at ht
    rw [hq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, hk, hpool0⟩ := E.j.1.vs.pool p hpP
    have hpool := hpool0 hactP
    have hPoolOff := E.poolOff hi
    rw [hread, hq, WP.spec_ok] at hPoolOff
    refine WP.spec_bind (assign_searchA (st := st) s base p) fun i ⟨hiLe, hall, hfree⟩ => ?_
    by_cases he : i = 512#u64
    · rw [if_pos he]
      have hiV : i.val = 512 := by rw [he]; rfl
      rw [assignDec_fullA _ ht hk (assign_free_emptyA hbase hpool (by simpa only [hiV] using hall))]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, .deleteFirst, rfl, Or.inl trivial⟩
    · have hi512 : i.val < 512 := by
        exact Nat.lt_of_le_of_ne hiLe (fun h => he (UScalar.eq_of_val_eq h))
      have ⟨hasid, hentry⟩ := hfree hi512
      obtain ⟨_, _, hmask⟩ := assign_sumA hbase hi512
      have w : PoolW st H Z.Cs OS s (peAF p i) := by
        simpa only [hmask, peAF] using hPoolOff hp (wa base i)
      obtain ⟨s', σ', σ1, hRun, hRestart, hPerf, J, T', C⟩ :=
        assignFinishA E RS T hnul k dst hab hcap hbase hhi hv hp hq hi512 hasid hentry w hpP hk hunm
      have hf := (assign_free_iffA hbase hi512 (hpool i hi512)).2 ⟨hasid, hentry⟩
      have hDec := assignDec_memA (assignInvA k (specPtr p) dst) ht hk hf
      rw [assign_asidA hbase hi512] at hDec
      rw [if_neg he]
      simp only [lift, bind_ok, bind_tc_ok, hmask]
      have hm8 : i * 8#u64 = ok (core.num.U64.wrapping_mul i 8#u64) := by
        apply eq_of_spec_fd
        step as ⟨x, hx⟩
        apply UScalar.eq_of_val_eq
        rw [wm8_valA hi512]
        simpa [Nat.mul_comm] using hx
      simp only [hm8, bind_ok, bind_tc_ok]
      rw [show (do
          let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s2 ← obj.Slot.set_cap st (cslotAddrA dst) s1 (assignMappedA k root (wa base i))
          let s3 ← st.write s2 (wa p (core.num.U64.wrapping_mul i 8#u64)) (root ||| assignTagWordA k)
          ok (.Ok (), s3, a) : Result (core.result.Result Unit error.Exc × S × A)) =
          ok (.Ok (), s', a) from hRun]
      exact (WP.spec_ok _).2 ⟨_, hDec, σ1, hRestart, σ', [], hPerf, Z, rfl, rfl, J, T', C⟩
  · have hq' : (L.mem s (atAF (L.ksb s) hi) != p) = true := bne_iff_ne.2 hq
    rw [if_pos hq', error.invalid_cap, bind_ok,
      assignDec_wrongA _ ht (fun e => hq (specPtr_inj e).symm)]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 0, rfl, Or.inr ⟨0#u64, rfl, rfl⟩⟩


private theorem rejectAssignRunA (ar : machine.Arch A) (p base : U64) (cte : CslotPtr)
    (length buf : U64) (block call cd fp : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    {x : U64} (hex : vspace.extra ex 0#usize = ok (some x)) {c : capability.Cap}
    (hcap : capA st s x = c) (hwf : CapWfA c)
    (hbad : ¬ ∃ k root oldAsid oldVa, c = assignUnmappedA k root oldAsid oldVa) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte) (.AsidPool p base)
      block call cd fp buf ex = ok (.Err (.Sys (.InvalidCapability 1#u64)), s, a) := by
  unfold syscall.decode_invocation vspace.decode
  simp only [cur_thread_ok, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hex, capA_eq, hcap]
  cases c <;> try solve | simp only [error.invalid_cap, bind_ok, bind_tc_ok, ↓reduceIte]
  case Pml4 p mp asid =>
    cases mp
    · exact (hbad ⟨.stage1, p, asid, 0#u64, rfl⟩).elim
    · simp only [error.invalid_cap, bind_ok, bind_tc_ok, ↓reduceIte]
  case Ept p lev mp asid va =>
    have e : lev = 0#u64 := UScalar.eq_of_val_eq hwf.1
    subst lev
    cases mp
    · exact (hbad ⟨.stage2, p, asid, va, rfl⟩).elim
    · simp only [error.invalid_cap, bind_ok, ↓reduceIte]
      rfl
  case HighVSpace p mp asid =>
    cases mp
    · exact (hbad ⟨.high, p, asid, 0#u64, rfl⟩).elim
    · simp only [error.invalid_cap, bind_ok, ↓reduceIte]

private theorem rejectAssignSpecA (calling : Bool) (args : List Data) (xSlot : CapRef) (cte dst : CslotPtr)
    (p : ObjRef) (base : Asid) (rest : List (Cap × CslotPtr)) (σ : State Unit)
    {c : capability.Cap} (hwf : CapWfA c)
    (hbad : ¬ ∃ k root oldAsid oldVa, c = assignUnmappedA k root oldAsid oldVa) :
    (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armASIDPoolAssign) args xSlot cte (.asidPoolCap p base)
      ((absCapA c, dst) :: rest)).run σ = ({(.error (.invalidCapability 1), σ)}, False) := by
  have hl : invocationType (specLabelWord (archL .armASIDPoolAssign)) = .archInvocationLabel .armASIDPoolAssign :=
    by rw [invType_specA]; rfl
  cases c <;> try
    (unfold fl4ArchDecodeInvocation; dsimp only [absCapA]; apply run_liftME_errA
     simp only [archDecodeInvocation, decodeAsidPoolInvocation, hl, ↓reduceIte, List.length_cons, Nat.zero_lt_succ,
       List.getElem?_cons_zero, the]; rfl)

  case Frame p size rights dev mp ept asid va =>
    cases ept
    · change (NonDetE.liftME Fl4ArchInvocation.spec _).run σ = _
      apply run_liftME_errA
      simp only [archDecodeInvocation, decodeAsidPoolInvocation, hl, ↓reduceIte, List.length_cons, Nat.zero_lt_succ,
        List.getElem?_cons_zero, the, absCapA, absFrameE, Bool.false_eq_true]
      rfl
    · change (NonDetE.liftME Fl4ArchInvocation.extVSpace
          (decodeExtAsidPoolAssign (.asidPoolCap _ base) ((absCapA (.Frame p size rights dev mp true asid va), dst) :: rest))).run σ = _
      apply run_liftME_errA
      simp only [decodeExtAsidPoolAssign, absCapA, absFrameE, ↓reduceIte, ExtArchCap.isRoot, Bool.false_eq_true,
        false_and]
      rfl
  case Pml4 p mp asid =>
    cases mp
    · exact (hbad ⟨.stage1, p, asid, 0#u64, rfl⟩).elim
    · unfold fl4ArchDecodeInvocation
      dsimp only [absCapA, mapDataA]
      apply run_liftME_errA
      simp only [archDecodeInvocation, decodeAsidPoolInvocation, hl, ↓reduceIte, List.length_cons, Nat.zero_lt_succ,
        List.getElem?_cons_zero, the]
      rfl
  case Ept p lev mp asid va =>
    cases mp
    · have e : lev = 0#u64 := UScalar.eq_of_val_eq hwf.1
      subst lev
      exact (hbad ⟨.stage2, p, asid, va, rfl⟩).elim
    · change (NonDetE.liftME Fl4ArchInvocation.extVSpace
          (decodeExtAsidPoolAssign (.asidPoolCap _ base) ((absCapA (.Ept p lev true asid va), dst) :: rest))).run σ = _
      apply run_liftME_errA
      simp only [decodeExtAsidPoolAssign, absCapA, asidDataA, ↓reduceIte, ExtArchCap.mapData, Option.some_ne_none, and_false]
      rfl
  case HighVSpace p mp asid =>
    cases mp
    · exact (hbad ⟨.high, p, asid, 0#u64, rfl⟩).elim
    · change (NonDetE.liftME Fl4ArchInvocation.extVSpace
          (decodeExtAsidPoolAssign (.asidPoolCap _ base) ((absCapA (.HighVSpace p true asid), dst) :: rest))).run σ = _
      apply run_liftME_errA
      simp only [decodeExtAsidPoolAssign, absCapA, asidDataA, ↓reduceIte, ExtArchCap.mapData, Option.some_ne_none, and_false]
      rfl

set_option maxHeartbeats 2000000 in
/-- ARMASIDPoolAssign refines l4v for Stage-1, Stage-2 and high-window root caps. -/
theorem decInv_asidPool_assign_jA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (T : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) {p base : U64}
    (hpool : capA st s (cslotAddrA cte) = .AsidPool p base)
    (length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : CapRef) (exs : List (Cap × CslotPtr))
    (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (hAssign : ∀ u ∈ OS, ∀ k root oldAsid oldVa,
      capA st s u = assignUnmappedA k root oldAsid oldVa → UnmRootAssignA k (L.mem s) σ root) :
    syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
      (.AsidPool p base) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((fl4ArchDecodeInvocation (Z := Unit) calling
        (fl4LabelOf fl4_abi.label.ARMASIDPoolAssign.bv) (args.map UScalar.bv) xSlot cte
        (.asidPoolCap (specPtr p) (asidOfA base)) exs).run σ) s a res ⦄ := by
  have hl : fl4LabelOf fl4_abi.label.ARMASIDPoolAssign.bv = archL .armASIDPoolAssign := by
    rw [fl4LabelOf_bvA, Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMASIDPoolAssign.val_eq]
    decide
  rw [hl]
  obtain ⟨_, _, hwf, _⟩ := StateRelA.getAbsA E.j.1.st hab
  change CapWfA (capA st s (cslotAddrA cte)) at hwf
  rw [hpool] at hwf
  have hread := extra0_eqA (exAtA_idx0 ex)
  rcases hex.relS E.j.1.place with ⟨h0, rfl⟩ | ⟨hn, q, idx, rest, hcap0, hq, haddr, hce, rfl⟩
  · rw [h0, if_pos rfl] at hread
    have hRun : syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDPoolAssign length (cslotAddrA cte)
        (.AsidPool p base) block call cd fp buf ex = ok (.Err (.Sys .TruncatedMessage), s, a) := by
      simp only [syscall.decode_invocation, cur_thread_ok, bind_ok, vspace.decode, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hread, error.truncated]
    have hSpec : (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armASIDPoolAssign) (args.map UScalar.bv)
        xSlot cte (.asidPoolCap (specPtr p) (asidOfA base)) []).run σ = ({(.error .truncatedMessage, σ)}, False) := by
      change (NonDetE.liftME Fl4ArchInvocation.spec _).run σ = _
      apply run_liftME_errA
      have hLab : invocationType (specLabelWord (archL .armASIDPoolAssign)) = .archInvocationLabel .armASIDPoolAssign :=
        by rw [invType_specA]; rfl
      simp only [archDecodeInvocation, decodeAsidPoolInvocation, hLab, ↓reduceIte, List.length_nil, Nat.lt_irrefl]
      rfl
    rw [hRun, hSpec]
    exact (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, rfl, Or.inl trivial⟩
  · rw [if_neg hn, haddr] at hread
    rw [haddr] at hce
    let dst : CslotPtr := (specPtr q, idx)
    have hd : AbsSlotA Z.th dst := ⟨q, rfl, Or.inl hq⟩
    change CapEqA (capA st s (cslotAddrA dst)) hcap0 at hce
    by_cases hg : ∃ k root oldAsid oldVa, capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa
    · obtain ⟨k, root, oldAsid, oldVa, he⟩ := hg
      have hceq : hcap0 = absCapA (assignUnmappedA k root oldAsid oldVa) := by
        rw [he] at hce; exact (hce.eq_abs (by cases k <;> simp [assignUnmappedA])).symm
      subst hceq
      have ha : absCapA (assignUnmappedA k root oldAsid oldVa) =
          .archObjectCap (assignRootCapA k (specPtr root) none) := by cases k <;> rfl
      rw [decodeAssignRunA ar s a k root p base oldAsid oldVa cte dst length buf block call cd fp ex hread he,
        ha, specDecodeAssignA]
      exact assignRootRelA E RS T hnul k dst hd he hwf
        (hAssign (cslotAddrA dst) (RS.sub _ (hd.isSlot E.j.1.place)) k root oldAsid oldVa he)
    · obtain ⟨_, _, hw, _⟩ := StateRelA.getAbsA E.j.1.st hd
      change CapWfA (capA st s (cslotAddrA dst)) at hw
      rw [rejectAssignRunA ar p base cte length buf block call cd fp ex hread rfl hw hg]
      have hSpec : (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armASIDPoolAssign) (args.map UScalar.bv)
          xSlot cte (.asidPoolCap (specPtr p) (asidOfA base)) ((hcap0, dst) :: rest)).run σ =
          ({(.error (.invalidCapability 1), σ)}, False) := by
        by_cases hpt : ∃ pt asid va, capA st s (cslotAddrA dst) = .PageTable pt true asid va
        · obtain ⟨pt, asid, va, hpt⟩ := hpt
          rw [hpt] at hce
          obtain ⟨asid', va', rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hce
          have hl : invocationType (specLabelWord (archL .armASIDPoolAssign)) = .archInvocationLabel .armASIDPoolAssign :=
            by rw [invType_specA]; rfl
          unfold fl4ArchDecodeInvocation
          apply run_liftME_errA
          simp only [archDecodeInvocation, decodeAsidPoolInvocation, hl, ↓reduceIte, List.length_cons, Nat.zero_lt_succ,
            List.getElem?_cons_zero, the]
          rfl
        · have hceq : hcap0 = absCapA (capA st s (cslotAddrA dst)) :=
            (hce.eq_abs (fun pt asid va h => hpt ⟨pt, asid, va, h⟩)).symm
          subst hceq
          exact rejectAssignSpecA calling (args.map UScalar.bv) xSlot cte dst _ _ rest σ hw hg
      rw [hSpec]
      exact (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, rfl, Or.inr ⟨1#u64, rfl, rfl⟩⟩


/-- The ASID-pool cap kind, including Assign and the illegal-label fallthrough. -/
theorem decInv_asidPool_jA (ar : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (T : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) {p base : U64}
    (hpool : capA st s (cslotAddrA cte) = .AsidPool p base)
    (lbl length buf : U64) (block call cd fp calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (xSlot : CapRef) (exs : List (Cap × CslotPtr))
    (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (hAssign : lbl = fl4_abi.label.ARMASIDPoolAssign → ∀ u ∈ OS, ∀ k root oldAsid oldVa,
      capA st s u = assignUnmappedA k root oldAsid oldVa → UnmRootAssignA k (L.mem s) σ root) :
    syscall.decode_invocation st ar s a lbl length (cslotAddrA cte) (.AsidPool p base) block call cd fp buf ex
      ⦃ res => VsTopPostA (L := L) AR Z OS m σ ((fl4ArchDecodeInvocation (Z := Unit) calling
        (fl4LabelOf lbl.bv) (args.map UScalar.bv) xSlot cte (.asidPoolCap (specPtr p) (asidOfA base)) exs).run σ)
        s a res ⦄ := by
  by_cases he : lbl = fl4_abi.label.ARMASIDPoolAssign
  · subst lbl
    exact decInv_asidPool_assign_jA ar E RS T hnul cte hab hpool length buf block call cd fp calling ex args xSlot exs hex (hAssign rfl)
  · exact decInv_asidPool_other_jA ar cte p base lbl length buf block call cd fp calling ex args xSlot exs he

end AssignRefinement

end

end Fl4ProofsA64.P3
