/-
P3 (line mmuAD, gen 42b35): **`VmEptState` across the drop of a childless RAM untyped's region** — the Architect's
ruling (2026-11-29 02:18Z) item 2: `X' = XOff X p sb` (the tables of `X` off the region), `XL` kept, `V` kept.

The drop (P3/UtDropJ2's `JAtZB.dropA`) keeps FL4's state and detypes the spec's region (`SDrop`); the typed heap is
restricted (`restrictTh`), the ghost tree kept, P1's heap without the region's objects. What keeps each VM fact:

* **Capped objects are off the region** (`JAtZB.dropOff`, from P3/UntypedReset's `meet_reset`: a physical cap of an
  MDB slot whose base meets the region of an untyped cap without descendants is untyped or that cap): a `Thread`
  cap's TCB (so every bound VCPU's TCB, `VcpuCore.tcap`), an `Ept` cap's table (so the tables of every `Ept` slot cap,
  every tagged root, `EptNamed.root`, and every table a walk reaches, `EptNamed.ex` with **`GPath.ofReach`**); a
  VCPU of `V` by P3/VirtResetV's `vcpu_out_of_reset` from `VcpuCore.vcap`. A spec object off the region misses it
  (`JAtZB.specOff`), so a table of `X` whose address is off the region is in `XOff X p sb`.
* **MDB slots are slots of the restricted heap** (`UtCapP3.ns`: no MDB slot in the region of a childless cap).
* **`GPath.ofReach`**: every table a walk reaches from a tagged root (`ReflTransGen GStep`, the form `EptWalk` reads)
  is on a walk path (`GPath`, the form `EptNamed` reads) at some guest address below `2^47` (the address bits are the
  walked indices; the root's index is below 256, `GWalkE`).

Here: `XOff`, `mmu_div_add_small`, `gIdx_ofNat`, **`GPath.ofReach`**, `baseF_threadV`, `baseF_eptV`,
**`JAtZB.dropOff`**, **`VcpuCore.drop`**, **`EptCore.drop`**, **`VmEptState.drop`** (`JAtZB.dropA` with the two).

Gen 42b36 (the ruling's item 2, the device drop): **`DropOff`** (`JAtZB.dropOff`'s conclusion, named),
**`VcpuCore.dropR`** / **`EptCore.dropR`** (the bodies of `VcpuCore.drop` / `EptCore.drop` from `DropOff`, any device
flag; the two are now corollaries, statements unchanged), **`JAtZB.dropOffD`** (the device region facts, from
P3/UtDevDrop's `JAtZB.devOff` and `meet_reset`), **`VmEptState.dropD`** (`JAtZB.dropAD` with the two).

No named premise. No `sorry`; only the three standard axioms. New file only; no existing statement changed.
-/
import Fl4Proofs.P3.RetVmReset
import Fl4Proofs.P3.EptTableMap
import Fl4Proofs.P3.EptLookup
import Fl4Proofs.P3.EptUnmapCore
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-- **The tables of `X` off the region `[p, p + 2^sb)`** (the ruling's `X'`). -/
def XOff (X : Set U64) (p sb : U64) : Set U64 := {t | t ∈ X ∧ (t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val)}

/-! ## Walk paths of reachable tables -/

theorem mmu_div_add_small {g x l c : Nat} (hg : g % 2 ^ l = 0) (hx : x < 2 ^ l) (hc : l ≤ c) :
    (g + x) / 2 ^ c = g / 2 ^ c := by
  have h2 : 2 ^ c = 2 ^ l * 2 ^ (c - l) := by rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨q, rfl⟩ : 2 ^ l ∣ g := Nat.dvd_of_mod_eq_zero hg
  rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos l),
    Nat.div_eq_of_lt hx, Nat.add_zero, Nat.mul_div_cancel_left q (Nat.two_pow_pos l)]

theorem gIdx_ofNat {g : Nat} (hg : g < 2 ^ 64) (c : Nat) :
    (Fl4Spec.guestIndex (BitVec.ofNat 64 g) c).toNat = g / 2 ^ c % 512 := by
  unfold Fl4Spec.guestIndex
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by norm_num)).trans_le (by norm_num))

/-- **A table reached by walk steps from a tagged root is on a walk path** (module docstring). -/
theorem GPath.ofReach {σ : Fl4Spec.State Unit} (hW : EptWalk σ) {hi : Fl4Spec.AsidHighIndex}
    {lo : Fl4Spec.AsidLowIndex} {e : Fl4Spec.ObjRef} (hp : PoolAt σ hi lo e) (h1 : e &&& 1 = 1)
    (h0 : ∃ es, σ.kheap (Fl4Spec.asidEntryRoot e) = some (.archObj (.ept 0 es))) {t : Fl4Spec.ObjRef}
    (ht : Relation.ReflTransGen (GStep σ) (Fl4Spec.asidEntryRoot e) t) :
    ∃ (l g : Nat), g < 2 ^ 47 ∧ ((l = 0 ∧ g = 0) ∨ ((l = 39 ∨ l = 30 ∨ l = 21) ∧ g % 2 ^ l = 0)) ∧
      GPath σ hi lo (BitVec.ofNat 64 g) l t ∧ ∃ es, σ.kheap t = some (.archObj (.ept l es)) := by
  induction ht with
  | refl => exact ⟨0, 0, by norm_num, Or.inl ⟨rfl, rfl⟩, .root hp h1, h0⟩
  | @tail b _ hr hst ih =>
    obtain ⟨l, g, hg, hinv, hP, es, hk⟩ := ih
    obtain ⟨l', es', i, hk', hwe, rfl⟩ := hst
    rw [hk] at hk'
    cases hk'
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hwe.1
    obtain ⟨es2, hk2⟩ := hW e hp.guest h1 _ hr l es i hk hwe c hc
    have hi9 : i.toNat < 512 := i.isLt
    have hg64 : g < 2 ^ 64 := by simp only [Nat.reducePow] at hg ⊢; omega
    -- the new address: the walked index at the child's shift
    have key : ∀ g' : Nat, g' < 2 ^ 47 → g' / 2 ^ c % 512 = i.toNat →
        GPath σ hi lo (BitVec.ofNat 64 g') l b →
        GPath σ hi lo (BitVec.ofNat 64 g') c (Fl4Spec.ptrFromPAddr (es i &&& Fl4Spec.guestPteAddress)) := by
      intro g' hg' hix hP'
      have hidx : Fl4Spec.guestIndex (BitVec.ofNat 64 g') c = i :=
        BitVec.eq_of_toNat_eq (by rw [gIdx_ofNat (by simp only [Nat.reducePow] at hg' ⊢; omega) c]; exact hix)
      have h := GPath.step hP' hk hc (by rw [hidx]; exact hwe)
      rw [hidx] at h
      exact h
    rcases eptChild_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- the root: `g = 0`, index below 256
      obtain ⟨-, rfl⟩ : 0 = 0 ∧ g = 0 := hinv.resolve_right (by rintro ⟨h | h | h, -⟩ <;> omega)
      have h256 : i.toNat < 256 := hwe.2.1.resolve_left (by simp)
      refine ⟨39, i.toNat * 2 ^ 39, by simp only [Nat.reducePow]; omega,
        Or.inr ⟨Or.inl rfl, by simp only [Nat.reducePow]; omega⟩, key _ (by simp only [Nat.reducePow]; omega)
          (by simp only [Nat.reducePow]; omega)
          (hP.congr (m := 40) (Or.inl rfl) fun c' _ h40 h39 => absurd h39 (by omega)), es2, hk2⟩
    · obtain ⟨-, hm⟩ := hinv.resolve_left (by rintro ⟨h, -⟩; omega)
      have hx : i.toNat * 2 ^ 30 < 2 ^ 39 := by simp only [Nat.reducePow]; omega
      refine ⟨30, g + i.toNat * 2 ^ 30, by simp only [Nat.reducePow] at hm hg ⊢; omega,
        Or.inr ⟨Or.inr (Or.inl rfl), by simp only [Nat.reducePow] at hm ⊢; omega⟩, key _ (by simp only [Nat.reducePow] at hm hg ⊢; omega)
          (by simp only [Nat.reducePow] at hm ⊢; omega)
          (hP.congr (m := 39) (Or.inr le_rfl) fun c' _ hlc _ => BitVec.eq_of_toNat_eq (by
            rw [gIdx_ofNat hg64, gIdx_ofNat (by simp only [Nat.reducePow] at hm hg ⊢; omega),
              mmu_div_add_small hm hx hlc])), es2, hk2⟩
    · obtain ⟨-, hm⟩ := hinv.resolve_left (by rintro ⟨h, -⟩; omega)
      have hx : i.toNat * 2 ^ 21 < 2 ^ 30 := by simp only [Nat.reducePow]; omega
      refine ⟨21, g + i.toNat * 2 ^ 21, by simp only [Nat.reducePow] at hm hg ⊢; omega,
        Or.inr ⟨Or.inr (Or.inr rfl), by simp only [Nat.reducePow] at hm ⊢; omega⟩, key _ (by simp only [Nat.reducePow] at hm hg ⊢; omega)
          (by simp only [Nat.reducePow] at hm ⊢; omega)
          (hP.congr (m := 30) (Or.inr le_rfl) fun c' _ hlc _ => BitVec.eq_of_toNat_eq (by
            rw [gIdx_ofNat hg64, gIdx_ofNat (by simp only [Nat.reducePow] at hm hg ⊢; omega),
              mmu_div_add_small hm hx hlc])), es2, hk2⟩

theorem baseF_threadV (t : U64) : baseF (.Thread t) = t.val := by unfold baseF; rw [ptrF_thread]

theorem baseF_eptV (q l a v : U64) (m : Bool) : baseF (.Ept q l m a v) = q.val := by unfold baseF; rw [ptrF_ept]

/-! ## The drop's region facts -/

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

/-- **The drop's region facts** (gen 42b36: `JAtZB.dropOff`'s conclusion, named so that the RAM and the device drop
share `VcpuCore.dropR` / `EptCore.dropR`): the bounds, the non-null slots kept by the restricted heap, the base of a
physical non-untyped slot cap off the region, and a spec object off the region at an address off it. -/
abbrev DropOff (th : TypedHeap) (m : U64 → U64) (σ : Fl4Spec.State Unit) (p sb : U64) : Prop :=
  sb.val < 64 ∧ p.val + 2 ^ sb.val ≤ 2 ^ 64 ∧
    (∀ y, IsSlot th y → capV m y ≠ .Null → IsSlot (restrictTh th p.val (p.val + 2 ^ sb.val)) y) ∧
    (∀ y, IsSlot th y → ∀ c, capV m y = c → c ≠ .Null → physF c = true → isUt c = false →
      ¬ (p.val ≤ baseF c ∧ baseF c < p.val + 2 ^ sb.val)) ∧
    (∀ o ko, σ.kheap o = some ko → ¬ RgOf p sb o →
      o.toNat + 2 ^ Fl4Spec.objBits ko ≤ p.val ∨ p.val + 2 ^ sb.val ≤ o.toNat)

/-- **The region facts of the drop at a childless RAM untyped cap** (module docstring): the bounds, the MDB slots
kept by the restricted heap, the base of a physical non-untyped slot cap off the region, and a spec object off the
region at an address off it. -/
theorem JAtZB.dropOff (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {sl : Fl4Spec.CslotPtr}
    (hsl : AbsSlot Z.th sl) {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi false))
    (hnc : ¬ ∃ y, σ.cdt y = some sl) :
    sb.val < 64 ∧ p.val + 2 ^ sb.val ≤ 2 ^ 64 ∧
    (∀ y, IsSlot Z.th y → capV (L.mem s) y ≠ .Null → IsSlot (restrictTh Z.th p.val (p.val + 2 ^ sb.val)) y) ∧
    (∀ y, IsSlot Z.th y → ∀ c, capV (L.mem s) y = c → c ≠ .Null → physF c = true → isUt c = false →
      ¬ (p.val ≤ baseF c ∧ baseF c < p.val + 2 ^ sb.val)) ∧
    (∀ o ko, σ.kheap o = some ko → ¬ RgOf p sb o →
      o.toNat + 2 ^ Fl4Spec.objBits ko ≤ p.val ∨ p.val + 2 ^ sb.val ≤ o.toNat) := by
  have U := J.utc sl p sb fi false hsl hcap rfl
  have hsb : sb.val < 64 := capAt_untyped_inv hcap
  have hfit := U.pfit
  obtain ⟨hPl, ⟨-, -, hML, hC, hI⟩, -⟩ := J.xtop.rel
  have hx : cslotAddr sl ∈ Z.G.chains.flatten := (hML.members _).2 ⟨hsl.isSlot, _, hcap, by simp⟩
  have hcx : capV (L.mem s) (cslotAddr sl) = .Untyped p sb fi false := capV_of_capAt hcap
  have hnd : ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr sl) := fun y =>
    Mdb.not_desc_of_no_child fun z hz => hnc ((hC.has_child_iff hPl hsl).2 ⟨z, hz⟩)
  refine ⟨hsb, hfit, fun y hy hn => ?_, fun y hy c hc hn hp hu => ?_,
    fun o ko hk ho => J.specOff hsb hfit hx hcx U.fiLe hk ho⟩
  · exact IsSlot.restrict hPl U.nostr hy (U.ns hnc y ((hML.members y).2 ⟨hy, _, capAt_capV _ y, hn⟩))
  · rintro ⟨h1, h2⟩
    subst hc
    have hym : y ∈ Z.G.chains.flatten := (hML.members y).2 ⟨hy, _, capAt_capV _ y, hn⟩
    rcases meet_reset hML hI J.ut hx hcx hnd hym hp h1 h2 with e | e
    · rw [e, hcx] at hu; simp [isUt] at hu
    · rw [hu] at e; cases e

/-- **The region facts of the drop at a childless device untyped cap** (gen 42b36, the ruling's item 2): as
`JAtZB.dropOff`, the bounds, the typed heap's straddling, the MDB slots and the spec objects from `DevApart` /
`DevFreeT` (P3/UtDevDrop's `JAtZB.devOff`). -/
theorem JAtZB.dropOffD (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {sl : Fl4Spec.CslotPtr}
    (hsl : AbsSlot Z.th sl) {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi true))
    (hnc : ¬ ∃ y, σ.cdt y = some sl) (hDA : DevApart (L := L) Z.th H Z.G Cs s) (hDF : DevFreeT (L.mem s) Z.G σ) :
    DropOff Z.th (L.mem s) σ p sb := by
  obtain ⟨hsb, hfit, hN, hns, hSO⟩ := J.devOff hsl hcap hDA hDF
  obtain ⟨hPl, ⟨-, -, hML, hC, hI⟩, -⟩ := J.xtop.rel
  have hx : cslotAddr sl ∈ Z.G.chains.flatten := (hML.members _).2 ⟨hsl.isSlot, _, hcap, by simp⟩
  have hcx : capV (L.mem s) (cslotAddr sl) = .Untyped p sb fi true := capV_of_capAt hcap
  have hnd : ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr sl) := fun y =>
    Mdb.not_desc_of_no_child fun z hz => hnc ((hC.has_child_iff hPl hsl).2 ⟨z, hz⟩)
  refine ⟨hsb, hfit, fun y hy hn => ?_, fun y hy c hc hn hp hu => ?_, hSO⟩
  · exact IsSlot.restrict hPl hN hy (hns y ((hML.members y).2 ⟨hy, _, capAt_capV _ y, hn⟩))
  · rintro ⟨h1, h2⟩
    subst hc
    have hym : y ∈ Z.G.chains.flatten := (hML.members y).2 ⟨hy, _, capAt_capV _ y, hn⟩
    rcases meet_reset hML hI J.ut hx hcx hnd hym hp h1 h2 with e | e
    · rw [e, hcx] at hu; simp [isUt] at hu
    · rw [hu] at e; cases e

/-! ## `VcpuCore` across the drop -/

open Classical in
set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across the drop, from the region facts** (gen 42b36: `VcpuCore.drop`'s body, the source RAM or device,
the region facts `DropOff` given). -/
theorem VcpuCore.dropR (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {sl : Fl4Spec.CslotPtr} (hsl : AbsSlot Z.th sl) {p sb fi : U64} {d : Bool}
    (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi d)) (hnc : ¬ ∃ y, σ.cdt y = some sl)
    (hO : DropOff Z.th (L.mem s) σ p sb) {σ' : Fl4Spec.State Unit} (hD : SDrop (RgOf p sb) σ σ') :
    VcpuCore (L := L) V ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
      (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) s σ' := by
  obtain ⟨hsb, hfit, hkeep, hbase, -⟩ := hO
  obtain ⟨hPl, ⟨-, -, hML, hC, hI⟩, -⟩ := J.xtop.rel
  have hx : cslotAddr sl ∈ Z.G.chains.flatten := (hML.members _).2 ⟨hsl.isSlot, _, hcap, by simp⟩
  have hcx : capV (L.mem s) (cslotAddr sl) = .Untyped p sb fi d := capV_of_capAt hcap
  have hnd : ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr sl) := fun y =>
    Mdb.not_desc_of_no_child fun z hz => hnc ((hC.has_child_iff hPl hsl).2 ⟨z, hz⟩)
  have Ly := J.jvLay C.vm
  set lo := p.val
  set hi := p.val + 2 ^ sb.val
  -- the VCPUs and the bound TCBs off the region
  have vOff : ∀ v ∈ V, v.val + 32768 ≤ lo ∨ hi ≤ v.val :=
    VirtResetV.vcpu_out_of_reset J.ut hI (C.vcap.toG hML) (fun v hv => (Ly.vfit v hv).2) hx hcx hnd
  have vNR : ∀ v ∈ V, ¬ RgOf p sb v.bv := fun v hv h => by
    have := (rgOf_iff hsb hfit v).1 h
    rcases vOff v hv with h' | h' <;> omega
  have tOff : ∀ v ∈ V, L.mem s (vTcbA v) ≠ 0#u64 → ¬ (lo ≤ (L.mem s (vTcbA v)).val ∧ (L.mem s (vTcbA v)).val < hi) :=
    fun v hv hn => by
      obtain ⟨y, hy, hc⟩ := C.tcap v hv hn
      have h := hbase y hy _ hc (fun h => by cases h) (physF_thread _) rfl
      rwa [baseF_threadV] at h
  have hJW : ∀ b, JW V (restrictTh Z.th lo hi) b → JW V Z.th b := by
    rintro b (⟨y, hy, hb⟩ | ⟨t, ht, hb⟩ | hb)
    · exact Or.inl ⟨y, hy.of_restrict, hb⟩
    · exact Or.inr (Or.inl ⟨t, (restrictTh_some ht).1, hb⟩)
    · exact Or.inr (Or.inr hb)
  have hSW : ∀ b, SW (restrictTh Z.th lo hi) b → SW Z.th b := fun b ⟨t, ht, hb⟩ => ⟨t, (restrictTh_some ht).1, hb⟩
  have hTT : thTcb (restrictTh Z.th lo hi) = restrictTh (thTcb Z.th) lo hi := by
    funext q; unfold thTcb restrictTh; by_cases h : lo ≤ q.val ∧ q.val < hi <;> simp [h]
  have E0 := C.extv
  refine ⟨⟨fun y hy => E0.cap y hy.of_restrict, fun t ht => E0.bnd t (restrictTh_some ht).1, fun v hv => ?_, E0.nz⟩,
    fun q vs hq => C.vo q vs (hD.back hq).2,
    fun v hv vs hk => C.vr v hv vs (by rw [← hD.kout _ (vNR v hv)]; exact hk),
    fun y hy => C.noIoTcb y (by
      have hy' : IsSlot (thTcb (restrictTh Z.th lo hi)) y := hy
      rw [hTT] at hy'; exact hy'.of_restrict),
    C.rngOne, fun t ht => C.rvm t (restrictTh_some ht).1,
    ⟨fun v hv => by rw [hD.kout _ (vNR v hv)]; exact C.vm.spec v hv, fun v hv => ?_, C.vm.ks,
      fun v hv o ko hk hne => C.vm.sep v hv o ko (hD.back hk).2 hne⟩,
    ⟨C.vl.lst, C.vl.hd.1, fun h => C.vl.hd.2.1 (hJW _ h), fun h => C.vl.hd.2.2 (hSW _ h)⟩,
    fun v hv => by
      obtain ⟨vs, hk, h⟩ := C.vb v hv
      exact ⟨vs, by rw [hD.kout _ (vNR v hv)]; exact hk, h⟩,
    fun v hv => by
      obtain ⟨y, hy, hc⟩ := C.vcap v hv
      exact ⟨y, hkeep y hy (by rw [hc]; exact fun h => by cases h), hc⟩,
    fun v hv hn => by
      obtain ⟨y, hy, hc⟩ := C.tcap v hv hn
      exact ⟨y, hkeep y hy (by rw [hc]; exact fun h => by cases h), hc⟩⟩
  · rcases E0.back v hv with h | ⟨h1, h2⟩
    · exact Or.inl h
    · by_cases h0 : L.mem s (vTcbA v) = 0#u64
      · exact Or.inl h0
      · exact Or.inr ⟨by show restrictTh Z.th lo hi _ = _; rw [restrictTh_out (tOff v hv h0)]; exact h1, h2⟩
  · rw [P1.Heap.drop_of_not]
    · exact C.vm.heap v hv
    · unfold P1.RegionD
      rw [C.vm.heap v hv]
      unfold P1.MeetsR
      simp only [Option.elim, P1.HKind.bits, Nat.reducePow]
      rcases vOff v hv with h | h <;> omega

/-- **`VcpuCore` across the drop** (module docstring): `V` kept; the VCPUs (`vcap`) and the bound TCBs (`tcap`) are
off the region, the slots of their caps kept (gen 42b36: by `VcpuCore.dropR`). -/
theorem VcpuCore.drop (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {sl : Fl4Spec.CslotPtr} (hsl : AbsSlot Z.th sl) {p sb fi : U64}
    (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi false)) (hnc : ¬ ∃ y, σ.cdt y = some sl)
    {σ' : Fl4Spec.State Unit} (hD : SDrop (RgOf p sb) σ σ') :
    VcpuCore (L := L) V ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
      (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) s σ' :=
  C.dropR J hsl hcap hnc (J.dropOff hsl hcap hnc) hD

/-! ## `EptCore` across the drop -/

set_option maxHeartbeats 4000000 in
/-- **`EptCore` across the drop, from the region facts** (gen 42b36: `EptCore.drop`'s body, `DropOff` given). -/
theorem EptCore.dropR (C : EptCore (L := L) X XL Z.th s σ) {p sb : U64} (hO : DropOff Z.th (L.mem s) σ p sb)
    {σ' : Fl4Spec.State Unit} (hD : SDrop (RgOf p sb) σ σ') (harch : σ'.archState = σ.archState) :
    EptCore (L := L) (XOff X p sb) XL (restrictTh Z.th p.val (p.val + 2 ^ sb.val)) s σ' := by
  obtain ⟨hsb, hfit, hkeep, hbase, hso⟩ := hO
  set lo := p.val
  set hi := p.val + 2 ^ sb.val
  -- a table of `X` at an address off the region is in `XOff`
  have hxk : ∀ t ∈ X, ¬ RgOf p sb t.bv → t ∈ XOff X p sb := fun t ht hr => by
    obtain ⟨es, hk, -⟩ := C.rel.obj t ht
    have h := hso _ _ hk hr
    rw [ept_bits] at h
    exact ⟨ht, by simp only [Nat.reducePow] at h; exact h⟩
  -- an `Ept` slot cap's table is off the region
  have eOff : ∀ y, IsSlot Z.th y → ∀ q l (mm : Bool) a v, capV (L.mem s) y = .Ept q l mm a v →
      ¬ RgOf p sb q.bv := fun y hy q l mm a v hc hr => by
    have h := hbase y hy _ hc (fun h => by cases h) (physF_ept _ _ _ _ _) rfl
    rw [baseF_eptV] at h
    exact h ((rgOf_iff hsb hfit q).1 hr)
  have eX : ∀ y, IsSlot Z.th y → ∀ q l (mm : Bool) a v, capV (L.mem s) y = .Ept q l mm a v →
      q ∈ XOff X p sb := fun y hy q l mm a v hc => by
    have h := C.exte.cap y hy
    rw [hc] at h
    exact hxk q h (eOff y hy q l mm a v hc)
  have ne : ∀ (q l : U64) (mm : Bool) (a v : U64), (capability.Cap.Ept q l mm a v) ≠ .Null := fun _ _ _ _ _ h => by
    cases h
  have hpool : ∀ hi lo e, PoolAt σ' hi lo e → PoolAt σ hi lo e := fun _ _ _ ⟨p0, f, h1, h2, h3⟩ =>
    ⟨p0, f, by rw [← harch]; exact h1, (hD.back h2).2, h3⟩
  have hge : ∀ e, GuestEntry σ' e → GuestEntry σ e := fun _ ⟨hi, p0, f, lo, h1, h2, h3⟩ =>
    ⟨hi, p0, f, lo, by rw [← harch]; exact h1, (hD.back h2).2, h3⟩
  have hat : σ'.archState.x64AsidTable = σ.archState.x64AsidTable := by rw [harch]
  have xNR : ∀ t ∈ XOff X p sb, ¬ RgOf p sb t.bv := fun t ht h => by
    obtain ⟨-, h'⟩ := ht
    have := (rgOf_iff hsb hfit t).1 h
    omega
  -- a capped table keeps its spec object
  have kq : ∀ (q : U64), ¬ RgOf p sb q.bv → σ'.kheap q.bv = σ.kheap q.bv := fun q h => hD.kout _ h
  -- every table reached by a walk from a tagged root is capped, so kept
  have hreach : ∀ e, GuestEntry σ e → e &&& 1 = 1 → ∀ u,
      Relation.ReflTransGen (GStep σ) (Fl4Spec.asidEntryRoot e) u → ¬ RgOf p sb u := by
    intro e he h1 u hu
    obtain ⟨hi0, p0, f, lo0, g1, g2, g3⟩ := he
    have hp : PoolAt σ hi0 lo0 e := ⟨p0, f, g1, g2, g3⟩
    obtain ⟨t0, ht0X, ht0e, hXL⟩ := C.tag e hp.guest h1
    obtain ⟨es0, hk0, -⟩ := C.rel.obj t0 ht0X
    rw [hXL, ht0e] at hk0
    obtain ⟨lu, g, hg, -, hP, -⟩ := GPath.ofReach C.walk hp h1 ⟨es0, hk0⟩ hu
    have hgN : (BitVec.ofNat 64 g).toNat < 2 ^ 47 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at hg ⊢; omega)]; exact hg
    by_cases hl : lu = 0
    · subst hl
      obtain ⟨e', hp', h1', rfl⟩ := hP.zero
      obtain ⟨⟨y, q, lv, a', v', hy, hq, -, hc⟩, -⟩ := C.named.root _ _ e' hp' h1'
      rw [← hq]; exact eOff y hy q lv true a' v' hc
    · obtain ⟨y, q, lv, a', v', hy, hq, -, -, -, -, hc⟩ := C.named.ex _ _ _ lu u hgN hP hl
      rw [← hq]; exact eOff y hy q lv true a' v' hc
  have gmono : ∀ t u, GStep σ' t u → GStep σ t u := fun _ _ ⟨l, es, i, hk, hw, hu⟩ =>
    ⟨l, es, i, (hD.back hk).2, hw, hu⟩
  have rmono : ∀ r u, Relation.ReflTransGen (GStep σ') r u → Relation.ReflTransGen (GStep σ) r u := by
    intro r u h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (gmono _ _ h)
  refine
    { rel := ⟨fun t ht => by rw [kq t (xNR t ht)]; exact C.rel.obj t ht.1, fun r l es hk => ?_,
        fun t ht => C.rel.place t ht.1⟩
      capL := fun y hy => C.capL y hy.of_restrict
      exte := ⟨fun y hy => ?_, ⟨fun y hy => C.exte.vtop.1 y hy.of_restrict, fun y hy => C.exte.vtop.2 y hy.of_restrict⟩,
        fun y hy => C.exte.anz y hy.of_restrict⟩
      tag := fun e he h1 => ?_
      ks := fun t ht => C.ks t ht.1
      sep := fun t ht o ko hk hne => C.sep t ht.1 o ko (hD.back hk).2 hne
      ue := fun y hy q l a v hc => ?_
      eslot := fun t ht => C.eslot t (restrictTh_some ht).1
      walk := fun e he h1 t ht l es i hk hwe c hc => ?_
      named := ?_
      tbl := fun t ht => C.tbl t ht.1 }
  · -- `rel.spec`
    obtain ⟨hr, hk0⟩ := hD.back hk
    obtain ⟨t, ht, rfl⟩ := C.rel.spec r l es hk0
    exact ⟨t, hxk t ht hr, rfl⟩
  · -- `exte.cap`
    have hy0 := hy.of_restrict
    cases hcy : capV (L.mem s) y with
    | Ept q l mm a v => exact eX y hy0 q l mm a v hcy
    | _ => trivial
  · -- `tag`: a tagged root is capped
    obtain ⟨hi0, p0, f, lo0, g1, g2, g3⟩ := hge e he
    have hp : PoolAt σ hi0 lo0 e := ⟨p0, f, g1, g2, g3⟩
    obtain ⟨t, ht, hte, hXL⟩ := C.tag e hp.guest h1
    obtain ⟨⟨y, q, lv, a', v', hy, hq, -, hc⟩, -⟩ := C.named.root _ _ e hp h1
    have hqt : q = t := P1.eq_of_bv (hq.trans hte.symm)
    subst hqt
    exact ⟨q, eX y hy q lv true a' v' hc, hte, hXL⟩
  · -- `ue`
    obtain ⟨h1, h2, h3, h4⟩ := C.ue y hy.of_restrict q l a v hc
    exact ⟨h1, by rw [kq q (eOff y hy.of_restrict q l false a v hc)]; exact h2,
      fun y' hy' hne l' mm a' v' => h3 y' hy'.of_restrict hne l' mm a' v', fun e he ht => h4 e (hge e he) ht⟩
  · -- `walk`: the child of a reached table is reached, so capped, so kept
    have ht0 := rmono _ _ ht
    have hk0 := (hD.back hk).2
    have he0 := hge e he
    obtain ⟨es', hc'⟩ := C.walk e he0 h1 t ht0 l es i hk0 hwe c hc
    refine ⟨es', ?_⟩
    rw [hD.kout _ (hreach e he0 h1 _ (ht0.tail ⟨l, es, i, hk0, hwe, rfl⟩))]
    exact hc'
  · -- `named`
    exact C.named.keep (GPath.mono' (fun hi lo e h _ => Or.inl (hpool hi lo e h)) fun r l es h => Or.inl (hD.back h).2)
      (C.named.inj.mono hat fun hi lo e h _ => hpool hi lo e h)
      (fun y q lv a v hy hc _ => ⟨y, hkeep y hy (by rw [hc]; exact ne _ _ _ _ _), hc⟩)
      (fun y' q lv mm a v hy hc => Or.inl ⟨y', hy.of_restrict, hc⟩)
      (C.named.rootK (fun hi lo e h _ => hpool hi lo e h)
        (fun _ _ _ _ _ _ y _ _ _ _ hy _ hl hc => ⟨y, _, _, _, hkeep y hy (by rw [hc]; exact ne _ _ _ _ _), hl, hc⟩)
        fun _ _ _ _ _ _ y' _ _ _ _ _ hy _ hc => ⟨y', hy.of_restrict, hc⟩)

/-- **`EptCore` across the drop, at the tables off the region** (module docstring; gen 42b36: by
`EptCore.dropR`). -/
theorem EptCore.drop (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {sl : Fl4Spec.CslotPtr} (hsl : AbsSlot Z.th sl) {p sb fi : U64}
    (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi false)) (hnc : ¬ ∃ y, σ.cdt y = some sl)
    {σ' : Fl4Spec.State Unit} (hD : SDrop (RgOf p sb) σ σ') (harch : σ'.archState = σ.archState) :
    EptCore (L := L) (XOff X p sb) XL (restrictTh Z.th p.val (p.val + 2 ^ sb.val)) s σ' :=
  C.dropR (J.dropOff hsl hcap hnc) hD harch

/-! ## `VmEptState` across the drop -/

set_option maxHeartbeats 4000000 in
/-- **`VmEptState` across the drop** (the ruling's item 2): `JAtZB.dropA`'s hypotheses, `V` and `XL` kept, the tables
off the region (`XOff`). -/
theorem VmEptState.drop (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hres : σ.schedulerAction ≠ .chooseNewThread) {sl : Fl4Spec.CslotPtr} (hsl : AbsSlot Z.th sl)
    {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi false))
    (hnc : ¬ ∃ y, σ.cdt y = some sl)
    (hKR : Sched.KeptRefsP3 (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) s)
    (hDT : Sched.DbgTimerKept (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) Cs s)
    (hAF : ArchFitHyp H σ)
    {σ' : Fl4Spec.State Unit} (hD : SDrop (RgOf p sb) σ σ')
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hrepr : σ'.reprogramTimer = σ.reprogramTimer) (hcdom : σ'.curDomain = σ.curDomain)
    (hdtime : σ'.domainTime = σ.domainTime) (hist : σ'.interruptStates = σ.interruptStates)
    (hinode : σ'.interruptIrqNode = σ.interruptIrqNode) (harch : σ'.archState = σ.archState)
    (hdl : σ'.domainList = σ.domainList) (hdsi : σ'.domainStartIndex = σ.domainStartIndex)
    (hum : ∀ x, ¬ RgOf p sb x → σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    {XP X4 X3 X2 X1 : Set U64} (hXP : XP ⊆ Z.P) (hX4 : X4 ⊆ Z.L4) (hX3 : X3 ⊆ Z.L3) (hX2 : X2 ⊆ Z.L2)
    (hX1 : X1 ⊆ Z.L1) (hM : Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s) (L.ksb s) XP X4 X3 X2 X1)
    (hXc : ∀ y, IsSlot Z.th y → ∀ k q, Vs.VNeed (capV (L.mem s) y) k q → q ∈ Vs.lvlSet XP X4 X3 X2 X1 k) :
    VmEptState (L := L) arI V (XOff X p sb) XL AR
      ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
      (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) Cs Ac Lst D s a σ' :=
  ⟨⟨J.1.1.dropA hres hsl hcap hnc hKR hDT hAF hD hcdt horig hrepr hcdom hdtime hist hinode harch hdl hdsi hum
      hXP hX4 hX3 hX2 hX1 hM hXc, J.1.2.drop J.1.1 hsl hcap hnc hD⟩,
    J.2.drop J.1.1 hsl hcap hnc hD harch⟩

set_option maxHeartbeats 4000000 in
/-- **`VmEptState` across the drop of a childless device untyped cap's region** (gen 42b36, the ruling's item 2):
P3/UtDevDrop's `JAtZB.dropAD` with `VcpuCore.dropR` / `EptCore.dropR` at `JAtZB.dropOffD`'s region facts; `V`, `XL`
kept, the tables off the region (`XOff`). -/
theorem VmEptState.dropD (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hres : σ.schedulerAction ≠ .chooseNewThread) {sl : Fl4Spec.CslotPtr} (hsl : AbsSlot Z.th sl)
    {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi true))
    (hnc : ¬ ∃ y, σ.cdt y = some sl)
    (hDA : DevApart (L := L) Z.th H Z.G Cs s) (hDF : DevFreeT (L.mem s) Z.G σ) (hGP : DevGpm (L.mem s) Z.G σ)
    (hKR : Sched.KeptRefsP3 (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) s)
    (hDT : Sched.DbgTimerKept (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) Cs s)
    (hAF : ArchFitHyp H σ)
    {σ' : Fl4Spec.State Unit} (hD : SDrop (RgOf p sb) σ σ')
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hrepr : σ'.reprogramTimer = σ.reprogramTimer) (hcdom : σ'.curDomain = σ.curDomain)
    (hdtime : σ'.domainTime = σ.domainTime) (hist : σ'.interruptStates = σ.interruptStates)
    (hinode : σ'.interruptIrqNode = σ.interruptIrqNode) (harch : σ'.archState = σ.archState)
    (hdl : σ'.domainList = σ.domainList) (hdsi : σ'.domainStartIndex = σ.domainStartIndex)
    (hum : ∀ x, ¬ RgOf p sb x → σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    {XP X4 X3 X2 X1 : Set U64} (hXP : XP ⊆ Z.P) (hX4 : X4 ⊆ Z.L4) (hX3 : X3 ⊆ Z.L3) (hX2 : X2 ⊆ Z.L2)
    (hX1 : X1 ⊆ Z.L1) (hM : Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s) (L.ksb s) XP X4 X3 X2 X1)
    (hXc : ∀ y, IsSlot Z.th y → ∀ k q, Vs.VNeed (capV (L.mem s) y) k q → q ∈ Vs.lvlSet XP X4 X3 X2 X1 k) :
    VmEptState (L := L) arI V (XOff X p sb) XL AR
      ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
      (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) Cs Ac Lst D s a σ' :=
  have hO := J.1.1.dropOffD hsl hcap hnc hDA hDF
  ⟨⟨J.1.1.dropAD hres hsl hcap hnc hDA hDF hGP hKR hDT hAF hD hcdt horig hrepr hcdom hdtime hist hinode harch hdl
      hdsi hum hXP hX4 hX3 hX2 hX1 hM hXc, J.1.2.dropR J.1.1 hsl hcap hnc hO hD⟩,
    J.2.dropR hO hD harch⟩

end

end

end Fl4Proofs.P3
