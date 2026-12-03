/-
P1 (aarch64): finalising an ASID-pool capability leaves R2 over the other slots (A64-S1A gen 41).

A non-final pool cap has a copy and its finalisation does nothing. A final one is the only capability of
its pool, and `delete_asid_pool` clears exactly its ASID-table entry. Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2Field
import Fl4ProofsA64.P1.S1aR2Zeroed
import Fl4ProofsA64.P1.MdbPoolDelR

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {OS Pt Pp Tb Hr Te Kt Vc Ub T Ω Sg : Set U64} {Lv Re bits : U64 → Nat} {n x p base : U64} {s : S}

/-- R2 may drop a slot whose capability another slot holds. -/
theorem S1aDelM.dropCopy (h : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) {y : U64} (hy : y ∈ OS) (ne : y ≠ x)
    (same : capA st s y = capA st s x) : S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n s x :=
  (S1aR2.congrSlots (O' := OS \ {x}) h (fun _ hz _ => hz.1) (fun z hz _ => by
    by_cases e : z = x
    · exact ⟨y, ⟨hy, ne⟩, e ▸ same⟩
    · exact ⟨z, ⟨hz, e⟩, rfl⟩)).toDelM

/-- The entry write of `delete_asid_pool`. -/
theorem vspace.delete_asid_pool.exact (hA : P0.ArchTotal ar) (a : A) {i : U64} (small : i.val < 128)
    (low : base.val = i.val * 512) (nz : p ≠ 0#u64) (word : L.mem s (wa (L.ksb s) (AtOff i)) = p) :
    vspace.delete_asid_pool st ar s a base p ⦃ r => r.1 = L.wr s (wa (L.ksb s) (AtOff i)) 0#u64 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have shift : (base >>> vspace.ASID_LOW_BITS : Result U64) ⦃ z => z = i ⦄ := by
    refine WP.spec_mono (U64.ShiftRight_spec base vspace.ASID_LOW_BITS (by simp)) fun z hz => ?_
    apply UScalar.eq_of_val_eq
    rw [hz.1]
    simp only [vspace.ASID_LOW_BITS.val_eq, Nat.shiftRight_eq_div_pow, low]
    omega
  unfold vspace.delete_asid_pool
  refine WP.spec_bind shift fun j hj => ?_
  subst j
  rw [vspace.asid_table.eq, bind_ok, word]
  rw [if_neg (by simp)]
  refine WP.spec_bind (P0.vspace.delete_asid_pool_loop.p0 st ar s a base p 0#u64 hS hA) fun a1 _ => ?_
  refine WP.spec_bind shift fun j hj => ?_
  subst j
  rw [vspace.set_asid_table.eq, bind_ok]
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact WP.spec_mono (vspace.set_vm_root.same hA _ a1 ct) fun r e => by rw [e]

/-- A final ASID-pool capability is the only capability naming its pool. -/
theorem is_final.pool_only (hO : OSOK T Ω Sg OS) (mdb : MdbS st OS s) (hx : x ∈ OS)
    (cap : capA st s x = .AsidPool p base)
    (final : cdt.is_final_capability_with_cap st s x (.AsidPool p base) = ok true) :
    ∀ y ∈ OS, y ≠ x → ∀ q b, capA st s y = .AsidPool q b → q ≠ p := by
  obtain ⟨G, hM, hRO, hK, -, hC⟩ := mdb
  intro y hy ne q b other same
  subst q
  have key (b' : U64) : RngKeyA (.AsidPool p b') := RngKeyA.ap p b'
  refine final_uniq hO.nz hM hRO hK hC hx cap (key base) (ptrA_ap p base) (fun d kind cls => ?_) final y hy ne
    (by rw [other]; exact key b) (by rw [other, ptrA_ap])
  have ptr : ptrA d = p := (ptrA_of_cls cls).trans (ptrA_ap p base)
  cases d <;> simp only [kindA] at kind <;> try omega
  case AsidPool q b' =>
    rw [ptrA_ap] at ptr
    subst q
    simp only [objects.same_object_as, objects.same_region_as, if_true, and_self]

/-- Finalising an ASID-pool capability: `(Null, Null)`, and R2 over the other slots. -/
theorem S1aFin.pool (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS)
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (heap : HeapOK H)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s)) (high : HvRt st OS s ⊆ Hr)
    (M : S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s) (mdb : MdbS st OS s) (hx : x ∈ OS)
    (cap : capA st s x = .AsidPool p base) {f : Bool}
    (final : cdt.is_final_capability_with_cap st s x (.AsidPool p base) = ok f) (a : A) :
    objects.finalise_cap st ar s a (.AsidPool p base) f false ⦃ r => r.1.1 = .Null ∧
      S1aDelPn st H OS Pt Pp Tb Te Kt Lv Re bits n r.2.1 x ⦄ := by
  have R : S1aR2 st H OS Pt Pp Tb (HvRt st OS s) Te Kt Lv Re bits n s := M
  obtain ⟨i, small, low, nz, word⟩ := R.poolCaps.cap x hx p base cap
  rw [fin_cap_eq_obj (by simp)]
  unfold objects.finalise_cap_object
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
    refine ⟨trivial, ?_⟩
    obtain ⟨y, hy, ne, b', other⟩ := is_final.pool_alt hO mdb hx cap final
    obtain ⟨j, smallJ, lowJ, _, wordJ⟩ := R.poolCaps.cap y hy p b' other
    have index : i = j := R.poolCaps.index i j p small smallJ nz word wordJ
    have bases : b' = base := UScalar.eq_of_val_eq (by rw [lowJ, low, index])
    exact M.dropCopy hy ne (by rw [other, cap, bases])
  simp only [↓reduceIte]
  refine WP.spec_bind (vspace.delete_asid_pool.exact hA a small low nz word) ?_
  rintro ⟨s', a'⟩ written
  simp only at written
  subst s'
  refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
  set w := wa (L.ksb s) (AtOff i) with hw
  have table : VsR (L.ksb s) Pt w := Or.inr (asW_at _ i)
  have aligned : Aligned w := vr.al w table
  have ksb : L.ksb (L.wr s w 0#u64) = L.ksb s := LawfulStore.ksb_wr _ _ _
  have words (b : U64) (hb : Aligned b) : L.mem (L.wr s w 0#u64) b = if b = w then 0#u64 else L.mem s b := by
    split
    · rename_i e
      rw [e]
      exact L.mem_wr_same aligned
    · rename_i ne
      exact L.mem_wr_ne aligned hb (fun e => ne (UScalar.eq_of_val_eq e.symm))
  have mem : VsZ st (L.ksb s) Pt s (L.wr s w 0#u64) := fun b hb => by
    rw [words b (vr.al b hb)]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have tab : TabKeepOrZero st s (L.wr s w 0#u64) := ⟨ksb, fun j => by
    rw [ksb]
    exact mem _ (Or.inr (asW_at _ j))⟩
  have caps (y : U64) (hy : y ∈ OS) : capA st (L.wr s w 0#u64) y = capA st s y :=
    capA_wr_off hO hy aligned (fun h => vr.os _ table ⟨y, hy, h⟩)
  have headers : HrW st (HvRt st OS s) s (L.wr s w 0#u64) := fun R' hR => by
    have live : VsR (L.ksb s) Pt (wa R' 4088#u64) :=
      Or.inl ⟨R', R.place.tables (R.place.high.sub hR), 4088#u64, by decide, by decide, rfl⟩
    rw [words _ (vr.al _ live), ite_eq_right]
    intro e
    exact R.place.high.asw R' hR (e ▸ asW_at (L.ksb s) i)
  have here : S1aR2Place Pt Pp Tb (HvRt st OS s) Te Lv bits (L.ksb s) := place.monoHigh high
  have sub : OS \ {x} ⊆ OS := fun _ h => h.1
  have same (y : U64) (hy : y ∈ OS \ {x}) := caps y hy.1
  have unmapped := R.eptRoots.unmZ R.core heap R.pageTables
  have full := VsLk.activeZero R.core here tab mem caps unmapped
  have notPool (y : U64) (c : capability.Cap) (eq : capA st s y = c) (kind : ∀ q b, c ≠ .AsidPool q b) : y ≠ x :=
    fun e => kind p base (eq.symm.trans (e ▸ cap))
  have keepWitness {y : U64} (hy : y ∈ OS) {c : capability.Cap} (eq : capA st (L.wr s w 0#u64) y = c)
      (kind : ∀ q b, c ≠ .AsidPool q b) : y ∈ OS \ {x} :=
    ⟨hy, notPool y c ((caps y hy).symm.trans eq) kind⟩
  have mapped {y : U64} (hy : y ∈ OS) {t : U64} (m : MapV (capA st (L.wr s w 0#u64) y) t) : y ∈ OS \ {x} :=
    keepWitness hy rfl fun q b e => by
      rw [e] at m
      rcases m with ⟨_, _, e'⟩ | ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e', _⟩ | ⟨_, _, _, e'⟩ <;> cases e'
  have lookup : VsLk st H (OS \ {x}) Pp Tb Te Kt Lv Re bits (L.wr s w 0#u64) := by
    refine ⟨fun t reach member outside => ?_, fun t reach member => ?_, fun t kernel y hy m => ?_,
      fun u hu y hy q size unm m => ?_, fun u hu q size unm => ?_, ⟨fun u hu q size unm => ?_,
      fun t reach member outside => ?_, full.vh.2.2⟩⟩
    · obtain ⟨y, hy, m⟩ := full.bk1 t reach member outside
      exact ⟨y, mapped hy m, m⟩
    · obtain ⟨y, hy, m⟩ := full.bk2 t reach member
      exact ⟨y, mapped hy m, m⟩
    · exact full.kt t kernel y hy.1 m
    · exact full.ex u hu.1 y hy.1 q size unm m
    · exact full.zr u hu.1 q size unm
    · exact full.vh.1 u hu.1 q size unm
    · rcases full.vh.2.1 t reach member outside with plain | ⟨R', obj, which, y, hy, a'', eq⟩
      · exact Or.inl plain
      · exact Or.inr ⟨R', obj, which, y, keepWitness hy eq (fun _ _ e => by cases e), a'', eq⟩
  have rootFull := R.core.root.activeZero here.pools tab mem caps
  have root : RootAgreement st (OS \ {x}) Pp (L.wr s w 0#u64) := by
    refine ⟨fun asid raw entry => ?_, fun u hu y hy r' a1 a2 t1 t2 c1 c2 =>
      rootFull.agree u hu.1 y hy.1 r' a1 a2 t1 t2 c1 c2⟩
    obtain ⟨y, hy, backed⟩ := rootFull.backed asid raw entry
    refine ⟨y, keepWitness hy rfl fun q b e => ?_, backed⟩
    rw [e] at backed
    rcases backed with ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;> cases e'
  have stage1 := R.core.stage1.activeZero here.pools here.tables tab mem
  have highSame : HvRt st (OS \ {x}) (L.wr s w 0#u64) = HvRt st OS s := by
    ext q
    constructor
    · rintro ⟨y, hy, m, a'', eq⟩
      exact ⟨y, hy.1, m, a'', (same y hy).symm.trans eq⟩
    · rintro ⟨y, hy, m, a'', eq⟩
      have ne : y ≠ x := notPool y _ eq (fun _ _ e => by cases e)
      exact ⟨y, ⟨hy, ne⟩, m, a'', (caps y hy).trans eq⟩
  have stage2 : S2TyR st n (PoolSet st Pp (L.wr s w 0#u64)) (HvRt st (OS \ {x}) (L.wr s w 0#u64)) Te Re bits
      (L.wr s w 0#u64) := by
    rw [highSame]
    exact R.core.stage2.activeZero here.pools here.granules here.stage2 tab mem headers
  have poolWord (q : U64) (hq : q ∈ PoolSet st Pp s) (o : U64) (ho : o.val < 4096) (al : o.val % 8 = 0) :
      L.mem (L.wr s w 0#u64) (wa q o) = L.mem s (wa q o) ∨ L.mem (L.wr s w 0#u64) (wa q o) = 0#u64 :=
    mem _ (Or.inl ⟨q, here.pools hq.1, o, ho, al, rfl⟩)
  have entry (j : U64) {q : U64} (read : L.mem (L.wr s w 0#u64) (wa (L.ksb s) (AtOff j)) = q) (live : q ≠ 0#u64) :
      L.mem s (wa (L.ksb s) (AtOff j)) = q ∧ wa (L.ksb s) (AtOff j) ≠ w := by
    rw [words _ (vr.al _ (Or.inr (asW_at _ j)))] at read
    split at read
    · exact (live read.symm).elim
    · rename_i ne
      exact ⟨read, ne⟩
  have pools : S1aPoolCaps st H (OS \ {x}) Pt Pp (L.wr s w 0#u64) := by
    refine ⟨fun j hj q read live => ?_, fun y hy q b eq => ?_, fun j k q hj hk live rj rk => ?_,
      fun raw active => R.poolCaps.noZero raw (active.back tab poolWord)⟩
    · rw [ksb] at read
      obtain ⟨old, away⟩ := entry j read live
      obtain ⟨active, member, obj, y, hy, b, eq, bl⟩ := R.poolCaps.present j hj q old live
      have ne : y ≠ x := fun e => by
        rw [e, cap] at eq
        injection eq with _ bases
        have : j = i := UScalar.eq_of_val_eq (by have := congrArg UScalar.val bases; omega)
        exact away (by rw [this])
      exact ⟨active, member, obj, y, ⟨hy, ne⟩, b, (caps y hy).trans eq, bl⟩
    · have prior := (same y hy).symm.trans eq
      obtain ⟨j, hj, bl, live, old⟩ := R.poolCaps.cap y hy.1 q b prior
      refine ⟨j, hj, bl, live, ?_⟩
      rw [ksb, words _ (vr.al _ (Or.inr (asW_at _ j))), ite_eq_right, old]
      intro same'
      have other := is_final.pool_only hO mdb hx cap final y hy.1 hy.2 q b prior
      have hit : L.mem s (wa (L.ksb s) (AtOff j)) = p := by rw [same']; exact word
      exact other (old.symm.trans hit)
    · rw [ksb] at rj rk
      exact R.poolCaps.index j k q hj hk live (entry j rj live).1 (entry k rk live).1
  have rootBack : ∀ asid raw, ActiveAsidRoot st Pp (L.wr s w 0#u64) asid raw → ActiveAsidRoot st Pp s asid raw :=
    fun _ _ e => e.back tab poolWord
  have pathBack : ∀ tag asid sh va t, S1aPath st Pp n (L.wr s w 0#u64) tag asid sh va t →
      S1aPath st Pp n s tag asid sh va t := fun _ _ _ _ _ path => by
    refine path.back rootBack (fun asid raw rootEntry kind => ?_)
      (fun _ _ _ _ _ old _ bd al => mem _ (Or.inl (R.pathWord old bd al)))
    obtain ⟨y, hy, backed⟩ := R.core.root.backed asid raw rootEntry
    rw [kind] at backed
    rcases backed with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, backed⟩
    · cases bad
    · cases bad
    exact headers _ ⟨y, hy, true, asid, backed⟩
  have full' : S1aPathBacking st H OS Pp Tb Te Lv Re bits n (L.wr s w 0#u64) :=
    R.paths.shrink pathBack
      (fun tag asid sh va t path _ bd al => mem _ (Or.inl (R.pathWord (pathBack tag asid sh va t path) bd al)))
      (fun _ _ _ _ _ _ _ y hy _ eq => ⟨y, hy, (caps y hy).trans eq⟩)
      (fun _ _ _ _ _ _ _ _ y hy _ _ _ _ _ => ⟨y, hy, caps y hy⟩)
  have paths : S1aPathBacking st H (OS \ {x}) Pp Tb Te Lv Re bits n (L.wr s w 0#u64) := by
    refine ⟨full'.tables, fun tag asid sh va t path child => ?_,
      fun tag asid sh va t path o bound al range valid => ?_⟩
    · obtain ⟨y, hy, address, eq, ref⟩ := full'.children tag asid sh va t path child
      exact ⟨y, keepWitness hy eq (fun _ _ e => by cases e), address, eq, ref⟩
    · obtain ⟨y, hy, sz, rights, dev, address, size, eq, ref, object⟩ :=
        full'.leaves tag asid sh va t path o bound al range valid
      exact ⟨y, keepWitness hy eq (fun _ _ e => by cases e), sz, rights, dev, address, size, eq, ref, object⟩
  have done := R.zeroedOn heap (by obtain ⟨_, _, _, hK, _, _⟩ := mdb; exact hK) tab mem headers sub same lookup
    root stage1 stage2 pools paths
  exact done

end Fl4ProofsA64.P1.W7.R.ST
