/-
P1 (aarch64, gen 144): **the pool carry through the deletion loop, and `ArmQI` from `DelR`** (Architect 07:35Z,
items 1–3; the gen-143 item-3 route, handoff §147).

The deletion family breaks `TabKeep` (`delete_asid_pool` zeroes a table entry, vspace.rs 551–570) and `OSKeep` (caps
move, vanish, become `Zombie`s), so `ArmQI.ofW` does not apply. Its frame is MdbTabKeep's **`TabKeepOrZero`**.

* **Monotone under zeroing a table entry** (proved once): **`PoolOff.ofTZ`**, **`PoolObj.ofTZ`** (MdbTabKeep's
  `TabKeepOrZero.at`; S1A's `UbPoolT` is an instance of `TabKeepOrZero.nz`), `PoolIdx` (MdbPoolN's
  `PoolIdx.of_frame`, every `AsidPool` cap after one before: **`ApP`**) and **`PoolNamed.of_map`** (the names carried
  by a cap map).
* **The carry `PoolR st OS s0 s`**: every `AsidPool` cap of `OS` is one of `OS` at `s0` (`CapInv (ApP s0)`), the
  table kept or zeroed from `s0` and `PoolNamed s0 → PoolNamed s` (**`PoolCN`**).
* **The empty-slot pool clause `PoolEm st OS s x`**: if `x` holds `AsidPool p _`, no table entry holds `p` (a final
  cap: `delete_asid_pool` zeroed the only candidate entry, `fin_pool.goneT` with `PoolIdx`), or another `OS` slot
  holds `AsidPool p _` (a non-final cap: **`is_final.pool_alt`**, cdt.rs:158–175, the `PREV` / `NEXT` neighbour is
  `same_object_as` it, **`soa_pool_l`** / **`soa_pool_r`**).
* The loop's steps: **`finPool`** (the finalisation: an `AsidPool` cap by `fin_pool.goneT` / the non-final no-op; a `ZS`
  cap by QueueVsKeep's `finVK`; a `K` cap by the class fact **`FinKZ`**; the caps by `finXQG`'s `OKA` and `IrqN`),
  **`obj.Slot.set_cap.poolC`** (the `Zombie` write, over a slot holding no `AsidPool` cap: **`NoAp`**),
  **`cdt.cap_swap_for_delete.poolC`** (**`cdt.cap_swap_for_delete.capxW`**: MdbCapI's `capx` with its write set),
  **`sched.preemption_point.poolC`**, **`cdt.empty_slot.poolC`** (with `PoolEm`).
* **`LoopME.poolM`**: `PoolCN` added to a `LoopME` field giving `MdbS` and `CapInv (ApP s0)` (`Zr` gains `NoAp`, `Em`
  gains `PoolEm`); **`cdt.delete.poolR`** (MdbDelIn's `cdt.delete.frUb` text over `LoopME.poolM` ∘ `LoopME.ciM`),
  **`cdt.delete.delRP`** (`DelR ∧ PoolR`).
* (gen 145) **`cdt.delete.poolG`**: `cdt.delete.poolR`'s body generalised to any domain `D` and idle facts (from the
  raw state facts of MdbLiveW's `cdt.delete.zqIGTsysL`), for MdbRvPool's revoke loop; `cdt.delete.poolR` is now its
  instance (body changed, statement unchanged).
* **`ArmQI.ofDelR`** (the deletion family's wrapper): `DelR ∧ PoolR` at a state give `ArmQI ∧ TabKeepOrZero` from
  the decode's state; **`cdt.delete.armQI`** (the exposed deletion from `DelR ∧ PoolR` to `ArmQI ∧ TabKeepOrZero`).

**Class fact `FinKZ`** (state-free, of the finaliser class `K`, beside MdbDelIn's `fin : FinKT`; owed where `K` is
fixed): finalising a `K` cap keeps or zeroes every table word. Discharged for the VSpace class with the Stage-2
kinds: **`finKZ_s2`** (every `S2Q` finaliser is a `Wr0` step or `fin_pool.hr`'s `VsZ` step). `FinKT` alone does
not give it (its `VsR` frame includes the table words).

The tops also read MdbPoolN's ruled case fact **`PoolIdx`** at the decode's state (as MdbPoolIdx's arms do): the final
pool cap's `empty_slot` needs it.

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.ofDelR`**, **`cdt.delete.armQIAt`** post
MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved,
and that name is now its `ArmQIAt.toQI` projection (statement unchanged).

(gen 160, Architect 15:34Z, item 1) **`ApP` widened in place**: it also asks a `PageTable p …` cap to name a table
some `OS` slot's `PageTable` cap named at `s0` (MdbPtCapA's `PtSrc`), so `PoolR` carries `ArmQIAt`'s `PtCap` clause
through every `PoolR` step: the deletion loop (`LoopME.ciM` needs only `ApP.null` / `ApP.zombie`), `cdt.revoke`
(MdbRvPool), the `OSKeep` steps and the inserts (MdbHiVsArm's `insert_with_cap.poolR`, which takes the new cap's
`PtSrc`). **`ApP.of_slot`**, **`PoolR.ap`** (the `AsidPool` half), **`PoolR.ptCap`** (the clause).

(A64-S1A gen 29, Architect 21:41Z, D1 — premise change) **`FinKZ` widened in place** from "every `AsW` word kept or
`0`" to **`VsZ kb Pt`** (every `VsR kb Pt` word kept or `0`: `FinK`'s `VsZ` conjunct); `FinKZ` gains the placement
`Pt` (`FinKZ st ar kb Pt Ty K`), and every statement carrying `hKZ` reads it at `DelIn`'s `Pt`. FL4's K-class
finalisers (`unmap_page`, `unmap_page_table`, `delete_asid`, `delete_asid_pool`) write only `0` into table words;
**`finKZ_s2`** discharges the widened form (each `S2Q` finaliser a `Wr0` step or `fin_pool.hr`'s `VsZ` step). The
pool carry reads the `AsW` half (`finPool`).

Named premises: none. Case facts: none new (`PoolIdx` read).
-/
import Fl4ProofsA64.P1.MdbDelIn
import Fl4ProofsA64.P1.MdbPoolIdx
import Fl4ProofsA64.P1.MdbArmTab
import Fl4ProofsA64.P1.MdbTabKeep
import Fl4ProofsA64.P1.S1aPlace
import Fl4ProofsA64.P1.QueueS2K
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt D : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-! ## Monotone under zeroing a table entry -/

/-- **`PoolOff` along `TabKeepOrZero`** (a zeroed entry has no pool words). -/
theorem PoolOff.ofTZ {s s' : S} (ht : TabKeepOrZero st s s') (h : PoolOff st H Cs OS s) : PoolOff st H Cs OS s' :=
  fun j => by
    have h0 := h j
    rw [vspace.asid_table.eq] at h0 ⊢
    refine (WP.spec_ok _).2 fun hne asid => ?_
    rcases ht.2 j with e | e
    · rw [e] at hne ⊢
      have w := (WP.spec_ok _).1 h0 hne asid
      exact ⟨w.al, w.om, w.sg, w.os, RegionOffNodes.ksb ht.1 w.ks⟩
    · exact absurd e hne

/-- **`PoolObj` along `TabKeepOrZero`** (`TabKeepOrZero.at`). -/
theorem PoolObj.ofTZ {s s' : S} (ht : TabKeepOrZero st s s') (h : PoolObj st H s) : PoolObj st H s' :=
  ht.at h

/-- **`PoolNamed` along a cap map carrying the names** (the table kept or zeroed; each `AsidPool p _` cap naming a
nonzero entry has a successor `AsidPool p _` cap of `OS`). -/
theorem PoolNamed.of_map {s s' : S} (ht : TabKeepOrZero st s s')
    (hc : ∀ y ∈ OS, ∀ p b, capA st s y = .AsidPool p b → p ≠ 0#u64 →
      (∃ j, L.mem s (wa (L.ksb s) (AtOff j)) = p) → ∃ y' ∈ OS, ∃ b', capA st s' y' = .AsidPool p b')
    (h : PoolNamed st OS s) : PoolNamed st OS s' := by
  intro j
  have h0 := h j
  rw [vspace.asid_table.eq] at h0 ⊢
  refine (WP.spec_ok _).2 fun hne => ?_
  rcases ht.2 j with e | e
  · rw [e] at hne ⊢
    obtain ⟨y, hy, b, hcy⟩ := (WP.spec_ok _).1 h0 hne
    exact hc y hy _ b hcy hne ⟨j, rfl⟩
  · exact absurd e hne

/-! ## The carry -/

/-- **An `AsidPool` cap that is one of `OS` at `s0`** (the cap predicate `CapInv` carries); (gen 160, ruling item 1)
**and a `PageTable` cap naming a table some `OS` slot's `PageTable` cap named at `s0`** (MdbPtCapA's `PtSrc`, so
`PoolR` carries `ArmQIAt`'s `PtCap` clause through the deletion family and `cdt.revoke`). -/
def ApP (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s0 : S) (c : capability.Cap) : Prop :=
  (∀ p b, c = .AsidPool p b → ∃ y0 ∈ OS, capA st s0 y0 = .AsidPool p b) ∧ PtSrc st OS s0 c

theorem ApP.null (s0 : S) : ApP st OS s0 .Null := ⟨fun _ _ h => (by cases h), PtSrc.null s0⟩

theorem ApP.zombie (s0 : S) (p t n : U64) : ApP st OS s0 (.Zombie p t n) :=
  ⟨fun _ _ h => (by cases h), PtSrc.zombie s0 p t n⟩

/-- (gen 160) An `OS` slot's cap at `s0` satisfies `ApP s0`. -/
theorem ApP.of_slot {s0 : S} {y : U64} (hy : y ∈ OS) : ApP st OS s0 (capA st s0 y) :=
  ⟨fun _ _ hc => ⟨y, hy, hc⟩, PtSrc.of_slot hy rfl⟩

/-- **No `AsidPool` cap.** -/
def NoAp (c : capability.Cap) : Prop := ∀ p b, c ≠ .AsidPool p b

/-- **The table and the names from `s0`** (module docstring). -/
def PoolCN (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s0 s : S) : Prop :=
  TabKeepOrZero st s0 s ∧ (PoolNamed st OS s0 → PoolNamed st OS s)

/-- **The pool carry from `s0`** (module docstring). -/
def PoolR (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s0 s : S) : Prop :=
  CapInv st (ApP st OS s0) OS s ∧ PoolCN st OS s0 s

theorem PoolR.refl (s0 : S) : PoolR st OS s0 s0 :=
  ⟨fun y hy => ApP.of_slot hy, TabKeepOrZero.refl s0, id⟩

/-- (gen 160) `PoolR`'s `AsidPool` half. -/
theorem PoolR.ap {s0 s : S} (Q : PoolR st OS s0 s) :
    ∀ y ∈ OS, ∀ p b, capA st s y = .AsidPool p b → ∃ y0 ∈ OS, capA st s0 y0 = .AsidPool p b :=
  fun y hy => (Q.1 y hy).1

/-- (gen 160) **`PoolR` gives `ArmQIAt`'s `PtCap` clause** (`PtSrc.ptCap`). -/
theorem PoolR.ptCap {s0 s : S} (Q : PoolR st OS s0 s) : ∀ Pt, PtCap st Pt OS s0 → PtCap st Pt OS s :=
  PtSrc.ptCap fun y hy => (Q.1 y hy).2

/-- **`PoolR` along a step keeping every `OS` word and every table word.** -/
theorem PoolR.keep {s0 s s' : S} (Q : PoolR st OS s0 s) (k : OSKeep st OS s s') (hk : L.ksb s' = L.ksb s)
    (ht : ∀ j, L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j))) : PoolR st OS s0 s' := by
  have tz : TabKeepOrZero st s s' := TabKeepOrZero.ofOld hk fun j => Or.inl (ht j)
  refine ⟨Q.1.keepO k, Q.2.1.trans tz, fun h0 => PoolNamed.of_map tz (fun y hy p b hcy _ _ =>
    ⟨y, hy, b, by rw [k.capA hy]; exact hcy⟩) (Q.2.2 h0)⟩

/-- **The empty-slot pool clause** (module docstring). -/
def PoolEm (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) (x : U64) : Prop :=
  ∀ p b, capA st s x = .AsidPool p b → (∀ j, L.mem s (wa (L.ksb s) (AtOff j)) = p → p = 0#u64) ∨
    ∃ y ∈ OS, y ≠ x ∧ ∃ b', capA st s y = .AsidPool p b'

/-- **The finaliser class keeps or zeroes the table words** (class fact, module docstring). -/
def FinKZ (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (kb : U64) (Pt : Set U64)
    (Ty : S → Prop) (K : capability.Cap → Prop) : Prop :=
  ∀ (s : S) (a : A) (c : capability.Cap) (fin : Bool), Ty s → L.ksb s = kb → K c →
    objects.finalise_cap st ar s a c fin false ⦃ r => VsZ st kb Pt s r.2.1 ⦄

/-! ## Non-finality of a pool cap -/

theorem soa_pool_l {p b : U64} {d : capability.Cap} (h : objects.same_object_as (.AsidPool p b) d = ok true) :
    ∃ b', d = .AsidPool p b' := by
  cases d <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;>
  exact ⟨_, rfl⟩

theorem soa_pool_r {p b : U64} {d : capability.Cap} (h : objects.same_object_as d (.AsidPool p b) = ok true) :
    ∃ b', d = .AsidPool p b' := by
  cases d <;> simp only [objects.same_object_as, objects.same_region_as] at h <;>
  (try (simp at h; done)) <;> (repeat' (split at h)) <;> (try (simp at h; done)) <;> (try subst_vars) <;>
  exact ⟨_, rfl⟩

/-- **A non-final `AsidPool p _` cap has another `AsidPool p _` cap in `OS`** (its `PREV` or `NEXT` neighbour). -/
theorem is_final.pool_alt {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbS st OS s) {x p b : U64}
    (hx : x ∈ OS) (hcx : capA st s x = .AsidPool p b)
    (hf : cdt.is_final_capability_with_cap st s x (.AsidPool p b) = ok false) :
    ∃ y ∈ OS, y ≠ x ∧ ∃ b', capA st s y = .AsidPool p b' := by
  obtain ⟨G, hM, -, -, -, -⟩ := hm
  have F := hM.lkF hO.nz
  have hxG : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hcx]; exact fun h => by cases h⟩
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  by_contra hno
  have hno' : ∀ y ∈ OS, y ≠ x → ∀ b', capA st s y ≠ .AsidPool p b' := fun y hy hne b' e =>
    hno ⟨y, hy, hne, b', e⟩
  have hpv : L.mem s (wa x 16#u64) ≠ 0#u64 →
      objects.same_object_as (capA st s (L.mem s (wa x 16#u64))) (.AsidPool p b) = ok false := fun hp0 => by
    obtain ⟨q, hq⟩ := so_total (capA st s (L.mem s (wa x 16#u64))) (.AsidPool p b)
    cases q
    · exact hq
    · obtain ⟨b', e⟩ := soa_pool_r hq
      exact absurd e (hno' _ (inOS _ (F.pvm x hxG hp0)) (F.pvne x hxG) b')
  have hnx : NxA st s x ≠ 0#u64 →
      objects.same_object_as (.AsidPool p b) (capA st s (NxA st s x)) = ok false := fun hn0 => by
    obtain ⟨q, hq⟩ := so_total (.AsidPool p b) (capA st s (NxA st s x))
    cases q
    · exact hq
    · obtain ⟨b', e⟩ := soa_pool_l hq
      exact absurd e (hno' _ (inOS _ (F.nxm x hxG hn0)) (F.nxne x hxG) b')
  have ht : cdt.is_final_capability_with_cap st s x (.AsidPool p b) = ok true := by
    unfold cdt.is_final_capability_with_cap
    rw [slot_prev_eq, bind_ok]
    by_cases hp : L.mem s (wa x 16#u64) = 0#u64
    · by_cases hn : NxA st s x = 0#u64
      · simp [obj.Slot.is_null, hp, next_eq, hn]
      · simp [obj.Slot.is_null, hp, next_eq, hn, capA_eq, hnx hn]
    · by_cases hn : NxA st s x = 0#u64
      · simp [obj.Slot.is_null, hp, next_eq, hn, capA_eq, hpv hp]
      · simp [obj.Slot.is_null, hp, next_eq, hn, capA_eq, hpv hp, hnx hn]
  exact Bool.false_ne_true (okinj (hf.symm.trans ht))

/-! ## The class fact for the VSpace class -/

section s2k
variable {Pp Tb Hr Te : Set U64} {Lv Re bits : U64 → Nat}

/-- **`FinKZ` of `S2Q` over `VsTy ∧ S2Ty`** (QueueS2K's `finKT_s2` cases; each a `Wr0` step but the pool's, a `VsZ`
step). -/
theorem finKZ_s2 (hP : P0.ArchTotal ar) (hPl : ArchPlat ar) {kb : U64}
    (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hPp : Pp ⊆ Pt) (hTb : Tb ⊆ Pt) (hTe : Gran Te bits ⊆ Pt)
    (hO : HrOK kb Pp Tb Lv Hr) (hS : S2OK Te bits Hr) :
    FinKZ st ar kb Pt (fun s => VsTy st kb Pp Tb Lv s ∧ S2Ty st hPl.ipa Pp Hr Te Re bits s) S2Q := by
  intro s a c fin hY hk hc
  have hTO : TbO Tb Hr ⊆ Pt := fun _ h => hTb h.1
  have hU : TbO Tb Hr ∪ Gran Te bits ⊆ Pt := fun _ h => h.elim (fun h' => hTO h') (fun h' => hTe h')
  have az : ∀ (X : Set U64), X ⊆ Pt → ∀ r : (capability.Cap × capability.Cap) × S × A,
      r.1 = (.Null, .Null) ∧ Wr0 st X s r.2.1 →
        VsZ st kb Pt s r.2.1 :=
    fun X hX r ⟨_, z⟩ => Wr0.vsz hR.al hX z
  have hRal : ∀ R ∈ Hr, Aligned (wa R 4088#u64) := fun R hRm => hR.al _ (hr_vsr hTb hO hRm)
  rcases hc with ((((⟨ptr, size, rights, mapped, asid, vaddr, rfl⟩ | ⟨p, m, ad, rfl⟩ | ⟨p, m, ad, rfl⟩) |
    ⟨p, b, rfl⟩ | ⟨ptr, size, rights, mapped, asid, vaddr, rfl⟩) | ⟨p, m, ad, v, rfl⟩ | ⟨p, m, ad, v, rfl⟩ |
    ⟨p, m, ad, v, rfl⟩) | ⟨p, l, m, ad, v, rfl⟩ | ⟨ptr, size, rights, dev, mapped, asid, vaddr, rfl⟩)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_frame.hr (Hr := Hr) hP hO s a ptr size rights mapped asid vaddr fin hY.1 hk) (az _ hTO)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_root.z hP s a p m ad fin (VsTy.ptPool (Pt := Pp) (fun _ h => h) hY.1 hk ad)) (az _ hPp)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_hvs.z hP s a p m ad fin (VsTy.ptPool (Pt := Pp) (fun _ h => h) hY.1 hk ad)) (az _ hPp)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pool.hr hP hR hO hRal s a p b fin hk) fun r ⟨_, _, v, _⟩ => v
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_dframe.hr (Hr := Hr) hP hO s a ptr size rights mapped asid vaddr fin hY.1 hk) (az _ hTO)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pt.s2 hP hPl hO hS s a p m ad v fin hY.1 hY.2 hk) (az _ hU)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pd.s2 hP hPl hO hS s a p m ad v fin hY.1 hY.2 hk) (az _ hU)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_pdpt.s2 hP hPl hO hS s a p m ad v fin hY.1 hY.2 hk) (az _ hU)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_ept.s2 hP s a p l m ad v fin (VsTy.ptPool (Pt := Pp) (fun _ h => h) hY.1 hk ad)) (az _ hPp)
  · rw [fin_cap_eq_obj (by simp)]
    exact WP.spec_mono (fin_eframe.s2 hP hPl hS s a ptr size rights dev mapped asid vaddr fin hY.1 hY.2 hk) (az _ hTe)

end s2k

/-! ## The loop's steps -/

/-- **A write set of `OS`-slot words keeps the table** (the words of `VrOK`'s placement are off the slots). -/
theorem tabKZ_cw {kb : U64} (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) {s s' : S} (hk : L.ksb s = kb)
    (w : WritesIn st s s' (W7.CapW ∅ {b | InOS OS b} ∅)) : TabKeepOrZero st s s' := by
  refine TabKeepOrZero.ofOld w.1 fun j => Or.inl ?_
  have hA : VsR kb Pt (wa (L.ksb s) (AtOff j)) := Or.inr (by rw [hk]; exact asW_at _ j)
  exact w.mem_eq (hR.al _ hA) fun hc => by
    rcases hc with ⟨t, ht, -⟩ | ⟨hin, -⟩
    · exact absurd ht (Set.notMem_empty t)
    · exact hR.os _ hA hin

/-- **`cap_swap_for_delete`'s cap map with its write set** (MdbCapI's `capx` at the word set `InOS OS`). -/
theorem cdt.cap_swap_for_delete.capxW {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (hS : MdbS st OS s)
    {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2) :
    cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => WritesIn st s s' (W7.CapW ∅ {b | InOS OS b} ∅) ∧
      capA st s' x1 = capA st s x2 ∧ capA st s' x2 = capA st s x1 ∧
      ∀ y ∈ OS, y ≠ x1 → y ≠ x2 → capA st s' y = capA st s y ⦄ := by
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · rename_i heq
    have e : x1 = x2 := by simpa using heq
    subst e
    exact (WP.spec_ok _).2 ⟨WritesIn.refl _ _, rfl, rfl, fun _ _ _ _ => rfl⟩
  · rename_i hne'
    have hne : x1 ≠ x2 := by simpa using hne'
    rw [capA_eq, bind_ok, capA_eq, bind_ok]
    obtain ⟨p1, n1⟩ := hS.lnk hO hx1
    obtain ⟨p2, n2⟩ := hS.lnk hO hx2
    refine WP.spec_mono (cdt.swap.lrWF hO.inOS (LR.self s) hx1 hx2 hne hs1 hs2 (CapRt.decodeF_encWf _ _)
      (CapRt.decodeF_encWf _ _) p1 n1 p2 n2) ?_
    rintro s' ⟨w, -, e1, e2, ek⟩
    exact ⟨w, e1, e2, ek⟩

section steps
variable {s0 : S} {Ω' Sg' : Set U64}

/-- **The swap keeps `PoolCN`.** -/
theorem cdt.cap_swap_for_delete.poolC {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS)
    (hR : VrOK Ω' Sg' Scs Z OS Vc Ub (L.ksb s0) Pt) {s : S} (hk : L.ksb s = L.ksb s0) (hS : MdbS st OS s)
    {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    (hC : PoolCN st OS s0 s) : cdt.cap_swap_for_delete st s x1 x2 ⦃ s' => PoolCN st OS s0 s' ⦄ :=
  WP.spec_mono (cdt.cap_swap_for_delete.capxW hO hS hx1 hx2 hs1 hs2) fun s' ⟨w, e1, e2, ek⟩ => by
    have tz := tabKZ_cw hR hk w
    refine ⟨hC.1.trans tz, fun h0 => PoolNamed.of_map tz (fun y hy p b hcy _ _ => ?_) (hC.2 h0)⟩
    by_cases a1 : y = x1
    · subst a1; exact ⟨x2, hx2, b, by rw [e2]; exact hcy⟩
    · by_cases a2 : y = x2
      · subst a2; exact ⟨x1, hx1, b, by rw [e1]; exact hcy⟩
      · exact ⟨y, hy, b, by rw [ek y hy a1 a2]; exact hcy⟩

/-- **The `Zombie` write over a slot holding no `AsidPool` cap keeps `PoolCN`.** -/
theorem obj.Slot.set_cap.poolC {T Ω Sg : Set U64} (hO : OSOK T Ω Sg OS)
    (hR : VrOK Ω' Sg' Scs Z OS Vc Ub (L.ksb s0) Pt) {s : S} (hk : L.ksb s = L.ksb s0) {x p t n : U64}
    (hx : x ∈ OS) (hnx : NoAp (capA st s x)) (hC : PoolCN st OS s0 s) :
    obj.Slot.set_cap st x s (.Zombie p t n) ⦃ s' => PoolCN st OS s0 s' ⦄ := by
  have w := W7.obj.Slot.set_cap.capw (st := st) (s := s) (c := .Zombie p t n) (hO.inOS.slot x hx)
  rw [set_cap_zombie, WP.spec_ok] at w ⊢
  have tz := tabKZ_cw hR hk w
  refine ⟨hC.1.trans tz, fun h0 => PoolNamed.of_map tz (fun y hy q b hcy _ _ => ⟨y, hy, b, ?_⟩) (hC.2 h0)⟩
  have hyx : y ≠ x := fun e => hnx q b (e ▸ hcy)
  rw [capA_wr2_other hO hx hy hyx]; exact hcy

/-- **The preemption point keeps `PoolCN`.** -/
theorem sched.preemption_point.poolC (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub)
    (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) {s : S} {a : A}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hW : WuApart OS (L.ksb s)) (hC : PoolCN st OS s0 s) :
    sched.preemption_point st ar s a ⦃ r => PoolCN st OS s0 r.2.1 ⦄ :=
  WP.spec_mono (WP.spec_and (sched.preemption_point.jv hP hO hV h hW) (sched.preemption_point.vk hP hR h h.ksb))
    fun r ⟨⟨j, k, _⟩, v⟩ => by
      have hk : L.ksb r.2.1 = L.ksb s := j.ksb.trans h.ksb.symm
      have tz : TabKeepOrZero st s r.2.1 := TabKeepOrZero.ofOld hk fun i =>
        Or.inl (v _ (Or.inr (by rw [← h.ksb]; exact asW_at _ i)))
      exact ⟨hC.1.trans tz, fun h0 => PoolNamed.of_map tz (fun y hy p b hcy _ _ =>
        ⟨y, hy, b, by rw [k.capA hy]; exact hcy⟩) (hC.2 h0)⟩

/-- **`empty_slot` with the pool clause keeps `PoolCN`.** -/
theorem cdt.empty_slot.poolC (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS)
    (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt) {s : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (hap : IrqStApart OS (L.ksb s0)) (hm : MdbS st OS s) {a : A} {x : U64} (hx : x ∈ OS)
    {cl : capability.Cap} (hcl : ClOK cl) (he : PoolEm st OS s x) (hC : PoolCN st OS s0 s) :
    cdt.empty_slot st ar s a x cl ⦃ r => PoolCN st OS s0 r.1 ⦄ :=
  WP.spec_mono (WP.spec_and (cdt.empty_slot.fw hP hO h hx hcl)
    (WP.spec_and (cdt.empty_slot.vk hP hO hR h hx hcl h.ksb) (cdt.empty_slot.capsJ hP hO h hap hm hx hcl)))
    fun r ⟨w, v, c, _⟩ => by
      have tz : TabKeepOrZero st s r.1 := TabKeepOrZero.ofOld w.1 fun i =>
        Or.inl (v _ (Or.inr (by rw [← h.ksb]; exact asW_at _ i)))
      refine ⟨hC.1.trans tz, fun h0 => PoolNamed.of_map tz (fun y hy p b hcy hp hj => ?_) (hC.2 h0)⟩
      by_cases hyx : y = x
      · subst hyx
        rcases he p b hcy with g | ⟨y', hy', hne, b', hc'⟩
        · obtain ⟨j, hj⟩ := hj
          exact absurd (g j hj) hp
        · exact ⟨y', hy', b', by rw [c y' hy' hne]; exact hc'⟩
      · exact ⟨y, hy, b, by rw [c y hy hyx]; exact hcy⟩

set_option maxHeartbeats 2000000 in
/-- **The finalisation keeps `PoolCN`**, leaves a slot with a `Zombie` remainder holding no `AsidPool` cap, and gives
the pool clause (module docstring). -/
theorem finPool (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64)
    (hPI : PoolIdx st OS s0) {s : S}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hm : MdbS st OS s)
    (hA : CapInv st (ApP st OS s0) OS s) (hC : PoolCN st OS s0 s) {x : U64} (hx : x ∈ OS) {c : capability.Cap}
    (hc : obj.Slot.cap st x s = ok c) (hX : XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0) s x c) (a : A) {f : Bool}
    (hf : cdt.is_final_capability_with_cap st s x c = ok f) :
    objects.finalise_cap st ar s a c f false ⦃ r => PoolCN st OS s0 r.2.1 ∧
      (∀ p t n, r.1.1 = .Zombie p t n → NoAp (capA st r.2.1 x)) ∧ PoolEm st OS r.2.1 x ⦄ := by
  have hk := h.ksb
  have hcx : capA st s x = c := okinj ((capA_eq s x).symm.trans hc)
  have hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt := by rw [hk]; exact E.vr
  have hkw' : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by rw [hk]; exact hkw
  by_cases hap : ∃ p b, c = .AsidPool p b
  · obtain ⟨p, b, rfl⟩ := hap
    rw [fin_cap_eq_obj (by simp)]
    have hPIs : PoolIdx st OS s := PoolIdx.of_frame hk hC.1.old (fun y hy q b' hcy => (hA y hy).1 q b' hcy) hPI
    cases f
    · have e0 : objects.finalise_cap_object st ar s a (.AsidPool p b) false = ok ((.Null, .Null), s, a) := by
        unfold objects.finalise_cap_object; rfl
      rw [e0, WP.spec_ok]
      refine ⟨hC, fun _ _ _ e => by simp at e, fun p' b' hc' => Or.inr ?_⟩
      rw [hcx] at hc'
      injection hc' with e1 e2
      subst e1 e2
      exact is_final.pool_alt E.os hm hx hcx hf
    · refine WP.spec_mono (fin_pool.goneT (Cs := Cs) E.arch E.os a hvr hkw' hPIs hx hcx) ?_
      rintro r ⟨e, pk, k1, t1, c1, g1⟩
      have tz : TabKeepOrZero st s r.2.1 := TabKeepOrZero.ofOld k1 t1
      refine ⟨⟨hC.1.trans tz, fun h0 => pk.2 (hC.2 h0)⟩, fun _ _ _ e' => by simp [e] at e', fun p' b' hc' =>
        Or.inl ?_⟩
      rw [c1 x hx, hcx] at hc'
      injection hc' with e1 e2
      subst e1 e2
      intro j hj
      rw [k1] at hj
      exact g1 j hj
  · have hnx : NoAp c := fun p b e => hap ⟨p, b, e⟩
    have htab : objects.finalise_cap st ar s a c f false ⦃ r => ∀ j,
        L.mem r.2.1 (wa (L.ksb s0) (AtOff j)) = L.mem s (wa (L.ksb s0) (AtOff j)) ∨
          L.mem r.2.1 (wa (L.ksb s0) (AtOff j)) = 0#u64 ⦄ := by
      rcases hX.1 with ⟨hz, -⟩ | hKc
      · exact WP.spec_mono (finVK E.arch E.os E.sca E.vc E.vr h E.irq hX.2.2 hx hc hz a f) fun r v j =>
          Or.inl (v _ (Or.inr (asW_at _ j)))
      · exact WP.spec_mono (hKZ s a c f hX.2.1 hk hKc) fun r z j => z _ (Or.inr (asW_at _ j))
    refine WP.spec_mono (WP.spec_and (finXQG E.arch E.os E.sca E.vc E.vr hK hTy h E.irq hX.2.2 hX.2.1 hk hx hc
      hX.1 a f) htab) ?_
    rintro r ⟨⟨-, jv, k, -⟩, t⟩
    have hk' : L.ksb r.2.1 = L.ksb s := jv.ksb.trans hk.symm
    have tz : TabKeepOrZero st s r.2.1 := TabKeepOrZero.ofOld hk' (by rw [hk]; exact t)
    have capx : NoAp (capA st r.2.1 x) := by
      rcases k x hx with e | ⟨-, e⟩
      · rw [capA_eq, capA_eq, hcx] at e
        rw [okinj e]; exact hnx
      · rw [okinj ((capA_eq _ x).symm.trans e)]; intro p b e'; cases e'
    refine ⟨⟨hC.1.trans tz, fun h0 => PoolNamed.of_map tz (fun y hy p b hcy _ _ => ⟨y, hy, b, ?_⟩) (hC.2 h0)⟩,
      fun _ _ _ _ => capx, fun p b e => absurd e (capx p b)⟩
    rcases k y hy with e | ⟨⟨i, hi, rfl⟩, e⟩
    · rw [capA_eq, capA_eq, hcy] at e; exact okinj e
    · exfalso
      have hn := hX.2.2 i hi _ (capA_eq s _)
      rw [hcy] at hn
      rcases hn with ⟨_, _, _, _, e'⟩ | e' <;> cases e'

set_option maxHeartbeats 1000000 in
/-- **`PoolCN` added to a `LoopME` field** giving `MdbS` and `CapInv (ApP s0)` (module docstring). -/
theorem LoopME.poolM {M : S → Prop} {Zr : S → U64 → U64 → U64 → U64 → Prop} {Em : S → U64 → Prop}
    (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty)
    (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K) (hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64) (hPI : PoolIdx st OS s0)
    (hM : LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Em M)
    (hMS : ∀ s, M s → MdbS st OS s) (hMA : ∀ s, M s → CapInv st (ApP st OS s0) OS s) :
    LoopME st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
      (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) (fun s x p t n => Zr s x p t n ∧ NoAp (capA st s x))
      (fun s x => Em s x ∧ PoolEm st OS s x) (fun s => M s ∧ PoolCN st OS s0 s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and (hM.fin s a x c f hC m.1 hx hc hX hf)
    (finPool E hK hTy hKZ hkw hPI hC (hMS s m.1) (hMA s m.1) m.2 hx hc hX a hf))
    fun _ ⟨⟨m1, z1, e1⟩, p1, n1, q1⟩ => ⟨⟨m1, p1⟩, fun p t n e => ⟨z1 p t n e, n1 p t n e⟩, fun hr => ⟨e1 hr, q1⟩⟩
  en s x h := ⟨hM.en s x h, fun p b e => by
    rw [okinj ((capA_eq s x).symm.trans h)] at e; cases e⟩
  setz s x p t n hC m hx hp hz :=
    WP.spec_and (hM.setz s x p t n hC m.1 hx hp hz.1) (obj.Slot.set_cap.poolC E.os E.vr hC.ksb hx hz.2 m.2)
  setd s x p t n hC m hx hp hz he hn :=
    WP.spec_and (hM.setd s x p t n hC m.1 hx hp hz he hn) (obj.Slot.set_cap.poolC E.os E.vr hC.ksb hx
      (by rw [okinj ((capA_eq s x).symm.trans hz)]; intro q b e; cases e) m.2)
  swap s p y hC m hp hy hne hz := WP.spec_and (hM.swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.poolC E.os E.vr hC.ksb (hMS s m.1) (E.dom hp) (E.dom hy) (E.dcan p hp) (E.dcan y hy)
      m.2)
  pre s a hC m := WP.spec_and (hM.pre s a hC m.1)
    (sched.preemption_point.poolC E.arch E.os E.vc E.vr hC (by rw [hC.ksb]; exact E.wu) m.2)
  emp s a x cl hC m hx hcl he := WP.spec_and (hM.emp s a x cl hC m.1 hx hcl he.1)
    (cdt.empty_slot.poolC E.arch E.os E.vr hC E.irqSt (hMS s m.1) hx hcl he.2 m.2)

end steps

/-! ## The exposed deletion and the wrapper -/

set_option maxHeartbeats 1000000 in
/-- (gen 145) **One deletion off the IRQ node keeps `PoolR`**, from the raw state facts of MdbLiveW's
`cdt.delete.zqIGTsysL` (`cdt.delete.poolR`'s body, generalised to any domain `D` and idle facts `I`, `Is`, so that
MdbRvPool's revoke loop uses it from a `DelQ` state). -/
theorem cdt.delete.poolG {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x I Is : U64}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hX : XQ st K Vc D H.scs H.tcbs I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (Q : PoolR st OS s0 s) :
    cdt.delete st ar s a x true ⦃ r => PoolR st OS s0 r.2.1 ⦄ := by
  have hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64 := by rw [← h.ksb]; exact B.ly.ksw
  exact WP.spec_mono (cdt.delete.zqIGTMEQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
    E.irqSt h hx hxI hD hX hI hIs hN hY
    (LoopME.poolM E hK hTy hKZ hkw hPI
      (LoopME.ciM (ApP.null s0) (ApP.zombie s0) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
        E.irqSt (E.fieldI hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
      (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS) fun _ m => m.2)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Y, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt hI hIs).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, Q.1⟩, Q.2⟩)
    fun _ h => ⟨h.2.2.1.1.2, h.2.2.1.2⟩

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion keeps `PoolR`** (MdbDelIn's `cdt.delete.frUb` text over `LoopME.poolM` ∘
`LoopME.ciM`). -/
theorem cdt.delete.poolR {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => PoolR st OS s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  exact cdt.delete.poolG I.del I.fin I.tyk I.kl hKZ hPI R.jv hx.1 hx.2 hD (fun c hc => hD x hx c hc) rfl rfl R.irq
    R.ty R.sys R.sym Q

/-- **The exposed deletion keeps `DelR ∧ PoolR`.** -/
theorem cdt.delete.delRP {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => DelR st H Cs OS Vc Ub Ac Ty ia ie s0 r.2.1 ∧ PoolR st OS s0 r.2.1 ⦄ :=
  WP.spec_and (cdt.delete.delR I R hx) (cdt.delete.poolR I hKZ hPI R Q hx)

/-- (gen 147, ruling (a)) **`ArmQI.ofDelR` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`ArmQI.ofDelR` its projection). -/
theorem ArmQIAt.ofDelR {s0 s : S} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) :
    ArmQIAt st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s :=
  have ht := Q.2.1
  ⟨⟨R.sys, R.sym, by obtain ⟨Ac', hb⟩ := R.jv.1.parts; exact ⟨Ac', hb.blk⟩, fun _ => R.vc,
    PoolOff.ofTZ ht, Q.2.2, fun _ hPI0 => PoolIdx.of_frame ht.1 ht.old (fun y hy p b hc => Q.ap y hy p b hc) hPI0,
    Q.ptCap⟩, ht⟩

/-- **The deletion family's wrapper** (module docstring): `DelR ∧ PoolR` at `s` give `ArmQI` at the decode's own heap
and slots, and the table kept or zeroed, from the decode's state `s0`. -/
theorem ArmQI.ofDelR {s0 s : S} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (Q : PoolR st OS s0 s) :
    ArmQI st H Cs OS Vc ia ie s0 s ∧ TabKeepOrZero st s0 s :=
  (fun h => ⟨h.1.toQI, h.2⟩) (ArmQIAt.ofDelR R Q)

/-- (gen 147, ruling (a)) **`cdt.delete.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`cdt.delete.armQI` its projection). -/
theorem cdt.delete.armQIAt {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => ArmQIAt st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.delRP I hKZ hPI R Q hx) fun _ h => ArmQIAt.ofDelR h.1 h.2

/-- **The exposed deletion to `ArmQI ∧ TabKeepOrZero`** (from `DelR ∧ PoolR`; `ArmQI.ofDelR`). -/
theorem cdt.delete.armQI {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OSN OS (L.ksb s0)) :
    cdt.delete st ar s a x true ⦃ r => ArmQI st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ := by
  exact WP.spec_mono (cdt.delete.armQIAt I hKZ hPI R Q hx) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
