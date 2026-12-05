/-
P3 (aarch64, A64-P3 S3 gen 27, ruling 23:23Z item 2): **`FinInvA` (`P3/FinDefsA`) at the boot witnesses `w0` and
`w1`** (x86 `JBootCs.w0_finInv`, `JBoot1Cs.w1_finInv` / `w1_finM`).

* `w0`: the ghost has no chain (`FinMA` vacuous, **`finM_nilA`**); **`kTyped_bootA`**: `bootSA`'s CNodes are the
  IRQ node's one-slot CNodes and its TCBs the idle TCBs, all objects of `bootThA`. **`finInv_w0A`**, at the concrete
  layout **`finInv_w0A_ex`** (the `Z`, memory and spec state of `boot_jEntA_ex`).
* `w1`: **`kTyped_w1A`** (the root CNode and TCB are `w1ThA`'s, the rest `w0`'s); **`finM_w1A`**: every chain of
  `w1G nc` is one root CNode slot `i` (`w1ChA i`: slot 2 / 3 / 10 with the root TCB's CTABLE / VTABLE / BUFFER slot,
  otherwise alone), each cap of it has slot `i`'s reference, key and zombie bit (`w1ChA_capA`), and the root caps of
  two slots never share a reference (**`w1_grefInjA`**: the pointers of the 53 non-`SchedControl` root slots are
  distinct, `w1PtrN` by `decide`), so `conn` / `key` hold; chains have at most two slots, so `chunk` is vacuous; no
  cap is a zombie. **`finInv_w1A`**, at the concrete layout **`finInv_w1A_ex`** (the `Z`, memory and spec state of
  `w1_jEntA_ex`).

No named premise; new module, no existing statement changed.
-/
import Fl4ProofsA64.P3.FinDefsA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P3.JEntW1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-! ## `w0` -/

/-- `FinMA` of the empty ghost. -/
theorem finM_nilA (mem : U64 → U64) : FinMA mem [] :=
  ⟨by simp, by simp, by simp, by simp⟩

section w0
variable {kb ib : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc)
include hL hK

/-- **`KTypedA` at `w0`** (module docstring). -/
theorem kTyped_bootA (now mt : U64) : KTypedA (bootThA kb ib nc) (bootSA kb ib nc now mt) := by
  constructor
  · intro o r cs h
    change bootKA kb ib nc now mt o = _ at h
    unfold bootKA at h
    split_ifs at h with h1 h2 h3 h4
    all_goals first
      | (cases h; done)
      | (cases h
         obtain ⟨q, hq, rfl⟩ := ‹∃ q, IrqNodeA kb q ∧ o = specPtr q›
         exact ⟨q, rfl, by unfold bootThA; rw [if_neg (irqN_notT hL hK hq), if_pos hq]⟩)
  · intro o t h
    change bootKA kb ib nc now mt o = _ at h
    unfold bootKA at h
    split_ifs at h with h1 h2 h3 h4
    all_goals first
      | (cases h; done)
      | (obtain ⟨c, hc, rfl⟩ := ‹∃ c, c < nc ∧ o = specPtr (idleTA ib c)›
         exact ⟨idleTA ib c, rfl, by unfold bootThA; rw [if_pos ⟨c, hc, rfl⟩]⟩)

/-- **`FinInvA` at `w0`** (module docstring). -/
theorem finInv_w0A (mem : U64 → U64) (now mt : U64) :
    FinInvA (bootThA kb ib nc) mem (bootSA kb ib nc now mt) ⟨[], fun _ => none⟩ :=
  ⟨kTyped_bootA hL hK now mt, finM_nilA mem⟩

end w0

/-- **`FinInvA` at A64-Boot's concrete `w0`** (the ghosts, memory and spec state of `boot_jEntA_ex`). -/
theorem finInv_w0A_ex (r now mt : U64) :
    FinInvA (bootZA 18446603337294938112#u64 18446603338368679936#u64 128).th
      (bL.mem (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)) (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt)
      (bootZA 18446603337294938112#u64 18446603338368679936#u64 128).G := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  exact finInv_w0A (bootLayA_of bootLayC_ex (Or.inl (by rw [hi]; omega)))
    (bootKsA_of bootLayC_ex (Or.inl (by rw [hk]; omega))) _ now mt

/-! ## `w1`: the root slots' references -/

/-- The root slots by a normalised index `j < 53` (`j < 16` the fixed slots, `16 + k` the tail slot `k`). -/
def capNA (j : Nat) : capability.Cap := if j < 16 then (fixC j).1 else (tailC (j - 16)).1

/-- The pointer a normalised root slot's cap names, if it names one (`grefA`). -/
def w1PtrN (j : Nat) : Option Nat :=
  if j = 1 then some RTb else if j = 2 then some RRb else if j = 3 then some VSb else if j = 6 then some PLb
  else if j = 9 then some BIb else if j = 10 then some IPb else if j = 14 then some SCb
  else if j = 16 then some L1b else if j = 17 then some L2b else if j = 18 then some L3b
  else if 19 ≤ j ∧ j < 51 then some (EFb + 4096 * (j - 19)) else if j = 51 then some IMb else none

set_option maxHeartbeats 2000000 in
theorem grefN_eqA : ∀ j < 53, grefA (capNA j) = (w1PtrN j).map fun v => .objRef (specPtr (bwv v)) := by
  intro j hj
  interval_cases j <;> rfl

set_option maxHeartbeats 4000000 in
theorem w1PtrN_inj : ∀ j < 53, ∀ j' < 53, w1PtrN j ≠ none → w1PtrN j = w1PtrN j' → j = j' := by
  decide

theorem w1PtrN_lt : ∀ j < 53, ∀ v, w1PtrN j = some v → v < 2 ^ 64 := by
  intro j hj v h
  interval_cases j <;> simp [w1PtrN] at h <;> omega

section
variable {nc : Nat}

theorem capOf_normA {i : Nat} (hi : i < 53 + nc) (hg : grefA (capOf nc i) ≠ none) :
    ∃ j < 53, capOf nc i = capNA j ∧ (i < 16 → j = i) ∧ (16 ≤ i → j = i - nc ∧ 16 + nc ≤ i) := by
  by_cases h1 : i < 16
  · exact ⟨i, by omega, by unfold capOf capNA; rw [slotC_lo h1, if_pos h1], fun _ => rfl, fun h => by omega⟩
  by_cases h2 : i < 16 + nc
  · exfalso; apply hg; unfold capOf; rw [slotC_sch (by omega) h2]; rfl
  refine ⟨i - nc, by omega, ?_, fun h => by omega, fun _ => ⟨rfl, by omega⟩⟩
  unfold capOf capNA; rw [slotC_hi (by omega), if_neg (by omega), show i - nc - 16 = i - (16 + nc) by omega]

/-- **Two root slots' caps never share a reference** (module docstring). -/
theorem w1_grefInjA {i j : Nat} {r : Fl4SpecA64.GenObjRef} (hi : i < 53 + nc) (hj : j < 53 + nc)
    (h1 : grefA (capOf nc i) = some r) (h2 : grefA (capOf nc j) = some r) : i = j := by
  obtain ⟨a, ha, ea, ha1, ha2⟩ := capOf_normA hi (by rw [h1]; exact Option.some_ne_none _)
  obtain ⟨b, hb, eb, hb1, hb2⟩ := capOf_normA hj (by rw [h2]; exact Option.some_ne_none _)
  rw [ea, grefN_eqA a ha] at h1
  rw [eb, grefN_eqA b hb] at h2
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨v', hv', e⟩ := Option.map_eq_some_iff.1 h2
  have e1 : bwv v' = bwv v := specPtr_inj (Fl4SpecA64.GenObjRef.objRef.inj e)
  have e2 : v' = v := by
    have := congrArg UScalar.val e1
    rwa [bwv_val (w1PtrN_lt b hb v' hv'), bwv_val (w1PtrN_lt a ha v hv)] at this
  subst e2
  have hab : a = b := w1PtrN_inj a ha b hb (by rw [hv]; exact Option.some_ne_none _) (hv.trans hv'.symm)
  subst hab
  by_cases h16 : i < 16 <;> by_cases j16 : j < 16
  · exact (ha1 h16).symm.trans (hb1 j16)
  · have := ha1 h16; have := hb2 (by omega); omega
  · have := ha2 (by omega); have := hb1 j16; omega
  · have := ha2 (by omega); have := hb2 (by omega); omega

theorem capOf_nzbA (i : Nat) : isZbA (capOf nc i) = false := by
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]; unfold fixC; split_ifs <;> rfl
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]; rfl
  · rw [slotC_hi (by omega)]; unfold tailC; split_ifs <;> rfl

end

/-! ## `w1`: the chains -/

/-- The chain of root slot `i` at `w1`. -/
def w1ChA (i : Nat) : List U64 :=
  if i = 2 then [rs 2, ts 0#u64] else if i = 3 then [rs 3, ts 1#u64] else if i = 10 then [rs 10, ts 2#u64]
  else [rs i]

/-- Same reference, key and zombie bit. -/
def SameObjA (c d : capability.Cap) : Prop := grefA c = grefA d ∧ okeyA c = okeyA d ∧ isZbA c = isZbA d

theorem w1G_chA {nc : Nat} : ∀ ch ∈ w1G nc, ∃ i, ch = w1ChA i ∧ i < 53 + nc ∧ cw0 nc i ≠ 0 := by
  intro ch h
  simp only [w1G, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at h
  rcases h with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
  · exact ⟨2, by simp [w1ChA], by omega, cw0_2 nc⟩
  · exact ⟨3, by simp [w1ChA], by omega, cw0_3 nc⟩
  · exact ⟨10, by simp [w1ChA], by omega, cw0_10 nc⟩
  · obtain ⟨h1, h2, e2, e3, e10⟩ := w1Single_mem.1 hi
    exact ⟨i, by simp [w1ChA, e2, e3, e10], h1, h2⟩

section kt
variable {kb ib now mt sl : U64} {nc : Nat}

/-- **`KTypedA` at `w1`** (module docstring). -/
theorem kTyped_w1A (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc) :
    KTypedA (w1ThA kb ib nc) (w1SA kb ib nc now mt sl) := by
  have KB := kTyped_bootA hL hK now mt
  have old : ∀ {q : U64} {k : ObjKindA}, bootThA kb ib nc q = some k → w1ThA kb ib nc q = some k := fun hq => by
    have := bootTh_ltA hL hK P hq
    rw [w1ThA_old (by omega)]; exact hq
  constructor
  · intro o r cs h
    change w1KA kb ib nc now mt sl o = _ at h
    unfold w1KA at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · cases h
      refine ⟨fl4Ptr o, (specPtr_fl4Ptr o).symm, ?_⟩
      rw [show fl4Ptr o = bwv RRb from UScalar.eq_of_val_eq (by rw [h1, vRR])]
      exact w1ThA_rr
    all_goals first
      | (cases h; done)
      | (obtain ⟨q, e, hq⟩ := KB.cn o r cs h; exact ⟨q, e, old hq⟩)
  · intro o t h
    change w1KA kb ib nc now mt sl o = _ at h
    unfold w1KA at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · cases h
    · refine ⟨fl4Ptr o, (specPtr_fl4Ptr o).symm, ?_⟩
      rw [show fl4Ptr o = bwv RTb from UScalar.eq_of_val_eq (by rw [h2, vRT])]
      exact w1ThA_rt
    all_goals first
      | (cases h; done)
      | (obtain ⟨q, e, hq⟩ := KB.tc o t h; exact ⟨q, e, old hq⟩)

end kt

section mem
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

theorem w1ChA_capA {i : Nat} (hi : i < 53 + nc) {x : U64} (hx : x ∈ w1ChA i) :
    SameObjA (capAtA (bL.mem S1) x) (capOf nc i) := by
  have hrs : ∀ j < 8192, capAtA (bL.mem S1) (rs j) = capOf nc j := fun j hj => cap_root P hj (rs_val hj)
  have hts : ∀ k : U64, k.val < 7 → capAtA (bL.mem S1) (ts k) =
      if k.val = 0 then .CNode (bwv RRb) 13#u64 51#u64 0#u64 else if k.val = 1 then .Pml4 (bwv VSb) true 1#u64 else
      if k.val = 2 then .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 (bwv 0) else .Null :=
    fun k hk => cap_rt P hk
  have refl : ∀ c, SameObjA c c := fun c => ⟨rfl, rfl, rfl⟩
  unfold w1ChA at hx
  split_ifs at hx with h2 h3 h10
  · subst h2
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hrs 2 (by omega)]; exact refl _
    · rw [List.mem_singleton.1 hx, hts 0#u64 (by simp), cap2]; simpa using refl _
  · subst h3
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hrs 3 (by omega)]; exact refl _
    · rw [List.mem_singleton.1 hx, hts 1#u64 (by simp), cap3]; simpa using refl _
  · subst h10
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hrs 10 (by omega)]; exact refl _
    · rw [List.mem_singleton.1 hx, hts 2#u64 (by simp), capOf_lo (by omega)]
      simp only [show (2#u64 : U64).val = 2 by simp]
      exact ⟨rfl, rfl, rfl⟩
  · have := P.w0.nc128
    rw [List.mem_singleton.1 hx, hrs i (by omega)]; exact refl _

/-- **`FinMA` at `w1`** (module docstring). -/
theorem finM_w1A : FinMA (bL.mem S1) (w1G nc) := by
  have chOf : ∀ ch ∈ w1G nc, ∀ x ∈ ch, ∃ i, ch = w1ChA i ∧ i < 53 + nc ∧
      SameObjA (capAtA (bL.mem S1) x) (capOf nc i) := fun ch hch x hx => by
    obtain ⟨i, rfl, hi, -⟩ := w1G_chA ch hch
    exact ⟨i, rfl, hi, w1ChA_capA P hi hx⟩
  have flOf : ∀ x ∈ (w1G nc).flatten, ∃ i, i < 53 + nc ∧ SameObjA (capAtA (bL.mem S1) x) (capOf nc i) :=
    fun x hx => by
      obtain ⟨ch, hch, hxc⟩ := List.mem_flatten.1 hx
      obtain ⟨i, -, hi, hs⟩ := chOf ch hch x hxc
      exact ⟨i, hi, hs⟩
  have same : ∀ x y i j, i < 53 + nc → j < 53 + nc → SameObjA (capAtA (bL.mem S1) x) (capOf nc i) →
      SameObjA (capAtA (bL.mem S1) y) (capOf nc j) →
      OvlA (absCapA (capAtA (bL.mem S1) x)) (absCapA (capAtA (bL.mem S1) y)) → i = j := by
    intro x y i j hi hj hx hy hov
    obtain ⟨g, g1, g2⟩ := (ovlA_iff _ _).1 hov
    exact w1_grefInjA hi hj (hx.1.symm.trans g1) (hy.1.symm.trans g2)
  refine ⟨fun ch1 h1 ch2 h2 x hx y hy hov => ?_, fun ch hch i j k y z y' _ _ hk hij hjk => ?_,
    fun x hx y hy _ hov _ _ _ => ?_, fun x hx y hy _ hz => ?_⟩
  · obtain ⟨i, rfl, hi, hsx⟩ := chOf ch1 h1 x hx
    obtain ⟨j, rfl, hj, hsy⟩ := chOf ch2 h2 y hy
    rw [same x y i j hi hj hsx hsy hov]
  · have := (List.getElem?_eq_some_iff.1 hk).1
    have := w1G_len ch hch
    exfalso; omega
  · obtain ⟨i, hi, hsx⟩ := flOf x hx
    obtain ⟨j, hj, hsy⟩ := flOf y hy
    obtain rfl := same x y i j hi hj hsx hsy hov
    exact hsx.2.1.trans hsy.2.1.symm
  · obtain ⟨i, -, hsx⟩ := flOf x hx
    rw [hsx.2.2, capOf_nzbA] at hz
    cases hz

/-- **`FinInvA` at `w1`** (module docstring). -/
theorem finInv_w1A (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) :
    FinInvA (w1ThA kb ib nc) (bL.mem S1) (w1SA kb ib nc now mt sl) ⟨w1G nc, w1Par⟩ :=
  ⟨kTyped_w1A hL hK P, finM_w1A P⟩

end mem

/-- **`FinInvA` at A64-Boot's concrete `w1`** (the ghosts, memory and spec state of `w1_jEntA_ex`). -/
theorem finInv_w1A_ex (r now mt sl : U64) (uw : U64 → U64) :
    FinInvA (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128).th
      (bL.mem (w1S 18446603337294938112#u64 18446603338368679936#u64 128 r now mt sl uw)) (w1SA 18446603337294938112#u64 18446603338368679936#u64 128 now mt sl)
      (w1ZA 18446603337294938112#u64 18446603338368679936#u64 128).G := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  have P := bootLay1C_ex
  exact finInv_w1A P (bootLayA_of P.w0 (Or.inl (by rw [hi]; omega))) (bootKsA_of P.w0 (Or.inl (by rw [hk]; omega)))

end

end Fl4ProofsA64.P3
