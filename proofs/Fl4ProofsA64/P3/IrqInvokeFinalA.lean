/-
P3 (AArch64): final IRQ-node Notification selection. The existing MDB
range and kind invariants bring another cap to an adjacent slot.
-/
import Fl4ProofsA64.P3.IrqInvokeSlotsA
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P3.EpBufA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem ntfnRangeKeyA (p b : U64) (send recv : Bool) :
    RngKeyA (.Notification p b send recv) :=
  ⟨(okinj (physA_eq (.Notification p b send recv))).symm, rfl, rfl⟩

private theorem ntfnPtrA (p b : U64) (send recv : Bool) :
    ptrA (.Notification p b send recv) = p :=
  (okinj (ptrA_eq (.Notification p b send recv))).symm

private theorem ntfnClassA (p b : U64) (send recv : Bool) (b' : U64) (send' recv' : Bool) :
    clsA (.Notification p b send recv) = clsA (.Notification p b' send' recv') := by
  unfold clsA
  rw [ntfnPtrA, ntfnPtrA]
  congr 1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {OS : Set U64} {G : List (List U64)}

private theorem ntfnKindA {s : S} (H : KindA st OS s) {x b p badge : U64} {send recv : Bool}
    (hx : x ∈ OS) (hb : b ∈ OS) (hc : capA st s x = .Notification p badge send recv)
    (hk : RngKeyA (capA st s b)) (hp : ptrA (capA st s b) = p) :
    ∃ badge' send' recv', capA st s b = .Notification p badge' send' recv' := by
  have he := H.kind x hx b hb (hc ▸ ntfnRangeKeyA p badge send recv) hk (by rw [hc, ntfnPtrA, hp])
  rw [hc] at he
  generalize capA st s b = cap at hp he ⊢
  cases cap <;> simp only [kindA] at he <;> try omega
  rename_i q badge' send' recv'
  rw [ntfnPtrA] at hp
  exact ⟨badge', send', recv', by rw [hp]⟩

/-- A distinct Notification alias puts a cap for the same object adjacent to
an occupied IRQ node slot. This is the notification case of the range proof in
`MdbLk.pt_nb`. -/
theorem ntfnNeighbourA {s : S} (hM : MdbLk st OS G s) (hRO : RngOneA64 st G s) (hK : KindA st OS s)
    {x y p : U64} {m m' : U64} {a v a' v' : Bool} (hx : x ∈ OS) (hy : y ∈ OS) (hne : y ≠ x)
    (hcx : capA st s x = .Notification p m a v) (hcy : capA st s y = .Notification p m' a' v') :
    ∃ b ∈ OS, (∃ m a v, capA st s b = .Notification p m a v) ∧
      (NxA st s x = b ∨ L.mem s (wa x 16#u64) = b) := by
  have kx : RngKeyA (capA st s x) := by rw [hcx]; exact ntfnRangeKeyA p m a v
  have ky : RngKeyA (capA st s y) := by rw [hcy]; exact ntfnRangeKeyA p m' a' v'
  have hxG : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hcx]; simp⟩
  have hyG : y ∈ G.flatten := (hM.members y).2 ⟨hy, by rw [hcy]; simp⟩
  have inOS : ∀ ch ∈ G, ∀ (n : Nat) (w : U64), ch[n]? = some w → w ∈ OS := fun ch hch n w e =>
    ((hM.members w).1 (List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? e⟩)).1
  obtain ⟨ch, hch, hxc, hyc⟩ := hRO.one x hxG y hyG kx ky (by rw [hcx, hcy]; exact ntfnClassA _ _ _ _ _ _ _)
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxc
  obtain ⟨k, hk, hyk⟩ := List.getElem_of_mem hyc
  have ei : ch[i]? = some x := by rw [getElem?_of_lt hi, hxi]
  have ek : ch[k]? = some y := by rw [getElem?_of_lt hk, hyk]
  have hik : i ≠ k := fun e => hne (by subst e; exact hyk.symm.trans hxi)
  have hpx : ptrA (capA st s x) = p := by rw [hcx, ntfnPtrA]
  rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
  · have h1 : i + 1 < ch.length := by omega
    have e1 := getElem?_of_lt h1
    have hb := inOS ch hch _ _ e1
    have hcl : RngKeyA (capA st s ch[i + 1]) ∧ ptrA (capA st s ch[i + 1]) = p := by
      by_cases e : i + 1 = k
      · have : ch[i + 1] = y := by rw [← hyk]; congr
        rw [this, hcy, ntfnPtrA]; exact ⟨ntfnRangeKeyA p m' a' v', rfl⟩
      · obtain ⟨kb, cb⟩ := hRO.chunk ch hch i (i + 1) k x _ y ei e1 ek (by omega) (by omega) kx ky
          (by rw [hcx, hcy]; exact ntfnClassA _ _ _ _ _ _ _)
        exact ⟨kb, (congrArg Prod.fst cb).trans hpx⟩
    exact ⟨_, hb, ntfnKindA hK hx hb hcx hcl.1 hcl.2, Or.inl (hM.chain ch hch i x _ ei e1).1⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 : j < ch.length := by omega
    have e1 := getElem?_of_lt h1
    have hb := inOS ch hch _ _ e1
    have hcl : RngKeyA (capA st s ch[j]) ∧ ptrA (capA st s ch[j]) = p := by
      by_cases e : j = k
      · have : ch[j] = y := by rw [← hyk]; congr
        rw [this, hcy, ntfnPtrA]; exact ⟨ntfnRangeKeyA p m' a' v', rfl⟩
      · obtain ⟨kb, cb⟩ := hRO.chunk ch hch k j (j + 1) y _ x ek e1 ei (by omega) (by omega) ky kx
          (by rw [hcx, hcy]; exact ntfnClassA _ _ _ _ _ _ _)
        exact ⟨kb, (congrArg Prod.fst cb).trans (by rw [hcy]; exact ntfnPtrA _ _ _ _)⟩
    exact ⟨_, hb, ntfnKindA hK hx hb hcx hcl.1 hcl.2, Or.inr (hM.chain ch hch j _ x e1 ei).2⟩


private theorem ntfnSameObjectRightA (p badge : U64) (send recv : Bool) (c : capability.Cap)
    (h : ∀ b s r, c ≠ .Notification p b s r) :
    objects.same_object_as (.Notification p badge send recv) c = ok false := by
  cases c <;> try rfl
  rename_i q b s r
  have hne : q ≠ p := fun e => h b s r (by rw [e])
  simp only [objects.same_object_as, objects.same_region_as, if_neg hne]

private theorem ntfnSameObjectLeftA (p badge : U64) (send recv : Bool) (c : capability.Cap)
    (h : ∀ b s r, c ≠ .Notification p b s r) :
    objects.same_object_as c (.Notification p badge send recv) = ok false := by
  cases c <;> try rfl
  case Notification q b s r =>
    have hne : p ≠ q := fun e => h b s r (by rw [e])
    simp only [objects.same_object_as, objects.same_region_as, if_neg hne]
  case IoPortControl =>
    simp only [objects.same_object_as, objects.same_region_as, bind_ok, Bool.false_eq_true, ↓reduceIte]

open Classical in
/-- Test finality of an occupied Notification slot using the current MDB.
The whole alias class determines the result of the adjacent-slot reads. -/
theorem ntfnConcreteFinalA {s : S} (hM : MdbLk st OS G s) (hRO : RngOneA64 st G s)
    (hK : KindA st OS s) (h0 : ∀ w ∈ OS, w ≠ 0#u64)
    {x p badge : U64} {send recv : Bool} (hx : x ∈ OS)
    (hcx : capA st s x = .Notification p badge send recv) :
    cdt.is_final_capability_with_cap st s x (.Notification p badge send recv) =
      ok (decide (∀ w ∈ OS, w ≠ x → ∀ b u v, capA st s w ≠ .Notification p b u v)) := by
  by_cases hu : ∀ w ∈ OS, w ≠ x → ∀ b u v, capA st s w ≠ .Notification p b u v
  · rw [decide_eq_true hu]
    let prev := L.mem s (wa x 16#u64)
    let next := NxA st s x
    have hxm : x ∈ G.flatten := (hM.members x).2 ⟨hx, by rw [hcx]; simp⟩
    have hL := hM.lkF h0
    have hprev : prev ≠ 0#u64 →
        objects.same_object_as (capA st s prev) (.Notification p badge send recv) = ok false :=
      fun hn => ntfnSameObjectLeftA _ _ _ _ _ (hu prev ((hM.members prev).1 (hL.pvm x hxm hn)).1 (hL.pvne x hxm))
    have hnext : next ≠ 0#u64 →
        objects.same_object_as (.Notification p badge send recv) (capA st s next) = ok false :=
      fun hn => ntfnSameObjectRightA _ _ _ _ _ (hu next ((hM.members next).1 (hL.nxm x hxm hn)).1 (hL.nxne x hxm))
    have hread : (do
        let b ← obj.Slot.is_null prev
        if b then ok false else
          let c ← obj.Slot.cap st prev s
          objects.same_object_as c (.Notification p badge send recv)) = ok false := by
      by_cases hp : prev = 0#u64
      · simp [obj.Slot.is_null, hp]
      · simp [obj.Slot.is_null, hp, capA_eq, hprev hp]
    unfold cdt.is_final_capability_with_cap
    rw [slot_prev_eq, bind_ok, ← Std.bind_assoc (obj.Slot.is_null prev), hread, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, next_eq, bind_ok]
    change (do
      let b ← obj.Slot.is_null next
      if b then ok true else
        let c ← obj.Slot.cap st next s
        let q ← objects.same_object_as (.Notification p badge send recv) c
        ok (!q)) = _
    by_cases hn : next = 0#u64
    · simp [obj.Slot.is_null, hn]
    · simp [obj.Slot.is_null, hn, capA_eq, hnext hn]
  · rw [decide_eq_false hu]
    push_neg at hu
    obtain ⟨y, hy, hne, b, u, v, hcy⟩ := hu
    obtain ⟨z, hz, ⟨b', u', v', hcz⟩, hn | hp⟩ := ntfnNeighbourA hM hRO hK hx hy hne hcx hcy
    · have h := is_final.false_next hcx hn (h0 z hz) hcz (by
        simp only [objects.same_object_as, objects.same_region_as, if_true])
      unfold cdt.is_final_capability at h
      simpa only [capA_eq, hcx, bind_ok] using h
    · have h := is_final.false_prev hcx hp (h0 z hz) hcz (by
        simp only [objects.same_object_as, objects.same_region_as, if_true])
      unfold cdt.is_final_capability at h
      simpa only [capA_eq, hcx, bind_ok] using h

private theorem ntfnSlotAbsA {th : TypedHeapA} {kb y : U64}
    (hp : PlaceA th kb) (hy : IsSlotA th y) : ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = y := by
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
  · refine ⟨(specPtr p, bitsOfA i r), ⟨p, rfl, Or.inl (by simpa using hr)⟩, ?_⟩
    change slotAddrA (specPtr p) (ofBl (bitsOfA i r)) = _
    rw [ofBl_bitsOfA i r (by have := cnode_r hp hr; omega), Nat.mod_eq_of_lt hi]
  · refine ⟨(specPtr p, tcbCnodeIndex i), ⟨p, rfl, Or.inr ⟨ht, i, hi, rfl⟩⟩, ?_⟩
    change slotAddrA (specPtr p) (ofBl (tcbCnodeIndex i)) = _
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]

private theorem ntfnFinalSlotGetA {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit}
    (H : StateRelA th mem σ) {sl : CslotPtr} (hs : AbsSlotA th sl) :
    ∃ c, (getCap (Z := Unit) sl σ).1 = {(c, σ)} ∧ CapRelA (capAtA mem (cslotAddrA sl)) c := by
  obtain ⟨o, idx⟩ := sl
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hs
  · simp only at e1 hc
    subst e1
    obtain ⟨cs, hk, hwf, hr⟩ := H.cnode p _ hc
    obtain ⟨c, ha, hrel⟩ := hr idx rfl
    exact ⟨c, congrArg Prod.fst (getCap_cnodeA hk hwf ha), hrel⟩
  · simp only at e1 e2
    subst e1 e2
    obtain ⟨x, hk, hr⟩ := H.tcb p ht
    obtain ⟨c, ha, hrel⟩ := hr i hi
    refine ⟨c, congrArg Prod.fst (Endp.getCap_tcb_eqA hk ha), ?_⟩
    unfold cslotAddrA
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]
    exact hrel

private theorem ntfnGenRefsA (p b : U64) (u v : Bool) :
    genObjRefs (absCapA (.Notification p b u v)) = {GenObjRef.objRef (specPtr p)} := by
  simp [absCapA, genObjRefs, objRefs, capIrqs, capIrqOpt, archCapSetMap]

open Classical in
/-- Match the adjacent-slot test against the abstract last-cap test.
[J] Every abstract slot naming the notification is represented by a
typed concrete Notification slot, using the frozen heap correspondence. -/
theorem ntfnFinality_refinesA {s : S} {σ : State Unit} {th : TypedHeapA}
    (H : StateRelA th (L.mem s) σ) (hp : PlaceA th (L.ksb s))
    (hM : MdbLk st OS G s) (hRO : RngOneA64 st G s) (hK : KindA st OS s)
    (h0 : ∀ w ∈ OS, w ≠ 0#u64)
    (hsub : ∀ w, IsSlotA th w → w ∈ OS)
    (hslot : ∀ w ∈ OS, ¬ IsSlotA th w → capA st s w = .Null)
    {sl : CslotPtr} (hsl : AbsSlotA th sl) {p b : U64} {u v : Bool}
    (hc : capAtA (L.mem s) (cslotAddrA sl) = .Notification p b u v)
    (cover : ∀ q c, (getCap (Z := Unit) q σ).1 = {(c, σ)} →
      GenObjRef.objRef (specPtr p) ∈ genObjRefs c →
      AbsSlotA th q ∧ ∃ b' u' v', capA st s (cslotAddrA q) = .Notification p b' u' v') :
    cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.Notification p b u v) =
      ok (decide (isFinalCap' (absCapA (.Notification p b u v)) σ)) := by
  have hx := hsub _ (hsl.isSlot hp)
  have hc' : capA st s (cslotAddrA sl) = .Notification p b u v := (capAtA_eq (st := st) s _).symm.trans hc
  rw [ntfnConcreteFinalA hM hRO hK h0 hx hc']
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  let cap := absCapA (.Notification p b u v)
  let overlaps : Set CslotPtr := {q | ∃ c, (getCap (Z := Unit) q σ).1 = {(c, σ)} ∧
    genObjRefs cap ∩ genObjRefs c ≠ ∅}
  have hself : sl ∈ overlaps := by
    obtain ⟨c, hget, hrel⟩ := ntfnFinalSlotGetA H hsl
    rw [hc] at hrel
    have he : cap = c := hrel.2
    refine ⟨cap, hget.trans (by rw [he]), ?_⟩
    simp [cap, ntfnGenRefsA]
  constructor
  · intro alone
    refine ⟨sl, Set.ext fun q => ⟨?_, fun eq => (Set.mem_singleton_iff.1 eq).symm ▸ hself⟩⟩
    rintro ⟨c, hget, hov⟩
    have hmem : GenObjRef.objRef (specPtr p) ∈ genObjRefs c := by
      by_contra hn
      apply hov
      rw [ntfnGenRefsA]
      exact Set.eq_empty_iff_forall_notMem.2 (fun y hy => hn ((Set.mem_singleton_iff.1 hy.1) ▸ hy.2))
    obtain ⟨hq, b', u', v', h'⟩ := cover q c hget hmem
    by_cases he : cslotAddrA q = cslotAddrA sl
    · exact Set.mem_singleton_iff.2 (cslotAddrA_inj hp hq hsl he)
    · exact (alone _ (hsub _ (hq.isSlot hp)) he b' u' v' h').elim
  · rintro ⟨q0, hq0⟩ w hw hne b' u' v' hwc
    change overlaps = {q0} at hq0
    have hwslot : IsSlotA th w := by
      by_contra h
      rw [hslot w hw h] at hwc
      cases hwc
    obtain ⟨q, hq, ha⟩ := ntfnSlotAbsA hp hwslot
    have hqmem : q ∈ overlaps := by
      obtain ⟨c, hg, hrel⟩ := ntfnFinalSlotGetA H hq
      rw [ha, capAtA_eq, hwc] at hrel
      refine ⟨c, hg, ?_⟩
      rw [← hrel.2]
      simp [cap, ntfnGenRefsA]
    rw [hq0] at hqmem hself
    have eq : q = sl := (Set.mem_singleton_iff.1 hqmem).trans (Set.mem_singleton_iff.1 hself).symm
    exact hne (ha.symm.trans (congrArg cslotAddrA eq))


end
end
end Fl4ProofsA64.P3
