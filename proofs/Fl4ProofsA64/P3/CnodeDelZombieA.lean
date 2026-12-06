/-
P3 (AArch64, A64-P3 CNode wave 2): **the zombie write of the deletion** (x86 `P3/DelOps.set_zombie`): `set_cap` of a
`Zombie` over the slot holding the CNode / thread cap being finalised, or over the same zombie counted down.

* **`setCap_oneA`**: the spec's `set_cap` of a typed slot has one outcome.
* **`set_zombie_sA`**: FL4's write refines it, keeping `DStateA` (the ghost unchanged).

The caller gives the shape of the old cap: a range key of base `p` and of the zombie's class, and either the only range
key of base `p` or already a zombie over it (A64 P1's `ZrA`).

No named premise (`DStateA`'s [J] facts are kept).
-/
import Fl4ProofsA64.P3.CnodeDelStepA
import Fl4ProofsA64.P1.MdbFin

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec's one outcome -/

theorem getObject_oneA {σ : Fl4SpecA64.State Unit} {p : ObjRef} {ko : KernelObject} (hk : σ.kheap p = some ko) :
    getObject (Z := Unit) p σ = ({(ko, σ)}, False) := by
  simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl

theorem setObject_oneA {σ : Fl4SpecA64.State Unit} {p : ObjRef} {ko ko' : KernelObject}
    (hk : σ.kheap p = some ko) (ht : aType ko = aType ko') :
    setObject (Z := Unit) p ko' σ = ({((), setObjA σ p ko')}, False) := by
  unfold setObject
  show (getObject p >>= _) σ = _
  rw [nd_bind_singleA (getObject_oneA hk)]
  have h2 : (NonDet.assert (aType ko = aType ko') : NonDet (State Unit) Unit) σ = ({((), σ)}, False) := by
    simp [NonDet.assert, ht]
  show (NonDet.assert _ >>= _) σ = _
  rw [nd_bind_singleA h2]
  have h3 : (NonDet.get : NonDet (State Unit) (State Unit)) σ = ({(σ, σ)}, False) := rfl
  show (NonDet.get >>= _) σ = _
  rw [nd_bind_singleA h3]
  rfl

/-- **`set_cap` of a typed slot has one outcome**, with the CSpace relation after it. -/
theorem setCap_oneA {th : TypedHeapA} {kb : U64} {mem mem' : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th mem σ) (hP : PlaceA th kb) {sl : CslotPtr} (hs : AbsSlotA th sl) {a : Cap}
    (hca : CapRelA (capAtA mem' (cslotAddrA sl)) a)
    (hcap : ∀ y, IsSlotA th y → y ≠ cslotAddrA sl → capAtA mem' y = capAtA mem y) :
    ∃ σ', setCap (Z := Unit) a sl σ = ({((), σ')}, False) ∧ StateRelA th mem' σ' ∧ SpecSlotA σ σ' ∧
      σ'.cdt = σ.cdt ∧ σ'.isOriginalCap = σ.isOriginalCap := by
  obtain ⟨o, hm, hR', hS⟩ := hR.setAbsA hP hs hca hcap
  have one : ∃ o', setCap (Z := Unit) a sl σ = ({((), setObjA σ sl.1 o')}, False) := by
    obtain ⟨q, idx⟩ := sl
    obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hs
    · simp only at e1 hc
      subst e1
      obtain ⟨cs, hk, hwf, -⟩ := hR.cnode p _ hc
      have hd : idx ∈ dom cs := by rw [hwf]; rfl
      have hty : aType (.cnode idx.length cs) = aType (.cnode idx.length (Function.update cs idx (some a))) := by
        simp only [aType, hwf, wf_updA a hwf rfl, ↓reduceIte]
      refine ⟨.cnode idx.length (Function.update cs idx (some a)), ?_⟩
      unfold setCap
      show (getObject _ >>= _) σ = _
      rw [nd_bind_singleA (getObject_oneA hk)]
      simp only [hd, hwf, and_self, ↓reduceIte]
      rw [nd_pure_bindA]
      exact setObject_oneA hk hty
    · simp only at e1 e2
      subst e1 e2
      obtain ⟨x, hk, -⟩ := hR.tcb p ht
      refine ⟨.tcb (tcbSetA x i a), ?_⟩
      have hset : ∀ x' : Tcb, setObject (Z := Unit) (specPtr p) (.tcb x') σ =
          ({((), setObjA σ (specPtr p) (.tcb x'))}, False) := fun x' => setObject_oneA hk rfl
      unfold tcbSlotsA at hi
      have e : ∀ j, j < 8 → (tcbCnodeIndex i = tcbCnodeIndex j ↔ i = j) := fun j hj => tcbIdx_eq (by omega) hj
      unfold setCap
      show (getObject _ >>= _) σ = _
      rw [nd_bind_singleA (getObject_oneA hk)]
      simp only [tcbStage2Slot, tcbHighVSpaceSlot, e 0 (by decide), e 1 (by decide), e 2 (by decide),
        e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide)]
      unfold tcbSetA
      split_ifs <;> first | omega | (rw [nd_pure_bindA]; exact hset _)
  obtain ⟨o', h1⟩ := one
  have e : setObjA σ sl.1 o = setObjA σ sl.1 o' := by
    have := hm; rw [h1] at this
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 this)).2
  rw [e] at hR' hS
  exact ⟨_, h1, hR', hS, rfl, rfl⟩

/-! ## The zombie write -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- [J] `IrqRunA` with the ghost kept, when no handler cap appears or goes. -/
theorem IrqRunA.keepIrq {G : List (List U64)} {s s' : S} (h : IrqRunA st G s)
    (hc : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i) :
    IrqRunA st G s' := by
  refine ⟨fun y hy y' hy' i k k' => h.one y hy y' hy' i ((hc y hy i).1 k) ((hc y' hy' i).1 k'),
    fun ch hch a b c y z y' i ha hb hc' hab hbc ky ky' => ?_⟩
  have mem : ∀ {n : Nat} {w : U64}, ch[n]? = some w → w ∈ G.flatten := fun e =>
    List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? e⟩
  exact (hc z (mem hb) i).2 (h.chunk ch hch a b c y z y' i ha hb hc' hab hbc ((hc y (mem ha) i).1 ky)
    ((hc y' (mem hc') i).1 ky'))

variable {T Ω Sg OS : Set U64} {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- **The zombie write** (module docstring). -/
theorem set_zombie_sA (hO : OSOK T Ω Sg OS) (D : DStateA st th OS s σ G)
    {sl : CslotPtr} (hA : AbsSlotA th sl) {p t n : U64} (hp : Canon p)
    (hwf : CapWfA (.Zombie p t n)) (hzok : ZOKA th p t n)
    (hk0 : RngKeyA (capA st s (cslotAddrA sl))) (hp0 : ptrA (capA st s (cslotAddrA sl)) = p)
    (hcls : clsA (.Zombie p t n) = clsA (capA st s (cslotAddrA sl)))
    (hu : (∀ y ∈ OS, y ≠ cslotAddrA sl → RngKeyA (capA st s y) → ptrA (capA st s y) ≠ p) ∨
      ∃ n0, capA st s (cslotAddrA sl) = .Zombie p t n0) :
    obj.Slot.set_cap st (cslotAddrA sl) s (.Zombie p t n) ⦃ s' =>
      SlotFrameA (st := st) T OS s s' ∧ capA st s' (cslotAddrA sl) = .Zombie p t n ∧
      (∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y) ∧
      ∃ σ', setCap (Z := Unit) (absCapA (.Zombie p t n)) sl σ = ({((), σ')}, False) ∧ SpecSlotA σ σ' ∧
        DStateA st th OS s' σ' G ∧ ZombMdbA st G.chains (cslotAddrA sl) s s' ⦄ := by
  have hP := D.place
  set x := cslotAddrA sl with hxdef
  have hxO : x ∈ OS := D.mem_slot hA
  have hxs : IsSlotA th x := hA.isSlot hP
  have ht : t.val < 256 := by
    have h : t.val ≤ 64 ∨ t.val = 65 := hzok.kind
    omega
  have hd : capability.Cap.decode (zw p t) n = ok (.Zombie p t n) := by
    have := decode_zw p t n hp
    rwa [and255 ht] at this
  have hwp := W7.obj.Slot.set_cap.capw (st := st) (osw hO hxO) (s := s) (c := .Zombie p t n)
  have hzf := ZombiesFinal.setZ hO D.zf hxO hp (t := t) (n := n) ⟨hk0, hp0, hu⟩
  rw [set_cap_zombie, WP.spec_ok] at hwp hzf ⊢
  set s' := L.wr (L.wr s x (zw p t)) (wa x 8#u64) n with hs'
  have cx : capA st s' x = .Zombie p t n := capA_wr2_self hO hxO hd
  have co : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y := fun y hy e => capA_wr2_other hO hxO hy e
  have hl : ∀ y ∈ OS, L.mem s' (wa y 16#u64) = L.mem s (wa y 16#u64) ∧
      L.mem s' (wa y 24#u64) = L.mem s (wa y 24#u64) := set_cap_links hO hxO
  have kz : RngKeyA (.Zombie p t n : capability.Cap) := RngKeyA.zombie _ _ _
  have hc0 : capA st s x ≠ .Null := fun e => RngKeyA.not_null (e ▸ hk0)
  have hzn : (.Zombie p t n : capability.Cap) ≠ .Null := fun e => by cases e
  have hrel : CapRelA (capAtA (L.mem s') x) (absCapA (.Zombie p t n)) := by
    show CapRelA (capA st s' x) _
    rw [cx]; exact ⟨hwf, rfl⟩
  have hcapT : ∀ y, IsSlotA th y → y ≠ x → capAtA (L.mem s') y = capAtA (L.mem s) y :=
    fun y hy e => co y (D.sub y hy) e
  obtain ⟨σ', hset, hR', hSS, hcdt, hio⟩ := setCap_oneA D.rel hP hA hrel hcapT
  have hmem : ((), σ') ∈ (setCap (Z := Unit) (absCapA (.Zombie p t n)) sl σ).1 := by rw [hset]; rfl
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((D.lk.members y).1 hy).1
  have kk : RngKeyA (.Zombie p t n : capability.Cap) ↔ RngKeyA (capA st s x) := ⟨fun _ => hk0, fun _ => kz⟩
  have cl : RngKeyA (capA st s x) → clsA (.Zombie p t n) = clsA (capA st s x) := fun _ => hcls
  -- the chain facts, the ghost kept
  have hlk : MdbLk st OS G.chains s' := D.lk.set_cap hO hxO hd hzn hc0
  have hrng : RngOneA64 st G.chains s' := D.rng.set_cap hO inOS hxO hd kk cl
  have hcl' : ClsA st OS s' := D.cls.set_cap hO hxO hd kk cl
  have hnl : NullLk st OS s' := D.nl.set_cap hO hxO hd hzn
  have hkind : KindA st OS s' := by
    rcases hu with hu | ⟨n0, hz0⟩
    · refine ⟨fun y hy y' hy' ky ky' hpe => ?_⟩
      by_cases e1 : y = x
      · by_cases e2 : y' = x
        · rw [e1, e2]
        · rw [e1, cx, co y' hy' e2, ptrA_zombie] at hpe
          rw [co y' hy' e2] at ky'
          exact absurd hpe.symm (hu y' hy' e2 ky')
      · by_cases e2 : y' = x
        · rw [e2, cx, co y hy e1, ptrA_zombie] at hpe
          rw [co y hy e1] at ky
          exact absurd hpe (hu y hy e1 ky)
        · rw [co y hy e1] at ky hpe ⊢
          rw [co y' hy' e2] at ky' hpe ⊢
          exact D.kind.kind y hy y' hy' ky ky' hpe
    · refine D.kind.set_cap hO hxO hd kk fun _ => ?_
      rw [hz0, ptrA_zombie, ptrA_zombie]; exact ⟨rfl, rfl⟩
  have hua : UA (.Zombie p t n) (capA st s x) :=
    ⟨kz.1.trans hk0.1.symm, (ptrA_zombie _ _ _).trans hp0.symm, congrArg Prod.snd hcls,
      kz.2.1.trans hk0.2.1.symm, fun _ _ _ _ e => by cases e⟩
  have hut : UtInvA st OS G.par s' := by
    refine D.tree.ut.recap D.tree.parIn fun y hy => ?_
    by_cases e : y = x
    · rw [e, cx]; exact hua
    · rw [co y hy e]; exact UA.refl _
  have htree : TreeA st OS G.chains G.par s' := ⟨hlk, D.tree.tree, hut⟩
  have hnul' : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s' y = .Null := fun y hy hn => by
    rw [co y hy (fun e => hn (e ▸ hxs))]; exact D.nul y hy hn
  have hcdtR : CdtRelA st th s' σ' G := by
    have C := D.cdt
    refine ⟨cdtTree_of htree D.sub hnul', fun sl' h' => ?_, fun sl' q h' => ?_, fun sl' h' => ?_,
      C.par_slot, fun a' b' h' => ?_⟩
    · rw [hcdt]; exact C.cdt sl' h'
    · rw [hcdt] at h'; exact C.cdt_slot sl' q h'
    · rw [hio, C.orig sl' h']
      unfold revA
      rw [(hl _ (D.mem_slot h')).2]
    · obtain ⟨par', -, rfl⟩ := C.par_slot a' b' h'
      have hb : b' ∈ OS := (D.tree.parIn _ _ h').2
      unfold revA
      rw [(hl _ hb).2]
      exact C.prev _ _ h'
  have H : SchedFrA σ σ' := setCap_ndr _ _ σ _ hmem
  have W : WfKeepA σ σ' := setCap_wfA _ _ σ _ hmem
  have hD' : DStateA st th OS s' σ' G := by
    refine
      { rel := hR', place := (by rw [hwp.1]; exact D.place), cov := D.cov.step H W, lk := hlk, rng := hrng, kind := hkind,
        cls := hcl', zf := hzf, nz := D.nz, sub := D.sub, nul := hnul', fr := ?_, irq := ?_, cdt := hcdtR,
        tree := htree, nl := hnl, zw := ?_,
        cv := fun y hy => by
          by_cases e : y = x
          · rw [e, cx]; trivial
          · rw [co y hy e]; exact D.cv y hy }
    · have hr : ∀ z ∈ OS, Fl4ProofsA64.P1.W7.R.ST.revA st s' z = Fl4ProofsA64.P1.W7.R.ST.revA st s z := fun z hz => by
        unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [(hl z hz).2]
      have fz : isFrA (capA st s x) = false := by have := hk0.2.2; simpa using this
      refine D.fr.of (fun y hy f => ?_) (fun y hy k => ?_) (D.fr.2.2.tr (fun y hy p rt mp e asid va hcy => ?_)
        (fun z hz pz => ?_))
      · by_cases e : y = x
        · rw [e, cx] at f; cases f
        · rw [co y hy e] at f ⊢; exact ⟨y, hy, f, rfl, rfl⟩
      · by_cases e : y = x
        · rw [e, cx, ptrA_zombie]; exact ⟨x, hxO, hk0, hp0⟩
        · rw [co y hy e] at k ⊢; exact ⟨y, hy, k, rfl⟩
      · have ne : y ≠ x := fun h => by rw [h, cx] at hcy; cases hcy
        exact ⟨y, hy, p, rt, mp, e, asid, va, by rw [← co y hy ne]; exact hcy, by rw [co y hy ne], by rw [co y hy ne]⟩
      · by_cases e : z = x
        · refine ⟨x, hxO, hk0.1, ?_, ?_, fun f _ => ?_⟩
          · rw [e, cx]; exact hua.base
          · rw [e, cx]; exact hua.top
          · rw [fz] at f; cases f
        · exact ⟨z, hz, by rw [← co z hz e]; exact pz, by rw [co z hz e], by rw [co z hz e],
            fun f r => ⟨by rw [co z hz e]; exact f, by rw [hr z hz]; exact r⟩⟩
    · refine D.irq.keepIrq fun y hy i => ?_
      by_cases e : y = x
      · rw [e, cx]
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        rw [h] at hk0
        have e1 := physA_eq (.IrqHandler i)
        simp only [objects.cap_is_physical] at e1
        have e2 := hk0.1
        rw [← okinj e1] at e2
        exact absurd e2 Bool.false_ne_true
      · rw [co y (inOS y hy) e]
    · intro y hy p' zt' n' h
      by_cases e : y = x
      · rw [e, cx] at h; cases h; exact hzok
      · rw [co y (D.sub y hy) e] at h; exact D.zw y hy p' zt' n' h
  have hmw : ZombMdbA st G.chains x s s' :=
    { next := fun a ha => by unfold NxA; rw [(hl a (inOS a ha)).2]
      rev := fun a ha => by unfold Fl4ProofsA64.P1.W7.R.ST.revA; rw [(hl a (inOS a ha)).2]
      fb := fun a ha => by unfold fbA; rw [(hl a (inOS a ha)).2]
      cover := fun _ => by rw [cx]; exact hua }
  exact ⟨hwp, cx, co, σ', hset, hSS, hD', hmw⟩

end

end

end Fl4ProofsA64.P3
