/-
P3 (aarch64, A64-P3 Untyped W3, spec side): **the outcome of FL4's `retype_region`** (`retypeRegionWith
fl4ObjBitsApi`), and the `σ'` side of `scSize` and `DevFrDisjA` from it (lead 01:24Z).

* `utRetStA`: the state with the default object at each new address; `utRetRegion_memA`: it is an outcome;
  `utRetSt_kheapA`: its heap.
* `utRet_ptrA`: the spec's addresses are `specPtr` of FL4's (`bjA`); `utRet_bitsA`: the sizes agree.
* `utRetSpec_scA`: `utEnd_scSizeA`'s spec split (`hold`, `hnew`).
* `utRetSpec_dataPageA`: `utEnd_devFrDisjA`'s spec premise `hσ`.

This is `retype_region`'s outcome only. The rest of `invoke_untyped` (the untyped's `set_cap`, `init_arch_objects`,
`create_cap`) and FL4's `vcpu::init` step are not composed here, so that they keep SC objects and data pages is not
yet proved.

No named premise: that no new address is the idle-SC anchor or the current core's idle SC is proved
(`utRet_anchorA`, from `IdleAnchorOffA`; `utRet_idleScA`, the current idle SC being a kept heap SC).
-/
import Fl4ProofsA64.P3.UtRtEndA
import Fl4ProofsA64.P3.UtDecodeA
import Fl4ProofsA64.P3.JointA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Classical

noncomputable section

open Fl4SpecA64 Fl4Spec

/-- The state after `retype_region` over `addrs`. -/
def utRetStA (t : ApiObjectType) (dev : Bool) (bits : Nat) (addrs : List ObjRef) (σ : State Unit) : State Unit :=
  { σ with kheap := (addrs.foldr (fun p kh => Function.update kh p (some (defaultObject t dev bits σ.curDomain)))
      σ.kheap : ObjRef → Option KernelObject) }

private theorem ut_foldr_updA {α β : Type} [DecidableEq α] (v : β) (kh : α → Option β) (l : List α) (q : α) :
    (l.foldr (fun p kh => Function.update kh p (some v)) kh) q = if q ∈ l then some v else kh q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases h : q = a
    · subst h; rw [Function.update_self, ite_eq_left (Or.inl rfl)]
    · rw [Function.update_of_ne h, ih]
      simp [h]

theorem utRetSt_kheapA (t : ApiObjectType) (dev : Bool) (bits : Nat) (addrs : List ObjRef) (σ : State Unit)
    (q : ObjRef) : (utRetStA t dev bits addrs σ).kheap q =
      if q ∈ addrs then some (defaultObject t dev bits σ.curDomain) else σ.kheap q :=
  ut_foldr_updA _ _ _ _

/-- `retype_region` of a non-untyped type has the outcome `utRetStA`. -/
theorem utRetRegion_memA {t : ApiObjectType} (ht : t ≠ .untyped) (ptr : ObjRef) (n bits : Nat) (dev : Bool)
    (σ : State Unit) :
    (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t,
        utRetStA t dev bits (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t) σ) ∈
      (retypeRegionWith (Z := Unit) fl4ObjBitsApi ptr n bits t dev σ).1 := by
  unfold retypeRegionWith
  refine ⟨(2 ^ fl4ObjBitsApi t bits, σ), Set.mem_singleton _, ?_⟩
  refine ⟨(fl4RetypeAddrs fl4ObjBitsApi ptr n bits t, σ), Set.mem_singleton _, ?_⟩
  refine ⟨((), utRetStA t dev bits (fl4RetypeAddrs fl4ObjBitsApi ptr n bits t) σ), ?_, Set.mem_singleton _⟩
  unfold NonDet.when
  simp only [ne_eq, ht, not_false_eq_true, ↓reduceIte]
  refine ⟨(σ.kheap, σ), Set.mem_singleton _, ?_⟩
  refine ⟨(σ.curDomain, σ), Set.mem_singleton _, ?_⟩
  exact ⟨((fl4RetypeAddrs fl4ObjBitsApi ptr n bits t).foldr
    (fun p kh => Function.update kh p (some (defaultObject t dev bits σ.curDomain))) σ.kheap, σ),
    Set.mem_singleton _, Set.mem_singleton _⟩

/-- The spec's object size is FL4's. -/
theorem utRet_bitsA {nt us : U64} {t : ApiObjectType} (h : objTypeOfA nt.val = some t) (hus : us.val < 64) :
    fl4ObjBitsApi t us.val = (zA nt.val us).val := by
  obtain ⟨hn, hz, -⟩ := objTypeOfA_some h us.val
  rw [hz, zA_valA nt us hn hus]

/-- The spec's `j`-th address is FL4's. -/
theorem utRet_ptrA (base z : U64) (j : Nat) : ptrAdd (specPtr base) (j * 2 ^ z.val) = specPtr (bjA base z j) := by
  have e : (bjA base z j).bv = base.bv + BitVec.ofNat 64 (j * 2 ^ z.val) := by
    show BitVec.ofNat 64 (base.val + j * 2 ^ z.val) = _
    rw [BitVec.ofNat_add]
    congr 1
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simpa using base.hBounds))
  unfold specPtr ptrAdd
  rw [e]
  ac_rfl

theorem utRet_addrs_memA {nt us base : U64} {t : ApiObjectType} (h : objTypeOfA nt.val = some t) (hus : us.val < 64)
    {len : Nat} {q : ObjRef} :
    q ∈ fl4RetypeAddrs fl4ObjBitsApi (specPtr base) len us.val t ↔
      ∃ j < len, q = specPtr (bjA base (zA nt.val us) j) := by
  unfold fl4RetypeAddrs
  rw [utRet_bitsA h hus, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.1 hj, utRet_ptrA _ _ _⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.2 hj, utRet_ptrA _ _ _⟩

theorem ut_specPtr_injA {a b : U64} (h : specPtr a = specPtr b) : a = b := by
  have := congrArg fl4Ptr h
  rwa [fl4Ptr_specPtr, fl4Ptr_specPtr] at this

/-- No new base is the idle-SC anchor: `IdleAnchorOffA` keeps its page off every untyped. -/
theorem utRet_anchorA {S : Type} {st : machine.Store S} [LawfulStore st] {OS1 : Set U64} {s1 : S}
    (ha : IdleAnchorOffA (st := st) OS1 s1) {slot p sb fi1 b : U64} {dev : Bool} (hs : slot ∈ OS1)
    (hc : capA st s1 slot = .Untyped p sb fi1 dev) (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 2 ^ sb.val) :
    specPtr b ≠ idleScPtr := fun e => by
  have eb : fl4Ptr idleScPtr = b := by rw [← e, fl4Ptr_specPtr]
  have := ha slot hs p sb fi1 dev hc
  rw [eb] at this
  rcases this with g | g <;> omega

/-- No new base is the current core's idle SC: that SC is a kept heap SC, and no kept object is at a new base. -/
theorem utRet_idleScA {H1 : Heap} {m : McState} {c0 b : U64} (hid : m.idleScOf m.curCore = specPtr c0)
    (hc0 : c0 ∈ H1.scs) (hfree : H1 b = none) : specPtr b ≠ m.idleScOf m.curCore := fun e => by
  rw [hid] at e
  obtain ⟨z, hz⟩ := hc0
  rw [← ut_specPtr_injA e, hfree] at hz
  cases hz

/-- `utRet_idleScA`'s two facts from the record's scheduler relation: the current core's `IDLE_SC` word. -/
theorem utRet_idleScOfA {S : Type} {st : machine.Store S} [L : LawfulStore st] {T C Cs : Set U64}
    {curOf curScOf : CoreId → ObjRef} {s : S} {σ : State Unit} {m : McState}
    (R : SchedRelA (L := L) T C Cs curOf curScOf s σ m) :
    m.idleScOf m.curCore = specPtr (L.mem s (L.nodeAt s (L.cpu s) layout.node.IDLE_SC)) := by
  rw [R.core]; exact R.idleScOf _ R.cpuCs

/-- **`scSize`'s spec split** (`utEnd_scSizeA`'s `hold` and `hnew`). `hfree`: no kept heap object at a new base;
`hanchor` / `hidle`: `utRet_anchorA` / `utRet_idleScA`. -/
theorem utRetSpec_scA {nt us aligned : U64} {t : ApiObjectType} (h : objTypeOfA nt.val = some t)
    (hus : us.val < 64) {len : Nat} {H1 : Heap} {m : McState} (σ : State Unit) (dev : Bool)
    (hfree : ∀ j, j < len → H1 (bjA aligned (zA nt.val us) j) = none)
    (hanchor : ∀ j, j < len → specPtr (bjA aligned (zA nt.val us) j) ≠ idleScPtr)
    (hidle : ∀ j, j < len → specPtr (bjA aligned (zA nt.val us) j) ≠ m.idleScOf m.curCore) :
    let σ' := utRetStA t dev us.val (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) len us.val t) σ
    (∀ c ∈ H1.scs, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c)) ∧
      (nt.val = 5 → ∀ j, j < len → σ'.kheap (scNameA m (bjA aligned (zA nt.val us) j)) =
        some (.schedContext defaultSchedContext (us.val - minSchedContextBits))) := by
  intro σ'
  refine ⟨fun c hc => ?_, fun h5 j hj => ?_⟩
  · rw [utRetSt_kheapA, ite_eq_right]
    rw [utRet_addrs_memA h hus]
    rintro ⟨j, hj, e⟩
    unfold scNameA at e
    split_ifs at e with hi
    · exact hanchor j hj e.symm
    · have ec := ut_specPtr_injA e
      obtain ⟨z, hz⟩ := hc
      rw [ec, hfree j hj] at hz
      cases hz
  · have en : scNameA m (bjA aligned (zA nt.val us) j) = specPtr (bjA aligned (zA nt.val us) j) :=
      ite_eq_right (hidle j hj)
    have et : t = .schedContextObject := (objTypeOfA_some h us.val).2.2.2.2.2.2 h5
    rw [en, utRetSt_kheapA, ite_eq_left ((utRet_addrs_memA h hus).2 ⟨j, hj, rfl⟩), et]
    rfl

/-- **`DevFrDisjA`'s spec premise** (`utEnd_devFrDisjA`'s `hσ`): objects off the untyped's free part are kept. -/
theorem utRetSpec_dataPageA {nt us aligned p sb fi1 : U64} {t : ApiObjectType} (h : objTypeOfA nt.val = some t)
    (hus : us.val < 64) {len : Nat} (σ : State Unit) (dev : Bool)
    (hin : ∀ j, j < len → p.val + fi1.val ≤ (bjA aligned (zA nt.val us) j).val ∧
      (bjA aligned (zA nt.val us) j).val < p.val + 2 ^ sb.val) :
    ∀ q : U64, ¬ (p.val + fi1.val ≤ q.val ∧ q.val < p.val + 2 ^ sb.val) →
      (utRetStA t dev us.val (fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned) len us.val t) σ).kheap (specPtr q) =
        σ.kheap (specPtr q) := by
  intro q hq
  rw [utRetSt_kheapA, ite_eq_right]
  rw [utRet_addrs_memA h hus]
  rintro ⟨j, hj, e⟩
  exact hq (ut_specPtr_injA e ▸ hin j hj)

end

end Fl4ProofsA64.P3
