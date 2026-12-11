import Fl4ProofsA64.P3.A64WitUtTopA
import Fl4ProofsA64.P1.S1aActUtPin

/-!
P3 (aarch64, Wave 33 slot 4, pin 2): **the end state of the witness's Retype holds an Endpoint cap in root slot `1000`.**

* **`ut_specSlot`**: every outcome of the spec's invocation writes the default Endpoint cap into root CNode slot `1000`.
* **`ut_scopeSlot`**: the same for every `σ'` of the outcome predicate of any `UtScopeA` arm at the Retype message (only `retypeRst` applies).
* **`ut_capOfRel`**: in an FL4 state related to such a spec state, `capA` of root slot `1000` is an Endpoint cap on the Untyped's base.

Wave 34: **`ut_specSlotF`**, **`ut_scopeSlotF`** also say the other root slots are as before (apart from `53` and `1000`); `ut_specSlot`, `ut_scopeSlot` are their corollaries.

Premises: [W] `OpaqueUtWA`, `UtUw uw` (as `wit_utScopeU`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSu r wNow mt sl uw

/-- `ut_specSlot` with the other root slots: apart from `53` and `1000` they are as before. -/
theorem ut_specSlotF {σ : State Unit}
    (hS : σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .endpointObject 0 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1) :
    ∃ cs, y.2.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap .endpointObject (specPtr (bwv UTb)) 0 false) ∧
      (∀ i < 8192, i ≠ 53 → i ≠ 1000 → cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i)) := by
  have h1 := invA64_memU (by decide) h
  rw [utInvoke_eqA] at h1
  rw [ExceptT.run_bind] at h1
  obtain ⟨⟨e, σr⟩, hr, h2⟩ := mem_bindA.1 h1
  have hr' : (e, σr) ∈ ((resetUntypedCap (Z := Unit) (w1RrSlotA 53)).run σ).1 := by
    simpa [NonDetE.whenE] using hr
  obtain ⟨he, hσ⟩ := Prod.mk.inj (reset_noopU hS hr')
  subst he
  subst hσ
  have h2' : y ∈ ((NonDetE.liftE (ε := Unit) (utRtBodyA (w1RrSlotA 53) (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .endpointObject 0 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σr).1 := h2
  rw [liftE_runD] at h2'
  obtain ⟨⟨a, σz⟩, hz, hyB⟩ := mem_bindA.1 h2'
  have e2 := mem_pureA hyB
  subst e2
  have W := utRtBody_invA hz (rS := 13) (csS := rootCsA 1) (by simpa [w1RrSlotA] using hS)
    (capS := .untypedCap false (specPtr (bwv UTb)) 20 0) (by simpa [w1RrSlotA] using rootCs_53)
    (by rw [List.length_singleton, addrs_UT]; simpa [w1RrSlotA] using hne)
    (fun d hd => by
      simp at hd
      subst hd
      exact ⟨⟨13, rootCsA 1, hS⟩, by simp [addrs_UT]; exact hne⟩)
  obtain ⟨-, hCn, -⟩ := W
  have off : specPtr (bwv RRb) ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr (bwv UTb))
      [(specPtr (bwv RRb), natToCref 13 1000)].length 0 .endpointObject := by
    rw [List.length_singleton, addrs_UT]; simpa using hne
  obtain ⟨k, -⟩ := hCn (specPtr (bwv RRb)) 13 _ (Or.inr off) (Function.update_self ..)
  have idx : ∀ i < 8192, natToCref 13 i = bitsOfA i 13 ∧ blvA (natToCref 13 i) = i := fun i hi => by
    have e : natToCref 13 i = bitsOfA i 13 := by
      rw [natToCref_utA 13 i (by norm_num), Nat.mod_eq_of_lt (by omega)]
    exact ⟨e, by rw [e, blvA_bitsOfA]; exact Nat.mod_eq_of_lt (by omega)⟩
  refine ⟨_, k, ?_, fun i hi h53 h1000 => ?_⟩
  · rw [List.length_singleton, addrs_UT]
    simp [utWritesA]
  · have ne1000 : natToCref 13 1000 ≠ natToCref 13 i := fun e => h1000 (by
      have := congrArg blvA e
      rw [(idx i hi).2, (idx 1000 (by norm_num)).2] at this
      exact this.symm)
    have ne53 : natToCref 13 i ≠ bitsOfA 53 13 := fun e => h53 (by
      have := congrArg blvA e
      rw [(idx i hi).2, blvA_bitsOfA] at this
      simpa using this)
    rw [utWritesA_off]
    · exact Function.update_of_ne ne53 _ _
    · intro x hx
      rw [List.length_singleton, addrs_UT] at hx
      simp at hx
      subst hx
      exact fun e => ne1000 (Prod.mk.inj e).2

/-- **Every outcome of the witness's invocation has the default Endpoint cap in root slot `1000`.** -/
theorem ut_specSlot {σ : State Unit}
    (hS : σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .endpointObject 0 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1) :
    ∃ cs, y.2.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap .endpointObject (specPtr (bwv UTb)) 0 false) := by
  obtain ⟨cs, h1, h2, -⟩ := ut_specSlotF hS hne h
  exact ⟨cs, h1, h2⟩

/-- **The type-specific facts of the Retype witness, for the object type `mn` and size `mu`** (Wave 36, [W] named premise of the generic witness leaves; `ut_pin_ep` proves it for the Endpoint).
Beyond `UtPinBase` (decode; every outcome succeeds, no `runningVM`): `slot`: every outcome of the invocation `retype … ot sz` writes the default cap of `ot` into root slot `1000` and leaves the other slots (but `53`) as before;
`cap`: in an FL4 state related to such a spec state, root slot `1000` holds a cap `c` such that a creation record's `newCapA` equal to `c` has type `mn` on the Untyped's base (and size `mu` for CNode / SC). -/
structure UtPin (mn mu : U64) (ot : ApiObjectType) (sz : Nat) : Prop extends UtPinBase mn mu ot sz where
  slot : ∀ {σ : State Unit}, σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)) →
    specPtr (bwv RRb) ≠ specPtr (bwv UTb) →
    ∀ {y : Except Unit Unit × State Unit},
      y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
        (specPtr (bwv UTb)) ot sz [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1 →
      ∃ cs, y.2.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
        cs (natToCref 13 1000) = some (defaultCap ot (specPtr (bwv UTb)) sz false) ∧
        (∀ i < 8192, i ≠ 53 → i ≠ 1000 → cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i))
  cap : ∀ {s' : BS} {a' : WA} {σ' : State Unit} {AR : WA → HwRootA → Prop} {ar : machine.Arch WA}
      {nA : U64} {n : Nat} {Cs : Set U64} {m : McState}, A64RelS3 bst AR ar nA n Cs s' a' σ' m →
    bL.curW s' = bwv RTb →
    capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 →
    ∀ {cs : CnodeContents}, σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) →
    cs (natToCref 13 1000) = some (defaultCap ot (specPtr (bwv UTb)) sz false) →
    ∃ c : capability.Cap, capA bst s' (bwv (RRb + 32 * 1000)) = c ∧ c ≠ .Null ∧ (∀ a b d e, c ≠ .Untyped a b d e) ∧
      ∀ {k : Nat} {base us : U64} {dev : Bool}, c = newCapA k base us dev → (k = 5 → 7 ≤ us.val) →
        k = mn.val ∧ base = bwv UTb ∧ (k = 4 ∨ k = 5 → us.val = mu.val)
  /-- the type makes an object of every size -/
  kind : ∀ us : U64, ∃ k, newKind mn.val us.val = some k
  /-- the abstraction of a cap of this type is not the null cap -/
  nonNull : ∀ {base us : U64} {dev : Bool}, absCapA (newCapA mn.val base us dev) ≠ .nullCap

/-- **In an FL4 state related to such a spec state, root slot `1000` holds an Endpoint cap on `UTb`.** -/
theorem ut_capOfRel {s' : BS} {a' : WA} {σ' : State Unit} {AR : WA → HwRootA → Prop} {ar : machine.Arch WA}
    {nA : U64} {n : Nat} {Cs : Set U64} {m : McState} (hrel : A64RelS3 bst AR ar nA n Cs s' a' σ' m)
    (hcur : bL.curW s' = bwv RTb)
    (hroot : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64)
    {cs : CnodeContents} (hk : σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs))
    (hs : cs (natToCref 13 1000) = some (defaultCap .endpointObject (specPtr (bwv UTb)) 0 false)) :
    ∃ badge a b c d, capA bst s' (bwv (RRb + 32 * 1000)) = .Endpoint (bwv UTb) badge a b c d := by
  obtain ⟨m', -, Z, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, -, J, -⟩ := hrel
  have hT : bL.curW s' ∈ Z.T := J.sr.curT
  rw [hcur] at hT
  have hth : Z.th (bwv RTb) = some .tcb := (J.j.1.thT _).2 hT
  have slot0 : slotAddrA (specPtr (bwv RTb)) (BitVec.ofNat 64 0) = slotIdx (bwv RTb) 0#u64 :=
    rtSlot_eqA (i := 0) (by decide)
  have valid := J.j.1.cv _ ⟨bwv RTb, Or.inr ⟨hth, 0, by decide, rfl⟩⟩
  rw [capAtA_eq (st := bst), slot0, hroot] at valid
  have thRR : Z.th (bwv RRb) = some (.cnode 13) := valid.1
  obtain ⟨cs', hk', -, rel⟩ := J.j.1.st.cnode _ _ thRR
  have ecs : cs' = cs := by
    have := hk'.symm.trans hk
    injection this with this
    injection this
  have len : (natToCref 13 1000).length = 13 := natToCref_length_utA 13 1000 (by norm_num)
  obtain ⟨ac, e1, -, eq⟩ := rel _ len
  rw [ecs, hs] at e1
  have eac := (Option.some.inj e1).symm
  have addr : slotAddrA (specPtr (bwv RRb)) (Fl4SpecA64.ofBl (natToCref 13 1000)) = bwv (RRb + 32 * 1000) := by
    have idx : blvA (natToCref 13 1000) = 1000 := by
      rw [natToCref_utA 13 1000 (by norm_num), blvA_bitsOfA]
      norm_num
    apply UScalar.eq_of_val_eq
    rw [ofBlA_eq (by omega), idx, slotAddrA_valN (by rw [vRR]; omega), vRR, bwv_val (by omega)]
  rw [addr, eac, capAtA_eq (st := bst)] at eq
  rcases CapEqA.eq_or_pt eq with h | ⟨_, _, _, h⟩
  swap
  · simp [defaultCap] at h
  generalize capA bst s' (bwv (RRb + 32 * 1000)) = c at h ⊢
  cases c <;> simp [absCapA, defaultCap] at h
  case Endpoint p badge x y z w =>
    have ep : p = bwv UTb := specPtr_inj h.1.symm
    exact ⟨badge, x, y, z, w, by rw [ep]⟩


/-- **The Endpoint's `UtPin`.** -/
theorem ut_pin_ep : UtPin 2#u64 0#u64 .endpointObject 0 :=
  { ut_pinBase_ep with
    slot := fun hS hne _ h => ut_specSlotF hS hne h
    cap := fun hrel hcur hroot _ hk hs => by
      obtain ⟨badge, x, y, z, w, hc⟩ := ut_capOfRel hrel hcur hroot hk hs
      refine ⟨_, hc, by simp, by intros; simp, fun {k base us dev} h _ => ?_⟩ -- audit:anon-ok
      obtain ⟨two, hb⟩ := Fl4ProofsA64.P1.W7.R.ST.newCapA_endpoint h.symm
      exact ⟨by rw [two]; rfl, hb.symm, fun h4 => by omega⟩
    kind := fun us => ⟨.ep, by simp [newKind]⟩
    nonNull := fun {base us dev} => by simp [newCapA, absCapA] }

/-- **`ut_scopeSlotF` for the object type `ot` of size `sz`** (Wave 36: the generic form, from the pin; `ut_scopeSlotF` is its Endpoint instance). -/
theorem ut_scopeSlotFN {mn mu : U64} {ot : ApiObjectType} {sz : Nat} (pn : UtPin mn mu ot sz) (OU : OpaqueUtWA) (U : UtUw uw) {τ : State Unit} {N : Nat} {a : WA} {ar : machine.Arch WA}
    {AR : WA → HwRootA → Prop} {kb : U64} (hP : PlaceA witZA.th kb) (hcdt : τ.cdt = w1CdtA)
    (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : UtScopeA bst AR N witZA (w1OS KB IB 1) ar (witSuN mn mu r wNow mt sl uw) a τ lbl len slot blk call don fp buf extra Out)
    (elbl : lbl = witInfoU.label) (elen : len = msgLenA witInfoU (bwv IPb)) (eslot : slot = bwv (RRb + 32 * 53))
    (ebuf : buf = bwv IPb) (eex : extra = witExtra) {σ' : State Unit} (ho : Out σ') :
    ∃ cs, σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap ot (specPtr (bwv UTb)) sz false) ∧
      (∀ i < 8192, i ≠ 53 → i ≠ 1000 → cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i)) := by
  have src : ∀ (x : CslotPtr), bwv (RRb + 32 * 53) = cslotAddrA x →
      (∃ q, x.1 = specPtr q ∧ witZA.th q = some (.cnode x.2.length)) → x = w1RrSlotA 53 := by
    rintro x e ⟨q, e1, e2⟩
    exact (cslotAddrA_inj hP (w1RrSlotA_abs 53) ⟨q, e1, Or.inl e2⟩
      ((cslotAddr_rrA layA layK lay1 (j := 53) (by norm_num)).trans e)).symm
  cases h with
  | retype slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sx hsl hsrc vi hvi hvirt hfan slbl hlbl
      args hlen hargs exs hex hchild inv hdecS hVP k hKt hK0 hpin =>
    have e := src sx (eslot.symm.trans hsl) hsrc
    rw [e, hcdt] at hchild
    exact absurd hchild wit_ut_nochild
  | retypeDev slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sx hsl hsrc vi hvi hvirt hfan slbl hlbl
      args hlen hargs exs hex hchild inv hdecS hpin =>
    rw [eslot, wit_capU] at hslc
    simp at hslc
  | retypeRst slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sx hsl hsrc vi hvi hvirt hfan slbl hlbl
      args hlen hargs exs hex hnochild inv hdecS hVP k hKt hK0 hnN h1 hCs hS hIpa hchunk hPost hpin =>
    have e := src sx (eslot.symm.trans hsl) hsrc
    subst e
    rw [eslot, wit_capU] at hslc
    injection hslc with ep esb efi
    subst ep esb efi
    rw [elen] at hlen
    rw [ebuf] at hargs
    have ea := wit_argsUeq U hlen hargs
    rw [eex] at hex
    obtain ⟨y, hy, -, hy1⟩ := wit_excapsU hP hex
    subst ea hy
    have hlbl' := hlbl.2 (by rw [elbl]; simp [witInfoU, fl4_abi.label.UntypedRetype])
    obtain ⟨inv0, hd, hinv⟩ := pn.dec OU hlbl' hk hcdt hy1
    have same : inv = inv0 := by
      have both : ({(Except.ok inv, τ)} : Set _) = {(Except.ok inv0, τ)} :=
        congrArg Prod.fst (hdecS.symm.trans hd)
      exact Except.ok.inj (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 both)).1
    obtain ⟨xT, hx, hm⟩ := ho
    rw [same, hinv] at hm
    exact pn.slot (stUpd_keep hx hk (by simp)) hne hm
  | retypeDevRst slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sx hsl hsrc vi hvi hvirt hfan slbl
      hlbl args hlen hargs exs hex hnochild inv hdecS hnN h1 hCs hIpa hpin =>
    rw [eslot, wit_capU] at hslc
    simp at hslc
  | retypeRstBig slot p sb fi extra lbl length buf blk call don hslot hcov hext hslc sx hsl hsrc vi hvi hvirt hfan slbl
      hlbl args hlen hargs exs hex hnochild inv hdecS hVP k hKt hK0 hnN hCs Clock P hCl hCnt hchunk hPost hfi hbig s3 a3
      hres hpin =>
    rw [eslot, wit_capU] at hslc
    injection hslc with _ _ efi
    exact absurd efi.symm hfi

/-- `ut_scopeSlot` with the other root slots (as `ut_specSlotF`). -/
theorem ut_scopeSlotF (OU : OpaqueUtWA) (U : UtUw uw) {τ : State Unit} {N : Nat} {a : WA} {ar : machine.Arch WA}
    {AR : WA → HwRootA → Prop} {kb : U64} (hP : PlaceA witZA.th kb) (hcdt : τ.cdt = w1CdtA)
    (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : UtScopeA bst AR N witZA (w1OS KB IB 1) ar SU a τ lbl len slot blk call don fp buf extra Out)
    (elbl : lbl = witInfoU.label) (elen : len = msgLenA witInfoU (bwv IPb)) (eslot : slot = bwv (RRb + 32 * 53))
    (ebuf : buf = bwv IPb) (eex : extra = witExtra) {σ' : State Unit} (ho : Out σ') :
    ∃ cs, σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap .endpointObject (specPtr (bwv UTb)) 0 false) ∧
      (∀ i < 8192, i ≠ 53 → i ≠ 1000 → cs (natToCref 13 i) = rootCsA 1 (natToCref 13 i)) := by
  exact ut_scopeSlotFN ut_pin_ep OU U hP hcdt hk hne h elbl elen eslot ebuf eex ho

/-- **The outcome predicate of any arm at the Retype message puts the Endpoint cap into root slot `1000`** (module docstring). -/
theorem ut_scopeSlot (OU : OpaqueUtWA) (U : UtUw uw) {τ : State Unit} {N : Nat} {a : WA} {ar : machine.Arch WA}
    {AR : WA → HwRootA → Prop} {kb : U64} (hP : PlaceA witZA.th kb) (hcdt : τ.cdt = w1CdtA)
    (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : UtScopeA bst AR N witZA (w1OS KB IB 1) ar SU a τ lbl len slot blk call don fp buf extra Out)
    (elbl : lbl = witInfoU.label) (elen : len = msgLenA witInfoU (bwv IPb)) (eslot : slot = bwv (RRb + 32 * 53))
    (ebuf : buf = bwv IPb) (eex : extra = witExtra) {σ' : State Unit} (ho : Out σ') :
    ∃ cs, σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap .endpointObject (specPtr (bwv UTb)) 0 false) := by
  obtain ⟨cs, h1, h2, -⟩ := ut_scopeSlotF OU U hP hcdt hk hne h elbl elen eslot ebuf eex ho
  exact ⟨cs, h1, h2⟩

end

end Fl4ProofsA64.P3.Wit
