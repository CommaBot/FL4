import Fl4ProofsA64.P3.S1aActUtSpec

/-!
P3 (aarch64, Wave 36 slot 1): **the Scheduling Context's `UtPin`** (`ut_decPin_sc`, `ut_pinBase_sc`, `ut_pin_sc`).

The type-specific spec facts of the witness's Retype of a Scheduling Context of size `7` (`mn = 5`, `mu = 7`; the message `[5, 7, 0, 0, 1000, 1]` into root slot `1000`), the Scheduling Context twins of the Endpoint's:
`wit_decSc` (the spec's decode returns `retype … .schedContextObject 7 …`), `invokeUt_allSc` (every outcome succeeds and creates no `runningVM` thread), `ut_specSlotFSc` (root slot `1000` ends as the default SC cap, the other slots
but `53` as before), `ut_capOfRelSc` (an FL4 state related to such a spec state holds a Scheduling Context cap of size `≤ 7` on `UTb` in slot `1000`; with the decode's `7 ≤ us` it is `7`).

Premises: [W] `OpaqueUtWA` (as `wit_decS`). No [S]/[V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- Only type number `5` makes a Scheduling Context cap, at the object's base, of the size `us`. -/
theorem newCapA_sc {n : Nat} {base us e sb : U64} {dev : Bool}
    (h : newCapA n base us dev = .SchedContext e sb) : n = 5 ∧ base = e ∧ us = sb := by
  unfold newCapA at h
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : n = 1
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : n = 2
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : n = 3
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : n = 4
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : n = 5
  · rw [ite_eq_left h5] at h
    injection h with he hs
    exact ⟨h5, he, hs⟩
  rw [ite_eq_right h5] at h
  have ne : ∀ (P : Prop) [Decidable P] (x y : capability.Cap), x ≠ .SchedContext e sb →
      y ≠ .SchedContext e sb → (if P then x else y) ≠ .SchedContext e sb := by
    intro P _ x y hx hy
    split
    · exact hx
    · exact hy
  refine absurd h ?_
  repeat' (first | apply ne | (intro g; cases g))

theorem wit_decSc (OU : OpaqueUtWA) {τ : State Unit} {slbl : Data}
    (hlbl : genInvocationType slbl = .untypedRetype)
    (hk : τ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hcdt : τ.cdt = w1CdtA) {cap rc : Cap} (hcap : cap = .untypedCap false (specPtr (bwv UTb)) 20 0)
    (hrc : rc = .cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51)) :
    ∃ inv, (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (witArgsUN 5#u64 7#u64)
      (w1RrSlotA 53) cap [rc]).run τ = ({(.ok inv, τ)}, False) ∧
      inv = .retype (w1RrSlotA 53) true (specPtr (bwv UTb)) (specPtr (bwv UTb)) .schedContextObject 7
        [(specPtr (bwv RRb), natToCref 13 1000)] false := by
  classical
  subst hcap hrc
  rw [fl4DecodeUntypedInvocationVirt_other (by
    simp [fl4UntypedVirtRefused, Fl4SpecA64.the, dataToNat, unat])]
  unfold fl4DecodeUntypedInvocation decodeUntypedInvocationWith
  refine ⟨?w, ?_, ?e⟩
  rotate_left
  simp only [NonDetE.returnOk, ndE_pure_bindA]
  wU
  wW
  wW
  have hT : (fl4DataToObjType (Z := Unit) (the (witArgsUN 5#u64 7#u64)[0]?)).run τ = ({(.ok .schedContextObject, τ)}, False) := by
    rw [fl4DataToObjType_runA]
    simp [witArgsUN, Fl4SpecA64.the, objTypeOfA]
  rw [run_bind_okA hT]
  wU
  wW
  wW
  wW
  rw [ite_eq_left (show dataToNat (the (witArgsUN 5#u64 7#u64)[3]?) = 0 by simp [witArgsUN, Fl4SpecA64.the, dataToNat, unat])]
  simp only [ndE_pure_bindA]
  rw [ite_eq_left (show isCnodeCap (the [Cap.cnodeCap (specPtr (bwv RRb)) 13 (bitsOfA 0 51)][0]?) = true by
    simp [isCnodeCap, Fl4SpecA64.the])]
  wW
  wW
  wW
  have hME : ∀ slots : List CslotPtr, (∀ sl ∈ slots, getCap (Z := Unit) sl τ = ({(.nullCap, τ)}, False)) →
      (NonDetE.mapMEx (ensureEmpty (Z := Unit)) slots).run τ = ({(.ok (), τ)}, False) := fun slots h => by
    rw [mapMEx_ensureEmpty_runA τ (fun _ => .nullCap) slots h]
    simp
  rw [run_bind_okA (hME _ ?_)]
  have hnc : decide (¬ ∃ x, τ.cdt x = some (w1RrSlotA 53)) = true :=
    decide_eq_true (by rw [hcdt]; exact wit_ut_nochild)
  have hcr := run_liftEA (ε := SyscallError) (constOnFailure_runA τ (w1RrSlotA 53))
  rw [hnc] at hcr
  erw [run_bind_okA hcr]
  simp only [ndE_pure_bindA, if_true]
  wW
  wW
  rfl
  all_goals first
    | exact hlbl
    | (congr 1 <;> first | rfl | decide +kernel)
    | (simp [witArgsUN, Fl4SpecA64.the, dataToNat, unat, isFrameType, objSize, fl4ObjBitsApi, bitsOf, natToCref, wordBits, untypedMaxBits, objBitsApi, endpointBits, minSchedContextBits]; done)
    | (simp [witArgsUN, Fl4SpecA64.the, dataToNat, unat, OU.fan]; done)
    | (intro sl hsl
       simp [witArgsUN, Fl4SpecA64.the, dataToNat, unat, objRefOf, bitsOf] at hsl
       subst hsl
       exact getCap_rootNullU hk rootCs_null1000)



theorem addrs_UTsc : fl4RetypeAddrs fl4ObjBitsApi (specPtr (bwv UTb)) 1 7 .schedContextObject = [specPtr (bwv UTb)] := by
  simp [fl4RetypeAddrs, ptrAdd]

/-- **Every outcome of the witness's SC Retype succeeds and creates no `runningVM` thread.** -/
theorem invokeUt_allSc {σ : State Unit}
    (hS : σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hfree : σ.kheap (specPtr (bwv UTb)) = none)
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .schedContextObject 7 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1) :
    y.1 = .ok () ∧ VmKA σ y.2 := by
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
      (specPtr (bwv UTb)) .schedContextObject 7 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σr).1 := h2
  rw [liftE_runD] at h2'
  obtain ⟨⟨a, σz⟩, hz, hyB⟩ := mem_bindA.1 h2'
  have e2 := mem_pureA hyB
  subst e2
  cases a
  refine ⟨rfl, ?_⟩
  have N := utRtBody_newObjA hz hS (capS := .untypedCap false (specPtr (bwv UTb)) 20 0)
    (by simpa [w1RrSlotA] using rootCs_53)
    (by rw [List.length_singleton, addrs_UTsc]; simpa [w1RrSlotA] using hne)
    (fun d hd => by
      simp at hd
      subst hd
      exact ⟨⟨13, rootCsA 1, hS⟩, by simp [List.length_singleton, addrs_UTsc]; exact hne⟩)
    (fun q hq _ => by
      rw [List.length_singleton, addrs_UTsc] at hq
      simp at hq
      subst hq
      exact hfree)
  intro p y hy v
  rcases N.back p (.tcb y) hy (fun _ _ e => by cases e) with g | ⟨-, g⟩
  · exact ⟨y, g, v⟩
  · cases g


/-- `ut_specSlotF` for a Scheduling Context of size `7`. -/
theorem ut_specSlotFSc {σ : State Unit}
    (hS : σ.kheap (specPtr (bwv RRb)) = some (.cnode 13 (rootCsA 1)))
    (hne : specPtr (bwv RRb) ≠ specPtr (bwv UTb))
    {y : Except Unit Unit × State Unit}
    (h : y ∈ ((fl4InvokeUntypedA64 (Z := Unit) (.retype (w1RrSlotA 53) true (specPtr (bwv UTb))
      (specPtr (bwv UTb)) .schedContextObject 7 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σ).1) :
    ∃ cs, y.2.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs) ∧
      cs (natToCref 13 1000) = some (defaultCap .schedContextObject (specPtr (bwv UTb)) 7 false) ∧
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
      (specPtr (bwv UTb)) .schedContextObject 7 [(specPtr (bwv RRb), natToCref 13 1000)] false)).run σr).1 := h2
  rw [liftE_runD] at h2'
  obtain ⟨⟨a, σz⟩, hz, hyB⟩ := mem_bindA.1 h2'
  have e2 := mem_pureA hyB
  subst e2
  have W := utRtBody_invA hz (rS := 13) (csS := rootCsA 1) (by simpa [w1RrSlotA] using hS)
    (capS := .untypedCap false (specPtr (bwv UTb)) 20 0) (by simpa [w1RrSlotA] using rootCs_53)
    (by rw [List.length_singleton, addrs_UTsc]; simpa [w1RrSlotA] using hne)
    (fun d hd => by
      simp at hd
      subst hd
      exact ⟨⟨13, rootCsA 1, hS⟩, by simp [addrs_UTsc]; exact hne⟩)
  obtain ⟨-, hCn, -⟩ := W
  have off : specPtr (bwv RRb) ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr (bwv UTb))
      [(specPtr (bwv RRb), natToCref 13 1000)].length 7 .schedContextObject := by
    rw [List.length_singleton, addrs_UTsc]; simpa using hne
  obtain ⟨k, -⟩ := hCn (specPtr (bwv RRb)) 13 _ (Or.inr off) (Function.update_self ..)
  have idx : ∀ i < 8192, natToCref 13 i = bitsOfA i 13 ∧ blvA (natToCref 13 i) = i := fun i hi => by
    have e : natToCref 13 i = bitsOfA i 13 := by
      rw [natToCref_utA 13 i (by norm_num), Nat.mod_eq_of_lt (by omega)]
    exact ⟨e, by rw [e, blvA_bitsOfA]; exact Nat.mod_eq_of_lt (by omega)⟩
  refine ⟨_, k, ?_, fun i hi h53 h1000 => ?_⟩
  · rw [List.length_singleton, addrs_UTsc]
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
      rw [List.length_singleton, addrs_UTsc] at hx
      simp at hx
      subst hx
      exact fun e => ne1000 (Prod.mk.inj e).2


/-- **In an FL4 state related to such a spec state, root slot `1000` holds a Scheduling Context cap on `UTb` of size `7`.** -/
theorem ut_capOfRelSc {s' : BS} {a' : WA} {σ' : State Unit} {AR : WA → HwRootA → Prop} {ar : machine.Arch WA}
    {nA : U64} {n : Nat} {Cs : Set U64} {m : McState} (hrel : A64RelS3 bst AR ar nA n Cs s' a' σ' m)
    (hcur : bL.curW s' = bwv RTb)
    (hroot : capA bst s' (slotIdx (bwv RTb) 0#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64)
    {cs : CnodeContents} (hk : σ'.kheap (specPtr (bwv RRb)) = some (.cnode 13 cs))
    (hs : cs (natToCref 13 1000) = some (defaultCap .schedContextObject (specPtr (bwv UTb)) 7 false)) :
    ∃ sb : U64, sb.val ≤ 7 ∧ capA bst s' (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) sb := by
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
  case SchedContext p sb =>
    obtain ⟨h1, h2⟩ := h
    have ep : p = bwv UTb := specPtr_inj h1.symm
    have m7 : minSchedContextBits = 7 := rfl
    exact ⟨sb, by omega, by rw [ep]⟩



/-- **The Scheduling Context's `UtDecPin`.** -/
theorem ut_decPin_sc : UtDecPin 5#u64 7#u64 .schedContextObject 7 :=
  ⟨fun OU {_} {_} hl hk hcdt {_} hrc => wit_decSc OU hl hk hcdt rfl hrc⟩

/-- **The Scheduling Context's `UtPinBase`.** -/
theorem ut_pinBase_sc : UtPinBase 5#u64 7#u64 .schedContextObject 7 :=
  { ut_decPin_sc with all := fun hS hfree hne _ h => invokeUt_allSc hS hfree hne h }

/-- **The Scheduling Context's `UtPin`.** -/
theorem ut_pin_sc : UtPin 5#u64 7#u64 .schedContextObject 7 :=
  { ut_pinBase_sc with
    slot := fun hS hne _ h => ut_specSlotFSc hS hne h
    cap := fun hrel hcur hroot _ hk hs => by
      obtain ⟨sb, hsb, hc⟩ := ut_capOfRelSc hrel hcur hroot hk hs
      refine ⟨_, hc, by simp, by intros; simp, fun {k base us dev} h h7 => ?_⟩  -- audit:anon-ok existential / conjunction witness
      obtain ⟨five, hb, rfl⟩ := newCapA_sc h.symm
      have h7' := h7 five
      refine ⟨by rw [five]; rfl, hb, fun _ => ?_⟩
      show us.val = 7
      omega
    kind := fun us => ⟨.sc us.val, by simp [newKind]⟩
    nonNull := fun {base us dev} => by simp [newCapA, absCapA] }

end

end Fl4ProofsA64.P3.Wit
