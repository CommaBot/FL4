/-
P3 (aarch64, A64-P3 Untyped W5): **the decode-site discharges for the post-creation relations** (lead 02:25Z).

* `utRetype_nfiA`: from A64 P1's creation-start record `CrtP`, FL4's creation leaves the untyped slot with free index
  `aligned + win·2^z − p`. A sibling of `CrtE.src`, which only says some free index; no P1 statement changes.
* `utSrc_relA`: hence the lowered untyped's cap relation (`utEnd_stateRelA`'s `hsrcRel`).
* `utCdt_freeA`: the spec has no CDT parent for a slot outside the typed heap (`CdtRelA.cdt_slot`).
* `utWalk_srcA` / `utCtx_dstA` / `utCtx_snA`: the spec / FL4 slot correspondence of the source (from the lookup's
  `SlotOkA`) and of the destinations (from `UtCtxA`).
* **`utSite_relsA`**: `StateRelA` and `CdtRelA` after all cap writes, with the above discharged.

Hypotheses of `utSite_relsA`: A64 P1's `UtEnd`; the untyped cap and `StateRelA` / `CdtRelA` at the creation's start;
`hsub` / `hnul` (closure item A); `hfree`; the new typed heap's placement; `hnewRel`; the FL4 tree and revocable bits
after the creation (`utRetype_treeXA`'s outcome); and `horigfree` (the spec's `is_original_cap` is false at the new
objects' slots — no record field gives it). No named premise.
-/
import Fl4ProofsA64.P3.UtRtCdtA
import Fl4ProofsA64.P3.UtRtCapsA
import Fl4ProofsA64.P3.UtDecodeA
import Fl4ProofsA64.P1.MdbLiveU
import Fl4ProofsA64.P1.MdbUZR
import Fl4ProofsA64.P1.MdbUZT
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section run
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The creation's free index** (module docstring). -/
theorem utRetype_nfiA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 dev aligned nt us dest off win) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win dev ⦃ r =>
      ∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
        capA st r.2.1 slot = .Untyped p sb nfi dev ⦄ := by
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨hS1', -, hV1, hUZ1, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, hNl1, -, hTr1, hUi1⟩ := id hS1'
  have hT : TreeA st OS1 G1 par1 s1 := ⟨hM1, hTr1, hUi1⟩
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  cases dev
  · refine WP.spec_mono (untyped.retype.lvRG hA C.heap C.os hT hNl1 hV1 hUZ1 a1 C.src C.cap nt us dest off win aligned
      false rfl C.hn C.hz hal hfi hA0 hAw hnA C.nc hnF C.hd C.dO C.dn C.dc hinj hcan C.hus
      (Z2 := fun _ _ => True)
      (fun s' a' j hj hq _ _ => WP.spec_mono (create_object.hCOZ hA C.heap C.os hV1 C.src C.cap nt us win aligned false
        C.hn (fun h => by cases h) hal hA0 hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj hq)
        fun _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)) ?_
    rintro r ⟨-, ⟨-, nfi, hv, hc⟩, -, -⟩
    exact ⟨nfi, hv, hc⟩
  · refine WP.spec_mono (untyped.retype.lvDC C.heap C.os hT hNl1 hV1 hUZ1 a1 C.src C.cap nt us dest off win aligned
      true rfl C.hn C.hz (hdev rfl) hfi hA0 hAw hnF C.dO C.dn C.dc hinj hcan C.hus) ?_
    rintro r ⟨-, ⟨-, nfi, hv, hc⟩, -⟩
    exact ⟨nfi, hv, hc⟩

end run

/-- The lowered untyped's spec free index is FL4's. -/
theorem utFreeRef_valA {p aligned nfi : U64} {n z : Nat} (_hz : z < 64) (hp : p.val ≤ aligned.val)
    (hn : n < 2 ^ 64) (hv : nfi.val = aligned.val + n * 2 ^ z - p.val) :
    unat (specPtr aligned + BitVec.ofNat 64 n <<< z - specPtr p) = nfi.val := by
  have e : aligned.bv + BitVec.ofNat 64 n <<< z = p.bv + nfi.bv := by
    apply BitVec.eq_of_toNat_eq
    have ea : aligned.bv.toNat = aligned.val := rfl
    have ep : p.bv.toNat = p.val := rfl
    have ev : nfi.bv.toNat = nfi.val := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.shiftLeft_eq, Nat.add_mod_mod, ea, ep, ev]
    congr 1
    omega
  have e2 : specPtr aligned + BitVec.ofNat 64 n <<< z - specPtr p = nfi.bv := by
    rw [specPtr_def, specPtr_def]
    have : aligned.bv + pptrShiftA + BitVec.ofNat 64 n <<< z - (p.bv + pptrShiftA) =
        aligned.bv + BitVec.ofNat 64 n <<< z - p.bv := by
      generalize BitVec.ofNat 64 n <<< z = x
      generalize pptrShiftA = k
      ring
    rw [this, e]
    ring
  rw [e2]
  rfl

section src
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`hsrcRel`** (module docstring). -/
theorem utSrc_relA {th : TypedHeapA} {s1 s' : S} {σ : State Unit} (hS : StateRelA th (L.mem s1) σ)
    {srcSlot : CslotPtr} (hsrc : ∃ q, srcSlot.1 = specPtr q ∧ th q = some (.cnode srcSlot.2.length))
    {p sb fi1 nfi aligned : U64} {dev : Bool} {n z : Nat}
    (hc1 : capA st s1 (cslotAddrA srcSlot) = .Untyped p sb fi1 dev)
    (hc' : capA st s' (cslotAddrA srcSlot) = .Untyped p sb nfi dev) (hz : z < 64) (hp : p.val ≤ aligned.val)
    (hn : n < 2 ^ 64) (hv : nfi.val = aligned.val + n * 2 ^ z - p.val)
    {capS : Cap} (hcap : ∃ rS cs, σ.kheap srcSlot.1 = some (.cnode rS cs) ∧ cs srcSlot.2 = some capS) :
    CapRelA (capA st s' (cslotAddrA srcSlot))
      (.untypedCap dev (specPtr p) (bitsOf capS) (unat (specPtr aligned + BitVec.ofNat 64 n <<< z - specPtr p))) := by
  obtain ⟨q, eq, hq⟩ := hsrc
  obtain ⟨cs, hk, -, hs⟩ := hS.cnode q _ hq
  obtain ⟨rS, cs2, hk2, hc2⟩ := hcap
  rw [eq, hk] at hk2
  injection hk2 with h
  injection h with _ h2
  subst h2
  obtain ⟨ac, hac, hrel⟩ := hs srcSlot.2 rfl
  rw [hc2] at hac
  obtain rfl := Option.some.inj hac
  have ea : slotAddrA (specPtr q) (ofBl srcSlot.2) = cslotAddrA srcSlot := by unfold cslotAddrA; rw [eq]
  rw [ea, capAtA_eq, hc1] at hrel
  obtain ⟨hwf, he⟩ := hrel
  have he' : absCapA (.Untyped p sb fi1 dev) = capS := he
  subst he'
  rw [hc', utFreeRef_valA hz hp hn hv]
  exact ⟨hwf, rfl⟩

end src

/-- **`hcdtfree`** (module docstring). -/
theorem utCdt_freeA {S : Type} {st : machine.Store S} [L : LawfulStore st] {th : TypedHeapA} {s : S}
    {σ : State Unit} {G : MdbGhostA} (C : CdtRelA st th s σ G) {a : CslotPtr} (h : ¬ AbsSlotA th a) :
    σ.cdt a = none := by
  cases e : σ.cdt a with
  | none => rfl
  | some q => exact absurd (C.cdt_slot a q e).1 h

/-- **`hsrcS`**: a slot the lookup returns is a slot of a CNode of `th`. -/
theorem utWalk_srcA {th : TypedHeapA} {mem : U64 → U64} {c0 : capability.Cap} {sl : CslotPtr} {rest : CapRef}
    (h : SlotOkA th mem c0 (.ok (sl, rest))) : ∃ q, sl.1 = specPtr q ∧ th q = some (.cnode sl.2.length) := by
  obtain ⟨q, e, hq, -⟩ := h
  exact ⟨q, e, hq⟩

theorem utWindow_lengthA (dest : U64) (r off win : Nat) : (windowSlotsA dest r off win).length = win := by
  simp [windowSlotsA]

section ctx
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {th : TypedHeapA} {s0 : S} {σ0 : State Unit}
variable {sl : CslotPtr} {p sb fi : U64} {dev : Bool} {nt us dest off win fiv : U64} {t : ApiObjectType} {r : Nat}
variable {reset : Bool}

/-- **`hdst`** (module docstring). -/
theorem utCtx_dstA (X : UtCtxA st th s0 σ0 sl p sb fi dev nt us dest off win t r reset fiv) :
    ∀ j (h : j < (windowSlotsA dest r off.val win.val).length),
      cslotAddrA ((windowSlotsA dest r off.val win.val)[j]'h) = djA dest off j ∧
        ∃ q, ((windowSlotsA dest r off.val win.val)[j]'h).1 = specPtr q ∧
          th q = some (.cnode ((windowSlotsA dest r off.val win.val)[j]'h).2.length) := by
  intro j h
  have hj : j < win.val := by rwa [utWindow_lengthA] at h
  have hr : r < 64 := X.cnode.2.1
  have hw := X.window.2.2
  have e : (windowSlotsA dest r off.val win.val)[j]'h = (specPtr dest, natToCref r (off.val + j)) := by
    simp [windowSlotsA]
  rw [e]
  refine ⟨?_, dest, rfl, ?_⟩
  · rw [cslotAddr_windowA dest r (by omega) _ (by omega), slotAddrA_sp]
    unfold djA slotIdx
    apply (UScalar.eq_equiv_bv_eq _ _).2
    simp only [core.num.U64.wrapping_add_bv_eq, core.num.U64.wrapping_mul_bv_eq]
    have e2 : off.bv = BitVec.ofNat 64 off.val :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by simpa using off.bv.isLt)).symm)
    show _ = dest.bv + (off.bv + BitVec.ofNat 64 j) * 32#64
    rw [e2, ← BitVec.ofNat_add]
  · show th dest = some (.cnode (natToCref r (off.val + j)).length)
    rw [natToCref_length_utA r _ (by omega)]
    exact X.cnode.1

/-- The destinations are not the untyped's slot: they are empty, it is not. -/
theorem utCtx_snA (X : UtCtxA st th s0 σ0 sl p sb fi dev nt us dest off win t r reset fiv)
    (hcap : capA st s0 (cslotAddrA sl) = .Untyped p sb fi dev) :
    ∀ j, j < win.val → djA dest off j ≠ cslotAddrA sl := by
  intro j hj e
  have h : j < (windowSlotsA dest r off.val win.val).length := by rwa [utWindow_lengthA]
  have hr : r < 64 := X.cnode.2.1
  have hw := X.window.2.2
  have es : (windowSlotsA dest r off.val win.val)[j]'h = (specPtr dest, natToCref r (off.val + j)) := by
    simp [windowSlotsA]
  have ea := (utCtx_dstA X j h).1
  rw [es, cslotAddr_windowA dest r (by omega) _ (by omega), e] at ea
  have := X.empty (off.val + j) (by omega) (by omega)
  rw [ea, hcap] at this
  cases this

end ctx

section site
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`StateRelA` and `CdtRelA` after all cap writes, at the decode site** (module docstring). -/
theorem utSite_relsA {H H1 H' : Heap} {Cs OS OS1 : Set U64} {s0 s1 s' sd : S} {p sb fi fi1 nfi : U64} {dev : Bool}
    {lo hi : Nat} {aligned nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    {th : TypedHeapA} {σ0 σ : State Unit} {srcSlot : CslotPtr}
    (U : UtEnd st H Cs OS s0 (cslotAddrA srcSlot) p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtCtxA st th sd σ0 srcSlot p sb fi dev nt us dest off win t rd reset fiv)
    (hcapd : capA st sd (cslotAddrA srcSlot) = .Untyped p sb fi dev)
    (hsrc : ∃ q, srcSlot.1 = specPtr q ∧ th q = some (.cnode srcSlot.2.length))
    (hc1 : capA st s1 (cslotAddrA srcSlot) = .Untyped p sb fi1 dev)
    (hnv : nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val)
    (hnc : capA st s' (cslotAddrA srcSlot) = .Untyped p sb nfi dev)
    {ksb : U64} (P' : PlaceA (utRtThA th dev nt us aligned win.val) ksb) (P : PlaceA th ksb)
    (hsub : ∀ y, IsSlotA th y → y ∈ OS1) (hnul : ∀ y ∈ OS1, ¬ IsSlotA th y → capA st s1 y = .Null)
    (hS : StateRelA th (L.mem s1) σ) {G : MdbGhostA} (C : CdtRelA st th s1 σ G)
    {r : Unit × State Unit}
    (hr : r ∈ (utRtBodyA srcSlot (specPtr p) (specPtr aligned) t us.val
      (windowSlotsA dest rd off.val win.val) dev σ).1)
    (hfree : ∀ j, j < win.val → th (bjA aligned (zA nt.val us) j) = none)
    (hal : aligned.val % 8 = 0) (hc47 : nt.val = 4 → us.val ≤ 47)
    (hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us dev)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val dev))
    (hrev : revA (L.mem s1) (cslotAddrA srcSlot) = true)
    (htree : TreeA st OS1 (utGA (cslotAddrA srcSlot) (djA dest off) G.chains win.val)
      (utPA (cslotAddrA srcSlot) (djA dest off) G.par win.val) s')
    (hr1 : ∀ y ∈ OS1, (∀ j, j < win.val → y ≠ djA dest off j) → revA (L.mem s') y = revA (L.mem s1) y)
    (hr2 : ∀ j, j < win.val → revA (L.mem s') (djA dest off j) = true)
    (horigfree : ∀ a, ¬ AbsSlotA th a → AbsSlotA (utRtThA th dev nt us aligned win.val) a →
      σ.isOriginalCap a = false) :
    StateRelA (utRtThA th dev nt us aligned win.val) (L.mem s') r.2 ∧
      CdtRelA st (utRtThA th dev nt us aligned win.val) s' r.2
        ⟨utGA (cslotAddrA srcSlot) (djA dest off) G.chains win.val,
          utPA (cslotAddrA srcSlot) (djA dest off) G.par win.val⟩ := by
  have htt := X.ty
  have hus : us.val < 64 := X.size.1
  have hn : nt.val < 15 := (objTypeOfA_some htt us.val).1
  have hlen := utWindow_lengthA dest rd off.val win.val
  have hdst := utCtx_dstA X
  have hsn := utCtx_snA X hcapd
  have hz : (zA nt.val us).val < 64 := by
    rw [zA_valA nt us hn hus]
    have := X.size.2.1
    omega
  have hwin : win.val < 2 ^ 64 := by simpa using win.bv.isLt
  have hsrcRel : ∀ capS, σ.kheap srcSlot.1 ≠ none → (∃ rS cs, σ.kheap srcSlot.1 = some (.cnode rS cs) ∧
      cs srcSlot.2 = some capS) →
      CapRelA (capA st s' (cslotAddrA srcSlot)) (.untypedCap dev (specPtr p) (bitsOf capS)
        (unat (specPtr aligned + BitVec.ofNat 64 (windowSlotsA dest rd off.val win.val).length <<<
          fl4ObjBitsApi t us.val - specPtr p))) := fun capS _ h => by
    rw [hlen, utRet_bitsA htt hus]
    exact utSrc_relA hS hsrc hc1 hnc hz U.A.pa hwin hnv h
  have res := utEnd_stateRelA U P hsub hS htt hus hlen hr ⟨rfl, hsrc⟩ hdst hsn hfree hal hc47 hsrcRel hnewRel
  refine ⟨res, ?_⟩
  -- the spec's CDT and original-cap updates
  obtain ⟨q, eq, hq⟩ := hsrc
  obtain ⟨csS, hkS, -, hsS⟩ := hS.cnode q _ hq
  rw [← eq] at hkS
  obtain ⟨capS, hcapS, -⟩ := hsS srcSlot.2 rfl
  have newOff : ∀ q k, th q = some k →
      specPtr q ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
        (windowSlotsA dest rd off.val win.val).length us.val t := by
    intro q' k hq' m
    rw [hlen, utRet_addrs_memA htt hus] at m
    obtain ⟨j, hj, e⟩ := m
    rw [ut_specPtr_injA e, hfree j hj] at hq'
    cases hq'
  have hdc : ∀ d ∈ windowSlotsA dest rd off.val win.val, (∃ sz cn, σ.kheap d.1 = some (.cnode sz cn)) ∧
      d.1 ∉ fl4RetypeAddrs fl4ObjBitsApi (specPtr aligned)
        (windowSlotsA dest rd off.val win.val).length us.val t := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨-, q', e', hq'⟩ := hdst j hj
    obtain ⟨cs, hk, -⟩ := hS.cnode q' _ hq'
    rw [e']
    exact ⟨⟨_, cs, hk⟩, newOff q' _ hq'⟩
  obtain ⟨-, -, -, -, hcdt, horig, -⟩ := utRtBody_invA hr hkS hcapS (eq ▸ newOff q _ hq) hdc
  have hfree' : ∀ q, UtNewA dev nt us aligned win.val q → th q = none := by
    rintro q ⟨-, -, -, j, hj, rfl⟩
    exact hfree j hj
  exact utEnd_cdtRelA U P' P hfree' hn hus hc47 hal hsub hsn hnul C hrev htree hr1 hr2 hlen rfl
    ⟨q, eq, Or.inl hq⟩
    (fun j h => ⟨(hdst j h).1, by
      obtain ⟨-, q', e', hq'⟩ := hdst j h
      exact ⟨q', e', Or.inl hq'⟩⟩)
    hcdt horig (fun a h _ => utCdt_freeA C h) horigfree

end site

end

end Fl4ProofsA64.P3
