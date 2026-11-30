/-
P3 (line mmuAD, gen 42b58, the Architect's order 02:11Z, item 7a): **the deletion loop's `empty_slot` at the record** —
P3/DelW's `EmptyHypWR` step from the window invariant `WxVE` and the slot's readiness `RdVE` (P3/VmDelFin,
P3/VmDelFinWx) to the loop invariant `WVE`, by P3/XTopJointWJLEmpty's `JAtZB.emptyL` (the base, the exempt set `E` back
to `Z.vx` by the slot's `VsPend`, as the native `emptyHypJL`) and P3/EptDelRoot's **`VmEptState.emptyCores`**
(`delVcpuStep`'s emptying half, from the post-finalisation state) for `VcpuCore` / `EptCore`:

* **`WxVE.empty`**, the `WVE` branch (`V' = V`, no word but the slot's written since the finalisation, `sd` the state
  itself): a `Vcpu w` cap at the slot has a twin by `RdVcpuVE`'s first half (`w` listed: `VList.hL`), every other VCPU
  its cap in another slot (`VcpuCore.vcap`); `EptCore.ofEmpty`'s `hxl` / `hxr` are `RdEptVE`.
* the window branch (`VcpuFinWindow`, `V' = V \ {v}`): the slot holds `Vcpu v` (`Cd.vcap v` names a `Vcpu v` slot; any
  other one is listed by `RdVcpuVE`'s second half, against `VList (V \ {v})`), so `delVcpuStep`'s `hxv` from `Cd.vcap`,
  `hdc` from `RdVcpuVE`'s second half, `hdead` the window's.
* `NoSwitch`, `SpecGlob`, `PPR0` and the `ksb` after as in `emptyHypJL`.

**`hxt` (an explicit hypothesis, the open point of this gen):** a `Thread t` cap at the emptied slot has a twin in
another slot. `VcpuCore.tcap` (`TCappedM`: a bound VCPU's TCB is named by a `Thread` cap) needs it after the emptying of
a non-final thread cap (`finRem` of a non-final `Thread` cap is `Null`, so the loop empties it), and neither `RdVE` nor
`WxVE` carries it (reported; `RdVE` / `WxVE` unchanged). With it in `RdVE`, `EmptyHypWR WVE WxVE RdVE` is `WxVE.empty`.

No named premise. New file (root import after P3/VmDelFinWx).

(gen 42b59, the Architect's ruling 04:32Z) `RdVE`'s fourth conjunct `RdThrVE` is `hxt`: **`emptyHypVE`**, P3/DelW's
`EmptyHypWR WVE WxVE RdVE`, is `WxVE.empty` with it.
-/
import Fl4Proofs.P3.VmDelFinWx
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **The loop's `empty_slot` at the record** (module docstring): from `WxVE` and `RdVE` at the slot, and a `Thread`
cap at the slot having a twin (`hxt`), P3/DelW's `EmptyHypWR` data give `WVE` after. -/
theorem WxVE.empty [Fl4Proofs.P1.PlainStore st] {Z : XSets} {H : P1.Heap} {Cs : Set U64} {kb : U64}
    {s s' : S} {a : A} {σ σ' : Fl4Spec.State Unit} {G G' : MdbGhost} {sl : Fl4Spec.CslotPtr}
    (hWx : WxVE (L := L) arI AR Z H Cs kb s a σ G)
    (hRd : RdVE (L := L) (A := A) Z.th H Z.vx s a σ G (cslotAddr sl))
    (hxt : ∀ t, capV (L.mem s) (cslotAddr sl) = .Thread t →
      ∃ y, IsSlot Z.th y ∧ y ≠ cslotAddr sl ∧ capV (L.mem s) y = .Thread t)
    (hD1 : DState (L := L) Z.th s σ G) (hD2 : DState (L := L) Z.th s' σ' G') (hF : Vs.SlotFrame2 (L := L) Z.th s s')
    (hes : ((), σ') ∈ (Fl4Spec.emptySlot (Z := Unit) sl .nullCap σ).1) (hA : AbsSlot Z.th sl)
    (hxn : capV (L.mem s) (cslotAddr sl) ≠ .Null) (hx0 : capV (L.mem s') (cslotAddr sl) = .Null)
    (hoth : ∀ y, IsSlot Z.th y → y ≠ cslotAddr sl → capV (L.mem s') y = capV (L.mem s) y)
    (hmS : MdbStep (L.mem s) G (L.mem s') G') :
    WVE (L := L) arI AR Z H Cs kb s' a σ' G' := by
  have hw := SlotFrame2.writesIn hF
  have hnk := emptySlot_null_nkn _ σ ((), σ') hes
  obtain ⟨hRdL, ⟨hxl, hxr⟩, ⟨hv1, hv2⟩, -⟩ := hRd
  obtain ⟨E, ⟨V, X, XL, Vv, Ac, Lst, D, ⟨⟨⟨B, C⟩, E1⟩, hns, hsg, hp0⟩, hkb⟩ |
    ⟨V, X, XL, Vv, Ac, Lst, D, v, sd, ad, Acd, Lstd, Dd, hvV, Jd, Cd, h0, hwU, hUj, hSS1, B, E1, Vl1, Vr1, hns, hsg,
      hp0, hkb⟩⟩ := hWx
  · -- the loop invariant at `E`: `V' = V`
    obtain ⟨Ac', Lst', D', B', hks, -, -, -, -⟩ := JAtZB.emptyL arI (Z := Z) (E0 := E) (V := Vv) B B.live.1
      B.live.2.1 B.live.2.2 hRdL hD1 hD2 hF hes hA hxn hx0 hoth hmS
    obtain ⟨C', E'⟩ := VmEptState.emptyCores arI B C subset_rfl (P1.WritesIn.refl s (fun _ => False))
      (fun _ h => h.elim) B E1 C.vl C.vr (SlotsSame.refl _ _) hA.isSlot
      (fun w hw' => by
        obtain ⟨y, hy, hc⟩ := C.vcap w hw'
        by_cases e : y = cslotAddr sl
        · subst e
          exact hv1 w hc ((C.vl.hL w).2 hw')
        · exact ⟨y, hy, e, hc⟩)
      (fun _ _ _ w hw' hn => (hn hw').elim) (fun w hw' hn => (hn hw').elim) hxt hxl hxr hw hnk hmS hx0 hoth
    exact ⟨V, X, XL, Vv, Ac', Lst', D', ⟨⟨⟨B', C'.reZ rfl rfl⟩, E'⟩, (ak_emptySlot' _ _).noSwitch hes hns,
      SpecGlob.empty hes hsg, hp0.of_ppk (PPK.of_cnK hnk)⟩, hks.trans hkb⟩
  · -- the VCPU window at `E`: `V' = V \ {v}`, the slot holds `Vcpu v`
    obtain ⟨Ac', Lst', D', B', hks, -, -, -, -⟩ := JAtZB.emptyL arI (Z := Z) (E0 := E) (V := Vv) B B.live.1
      B.live.2.1 B.live.2.2 hRdL hD1 hD2 hF hes hA hxn hx0 hoth hmS
    have hnl : ¬ P1.VListed st s v := fun h => ((Vl1.hL v).1 h).2 (Set.mem_singleton v)
    have hcx : capV (L.mem s) (cslotAddr sl) = .Vcpu v := by
      obtain ⟨y, hy, hc⟩ := Cd.vcap v hvV
      have hc' : capV (L.mem s) y = .Vcpu v := (hSS1.capV hy).trans hc
      by_cases e : y = cslotAddr sl
      · rw [← e]; exact hc'
      · exact (hnl (hv2 y hy e v hc')).elim
    obtain ⟨C', E'⟩ := VmEptState.emptyCores arI Jd Cd Set.sdiff_subset hwU hUj B E1 Vl1 Vr1 hSS1 hA.isSlot
      (fun w hw' => by
        obtain ⟨y, hy, hc⟩ := Cd.vcap w hw'.1
        have hc' : capV (L.mem s) y = .Vcpu w := (hSS1.capV hy).trans hc
        refine ⟨y, hy, fun e => hw'.2 ?_, hc'⟩
        rw [e, hcx] at hc'
        cases hc'
        exact Set.mem_singleton _)
      (fun y hy hne w hw' hn h => by
        have hwv : w = v := by
          by_contra hn'
          exact hn ⟨hw', hn'⟩
        subst hwv
        exact hnl (hv2 y hy hne w h))
      (fun w hw' hn => by
        have hwv : w = v := by
          by_contra hn'
          exact hn ⟨hw', hn'⟩
        subst hwv
        exact h0)
      (fun t h => by rw [hcx] at h; cases h) (fun _ _ _ _ h _ => by rw [hcx] at h; cases h)
      (fun _ _ _ _ h _ => by rw [hcx] at h; cases h) hw hnk hmS hx0 hoth
    exact ⟨V \ {v}, X, XL, Vv, Ac', Lst', D', ⟨⟨⟨B', C'.reZ rfl rfl⟩, E'⟩, (ak_emptySlot' _ _).noSwitch hes hns,
      SpecGlob.empty hes hsg, hp0.of_ppk (PPK.of_cnK hnk)⟩, hks.trans hkb⟩

/-- **P3/DelW's `EmptyHypWR` at the record** (module docstring): `WxVE.empty` with `RdVE`'s `RdThrVE`. -/
theorem emptyHypVE [Fl4Proofs.P1.PlainStore st] (Z : XSets) (H : P1.Heap) (Cs : Set U64) (kb : U64) :
    EmptyHypWR (L := L) (WVE (L := L) arI AR Z H Cs kb) (WxVE (L := L) arI AR Z H Cs kb)
      (RdVE (L := L) (A := A) Z.th H Z.vx) Z.th :=
  fun _ _ _ _ _ _ _ _ hWx hRd hD1 hD2 hF hes hA hxn hx0 hoth hmS =>
    WxVE.empty arI hWx hRd (fun t h => let ⟨y, hne, hy, hc⟩ := hRd.2.2.2 t h; ⟨y, hy, hne, hc⟩) hD1 hD2 hF hes hA hxn hx0
      hoth hmS

end

end

end Fl4Proofs.P3
