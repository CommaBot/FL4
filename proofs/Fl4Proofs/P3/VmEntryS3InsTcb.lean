/-
P3 (line mmuAD, Stage 3, Thread labels, route D): **a cap inserted into an empty TCB slot at a `VmEptState`**
(`VmEptState.insTcbV`): P3/XTopJointTcbInstall's `JAtZB.insTJ`, then `VmEptState.ofCn`. The slot fact `CnVtx` by
`cnVtx_one` (only the TCB slot changes; its cap's VT-x view `VtOK` against the source's, as `derive_vt` gives for a
derived cap: a derived Frame cap is unmapped, no view), the TCBs' `SLOT_EPT` kept (the slot written is not slot 5).

No premise. New file; no existing statement changed.
-/
import Fl4Proofs.P3.VmEntryS3XferAll
import Fl4Proofs.P3.XTopJointTcbInstall
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

/-- `CnVtx` of a step writing one empty slot `d` with a cap whose VT-x view is `VtOK` against a source slot's. -/
theorem cnVtx_one {th : TypedHeap} {m m' : U64 → U64} {x d : U64} {c' : capability.Cap}
    (hx : IsSlot th x) (hdv : capV m d = .Null) (hdc : capV m' d = c')
    (hoth : ∀ z, IsSlot th z → z ≠ d → capV m' z = capV m z) (hvt : VtOK (capV m x) c') : CnVtx th m m' := by
  refine ⟨fun y => y, fun y hy => hy, fun y y' _ _ h => h, fun y hy => ⟨y, hy, rfl⟩, fun z hz => ?_⟩
  by_cases ed : z = d
  · subst ed
    exact Or.inr ⟨hdv, x, hx, by rw [hdc]; exact hvt⟩
  · exact Or.inl (by rw [hoth z hz ed])

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
  {VX XX : Set U64} {XL : U64 → Nat}

set_option maxHeartbeats 4000000 in
/-- **An insertion into an empty TCB slot (not `SLOT_EPT`) keeps `VmEptState`** (module docstring). -/
theorem VmEptState.insTcbV (J : VmEptState (L := L) arI VX XX XL AR Z H Cs Ac Lst D s a σ) {n : Nat}
    {σ' : Fl4Spec.State Unit}
    (hok : n = 2 → Endp.IpcBufCapOK σ') {t : U64} (ht : Z.th t = some .tcb)
    (hn : n < tcbSlots) (hn5 : n ≠ 5) {c : Fl4Spec.Cap} {src : Fl4Spec.CslotPtr} {s' : S}
    {G' : MdbGhost}
    (hci : Fl4Spec.capInsert (Z := Unit) c src (t.bv, Fl4Spec.tcbCnodeIndex n) σ = ({((), σ')}, False))
    (hDS' : DState (L := L) Z.th s' σ' G') (hSt : MdbStep (L.mem s) Z.G (L.mem s') G')
    (hwS : P1.WritesIn st s s' (Sched.SlotWd Z.th))
    (hnull : capV (L.mem s) (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n)) = .Null)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n) →
      capV (L.mem s') y = capV (L.mem s) y)
    (hnu : isUt (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))) = false)
    (hnn : capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n)) ≠ .Null)
    (hsh : ∃ y0, IsSlot Z.th y0 ∧
      shape (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))) = shape (capV (L.mem s) y0))
    (hfh : n = 3 → capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n)) = .Null ∨
      ∃ ep b0 b1 b2 b3 b4, capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n)) = .Endpoint ep b0 b1 b2 b3 b4)
    (hbs : n = 2 → Sched.BufSlotOK (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))))
    (hlive : ∃ y, IsSlot Z.th y ∧ capV (L.mem s) y = .Thread t)
    (hvt : ∀ P L4 L3 L2 L1 : Set U64, Vs.VsSlotsW Z.th P L4 L3 L2 L1 (L.mem s) →
      Vs.VCapW P L4 L3 L2 L1 (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))))
    (hft : ∀ U : Nat → Prop, Vs.FrSlots Z.th U (L.mem s) →
      Vs.FrIn U (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))))
    (hnt : Vs.VsNat Z.th (L.mem s) → Vs.NativeCap (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))))
    (htt : ∀ R, Vs.TabSlots Z.th R (L.mem s) → Vs.TabR R (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))))
    (hkr : Vs.VKey (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))) ≠ none →
      (∃ y0, IsSlot Z.th y0 ∧ y0 ≠ cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n) ∧
        capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n)) = capV (L.mem s) y0) ∧
      ¬ Vs.TabUn (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n))))
    {x : U64} (hx : IsSlot Z.th x)
    (hvtx : VtOK (capV (L.mem s) x) (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex n)))) :
    ∃ (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
      VmEptState (L := L) arI VX XX XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' s' a σ' := by
  obtain ⟨Ac', Lst', D', B'⟩ := J.1.1.insTJ hok ht hn hci hDS' hSt hwS hnull hcap hnu hnn hsh hfh hbs hlive hvt hft
    hnt htt hkr
  have hAd : AbsSlot Z.th (t.bv, Fl4Spec.tcbCnodeIndex n) := ⟨t, rfl, Or.inr ⟨ht, n, hn, rfl⟩⟩
  have hmem : ((), σ') ∈ (Fl4Spec.capInsert (Z := Unit) c src (t.bv, Fl4Spec.tcbCnodeIndex n) σ).1 := by
    rw [hci]; rfl
  refine ⟨Ac', Lst', D', J.ofCn B' hwS (cnVtx_one hx hnull rfl hcap hvtx) hSt ?_ (capInsert_nkn c _ _ σ _ hmem)⟩
  intro u hu
  refine Or.inr (Or.inr ⟨hu, hcap _ (isSlot_eptSlot hu) fun e => hn5 ?_⟩)
  have hA5 : AbsSlot Z.th (u.bv, Fl4Spec.tcbCnodeIndex 5) := ⟨u, rfl, Or.inr ⟨hu, 5, by decide, rfl⟩⟩
  have e2 := cslotAddr_inj J.1.1.xtop.rel.1 hA5 hAd e
  have e3 := congrArg (fun p : Fl4Spec.CslotPtr => blVal 0 p.2) e2
  simp only at e3
  rw [tcbCnodeIndex_blVal 5 (by decide), tcbCnodeIndex_blVal n hn] at e3
  exact e3.symm

end

end

end Fl4Proofs.P3
