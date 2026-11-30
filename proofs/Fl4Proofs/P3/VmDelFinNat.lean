/-
P3 (line mmuAD, gen 42b56, the Architect's ruling 02:11Z, step 3): **the deletion loop's finalisation step at the record
`VmEptDelSt`, the native final caps** — endpoint, notification, reply and SC caps (P3/DelW's `FinObjHypWRcZG
finaliseCapVF` post, P3/VmDelFin's `FinPostVE`).

Each native finalisation is proved over `JAtZB` with its footprint `NatFoot` (P3/NatFoot), in place:
P3/XTopJointFinEp's `JAtZB.finEpJ`, P3/XTopJointFin's `JAtZB.finNtfnJ`, P3/XTopJointFinReply's `JAtZB.finReplyQ` with
P3/XTopJointRemove's `JAtZB.replyRemoveJD`, P3/XTopJointFinSc's `JAtZB.finScQ` with P3/XTopJointYield's
`JAtZB.completeYieldJDN`. So `VmEptState` after is P3/EptReport's `VmEptState.ofNat`.

* **`VmEptDelSt.finNatL`** (the native lifter): a final cap that no finalisation hook reads (`FinaliseHooked`, so
  `finaliseCapVF` is `finaliseCap`, P3/VirtF13), with remainder `Null`, naming no container and no VSpace key,
  neither a VCPU nor a mapped EPT cap, whose FL4 finalisation gives a spec outcome of `finaliseCap`, `JAtZB` after,
  `NatFoot`, and the slot's `EmptyReady` / `TcbReady` after: `FinPostVE`. `PPR0` by `JAtZB.finPP`
  (P3/XTopJointDelR), `RdLX` by `rdLO_noRefB` and `VsPend.of_nokey`, the rest by P3/VmDelFin's `finLiftR`.
* **`VmEptDelSt.finThreadL`** (step 2): a final thread cap, by P3/EptFinThread's `VmEptState.finThreadZS` (the slots
  and the base kept, `PPR0` by `ppr0_vcpuDetachF` then `JAtZB.finPP`); its zombie remainder is not `RmOK`, its `Rz`
  (`RzVE`) from the post.
* **`VmEptDelSt.finEpL`**, **`finNtfnL`**, **`finReplyL`**, **`finScL`**: the four kinds, the object dead after by
  P1's `fin_cap_ep.dead` / `fin_cap_ntfn.dead` / `fin_cap_reply.dead` / `fin_cap_sc.dead`, the slot ready by
  `JAtZB.ep_ready` / `ntfn_ready` / `reply_ready` / `sc_ready` and `TcbReady.of_obj`.

Premises: `P0.ArchTotal` [P] (reply, SC, thread), the platform's `ticks_to_us` [P] (SC, thread, as P3/XTopJointWJLFin's
`jFinAtL_sc`), `ZvVirtAgree` [P] and `ARKeep` [P] (thread, as P3/EptFinThread). No named premise added. The IRQ handler cap is not here: its finalisation deletes the IRQ node's
notification cap (`delete_one`), a slot change, not a `NatFoot` step. New file (root import after P3/VmDelFin).
-/
import Fl4Proofs.P3.VmDelFin
import Fl4Proofs.P3.EptFinThread
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **The native lifter** (module docstring). -/
theorem VmEptDelSt.finNatL {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {c : capability.Cap}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok c) (hfin : Fl4Spec.isFinalCap' (absCap c) σ)
    (hh : ¬ Fl4Spec.FinaliseHooked (absCap c)) (hrm : finRem c true = .Null) (hn : ∀ q, ¬ RefsObj q c)
    (hk : VKey c = none) (hv : ∀ v, c ≠ .Vcpu v) (hE : ∀ p l a' v, c ≠ .Ept p l true a' v)
    (hW : objects.finalise_cap st arI s a c true false ⦃ res => res.1 = (.Null, .Null) ∧
      ∃ (σ' : Fl4Spec.State Unit) (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        ((absCap capability.Cap.Null, absCap capability.Cap.Null), σ') ∈
          (Fl4Spec.finaliseCap (Z := Unit) (absCap c) true σ).1 ∧
        JAtZB (L := L) arI AR (Z.mv G V') H Cs Ac' Lst' D' res.2.1 res.2.2 σ' ∧
        NatFoot (L := L) (Z.mv G Vv) s σ res.2.1 σ' ∧
        EmptyReady (L := L) H G res.2.1 (cslotAddr sl) ∧ TcbReady (L := L) Z.th H G res.2.1 (cslotAddr sl) ⦄) :
    objects.finalise_cap st arI s a c (decide (Fl4Spec.isFinalCap' (absCap c) σ)) false ⦃ r =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl c r ⦄ := by
  have ed : decide (Fl4Spec.isFinalCap' (absCap c) σ) = true := decide_eq_true hfin
  rw [ed]
  refine WP.spec_mono hW ?_
  rintro ⟨⟨r1, r2⟩, s1, a1⟩ ⟨h1, σ', V', Ac', Lst', D', hm, B', F, hRd, hTR⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = c := by rw [F.ss.capV hAs.isSlot]; exact capV_of_capAt hc
  have J' := J.st.ofNat B' F
  refine J.finLiftR arI hkb hAs hc (by rw [ed]; exact hrm) rfl trivial trivial
    (by rw [ed, VirtF13.finaliseCapVF_eq _ _ hh]; exact hm) J' F.ss F.fw.1 (J.st.1.1.finPP arI hm J.pp)
    ⟨rdLO_noRefB arI (Z := Z) (G := G) (V := V') B' B'.live.1 hRd (by rw [hcv1]; exact hn) hTR,
      fun h => VsPend.of_nokey (B'.carry.vsNamed h) (by rw [hcv1]; exact hk)⟩
    ⟨fun p l a' v h _ => absurd (hcv1.symm.trans h) (hE p l a' v),
      fun p l a' v h _ => absurd (hcv1.symm.trans h) (hE p l a' v)⟩
    (fun v h => absurd h (hv v)) (fun t ht => absurd (show RefsObj t c by rw [ht]; exact rfl) (hn t))

set_option maxHeartbeats 4000000 in
/-- **A final endpoint cap's finalisation at the record** (module docstring). -/
theorem VmEptDelSt.finEpL {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {e b : U64} {x1 x2 x3 x4 : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Endpoint e b x1 x2 x3 x4))
    (hfin : Fl4Spec.isFinalCap' (absCap (.Endpoint e b x1 x2 x3 x4)) σ) :
    objects.finalise_cap st arI s a (.Endpoint e b x1 x2 x3 x4)
      (decide (Fl4Spec.isFinalCap' (absCap (.Endpoint e b x1 x2 x3 x4)) σ)) false ⦃ r =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.Endpoint e b x1 x2 x3 x4) r ⦄ := by
  have B := J.st.1.1
  have hcv := capV_of_capAt hc
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hHe : H e = some .ep := (hJ.typed _ hAs.isSlot).1 e b x1 x2 x3 x4 hcv
  refine J.finNatL arI hkb hAs hc hfin id rfl (fun _ h => h) rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (WP.spec_mono (WP.spec_and (B.finEpJ (B.hset.1 e hHe))
      (P1.fin_cap_ep.dead (ar := arI) s a e b x1 x2 x3 x4 false B.blk hHe)) ?_)
  rintro ⟨⟨r1, r2⟩, s1, a1⟩ ⟨⟨e1, -, σ1, V1, hm1, B1, -, hSS1, -, F⟩, d1⟩
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Endpoint e b x1 x2 x3 x4 := by rw [hSS1.capV hAs.isSlot, hcv]
  have hdp : DeadP (L := L) H s1 e :=
    ⟨fun h => (by rw [hHe] at h; cases h), fun _ => d1, fun h => (by rw [hHe] at h; cases h),
      fun h => (by rw [hHe] at h; cases h), fun z h => (by rw [hHe] at h; cases h)⟩
  obtain ⟨g1, g2⟩ := range_ep e b x1 x2 x3 x4 (B.kern.heap.fits e _ hHe)
  exact ⟨e1, σ1, V1, Ac, Lst, D, hm1, B1, F, JAtZB.ep_ready arI B1 hAs.isSlot hcv1 hdp,
    TcbReady.of_obj (sz := 2 ^ 4) (fun h => by rw [hHe] at h; cases h)
      (fun q hq hne => B.kern.heap.disj q _ e _ hq hHe hne) Nat.one_le_two_pow (by rw [hcv1]; exact g1)
      (by rw [hcv1]; exact g2)⟩

set_option maxHeartbeats 4000000 in
/-- **A final notification cap's finalisation at the record** (module docstring). -/
theorem VmEptDelSt.finNtfnL {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p b : U64} {w r : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Notification p b w r))
    (hfin : Fl4Spec.isFinalCap' (absCap (.Notification p b w r)) σ) :
    objects.finalise_cap st arI s a (.Notification p b w r)
      (decide (Fl4Spec.isFinalCap' (absCap (.Notification p b w r)) σ)) false ⦃ res =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.Notification p b w r) res ⦄ := by
  have B := J.st.1.1
  have hcv := capV_of_capAt hc
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hHp : H p = some .ntfn := ((hJ.typed _ hAs.isSlot).2.1 p b w r hcv).2
  refine J.finNatL arI hkb hAs hc hfin id rfl (fun _ h => h) rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (WP.spec_mono (WP.spec_and (B.finNtfnJ (B.hset.2.1 p hHp))
      (P1.fin_cap_ntfn.dead (ar := arI) s a p b w r false B.blk hHp hHp)) ?_)
  rintro ⟨⟨r1, r2⟩, s1, a1⟩ ⟨⟨e1, -, σ1, V1, hm1, B1, -, -, hSS1, -, F⟩, d1, d2, d3⟩
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Notification p b w r := by rw [hSS1.capV hAs.isSlot, hcv]
  have hdp : DeadP (L := L) H s1 p :=
    ⟨fun h => (by rw [hHp] at h; cases h), fun h => (by rw [hHp] at h; cases h), fun _ => ⟨d1, d2, d3⟩,
      fun h => (by rw [hHp] at h; cases h), fun z h => (by rw [hHp] at h; cases h)⟩
  obtain ⟨g1, g2⟩ := range_ntfn p b w r (B.kern.heap.fits p _ hHp)
  exact ⟨e1, σ1, V1, Ac, Lst, D, hm1, B1, F, B1.ntfn_ready hAs.isSlot hcv1 (Or.inl hdp),
    TcbReady.of_obj (sz := 2 ^ 6) (fun h => by rw [hHp] at h; cases h)
      (fun q hq hne => B.kern.heap.disj q _ p _ hq hHp hne) Nat.one_le_two_pow (by rw [hcv1]; exact g1)
      (by rw [hcv1]; exact g2)⟩

set_option maxHeartbeats 4000000 in
/-- **A final reply cap's finalisation at the record** (module docstring): `reply_remove` by
`JAtZB.replyRemoveJD` (the dead set kept). -/
theorem VmEptDelSt.finReplyL [Fl4Proofs.P1.PlainStore st] (hT : P0.ArchTotal arI) {G : MdbGhost} {Vv : XVs}
    {kb : U64} (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p : U64} {g : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Reply p g))
    (hfin : Fl4Spec.isFinalCap' (absCap (.Reply p g)) σ) :
    objects.finalise_cap st arI s a (.Reply p g) (decide (Fl4Spec.isFinalCap' (absCap (.Reply p g)) σ)) false
      ⦃ r => FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.Reply p g) r ⦄ := by
  have B := J.st.1.1
  have hcv := capV_of_capAt hc
  obtain ⟨Tr, Cq, hJ⟩ := B.jpl
  have hHp : H p = some .reply := (hJ.typed _ hAs.isSlot).2.2 p g hcv
  refine J.finNatL arI hkb hAs hc hfin id rfl (fun _ h => h) rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (WP.spec_mono (WP.spec_and (B.finReplyQ hT
      (Q := fun V' Ac' Lst' s' a' σ' => JAtZB (L := L) arI AR ((Z.mv G Vv).mv G V') H Cs Ac' Lst' D s' a' σ' ∧
        NatFoot (L := L) (Z.mv G Vv) s σ s' σ') (fun _ _ _ _ _ _ B' F => ⟨B', F⟩)
      (fun r t x hr ht hk hst => WP.spec_mono (B.replyRemoveJD hT hr ht hk hst)
        fun _ ⟨h1, σ', V', Ac', Lst', D', e, B', F, hSS, hks, hD, _⟩ => by
          subst hD; exact ⟨h1, σ', V', Ac', Lst', e, ⟨B', F⟩, hSS, hks⟩) (B.hset.2.2 p hHp))
      (P1.fin_cap_reply.dead (ar := arI) hT s a p g false B.blk hHp)) ?_)
  rintro ⟨⟨r1, r2⟩, s1, a1⟩ ⟨⟨e1, -, σ1, V1, Ac1, Lst1, hm1, ⟨B1, F⟩, hSS1, -⟩, d1⟩
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Reply p g := by rw [hSS1.capV hAs.isSlot, hcv]
  have hdp : DeadP (L := L) H s1 p :=
    ⟨fun h => (by rw [hHp] at h; cases h), fun h => (by rw [hHp] at h; cases h),
      fun h => (by rw [hHp] at h; cases h), fun _ => d1, fun z h => (by rw [hHp] at h; cases h)⟩
  obtain ⟨g1, g2⟩ := range_reply p g (B.kern.heap.fits p _ hHp)
  exact ⟨e1, σ1, V1, Ac1, Lst1, D, hm1, B1, F, JAtZB.reply_ready arI B1 hAs.isSlot hcv1 hdp,
    TcbReady.of_obj (sz := 2 ^ 5) (fun h => by rw [hHp] at h; cases h)
      (fun q hq hne => B.kern.heap.disj q _ p _ hq hHp hne) Nat.one_le_two_pow (by rw [hcv1]; exact g1)
      (by rw [hcv1]; exact g2)⟩

set_option maxHeartbeats 4000000 in
/-- **A final SC cap's finalisation at the record** (module docstring): the carried predicate `NatFoot` from the
start (`JAtZB.natTrans`), the yielder by `JAtZB.completeYieldJDN`; the switch-target clause from `NoSwitch`. -/
theorem VmEptDelSt.finScL (hT : P0.ArchTotal arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p sb : U64}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.SchedContext p sb))
    (hfin : Fl4Spec.isFinalCap' (absCap (.SchedContext p sb)) σ) :
    objects.finalise_cap st arI s a (.SchedContext p sb)
      (decide (Fl4Spec.isFinalCap' (absCap (.SchedContext p sb)) σ)) false ⦃ r =>
      FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.SchedContext p sb) r ⦄ := by
  have B := J.st.1.1
  have hcv := capV_of_capAt hc
  have hC' := B.scCap arI hAs hc
  obtain ⟨hHp, hpC, hpz, hna, hidle, -, hpi⟩ :=
    JAtZB.scCapFacts arI B hAs hc ⟨hC'.1, hC'.2, fun _ _ _ _ _ u hu => (J.ns u hu).elim⟩
  have hpS : p ∈ P1.Heap.scs H := ⟨_, hHp⟩
  refine J.finNatL arI hkb hAs hc hfin id rfl (fun _ h => h) rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (WP.spec_mono (WP.spec_and (B.finScQ arI hT hpC hpz hpi hpS hna hidle
      (P := fun s' σ' => NatFoot (L := L) (Z.mv G Vv) s σ s' σ') (fun _ hP F => B.natTrans hP F.cast)
      (NatFoot.refl _ s σ)
      (fun V3 Ac3 Lst3 s3 a3 σ3 B3 hP q hq h0 => by
        obtain ⟨Q, R, -, hs⟩ := B3.xtop.fin.1.1.1.lists
        obtain ⟨y5, n5, hk5, hx5⟩ := hs.scs q hq
        obtain ⟨t, ht, et, -⟩ := B3.yld.frm q hq y5 n5 hk5 _
          (by rw [hx5.yieldFrom, ← scYieldFromA_eq, Notif.optRef_ne h0])
        have hjT : L.mem s3 (scYieldFromA q) ∈ Z.T := by rw [← P1.eq_of_bv et]; exact ht
        exact WP.spec_mono (B3.completeYieldJDN hT hticks.1 (hticks.2 a3) hjT)
          fun _ ⟨σ', he, V, Ac', Lst', B', F⟩ => ⟨σ', he, V, Ac', Lst', B', B.natTrans hP F.cast⟩))
      (WP.spec_and (P1.fin_cap_sc.slots (ar := arI) hT s a p sb true false B.blk hpS hpz hna hidle)
        (P1.fin_cap_sc.dead (ar := arI) hT s a p sb false B.blk hpS hpz hna hidle))) ?_)
  rintro ⟨⟨r1, r2⟩, s1, a1⟩ ⟨⟨σ1, hm1, ⟨V1, Ac1, Lst1, B1, F⟩, y1⟩, ⟨e, -⟩, d1, d2, d3⟩
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .SchedContext p sb := by rw [F.ss.capV hAs.isSlot, hcv]
  have hdp : DeadP (L := L) H s1 p :=
    ⟨fun h => (by rw [hHp] at h; cases h), fun h => (by rw [hHp] at h; cases h),
      fun h => (by rw [hHp] at h; cases h), fun h => (by rw [hHp] at h; cases h), fun _ _ => ⟨d1, d2, d3, y1⟩⟩
  have hpfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := by
    have := B.kern.heap.fits p _ hHp
    simpa only [P1.HKind.bits] using this
  have hsb : sb.val < 64 := by
    by_contra hge
    have : 2 ^ 64 ≤ 2 ^ sb.val := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 1 ≤ p.val := by
      rcases Nat.eq_zero_or_pos p.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hpz
      · exact h
    omega
  obtain ⟨g1, g2⟩ := range_sc p sb hsb hpfit
  exact ⟨e, σ1, V1, Ac1, Lst1, D, hm1, B1, F, JAtZB.sc_ready arI B1 hcv1 hHp hdp,
    TcbReady.of_obj (sz := 2 ^ sb.val) (fun h => by rw [hHp] at h; cases h)
      (fun q hq hne => B.kern.heap.disj q _ p _ hq hHp hne) Nat.one_le_two_pow (by rw [hcv1]; exact g1)
      (by rw [hcv1]; exact g2)⟩

set_option maxHeartbeats 4000000 in
/-- **A final thread cap's finalisation at the record** (module docstring): P3/EptFinThread's
`VmEptState.finThreadZS`; the remainder a zombie of 6 slots, so not `RmOK` (no `Rd`), its `Rz` from the post. -/
theorem VmEptDelSt.finThreadL (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {G : MdbGhost} {Vv : XVs} {kb : U64}
    (J : VmEptDelSt (L := L) arI V X XL AR (Z.mv G Vv) H Cs Ac Lst D s a σ) (hkb : L.ksb s = kb)
    {sl : Fl4Spec.CslotPtr} (hAs : AbsSlot Z.th sl) {p : U64}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Thread p)) (hfin : Fl4Spec.isFinalCap' (absCap (.Thread p)) σ) :
    objects.finalise_cap st arI s a (.Thread p) (decide (Fl4Spec.isFinalCap' (absCap (.Thread p)) σ)) false
      ⦃ r => FinPostVE (L := L) arI AR Z H Cs kb s σ G sl (.Thread p) r ⦄ := by
  have B := J.st.1.1
  have hDS : DState (L := L) Z.th s σ G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  have hcv := capV_of_capAt hc
  have hpt : Z.th p = some .tcb := hDS.1.2.1.abs hAs hc
  have hpT : p ∈ Z.T := B.thT p hpt
  have hid : p.bv ≠ σ.idleThread := by
    intro e
    obtain ⟨c0, ac0, hc0, hca0, hg0⟩ := hDS.1.1.abs_cap hAs
    rw [hc] at hc0; cases eq_of_ok_eq hc0
    rw [hca0.abs] at hg0
    have ha0 := (getCap_set_iff σ sl.1 sl.2 _).1 (congrArg Prod.fst hg0)
    apply J.sg.idle sl.1 sl.2 _ ha0 (by simp [IsPageCap, absCap])
    rw [← e]; simp [absCap, Fl4Spec.objRefs]
  obtain ⟨hna, hidle⟩ := B.words_of_spec hpT (fun u hu => (J.ns u hu).elim) hid
  have ed : decide (Fl4Spec.isFinalCap' (absCap (.Thread p)) σ) = true := decide_eq_true hfin
  rw [ed]
  refine WP.spec_mono (J.st.finThreadZS hAT hVA hK hticks hpt hna hidle) ?_
  rintro ⟨⟨r1, r2⟩, s1, a1⟩ ⟨h1, σ', hm, V', Ac', Lst', J', h2, h3, h4, h5, hSS, hks, hpp⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  have hcv1 : capV (L.mem s1) (cslotAddr sl) = .Thread p := by rw [hSS.capV hAs.isSlot, hcv]
  have B' := J'.1.1
  have hab : absCap (capability.Cap.Zombie p capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS) =
      Fl4Spec.Cap.zombie p.bv none 6 := by
    simp [absCap, zombieBits, capability.ZOMBIE_TCB, layout.tcb.NUM_SLOTS]
  refine ⟨by rw [ed]; simp [finRem, layout.tcb.NUM_SLOTS], trivial, trivial, σ', G,
    by rw [ed]; show ((absCap (capability.Cap.Zombie p capability.ZOMBIE_TCB layout.tcb.NUM_SLOTS), absCap .Null), σ') ∈ _
       rw [hab]; exact hm,
    ⟨B'.xtop.rel.2.1, B'.del, B'.xtop.rel.2.2.1⟩, hcv1, fun y hy _ => Or.inl (hSS.capV hy),
    (MdbStep.refl hDS.1.2.2.1).same_right hDS.1.2.2.1 hSS,
    ⟨V, X, XL, V', Ac', Lst', D, ⟨J', ak_finaliseCapVF_ns hm J.ns, SpecGlob.finVF hm J.sg, hpp J.pp⟩, hks.trans hkb⟩,
    fun h => ?_, fun _ _ _ _ => ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
  · rcases h with h | ⟨q, zt, n, h, hn⟩
    · cases h
    · cases h
      simp [layout.tcb.NUM_SLOTS] at hn
  · rw [hcv1] at hq; cases hq; exact ⟨h2, h3, h4⟩
  · rw [hcv1] at hq; cases hq; exact h5

end

end

end Fl4Proofs.P3
