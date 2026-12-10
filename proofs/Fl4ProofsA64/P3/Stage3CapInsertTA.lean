/-
P3 (aarch64, A64-P3 Lift 3b labels): **the shared `cdt::insert` record step for a TCB destination slot** (parts).

`Stage3ArmCnCopyA.capInsertGenA` finishes `JStage3A` across an insert into a CNode slot. A TCB label inserts into a TCB
slot (the IPC buffer slot 2, the fault handler slot 3, the timeout handler slot 4), where the buffer, fault-handler
and idle-slot relations differ per slot. So this module proves the common part and stops before `of_capDerivA`:

* **`CapInsPartsA`**: the slot-write facts `of_capDerivA` takes (writes, caps from, spec slot frame, CDT / original-flag
  liveness, the null-original and no-idle-cap facts, `JAtZAX`, `SInvXA`, J5), the other slots kept and the new cap.
* **`JStage3A.capInsertTcbSlotA`**: the whole `JStage3A` for slot `i ∉ {1, 2}` of a TCB (the CSpace root, the fault
  handler, the timeout handler), whose buffer and idle-slot relations are kept; for the fault-handler slot 3 the new cap
  is `Null` or an endpoint cap (`hfh3`, `of_capDerivFhA`).
* **`JStage3A.capInsertPartsTA`**: the parts across `cdt::insert nc ss sd` against `cap_insert`, `sd` any typed slot of
  the heap (`AbsSlotA`) whose spec object exists (`hkd`), `ss` a CNode slot; the derivation facts as `capInsertGenA`.

* **`nullOrEp_validFhA`**: a decode-site valid fault handler is `NullOrEp`.

No named premise (those of `capInsertGenA`). New module.
-/
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
import Fl4ProofsA64.P3.Stage3ArmCnCopyA
import Fl4ProofsA64.P3.CnSlotSbA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add


/-- **What a `cap_insert` leaves, for `of_capDerivA`** (module docstring). -/
structure CapInsPartsA {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (AR : A → HwRootA → Prop)
    (Z' : XSetsA) (H : Heap) (OS : Set U64) (s s2 : S) (a : A) (σ σ2 : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) (n : Nat) (src dest : U64) (nc : capability.Cap) (anc : Fl4SpecA64.Cap) : Prop where
  w : WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅)
  F : CapsFromA st OS s s2
  HS : SpecSlotA σ σ2
  W : WfKeepA σ σ2
  hms : σ2.machineState = σ.machineState
  hcdt : ∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
    σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0)
  horig : ∀ x, σ2.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true
  origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z'.th sl
  nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false
  hsc : ∀ sl a, specCapAtA σ2 sl = some a → (∃ sl0, specCapAtA σ sl0 = some a) ∨ NoIdleCapV m n a
  jx : JAtZAX (L := L) AR Z' s2 a σ2 m
  sinv : SInvXA σ2 m n
  j5 : J5A st Z' H OS s2 σ2 m
  hvt : IdleSlotNewA σ σ2 m n
  ek : ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s2 y = capA st s y
  ed : capA st s2 dest = nc
  hfull : FullA (capA st s2 src) (capA st s src)

/-- **A decode-site valid fault handler is `Null` or an endpoint of the heap** (the `NullOrEp` the fault-handler slot
needs), from the cap typing `CapTyA` of its source slot. -/
theorem nullOrEp_validFhA {S : Type} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {OS : Set U64} {s : S}
    {src : U64} (hT : CapTyA st H OS s) (hsrc : src ∈ OS)
    (hv : faults.valid_fault_handler (capA st s src) = ok true) : NullOrEp H (capA st s src) := by
  have k := hT src hsrc
  generalize capA st s src = c at hv k ⊢
  cases c with
  | Null => exact Or.inl rfl
  | Endpoint p b x y z w => exact Or.inr ⟨p, b, x, y, z, w, rfl, k.1 _ _ _ _ _ _ rfl⟩
  | _ => exact absurd (okinj hv) Bool.false_ne_true

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **The parts of `JStage3A` across a `cap_insert` of `nc` from the CNode slot `ss` into any typed slot `sd`** (a CNode
slot or a TCB slot; `Stage3ArmCnCopyA.capInsertGenA` without the buffer / fault-handler / idle-slot relations): the
slot-write facts `of_capDerivA` takes, for the caller to finish with its own. -/
theorem JStage3A.capInsertPartsTA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hAd : AbsSlotA Z.th sd) (hkd : σ.kheap sd.1 ≠ none) (hsd1 : ∀ c < n, sd ≠ (m.idleThreadOf c, tcbCnodeIndex 1))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hsci : NoIdleCapV m n anc) (hno : CapObjOkA Z nc) (hoffN : NodeOffA (L.ksb s) nc)
    (hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true)
    (hsib : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hbeq : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) =
      isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA ss)) (capA st s (cslotAddrA ss)) nc
        (revFA nc (capA st s (cslotAddrA ss))))
    (hJ5 : (∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
        ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) →
      ∀ σ' : Fl4SpecA64.State Unit, cdt.insert_with_cap st s nc (capA st s (cslotAddrA ss)) (cslotAddrA ss)
        (cslotAddrA sd) ⦃ s' =>
        WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' (cslotAddrA sd) = nc ∧
        FullA (capA st s' (cslotAddrA ss)) (capA st s (cslotAddrA ss)) ∧
        (∀ y ∈ OS, y ≠ cslotAddrA ss → y ≠ cslotAddrA sd → capA st s' y = capA st s y) ∧
        J5A st { Z with G := ⟨insG (cslotAddrA ss) (cslotAddrA sd) Z.G.chains, insParA Z.G.par (cslotAddrA ss)
          (cslotAddrA sd) (isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA ss)) (capA st s (cslotAddrA ss)) nc
            (revFA nc (capA st s (cslotAddrA ss))))⟩ } H OS s' σ' m ⦄)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      CapInsPartsA st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s s2 a σ σ2 m n
        (cslotAddrA ss) (cslotAddrA sd) nc anc := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have J1 := J
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := J1.j5.2.1 _ hsS
  have xd : cslotAddrA sd ∈ OS := J1.j5.2.1 _ hdS
  have cd0 : capA st s (cslotAddrA sd) = .Null := hdn
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J1.j5.2.2
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  have hokAnc : CapOkA σ.interruptIrqNode sd anc := by
    have h0 := capOk_insA E1.j.1.irq hdo hoffN
    cases nc with
    | PageTable p mp asid va =>
      cases mp
      · rw [← hanc]; exact h0
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hanc
        refine ⟨fun irq hirq' hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
        have hi := h0.1 irq hirq' hsl
        simp [IrqCapA, absCapA] at hi
    | _ => rw [← hanc]; exact h0
  have hIns : cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) =
      cdt.insert_with_cap st s nc (capA st s (cslotAddrA ss)) (cslotAddrA ss) (cslotAddrA sd) := by
    unfold cdt.insert; rw [capA_eq, bind_ok]
  have hst0 : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) :=
    fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))
  have mJ := hJ5 hst0 σ
  rw [← hIns] at mJ
  have hsd0 : cslotAddrA ss ≠ cslotAddrA sd := fun e => hsn (by rw [e]; exact hdn)
  have hsG0 : cslotAddrA ss ∈ Z.G.chains.flatten := (hTr.lk.members _).2 ⟨xs, hsn⟩
  have mB : cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      (∀ y ∈ OS, y ≠ cslotAddrA sd → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y ∧
        fbA st s' y = fbA st s y) ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s' (cslotAddrA sd) = revFA nc (capA st s (cslotAddrA ss)) ∧
      fbA st s' (cslotAddrA sd) = revFA nc (capA st s (cslotAddrA ss)) ⦄ := by
    rw [hIns]
    exact insWC_bitsA hO xs xd hsd0 rfl hw (fun h => ((hTr.lk.members _).1 ((hTr.lk.lkF hO.nz).nxm _ hsG0 h)).1)
  have mv := WP.spec_and (WP.spec_and (cap_insert_refinesA s σ Z.G J1.j.1.st J1.j.1.cdt hP hO hTr J1.j5.2.1 hnul hAs hAd
    hsn cd0 hdc hwf hanc hw hn (Or.inl hal) hk hut hub hsib) mJ) mB
  obtain ⟨s2, hs2, ⟨⟨σ2, hm, hst2, hcdt2, -, HS, hcs2⟩, w, ed, hfull, ek, -⟩, hbk, hrb, -⟩ := spec_existsA mv
  have j5' : J5A st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m := by
    have mJ2 := hJ5 hst0 σ2
    rw [← hIns] at mJ2
    obtain ⟨s2', hs2', -, -, -, -, J5'⟩ := spec_existsA mJ2
    rw [hs2] at hs2'; have e := okinj hs2'; subst e
    rw [hbeq]; exact J5'
  have jx : JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } s2 a σ2 m := by
    refine J1.j.of_slotWrites w (fun b hb' hb => hoff b hb hb') hfal _ HS hst2 hcdt2 (fun y hy => ?_)
      (PtClosedA.ofTab (PtCapClosedA.of_ins (PtSrcA.of_deriv hsS hD) hcs2)
        (TabClosedA.of_copy hcs2
          (RootCopyA.of_der (mem := L.mem s) hsS (by rw [capAtA_eq (st := st)]; exact hrd))))
    rcases hcs2 y hy with e | e | ⟨p, b, i, d, e⟩ <;> rw [e]
    · exact J1.j.capObj hy
    · exact hno
    · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), trivial⟩
  have F : CapsFromA st OS s s2 :=
    CapsFromA.of_insA xs xd hD cd0 ed hfull (fun p b i d h => hTr.ut.fib _ xs p b i d h) ek
      (fun y hy hyd => (hbk y hy hyd).1)
      (fun fr => by rw [hrb]; exact revFA_frame (by rw [ed] at fr; exact fr) _)
  -- the spec side
  obtain ⟨asc, hgs, -⟩ := getCap_eqA J1.j.1.st hAs
  obtain ⟨dc, hgd0, -⟩ := getCap_eqA J1.j.1.st hAd
  have hgd : ∀ y ∈ (getCap (Z := Unit) sd σ).1, y.2 = σ := fun y hy => by
    rw [hgd0] at hy; obtain rfl : y = (dc, σ) := hy; rfl
  obtain ⟨σa, σb, v, h1, h2, ecdt, eorig, ekh⟩ := capInsert_outA hgs hgd hm
  obtain ⟨c2, o2, -⟩ := setCap_keepsA h2
  have A1 : σa.cdt = σ.cdt ∧ σa.isOriginalCap = σ.isOriginalCap ∧ WfKeepA σ σa ∧
      ∀ p o', σa.kheap p = some o' → ∃ o, σ.kheap p = some o ∧
        (∀ b c, Fl4SpecA64.capOf o' b = some c → ((p, b) = ss ∧ c = maxFreeIndexUpdate asc) ∨
          Fl4SpecA64.capOf o b = some c) ∧
        ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) := by
    rcases h1 with rfl | h1
    · exact ⟨rfl, rfl, WfKeepA.of_kheap rfl, fun p o h => ⟨o, h, fun _ _ h => Or.inr h, fun _ => Iff.rfl⟩⟩
    · obtain ⟨c1, o1, -⟩ := setCap_keepsA h1
      exact ⟨c1, o1, setCap_wfA _ _ _ _ h1, setCap_objsA h1⟩
  have W : WfKeepA σ σ2 := (A1.2.2.1.trans (setCap_wfA _ _ _ _ h2)).trans (WfKeepA.of_kheap ekh)
  have hms : σ2.machineState = σ.machineState := capInsert_msA _ _ _ _ _ hm
  have ec : σ2.cdt = Function.update σ.cdt sd (if v then some ss else σ.cdt ss) := by
    rw [ecdt, c2, A1.1]
  have eo : σ2.isOriginalCap = Function.update σ.isOriginalCap sd
      (decide (Fl4SpecA64.isCapRevocable anc asc)) := by
    rw [eorig, o2, A1.2.1]
  have kk : ∀ r : Fl4SpecA64.CslotPtr, (r = ss ∨ r = sd) → σ.kheap r.1 ≠ none := by
    intro r hr
    rcases hr with e | e <;> rw [e]
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      rw [hCs.1, hk1]; simp
    · exact hkd
  have hcdtS : ∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0) := by
    intro p q h sl hsl
    rw [ec] at h
    by_cases ep : p = sd
    · rw [ep, Function.update_self] at h
      rcases hsl with e | e
      · exact Or.inl (kk _ (Or.inr (e.trans ep)))
      · split at h
        · cases h; exact Or.inl (kk _ (Or.inl e))
        · exact Or.inr ⟨ss, q, h, Or.inr e⟩
    · rw [Function.update_of_ne ep] at h
      exact Or.inr ⟨p, q, h, hsl⟩
  have horig : ∀ p, σ2.isOriginalCap p = true → σ.kheap p.1 ≠ none ∨ σ.isOriginalCap p = true := fun p h => by
    by_cases ep : p = sd
    · exact Or.inl (kk _ (Or.inr ep))
    · rw [eo, Function.update_of_ne ep] at h; exact Or.inr h
  have origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z.th sl := fun p h => by
    by_cases ep : p = sd
    · rw [ep]; exact hAd
    · rw [eo, Function.update_of_ne ep] at h; exact J1.origLive p h
  have capE : ∀ sl c, specCapAtA σ2 sl = some c →
      specCapAtA σ sl = some c ∨ (sl = sd ∧ c = anc) ∨ (sl = ss ∧ c = maxFreeIndexUpdate asc) := by
    refine specCapAtA_orA (Q := fun sl c => (sl = sd ∧ c = anc) ∨ (sl = ss ∧ c = maxFreeIndexUpdate asc)) HS
      (fun p o h => ?_)
    rw [ekh] at h
    obtain ⟨ob, kb, cb, wb⟩ := setCap_objsA h2 p o h
    obtain ⟨oa, ka, ca, wa'⟩ := A1.2.2.2 p ob kb
    refine ⟨oa, ka, fun b c hb => ?_, fun n => (wb n).trans (wa' n)⟩
    rcases cb b c hb with h | h
    · exact Or.inl (Or.inl h)
    · rcases ca b c h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hsAsc : specCapAtA σ ss = some asc := by
    obtain ⟨cs, hk1, hwf1, hr1⟩ := J1.j.1.st.cnode ps _ hCs.2
    obtain ⟨c0, hc0, -⟩ := hr1 ss.2 rfl
    have hk2 : σ.kheap ss.1 = some (.cnode ss.2.length cs) := by rw [hCs.1]; exact hk1
    have hm0 : (c0, σ) ∈ (getCap (Z := Unit) ss σ).1 := getCap_cnode_memA hk2 hwf1 hc0
    rw [hgs] at hm0
    have e0 : c0 = asc := (Prod.mk.inj hm0).1
    unfold specCapAtA; simp only [hk2]; rw [if_pos hwf1, ← e0]; exact hc0
  have hsc : ∀ sl c, specCapAtA σ2 sl = some c → (∃ sl0, specCapAtA σ sl0 = some c) ∨ NoIdleCapV m n c :=
    fun sl c h => by
      rcases capE sl c h with h | ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inl ⟨sl, h⟩
      · exact Or.inr (e ▸ hsci)
      · rw [e]
        cases asc
        all_goals first
          | exact Or.inl ⟨ss, hsAsc⟩
          | exact Or.inr ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  have nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := fun sl h => by
    by_cases f1 : sl = sd
    · exfalso
      rw [f1] at h
      exact specCap_nnA jx.1.st hAd
        (fun h' => hn ((show capAtA (L.mem s2) (cslotAddrA sd) = nc from ed).symm.trans h')) h
    by_cases f2 : sl = ss
    · exfalso
      rw [f2] at h
      refine specCap_nnA jx.1.st hAs (fun h' => ?_) h
      have h'' : capA st s2 (cslotAddrA ss) = .Null := h'
      rcases hfull with e | ⟨p, b, i, d, i1, -, e, -⟩
      · exact hsn (e.symm.trans h'')
      · rw [e] at h''; cases h''
    rw [eo, Function.update_of_ne f1]
    rcases capE sl _ h with h0 | ⟨e, -⟩ | ⟨e, -⟩
    · exact J1.nullOrig sl h0
    · exact absurd e f1
    · exact absurd e f2
  have sinv : SInvXA σ2 m n := J1.sinv.capInsert hokAnc hm
  refine ⟨s2, σ2, hs2, hm, Sched.BodyKeepA.ofSlot HS hms,
    fun p y k h => HS.keep h (fun r cs e => by cases e) (fun x e => by cases e), ?_⟩
  have hvt : IdleSlotNewA σ σ2 m n := fun c hc a ha => by
    rcases capE _ _ ha with h | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl h
    · exact absurd e.symm (hsd1 c hc)
    · exfalso
      obtain ⟨x, hx, -⟩ := J1.sidle.f3 c hc
      obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      have e1 : m.idleThreadOf c = ss.1 := congrArg Prod.fst e
      rw [e1, hCs.1, hk1] at hx
      cases hx
  exact ⟨w, F, HS, W, hms, hcdtS, horig, origLive, nullOrig, hsc, jx, sinv, j5', hvt, ek, ed, hfull⟩

set_option maxHeartbeats 4000000 in
/-- **The parts across a `cap_insert` of a cap derived from the source's into any typed slot** (`capInsertA` with
`capInsertPartsTA`). -/
theorem JStage3A.capInsertPartsA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hAd : AbsSlotA Z.th sd) (hkd : σ.kheap sd.1 ≠ none)
    (hsd1 : ∀ c < n, sd ≠ (m.idleThreadOf c, tcbCnodeIndex 1))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirqB : ∀ i, capA st s (cslotAddrA ss) = .IrqHandler i → nc = .IrqHandler i)
    (hirqN : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler i)
    (hirqA : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc) (hsci : NoIdleCapV m n anc)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      CapInsPartsA st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s s2 a σ σ2 m n
        (cslotAddrA ss) (cslotAddrA sd) nc anc := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have J1 := J
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := J1.j5.2.1 _ hsS
  have xd : cslotAddrA sd ∈ OS := J1.j5.2.1 _ hdS
  have cd0 : capA st s (cslotAddrA sd) = .Null := hdn
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  obtain ⟨_, -, hcr⟩ := J1.j.1.st.getAbsA hAs
  have hov : NoOvA (capA st s (cslotAddrA ss)) := noOvA_of_wf hcr.1
  have hsr := srA_shape hsh hov hcr.1 hsn hz
  have hd := derivA_of _ _ hsr hbd
  have hno : CapObjOkA Z nc := (J1.j.capObj hsS).of_shapeA hsh hcv
  have hoffN : NodeOffA (L.ksb s) nc := (NodeOffA.of_ctOff (E1.sys.sysl.ct _ xs)).of_shapeA hsh
  have hzb : isZbA (capA st s (cslotAddrA ss)) = false := by
    generalize capA st s (cslotAddrA ss) = c at hz
    cases c <;> first | rfl | exact absurd rfl (hz _ _ _)
  have hss : sraA (capA st s (cslotAddrA ss)) nc = true := by
    have h1 := J1.j5.1.1.self _ ((hTr.lk.members _).2 ⟨xs, hsn⟩) hzb
    unfold srMA at h1
    rw [sraA_congr rfl hsh1]; exact h1
  have hbeq : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) =
      isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA ss)) (capA st s (cslotAddrA ss)) nc
        (revFA nc (capA st s (cslotAddrA ss))) := by
    unfold insBA
    rw [J1.j.1.cdt.orig ss hAs]
    exact sbp_eqA _ _ _ hsh hsr hss hk hwf
  exact JStage3A.capInsertPartsTA (J := J) ss sd hCs hAd hkd hsd1 hsn hdn hdc hwf hanc hw hn hD hrd hal hk hut hdo hsci hno hoffN
    (hub_ofA E1 hAs xs hd) (hsib_ofA J1.j.1.cdt hAs hd) hbeq
    (fun hst σ' => J5A.insGenA (σ' := σ') (m := m) (m' := m) hO J1.j5 hTr xs xd hsS hdS hsn cd0 hdc hw hsh1 hbd1 hirqB
      hirqN hirqA hut hzb hst) symL sysl j7


set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a `cap_insert` of a derived cap into slot `i ≠ 2` of a TCB that is no idle thread's VTable
slot** (`hsd1`): `capInsertTcbSlotA` without `i ≠ 1`, also exporting the spec slot frame and the written caps (A64-P4
CP0b). -/
theorem JStage3A.capInsertTcbSlotGA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    {t0 : U64} (ht0 : Z.th t0 = some .tcb) {i : Nat} (hi : i < tcbSlotsA) (hi2 : i ≠ 2)
    (hsd : sd = (specPtr t0, tcbCnodeIndex i)) (hsd1 : ∀ c < n, sd ≠ (m.idleThreadOf c, tcbCnodeIndex 1))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hfh3 : i = 3 → NullOrEp H nc) (hvf : i = 3 ∨ i = 4 → VfhC nc) (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirqB : ∀ i, capA st s (cslotAddrA ss) = .IrqHandler i → nc = .IrqHandler i)
    (hirqN : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler i)
    (hirqA : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc) (hsci : NoIdleCapV m n anc)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      SpecSlotA σ σ2 ∧ WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
      (∀ y ∈ OS, y ≠ cslotAddrA ss → y ≠ cslotAddrA sd → capA st s2 y = capA st s y) ∧
      capA st s2 (cslotAddrA sd) = nc ∧ FullA (capA st s2 (cslotAddrA ss)) (capA st s (cslotAddrA ss)) := by
  have hAd : AbsSlotA Z.th sd := by subst hsd; exact ⟨t0, rfl, Or.inr ⟨ht0, i, hi, rfl⟩⟩
  have hkd : σ.kheap sd.1 ≠ none := by
    obtain ⟨x', hk', -⟩ := J.j.1.st.tcb t0 ht0
    rw [hsd]; simp [hk']
  obtain ⟨s2, σ2, hs2, hm, hbk, scF, P⟩ := JStage3A.capInsertPartsA (J := J) ss sd hCs hAd hkd hsd1 hsn hdn hdc hwf hanc
    hw hn hD hrd hal hk hsh hsh1 hbd1 hbd hirqB hirqN hirqA hz hut hdo hcv hsci symL sysl j7
  obtain ⟨w, F, HS, W, hms, hcdtS, horig, origLive, nullOrig, hsc, jx, sinv, j5', hvt, ek, ed, hfull⟩ := P
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hP := J.j.1.place
  have E1 := J.toJEntA
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  -- the destination slot is no TCB's slot 2 or 3
  have hneT : ∀ u, Z.th u = some .tcb → ∀ j : Nat, j < tcbSlotsA → j ≠ i →
      cslotAddrA (specPtr u, tcbCnodeIndex j) ≠ cslotAddrA sd := fun u hu j hj hji e => by
    have hA : AbsSlotA Z.th (specPtr u, tcbCnodeIndex j) := ⟨u, rfl, Or.inr ⟨hu, j, hj, rfl⟩⟩
    have e2 := cslotAddrA_inj hP hA hAd e
    rw [hsd] at e2
    have e3 : tcbCnodeIndex j = tcbCnodeIndex i := congrArg Prod.snd e2
    exact hji ((tcbIdx_eq (by unfold tcbSlotsA at hj; omega) (by unfold tcbSlotsA at hi; omega)).1 e3)
  have eaB : ∀ t, cslotAddrA (specPtr t, tcbCnodeIndex 2) = sbWordA t := fun t => by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 2 (by omega)]
    exact Endp.bufSlot_eqA t
  have eaF : ∀ t, cslotAddrA (specPtr t, tcbCnodeIndex 3) = slotIdx t layout.tcb.SLOT_FAULT_HANDLER := fun t => by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 3 (by omega)]
    exact (slotIdx_fhA t).symm
  -- the buffer slots, the tables
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    J.j5.2.1 _ ⟨t, Or.inr ⟨(J.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, capA st s2 (sbWordA t) = capA st s (sbWordA t) := fun t ht =>
    ek _ (sbS t ht) (cnSlot_ne_sbA hP hCs.1 hCs.2 ((J.j.1.thT t).2 ht))
      (by rw [← eaB t]; exact hneT t ((J.j.1.thT t).2 ht) 2 (by unfold tcbSlotsA; omega) (fun e => hi2 e.symm))
  have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s (ibWordA t) :=
    fun t ht => fld t (by rw [J.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover : BufCover st Z.T Bf s2 σ2 := BufCover.mapA J.bufCover J.bufNative J.j.1.st jx.1.st
    (fun t ht => (J.j.1.thT t).2 ht) HS ib (fun t ht => by rw [sbK t ht]; exact .refl _)
  have bufNative : BufNativeA Z.T (L.mem s2) := BufNativeA.mapA J.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
    rw [sbK t ht] at h
    have hb := J.bufNative t ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      VsKeep st (L.ksb s) Pt s s2 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w (fun b hb => J.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } m OS s2 σ2 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
    exact UnmPtSpecA.derivA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))), S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J.unmPt
  have bufOff : BufOffA st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } OS s2 Bf :=
    ⟨J.bufOff.os, fun b hb => by rw [w.1]; exact J.bufOff.vs b hb,
      fun b hb q hq => J.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J.bufOff.vcw,
      fun bp hbp => (J.bufOff.pin bp hbp).keepC rfl rfl fun t ht _ => sbK t ht⟩
  have hfh : ∀ t ∈ Z.T, NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := fun t ht => by
    by_cases h3 : i = 3 ∧ t = t0
    · have e : slotIdx t layout.tcb.SLOT_FAULT_HANDLER = cslotAddrA sd := by
        rw [← eaF t, hsd, h3.1, h3.2]
      rw [e, ed]
      exact hfh3 h3.1
    · have ne : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ cslotAddrA sd := fun e => by
        rw [← eaF t] at e
        have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 3) :=
          ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 3, by unfold tcbSlotsA; omega, rfl⟩⟩
        have e2 := cslotAddrA_inj hP hA hAd e
        rw [hsd] at e2
        have e1 : specPtr t = specPtr t0 := congrArg Prod.fst e2
        have e3 : tcbCnodeIndex 3 = tcbCnodeIndex i := congrArg Prod.snd e2
        have : (3 : Nat) = i :=
          (tcbIdx_eq (by omega) (by unfold tcbSlotsA at hi; omega)).1 e3
        exact h3 ⟨this.symm, specPtr_inj e1⟩
      rw [ek _ (J.j5.2.1 _ (isSlot_fhA ((J.j.1.thT t).2 ht)))
        (cnSlot_ne_fhA J.j.1.place hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) ne]
      exact J.fhOK t ht
  have vfh2 : VfhA st Z.T s2 := fun t ht => by
    have eaT : cslotAddrA (specPtr t, tcbCnodeIndex 4) = slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER := by
      unfold cslotAddrA
      rw [ofBl_tcbIdx 4 (by omega)]
      exact (slotIdx_tmoA t).symm
    refine ⟨?_, ?_⟩
    · by_cases h3 : i = 3 ∧ t = t0
      · have e : slotIdx t layout.tcb.SLOT_FAULT_HANDLER = cslotAddrA sd := by
          rw [← eaF t, hsd, h3.1, h3.2]
        rw [e, ed]
        exact hvf (Or.inl h3.1)
      · have ne : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ cslotAddrA sd := fun e => by
          rw [← eaF t] at e
          have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 3) :=
            ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 3, by unfold tcbSlotsA; omega, rfl⟩⟩
          have e2 := cslotAddrA_inj hP hA hAd e
          rw [hsd] at e2
          have e1 : specPtr t = specPtr t0 := congrArg Prod.fst e2
          have e3 : tcbCnodeIndex 3 = tcbCnodeIndex i := congrArg Prod.snd e2
          have : (3 : Nat) = i :=
            (tcbIdx_eq (by omega) (by unfold tcbSlotsA at hi; omega)).1 e3
          exact h3 ⟨this.symm, specPtr_inj e1⟩
        rw [ek _ (J.j5.2.1 _ (isSlot_fhA ((J.j.1.thT t).2 ht)))
          (cnSlot_ne_fhA J.j.1.place hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) ne]
        exact (J.vfh t ht).1
    · by_cases h4 : i = 4 ∧ t = t0
      · have e : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = cslotAddrA sd := by
          rw [← eaT, hsd, h4.1, h4.2]
        rw [e, ed]
        exact hvf (Or.inr h4.1)
      · have ne : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ≠ cslotAddrA sd := fun e => by
          rw [← eaT] at e
          have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 4) :=
            ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 4, by unfold tcbSlotsA; omega, rfl⟩⟩
          have e2 := cslotAddrA_inj hP hA hAd e
          rw [hsd] at e2
          have e1 : specPtr t = specPtr t0 := congrArg Prod.fst e2
          have e3 : tcbCnodeIndex 4 = tcbCnodeIndex i := congrArg Prod.snd e2
          have : (4 : Nat) = i :=
            (tcbIdx_eq (by omega) (by unfold tcbSlotsA at hi; omega)).1 e3
          exact h4 ⟨this.symm, specPtr_inj e1⟩
        rw [ek _ (J.j5.2.1 _ (isSlot_tmoA ((J.j.1.thT t).2 ht)))
          (cnSlot_ne_tmoA J.j.1.place hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) ne]
        exact (J.vfh t ht).2
  refine ⟨s2, σ2, hs2, hm, hbk, scF, J.of_capDerivFhA (hsub := J.j5.2.1) (hnul := J.j5.2.2) (fhOK' := hfh) (vfh' := vfh2) (hvt := hvt)
    (symL := symL s2 hs2) w F HS W hms hoff hfal hcdtS horig origLive nullOrig hsc (sysl s2 hs2) jx sinv bufCover
    bufNative unmPt bufOff j5' (j7 s2 σ2 hs2 hm), HS, w, ek, ed, hfull⟩

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a `cap_insert` of a derived cap into slot `i ∉ {1, 2}` of a TCB** (the CSpace root, the fault
handler, the timeout handler): the buffer and idle-slot relations are kept and the fault-handler slots stay `Null` or
endpoint (`hfh3`), so `of_capDerivFhA` finishes (module docstring). -/
theorem JStage3A.capInsertTcbSlotA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    {t0 : U64} (ht0 : Z.th t0 = some .tcb) {i : Nat} (hi : i < tcbSlotsA) (hi1 : i ≠ 1) (hi2 : i ≠ 2)
    (hsd : sd = (specPtr t0, tcbCnodeIndex i))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hfh3 : i = 3 → NullOrEp H nc) (hvf : i = 3 ∨ i = 4 → VfhC nc) (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirqB : ∀ i, capA st s (cslotAddrA ss) = .IrqHandler i → nc = .IrqHandler i)
    (hirqN : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler i)
    (hirqA : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc) (hsci : NoIdleCapV m n anc)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m := by
  have hsd1 : ∀ c < n, sd ≠ (m.idleThreadOf c, tcbCnodeIndex 1) := fun c hc e =>
    hi1 ((tcbIdx_eq (by unfold tcbSlotsA at hi; omega) (by omega)).1 (by rw [hsd] at e; exact congrArg Prod.snd e))
  obtain ⟨s2, σ2, h1, h2, h3, h4, h5, -⟩ := JStage3A.capInsertTcbSlotGA (J := J) ss sd hCs ht0 hi hi2 hsd hsd1 hsn hdn
    hdc hfh3 hvf hwf hanc hw hn hD hrd hal hk hsh hsh1 hbd1 hbd hirqB hirqN hirqA hz hut hdo hcv hsci symL sysl j7
  exact ⟨s2, σ2, h1, h2, h3, h4, h5⟩

end

end

end Fl4ProofsA64.P3
