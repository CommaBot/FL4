/-
P3 (AArch64, merge line, D8 step 5 (iii)): **the CNode Rotate arm, source ≠ destination** — the caller's Restart,
then two `cdt::move_cap`s (pivot → destination, then source → pivot; cnode.rs `decode_rotate`), against l4v's two
`cap_move`s, keeps `JStage3A`.

* `CapMoveSpecA` / `capMove_specA`: what one spec `cap_move` outcome does to the CDT, the original flags, the slot
  caps, the well-formed CNodes and the machine (the spec-side block of `cnodeMoveA`, factored per step), with the
  transfers `horig`, `live`, `noIdle` and `SpecSlotA.domBackA`, composable across two steps.
* `specCap_nnA`: a related slot holding a non-null FL4 cap does not hold the spec null cap.
* `CapsFromA.of_rotA`: the slot caps after both moves, derived both ways from those before.
* `JStage3A.cnodeRotateA`: the arm. One `of_capDerivA` application over the composite: the MDB slot (`J5A.moveA`
  twice, the middle tree from `cap_move_refinesA`), the joint relation rebuilt once (`JAtZAX.of_slotWrites` over
  both write sets), and **no `SysL` / J7 hypothesis at the middle state**: only at the final state (Option A/X).
  Its case hypotheses are the decode's facts about the two new caps and the three CNode slots.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
import Fl4ProofsA64.P3.CnodeRotA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## One spec `cap_move` -/

/-- A slot-only spec step keeps every object present: one after was there before. -/
theorem SpecSlotA.domBackA {σ σ' : Fl4SpecA64.State Unit} (HS : SpecSlotA σ σ') {p : Fl4SpecA64.ObjRef}
    (h : σ'.kheap p ≠ none) : σ.kheap p ≠ none := by
  rcases HS.kh p with e | ⟨r, cs, cs', e1, -⟩ | ⟨x, x', e1, -, -⟩
  · rwa [← e]
  · rw [e1]; simp
  · rw [e1]; simp

/-- **What one spec `cap_move a ss sd` outcome does** (module docstring). -/
structure CapMoveSpecA (σ σ' : Fl4SpecA64.State Unit) (a : Fl4SpecA64.Cap) (ss sd : Fl4SpecA64.CslotPtr) :
    Prop where
  wf : WfKeepA σ σ'
  ms : σ'.machineState = σ.machineState
  kd : σ.kheap sd.1 ≠ none
  cdt : ∀ x y, σ'.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
    σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0)
  origS : σ'.isOriginalCap ss = false
  origD : σ'.isOriginalCap sd = σ.isOriginalCap ss
  origO : ∀ p, p ≠ ss → p ≠ sd → σ'.isOriginalCap p = σ.isOriginalCap p
  cap : ∀ sl c, specCapAtA σ' sl = some c →
    specCapAtA σ sl = some c ∨ (sl = sd ∧ c = a) ∨ (sl = ss ∧ c = .nullCap)

/-- **`CapMoveSpecA` of every `cap_move` outcome** of a slot-only step between distinct slots. -/
theorem capMove_specA {σ σ' : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Cap} {ss sd : Fl4SpecA64.CslotPtr}
    (hm : ((), σ') ∈ (capMove (Z := Unit) a ss sd σ).1) (HS : SpecSlotA σ σ') (hne : ss ≠ sd) :
    CapMoveSpecA σ σ' a ss sd := by
  obtain ⟨σa, σb, h1, h2, ecdt, eorig, ekh, ems⟩ := capMove_outA hm
  obtain ⟨c1, o1, m1⟩ := setCap_keepsA h1
  obtain ⟨c2, o2, m2⟩ := setCap_keepsA h2
  have W1 := setCap_wfA _ _ _ _ h1
  have W2 := setCap_wfA _ _ _ _ h2
  have kd : σ.kheap sd.1 ≠ none := by
    obtain ⟨o, -, hk0, -⟩ := setCap_memA (p := sd.1) (cref := sd.2) h1
    rw [hk0]; simp
  have orig2 : σ'.isOriginalCap =
      Function.update (Function.update σ.isOriginalCap sd (σ.isOriginalCap ss)) ss false := by
    rw [eorig]; unfold moveFinA; simp only [o2, o1]
  have cdtE : ∀ x y, σ'.cdt x = some y → (x = sd ∨ σ.cdt x ≠ none) ∧ (y = sd ∨ ∃ x0, σ.cdt x0 = some y) := by
    intro p q h
    rw [ecdt] at h
    unfold moveFinA at h
    simp only [c2, c1] at h
    by_cases ep : p = ss
    · subst ep
      rw [Function.update_self] at h
      simp at h
    rw [Function.update_of_ne ep] at h
    by_cases ed' : p = sd
    · subst ed'
      rw [Function.update_self] at h
      split at h
      · cases h; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr ⟨ss, h⟩⟩
    rw [Function.update_of_ne ed'] at h
    split at h
    · rename_i h'
      cases h; exact ⟨Or.inr (by rw [h']; simp), Or.inl rfl⟩
    · exact ⟨Or.inr (by rw [h]; simp), Or.inr ⟨p, h⟩⟩
  refine ⟨(W1.trans W2).trans (WfKeepA.of_kheap ekh), by rw [ems, m2, m1], kd, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h sl hsl
    obtain ⟨hp, hq⟩ := cdtE p q h
    rcases hsl with rfl | rfl
    · rcases hp with e | e
      · exact Or.inl (e ▸ kd)
      · obtain ⟨y0, h0⟩ := Option.ne_none_iff_exists'.1 e
        exact Or.inr ⟨_, y0, h0, Or.inl rfl⟩
    · rcases hq with e | ⟨x0, h0⟩
      · exact Or.inl (e ▸ kd)
      · exact Or.inr ⟨x0, _, h0, Or.inr rfl⟩
  · rw [orig2, Function.update_self]
  · rw [orig2, Function.update_of_ne (Ne.symm hne), Function.update_self]
  · intro p e1 e2
    rw [orig2, Function.update_of_ne e1, Function.update_of_ne e2]
  · refine specCapAtA_orA (Q := fun sl c => (sl = sd ∧ c = a) ∨ (sl = ss ∧ c = .nullCap)) HS (fun p o h => ?_)
    rw [ekh] at h
    obtain ⟨ob, kb, cb, wb⟩ := setCap_objsA h2 p o h
    obtain ⟨oa, ka, ca, wa'⟩ := setCap_objsA h1 p ob kb
    refine ⟨oa, ka, fun b c hb => ?_, fun n => (wb n).trans (wa' n)⟩
    rcases cb b c hb with h | h
    · exact Or.inl (Or.inr h)
    · rcases ca b c h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

namespace CapMoveSpecA
variable {σ σ' : Fl4SpecA64.State Unit} {a : Fl4SpecA64.Cap} {ss sd : Fl4SpecA64.CslotPtr}
  (M : CapMoveSpecA σ σ' a ss sd)
include M

theorem orig_true {p : Fl4SpecA64.CslotPtr} (h : σ'.isOriginalCap p = true) :
    p = sd ∧ σ.isOriginalCap ss = true ∨ σ.isOriginalCap p = true := by
  by_cases e1 : p = ss
  · rw [e1, M.origS] at h; cases h
  by_cases e2 : p = sd
  · rw [e2, M.origD] at h; exact Or.inl ⟨e2, h⟩
  · rw [M.origO p e1 e2] at h; exact Or.inr h

theorem horig {p : Fl4SpecA64.CslotPtr} (h : σ'.isOriginalCap p = true) :
    σ.kheap p.1 ≠ none ∨ σ.isOriginalCap p = true := by
  rcases M.orig_true h with ⟨e, -⟩ | e
  · exact Or.inl (e ▸ M.kd)
  · exact Or.inr e

theorem live {P : Fl4SpecA64.CslotPtr → Prop} (h : ∀ sl, σ.isOriginalCap sl = true → P sl) (hd : P sd) :
    ∀ sl, σ'.isOriginalCap sl = true → P sl := fun p hp => by
  rcases M.orig_true hp with ⟨e, -⟩ | e
  · exact e ▸ hd
  · exact h p e

theorem noIdle {m : Fl4SpecA64.McState} {n : Nat} (ha : NoIdleCapV m n a) :
    ∀ sl c, specCapAtA σ' sl = some c → (∃ sl0, specCapAtA σ sl0 = some c) ∨ NoIdleCapV m n c :=
  fun sl c h => by
    rcases M.cap sl c h with h | ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl ⟨sl, h⟩
    · exact Or.inr (e ▸ ha)
    · exact Or.inr (by rw [e]; exact ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩)

end CapMoveSpecA

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The slot caps after Rotate's two moves** (pivot's `np` to the destination, source's `ns` to the pivot). -/
theorem CapsFromA.of_rotA {OS : Set U64} {s s' : S} {src piv dest : U64} (hs : src ∈ OS) (hp : piv ∈ OS)
    (hd : dest ∈ OS) {np ns : capability.Cap} (hDp : Fl4ProofsA64.P3.DerivA np (capA st s piv))
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s src)) (hdn : capA st s dest = .Null)
    (ed : capA st s' dest = np) (ep : capA st s' piv = ns) (es : capA st s' src = .Null)
    (ek : ∀ y ∈ OS, y ≠ src → y ≠ piv → y ≠ dest → capA st s' y = capA st s y)
    (halp : UA np (capA st s piv)) (hals : UA ns (capA st s src))
    (hr : ∀ y ∈ OS, y ≠ src → y ≠ piv → y ≠ dest → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y)
    (hrd : Fl4ProofsA64.P1.W7.R.ST.revA st s' dest = Fl4ProofsA64.P1.W7.R.ST.revA st s piv) (hrp : Fl4ProofsA64.P1.W7.R.ST.revA st s' piv = Fl4ProofsA64.P1.W7.R.ST.revA st s src) :
    CapsFromA st OS s s' := by
  refine ⟨fun u hu => ?_, fun v hv => ?_, fun u hu fu => ?_⟩
  · by_cases e1 : u = src
    · exact Or.inl (e1 ▸ es)
    by_cases e2 : u = piv
    · exact Or.inr ⟨src, hs, by rw [e2, ep]; exact hDs⟩
    by_cases e3 : u = dest
    · exact Or.inr ⟨piv, hp, by rw [e3, ed]; exact hDp⟩
    exact Or.inr ⟨u, hu, by rw [ek u hu e1 e2 e3]; exact .refl _⟩
  · by_cases e1 : v = src
    · exact Or.inr ⟨piv, hp, by rw [ep, e1]; exact hDs⟩
    by_cases e2 : v = piv
    · exact Or.inr ⟨dest, hd, by rw [ed, e2]; exact hDp⟩
    by_cases e3 : v = dest
    · exact Or.inl (e3 ▸ hdn)
    exact Or.inr ⟨v, hv, by rw [ek v hv e1 e2 e3]; exact .refl _⟩
  · by_cases e1 : u = src
    · rw [e1, es] at fu; simp [isFrA] at fu
    by_cases e2 : u = piv
    · right
      rw [e2, ep] at fu
      exact ⟨src, hs, by rw [← hDs.isFr]; exact fu, by rw [e2, ep, hals.base], by rw [e2, ep, hals.top], by rw [e2, hrp]⟩
    by_cases e3 : u = dest
    · right
      rw [e3, ed] at fu
      exact ⟨piv, hp, by rw [← hDp.isFr]; exact fu, by rw [e3, ed, halp.base], by rw [e3, ed, halp.top], by rw [e3, hrd]⟩
    · right
      exact ⟨u, hu, by rw [← ek u hu e1 e2 e3]; exact fu, by rw [ek u hu e1 e2 e3], by rw [ek u hu e1 e2 e3],
        (hr u hu e1 e2 e3).symm⟩

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across the CNode Rotate arm, source ≠ destination** (module docstring). -/
theorem JStage3A.cnodeRotateA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sp sd : Fl4SpecA64.CslotPtr) {ps pp pd : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsp : cslotAddrA ss ≠ cslotAddrA sp) (hsd : cslotAddrA ss ≠ cslotAddrA sd)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hpn : capA st s (cslotAddrA sp) ≠ .Null)
    (hdn : capA st s (cslotAddrA sd) = .Null)
    (hpc : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp)) (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {np : capability.Cap} {ap : Fl4SpecA64.Cap} (hcp : CapRelA np ap) (hwp : CapRt.EncWf np) (hnp : np ≠ .Null)
    (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp))) (halp : UA np (capA st s (cslotAddrA sp)))
    (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
    (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
    (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
    (hop : CapObjOkA Z np) (hokp : CapOkA σ.interruptIrqNode sd ap) (hscp : NoIdleCapV m n ap)
    {ns : capability.Cap} {an : Fl4SpecA64.Cap} (hcs : CapRelA ns an) (hws : CapRt.EncWf ns) (hns : ns ≠ .Null)
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss))) (hals : UA ns (capA st s (cslotAddrA ss)))
    (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
    (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hos : CapObjOkA Z ns) (hoks : CapOkA σ.interruptIrqNode sp an) (hscs : NoIdleCapV m n an)
    (symL : ∀ s1 s3, cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) np (cslotAddrA sp)
      (cslotAddrA sd) = ok s1 → cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) = ok s3 →
      SymL st H Z.Cs s3)
    (sysl : ∀ s1 s3, cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) np (cslotAddrA sp)
      (cslotAddrA sd) = ok s1 → cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) = ok s3 →
      SysL st H Z.Cs OS ia ie s3)
    (j7 : ∀ x s1 s3 σ1 σ3, σ.kheap σ.curThread = some (.tcb x) →
      cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) np (cslotAddrA sp) (cslotAddrA sd) = ok s1 →
      cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) = ok s3 →
      ((), σ1) ∈ (capMove (Z := Unit) ap sp sd (stUpdA σ σ.curThread x .restart)).1 →
      ((), σ3) ∈ (capMove (Z := Unit) an ss sp σ1).1 →
      J7A st (J7R2A st ar nA) { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) }
        H OS s3 σ3 m) :
    ∃ x s1 s3 σ1 σ3, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.move_cap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) np (cslotAddrA sp) (cslotAddrA sd) = ok s1 ∧
      cdt.move_cap st s1 ns (cslotAddrA ss) (cslotAddrA sp) = ok s3 ∧
      ((), σ1) ∈ (capMove (Z := Unit) ap sp sd (stUpdA σ σ.curThread x .restart)).1 ∧
      ((), σ3) ∈ (capMove (Z := Unit) an ss sp σ1).1 ∧
      JStage3A st AR { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } H OS U Ac Pp Tb
        Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAp : AbsSlotA Z.th sp := ⟨pp, hCp.1, Or.inl hCp.2⟩
  have hAd : AbsSlotA Z.th sd := ⟨pd, hCd.1, Or.inl hCd.2⟩
  obtain ⟨x, hk, heq, -, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  generalize hs0 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s0 at heq J1 hOS1 sysl symL j7 ⊢
  generalize hσ0 : stUpdA σ σ.curThread x .restart = σ0 at J1 j7 ⊢
  have hirqN : σ0.interruptIrqNode = σ.interruptIrqNode := by rw [← hσ0]; rfl
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hpS := hAp.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := RS.sub _ hsS
  have xp : cslotAddrA sp ∈ OS := RS.sub _ hpS
  have xd : cslotAddrA sd ∈ OS := RS.sub _ hdS
  have cs0 : capA st s0 (cslotAddrA ss) = capA st s (cslotAddrA ss) := hOS1.capA xs
  have cp0 : capA st s0 (cslotAddrA sp) = capA st s (cslotAddrA sp) := hOS1.capA xp
  have cd0 : capA st s0 (cslotAddrA sd) = .Null := (hOS1.capA xd).trans hdn
  rw [← cs0] at hsn hDs hals hshs hbds hirqs
  rw [← cp0] at hpn hDp halp hshp hbdp hirqp
  have hpd : cslotAddrA sp ≠ cslotAddrA sd := fun e => hpn (e ▸ cd0)
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s0 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s0 y = .Null := J1.j5.2.2
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  have F0 := hTr.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hTr.lk.members y).1 hy).1
  have hpG : cslotAddrA sp ∈ Z.G.chains.flatten := (hTr.lk.members _).2 ⟨xp, hpn⟩
  -- the first move: the pivot's new cap to the destination
  have mv1 := WP.spec_and (WP.spec_and (WP.spec_and
    (cap_move_refinesA s0 σ0 Z.G J1.j.1.st J1.j.1.cdt hP hO hTr J1.j5.2.1 hnul hAp hAd hpn cd0 hdc hcp hwp hnp halp)
    (moveCap_osA hO xp xd (fun h => inOS _ (F0.pvm _ hpG h)) (fun h => inOS _ (F0.nxm _ hpG h))))
    (moveCap_revT hO hTr xp xd hpd hpn hwp))
    (J5A.moveA (σ' := σ0) (m := m) (m' := m) hO J1.j5 hTr xp xd hpd hpS hdS hpn cd0 hdc hwp hnp halp hshp hbdp
      hirqp (fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))))
  obtain ⟨s1, hs1, ⟨⟨⟨σ1, hm1, hst1, hcdt1, hT1, HS1, hcs1⟩, -⟩, hrk1, hrd1⟩, w1, ed1, es1, ek1, J51⟩ := spec_existsA mv1
  -- between the moves: no `SysL` / J7, only the relation, the tree and the MDB slot
  have ks1 : L.ksb s1 = L.ksb s0 := w1.1
  have cs1 : capA st s1 (cslotAddrA ss) = capA st s0 (cslotAddrA ss) := ek1 _ xs hsp hsd
  have hsn1 : capA st s1 (cslotAddrA ss) ≠ .Null := by rw [cs1]; exact hsn
  have hnul1 : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null := fun y hy hn => by
    rw [ek1 y hy (fun e => hn (e ▸ hpS)) (fun e => hn (e ▸ hdS))]; exact hnul y hy hn
  have hst1' : ∀ s', WritesIn st s1 s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s1) i) = L.mem s1 (irqStAddrA (L.ksb s1) i) :=
    fun s' w i hi => by rw [ks1]; exact w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))
  -- the second move: the source's new cap to the pivot
  have mv2 := WP.spec_and (WP.spec_and
    (cap_move_refinesA s1 σ1 _ hst1 hcdt1 hP hO hT1 J1.j5.2.1 hnul1 hAs hAp hsn1 es1 hpc hcs hws hns
      (by rw [cs1]; exact hals))
    (moveCap_revT hO hT1 xs xp hsp hsn1 hws))
    (J5A.moveA (σ' := σ1) (m := m) (m' := m) hO J51 hT1 xs xp hsp hsS hpS hsn1 es1 hpc hws hns
      (by rw [cs1]; exact hals) (by rw [cs1]; exact hshs) (by rw [cs1]; exact hbds) (by rw [cs1]; exact hirqs) hst1')
  obtain ⟨s3, hs3, ⟨⟨σ3, hm2, hst3, hcdt3, -, HS2, hcs2⟩, hrk2, hrd2⟩, w2, ed2, es2, ek2, -⟩ := spec_existsA mv2
  have j5' : J5A st { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } H OS s3 σ3 m := by
    obtain ⟨s3', hs3', -, -, -, -, J5'⟩ := spec_existsA
      (J5A.moveA (σ' := σ3) (m := m) (m' := m) hO J51 hT1 xs xp hsp hsS hpS hsn1 es1 hpc hws hns
        (by rw [cs1]; exact hals) (by rw [cs1]; exact hshs) (by rw [cs1]; exact hbds) (by rw [cs1]; exact hirqs)
        hst1')
    rw [hs3] at hs3'; have e := okinj hs3'; subst e; exact J5'
  have w : WritesIn st s0 s3 (W7.CapW H.tcbs {b | InOS OS b} ∅) := w1.trans1 w2
  have HS : SpecSlotA σ0 σ3 := HS1.trans HS2
  have tcRot : TabClosedA Z.th (L.mem s0) (L.mem s3) :=
    TabClosedA.trans
            (TabClosedA.of_mv (ss := cslotAddrA sp) (sd := cslotAddrA sd) (nc := np)
              (by rw [capAtA_eq (st := st)]; exact es1) (by rw [capAtA_eq (st := st)]; exact ed1) hpS
              (fun y hy e1 e2 => by
                rw [capAtA_eq (st := st), capAtA_eq (st := st)]; exact ek1 y (J1.j5.2.1 y hy) e1 e2)
              (by rw [capAtA_eq (st := st)]
                  exact RootMvA.of_der (fun r hk => hDp.root_of hk) (fun r hk => hDp.pt_of hk)))
            (TabClosedA.of_mv (ss := cslotAddrA ss) (sd := cslotAddrA sp) (nc := ns)
              (by rw [capAtA_eq (st := st)]; exact es2) (by rw [capAtA_eq (st := st)]; exact ed2) hsS
              (fun y hy e1 e2 => by
                rw [capAtA_eq (st := st), capAtA_eq (st := st)]; exact ek2 y (J1.j5.2.1 y hy) e1 e2)
              (by rw [capAtA_eq (st := st), cs1]
                  exact RootMvA.of_der (fun r hk => hDs.root_of hk) (fun r hk => hDs.pt_of hk)))
  have jx : JAtZAX (L := L) AR { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } s3 a σ3 m := by
    refine J1.j.of_slotWrites w (fun b hb' hb => hoff b hb hb') hfal _ HS hst3 hcdt3 (fun y hy => ?_)
      ⟨fun y hy ptr asid va mp h => by
        rcases hcs2 y hy with e | e | e <;> rw [e] at h
        · cases h
        · rcases hcs1 y hy with e' | e' | e' <;> rw [e'] at h
          · cases h
          · exact Or.inl ⟨y, hy, h⟩
          · exact (PtSrcA.of_deriv hpS hDp ptr asid va mp h).imp (fun ⟨y0, a0, b0⟩ => ⟨y0, a0, b0.trans h⟩) id
        · exact (PtSrcA.of_deriv hsS hDs ptr asid va mp h).imp (fun ⟨y0, a0, b0⟩ => ⟨y0, a0, b0.trans h⟩) id,
        tcRot.root, tcRot.pts.toE⟩
    rcases hcs2 y hy with e | e | e <;> rw [e]
    · exact CapObjOkA.null Z
    · rcases hcs1 y hy with e' | e' | e' <;> rw [e']
      · exact CapObjOkA.null Z
      · exact J1.j.capObj hy
      · exact hop
    · exact hos
  -- the caps after both moves
  have cd3 : capA st s3 (cslotAddrA sd) = np := by rw [ek2 _ xd (Ne.symm hsd) (Ne.symm hpd)]; exact ed1
  have ek : ∀ y ∈ OS, y ≠ cslotAddrA ss → y ≠ cslotAddrA sp → y ≠ cslotAddrA sd → capA st s3 y = capA st s0 y :=
    fun y hy e1 e2 e3 => by rw [ek2 y hy e1 e2, ek1 y hy e2 e3]
  have F : CapsFromA st OS s0 s3 := CapsFromA.of_rotA xs xp xd hDp hDs cd0 cd3 ed2 es2 ek halp hals
    (fun y hy e1 e2 e3 => by rw [hrk2 y hy e1 e2, hrk1 y hy e2 e3])
    (by rw [hrk2 _ xd (Ne.symm hsd) (Ne.symm hpd)]; exact hrd1)
    (by rw [hrd2, hrk1 _ xs hsp hsd])
  -- the spec side, per step
  have hne1 : sp ≠ sd := fun e => hpd (by rw [e])
  have hne2 : ss ≠ sp := fun e => hsp (by rw [e])
  have M1 := capMove_specA hm1 HS1 hne1
  have M2 := capMove_specA hm2 HS2 hne2
  have W : WfKeepA σ0 σ3 := M1.wf.trans M2.wf
  have hms : σ3.machineState = σ0.machineState := M2.ms.trans M1.ms
  have hcdtS : ∀ x y, σ3.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ0.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ0.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0) := fun p q h sl hsl => by
    rcases M2.cdt p q h sl hsl with k | ⟨x0, y0, h0, hs0⟩
    · exact Or.inl (HS1.domBackA k)
    · exact M1.cdt x0 y0 h0 sl hs0
  have horig : ∀ p, σ3.isOriginalCap p = true → σ0.kheap p.1 ≠ none ∨ σ0.isOriginalCap p = true := fun p h => by
    rcases M2.horig h with k | k
    · exact Or.inl (HS1.domBackA k)
    · exact M1.horig k
  have origLive : ∀ sl, σ3.isOriginalCap sl = true → AbsSlotA Z.th sl :=
    M2.live (M1.live J1.origLive hAd) hAp
  have hsc : ∀ sl c, specCapAtA σ3 sl = some c → (∃ sl0, specCapAtA σ0 sl0 = some c) ∨ NoIdleCapV m n c :=
    fun sl c h => by
      rcases M2.noIdle hscs sl c h with ⟨sl1, h1⟩ | h1
      · exact M1.noIdle hscp sl1 c h1
      · exact Or.inr h1
  have nullOrig : ∀ sl, specCapAtA σ3 sl = some .nullCap → σ3.isOriginalCap sl = false := fun sl h => by
    by_cases e1 : sl = ss
    · rw [e1]; exact M2.origS
    by_cases e2 : sl = sp
    · exfalso
      rw [e2] at h
      exact specCap_nnA jx.1.st hAp (fun h' => hns ((show capAtA (L.mem s3) (cslotAddrA sp) = ns from ed2).symm.trans h')) h
    by_cases e3 : sl = sd
    · exfalso
      rw [e3] at h
      exact specCap_nnA jx.1.st hAd (fun h' => hnp ((show capAtA (L.mem s3) (cslotAddrA sd) = np from cd3).symm.trans h')) h
    rw [M2.origO sl e1 e2, M1.origO sl e2 e3]
    rcases M2.cap sl _ h with h2 | ⟨e, -⟩ | ⟨e, -⟩
    · rcases M1.cap sl _ h2 with h1 | ⟨e, -⟩ | ⟨e, -⟩
      · exact J1.nullOrig sl h1
      · exact absurd e e3
      · exact absurd e e2
    · exact absurd e e2
    · exact absurd e e1
  -- the buffer slots, the tables
  have wA : WritesIn st s0 s3 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, capA st s3 (sbWordA t) = capA st s0 (sbWordA t) := fun t ht =>
    ek _ (sbS t ht) (cnSlot_ne_sbA hP hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_sbA hP hCp.1 hCp.2 ((J1.j.1.thT t).2 ht)) (cnSlot_ne_sbA hP hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have ib : ∀ t ∈ Z.T, L.mem s3 (ibWordA t) = L.mem s0 (ibWordA t) :=
    fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover : BufCover st Z.T Bf s3 σ3 := BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
    (fun t ht => (J1.j.1.thT t).2 ht) HS ib (fun t ht => by rw [sbK t ht]; exact .refl _)
  have bufNative : BufNativeA Z.T (L.mem s3) := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
    rw [sbK t ht] at h
    have hb := J1.bufNative t ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s0) Pt →
      VsKeep st (L.ksb s0) Pt s0 s3 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } m OS s3 σ3 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
    exact UnmPtSpecA.derivA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd), S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J1.unmPt
  have bufOff : BufOffA st { Z with G := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd) } OS s3 Bf :=
    ⟨J1.bufOff.os, fun b hb => by rw [w.1]; exact J1.bufOff.vs b hb,
      fun b hb q hq => J1.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepC rfl rfl fun t ht _ => sbK t ht⟩
  have sinv1 : SInvXA σ1 m n := J1.sinv.capMove (by rw [hirqN]; exact hokp) hm1
  have sinv : SInvXA σ3 m n := sinv1.capMove (by rw [HS1.irqN, hirqN]; exact hoks) hm2
  have hm0 : ((), σ1) ∈ (capMove (Z := Unit) ap sp sd (stUpdA σ σ.curThread x .restart)).1 := by
    rw [hσ0]; exact hm1
  have hm' := j7 x s1 s3 σ1 σ3 hk hs1 hs3 hm0 hm2
  refine ⟨x, s1, s3, σ1, σ3, hk, heq, hs1, hs3, hm0, hm2, ?_⟩
  have hfh : ∀ t ∈ Z.T, capA st s3 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s0 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_fhA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_fhA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_fhA J1.j.1.place hCp.1 hCp.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_fhA J1.j.1.place hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have htmo : ∀ t ∈ Z.T, capA st s3 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s0 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_tmoA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_tmoA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_tmoA J1.j.1.place hCp.1 hCp.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_tmoA J1.j.1.place hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have hvt : IdleSlotNewA σ0 σ3 m n := IdleSlotNewA.of_cnodeA J1.sidle fun sl c h => by
    have kS : sl = ss ∨ sl = sp ∨ sl = sd → ∃ r cs, σ0.kheap sl.1 = some (.cnode r cs) := by
      rintro (e | e | e)
      · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
        exact ⟨_, cs, by rw [e, hCs.1]; exact hk1⟩
      · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode pp _ hCp.2
        exact ⟨_, cs, by rw [e, hCp.1]; exact hk1⟩
      · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode pd _ hCd.2
        exact ⟨_, cs, by rw [e, hCd.1]; exact hk1⟩
    rcases M2.cap sl c h with h2 | ⟨e, -⟩ | ⟨e, -⟩
    · rcases M1.cap sl c h2 with h1 | ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl h1
      · exact Or.inr (kS (Or.inr (Or.inr e)))
      · exact Or.inr (kS (Or.inr (Or.inl e)))
    · exact Or.inr (kS (Or.inr (Or.inl e)))
    · exact Or.inr (kS (Or.inl e))
  refine ⟨?_, by rw [hσ0]; exact Sched.BodyKeepA.ofSlot HS hms⟩
  exact J1.of_capDerivA (hsub := J1.j5.2.1) (hnul := J1.j5.2.2) (hfh := hfh) (htmo := htmo) (hvt := hvt)
    (symL := symL s1 s3 hs1 hs3) (G' := rotGA Z.G (cslotAddrA ss) (cslotAddrA sp) (cslotAddrA sd)) w F HS W hms hoff hfal
    hcdtS horig origLive nullOrig hsc (sysl s1 s3 hs1 hs3) jx sinv bufCover bufNative unmPt bufOff j5' hm'

end

end

end Fl4ProofsA64.P3
