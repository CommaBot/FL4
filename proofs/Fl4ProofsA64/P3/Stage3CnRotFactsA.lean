/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **CNode Rotate's arm inputs from the run and the record** (both the
three-slot form and the swap).

* `decCnodeRotate_invA`: what a successful `decode_invocation` of CNode Rotate ran.
* `JSyscallA.updCap_factsA`: the facts of a rotated cap, `update_cap_data true` of a slot's cap.
* `JSyscallA.cnodeRotate_runA`: the scope member from `JSyscallA`, the site and the successful decode.

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3CnArmFactsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **What a successful CNode Rotate decode ran** (module docstring). -/
theorem decCnodeRotate_invA {s s' : S} {a a' : A} {lbl length slot buf p r gs g : U64} {block call donate : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hlb : lbl = fl4_abi.label.CNodeRotate)
    (h : syscall.decode_invocation st ar s a lbl length slot (.CNode p r gs g) block call donate false buf extra =
      ok (core.result.Result.Ok (), s', a')) :
    ¬ length < 8#u64 ∧ ∃ (index depth dest x0 x1 pdata sdata src pivot : U64) (ns np : capability.Cap),
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index ∧
      msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth ∧
      cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok dest) ∧
      Aeneas.Std.Array.index_usize extra 0#usize = ok x0 ∧ x0 ≠ 0#u64 ∧
      Aeneas.Std.Array.index_usize extra 1#usize = ok x1 ∧ x1 ≠ 0#u64 ∧
      msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata ∧
      msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata ∧
      cnode.rotate_slots st s buf extra dest = ok (.Ok (src, pivot)) ∧
      objects.update_cap_data true sdata (capA st s src) = ok ns ∧
      objects.update_cap_data true pdata (capA st s pivot) = ok np ∧
      ns ≠ .Null ∧ np ≠ .Null := by
  have h21 := lblA_revoke; have h28 := lblA_rotate; have h24 := lblA_copy; have h27 := lblA_mutate
  have h22 : fl4_abi.label.CNodeDelete.val = 22 := by simp [fl4_abi.label.CNodeDelete]
  have h23 : fl4_abi.label.CNodeCancelBadgedSends.val = 23 := by simp [fl4_abi.label.CNodeCancelBadgedSends]
  have hv : lbl.val = 28 := by rw [hlb]; exact h28
  have hlo : ¬ lbl < fl4_abi.label.CNodeRevoke := by scalar_tac
  have hhi : ¬ lbl > fl4_abi.label.CNodeRotate := by scalar_tac
  have g1 : lbl ≥ fl4_abi.label.CNodeCopy := by scalar_tac
  have g2 : ¬ lbl ≤ fl4_abi.label.CNodeMutate := by scalar_tac
  have n1 : ¬ lbl = fl4_abi.label.CNodeRevoke := by rw [u64_eq_iffA]; omega
  have n2 : ¬ lbl = fl4_abi.label.CNodeDelete := by rw [u64_eq_iffA]; omega
  have n3 : ¬ lbl = fl4_abi.label.CNodeCancelBadgedSends := by rw [u64_eq_iffA]; omega
  rw [decodeCnode_programA, if_neg Bool.false_ne_true] at h
  unfold cnode.decode at h
  rw [if_neg hlo, if_neg hhi] at h
  by_cases hl2 : length < 2#u64
  · rw [if_pos hl2] at h
    simp only [error.truncated, bind_ok, bind_tc_ok] at h
    exact (errTripleA h).elim
  rw [if_neg hl2, cur_thread_ok, bind_ok] at h
  obtain ⟨index, hi, h⟩ := bind_eq_ok h
  obtain ⟨depth, hd, h⟩ := bind_eq_ok h
  obtain ⟨rr, hres, h⟩ := bind_eq_ok h
  rcases rr with dest | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at h
    exact (errTripleA h).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  rw [if_pos g1, if_neg g2, if_neg n1, if_neg n2, if_neg n3, if_pos hlb] at h
  obtain ⟨⟨r1, s1⟩, hrt, h⟩ := bind_eq_ok h
  have e1 : r1 = .Ok () := by
    simp only [uncurry_apply_pair] at h
    have := okinj h
    simp only [Prod.mk.injEq] at this
    exact this.1
  subst e1
  clear h
  unfold cnode.decode_rotate at hrt
  by_cases hl8 : length < 8#u64
  · rw [if_pos hl8] at hrt
    simp only [error.truncated, bind_ok, bind_tc_ok] at hrt
    exact (errPairA hrt).elim
  rw [if_neg hl8] at hrt
  obtain ⟨x0, hx0, hrt⟩ := bind_eq_ok hrt
  obtain ⟨b, hb, hrt⟩ := bind_eq_ok hrt
  cases b
  swap
  · rw [if_pos rfl] at hrt
    simp only [error.truncated, bind_ok, bind_tc_ok] at hrt
    exact (errPairA hrt).elim
  have h0 : x0 ≠ 0#u64 := by
    intro e
    unfold obj.Slot.is_null at hb
    have := okinj hb
    simp [e] at this
  rw [if_neg Bool.false_ne_true] at hrt
  obtain ⟨x1, hx1, hrt⟩ := bind_eq_ok hrt
  obtain ⟨b1, hb1, hrt⟩ := bind_eq_ok hrt
  cases b1
  swap
  · rw [if_pos rfl] at hrt
    simp only [error.truncated, bind_ok, bind_tc_ok] at hrt
    exact (errPairA hrt).elim
  have h1 : x1 ≠ 0#u64 := by
    intro e
    unfold obj.Slot.is_null at hb1
    have := okinj hb1
    simp [e] at this
  rw [if_neg Bool.false_ne_true, cur_thread_ok, bind_ok] at hrt
  obtain ⟨pdata, h2, hrt⟩ := bind_eq_ok hrt
  obtain ⟨sdata, h5, hrt⟩ := bind_eq_ok hrt
  obtain ⟨rs, hrot, hrt⟩ := bind_eq_ok hrt
  rcases rs with ⟨src, pivot⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok] at hrt
    exact (errPairA hrt).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at hrt
  obtain ⟨c0, hc0, hrt⟩ := bind_eq_ok hrt
  have ec0 : c0 = capA st s src := okinj (hc0.symm.trans (capA_eq (st := st) s src))
  subst ec0
  obtain ⟨ns, hns, hrt⟩ := bind_eq_ok hrt
  obtain ⟨c1, hc1, hrt⟩ := bind_eq_ok hrt
  have ec1 : c1 = capA st s pivot := okinj (hc1.symm.trans (capA_eq (st := st) s pivot))
  subst ec1
  obtain ⟨np, hnp, hrt⟩ := bind_eq_ok hrt
  obtain ⟨b2, hb2, hrt⟩ := bind_eq_ok hrt
  cases b2
  swap
  · rw [if_pos rfl] at hrt
    simp only [error.illegal, bind_ok, bind_tc_ok] at hrt
    exact (errPairA hrt).elim
  rw [if_neg Bool.false_ne_true] at hrt
  obtain ⟨b3, hb3, hrt⟩ := bind_eq_ok hrt
  cases b3
  swap
  · rw [if_pos rfl] at hrt
    simp only [error.illegal, bind_ok, bind_tc_ok] at hrt
    exact (errPairA hrt).elim
  have nn : ∀ c : capability.Cap, capability.Cap.is_null c = ok false → c ≠ .Null := by
    intro c hc e
    rw [e] at hc
    simp only [capability.Cap.is_null] at hc
    have := okinj hc
    cases this
  exact ⟨hl8, index, depth, dest, x0, x1, pdata, sdata, src, pivot, ns, np, hi, hd, hres, hx0, h0, hx1, h1, h2, h5,
    hrot, hns, hnp, nn _ hb2, nn _ hb3⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Rj : Set U64 → JSlotA S} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- The spec cap of a typed CNode slot. -/
theorem JSyscallA.slotSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {ss : Fl4SpecA64.CslotPtr} {ps : U64} (hps1 : ss.1 = specPtr ps) (hps : Z.th ps = some (.cnode ss.2.length)) :
    ∃ srcA, CapRelA (capA st s (cslotAddrA ss)) srcA ∧ specCapAtA σ ss = some srcA := by
  have hR := J.j.1.st
  obtain ⟨cs, hk, hwfc, hsl⟩ := hR.cnode ps _ hps
  obtain ⟨srcA, hcsA, -⟩ := hsl ss.2 rfl
  refine ⟨srcA, ?_, ?_⟩
  · obtain ⟨a0, h, hg⟩ := hR.slot_capA hps1 hps
    have hg' : Fl4SpecA64.getCap (Z := Unit) ss σ = ({(srcA, σ)}, False) := by
      have : ss = (specPtr ps, ss.2) := by rw [← hps1]
      rw [this]; exact getCap_cnodeA hk hwfc hcsA
    have e := congrArg Prod.fst (hg.symm.trans hg')
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, and_true] at e
    rw [capAtA_eq (st := st), e] at h
    exact h
  · unfold specCapAtA
    rw [hps1, hk]
    simp [hwfc, hcsA]

set_option maxHeartbeats 2000000 in
/-- **A rotated cap**: `update_cap_data true` of a typed slot's cap, non-null. -/
theorem JSyscallA.updCap_factsA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {ss : Fl4SpecA64.CslotPtr} {ps : U64} (hps1 : ss.1 = specPtr ps) (hps : Z.th ps = some (.cnode ss.2.length))
    (hsO : cslotAddrA ss ∈ OS) {data : U64} {nc : capability.Cap}
    (hu : objects.update_cap_data true data (capA st s (cslotAddrA ss)) = ok nc) (hn : nc ≠ .Null) :
    CapRt.EncWf nc ∧ DerivA nc (capA st s (cslotAddrA ss)) ∧ UA nc (capA st s (cslotAddrA ss)) ∧
      Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)) ∧
      badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∧
      (∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i) ∧
      CapObjOkA Z nc ∧ NodeOffA (L.ksb s) nc ∧ ∀ anc, CapRelA nc anc → NoHiPtV anc → NoIdleCapV m n anc := by
  have hP := J.j.1.place
  have hAs : AbsSlotA Z.th ss := ⟨ps, hps1, Or.inl hps⟩
  obtain ⟨srcA, hsca, hspec⟩ := J.slotSpecA hps1 hps
  have hwsrc : CapRt.EncWf (capA st s (cslotAddrA ss)) := by
    rw [← capAtA_eq (st := st)]; exact CapRt.decodeF_encWf _ _
  obtain ⟨c', hc', -, -, hew, hv, -, -⟩ := update_relA true data _ hsca.1 hwsrc
  have ec : c' = nc := okinj (hc'.symm.trans hu)
  subst ec
  have g := updCapData_guardA data (capA st s (cslotAddrA ss))
  rw [hu, WP.spec_ok] at g
  have g' : GuardEqA c' (capA st s (cslotAddrA ss)) := g.resolve_left hn
  obtain ⟨hD, hal, hsh1, hbd, hirq⟩ := updCapData_true_okA hu hn
  have hsh3 : Fl4ProofsA64.P3.shapeA c' = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)) := by
    rcases g' with e | ⟨_, _, _, _, _, _, e1, e2⟩
    · rw [e]
    · rw [e1, e2]; rfl
  have hE := J.toJStage3A.toJEntA
  have hno : CapObjOkA Z c' := by
    have h := hE.j.capObj (hAs.isSlot hP)
    rw [capAtA_eq (st := st)] at h
    exact h.of_shapeA hsh3 (hv Z.th)
  exact ⟨hew, hD, hal, hsh1, hbd, hirq, hno, (NodeOffA.of_ctOff (hE.sys.sysl.ct _ hsO)).of_shapeA hsh3,
    noIdle_of_shapeA J.sidle hsca hspec hsh1⟩

/-- A cap off the IRQ-node slots may be written into a slot of a CNode that is none. -/
theorem JSyscallA.capOk_relA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st Rj) s a σ m)
    {sd : Fl4SpecA64.CslotPtr} {pd : U64} (hpd1 : sd.1 = specPtr pd) (hpdn : ¬ IrqNodeA (L.ksb s) pd)
    {nc : capability.Cap} (hoff : NodeOffA (L.ksb s) nc) :
    ∀ ac, CapRelA nc ac → CapOkA σ.interruptIrqNode sd ac := by
  intro ac hac
  have hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc) :=
    Or.inl (by rw [hpd1, fl4Ptr_specPtr]; exact hpdn)
  have h00 := capOk_insA J.toJStage3A.toJEntA.j.1.irq hdo hoff
  cases nc with
  | PageTable p0 m0 asid va =>
    cases m0
    · rw [← CapEqA.eq_abs hac.2 (fun _ _ _ h => by cases h)]; exact h00
    · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hac.2
      refine ⟨fun irq hirq0 hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
      have hi0 := h00.1 irq hirq0 hsl
      simp [IrqCapA, absCapA] at hi0
  | _ => rw [← CapEqA.eq_abs hac.2 (fun _ _ _ h => by cases h)]; exact h00

set_option maxHeartbeats 8000000 in
/-- **CNode Rotate's scope member from the run and the record** (module docstring). -/
theorem JSyscallA.cnodeRotate_runA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {mi : Fl4SpecA64.MessageInfo} {sl : Fl4SpecA64.CslotPtr} {c : Fl4SpecA64.Cap}
    {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {buffer : Option Fl4SpecA64.ObjRef} {argsU : List U64}
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    {p r gs g : U64} (hslc : capA st s slot = .CNode p r gs g) (hlb : info.label = fl4_abi.label.CNodeRotate)
    {bB bC bD : Bool} {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) bB bC bD false
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot bB bC bD false buf extra Out := by
  rw [hslc] at hdec
  obtain ⟨hl8, index, depth, dest, x0, x1, pdata, sdata, src, pivot, ns, np, hi, hd0, hres, hx0, h0, hx1, h1, h2, h5,
    hrot, hus, hup, hns, hnp⟩ := decCnodeRotate_invA hlb hdec
  have F := Q.F
  have hR := J.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have hP := J.j.1.place
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA Q.hext Q.hOS Q.cov J.actW J.running J.cur
  have hwin := RS.pl.choose_spec.choose_spec.choose_spec.choose_spec.win
  -- the destination
  have hc : CapRelA (.CNode p r gs g) c := hslc ▸ F.cap
  have hcv : CapValidA Z.th (.CNode p r gs g) := by
    have h := hV _ (F.pin.habs.isSlot hP)
    rw [capAtA_eq (st := st), ← F.pin.hslot, hslc] at h
    exact h
  have hresA := hres
  unfold cspace.lookup_target_slot at hresA
  obtain ⟨r1, hr1, f1, -, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV false _ c hc hcv index depth)
  have er1 : r1 = .Ok dest := okinj (hr1.symm.trans hresA)
  subst er1
  cases f1 with
  | error _ => exact hrel1.elim
  | ok sd =>
  obtain ⟨hd1, pd, hpd1, hpd, hCn⟩ := hrel1
  have hAd : AbsSlotA Z.th sd := ⟨pd, hpd1, Or.inl hpd⟩
  have hpdn : ¬ IrqNodeA (L.ksb s) pd := noIrq_of_cnRefA hP hV hcv hCn
  have edest : dest = cslotAddrA sd := hd1
  subst edest
  -- the two extra caps
  have ex0 : x0 = exAtA extra 0 := okinj (hx0.symm.trans (exAtA_idx0 extra))
  have ex1 : x1 = exAtA extra 1 := okinj (hx1.symm.trans (index_exAtA extra 1#usize (by simp)))
  have hlen2 : 1 < excaps.length := by
    by_contra h
    exact h1 (ex1.trans (F.extra.2.2 1 (by omega) (by omega)))
  obtain ⟨y0, y1, erest, hexc⟩ : ∃ y0 y1 erest, excaps = y0 :: y1 :: erest := by
    match excaps, hlen2 with
    | y0 :: y1 :: erest, _ => exact ⟨y0, y1, erest, rfl⟩
  have exk : ∀ (j : Nat) (x : U64), x = exAtA extra j → ∀ (hj : j < excaps.length),
      CapRelA (capA st s x) excaps[j].1 ∧ CapValidA Z.th (capA st s x) := by
    intro j x ex hj
    obtain ⟨ps, hth, hsp, hxa, hrel⟩ := F.extra.2.1 j hj
    rw [← ex, capAtA_eq (st := st)] at hrel
    exact ⟨hrel, hV x (by rw [ex, hxa]; exact AbsSlotA.isSlot hP ⟨ps, hsp, Or.inl hth⟩)⟩
  have k0 := exk 0 x0 ex0 (by omega)
  have k1 := exk 1 x1 ex1 hlen2
  simp only [hexc, List.getElem_cons_zero, List.getElem_cons_succ] at k0 k1
  -- the source and pivot slots
  have arg : ∀ i : U64, ∃ v, msg.syscall_arg st s (L.curW s) buf i = ok v := fun i =>
    let ⟨v, hv, _⟩ := spec_existsA (P0.msg.syscall_arg.p0 st s (L.curW s) buf i L.total)
    ⟨v, hv⟩
  obtain ⟨a3, h3⟩ := arg 3#u64
  obtain ⟨a4, h4⟩ := arg 4#u64
  obtain ⟨a6, h6⟩ := arg 6#u64
  obtain ⟨a7, h7⟩ := arg 7#u64
  obtain ⟨res, hres', hrel⟩ := spec_existsA (rotate_slots_relA (st := st) s σ hR hV hP buf extra x0 x1 hx0 hx1
    y0.1 y1.1 k0.1 k0.2 k1.1 k1.2 a3 a4 a6 a7 h3 h4 h6 h7 sd pd hpd1 hpd (rotFinA pdata.bv sdata.bv sd))
  have er : res = .Ok (src, pivot) := okinj (hres'.symm.trans hrot)
  subst er
  obtain ⟨ss, sp, ⟨hs, ps, hps1, hps, hcr1⟩, ⟨hp', pp, hpl1, hpl, hcr2⟩, hne1, hne2, hdd, hsn, hpn, -⟩ := hrel
  have esrc : src = cslotAddrA ss := hs
  have epiv : pivot = cslotAddrA sp := hp'
  subst esrc epiv
  rw [capAtA_eq (st := st)] at hsn hpn
  have hAs : AbsSlotA Z.th ss := ⟨ps, hps1, Or.inl hps⟩
  have hAp : AbsSlotA Z.th sp := ⟨pp, hpl1, Or.inl hpl⟩
  have hsO : cslotAddrA ss ∈ OS := J.j5.2.1 _ (hAs.isSlot hP)
  have hpO : cslotAddrA sp ∈ OS := J.j5.2.1 _ (hAp.isSlot hP)
  have hdO : cslotAddrA sd ∈ OS := J.j5.2.1 _ (hAd.isSlot hP)
  have hpsn : ¬ IrqNodeA (L.ksb s) ps := noIrq_of_cnRefA hP hV k1.2 hcr1
  have hppn : ¬ IrqNodeA (L.ksb s) pp := noIrq_of_cnRefA hP hV k0.2 hcr2
  have hsp : cslotAddrA ss ≠ cslotAddrA sp := fun h => hne1 (cslotAddrA_inj hP hAp hAs h.symm)
  obtain ⟨hews, hDs, hals, hshs, hbds, hirqs, hos, hofs, hscs⟩ := J.updCap_factsA hps1 hps hsO hus hns
  obtain ⟨hewp, hDp, halp, hshp, hbdp, hirqp, hop, hofp, hscp⟩ := J.updCap_factsA hpl1 hpl hpO hup hnp
  have hsx := OSOK.canon hO hwin hsO
  have hpx := OSOK.canon hO hwin hpO
  by_cases e : cslotAddrA ss = cslotAddrA sd
  · -- the swap: the source is the destination
    have hrot' := hrot
    have hres'' := hres
    rw [← e] at hrot' hres''
    exact J.cnodeRotateSw_scopeA hA hM hPl hfm Q (lbl := info.label) (bB := bB) (bC := bC) (bD := bD) ss sp
      (hCs := ⟨hps1, hps⟩) (hCp := ⟨hpl1, hpl⟩) (hsp := hsp) (hsn := hsn) (hpn := hpn) (hsx := hsx) (hpx := hpx)
      (hwp := hewp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp)
      (hop := hop) (hws := hews) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds)
      (hirqs := hirqs) (hos := hos) (hslc := hslc) (hlb := hlb) (hl8 := hl8) (hl2 := fun h => hl8 (by scalar_tac))
      (hi := hi) (hd0 := hd0) (hres := hres'') (hx0 := hx0) (h0 := h0) (hx1 := hx1) (h1 := h1) (h2 := h2)
      (h5 := h5) (hrot := hrot') (hus := hus) (hup := hup)
      (hokp := J.capOk_relA hps1 hpsn hofp) (hscp := hscp) (hoks := J.capOk_relA hpl1 hppn hofs) (hscs := hscs)
      (hlab := rfl)
  · have hsd' : ss ≠ sd := fun h => e (by rw [h])
    have hdn : capA st s (cslotAddrA sd) = .Null := by
      rw [← capAtA_eq (st := st)]; exact hdd hsd'
    exact J.cnodeRotate_scopeA hA hM hPl hfm Q (lbl := info.label) (bB := bB) (bC := bC) (bD := bD) ss sp sd
      (hCs := ⟨hps1, hps⟩) (hCp := ⟨hpl1, hpl⟩) (hCd := ⟨hpd1, hpd⟩) (hsp := hsp) (hsd := e) (hsn := hsn)
      (hpn := hpn) (hdn := hdn) (hpc := hpx) (hdc := OSOK.canon hO hwin hdO)
      (hwp := hewp) (hnp := hnp) (hDp := hDp) (halp := halp) (hshp := hshp) (hbdp := hbdp) (hirqp := hirqp)
      (hop := hop) (hws := hews) (hns := hns) (hDs := hDs) (hals := hals) (hshs := hshs) (hbds := hbds)
      (hirqs := hirqs) (hos := hos) (hslc := hslc) (hlb := hlb) (hl8 := hl8) (hl2 := fun h => hl8 (by scalar_tac))
      (hi := hi) (hd0 := hd0) (hres := hres) (hx0 := hx0) (h0 := h0) (hx1 := hx1) (h1 := h1) (h2 := h2)
      (h5 := h5) (hrot := hrot) (hus := hus) (hup := hup)
      (hokp := J.capOk_relA hpd1 hpdn hofp) (hscp := hscp) (hoks := J.capOk_relA hpl1 hppn hofs) (hscs := hscs)
      (hlab := rfl)

end

end

end Fl4ProofsA64.P3
