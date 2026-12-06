/-
P3 (aarch64, A64-P3 Stage 7, vsx-P): **the producer side of `VsScopeA.asidMakePool`**: the closed Send / NBSend / Call body of
`ARMASIDControlMakePool` (label 58).

* `decMakePool_invA`: the inverse of the label-58 success decode (`decodePoolRunA` is its forward direction): every
  constructor fact of the arm that the decode determines (both extra caps and two message words present, the parent is a
  4 KiB untyped without children, the first free pool index `i`, the destination slot found and empty).
* `ensure_no_children_npA`, `lookup_slot_for_cnode_op_npA`, `asidControl_npA`: the decode is never preempted.
* `JSyscallA.asidMakePool_runA`: from the site `Q` and the decode run, **every other constructor field is derived**: the
  parent and destination spec slots and their CNodes (`hAp hAd hCp hCd`, `ExtraOKA` and `lookup_slot_for_cnode_op_refinesA`),
  `hdc` (the destination CNode cap is the root or a slot of a CNode of the record), `hdr` (`CapValidA`: a CNode cap has
  radix `≥ 1`, and the destination length is the radix of that CNode), `hfree`/`hbase` (`decode_loop0_specA`, `shl9_val`)
  and `hpin` (the spec's label-58 decode has this outcome: `makePool_decOkA`, `NoChildrenRelA` from `noChildren_of_adjA`).
  No constructor field is added.
* `JSyscallA.asidMakePoolBodyA`: the body.

Named premises: [J] `JSyscallA`, `hFault`, `hErr`, `HEnv` (`HPreEnvA`); [P] `hCs` (every core of `Z.Cs` is below `numNodes`; the
record has only the converse `coresAll`), `hn` (`s2_ipa_bits`); [S] one core (`h1`, `hnN`). Inside `hSel`: the label and
that the invoked cap is the ASID control cap. New module.
-/
import Fl4ProofsA64.P3.Stage3VsBodyA
import Fl4ProofsA64.P3.Stage3ScopeArmsA
import Fl4ProofsA64.P3.AsidCtrlTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## No preemption -/

theorem ensure_no_children_npA (s : S) (x : U64) : NPvA (cdt.ensure_no_children st s x) := by
  unfold cdt.ensure_no_children
  exact NPvA.bind fun _ _ => NPvA.bind fun _ _ => NPvA.ite (fun _ => NPvA.okOk _) fun _ =>
    NPvA.bind fun _ _ => NPvA.ite (fun _ => NPvA.sys _) fun _ => NPvA.okOk _

theorem ensure_empty_slot_npA (s : S) (x : U64) : NPvA (cdt.ensure_empty_slot st s x) := by
  unfold cdt.ensure_empty_slot
  exact NPvA.bind fun _ _ => NPvA.bind fun _ _ => NPvA.ite (fun _ => NPvA.okOk _) fun _ => NPvA.sys _

theorem lookup_slot_for_cnode_op_npA (s : S) (b : Bool) (root : capability.Cap) (cptr depth : U64) :
    NPvA (cspace.lookup_slot_for_cnode_op st s b root cptr depth) := by
  unfold cspace.lookup_slot_for_cnode_op
  refine NPvA.bind fun bb _ => ?_
  refine NPvA.ite (fun _ => ?_) (fun _ => NPvA.sys _)
  refine NPvA.ite (fun _ => NPvA.sys _) (fun _ => ?_)
  refine NPvA.ite (fun _ => NPvA.sys _) (fun _ => ?_)
  refine NPvA.bind fun r _ => ?_
  cases r with
  | Ok r1 => exact NPvA.ite (fun _ => NPvA.sys _) (fun _ => NPvA.okOk _)
  | Err lf => exact NPvA.sys _

theorem decodeCtl_programA (ar : machine.Arch A) (s : S) (a : A) {lbl len slot buf : U64}
    {block call cd fi : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl block call cd fi buf extra =
      vspace.decode st ar s a lbl len slot .AsidControl call buf extra := by
  simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]

/-- **`vspace.decode` of the ASID control cap is never preempted.** -/
theorem asidControl_npA (ar : machine.Arch A) (s : S) (a : A) (lbl len slot : U64) (call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    NP3A (vspace.decode st ar s a lbl len slot .AsidControl call buf ex) := by
  unfold vspace.decode
  refine NP3A.bind fun ct _ => ?_
  dsimp only
  refine NP3A.ite (fun _ => NP3A.errBind (NPvA.illegal _) _) fun _ => ?_
  refine NP3A.bind fun o _ => NP3A.bind fun o1 _ => ?_
  cases o with
  | none => exact NP3A.errBind (NPvA.truncated _) _
  | some x =>
    cases o1 with
    | none => exact NP3A.errBind (NPvA.truncated _) _
    | some y =>
      refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.truncated _) _
      refine NP3A.bind fun _ _ => NP3A.bind fun _ _ => NP3A.bind fun ut _ => NP3A.bind fun _ _ =>
        NP3A.bind fun _ _ => NP3A.bind fun _ _ => ?_
      refine NP3A.ite (fun _ => NP3A.sys _ _) fun _ => ?_
      refine NP3A.bind fun _ _ => ?_
      cases ut <;> try exact NP3A.errBind (NPvA.invCap _ _) _
      refine NP3A.ite (fun _ => NP3A.errBind (NPvA.invCap _ _) _) fun _ => ?_
      refine NP3A.ite (fun _ => ?_) fun _ => NP3A.errBind (NPvA.invCap _ _) _
      refine NP3A.tryA (ensure_no_children_npA s x) fun r hr => ?_
      cases r with
      | Err e =>
        rw [branch_errA, bind_ok]
        dsimp only
        rw [residual_errA, bind_ok]
        exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
      | Ok v =>
        rw [branch_okA, bind_ok]
        dsimp only
        refine NP3A.tryA (lookup_slot_for_cnode_op_npA s false _ _ _) fun r hr => ?_
        cases r with
        | Err e =>
          rw [branch_errA, bind_ok]
          dsimp only
          rw [residual_errA, bind_ok]
          exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
        | Ok dst =>
          rw [branch_okA, bind_ok]
          dsimp only
          refine NP3A.tryA (ensure_empty_slot_npA s _) fun r hr => ?_
          cases r with
          | Err e =>
            rw [branch_errA, bind_ok]
            dsimp only
            rw [residual_errA, bind_ok]
            exact NP3A.pass (fun x hx => by cases hx; exact hr e rfl) _
          | Ok w =>
            rw [branch_okA, bind_ok]
            dsimp only
            repeat' np_step

/-! ## The inverse of the success decode -/

set_option maxHeartbeats 4000000 in
/-- **Label 58's success decode, inverted** (module docstring): the facts `decodePoolRunA` takes, from the run. -/
theorem decMakePool_invA {ar : machine.Arch A} (s : S) (a : A) (length buf slot : U64)
    (block call cd fp : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize) {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length slot .AsidControl
      block call cd fp buf ex = ok (core.result.Result.Ok (), s', a')) :
    ∃ (a0 a1 frame fi i base dst : U64), exAtA ex 0 ≠ 0#u64 ∧ exAtA ex 1 ≠ 0#u64 ∧ length ≥ 2#u64 ∧
      msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0 ∧ msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1 ∧
      capA st s (exAtA ex 0) = .Untyped frame 12#u64 fi false ∧
      cdt.ensure_no_children st s (exAtA ex 0) = ok (core.result.Result.Ok ()) ∧
      vspace.decode_loop0 st s 0#u64 = ok i ∧ i.val < 128 ∧ L.mem s (atAF (L.ksb s) i) = 0#u64 ∧
      (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base ∧ base.val = i.val * 512 ∧
      cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 = ok (core.result.Result.Ok dst) ∧
      capA st s dst = .Null := by
  have bad : ∀ {m : Result (core.result.Result Unit error.Exc)} {e : error.SysError}, m = ok (.Err (.Sys e)) →
      (m >>= fun r => ok (r, s, a)) = ok (core.result.Result.Ok (), s', a') → False := fun {m e} hm h => by
    rw [hm] at h
    simp only [bind_ok, bind_tc_ok] at h
    have := okinj h
    simp only [Prod.mk.injEq] at this
    cases this.1
  have errc : ∀ {e : error.Exc} {s3 : S} {a3 : A},
      (ok (core.result.Result.Err e, s3, a3) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (core.result.Result.Ok (), s', a') → False := fun h => by
    have := okinj h
    simp only [Prod.mk.injEq] at this
    cases this.1
  rw [decodeCtl_programA] at hdec
  unfold vspace.decode at hdec
  simp only [cur_thread_ok, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, poolExtra01A.1,
    poolExtra01A.2] at hdec
  by_cases hx0 : exAtA ex 0 = 0#u64
  · rw [if_pos hx0] at hdec; exact (bad rfl hdec).elim
  rw [if_neg hx0] at hdec; dsimp only at hdec
  by_cases hx1 : exAtA ex 1 = 0#u64
  · rw [if_pos hx1] at hdec; exact (bad rfl hdec).elim
  rw [if_neg hx1] at hdec; dsimp only at hdec
  by_cases hlen2 : length ≥ 2#u64
  swap
  · rw [if_neg hlen2] at hdec; exact (bad rfl hdec).elim
  rw [if_pos hlen2] at hdec
  obtain ⟨a0, ha0, hdec⟩ := bind_eq_ok hdec
  obtain ⟨a1, ha1, hdec⟩ := bind_eq_ok hdec
  rw [capA_eq, bind_ok, capA_eq, bind_ok] at hdec
  obtain ⟨i, hiOk, hdec⟩ := bind_eq_ok hdec
  unfold vspace.N_ASID_POOLS at hdec
  have h128 : (1#u64 <<< fl4_abi.consts.bits.NUM_ASID_POOLS : Result U64) = ok 128#u64 := by
    apply eq_of_spec_fd; unfold fl4_abi.consts.bits.NUM_ASID_POOLS; step*
  rw [h128, bind_ok] at hdec
  by_cases hfull : i = 128#u64
  · rw [if_pos hfull] at hdec; exact (errc hdec).elim
  rw [if_neg hfull] at hdec
  obtain ⟨base, hbaseOk, hdec⟩ := bind_eq_ok hdec
  obtain ⟨i', hi', hle, -, hz⟩ := spec_ex_fd (decode_loop0_specA (st := st) s)
  have ei : i' = i := okinj (hi'.symm.trans hiOk)
  subst ei
  have hi : i'.val < 128 := by
    have : i'.val ≠ 128 := fun e => hfull (UScalar.eq_of_val_eq e)
    omega
  obtain ⟨b', hb', hbv⟩ := spec_ex_fd (shl9_val hi)
  have eb : b' = base := okinj (hb'.symm.trans hbaseOk)
  subst eb
  cases hcu : capA st s (exAtA ex 0) <;> rw [hcu] at hdec <;> dsimp only at hdec <;>
    try exact (bad rfl hdec).elim
  rename_i ptr szb fi0 dev
  cases dev
  swap
  · simp only [↓reduceIte] at hdec; exact (bad rfl hdec).elim
  simp only [Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hsz : szb = fl4_abi.consts.bits.ASID_POOL
  swap
  · rw [if_neg hsz] at hdec; exact (bad rfl hdec).elim
  rw [if_pos hsz] at hdec
  have hsz12 : szb = 12#u64 := UScalar.eq_of_val_eq (by rw [hsz]; simp [fl4_abi.consts.bits.ASID_POOL])
  subst hsz12
  obtain ⟨r, hnc, hdec⟩ := bind_eq_ok hdec
  cases r with
  | Err e =>
    rw [branch_errA, bind_ok] at hdec
    dsimp only at hdec
    rw [residual_errA, bind_ok] at hdec
    exact (errc hdec).elim
  | Ok v =>
    cases v
    rw [branch_okA, bind_ok] at hdec
    dsimp only at hdec
    obtain ⟨r1, hlt, hdec⟩ := bind_eq_ok hdec
    cases r1 with
    | Err e =>
      rw [branch_errA, bind_ok] at hdec
      dsimp only at hdec
      rw [residual_errA, bind_ok] at hdec
      exact (errc hdec).elim
    | Ok dst =>
      rw [branch_okA, bind_ok] at hdec
      dsimp only at hdec
      obtain ⟨r2, hr2, hdec⟩ := bind_eq_ok hdec
      cases r2 with
      | Err e =>
        rw [branch_errA, bind_ok] at hdec
        dsimp only at hdec
        rw [residual_errA, bind_ok] at hdec
        exact (errc hdec).elim
      | Ok w =>
        have hcd : capA st s dst = .Null := by
          by_contra hdn
          unfold cdt.ensure_empty_slot at hr2
          rw [capA_eq, bind_ok, cap_is_null_neA hdn] at hr2
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hr2
          cases okinj hr2
        exact ⟨a0, a1, ptr, fi0, i', b', dst, hx0, hx1, hlen2, ha0, ha1, (by first | exact hcu | rfl), hnc, hiOk, hi, hz hi, hbaseOk, hbv,
          hlt, hcd⟩

/-! ## The producer -/

/-- A CNode cap reached by the walk from the root `c0` is valid: the root's validity and the slots' (`SlotsValidA`). -/
theorem cnRefA_valid {th : TypedHeapA} {mem : U64 → U64} {c0 : capability.Cap} {p : U64}
    (hV : ∀ (pp : U64) (idx : List Bool), th pp = some (.cnode idx.length) →
      CapValidA th (capAtA mem (cslotAddrA (specPtr pp, idx))))
    (h0 : CapValidA th c0) (h : CnRefA th mem c0 p) :
    ∃ r gs g, (c0 = .CNode p r gs g ∨ ∃ pp idx, (th pp = some (.cnode idx.length)) ∧
        capAtA mem (cslotAddrA (specPtr pp, idx)) = .CNode p r gs g) ∧ th p = some (.cnode r.val) ∧ r.val ≠ 0 := by
  obtain ⟨r, gs, g, hr⟩ := h
  refine ⟨r, gs, g, ?_, ?_⟩
  · rcases hr with ⟨pp, r', idx, hth, hlen, hc⟩ | hr
    · exact Or.inr ⟨pp, idx, by rw [hlen]; exact hth, hc⟩
    · exact Or.inl hr.symm
  · rcases hr with ⟨pp, r', idx, hth, hlen, hc⟩ | hr
    · have := hV pp idx (by rw [hlen]; exact hth)
      rw [hc] at this
      exact this
    · subst hr; exact h0

set_option maxHeartbeats 8000000 in
/-- **`ARMASIDControlMakePool`** (module docstring). -/
theorem JSyscallA.asidMakePool_runA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
    {Clock : A → Fl4SpecA64.MachineState → Prop} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hfm : A64FrameMasks st s)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
    {sl : CslotPtr} {c : Fl4SpecA64.Cap} {excaps : List (Fl4SpecA64.Cap × CslotPtr)} {buffer : Option ObjRef}
    {argsU : List U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (Q : SiteA st Z OS s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMASIDControlMakePool)
    (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hCs : ∀ k ∈ Z.Cs, k.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (hn : hPl.ipa.val = fl4A64Platform.s2IpaBits) (hcteC : capA st s slot = .AsidControl)
    {block call cd fp : Bool} {s' : S} {a' : A}
    (hdec : syscall.decode_invocation st ar s a info.label (msgLenA info buf) slot (capA st s slot) block call cd fp
      buf extra = ok (core.result.Result.Ok (), s', a')) :
    ∃ Out, DispScope4A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m Clock hPl.ipa info.label
      (msgLenA info buf) slot block call cd fp buf extra Out := by
  rw [hcteC, hlab] at hdec
  obtain ⟨a0, a1, frame, fi, i, base, dst, hx0, hx1, hlen2, ha0, ha1, hcu, hnc, hiOk, hi, hfree, hbaseOk, hbase,
    hlt, hcd⟩ := decMakePool_invA s a _ buf slot block call cd fp extra hdec
  have hP := J.j.1.place
  -- the two extra caps
  have hlen : 2 ≤ excaps.length := by
    by_contra h
    exact hx1 (Q.F.extra.2.2 1 (by omega) (by omega))
  obtain ⟨y0, y1, rest, hexc⟩ : ∃ y0 y1 rest, excaps = y0 :: y1 :: rest := by
    match excaps, hlen with
    | y0 :: y1 :: rest, _ => exact ⟨y0, y1, rest, rfl⟩
  obtain ⟨ps0, hth0, hsp0, haddr0, hrel0⟩ := Q.F.extra.2.1 0 (by simp [hexc])
  obtain ⟨ps1, hth1, hsp1, haddr1, hrel1⟩ := Q.F.extra.2.1 1 (by simp [hexc])
  simp only [hexc, List.getElem_cons_zero, List.getElem_cons_succ] at hth0 hsp0 haddr0 hrel0 hth1 hsp1 haddr1 hrel1
  have hAp : AbsSlotA Z.th y0.2 := ⟨ps0, hsp0, Or.inl hth0⟩
  have hAr : AbsSlotA Z.th y1.2 := ⟨ps1, hsp1, Or.inl hth1⟩
  have hpa : cslotAddrA y0.2 = exAtA extra 0 := haddr0.symm
  have hcp : capA st s (cslotAddrA y0.2) = .Untyped frame 12#u64 fi false := by rw [hpa]; exact hcu
  have he0 : y0.1 = .untypedCap false (specPtr frame) (12#u64 : U64).val fi.val := by
    have h := hrel0.2
    rw [capAtA_eq (st := st), hcu] at h
    exact h.symm
  -- the parent has no children
  have hpO : cslotAddrA y0.2 ∈ OS := J.j5.2.1 _ (hAp.isSlot hP)
  have hncRel := noChildren_of_adjA hP J.sys.ent.os (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn))
    J.j.1.cdt hAp hpO hcp (J.sys.sysl.sys.stz.1.2.1 _ hpO (by rw [hcp]; rfl))
  have hnc' : cdt.ensure_no_children st s (cslotAddrA y0.2) = ok (core.result.Result.Ok ()) := by rw [hpa]; exact hnc
  have hhasC : ¬ ∃ x, σ.cdt x = some y0.2 := by
    intro hh
    unfold NoChildrenRelA at hncRel
    rw [if_pos hh] at hncRel
    cases okinj (hncRel.symm.trans hnc')
  -- the destination
  have hcr1 : CapRelA (capA st s (exAtA extra 1)) y1.1 := by
    have h := hrel1; rwa [capAtA_eq (st := st)] at h
  have hx1O : exAtA extra 1 ∈ OS := Q.hext _ (by
    have : exAtA extra 1 ∈ extra.val := by
      unfold exAtA
      have h : 1 < extra.val.length := by rw [extra.property]; decide
      rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    exact this) hx1
  have hlr := lookup_slot_for_cnode_op_refinesA Z.th s σ J.j.1.st J.j.1.cv false (capA st s (exAtA extra 1)) y1.1 hcr1
    (J.j.1.cv _ (by rw [haddr1]; exact hAr.isSlot hP)) a0 a1
  obtain ⟨rl, hrl, e_l, he_l, hrel_l⟩ := spec_ex_fd hlr
  have erl : rl = .Ok dst := okinj (hrl.symm.trans hlt)
  subst erl
  cases e_l with
  | error _ => exact hrel_l.elim
  | ok dest =>
    obtain ⟨hdstEq, pCn, hpCn1, hpCnTh, hRef⟩ := hrel_l
    subst hdstEq
    have he_l' : (Fl4SpecA64.lookupTargetSlot (Z := Unit) y1.1 (Fl4SpecA64.toBl a0.bv) (Fl4SpecA64.unat a1.bv)).run σ =
        ({(.ok dest, σ)}, False) := he_l
    have hAd : AbsSlotA Z.th dest := ⟨pCn, hpCn1, Or.inl hpCnTh⟩
    have hCp : ∃ pp, y0.2.1 = specPtr pp ∧ Z.th pp = some (.cnode y0.2.2.length) := ⟨ps0, hsp0, hth0⟩
    have hCd : ∃ pd, dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length) := ⟨pCn, hpCn1, hpCnTh⟩
    -- the destination's CNode cap
    obtain ⟨r, gs, g, hwhere, hthr, hr0⟩ := cnRefA_valid
      (fun pp idx h => J.j.1.cv _ (AbsSlotA.isSlot hP ⟨pp, rfl, Or.inl h⟩))
      (J.j.1.cv _ (by rw [haddr1]; exact hAr.isSlot hP)) hRef
    have hdr : dest.2.length ≠ 0 := by
      intro h0
      have h2 := Option.some.inj (hpCnTh.symm.trans hthr)
      have h3 : dest.2.length = r.val := by injection h2
      exact hr0 (h3 ▸ h0)
    have hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q := by
      rcases hwhere with h | ⟨pp, idx, hth, hc⟩
      · exact ⟨exAtA extra 1, hx1O, pCn, r, gs, g, h, hpCn1⟩
      · exact ⟨cslotAddrA (specPtr pp, idx), J.j5.2.1 _ (AbsSlotA.isSlot hP ⟨pp, rfl, Or.inl hth⟩), pCn, r, gs, g,
          hc, hpCn1⟩
    -- the destination is empty
    obtain ⟨ad, hadRel, hgd⟩ := J.j.1.st.slot_capA hpCn1 hpCnTh
    have hee := ensureEmpty_runA dest σ hgd
    have hadn : ad = .nullCap := by
      have h := hadRel.2
      change CapEqA (capA st s _) ad at h
      rw [hcd] at h
      exact h.symm
    simp only [hadn, ↓reduceIte] at hee
    -- the ASID pool index
    have hiFree := asidTable_free_of_loop0A J.j.1.vs hi hfree
    have hbaseSpec := (asid_high_low_of_shl9A hi hbase).2.2
    -- the pin
    have hpin : DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokeASIDControl
        (.makePool (specPtr frame) dest y0.2 (asidOfA base))))) := by
      have hc : c = .archObjectCap .asidControlCap := Q.F.absA hcteC (fun _ _ _ e => by cases e)
      have h2 : 2 ≤ argsU.length := by
        have := Q.F.len
        have : (2#u64 : U64).val ≤ (msgLenA info buf).val := by
          first | exact hlen2 | scalar_tac
        have : (2#u64 : U64).val = 2 := rfl
        omega
      obtain ⟨u0, u1, urest, hargs⟩ : ∃ u0 u1 urest, argsU = u0 :: u1 :: urest := by
        match argsU, h2 with
        | u0 :: u1 :: urest, _ => exact ⟨u0, u1, urest, rfl⟩
      have e0 : u0 = a0 := okinj ((Q.F.args 0#u64 u0 (by rw [hargs]; rfl)).symm.trans ha0)
      have e1 : u1 = a1 := okinj ((Q.F.args 1#u64 u1 (by rw [hargs]; rfl)).symm.trans ha1)
      subst e0 e1
      have hl : fl4LabelOf mi.miLabel = fl4LabelOf fl4_abi.label.ARMASIDControlMakePool.bv := by
        rw [Q.F.lab, hlab]
      refine DecPinA.of_archA Q.F.pin hc hl fun cptr => ?_
      rw [hexc, hargs]
      have e := dec_asidCtrlA call fl4_abi.label.ARMASIDControlMakePool (List.map UScalar.bv (u0 :: u1 :: urest)) cptr
        sl (y0 :: y1 :: rest) σ
      rw [e]
      exact (makePool_decOkA (cte := sl) (arest := urest) (a0 := u0) (a1 := u1) (e0 := y0) (e1 := y1)
        (erest := rest) he0 hhasC he_l' hee hiFree hbaseSpec).1
    refine JSyscallA.asidMakePool_scopeA hA hM hPl hfm J Q hlab hnN h1 hCs hn hcteC y0.2 dest frame fi i base hAp hAd hdc hCp hCd hdr
      block call cd fp hx0 hx1 hlen2 a0 a1 ha0 ha1 hpa hcp hnc' hiOk hi hfree hbaseOk hbase hlt hcd hpin

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
variable (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
  (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
  (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) (rep : Bool) {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
  (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
variable (hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
  (hErr : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (Fl4SpecA64.toBl (L.mem s (regWA (L.curW s) layout.reg.CAP)).bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄)
  (XP : ExitPlatA st ar Z) (HEnv : HPreEnvA st AR ar hPl n Z.Cs m Clock pending s a call)
  (hCnt : Sched.CounterStepA σ)
include hA hM hPl J hCnt hfm hIP hc hFault hErr XP HEnv

set_option maxHeartbeats 1000000

/-- **`ARMASIDControlMakePool` end to end** (module docstring). -/
theorem JSyscallA.asidMakePoolBodyA [PlainStore st]
    (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hCs : ∀ k ∈ Z.Cs, k.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (hn : hPl.ipa.val = fl4A64Platform.s2IpaBits)
    -- this body's case
    (hSel : ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      info.label = fl4_abi.label.ARMASIDControlMakePool ∧ capA st s r1.slot = .AsidControl) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) rep) call)) σ r ⦄ :=
  J.sendBodyRunA (hCnt := hCnt) hA hM hPl hfm hIP rep call hc hFault hErr XP HEnv
    (fun calling blocking donate _ info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q r0 s0 a0 hdec => by
      obtain ⟨hlab, hcap⟩ := hSel info buf r1 e mi sl c excaps buffer argsU einfo ebuf elr eex Q
      refine ⟨fun x hx => ?_, fun hr => ?_⟩
      · have h := hdec
        rw [hcap, decodeCtl_programA, hlab, hx] at h
        exact asidControl_npA (st := st) ar s a _ _ _ _ _ _ x _ h
      · rw [hr] at hdec
        exact J.asidMakePool_runA (Clock := Clock) hA hM hPl hfm Q hlab hnN h1 hCs hn hcap hdec)

end

end

end Fl4ProofsA64.P3
