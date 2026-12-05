/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the CNode scope's pins** (`DecPinA`) at the real decode.

* `cnCopy_pinA`: Copy / Mint / Move / Mutate (`cnodeCopy`, `cnodeMove`). The new cap `anc` is the real decode's
  (`CapRelA nc anc`: for a mapped page-table source it is the source's representation, not `absCapA nc`); the
  scope's provider instantiates the constructor with it.
* `cnRotate_pinA`: Rotate, both the three-slot form and the swap (`cnodeRotate`, `cnodeRotateSw`).

Their hypotheses are the constructors' FL4 decode-site facts and the front end's values (`FrontJA`).

Named premises: [J] `JSyscallA`. New module.
-/
import Fl4ProofsA64.P3.Stage3PinFrontA
import Fl4ProofsA64.P3.CnodeCopyA
import Fl4ProofsA64.P3.CnodeRotA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.CnodeCancelA
import Batteries.Tactic.OpenPrivate
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ### `NoHiPtV` of the pinned caps (entry item 13): a decode never makes a mapped page-table address -/

theorem noHiPtV_maskA (R : CapRights) {c : Cap} (h : NoHiPtV c) : NoHiPtV (maskCap R c) := by
  intro p a v e
  cases c with
  | archObjectCap ac =>
    cases ac <;> simp [maskCap, capRightsUpdate, acapRightsUpdate] at e
    exact h p a v (by simp [e])
  | _ => simp [maskCap, capRightsUpdate] at e

theorem noHiPtV_updateA (b : Bool) (w : Data) {c : Cap} (h : NoHiPtV c) : NoHiPtV (updateCapData b w c) := by
  intro p a v e
  cases c with
  | archObjectCap ac =>
    simp [updateCapData, isEpCap, isNtfnCap, isCnodeCap, isArchCap, archUpdateCapData,
      Cap.theArchCap] at e
    split at e
    · split at e <;> cases e
    · exact h p a v e
  | _ =>
    simp [updateCapData, isEpCap, isNtfnCap, isCnodeCap, isArchCap, badgeUpdate] at e
    all_goals (repeat' split at e) <;> cases e

/-- An `.ok` outcome of a bind passes through an `.ok` outcome of its first part. -/
theorem mem_bindE_ok_invPinA {α β : Type} {m : Fl4SpecA64.SEMonad Unit α} {f : α → Fl4SpecA64.SEMonad Unit β}
    {σ σ' : State Unit} {b : β} (h : (.ok b, σ') ∈ ((m >>= f).run σ).1) :
    ∃ a τ, (.ok a, τ) ∈ (m.run σ).1 ∧ (.ok b, σ') ∈ ((f a).run τ).1 := by
  rw [ExceptT.run_bind] at h
  obtain ⟨⟨r, τ⟩, h1, h2⟩ := mem_bindA.1 h
  cases r with
  | error e => cases (Set.mem_singleton_iff.mp h2)
  | ok a => exact ⟨a, τ, h1, h2⟩

theorem noHiPtV_deriveA {sl : CslotPtr} {c r : Cap} {σ τ : State Unit}
    (hr : (.ok r, τ) ∈ ((deriveCap (Z := Unit) sl c).run σ).1) (h : NoHiPtV c) : NoHiPtV r := by
  intro p a v e
  subst e
  cases c with
  | archObjectCap ac =>
    cases ac with
    | pageTableCap p' t m =>
      cases m with
      | none => cases (Set.mem_singleton_iff.mp hr)
      | some x =>
        have := Set.mem_singleton_iff.mp hr
        simp only [Prod.mk.injEq, Except.ok.injEq] at this
        exact h p a v this.1.symm
    | ext x =>
      cases x with
      | stage2FrameCap _ _ _ _ _ => cases (Set.mem_singleton_iff.mp hr)
      | stage2VSpaceCap _ m => cases m <;> cases (Set.mem_singleton_iff.mp hr)
      | highVSpaceCap _ m => cases m <;> cases (Set.mem_singleton_iff.mp hr)
    | _ => cases (Set.mem_singleton_iff.mp hr)
  | untypedCap _ _ _ _ =>
    obtain ⟨_, _, -, h2⟩ := mem_bindE_ok_invPinA hr
    cases (Set.mem_singleton_iff.mp h2)
  | _ => cases (Set.mem_singleton_iff.mp hr)

/-- A Copy / Mint / Move / Mutate tail's new cap keeps `NoHiPtV`. -/
theorem copyRestA_noHiPtA {slbl : Data} {args : List Data} {ssl dsl : CslotPtr} {σ : State Unit}
    {srcA anc : Cap} {mv : Bool}
    (h : (copyRestA slbl args ssl dsl srcA).run σ = ({(finishResA mv ssl dsl (.ok anc), σ)}, False))
    (hn : anc ≠ .nullCap) (hs : NoHiPtV srcA) : NoHiPtV anc := by
  have e : finishResA mv ssl dsl (.ok anc) =
      .ok ((if mv then CnodeInvocation.moveCall else .insertCall) anc ssl dsl) := by
    simp [finishResA, hn]
  rw [e] at h
  have hm : (Except.ok ((if mv then CnodeInvocation.moveCall else .insertCall) anc ssl dsl), σ) ∈
      ((copyRestA slbl args ssl dsl srcA).run σ).1 := by rw [h]; exact rfl
  unfold copyRestA at hm
  obtain ⟨⟨rights, capData, isMove⟩, τ1, -, h1⟩ := mem_bindE_ok_invPinA hm
  dsimp only at h1
  obtain ⟨src', τ2, h2, h3⟩ := mem_bindE_ok_invPinA h1
  have es : src' = maskCap rights srcA := by
    have := Set.mem_singleton_iff.mp h2
    simp only [Prod.mk.injEq, Except.ok.injEq] at this
    exact this.1
  subst es
  obtain ⟨nc, τ3, h4, h5⟩ := mem_bindE_ok_invPinA h3
  obtain ⟨_, τ4, -, h6⟩ := mem_bindE_ok_invPinA h5
  have enc : anc = nc := by
    have := Set.mem_singleton_iff.mp h6
    simp only [Prod.mk.injEq, Except.ok.injEq] at this
    have g := this.1
    cases mv <;> cases isMove <;> simp at g <;> first | exact g | exact g.1 | exact g.symm
  subst enc
  have hmk := noHiPtV_maskA rights hs
  cases capData with
  | none =>
    cases isMove with
    | true =>
      have := Set.mem_singleton_iff.mp h4
      simp only [Prod.mk.injEq, Except.ok.injEq] at this
      rw [this.1]; exact hmk
    | false => exact noHiPtV_deriveA h4 hmk
  | some w =>
    cases isMove with
    | true =>
      have := Set.mem_singleton_iff.mp h4
      simp only [Prod.mk.injEq, Except.ok.injEq] at this
      rw [this.1]; exact noHiPtV_updateA _ _ hmk
    | false => exact noHiPtV_deriveA h4 (noHiPtV_updateA _ _ hmk)

/-- The spec cap read from a typed CNode slot keeps `NoHiPtV` (`SIdleA.f6`). -/
theorem noHiPtV_slotA {σ : State Unit} {m : McState} {n : Nat} (hi : SIdleA σ m n) {th : TypedHeapA}
    {mem : U64 → U64} (hR : StateRelA th mem σ) {sl : CslotPtr} {p : U64} (h1 : sl.1 = specPtr p)
    (hp : th p = some (.cnode sl.2.length)) {a : Cap} (hg : getCap (Z := Unit) sl σ = ({(a, σ)}, False)) :
    NoHiPtV a := by
  obtain ⟨cs, hk, hwf, hs⟩ := hR.cnode p _ hp
  obtain ⟨a0, ha, -⟩ := hs sl.2 rfl
  have hg' : getCap (Z := Unit) sl σ = ({(a0, σ)}, False) := by
    have : sl = (specPtr p, sl.2) := by rw [← h1]
    rw [this]; exact getCap_cnodeA hk hwf ha
  have e := congrArg Prod.fst (hg.symm.trans hg')
  simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq, and_true] at e
  refine (hi.f6 sl).2.2 a ?_
  unfold specCapAtA
  rw [h1, hk]
  simp [hwf, ha, e]

/-- An outcome of an arch decode is one of its `liftME`. -/
theorem mem_liftME_okPinA {α β : Type} {f : α → β} {m : Fl4SpecA64.SEMonad Unit α} {σ : State Unit} {x : α}
    (h : (.ok x, σ) ∈ (m.run σ).1) : (.ok (f x), σ) ∈ ((Fl4Spec.NonDetE.liftME f m).run σ).1 := by
  unfold Fl4Spec.NonDetE.liftME
  rw [ExceptT.run_bind]
  exact mem_bindA.2 ⟨(.ok x, σ), h, Set.mem_singleton _⟩

/-- The pin from the spec decode at the front end's values. -/
theorem DecPinA.of_frontA {call : Bool} {th : TypedHeapA} {σ : State Unit} {slot : U64} {mi : MessageInfo}
    {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {args : List Data}
    (F : FrontPinA th σ slot mi sl c excaps buffer args) {oper : Fl4Invocation}
    (h : ∀ cptr : CapRef, (fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ =
      ({(.ok oper, σ)}, False)) : DecPinA call th σ slot oper :=
  ⟨_, _, _, _, _, _, F, fun cptr => by rw [h cptr]; exact rfl⟩

/-- The spec's invocation label of a CNode operation's FL4 label. -/
theorem cnLabel_specA {lbl : U64} {g : GenInvocationLabels} {v : Nat} (hv : lbl.val = v)
    (e : labNA v = .spec (.genInvocationLabel g)) :
    genInvocationType (specLabelWord (fl4LabelOf lbl.bv)) = g := by
  rw [fl4LabelOf_bvA, hv, e]
  have e' : invocationType (specLabelWord (.spec (.genInvocationLabel g))) = .genInvocationLabel g :=
    invocationType_fromEnumA _
  unfold genInvocationType
  rw [e']

open private copyRestA_pt_ok from Fl4ProofsA64.P3.CnodeCopyA in
/-- **A successful Copy / Mint / Move / Mutate tail at any representation of the source cap** (`copied_relA` is stated
at `absCapA` of the source). -/
theorem copyRest_okA {slbl : Data} {args : List Data} {ssl dsl : CslotPtr} {σ : State Unit} {src nc : capability.Cap}
    {srcA : Cap} {mv : Bool} (hgt : IsCopyLabelA (genInvocationType slbl)) (h : CapEqA src srcA)
    (hw : CapWfA nc)
    (hR : (copyRestA slbl args ssl dsl (absCapA src)).run σ = ({(finishResA mv ssl dsl (.ok (absCapA nc)), σ)}, False)) :
    ∃ anc, CapRelA nc anc ∧
      (copyRestA slbl args ssl dsl srcA).run σ = ({(finishResA mv ssl dsl (.ok anc), σ)}, False) := by
  have same : srcA = absCapA src → ∃ anc, CapRelA nc anc ∧
      (copyRestA slbl args ssl dsl srcA).run σ = ({(finishResA mv ssl dsl (.ok anc), σ)}, False) := fun e =>
    ⟨_, CapRelA.of_abs hw rfl, e ▸ hR⟩
  cases src with
  | PageTable p m asid va =>
    cases m
    · exact same h.symm
    · obtain ⟨asid', va', rfl, has, hva⟩ := CapEqA.pt_mapped_iff.mp h
      rw [show absCapA (.PageTable p true asid va) =
        Cap.archObjectCap (.pageTableCap (specPtr p) .normalPtT (some (asid', va.bv))) from by
          simp [absCapA, mapDataA, has]] at hR
      obtain ⟨habs, hok⟩ := copyRestA_pt_ok slbl args ssl dsl σ (specPtr p) asid' va.bv va' hgt mv (absCapA nc) hR
      refine ⟨_, ⟨hw, ?_⟩, hok⟩
      cases nc with
      | PageTable p' m' asid'' va'' =>
        cases m'
        · simp [absCapA, mapDataA] at habs
        · simp only [absCapA, mapDataA, ↓reduceIte, Cap.archObjectCap.injEq, ArchCap.pageTableCap.injEq,
            Option.some.injEq, Prod.mk.injEq, true_and] at habs
          exact ⟨habs.1, habs.2.1, by rw [habs.2.2]; exact hva⟩
      | Frame _ _ _ _ _ ept _ _ => cases ept <;> simp [absCapA, absFrameE] at habs
      | _ => simp [absCapA] at habs
  | _ => exact same (CapEqA.eq_abs h (fun _ _ _ e => by cases e)).symm

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **CNode Copy / Mint / Move / Mutate's pin** (module docstring). -/
theorem cnCopy_decodeEqA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
    {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}
    (F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU)
    {lbl index depth x0 si sdp p r gs g : U64} {root nc : capability.Cap} {mv call : Bool} {ss sd : CslotPtr}
    (hlbl : info.label = lbl) (h24 : 24 ≤ lbl.val ∧ lbl.val ≤ 27)
    (hCs : AbsSlotA Z.th ss) (hCd : AbsSlotA Z.th sd)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hn : nc ≠ .Null) (hslc : capA st s slot = .CNode p r gs g)
    (hl4 : ¬ msgLenA info buf < 4#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    (hroot : obj.Slot.cap st x0 s = ok root)
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hcop : cnode.copied_cap st s lbl (msgLenA info buf) buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) =
      ok (.Ok (nc, mv))) :
    ∃ anc, CapRelA nc anc ∧ NoHiPtV anc ∧ ∀ cptr : CapRef,
      (fl4DecodeInvocation (Z := Unit) call false mi.miLabel (argsU.map UScalar.bv) cptr sl c excaps buffer).run σ =
        ({(.ok (.invokeCNode (if mv then .moveCall anc ss sd else .insertCall anc ss sd)), σ)}, False) := by
  have hR := J.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have hP := J.j.1.place
  -- the argument words
  have h4 : 4 ≤ argsU.length := by
    have := F.len
    have : ¬ (msgLenA info buf).val < (4#u64 : U64).val := fun h => hl4 (by scalar_tac)
    have : (4#u64 : U64).val = 4 := rfl
    omega
  obtain ⟨y0, y1, y2, y3, rest, rfl⟩ : ∃ y0 y1 y2 y3 rest, argsU = y0 :: y1 :: y2 :: y3 :: rest := by
    match argsU, h4 with
    | y0 :: y1 :: y2 :: y3 :: rest, _ => exact ⟨y0, y1, y2, y3, rest, rfl⟩
  have e0 : y0 = index := okinj ((F.args 0#u64 y0 rfl).symm.trans hi)
  have e1 : y1 = depth := okinj ((F.args 1#u64 y1 rfl).symm.trans hd0)
  have e2 : y2 = si := okinj ((F.args 2#u64 y2 rfl).symm.trans h2)
  have e3 : y3 = sdp := okinj ((F.args 3#u64 y3 rfl).symm.trans h3)
  subst e0 e1 e2 e3
  -- the first extra cap
  have ex0 : x0 = exAtA extra 0 := okinj (hx0.symm.trans (exAtA_idx0 extra))
  obtain ⟨ac0, exSl, erest, hexc, hac0⟩ : ∃ ac0 exSl erest, excaps = (ac0, exSl) :: erest ∧ CapRelA root ac0 := by
    cases hcs : excaps with
    | nil =>
      exact absurd (ex0.trans (F.extra.2.2 0 (by simp [hcs]) (by omega))) h0
    | cons y rest' =>
      obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [hcs])
      refine ⟨y.1, y.2, rest', rfl, ?_⟩
      simp only [hcs, List.getElem_cons_zero] at hrel
      rw [← ex0, capAtA_eq (st := st)] at hrel
      rwa [show root = capA st s x0 from okinj (hroot.symm.trans (capA_eq (st := st) s x0))]
  have hx0v : CapValidA Z.th root := by
    have hne : excaps ≠ [] := by rw [hexc]; simp
    obtain ⟨ps, hth, hsp, hxa, -⟩ := F.extra.2.1 0 (by rw [hexc]; simp)
    rw [show root = capA st s x0 from okinj (hroot.symm.trans (capA_eq (st := st) s x0))]
    exact hV x0 (by
      rw [ex0, hxa]
      exact AbsSlotA.isSlot hP ⟨ps, hsp, Or.inl hth⟩)
  -- the label
  set slbl := specLabelWord (fl4LabelOf mi.miLabel) with hslbl
  have hg : genInvocationType slbl = cnodeLabelOfA lbl := by
    have key : ∀ (v : Nat) (g : GenInvocationLabels), lbl.val = v → labNA v = .spec (.genInvocationLabel g) →
        genInvocationType slbl = g := fun v g hv e => by
      rw [hslbl, F.lab, hlbl]; exact cnLabel_specA hv e
    have : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
    rcases this with h | h | h | h
    · rw [key 24 .cnodeCopy h (by decide)]; simp [cnodeLabelOfA, h]
    · rw [key 25 .cnodeMint h (by decide)]; simp [cnodeLabelOfA, h]
    · rw [key 26 .cnodeMove h (by decide)]; simp [cnodeLabelOfA, h]
    · rw [key 27 .cnodeMutate h (by decide)]; simp [cnodeLabelOfA, h]
  have hgl : IsCopyLabelA (genInvocationType slbl) := by
    rw [hg]; unfold cnodeLabelOfA IsCopyLabelA
    have : lbl.val = 24 ∨ lbl.val = 25 ∨ lbl.val = 26 ∨ lbl.val = 27 := by omega
    rcases this with h | h | h | h <;> simp [h]
  -- the destination
  have hc : CapRelA (.CNode p r gs g) c := hslc ▸ F.cap
  have hcv : CapValidA Z.th (.CNode p r gs g) := by
    have h := hV _ (F.pin.habs.isSlot hP)
    rw [capAtA_eq (st := st), ← F.pin.hslot, hslc] at h
    exact h
  obtain ⟨r1, hr1, f1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV false _ c hc hcv y0 y1)
  unfold cspace.lookup_target_slot at hres
  rw [hr1] at hres
  have er1 : r1 = .Ok (cslotAddrA sd) := okinj hres
  subst er1
  cases f1 with
  | error _ => exact hrel1.elim
  | ok dsl =>
  obtain ⟨hd1, pd, hpd1, hpd, -⟩ := hrel1
  have edsl : dsl = sd := cslotAddrA_inj hP ⟨pd, hpd1, Or.inl hpd⟩ hCd hd1.symm
  subst edsl
  have hlt : (lookupTargetSlot (Z := Unit) c (dataToCptr y0.bv) (dataToNat y1.bv)).run σ = ({(.ok dsl, σ)}, False) := he1
  obtain ⟨ad, hcad, hgd⟩ := hR.slot_capA hpd1 hpd
  replace hcad : CapRelA (capA st s (cslotAddrA dsl)) ad := hcad
  have hadn : ad = .nullCap := by
    have h := hcad.2; rw [hdn] at h; exact h.symm
  have hee := ensureEmpty_runA dsl σ hgd
  rw [if_pos hadn] at hee
  -- the source
  obtain ⟨r2, hr2, f2, he2, hrel2⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV true root ac0 hac0 hx0v y2 y3)
  rw [show cspace.lookup_source_slot st s root y2 y3 = cspace.lookup_slot_for_cnode_op st s true root y2 y3 from rfl,
    hr2] at hsrc
  have er2 : r2 = .Ok (cslotAddrA ss) := okinj hsrc
  subst er2
  cases f2 with
  | error _ => exact hrel2.elim
  | ok ssl =>
  obtain ⟨hs1, ps, hps1, hps, -⟩ := hrel2
  have essl : ssl = ss := cslotAddrA_inj hP ⟨ps, hps1, Or.inl hps⟩ hCs hs1.symm
  subst essl
  have hls : (lookupSourceSlot (Z := Unit) ac0 (dataToCptr y2.bv) (dataToNat y3.bv)).run σ =
      ({(.ok ssl, σ)}, False) := he2
  have hsO : cslotAddrA ssl ∈ OS := J.j5.2.1 _ (hCs.isSlot hP)
  obtain ⟨srcA, hsca, hgs⟩ := hR.slot_capA hps1 hps
  replace hsca : CapRelA (capA st s (cslotAddrA ssl)) srcA := hsca
  have hsan : srcA ≠ .nullCap := hsca.ne_null hsn
  have hnc0 : isUtA (capA st s (cslotAddrA ssl)) = true → NoChildrenRelA (st := st) s σ (cslotAddrA ssl) ssl := by
    intro hu
    obtain ⟨q, b, i, ee, hcu⟩ := isUtA_ut hu
    exact noChildren_of_adjA hP J.sys.ent.os (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn))
      J.j.1.cdt hCs hsO hcu (J.sys.sysl.sys.stz.1.2.1 _ hsO hu)
  -- the new cap
  have hlen' : (msgLenA info buf).val = rest.length + 4 := by simpa using F.len
  have hargs' : ∀ (i : U64) v, rest[i.val - 4]? = some v → 4 ≤ i.val →
      msg.syscall_arg st s (L.curW s) buf i = ok v := by
    intro i v hv hi4
    apply F.args i v
    have : i.val = (i.val - 4) + 4 := by omega
    rw [this]; simpa using hv
  obtain ⟨r3, hr3, R, hR3, hrel3⟩ := copied_relA s σ lbl slbl hg h24 (msgLenA info buf) buf (L.curW s)
    (cur_thread_ok s) rest hlen' hargs' ssl dsl _ hsca.1 (CapRt.decodeF_encWf _ _) hnc0
  have er3 : r3 = .Ok (nc, mv) := okinj (hr3.symm.trans hcop)
  subst er3
  obtain ⟨hReq, hwf, -⟩ := hrel3
  rw [hReq] at hR3
  obtain ⟨anc, hanc, hrest⟩ := copyRest_okA hgl hsca.2 hwf hR3
  have hnn : anc ≠ .nullCap := hanc.ne_null hn
  have hnh : NoHiPtV anc :=
    copyRestA_noHiPtA hrest hnn (noHiPtV_slotA J.sidle hR hps1 hps hgs)
  refine ⟨anc, hanc, hnh, fun cptr => ?_⟩
  have hdec : (decodeCnodeInvocation (Z := Unit) slbl ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) c
      (excaps.map Prod.fst)).run σ = ({(.ok (if mv then .moveCall anc ssl dsl else .insertCall anc ssl dsl), σ)}, False) := by
    simp only [List.map_cons]
    rw [decode_lookupA slbl c (excaps.map Prod.fst) hgl.facts.1, run_bind_okA hlt, hexc]
    simp only [List.map_cons]
    rw [copyTail_bodyA _ hgl, run_bind_okA hee, run_bind_okA hls, run_bind_okA (run_liftEA hgs)]
    simp only [hsan, Fl4Spec.NonDetE.whenE, ↓reduceIte, ndE_pure_bindA]
    rw [hrest]
    cases mv <;> simp [finishResA, hnn]
  have ec : c = .cnodeCap (specPtr p) r.val (bitsOfA g.val gs.val) := by
    have h : absCapA (.CNode p r gs g) = c := hc.2
    exact h.symm
  have e : fl4DecodeInvocation (Z := Unit) call false mi.miLabel ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) cptr
      sl c excaps buffer = Fl4Spec.NonDetE.liftME Fl4Invocation.invokeCNode
        (decodeCnodeInvocation slbl ((y0 :: y1 :: y2 :: y3 :: rest).map UScalar.bv) c (excaps.map Prod.fst)) := by
    rw [ec]; rfl
  rw [e]
  exact run_liftME_okA hdec

/-- **CNode Copy / Mint / Move / Mutate's pin**: `cnCopy_decodeEqA` as membership. -/
theorem cnCopy_pinA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
    {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}
    (F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU)
    {lbl index depth x0 si sdp p r gs g : U64} {root nc : capability.Cap} {mv call : Bool} {ss sd : CslotPtr}
    (hlbl : info.label = lbl) (h24 : 24 ≤ lbl.val ∧ lbl.val ≤ 27)
    (hCs : AbsSlotA Z.th ss) (hCd : AbsSlotA Z.th sd)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hn : nc ≠ .Null) (hslc : capA st s slot = .CNode p r gs g)
    (hl4 : ¬ msgLenA info buf < 4#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA sd)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok si)
    (h3 : msg.syscall_arg st s (L.curW s) buf 3#u64 = ok sdp)
    (hroot : obj.Slot.cap st x0 s = ok root)
    (hsrc : cspace.lookup_source_slot st s root si sdp = ok (.Ok (cslotAddrA ss)))
    (hcop : cnode.copied_cap st s lbl (msgLenA info buf) buf (cslotAddrA ss) (capA st s (cslotAddrA ss)) =
      ok (.Ok (nc, mv))) :
    ∃ anc, CapRelA nc anc ∧ NoHiPtV anc ∧ DecPinA call Z.th σ slot
      (.invokeCNode (if mv then .moveCall anc ss sd else .insertCall anc ss sd)) := by
  obtain ⟨anc, hanc, hnh, hdec⟩ := cnCopy_decodeEqA J F hlbl h24 hCs hCd hsn hdn hn hslc hl4 hi hd0 hres hx0 h0 h2 h3 hroot hsrc hcop
  exact ⟨anc, hanc, hnh, DecPinA.of_frontA F.pin hdec⟩

open private capEqA_update from Fl4ProofsA64.P3.CnodeRotA in
set_option maxHeartbeats 4000000 in
/-- **CNode Rotate's pin**, three slots or the swap (`dsl = ss`) (module docstring). -/
theorem cnRotate_pinA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
    {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}
    (F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU)
    {index depth x0 x1 pdata sdata p r gs g : U64} {ns np : capability.Cap} {call : Bool} {ss sp dsl : CslotPtr}
    (hlbl : info.label = fl4_abi.label.CNodeRotate)
    (hCs : AbsSlotA Z.th ss) (hCp : AbsSlotA Z.th sp) (hCd : AbsSlotA Z.th dsl)
    (hCdn : ∃ pd, dsl.1 = specPtr pd ∧ Z.th pd = some (.cnode dsl.2.length))
    (hns : ns ≠ .Null) (hnp : np ≠ .Null) (hslc : capA st s slot = .CNode p r gs g)
    (hl8 : ¬ msgLenA info buf < 8#u64)
    (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok index)
    (hd0 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok depth)
    (hres : cspace.lookup_target_slot st s (.CNode p r gs g) index depth = ok (.Ok (cslotAddrA dsl)))
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (h0 : x0 ≠ 0#u64)
    (hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1) (h1 : x1 ≠ 0#u64)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok pdata)
    (h5 : msg.syscall_arg st s (L.curW s) buf 5#u64 = ok sdata)
    (hrot : cnode.rotate_slots st s buf extra (cslotAddrA dsl) = ok (.Ok (cslotAddrA ss, cslotAddrA sp)))
    (hus : objects.update_cap_data true sdata (capA st s (cslotAddrA ss)) = ok ns)
    (hup : objects.update_cap_data true pdata (capA st s (cslotAddrA sp)) = ok np) :
    ∃ an ap, CapRelA ns an ∧ CapRelA np ap ∧ NoHiPtV an ∧ NoHiPtV ap ∧
      DecPinA call Z.th σ slot (.invokeCNode (.rotateCall an ap ss sp dsl)) := by
  have hR := J.j.1.st
  have hV : SlotsValidA Z.th (L.mem s) := J.j.1.cv
  have hP := J.j.1.place
  have h8 : 8 ≤ argsU.length := by
    have := F.len
    have : ¬ (msgLenA info buf).val < (8#u64 : U64).val := fun h => hl8 (by scalar_tac)
    have : (8#u64 : U64).val = 8 := rfl
    omega
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rest, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 rest, argsU = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest := by
    match argsU, h8 with
    | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rest, rfl⟩
  have e0 : a0 = index := okinj ((F.args 0#u64 a0 rfl).symm.trans hi)
  have e1 : a1 = depth := okinj ((F.args 1#u64 a1 rfl).symm.trans hd0)
  have e2 : a2 = pdata := okinj ((F.args 2#u64 a2 rfl).symm.trans h2)
  have e5 : a5 = sdata := okinj ((F.args 5#u64 a5 rfl).symm.trans h5)
  subst e0 e1 e2 e5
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
  have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .cnodeRotate := by
    rw [F.lab, hlbl]
    exact cnLabel_specA (v := 28) (by simp [fl4_abi.label.CNodeRotate]) (by decide)
  set slbl := specLabelWord (fl4LabelOf mi.miLabel) with hslbl
  -- the destination
  have hc : CapRelA (.CNode p r gs g) c := hslc ▸ F.cap
  have hcv : CapValidA Z.th (.CNode p r gs g) := by
    have h := hV _ (F.pin.habs.isSlot hP)
    rw [capAtA_eq (st := st), ← F.pin.hslot, hslc] at h
    exact h
  obtain ⟨r1, hr1, f1, he1, hrel1⟩ := spec_existsA
    (lookup_slot_for_cnode_op_refinesA Z.th s σ hR hV false _ c hc hcv a0 a1)
  unfold cspace.lookup_target_slot at hres
  rw [hr1] at hres
  have er1 : r1 = .Ok (cslotAddrA dsl) := okinj hres
  subst er1
  cases f1 with
  | error _ => exact hrel1.elim
  | ok d =>
  obtain ⟨hd1, pd, hpd1, hpd, -⟩ := hrel1
  have edsl : d = dsl := cslotAddrA_inj hP ⟨pd, hpd1, Or.inl hpd⟩ hCd hd1.symm
  subst edsl
  have hlt : (lookupTargetSlot (Z := Unit) c (dataToCptr a0.bv) (dataToNat a1.bv)).run σ = ({(.ok d, σ)}, False) := he1
  -- the two source slots
  have hrel := rotate_slots_relA (st := st) s σ hR hV hP buf extra x0 x1 hx0 hx1 y0.1 y1.1 k0.1 k0.2 k1.1 k1.2
    a3 a4 a6 a7 (F.args 3#u64 a3 rfl) (F.args 4#u64 a4 rfl) (F.args 6#u64 a6 rfl) (F.args 7#u64 a7 rfl) d pd hpd1 hpd
    (rotFinA a2.bv a5.bv d)
  obtain ⟨res, hres', hrel⟩ := spec_existsA hrel
  have er : res = .Ok (cslotAddrA ss, cslotAddrA sp) := okinj (hres'.symm.trans hrot)
  subst er
  obtain ⟨sl', pl', ⟨hs, ps, hps1, hps, -⟩, ⟨hp', pp, hpl1, hpl, -⟩, -, -, -, -, -, srcA, pivA, hsrcEq, hpivEq,
    hgsA, hgpA, hmsp⟩ := hrel
  have essl : sl' = ss := cslotAddrA_inj hP ⟨ps, hps1, Or.inl hps⟩ hCs hs.symm
  have espl : pl' = sp := cslotAddrA_inj hP ⟨pp, hpl1, Or.inl hpl⟩ hCp hp'.symm
  subst essl espl
  simp only [capAtA_eq (st := st)] at hsrcEq hpivEq
  have hwfS : CapWfA (capA st s (cslotAddrA sl')) := by
    obtain ⟨_, h, -⟩ := hR.slot_capA hps1 hps; exact h.1
  have hwfP : CapWfA (capA st s (cslotAddrA pl')) := by
    obtain ⟨_, h, -⟩ := hR.slot_capA hpl1 hpl; exact h.1
  obtain ⟨ns', hns', hnsw, hnsa, -⟩ := update_relA true a5 (capA st s (cslotAddrA sl')) hwfS (CapRt.decodeF_encWf _ _)
  obtain ⟨np', hnp', hnpw, hnpa, -⟩ := update_relA true a2 (capA st s (cslotAddrA pl')) hwfP (CapRt.decodeF_encWf _ _)
  have ens : ns' = ns := okinj (hns'.symm.trans hus)
  have enp : np' = np := okinj (hnp'.symm.trans hup)
  subst ens enp
  have hnsEq : CapRelA ns' (updateCapData true a5.bv srcA) := ⟨hnsw, capEqA_update hsrcEq hnsa⟩
  have hnpEq : CapRelA np' (updateCapData true a2.bv pivA) := ⟨hnpw, capEqA_update hpivEq hnpa⟩
  have hnsan := hnsEq.ne_null hns
  have hnpan := hnpEq.ne_null hnp
  have hnhs : NoHiPtV (updateCapData true a5.bv srcA) :=
    noHiPtV_updateA _ _ (noHiPtV_slotA J.sidle hR hps1 hps hgsA)
  have hnhp : NoHiPtV (updateCapData true a2.bv pivA) :=
    noHiPtV_updateA _ _ (noHiPtV_slotA J.sidle hR hpl1 hpl hgpA)
  refine ⟨_, _, hnsEq, hnpEq, hnhs, hnhp, DecPinA.of_frontA F.pin fun cptr => ?_⟩
  have hdec : (decodeCnodeInvocation (Z := Unit) slbl
      ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest).map UScalar.bv) c (excaps.map Prod.fst)).run σ =
      ({(.ok (.rotateCall (updateCapData true a5.bv srcA) (updateCapData true a2.bv pivA) sl' pl' d), σ)}, False) := by
    simp only [List.map_cons]
    rw [decode_lookupA slbl c (excaps.map Prod.fst) (by rw [hg]; decide), run_bind_okA hlt, hexc]
    simp only [List.map_cons]
    rw [copyTail_rotateA hg, hmsp, rotFin_runA, if_neg hnsan, if_neg hnpan]
  have ec : c = .cnodeCap (specPtr p) r.val (bitsOfA g.val gs.val) := by
    have h : absCapA (.CNode p r gs g) = c := hc.2
    exact h.symm
  have e : fl4DecodeInvocation (Z := Unit) call false mi.miLabel
      ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest).map UScalar.bv) cptr sl c excaps buffer =
        Fl4Spec.NonDetE.liftME Fl4Invocation.invokeCNode (decodeCnodeInvocation slbl
          ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest).map UScalar.bv) c (excaps.map Prod.fst)) := by
    rw [ec]; rfl
  rw [e]
  exact run_liftME_okA hdec

end

end

end Fl4ProofsA64.P3
