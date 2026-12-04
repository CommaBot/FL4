/-
P3 (line mmuAD, Wave 3 finish-fact families, step (c)): the frame batch at the extended dispatcher with slot facts.
`fbDelXV slot` is `cap_delete` of a frame slot written out with the VM-aware finaliser (`finaliseCapVF`: the live guest
unmap of an EPT-mapped frame, else `arch_finalise_cap`) then `empty_slot slot Null`; `capDeleteVF_subXV`: at a slot
holding a frame cap every outcome of `capDeleteVF` is one of `fbDelXV` (from `capDeleteVF_frame_mem`).
`fbEntryXV` / `fbRunXV` / `performFrameBatchXV` are SpecFbX's `fbEntryX` / `fbRunX` / `performFrameBatchX` with `fbDelXV`
for the DELETE entry's deletion (the copy-map rollback keeps the native `fbDelX`, as `fbEntryWith` keeps `capDelete`),
generated from SpecFbX by `handoff/tools/gen_fbv.py` (statement-level renames only; the proofs are SpecFbX's).
`performFrameBatchVF_subXV` / `ik_performFrameBatchVF_ofXV`: outcome inclusion and the family combinator;
`il_performFrameBatchVF`: the batch keeps `IL K` (the DELETE's slot holds a frame cap, so it holds no thread cap). No
named premise.
-/
import Fl4Proofs.P3.VmFinArmIl
import Fl4Proofs.P3.SpecInvNtfnQLA
import Fl4Proofs.P3.VirtFrameBatchConservative
open Classical

namespace Fl4Proofs.P3.SInvU
open Fl4Spec Fl4Proofs.P3.SInv

noncomputable section

set_option maxHeartbeats 4000000

/-- `get_cap` of a slot holding `c` is deterministic and total. -/
theorem getCap_det {sl : CslotPtr} {σ : State Unit} {c : Cap} (hc : SInvU.capAt σ sl = some c) :
    getCap (Z := Unit) sl σ = ({(c, σ)}, False) := by
  obtain ⟨o, r⟩ := sl
  unfold SInvU.capAt at hc
  revert hc
  cases hk : σ.kheap o with
  | none => intro hc; cases hc
  | some obj =>
    intro hc
    unfold getCap
    show (getObject o >>= _) σ = _
    rw [nd_bind_single (getObject_det hk)]
    cases obj with
    | cnode sz cn =>
      dsimp only at hc ⊢
      rw [capView_cnode] at hc
      by_cases hwf : wellFormedCnodeN sz cn
      · rw [if_pos hwf] at hc
        have h1 : (NonDet.assert (σ := State Unit) (wellFormedCnodeN sz cn)) σ = ({((), σ)}, False) := by
          simp [NonDet.assert, hwf]
        rw [nd_bind_single h1]
        simp only [nd_pure_bind]
        simp [NonDet.assertOpt, hc]; rfl
      · rw [if_neg hwf] at hc; cases hc
    | tcb t =>
      dsimp only at hc ⊢
      rw [capView_tcb] at hc
      simp only [nd_pure_bind]
      simp [NonDet.assertOpt, hc]; rfl
    | _ => simp [capView] at hc

/-- `cap_delete` of a frame, written out with the VM-aware finaliser. -/
def fbDelXV (slot : CslotPtr) : NonDetE (State Unit) Unit Unit :=
  NonDetE.liftE (do
    let c ← getCap (Z := Unit) slot
    match c with
    | .archObjectCap (.pageCap dev p R mt sz m) => do
        let fin ← isFinalCap (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m))
        let _ ← finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin
        emptySlot (Z := Unit) slot .nullCap
    | _ => NonDet.fail)

/-- **`capDeleteVF` of a slot holding a frame cap** is `fbDelXV`'s round. -/
theorem capDeleteVF_subXV {sl : CslotPtr} {σ : State Unit} {dev : Bool} {p : ObjRef} {R : CapRights}
    {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt σ sl = some (.archObjectCap (.pageCap dev p R mt sz m))) :
    ∀ y ∈ ((capDeleteVF (Z := Unit) sl).run σ).1, y ∈ ((fbDelXV sl).run σ).1 := by
  intro y hy
  obtain ⟨r, t⟩ := y
  obtain ⟨rfl, u, hfin, hslot⟩ := (Fl4Proofs.P3.capDeleteVF_frame_mem (getCap_det hc)).1 hy
  unfold fbDelXV NonDetE.liftE
  rw [ExceptT.run_lift]
  refine ⟨((), t), ?_, Set.mem_singleton _⟩
  refine ⟨(.archObjectCap (.pageCap dev p R mt sz m), σ), fbx_getCap_of_capAt hc, ?_⟩
  refine ⟨(decide (isFinalCap' (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) σ), σ), rfl, ?_⟩
  exact ⟨((.nullCap, .nullCap), u), hfin, hslot⟩

/-! ## The batch with `fbDelXV` -/

/-- `fbDelete` with `fbDelXV`. -/
def fbDeleteXV (slot : CslotPtr) : NonDetE (State Unit) Data Unit :=
  NonDetE.handleE (fbDelXV slot) fun _ => NonDetE.throwError (msgFromSyscallError .illegalOperation).1

/-- `fbEntry` with `fbDelXV` for `capDelete`. -/
def fbEntryXV (b : Fl4FrameBatchInvocation) (w : Data × Data × Data) : NonDetE (State Unit) Data Bool :=
  match b.op with
  | .copyMap => do
      let dest ← fbCode (Z := Unit) <| lookupTargetSlot b.destCnode (dataToCptr w.2.1) b.depth
      fbCode (Z := Unit) <| ensureEmpty dest
      let src ← fbCode (Z := Unit) <| lookupSourceSlot b.cnode (dataToCptr w.1) b.depth
      let srcCap ← NonDetE.liftE <| getCap (Z := Unit) src
      fbCode (Z := Unit) <| NonDetE.unlessE (isPageCap srcCap) <| NonDetE.throwError (.invalidCapability 0)
      let newCap ← fbCode (Z := Unit) <| deriveCap src (maskCap (dataToRights b.capRights) srcCap)
      NonDetE.liftE <| capInsert (Z := Unit) newCap src dest
      NonDetE.handleE (fbCode (Z := Unit) <| fbMap b dest w.2.2) fun c => do
        NonDetE.liftE <| NonDetE.catch (fbDelX dest) fun _ => NonDet.pure ()
        NonDetE.throwError c
      NonDetE.returnOk false
  | .remap => do
      let slot ← fbCode (Z := Unit) <| lookupSourceSlot b.cnode (dataToCptr w.1) b.depth
      fbCode (Z := Unit) <| fbMap b slot w.2.1
      NonDetE.returnOk false
  | .delete => do
      let slot ← fbCode (Z := Unit) <| lookupTargetSlot b.cnode (dataToCptr w.1) b.depth
      let c ← NonDetE.liftE <| getCap (Z := Unit) slot
      match c with
      | .nullCap => NonDetE.returnOk false
      | .archObjectCap (.pageCap dev p R mt sz m) => do
          let cleared ← match m with
            | some (asid', vaddr) =>
              if b.deferDelete ∧ mt = .vmVSpaceMap ∧ dev = false ∧ asid' = b.asid then
                NonDetE.liftE (do
                  let r ← unmapPageUnflushed (Z := Unit) sz b.vspace vaddr p
                  setCap (Z := Unit) (.archObjectCap (.pageCap dev p R .vmNoMap sz none)) slot
                  return r)
              else NonDetE.returnOk false
            | none => NonDetE.returnOk false
          fbDeleteXV slot
          NonDetE.returnOk cleared
      | _ => NonDetE.throwError (msgFromSyscallError .illegalOperation).1

/-- `fbRun` with `fbEntryXV`. -/
def fbRunXV (b : Fl4FrameBatchInvocation) : List (Data × Data × Data) → Nat → Bool → NonDet (State Unit) (Nat × Data × Bool)
  | [], done, d => return (done, 0, d)
  | w :: ws, done, d => do
      let r ← (fbEntryXV b w).run
      match r with
      | .ok d' => fbRunXV b ws (done + 1) (d || d')
      | .error c => return (done, c, d)

/-- `performFrameBatch` with `fbRunXV`. -/
def performFrameBatchXV (b : Fl4FrameBatchInvocation) : NonDet (State Unit) (List Data) := do
  let (done, err, d) ← fbRunXV b b.entries 0 false
  NonDet.when (d = true) <| flushAll (Z := Unit) b.vspace b.asid
  return [BitVec.ofNat 64 done, err]

/-- **One entry**: every outcome of `fbEntry` is one of `fbEntryXV`. -/
theorem fbEntryVF_subXV (b : Fl4FrameBatchInvocation) (w : Data × Data × Data) (s : State Unit) :
    ∀ y ∈ ((fbEntryWith capDeleteVF b w).run s).1, y ∈ ((fbEntryXV b w).run s).1 := by
  rcases b with ⟨vs, asid, op, depth, mr, cr, attr, dd, cn, dcn, es⟩
  cases op
  case remap => exact fun y hy => hy
  case copyMap =>
    unfold fbEntryWith fbDeferDelete fbEntryXV
    dsimp only
    refine fbx_sub_bindE (fun _ _ => True) (fun _ _ _ => trivial) fun dest t0 _ => ?_
    refine fbx_sub_bindE (fun _ _ => True) (fun _ _ _ => trivial) fun _ t1 _ => ?_
    refine fbx_sub_bindE (fun _ _ => True) (fun _ _ _ => trivial) fun src t2 _ => ?_
    refine fbx_sub_bindE (fun c t => t = t2 ∧ capAt t src = some c) (fun c t h => ?_) fun srcCap t3 h3 => ?_
    · obtain ⟨⟨c', t'⟩, hx, hxe⟩ := fbx_mem_liftE h
      simp only [Prod.mk.injEq, Except.ok.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      obtain ⟨e3, e4⟩ := getCap_capAt hx
      dsimp only at e3 e4
      exact ⟨e3, by rw [e3]; exact e4⟩
    refine fbx_sub_bindE (fun _ t => isPageCap srcCap = true ∧ t = t3) (fun _ t h =>
      fbx_unlessE_ok (fbx_fbCode_ok h)) fun _ t4 ⟨hpg, et4⟩ => ?_
    subst et4
    obtain ⟨dev, p, R, mt, sz, m, rfl⟩ := fbx_frame_of_isPageCap hpg
    refine fbx_sub_bindE (fun c t => IsFrameCap c) (fun c t h => ?_) fun newCap t5 h5 => ?_
    · have h' := fbx_fbCode_ok h
      simp only [maskCap, capRightsUpdate, acapRightsUpdate, deriveCap, archDeriveCap] at h'
      obtain ⟨e1, -⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h')
      simp only [Except.ok.injEq] at e1
      subst e1; exact trivial
    refine fbx_sub_bindE (fun _ t => capAt t dest = some newCap) (fun _ t h => ?_) fun _ t6 h6 => ?_
    · obtain ⟨x, hx, hxe⟩ := fbx_mem_liftE h
      obtain ⟨-, rfl⟩ := Prod.mk.inj hxe
      exact fbx_capInsert_at hx
    refine fbx_sub_bindE2 (fbx_sub_handleE2 fun c t7 h7 => ?_) (fun _ _ => True) (fun _ _ _ => trivial)
      fun _ _ _ => fun y hy => hy
    obtain ⟨e, he⟩ := fbx_fbCode_err h7
    have hca : capAt t7 dest = some newCap := by rw [fbx_fbMap_err he]; exact h6
    revert hca
    cases newCap
    case archObjectCap a =>
      cases a
      case pageCap dev' p' R' mt' sz' m' =>
        intro hca
        exact fbx_sub_bindE2 (fbx_sub_liftE (fbx_sub_catch (capDelete_subX hca))) (fun _ _ => True)
          (fun _ _ _ => trivial) fun _ _ _ => fun y hy => hy
      all_goals exact (h5 : False).elim
    all_goals exact (h5 : False).elim
  case delete =>
    unfold fbEntryWith fbDeferDelete fbEntryXV
    dsimp only
    refine fbx_sub_bindE (fun _ _ => True) (fun _ _ _ => trivial) fun slot t0 _ => ?_
    refine fbx_sub_bindE (fun c t => capAt t slot = some c) (fun c t h => ?_) fun c t1 h1 => ?_
    · obtain ⟨⟨c', t'⟩, hx, hxe⟩ := fbx_mem_liftE h
      simp only [Prod.mk.injEq, Except.ok.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      obtain ⟨e3, e4⟩ := getCap_capAt hx
      dsimp only at e3 e4
      rw [e3]; exact e4
    cases c
    case archObjectCap a =>
      cases a
      case pageCap dev p R mt sz m =>
        have hdel : ∀ t2, capAt t2 slot = some (.archObjectCap (.pageCap dev p R .vmNoMap sz none)) ∨
            (t2 = t1) → ∀ cl : Bool, ∀ y ∈ ((fbDeleteWith capDeleteVF slot >>= fun _ =>
              (NonDetE.returnOk cl : NonDetE (State Unit) Data Bool)).run t2).1,
            y ∈ ((fbDeleteXV slot >>= fun _ =>
              (NonDetE.returnOk cl : NonDetE (State Unit) Data Bool)).run t2).1 := by
          intro t2 h2 cl
          have hc2 : ∃ dev p R mt sz m, capAt t2 slot = some (.archObjectCap (.pageCap dev p R mt sz m)) := by
            rcases h2 with h2 | rfl
            · exact ⟨_, _, _, _, _, _, h2⟩
            · exact ⟨_, _, _, _, _, _, h1⟩
          obtain ⟨_, _, _, _, _, _, hc2⟩ := hc2
          exact fbx_sub_bindE2 (by unfold fbDeleteWith fbDeleteXV; exact fbx_sub_handleE (capDeleteVF_subXV hc2))
            (fun _ _ => True) (fun _ _ _ => trivial) fun _ _ _ => fun y hy => hy
        dsimp only
        rcases m with _ | ⟨asid', vaddr⟩
        · dsimp only
          refine fbx_sub_bindE2 (fun y hy => hy) (fun _ t => t = t1) (fun _ t h => ?_) fun cl t2 h2 =>
            hdel t2 (Or.inr h2) cl
          exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
        · dsimp only
          split
          · refine fbx_sub_bindE2 (fun y hy => hy)
              (fun _ t => capAt t slot = some (.archObjectCap (.pageCap dev p R .vmNoMap sz none)))
              (fun _ t h => ?_) fun cl t2 h2 => hdel t2 (Or.inl h2) cl
            obtain ⟨x, hx, hxe⟩ := fbx_mem_liftE h
            obtain ⟨-, rfl⟩ := Prod.mk.inj hxe
            obtain ⟨z1, -, hx⟩ := hx
            obtain ⟨z2, hz2, hx⟩ := hx
            rw [Set.mem_singleton_iff.1 hx]
            exact setCap_at hz2
          · refine fbx_sub_bindE2 (fun y hy => hy) (fun _ t => t = t1) (fun _ t h => ?_) fun cl t2 h2 =>
              hdel t2 (Or.inr h2) cl
            exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2
      all_goals exact fun y hy => hy
    all_goals exact fun y hy => hy

/-- **The loop**. -/
theorem fbRunVF_subXV (b : Fl4FrameBatchInvocation) :
    ∀ (ws : List (Data × Data × Data)) (n : Nat) (d : Bool) (s : State Unit),
      ∀ y ∈ (fbRunWith capDeleteVF b ws n d s).1, y ∈ (fbRunXV b ws n d s).1
  | [], n, d, s => fun y hy => hy
  | w :: ws, n, d, s => by
    unfold fbRunWith fbRunXV
    refine fbx_sub_bind (fbEntryVF_subXV b w s) fun r t _ => ?_
    cases r with
    | ok d' => exact fbRunVF_subXV b ws (n + 1) (d || d') t
    | error c => exact fun y hy => hy

/-- **The batch**. -/
theorem performFrameBatchVF_subXV (b : Fl4FrameBatchInvocation) (s : State Unit) :
    ∀ y ∈ (performFrameBatchVF b s).1, y ∈ (performFrameBatchXV b s).1 := by
  unfold performFrameBatchVF performFrameBatchWith performFrameBatchXV
  exact fbx_sub_bind (fbRunVF_subXV b _ _ _ s) fun _ _ _ => fun y hy => hy

theorem ike_fbEntryVF_ofXV {P : State Unit → Prop} {b : Fl4FrameBatchInvocation} {w : Data × Data × Data}
    (h : IKE P (fbEntryXV b w)) : IKE P (fbEntryWith capDeleteVF b w) :=
  fun s hs y hy => h s hs y (fbEntryVF_subXV b w s y hy)

theorem ik_performFrameBatchVF_ofXV {P : State Unit → Prop} {b : Fl4FrameBatchInvocation}
    (h : IK P (performFrameBatchXV b)) : IK P (performFrameBatchVF b) :=
  fun s hs y hy => h s hs y (performFrameBatchVF_subXV b s y hy)

/-- `IK P` of `fbRunXV` from `IK P` of one `fbEntryXV`. -/
theorem ik_fbRunXV {P : State Unit → Prop} {b : Fl4FrameBatchInvocation} (h : ∀ w, IKE P (fbEntryXV b w)) :
    ∀ (ws : List (Data × Data × Data)) (n : Nat) (d : Bool), IK P (fbRunXV b ws n d)
  | [], n, d => ik_pure _
  | w :: ws, n, d => by
    unfold fbRunXV
    refine ik_bind (h w) fun r => ?_
    cases r with
    | ok d' => exact ik_fbRunXV h ws (n + 1) (d || d')
    | error c => exact ik_pure _

/-- **`IK P` of the batch** from `IK P` of one `fbEntryXV` and of the final flush. -/
theorem ik_performFrameBatchXV {P : State Unit → Prop} {b : Fl4FrameBatchInvocation}
    (h : ∀ w, IKE P (fbEntryXV b w)) (hf : IK P (flushAll (Z := Unit) b.vspace b.asid)) :
    IK P (performFrameBatchVF b) := by
  refine ik_performFrameBatchVF_ofXV ?_
  unfold performFrameBatchXV
  refine ik_bind (ik_fbRunXV h _ _ _) fun r => ?_
  obtain ⟨done, err, d⟩ := r
  exact ik_bind (ik_when _ hf) fun _ => ik_pure _

/-- **`IKE P` of one entry** from `IKE P` / `IK P` of its steps (a cap inserted or written by an entry is a
frame cap). A family proves each step with its own `*_auto`; no step unfolds the whole entry. -/
theorem ik_fbEntryXV_of {P : State Unit → Prop} (b : Fl4FrameBatchInvocation) (w : Data × Data × Data)
    (hlt : ∀ cn c d, IKE P (lookupTargetSlot (Z := Unit) cn c d))
    (hls : ∀ cn c d, IKE P (lookupSourceSlot (Z := Unit) cn c d))
    (hee : ∀ sl, IKE P (ensureEmpty (Z := Unit) sl))
    (hdc : ∀ sl c, IKE P (deriveCap (Z := Unit) sl c))
    (hci : ∀ s c src dest c0, P s → IsFrameCap c →
      (.ok dest, s) ∈ ((lookupTargetSlot (Z := Unit) b.destCnode (dataToCptr w.2.1) b.depth).run s).1 →
      capAt s dest = some .nullCap → capAt s src = some c0 → isPageCap c0 = true →
      (.ok c, s) ∈ ((deriveCap (Z := Unit) src (maskCap (dataToRights b.capRights) c0)).run s).1 →
      ∀ x ∈ (capInsert (Z := Unit) c src dest s).1, P x.2)
    (hmap : ∀ sl v, IKE P (fbMap (Z := Unit) b sl v))
    (hdelN : ∀ sl, IKE P (fbDelX sl))
    (hdel : ∀ sl, IKE P (fbDelXV sl))
    (hun : ∀ sz vs va p, IK P (unmapPageUnflushed (Z := Unit) sz vs va p))
    (hset : ∀ s dev p R mt sz m sl, P s → capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)) →
      ∀ x ∈ (setCap (Z := Unit) (.archObjectCap (.pageCap dev p R .vmNoMap sz none)) sl s).1, P x.2) :
    IKE P (fbEntryXV b w) := by
  have hcode : ∀ {Q : State Unit → Prop} {α : Type} {m : SEMonad Unit α}, IKE Q m → IKE Q (fbCode (Z := Unit) m) :=
    fun h => ike_handleE h fun _ => ike_throw _
  rcases b with ⟨vs, asid, op, depth, mr, cr, attr, dd, cn, dcn, es⟩
  cases op
  case remap =>
    unfold fbEntryXV; dsimp only
    exact ike_bind (hcode (hls _ _ _)) fun sl => ike_bind (hcode (hmap _ _)) fun _ => ike_returnOk _
  case copyMap =>
    unfold fbEntryXV; dsimp only
    intro s hs
    refine fbx_ikp_bind (fun dest t => t = s ∧
        (.ok dest, s) ∈ ((lookupTargetSlot (Z := Unit) dcn (dataToCptr w.2.1) depth).run s).1)
      (hcode (hlt _ _ _) s hs) (fun a t h => ?_) fun dest t ⟨e, hdest⟩ => ?_
    · have e : t = s := hcode (fbx_lookupTargetSlot (P := (· = s)) _ _ _) s rfl _ h
      subst t; exact ⟨rfl, fbx_fbCode_ok h⟩
    subst t
    refine fbx_ikp_bind (fun _ t => t = s ∧ capAt s dest = some .nullCap) (hcode (hee _) s hs) (fun a t h => ?_)
      fun _ t ⟨e, hnull⟩ => ?_
    · have e : t = s := hcode (fbx_ensureEmpty (P := (· = s)) _) s rfl _ h
      subst t; exact ⟨rfl, fbx_ensureEmpty_null (fbx_fbCode_ok h)⟩
    subst t
    refine fbx_ikp_bind (fun _ t => t = s) (hcode (hls _ _ _) s hs)
      (fun a t h => hcode (fbx_lookupSourceSlot (P := (· = s)) _ _ _) s rfl _ h) fun src t e => ?_
    subst t
    refine fbx_ikp_bind (fun c0 t => t = s ∧ capAt s src = some c0) (ike_liftE (fbx_ik_getCap _) s hs)
      (fun a t h => ?_) fun c0 t ⟨e, hc0⟩ => ?_
    · obtain ⟨x, hx, hxe⟩ := fbx_mem_liftE h
      simp only [Prod.mk.injEq, Except.ok.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      exact getCap_capAt hx
    subst t
    refine fbx_ikp_bind (fun _ t => isPageCap c0 = true ∧ t = s) (hcode (ike_unlessE _ (ike_throw _)) s hs)
      (fun a t h => fbx_unlessE_ok (fbx_fbCode_ok h)) fun _ t ⟨hpg, e⟩ => ?_
    subst t
    refine fbx_ikp_bind (fun c t => t = s ∧
        (.ok c, s) ∈ ((deriveCap (Z := Unit) src (maskCap (dataToRights cr) c0)).run s).1)
      (hcode (hdc _ _) s hs) (fun a t h => ?_) fun c t ⟨e, hder⟩ => ?_
    · have e : t = s := hcode (fbx_deriveCap (P := (· = s)) _ _) s rfl _ h
      subst t; exact ⟨rfl, fbx_fbCode_ok h⟩
    subst t
    have hfc : IsFrameCap c := by
      obtain ⟨dev, p, R, mt, sz, m, rfl⟩ := fbx_frame_of_isPageCap hpg
      have hder' := hder
      simp only [maskCap, capRightsUpdate, acapRightsUpdate, deriveCap, archDeriveCap] at hder'
      obtain ⟨e1, -⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hder')
      simp only [Except.ok.injEq] at e1
      subst e1; exact trivial
    have hci' : ∀ y ∈ ((NonDetE.liftE (ε := Data) (capInsert (Z := Unit) c src dest)).run s).1, P y.2 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := fbx_mem_liftE hy
      exact hci s c src dest c0 hs hfc hdest hnull hc0 hpg hder x hx
    refine fbx_ikp_bind (fun _ t => P t) hci' (fun a t h => hci' _ h) fun _ t ht => ?_
    exact (ike_bind (ike_handleE (hcode (hmap _ _)) fun c =>
      ike_bind (ike_liftE (ik_catch (hdelN _) fun _ => ik_pure' _)) fun _ => ike_throw _)
      fun _ => ike_returnOk _ : IKE P _) t ht
  case delete =>
    unfold fbEntryXV; dsimp only
    refine ike_bind (hcode (hlt _ _ _)) fun slot => ?_
    have hd : ∀ cl : Bool, IKE P (fbDeleteXV slot >>= fun _ => (NonDetE.returnOk cl : NonDetE (State Unit) Data Bool)) :=
      fun cl => ike_bind (by unfold fbDeleteXV; exact ike_handleE (hdel _) fun _ => ike_throw _) fun _ => ike_returnOk _
    intro s hs y hy
    obtain ⟨z, hz, hr⟩ := fbx_mem_bindE hy
    obtain ⟨x, hx, rfl⟩ := fbx_mem_liftE hz
    obtain ⟨e1, hcap⟩ := getCap_capAt hx
    rcases hr with ⟨c, hc, hy⟩ | ⟨e, he, -⟩
    swap; · cases he
    simp only [Except.ok.injEq] at hc
    subst hc
    obtain ⟨c, t⟩ := x
    try dsimp only at e1 hcap hy
    subst s
    cases c
    case nullCap => exact ike_returnOk _ t hs y hy
    case archObjectCap a =>
      cases a
      case pageCap dev p R mt sz m =>
        rcases m with _ | ⟨asid', vaddr⟩
        · try dsimp only at hy
          first | exact hd _ t hs y hy | exact ike_returnOk_bind (hd _) t hs y hy | exact ike_bind (ike_returnOk _) (fun cl => hd cl) t hs y hy
        · try dsimp only at hy
          by_cases hcond : (dd = true ∧ mt = .vmVSpaceMap ∧ dev = false ∧ asid' = asid)
          · rw [if_pos hcond] at hy
            obtain ⟨z2, hz2, hr2⟩ := fbx_mem_bindE hy
            obtain ⟨x2, hx2, rfl⟩ := fbx_mem_liftE hz2
            rcases hr2 with ⟨cl, -, hy⟩ | ⟨e, he, -⟩
            swap; · cases he
            obtain ⟨u1, hu1, hx2⟩ := hx2
            obtain ⟨u2, hu2, hx2⟩ := hx2
            rw [Set.mem_singleton_iff.1 hx2] at hy
            have hP1 := hun _ _ _ _ t hs u1 hu1
            have hv1 : uV u1.2 = uV t := uk_unmapPageUnflushed (uvw := uV t) _ _ _ _ t rfl u1 hu1
            have hc1 : capAt u1.2 slot = some (.archObjectCap (.pageCap dev p R mt sz (some (asid', vaddr)))) := by
              have := congrArg (fun w : UView => w.2.1 slot) hv1
              simp only [uV] at this
              rw [this]; exact hcap
            have hP2 := hset u1.2 dev p R mt sz (some (asid', vaddr)) slot hP1 hc1 u2 hu2
            exact hd _ _ hP2 y hy
          · rw [if_neg hcond] at hy
            first | exact hd _ t hs y hy | exact ike_returnOk_bind (hd _) t hs y hy | exact ike_bind (ike_returnOk _) (fun cl => hd cl) t hs y hy
      all_goals exact ike_throw _ t hs y hy
    all_goals exact ike_throw _ t hs y hy



/-! ## `IL K` across the batch -/

theorem ik_fbDelXVF {P : State Unit → Prop} (sl : CslotPtr)
    (hf : ∀ c, IK P (isFinalCap (Z := Unit) c))
    (ha : ∀ dev p R mt sz m fin, IK P (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin))
    (hu : ∀ dev p R mt sz m fin (v : UView), UK v (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin))
    (he : ∀ s dev p R mt sz m, P s → SInvU.capAt s sl = some (.archObjectCap (.pageCap dev p R mt sz m)) →
      ∀ x ∈ (emptySlot (Z := Unit) sl .nullCap s).1, P x.2) :
    IKE P (fbDelXV sl) := by
  intro σ hσ y hy
  unfold fbDelXV at hy
  obtain ⟨x, hx, rfl⟩ := fbx_mem_liftE hy
  obtain ⟨z, hz, hx⟩ := hx
  obtain ⟨e1, hcap⟩ := getCap_capAt hz
  obtain ⟨c, s1⟩ := z
  simp only at e1 hcap; subst e1
  dsimp only at hx
  split at hx
  · rename_i dev p R mt sz m
    obtain ⟨z1, hz1, hx⟩ := hx
    have hv1 : uV z1.2 = uV s1 := uk_isFinalCap (uvw := uV s1) _ s1 rfl z1 hz1
    have hP1 := hf _ s1 hσ z1 hz1
    obtain ⟨z2, hz2, hx⟩ := hx
    have hv2 : uV z2.2 = uV z1.2 := hu dev p R mt sz m _ (uV z1.2) z1.2 rfl z2 hz2
    have hP2 := ha _ _ _ _ _ _ _ z1.2 hP1 z2 hz2
    have hc2 : SInvU.capAt z2.2 sl = some (.archObjectCap (.pageCap dev p R mt sz m)) := by
      have := congrArg (fun w : UView => w.2.1 sl) (hv2.trans hv1)
      simp only [uV] at this
      rw [this]; exact hcap
    exact he z2.2 dev p R mt sz m hP2 hc2 x hx
  · exact hx.elim

theorem uk_finaliseCapVF_frame {v : UView} (dev : Bool) (p : ObjRef) (R : CapRights) (mt : VMMapType) (sz : VMPageSize)
    (m : Option (Asid × VSpaceRef)) (fin : Bool) :
    UK v (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin) := by
  rcases m with _ | ⟨a, gpa⟩ <;> cases mt <;> first
    | exact uk_archFinaliseCap _ _
    | (simp only [finaliseCapVF]
       refine ik_bind ?_ fun _ => ik_pure _
       unfold NonDet.when
       split
       · exact Fl4Proofs.P3.VmFin.uk_guestUnmap _ _ _ _ _
       · exact ik_pure _)

theorem il_finaliseCapVF_frame {K : List ObjRef} (dev : Bool) (p : ObjRef) (R : CapRights) (mt : VMMapType)
    (sz : VMPageSize) (m : Option (Asid × VSpaceRef)) (fin : Bool) :
    ILK K (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap dev p R mt sz m)) fin) := by
  rcases m with _ | ⟨a, gpa⟩ <;> cases mt <;> first
    | exact il_archFinaliseCap _ _
    | (simp only [finaliseCapVF]
       refine ik_bind ?_ fun _ => ik_pure _
       unfold NonDet.when
       split
       · exact Fl4Proofs.P3.VmFin.ik_guestUnmapV (fun p a => Fl4Proofs.P3.VmFin.il_setArchV K p a) _ _ _ _ _
       · exact ik_pure _)
/-- **The extended dispatcher's frame batch keeps `IL K`** (the native `il_performFrameBatch`'s statement). -/
theorem il_performFrameBatchVF {K : List ObjRef} (b : Fl4FrameBatchInvocation) :
    ILK K (performFrameBatchVF (Z := Unit) b) := by
  refine ik_performFrameBatchXV (fun w => ik_fbEntryXV_of b w fbx_lookupTargetSlot fbx_lookupSourceSlot fbx_ensureEmpty
    fbx_deriveCap (fun s c src dest _ hs _ _ _ _ _ _ => il_capInsert c src dest s hs)
    (fun sl v => ik_fbMapF b sl v (fun _ _ _ _ _ _ => il_decodePageInvocation _ _ _ _ _)
      (fun s pi hs hok x hx => il_pageInv pi s hs hok x hx))
    (fun sl => ik_fbDelXF sl (fun _ => ik_gets _) (fun c x => il_archFinaliseCap c x)
      (fun s _ _ _ _ _ _ hs hc x hx => il_emptySlot_p sl .nullCap s (fun t h => by rw [hc] at h; simp at h)
        (by simp only [postCapDeletion]; il_auto) hs x hx))
    (fun sl => ik_fbDelXVF sl (fun _ => ik_gets _) (fun dev p R mt sz m fin => il_finaliseCapVF_frame dev p R mt sz m fin)
      (fun dev p R mt sz m fin v => uk_finaliseCapVF_frame dev p R mt sz m fin)
      (fun s _ _ _ _ _ _ hs hc x hx => il_emptySlot_p sl .nullCap s (fun t h => by rw [hc] at h; simp at h)
        (by simp only [postCapDeletion]; il_auto) hs x hx))
    (fun _ _ _ _ => by unfold unmapPageUnflushed; il_auto)
    (fun s _ _ _ _ _ _ sl hs hc0 x hx => il_setCap_nt _ sl s (fun t h => by rw [hc0] at h; simp at h) hs x hx))
    (il_flushAll _ _)

end

end Fl4Proofs.P3.SInvU
