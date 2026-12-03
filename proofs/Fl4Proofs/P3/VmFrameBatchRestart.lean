import Fl4Proofs.P3.SpecFbRestart
import Fl4Proofs.P3.VirtFrameBatchConservative

/-! The VM FrameBatch match before and after the spec's caller Restart.
Each entry replays its actual lookup and deferred-unmap outcomes. At a
reached frame cap, finalisation and slot emptying replay the same native
or guest operation. The schedulability test uses the batch's state frame. -/

namespace Fl4Proofs.P3.SInv
open Fl4Spec Classical

noncomputable section
variable {ct : ObjRef}

private theorem fbGetCap_eq {sl : CslotPtr} {s : State Unit} {c : Cap}
    (hc : SInvU.capAt s sl = some c) : getCap (Z := Unit) sl s = ({(c, s)}, False) := by
  obtain ⟨p, idx⟩ := sl
  cases hk : s.kheap p with
  | none => simp [SInvU.capAt, hk] at hc
  | some obj =>
    cases obj
    case cnode r cs =>
      simp only [SInvU.capAt, hk, SInvU.capView_cnode] at hc
      split at hc
      · exact getCap_cnode hk ‹wellFormedCnodeN r cs› hc
      · cases hc
    case tcb x =>
      simp only [SInvU.capAt, hk, SInvU.capView_tcb] at hc
      show (getObject (Z := Unit) p >>= _) s = _
      rw [Notif.nd_bind_one (Notif.getObject_eq hk)]
      show ((pure (tcbCnodeMap x) : SMonad Unit CnodeContents) >>= _) s = _
      rw [Notif.nd_pure_bind']
      change NonDet.assertOpt (tcbCnodeMap x idx) s = _
      rw [hc]
      rfl
    all_goals simp [SInvU.capAt, hk, SInvU.capView] at hc


private theorem cm_getEpt (t : ObjRef) : CM ct (getEpt (Z := Unit) t) := by
  unfold getEpt
  cm_auto

private theorem cm_storeGuestEntry (t : ObjRef) (i : BitVec 9) (e : Word) :
    CM ct (storeGuestEntry (Z := Unit) t i e) := by
  unfold storeGuestEntry
  refine cm_bind (cm_getEpt _) ?_
  rintro ⟨l, es⟩
  exact cm_setObject _ _ (fun _ h => by cases h)

private theorem cme_findGuestRoot (asid : Asid) : CME ct (findGuestRoot (Z := Unit) asid) := by
  unfold findGuestRoot
  cm_auto

private theorem cme_guestWalk (gpa : Word) (level : Nat) (start : ObjRef) (shifts : List Nat) :
    CME ct (guestLookupSlot.go (Z := Unit) gpa level start shifts) := by
  induction shifts generalizing start with
  | nil => exact cme_returnOk _
  | cons shift shifts ih =>
    rw [guestLookupSlot.go]
    by_cases hs : shift > level
    · rw [ite_eq_left hs]
      refine cme_bind (cme_liftE (cm_getEpt _)) ?_
      rintro ⟨_, es⟩
      exact cme_ite _ (cme_throw _) (ih _)
    · rw [ite_eq_right hs]
      exact cme_returnOk _

theorem cm_guestUnmapFb (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    CM ct (guestUnmap (Z := Unit) asid gpa ptr level table) := by
  unfold guestUnmap
  refine cm_bind (cme_findGuestRoot _) ?_
  intro r
  cases r with
  | error _ => exact cm_pure _
  | ok root =>
    refine cm_bind (cme_guestWalk gpa level root _) ?_
    intro t
    cases t with
    | error _ => exact cm_pure _
    | ok tbl =>
      refine cm_bind (cm_getEpt _) ?_
      rintro ⟨_, es⟩
      exact cm_unless _ (cm_storeGuestEntry _ _ _)

private theorem cm_fbFinaliseVF (d : Bool) (p : ObjRef) (R : CapRights) (mt : VMMapType)
    (sz : VMPageSize) (m : Option (Asid × VSpaceRef)) (fin : Bool) :
    CM ct (finaliseCapVF (Z := Unit) (.archObjectCap (.pageCap d p R mt sz m)) fin) := by
  cases mt <;> cases m <;> try exact cm_archFinaliseCap_frame _ _ _ _ _ _ _
  case vmEptMap.some mapping =>
    obtain ⟨asid, va⟩ := mapping
    unfold finaliseCapVF
    exact cm_bind (cm_when _ (cm_guestUnmapFb _ _ _ _ _)) fun _ => cm_pure _

theorem fbDeleteVF_fbsM {s t : State Unit} {sl : CslotPtr} {d : Bool} {p : ObjRef} {R : CapRights}
    {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt s sl = some (.archObjectCap (.pageCap d p R mt sz m)))
    (ts : ThreadState) (sa : SchedulerAction) {r : Except Unit Unit}
    (h : (r, t) ∈ ((capDeleteVF (Z := Unit) sl).run s).1) :
    (r, fbsM ct ts sa t) ∈ ((capDeleteVF (Z := Unit) sl).run (fbsM ct ts sa s)).1 := by
  have hg := fbGetCap_eq hc
  have hg' := fbGetCap_eq (by rw [capAt_fbsM]; exact hc :
    SInvU.capAt (fbsM ct ts sa s) sl = some (.archObjectCap (.pageCap d p R mt sz m)))
  obtain ⟨rfl, u, hf, he⟩ := (capDeleteVF_frame_mem hg).1 h
  apply (capDeleteVF_frame_mem hg').2
  refine ⟨rfl, fbsM ct ts sa u, ?_, cm_emptySlot sl .nullCap ts sa u ((), t) he⟩
  let c := Cap.archObjectCap (.pageCap d p R mt sz m)
  have heq : decide (isFinalCap' (Z := Unit) c (fbsM ct ts sa s)) = decide (isFinalCap' (Z := Unit) c s) :=
    decide_eq_decide.2 (fbs_isFinalCap' c ts sa s)
  change ((.nullCap, .nullCap), fbsM ct ts sa u) ∈
    (finaliseCapVF c (decide (isFinalCap' c (fbsM ct ts sa s))) (fbsM ct ts sa s)).1
  rw [heq]
  exact cm_fbFinaliseVF d p R mt sz m _ ts sa s ((.nullCap, .nullCap), u) hf

private theorem cme_fbDeferDelete (b : Fl4FrameBatchInvocation) (sl : CslotPtr) (d : Bool)
    (p : ObjRef) (R : CapRights) (mt : VMMapType) (sz : VMPageSize) (m : Option (Asid × VSpaceRef)) :
    CME ct (fbDeferDelete (Z := Unit) b sl d p R mt sz m) := by
  rcases m with _ | ⟨asid, va⟩
  · exact cme_returnOk _
  · unfold fbDeferDelete
    cm_auto

private theorem cme_fbDeleteWithVF_at {sl : CslotPtr} {s : State Unit} {d : Bool} {p : ObjRef} {R : CapRights}
    {mt : VMMapType} {sz : VMPageSize} {m : Option (Asid × VSpaceRef)}
    (hc : SInvU.capAt s sl = some (.archObjectCap (.pageCap d p R mt sz m)))
    (ts : ThreadState) (sa : SchedulerAction) (x : Except Data Unit × State Unit)
    (hx : x ∈ ((fbDeleteWith capDeleteVF sl).run s).1) :
    (x.1, fbsM ct ts sa x.2) ∈ ((fbDeleteWith capDeleteVF sl).run (fbsM ct ts sa s)).1 := by
  unfold fbDeleteWith NonDetE.handleE at hx ⊢
  rw [ExceptT.run_mk] at hx ⊢
  obtain ⟨⟨r, t⟩, ht, hx⟩ := hx
  refine ⟨(r, fbsM ct ts sa t), fbDeleteVF_fbsM hc ts sa ht, ?_⟩
  cases r <;> exact cm_pure _ ts sa t x hx

set_option maxHeartbeats 4000000 in
theorem cme_fbEntryVF (b : Fl4FrameBatchInvocation) (w : Data × Data × Data) :
    CME ct (fbEntryWith capDeleteVF b w) := by
  by_cases hop : b.op = .delete
  swap
  · have e : fbEntryWith capDeleteVF b w = fbEntry (Z := Unit) b w := by
      change fbEntryWith capDeleteVF b w = fbEntryWith capDelete b w
      cases h : b.op
      · simp only [fbEntryWith, h]
      · simp only [fbEntryWith, h]
      · exact absurd h hop
    rw [e]
    intro ts sa s y hy
    exact fbEntry_supX b w _ _ (cme_fbEntryX b w ts sa s y (fbEntry_subX b w s y hy))
  simp only [fbEntryWith, hop]
  refine cme_bind (cme_fbCode (cme_lookupTargetSlot _ _ _)) ?_
  intro sl ts sa s x hx
  rw [ExceptT.run_bind] at hx ⊢
  obtain ⟨y, hy, hx⟩ := hx
  refine ⟨(y.1, fbsM ct ts sa y.2), cme_liftE (cm_getCap sl) ts sa s y hy, ?_⟩
  obtain ⟨⟨c, u⟩, hc, rfl⟩ := fbx_mem_liftE hy
  have hstate : u = s := (SInvU.getCap_capAt hc).1
  have hcap : SInvU.capAt u sl = some c := by rw [hstate]; exact (SInvU.getCap_capAt hc).2
  change x ∈ _ at hx
  cases c <;> try exact cm_pure _ ts sa u x hx
  case archObjectCap a =>
    cases a <;> try exact cm_pure _ ts sa u x hx
    case pageCap d p R mt sz m =>
      change x ∈ ((fbDeferDelete b sl d p R mt sz m >>= fun cleared =>
        fbDeleteWith capDeleteVF sl >>= fun _ => NonDetE.returnOk cleared).run u).1 at hx
      change _ ∈ ((fbDeferDelete b sl d p R mt sz m >>= fun cleared =>
        fbDeleteWith capDeleteVF sl >>= fun _ => NonDetE.returnOk cleared).run (fbsM ct ts sa u)).1
      rw [ExceptT.run_bind] at hx ⊢
      obtain ⟨⟨r, v⟩, hp, hx⟩ := hx
      refine ⟨(r, fbsM ct ts sa v), cme_fbDeferDelete b sl d p R mt sz m ts sa u (r,v) hp, ?_⟩
      cases r with
      | error e => exact cm_pure _ ts sa v x hx
      | ok cleared =>
        obtain ⟨d', p', R', mt', sz', m', hc'⟩ := fbDeferDelete_frame hcap hp
        change x ∈ ((fbDeleteWith capDeleteVF sl >>= fun _ => NonDetE.returnOk cleared).run v).1 at hx
        change _ ∈ ((fbDeleteWith capDeleteVF sl >>= fun _ => NonDetE.returnOk cleared).run (fbsM ct ts sa v)).1
        rw [ExceptT.run_bind] at hx ⊢
        obtain ⟨⟨rr, t⟩, hd, hs⟩ := hx
        refine ⟨(rr, fbsM ct ts sa t), cme_fbDeleteWithVF_at hc' ts sa (rr,t) hd, ?_⟩
        cases rr <;> exact cm_pure _ ts sa t x hs

private theorem cm_fbRunVF (b : Fl4FrameBatchInvocation) :
    ∀ (ws : List (Data × Data × Data)) (n : Nat) (d : Bool), CM ct (fbRunWith capDeleteVF b ws n d)
  | [], _, _ => cm_pure _
  | w :: ws, n, d => by
    unfold fbRunWith
    refine cm_bind (cme_fbEntryVF b w) fun r => ?_
    cases r with
    | ok d' => exact cm_fbRunVF b ws (n + 1) (d || d')
    | error _ => exact cm_pure _

/-- Every VM batch outcome replays across the caller's Restart. -/
theorem cm_performFrameBatchVF (b : Fl4FrameBatchInvocation) :
    CM ct (performFrameBatchVF b) := by
  unfold performFrameBatchVF performFrameBatchWith
  refine cm_bind (cm_fbRunVF b _ _ _) ?_
  rintro ⟨done, err, d⟩
  exact cm_bind (cm_when _ (by unfold flushAll; exact cm_doMachineOp _)) fun _ => cm_pure _


/-- The matched batch's state footprint supplies the scheduler fields that
determine the action taken by Restart. -/
theorem performFrameBatchVF_restart (b : Fl4FrameBatchInvocation) {σ τ : State Unit} {ct : ObjRef} {x : Tcb}
    (hk : σ.kheap ct = some (.tcb x)) {r : List Data}
    (hx : (r, τ) ∈ (performFrameBatchVF b σ).1) (hKeep : FbKeep σ τ) :
    ∃ y, τ.kheap ct = some (.tcb y) ∧ y.tcbSchedContext = x.tcbSchedContext ∧
      (r, Notif.stsAct (Notif.updK τ ct (.tcb { y with tcbState := .restart })) ct) ∈
        (performFrameBatchVF b (Notif.stsAct (Notif.updK σ ct (.tcb { x with tcbState := .restart })) ct)).1 := by
  refine frameBatch_restart_of hk hx (cm_performFrameBatchVF b) ?_ (by
    unfold fbsF
    rw [hKeep.act, hKeep.ct, hKeep.rel])
  intro q
  rcases hKeep.kh q with h | ⟨a, a', h, h', -, -⟩ | ⟨rad, cs, cs', h, h'⟩ | ⟨x, y, h, h', hxy⟩
  · rw [h]
  · simp only [h, h', SVK.sv]
  · simp only [h, h', SVK.sv]
  · simp only [h, h', SVK.sv, hxy.2.2.2.2.2.1]

end

end Fl4Proofs.P3.SInv
