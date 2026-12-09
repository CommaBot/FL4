/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 3c: retype of architecture object types** (any type, with and without the reset).

Both runs write the same default object, which keeps `EquivAsid` and, with no current VCPU ([S]), `EquivHyp` (`write_same_any`); `initArchObjects` is cache maintenance, which writes only `machineStateRest`.
`retypeBody_rr_any` is `retypeBody_rrP` at these two steps. `perf_archRetype` is the arm (with and without the reset), and `handleInvocation_rr6` is `handleInvocation_rr5` at `W := Warch`.
Premises: [S] no current VCPU; with a reset, those of `perf_reset` (`RstPre`, `hcb3` [P]).
-/
import Fl4ProofsA64.P4.ConfInvUntypedResetTop
import Fl4ProofsA64.P4.ConfSchedArch

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- Both runs write the same object (of any kind) at `p`, which is not the current VCPU. -/
theorem StatesEquivFor.write_same_any {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (p : ObjRef) (ko : KernelObject) (hv : s.archState.armCurrentVcpu = none) : StatesEquivFor P Q R S (updK s p ko) (updK t p ko) :=
  { h with
    kheap := fun x hx => by
      by_cases e : x = p
      · subst e; simp [updK]
      · simp [updK, Function.update_of_ne e, h.kheap x hx]
    machine := h.machine
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q = p
      · have es : asidPoolOf (updK s p ko) q = asidPoolOf (updK t p ko) q := by simp [asidPoolOf, updK, e]
        rw [es]
        exact ⟨Iff.rfl, fun _ _ hx hy => by rw [hx] at hy; cases hy; rfl⟩
      · rw [asidPoolOf_updK_ne e, asidPoolOf_updK_ne e]; exact ⟨h3, h4⟩
    hyp := fun x hx => by
      obtain ⟨a, b, c⟩ := h.hyp x hx
      refine ⟨a, b, ?_⟩
      by_cases e : x = p
      · have ev : vcpuAt (updK s p ko) x = vcpuAt (updK t p ko) x := by simp [vcpuAt, updK, e]
        have es : curVcpuOf s.archState.armCurrentVcpu x = none := by rw [hv]; rfl
        show vcpuOfState _ (curVcpuOf s.archState.armCurrentVcpu x) s.archState.armGicvcpuNumlistregs (vcpuAt (updK s p ko) x) =
          vcpuOfState _ (curVcpuOf t.archState.armCurrentVcpu x) t.archState.armGicvcpuNumlistregs (vcpuAt (updK t p ko) x)
        rw [← b, es, ← a, ev]
        cases vcpuAt (updK t p ko) x <;> rfl
      · rw [hwVcpuOf_updK_ne e, hwVcpuOf_updK_ne e]; exact c
    fpu := h.fpu }

theorem rgSt_equiv_any {aag : PASA L} {l : L} {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hv : s.archState.armCurrentVcpu = none)
    (ko : KernelObject) : ∀ ptrs : List ObjRef, ReadsEquiv aag (rgSt s ptrs ko) (rgSt t ptrs ko) ∧ AffectsEquiv aag l (rgSt s ptrs ko) (rgSt t ptrs ko)
  | [] => ⟨hI, hA⟩
  | p :: ps => by
    obtain ⟨I, A⟩ := rgSt_equiv_any hI hA hv ko ps
    exact ⟨{ I with states := fun d hd => StatesEquivFor.write_same_any (I.states d hd) p ko hv }, fun hc => StatesEquivFor.write_same_any (A hc) p ko hv⟩

theorem mapMx_rest {α : Type} (f : α → SMonad DetExt Unit) (hf : ∀ a σ x, x ∈ (f a σ).1 → ∃ mr, x.2 = restSet σ mr) :
    ∀ (l : List α) (σ : State DetExt) (x : Unit × State DetExt), x ∈ ((NonDet.mapMx f l : SMonad DetExt Unit) σ).1 → ∃ mr, x.2 = restSet σ mr
  | [], σ, x, h => ⟨σ.machineState.machineStateRest, by rw [show x = ((), σ) from h]; rfl⟩
  | a :: rest, σ, x, h => by
    obtain ⟨y, hy, h2⟩ := bind_mem (m := f a) (f := fun _ => NonDet.mapMx f rest) h
    obtain ⟨m1, e1⟩ := hf a σ y hy
    obtain ⟨m2, e2⟩ := mapMx_rest f hf rest y.2 x h2
    exact ⟨m2, by rw [e2, e1]; rfl⟩

theorem initArchObjects_rest {type : ApiObjectType} {dev : Bool} {ptr : ObjRef} {n sz : Nat} {refs : List ObjRef} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((initArchObjects type dev ptr n sz refs : SMonad DetExt Unit) σ).1) : ∃ mr, x.2 = restSet σ mr := by
  unfold initArchObjects at h
  split_ifs at h
  · exact mapMx_rest _ (fun _ _ _ hx => doMachineOp_lift_rest _ hx) _ _ _ h
  · exact mapMx_rest _ (fun _ _ _ hx => doMachineOp_lift_rest _ hx) _ _ _ h
  · exact ⟨σ.machineState.machineStateRest, by rw [pure_mem h]; rfl⟩

/-- **The retype body for any object type** (`retypeBody_rrP`); [S] no current VCPU. -/
theorem retypeBody_rr_any (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {srcSlot : CslotPtr}
    {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat} {slots : List CslotPtr} {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t) (hv : s.archState.armCurrentVcpu = none)
    {x y : Unit × State DetExt} (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 :=
  retypeBody_rrP aag l hI hA hsrc hdest cs ct (fun _ _ _ ha hI hA ptrs _ => rgSt_equiv_any hI hA (by rw [ha]; exact hv) _ ptrs)
    (fun u v hI hA _ x y hx hy => by
      obtain ⟨m1, e1⟩ := initArchObjects_rest hx
      obtain ⟨m2, e2⟩ := initArchObjects_rest hy
      rw [e1, e2]
      exact ⟨hI.restSet m1 m2, hA.restSet m1 m2, rfl, rfl⟩) hx hy

/-- `resetUntypedCap` keeps "no current VCPU". -/
theorem resetUntypedCap_vcpu (p : ObjRef) (cref : CnodeIndex) : KVE (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (resetUntypedCap (p, cref) : PMonad DetExt Unit) := by
  have mop : ∀ {α : Type} (m : NonDet MachineState α), KV (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (doMachineOp m : SMonad DetExt α) := fun m s hs x hx => by
    obtain ⟨ms, e, -⟩ := doMachineOp_mem hx
    rw [e]; exact hs
  have ext : ∀ eop, KV (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (doExtendedOp eop : SMonad DetExt Unit) := fun eop s hs x hx => by
    obtain ⟨e, rfl⟩ := doExtendedOp_mem hx
    exact hs
  have sc : ∀ c, KV (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (setCap c (p, cref) : SMonad DetExt Unit) := fun c s hs x hx => by
    obtain ⟨_, _, -, -, e⟩ := setCap_mem hx
    rw [e]; exact hs
  have pp : KVE (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (preemptionPoint : PMonad DetExt Unit) := by
    unfold preemptionPoint
    refine KVE.bind (KVE.liftE (ext _)) fun _ => ?_
    unfold Fl4SpecA64.orChoiceE
    refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun q => ?_
    obtain ⟨rv, _⟩ := q
    refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
    exact KVE.bind (KVE.liftE (ext _)) fun _ => KVE.bind (KVE.liftE (fun s hs x hx => by rw [uts_mem hx]; exact hs)) fun _ => KVE.bind (KVE.liftE (mop _)) fun _ =>
      KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
      KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ =>
      KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.whenE _ fun _ => KVE.throwError _
  rw [resetUntypedCap_eq]
  refine KVE.bind (KVE.liftE (fun s hs x hx => by rw [(getCap_memC hx).2]; exact hs)) fun cap => ?_
  unfold resetCont
  refine KVE.bind (KVE.returnOk _) fun _ => KVE.bind (KVE.returnOk _) fun _ => KVE.ite _ (fun _ => KVE.returnOk _) (fun _ => ?_)
  refine KVE.bind (KVE.liftE (fun s hs x hx => ?_)) fun _ => KVE.bind (KVE.returnOk _) fun dev => ?_
  · unfold deleteObjects at hx
    obtain ⟨y, hy, h1⟩ := bind_mem hx
    have hy' := mop _ s hs y hy
    rw [show x = ((), detype _ y.2) from h1]
    exact hy'
  have post : ∀ d sz, KVE (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (NonDetE.liftE (archPostResetUntyped d sz) : PMonad DetExt Unit) :=
    fun d sz => KVE.liftE (by unfold archPostResetUntyped; exact KV.when _ fun _ => mop _)
  have loop : ∀ (f : Nat → PMonad DetExt Unit), (∀ i, KVE (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (f i)) → ∀ is : List Nat,
      KVE (fun σ : State DetExt => σ.archState.armCurrentVcpu = none) (NonDetE.mapMEx f is) := fun f hf is => by
    induction is with
    | nil => unfold NonDetE.mapMEx; exact KVE.returnOk _
    | cons i is ih => unfold NonDetE.mapMEx; exact KVE.bind (hf i) fun _ => ih
  dsimp only
  split
  · refine KVE.bind (KVE.liftE (KV.bind (fun s hs x hx => ?_) fun _ => sc _)) fun _ => post _ _
    unfold NonDet.unless at hx
    split at hx
    · rw [pure_mem hx]; exact hs
    · exact mop _ s hs x hx
  · exact KVE.bind (loop _ (fun i => KVE.bind (KVE.liftE (mop _)) fun _ => KVE.bind (KVE.liftE (sc _)) fun _ => pp) _) fun _ => post _ _

/-- The retypes of an architecture object type. -/
def IsArchRt : Invocation → Prop
  | .invokeUntyped (.retype _ _ _ _ nt _ _ _) => ∃ a, nt = .archObject a
  | _ => False

/-- The precondition of an architecture retype in one state. -/
def ArchRtPre (aag : PASA L) (K : State DetExt → Prop) : Invocation → State DetExt → Prop
  | .invokeUntyped (.retype src r b rb nt sz slots dev) => fun s => UtOk aag (.retype src r b rb nt sz slots dev) ∧ PasRefined aag s ∧ s.archState.armCurrentVcpu = none ∧
      (r = true → RstPre aag K (.invokeUntyped (.retype src r b rb nt sz slots dev)) s)
  | _ => fun _ => False

/-- **The architecture retype arm of `performInvocation`**, with and without the reset. -/
theorem perf_archRetype (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (hcb3 : 3 ≤ resetChunkBits) (block call canDonate : Bool)
    {inv : Invocation} (h : IsArchRt inv) : PerfArm aag l (ArchRtPre aag K inv) (performInvocation block call canDonate inv) := by
  intro s t hI hA hs ht
  cases inv with
  | invokeUntyped i =>
    obtain ⟨⟨p, cref⟩, reset, base, rb, nt, sz, slots, dev⟩ := i
    obtain ⟨hok, ps, hv, hr⟩ := hs
    obtain ⟨-, pt, -, hr'⟩ := ht
    refine perfSeq_rr aag l (m := invokeUntyped (.retype (p, cref) reset base rb nt sz slots dev)) (fun x hx y hy => ?_)
    unfold invokeUntyped at hx hy
    dsimp only at hx hy
    cases reset
    · have w : (NonDetE.whenE ((false : Bool) = true) (resetUntypedCap (p, cref)) : PMonad DetExt Unit) = NonDetE.returnOk () := by
        unfold NonDetE.whenE
        rw [if_neg (by simp)]
        rfl
      rw [w] at hx hy
      have hx := bindE_ret hx
      have hy := bindE_ret hy
      exact liftE_rr (fun a ha b hb => ⟨rfl, retypeBody_rr_any aag l hI hA hok.1 hok.2 (CdtLab.ofPas ps ctx.wf) (CdtLab.ofPas pt ctx.wf) hv ha hb⟩)
        x hx y hy
    · have w : (NonDetE.whenE ((true : Bool) = true) (resetUntypedCap (p, cref)) : PMonad DetExt Unit) = resetUntypedCap (p, cref) := by
        unfold NonDetE.whenE
        rw [if_pos rfl]
      rw [w] at hx hy
      obtain ⟨-, hown, -, ks, d, b, z, f, hc, hg⟩ := hr rfl
      obtain ⟨-, -, -, -, d', b', z', f', hc', hg'⟩ := hr' rfl
      refine err_bind aag l (resetUntypedCap_rr aag l hI hA hok.1 (ctx.curSc _ ks)) (fun _ s1 t1 h1 g1 hI1 hA1 => ?_) x hx y hy
      have ps1 := (resetUntypedCap_step ps hown hc hg hcb3 h1).2
      have pt1 := (resetUntypedCap_step pt hown hc' hg' hcb3 g1).2
      have hv1 : s1.archState.armCurrentVcpu = none := resetUntypedCap_vcpu p cref s hv _ h1
      exact liftE_rr (fun a ha b hb => ⟨rfl, retypeBody_rr_any aag l hI1 hA1 hok.1 hok.2 (CdtLab.ofPas ps1 ctx.wf) (CdtLab.ofPas pt1 ctx.wf) hv1 ha hb⟩)
  | _ => exact h.elim

/-- `W` with the architecture retype's precondition. -/
def Warch (aag : PASA L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) : Invocation → State DetExt → Prop :=
  fun inv s => (IsArchRt inv → ArchRtPre aag K inv s) ∧ (¬ IsArchRt inv → W inv s)

/-- **`handleInvocation` respects the equivalence, with the architecture retypes** (`handleInvocation_rr5` at `W := Warch aag K W`). -/
theorem handleInvocation_rr6 (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) (hcb3 : 3 ≤ resetChunkBits)
    (hKe : ∀ σ, K σ → ∀ q r b g, capsOfState σ q = some (.endpointCap r b g) → aag.objAbs q.1 = aag.subject →
      aag.canRead r ∧ ∃ z, σ.kheap r = some (.endpoint z) ∧ CbInv aag r σ z.epQueue)
    (W : Invocation → State DetExt → Prop) (blocking calling canDonate firstPhase : Bool) (cptr : CapRef)
    (hW : ∀ inv, ¬ TopCov4 aag inv → ¬ IsRst inv → ¬ IsArchRt inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hR : DecRel aag s.curThread cptr s t)
    (hs : HiTopP aag K (TopPre4 aag K (Wrst aag K (Warch aag K W)) blocking calling canDonate) blocking calling canDonate firstPhase cptr s)
    (ht : HiTopP aag K (TopPre4 aag K (Wrst aag K (Warch aag K W)) blocking calling canDonate) blocking calling canDonate firstPhase cptr t) :
    ∀ x ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s).1,
      ∀ y ∈ ((handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) t).1,
        x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  refine handleInvocation_rr5 aag l ctx c hcb3 hKe (Warch aag K W) blocking calling canDonate firstPhase cptr (fun inv hn hr => ?_) hI hA hR hs ht
  intro s t hI hA hs ht
  by_cases h : IsArchRt inv
  · exact perf_archRetype aag l ctx hcb3 blocking calling canDonate h s t hI hA (hs.1 h) (ht.1 h)
  · exact hW inv hn hr h s t hI hA (hs.2 h) (ht.2 h)

end

end Fl4ProofsA64.P4
