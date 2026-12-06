import L4vRefX64.Equiv.ArchDecode

namespace L4vRefX64.Equiv.InvocationDecode

open L4vRefX64.Prim L4vRefX64.Spec L4vRefX64.Rel
open L4vRefX64.Equiv.Decode L4vRefX64.Equiv.ArchDecode L4vRefX64.Equiv.Machine
open Fl4Spec Classical

noncomputable section

variable {RestRel : MachineTypes.machine_state_rest → MachineStateRest → Prop}
variable {ZH ZL : Type} [Nonempty ZH] [Deterministic_A.state_ext_class ZH] [StateExt ZL]
variable [ser : StateExtRel RestRel ZH ZL]

local notation "SR" => StateRel RestRel ser.exstRel

/-- l4v: Decode_A.decode_invocation, with the checked FL4 decoder deltas. -/
def decode_invocation_p (huge firstPhase : Bool) (label : Data) (args : List Data)
    (slot : CslotPtr) (cap : Structures_A.cap) (excaps : List (Structures_A.cap × CslotPtr)) :
    HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error Invocations_A.invocation) :=
  let extra := excaps.map Prod.fst
  let invalid := holThrowError (.InvalidCapability 0)
  match cap with
  | .EndpointCap ptr badge rights =>
    holIf (holMember CapRights_A.AllowSend rights)
      (holReturnOk (.InvokeEndpoint ptr badge (holMember .AllowGrant rights) (holMember .AllowGrantReply rights)))
      invalid
  | .NotificationCap ptr badge rights =>
    holIf (holMember CapRights_A.AllowSend rights) (holReturnOk (.InvokeNotification ptr badge)) invalid
  | .ReplyCap ptr rights =>
    holReturnOk (.InvokeReply ptr (holMember .AllowGrant rights))
  | .IRQControlCap => holLiftME .InvokeIRQControl (decode_irq_control_invocation_p label args slot extra)
  | .IRQHandlerCap irq => holLiftME .InvokeIRQHandler (decode_irq_handler_invocation_p label irq excaps)
  | .ThreadCap _ =>
    holIf firstPhase invalid (holLiftME .InvokeTCB (decode_tcb_invocation_p label args cap slot excaps))
  | .DomainCap => holIf firstPhase invalid (holLiftME .InvokeDomain (decode_domain_invocation_p label args excaps))
  | .SchedContextCap sc _ =>
    holIf firstPhase invalid (holLiftME .InvokeSchedContext (decode_sched_context_invocation_p label sc extra))
  | .SchedControlCap =>
    holIf firstPhase invalid (holLiftME .InvokeSchedControl (decode_sched_control_invocation_flags_p label args extra))
  | .CNodeCap .. =>
    holIf firstPhase invalid (holLiftME .InvokeCNode (decode_cnode_invocation_p label args cap extra))
  | .UntypedCap .. => holLiftME .InvokeUntyped (decode_untyped_invocation_p label args slot cap extra)
  | .ArchObjectCap arch => holLiftME .InvokeArchObject (arch_decode_invocation_p huge label args slot arch excaps)
  | _ => invalid

/-- [P] Retype uses shared object numbers and ASID-bearing decoder arguments use the common width. -/
structure BaseDecodeInputs (cap : Structures_A.cap) (args : List Data)
    (caps : List (Structures_A.cap × CslotPtr)) : Prop where
  rootCaps : RootCapsInBaseRange caps
  poolCap : ∀ ptr base, cap = .ArchObjectCap (.ASIDPoolCap ptr base) → BaseAsid base
  objectCode : ∀ dev ptr size free, cap = .UntypedCap dev ptr size free → 6 ≤ args.length →
    (holNth args 0 : Data).toNat < 14 ∨ 18 < (holNth args 0 : Data).toNat

private theorem rightMember_eq (right : CapRights_A.rights) (rights : Set CapRights_A.rights) :
    holMember right rights = decide (embRights right ∈ embRightsSet rights) := by
  apply Bool.eq_iff_iff.mpr
  rw [holMember_eq_true, decide_eq_true_eq, embRightsSet_mem]

private theorem decide_irrel {p : Prop} (a b : Decidable p) : @decide p a = @decide p b :=
  congrArg (fun d => @decide p d) (Subsingleton.elim a b)

private theorem liftInvocation_step {αH αL : Type} {embed : αH → αL}
    {ctorH : αH → Invocations_A.invocation} {ctorL : αL → Invocation}
    {mH : HolNonDet (Structures_A.state ZH) (Sum ExceptionTypes_A.syscall_error αH)}
    {mL : SEMonad ZL αL} {sH : Structures_A.state ZH} {sL : State ZL}
    (heq : ∀ x, embInvocation (ctorH x) = ctorL (embed x))
    (hm : MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embed)) (mH sH) (mL.run sL)) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embInvocation))
      (holLiftME ctorH mH sH) ((NonDetE.liftME ctorL mL).run sL) := by
  unfold holLiftME NonDetE.liftME
  refine mrelStep_bindE_mem hm fun aH aL ha tH tL ht _ => ?_
  subst ha
  exact mrele_returnOk (Ra := FunRel embInvocation) (heq aH).symm tH tL ht

/-- [P] The decoder admits native base carriers and the guarded invocation inputs. -/
theorem patched_decodeInvocation_equiv (hc : ConfigRel) (ho : OpaqueRel RestRel)
    (firstPhase : Bool) (label : Data) (args : List Data) (capIndex : CapRef)
    (slot : CslotPtr) (cap : Structures_A.cap) (caps : List (Structures_A.cap × CslotPtr))
    (buffer : Option ObjRef) {sH : Structures_A.state ZH} {sL : State ZL} (hs : SR sH sL)
    (hb : BaseCarriers sL) (hi : BaseDecodeInputs cap args caps) :
    MRelStep SR (SumExceptRel (FunRel embSyscallError) (FunRel embInvocation))
      (decode_invocation_p sL.archState.x64Plat.hugePages firstPhase label args slot cap caps sH)
      ((Fl4Spec.decodeInvocation firstPhase label args capIndex slot (embCap cap)
        (caps.map fun (c, s) => (embCap c, s)) buffer).run sL) := by
  have hmap : ((caps.map Prod.fst).map embCap) =
      (caps.map fun p => (embCap p.1, p.2)).map Prod.fst := by simp [List.map_map, Function.comp_def]
  cases cap with
  | EndpointCap ptr badge rights =>
    exact (mrele_if (Re := FunRel embSyscallError) (Ra := FunRel embInvocation)
      (by rw [rightMember_eq, decide_eq_true_eq]; rfl) (fun _ =>
        mrele_returnOk (by
          simp [FunRel, embInvocation, rightMember_eq, embRights]
          exact ⟨decide_irrel _ _, decide_irrel _ _⟩))
      (fun _ => mrele_throwError rfl)) sH sL hs
  | NotificationCap ptr badge rights =>
    exact (mrele_if (Re := FunRel embSyscallError) (Ra := FunRel embInvocation)
      (by rw [rightMember_eq, decide_eq_true_eq]; rfl) (fun _ => mrele_returnOk rfl)
      (fun _ => mrele_throwError rfl)) sH sL hs
  | ReplyCap ptr rights =>
    exact mrele_returnOk (Re := FunRel embSyscallError) (Ra := FunRel embInvocation)
      (by
        simp [FunRel, embInvocation, rightMember_eq, embRights]
        exact decide_irrel _ _) sH sL hs
  | IRQControlCap =>
    have hd := patched_decodeIrqControlInvocation_equiv label args slot (caps.map Prod.fst) sH sL hs
    rw [hmap] at hd
    exact liftInvocation_step (fun _ => rfl) hd
  | IRQHandlerCap irq =>
    exact liftInvocation_step (fun _ => rfl)
      (patched_decodeIrqHandlerInvocation_equiv label irq caps sH sL hs)
  | ThreadCap ptr =>
    cases firstPhase
    · exact liftInvocation_step (fun _ => rfl)
        (patched_decodeTcbInvocation_equiv label args ptr slot caps sH sL hs)
    · exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
  | DomainCap =>
    cases firstPhase
    · exact liftInvocation_step (fun _ => rfl) (decodeDomainInvocation_equiv hc label args caps sH sL hs)
    · exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
  | SchedContextCap ptr size =>
    cases firstPhase
    · have hd := decodeSchedContextInvocation_equiv label ptr (caps.map Prod.fst) sH sL hs
      rw [hmap] at hd
      exact liftInvocation_step (fun _ => rfl) hd
    · exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
  | SchedControlCap =>
    cases firstPhase
    · have hd := decodeSchedControlInvocationFlags_equiv ho label args (caps.map Prod.fst) sH sL hs
      rw [hmap] at hd
      exact liftInvocation_step (fun _ => rfl) hd
    · exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
  | CNodeCap ptr bits guard =>
    cases firstPhase
    · have hd := patched_decodeCnodeInvocation_equiv label args (.CNodeCap ptr bits guard)
        (caps.map Prod.fst) sH sL hs
      rw [hmap] at hd
      exact liftInvocation_step (fun _ => rfl) hd
    · exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs
  | UntypedCap dev ptr size free =>
    have hd := patched_decodeUntypedInvocation_equiv hc label args slot dev ptr size free
      (caps.map Prod.fst) (hi.objectCode dev ptr size free rfl) sH sL hs
    rw [hmap] at hd
    exact liftInvocation_step (fun _ => rfl) hd
  | ArchObjectCap arch =>
    exact liftInvocation_step (fun _ => rfl)
      (patched_archDecodeInvocation_equiv label args capIndex slot arch caps hs hb hi.rootCaps
        (fun ptr base h => hi.poolCap ptr base (congrArg Structures_A.cap.ArchObjectCap h)))
  | _ => exact mrele_throwError (Re := FunRel embSyscallError) rfl sH sL hs

end

end L4vRefX64.Equiv.InvocationDecode
