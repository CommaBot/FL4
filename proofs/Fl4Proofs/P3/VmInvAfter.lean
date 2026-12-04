/-
P3 (line mmuAD, gen 42b82, the Architect's ruling item 3): **`handle_invocation` then `after_invocation` at
`VmEptState`, the preempted arm's `VmOrc` asked at the post-invocation state** (`VmEptState.handleInvocationE`,
`VmEptState.afterV`).

42b81's finding 7: P3/VmPreempt's `VmEptPre.preemptPathVFk` needs `VmOrc st on rc s1 σ1` at the PREEMPTED state of the
invocation; feeding it through FL4-outcome-dependent oracles (`onCoreEff st s0 s1`) would make
`VmEptState.handleInvocation`'s `hDisp` depend on FL4's own outcome. Here the oracles `on rc` are fixed parameters
(the entry's, those of `fl4KernelEntrySyscallVF on rc`), `hDisp` is asked at them, and `VmOrc` is asked only at the
preempted outcomes of the spec handler and their related FL4 states (`hO`), so the entry composes with
P3/VmFinish's `finishVF` at the same `on rc`.

* `VDispAt on rc Z s ar σ ct call bl don fp cptr`: `VmEptState.handleInvocation`'s `hDisp` with the front reads
  quantified (the reads' values and equations, then the looked-up slot / cap / extra caps).
* **`VmEptState.handleInvocationE`**: `VmEptState.handleInvocation` with the front reads discharged by
  XTopJointDispatch's `JAtZB.frontEx` (generalised in place from `JAtZ.frontEx`, 42b82, which is now its instance) and
  BufJ's `JAtZB.xferH`; post `HIPostVE` (`VmEptState.handleInvocation`'s, as a definition).
* **`VmEptState.afterV`**: `after_invocation` after it: not preempted, `(true, …)` with `VEAny` at the spec's
  `.ok` outcome; preempted, `(false, …)` with `VEAny` at an outcome of `preemptionPathVF on rc` of the spec's
  `.error` outcome (`VmEptPre.preemptPathVFk`, its `hnv` by P3/VmHiErr's `hiVF_err_nrvm`, its `hTU` from the
  platform's `hmax` / `htu`, its `VmOrc` from `hO`) — `InvAfterVE`.

Premises: the platform records of `VmEptState.handleInvocation` / `VmEptPre.preemptPathVFk` (existing [P]); `hDisp` and
`hO` are hypotheses here (named per-entry premises at P3/VmKEntry). No existing statement changed (`JAtZ.frontEx`
restated as `JAtZB.frontEx`'s instance, statement unchanged). New file.
-/
import Fl4Proofs.P3.JAtZV3VFront
import Fl4Proofs.P3.VmHandleTop
import Fl4Proofs.P3.VmPreempt
import Fl4Proofs.P3.VmHiErr
import Fl4Proofs.P3.XTopJointDispatch
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop)

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1 Fl4Proofs.P3.Endp

/-- `VmEptState.handleInvocation`'s `hDisp` with the front reads quantified (module docstring). -/
def VDispAtFor (scope : capability.Cap → Prop) (on rc : Fl4Spec.ObjRef → Bool) (Z : XSets) (s : S) (ar : A) (σ : Fl4Spec.State Unit) (ct : U64)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64) : Prop :=
  ∀ (info : msginfo.MessageInfo) (mi : Fl4Spec.MessageInfo) (buf : U64) (buffer : Option Fl4Spec.ObjRef)
    (r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault)
    (er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr))) (args : List Fl4Spec.Data),
    msg.msg_info st s ct = ok info → Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False) →
    msg.lookup_ipc_buffer st s false ct = ok buf →
    Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False) →
    ipc.lookup_extra_caps st s ct buf info = ok r2 →
    (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False) →
    Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False) →
    ∀ (sl : Fl4Spec.CslotPtr) (c : capability.Cap) (e : Aeneas.Std.Array obj.Slot 3#usize)
      (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)), (∃ p, sl.1 = p.bv ∧ Z.th p = some (.cnode sl.2.length)) →
      capAt (L.mem s) (cslotAddr sl) = ok c →
      Fl4Spec.getCap (Z := Unit) sl σ = ({(absCap c, σ)}, False) → r2 = .Ok e → er = .ok exs → scope c →
      syscall.decode_invocation st arI s ar info.label (msgLen info buf) (cslotAddr sl) c blocking is_call
        can_donate first_phase buf e ⦃ res =>
          let m := specDecV first_phase mi.miLabel args (Fl4Spec.toBl cptr.bv) sl c exs buffer
          VDispPostVE (L := L) arI AR MR on rc σ blocking is_call can_donate m s res ∨
            VDispReplyVE (L := L) arI (AR := AR) on rc σ blocking is_call can_donate m ct s res ⦄

/-- The full dispatcher post, assembled from native and VM/EPT producers. -/
abbrev VDispAt := VDispAtFor (L := L) arI AR MR (fun _ => True)

/-- The entry's native-cap decoder premise. -/
abbrev VDispNativeAt := VDispAtFor (L := L) arI AR MR Vs.NativeCap

set_option maxHeartbeats 4000000 in
/-- Decode the VCPU, EPT, assigned I/O and EPT-mapped frame caps outside `NativeCap`. -/
theorem VmEptState.dispatchAtNonNative [PlainStore st]
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hK : ARKeep arI AR) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hAT : P0.ArchTotal arI) (hAM : ARMask arI AR) (hVal : PortInValAt arI a σ)
    (on rc : Fl4Spec.ObjRef → Bool) {ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (call blk don fp : Bool) (cptr : U64) :
    VDispAtFor (L := L) arI AR MR (fun c => ¬ Vs.NativeCap c) on rc Z s a σ ct call blk don fp cptr := by
  intro info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hr he hN
  have B := J.1.1
  have hX := B.xferH
  obtain ⟨hlbl, hExtra⟩ := B.frontJ hX.1 hX.2.1 hct hinfo hmi hbuf hbufS hr2 her
  have heX := hExtra ex exs hr he
  rw [← hlbl]
  have hPl := B.xtop.rel.1
  obtain ⟨pc, hp, hpc⟩ := hsl
  rcases sl with ⟨sp, idx⟩
  dsimp only at hp hpc
  subst sp
  have hAs : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl hpc⟩
  have hV := B.vargs hct hinfo hmi hbuf hbufS hmrs
  have hv' : VArgs st s (L.curW s) buf (msgLen info buf) args := by
    have e : ct = L.curW s := ok_inj (hct.symm.trans (cur_thread_eq (L := L) s))
    exact e ▸ hV
  let words := args.map fun x => (⟨x⟩ : U64)
  have hmrs' : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(words.map UScalar.bv, σ)}, False) := by
    rw [show words.map UScalar.bv = args from zv_map_mk args]
    exact hmrs
  obtain ⟨hlen, hargs, -⟩ := B.argsJ hX.1 hX.2.1 hct hinfo hmi hbuf hbufS hmrs'
  have hd := VmEptState.decodeDisp arI (MR := MR) hRef hVA J hni on rc
  cases c <;> try exact (hN trivial).elim
  case Vcpu p =>
    have hcap := capV_of_capAt hc
    have hpv := J.1.2.extv.cap (cslotAddr (pc.bv, idx)) hAs.isSlot
    rw [hcap] at hpv
    exact hd.vcpu hK hSy hCap hAT hpv (capV_vcpu_canonical hcap) hct hRun blk call don fp
      (B.bufOut J.1.2.vm hct hbuf) ex args hV exs heX (Fl4Spec.toBl cptr.bv) (pc.bv, idx) buffer
  case Ept p level m asid va =>
    exact WP.spec_mono (hd.ept blk call don fp buf ex hpc rfl hc args hv' exs (ExtraOK.relS hPl heX) fp
      (Fl4Spec.toBl cptr.bv) buffer) fun _ h => Or.inl h
  case IoPort first last owner =>
    rw [← zv_map_mk args]
    exact hd.ioPort hAM hAT hct hRun hVal words hlen hargs (pc.bv, idx) hAs (capV_of_capAt hc)
      blk call don fp ex (Fl4Spec.toBl cptr.bv) exs buffer
  case Frame p sz rt dev m ep asid va =>
    have hmep : m = true ∧ ep = true := Classical.byContradiction hN
    obtain ⟨rfl, rfl⟩ := hmep
    by_cases hE : info.label = fl4_abi.label.X86PageMapEPT
    · have hEL : info.label.val = Fl4Spec.fl4PageMapEptLabel := by
        rw [hE]
        simp [fl4_abi.label.X86PageMapEPT, Fl4Spec.fl4PageMapEptLabel]
      exact WP.spec_mono (hd.frameEpt hEL blk call don fp buf ex hpc rfl hc args hv' exs (ExtraOK.relS hPl heX) fp
        (Fl4Spec.toBl cptr.bv) buffer) fun _ h => Or.inl h
    have hFL := frame_label info.label hE
    by_cases hu : info.label = fl4_abi.label.X86PageUnmap
    · exact WP.spec_mono (hd.frameUnmap hu blk call don fp buf ex hpc rfl hc args exs fp
        (Fl4Spec.toBl cptr.bv) buffer) fun _ h => Or.inl h
    by_cases hm : info.label = fl4_abi.label.X86PageMap
    · rw [hm]
      exact WP.spec_mono (hd.frameMapReject hct p rt asid va (msgLen info buf) buf sz dev blk call don fp
        (pc.bv, idx) ex args (Fl4Spec.toBl cptr.bv) exs buffer) fun _ h => Or.inl h
    by_cases hg : info.label = fl4_abi.label.X86PageGetAddress
    · exact WP.spec_mono (hd.frameGetAddr hct hRun hFL hg sz dev blk call don fp
        (pc.bv, idx) ex args (Fl4Spec.toBl cptr.bv) exs buffer) fun _ h => Or.inr h
    by_cases ht : info.label = fl4_abi.label.X86PageTestAndClearAccessed
    · rw [ht]
      exact WP.spec_mono (hd.frameTac hct hRun sz dev blk call don fp (pc.bv, idx) hAs (capV_of_capAt hc)
        ex args (Fl4Spec.toBl cptr.bv) exs buffer) fun _ h => Or.inr h
    by_cases hs : info.label = fl4_abi.label.X86PageDeriveSubframe
    · rw [hs, ← zv_map_mk args]
      exact WP.spec_mono (hd.frameDerive hpc hct hc words hlen hargs blk call don fp ex
        (Fl4Spec.toBl cptr.bv) exs (ExtraOK.vsExtra hPl heX) buffer) fun _ h => Or.inl h
    exact WP.spec_mono (hd.frameOther hct hFL hm hu hg ht hs p rt asid va (msgLen info buf) buf
      sz dev blk call don fp (pc.bv, idx) ex args (Fl4Spec.toBl cptr.bv) exs buffer) fun _ h => Or.inl h

set_option maxHeartbeats 4000000 in
/-- Assemble the invocation dispatcher from the native-cap premise and the VM/EPT producers. -/
theorem VmEptState.dispatchAt [PlainStore st]
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (hRef : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    (hK : ARKeep arI AR) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hAT : P0.ArchTotal arI) (hAM : ARMask arI AR) (hVal : PortInValAt arI a σ)
    (on rc : Fl4Spec.ObjRef → Bool) {ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (call blk don fp : Bool) (cptr : U64)
    (hNative : VDispNativeAt (L := L) arI AR MR on rc Z s a σ ct call blk don fp cptr) :
    VDispAt (L := L) arI AR MR on rc Z s a σ ct call blk don fp cptr := by
  intro info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hr he _
  by_cases hN : Vs.NativeCap c
  · exact hNative info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hr he hN
  exact (J.dispatchAtNonNative arI AR MR hni hRef hVA hK hSy hCap hAT hAM hVal on rc hct hRun call blk don fp cptr)
    info mi buf buffer r2 er args hinfo hmi hbuf hbufS hr2 her hmrs sl c ex exs hsl hc hcs hr he hN

/-- `VmEptState.handleInvocation`'s post. -/
def HIPostVE (on rc : Fl4Spec.ObjRef → Bool) (σ : Fl4Spec.State Unit) (is_call blocking can_donate first_phase : Bool)
    (cptr : U64) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∃ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true is_call blocking can_donate
      first_phase (Fl4Spec.toBl cptr.bv)).run σ).1,
    ((res.1 = .Ok () ∧ y.1 = .ok ()) ∨ (res.1 = .Err .Preempted ∧ y.1 = .error ())) ∧
    RelTopM (L := L) res.2.1 y.2 ∧
    (if res.1 = .Err .Preempted then
      ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR res.2.1 res.2.2 y.2
    else VEAny (L := L) arI AR res.2.1 res.2.2 y.2)

/-- **`after_invocation`'s post** (module docstring) after an invocation `m` from `σ`. -/
def InvAfterVE (on rc : Fl4Spec.ObjRef → Bool) (m : Fl4Spec.PMonad Unit Unit) (σ : Fl4Spec.State Unit)
    (r : Bool × S × A) : Prop :=
  ∃ y ∈ (m.run σ).1,
    (r.1 = true ∧ y.1 = .ok () ∧ VEAny (L := L) arI AR r.2.1 r.2.2 y.2) ∨
    (r.1 = false ∧ y.1 = .error () ∧
      ∃ z ∈ (Fl4Spec.preemptionPathVF (Z := Unit) on rc y.2).1, VEAny (L := L) arI AR r.2.1 r.2.2 z.2)

variable {arI AR MR}

/-- **`VmEptState.handleInvocation` with the front reads discharged** (module docstring). -/
theorem VmEptState.handleInvocationE (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) (on rc : Fl4Spec.ObjRef → Bool)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64)
    (hD : VDispAt (L := L) arI AR MR on rc Z s ar σ ct is_call blocking can_donate first_phase cptr) :
    syscall.handle_invocation st arI s ar is_call blocking can_donate first_phase cptr ⦃ res =>
      HIPostVE (L := L) arI AR MR on rc σ is_call blocking can_donate first_phase cptr res ⦄ := by
  have hB := JAtZB.xferH (J := J.1.1)
  obtain ⟨info, mi, buf, buffer, r2, er, argsU, h1, h2, h3, h4, h5, h6, h7⟩ :=
    JAtZB.frontEx arI J.1.1 hB.1 hB.2.1 hct
  exact J.handleInvocation arI hAK hA hnd hM hPA on rc hni hct hnq hvfh is_call blocking can_donate first_phase
    cptr info h1 mi h2 buf h3 buffer h4 r2 h5 er h6 _ h7
    (fun sl c e exs hsl hc hsc h2e hre => hD info mi buf buffer r2 er _ h1 h2 h3 h4 h5 h6 h7 sl c e exs hsl hc hsc h2e hre trivial)

set_option maxHeartbeats 4000000 in
/-- **`after_invocation` after `VmEptState.handleInvocationE`** (module docstring): `VmOrc` asked at the preempted
outcomes only (`hO`). -/
theorem VmEptState.afterV (hARI : ARIface arI AR) (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hMK : MRKeep arI MR)
    (hPA : PPPlatA arI AR) (hIA : IrqPlatA arI AR)
    (hmrt : ∀ a : A, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    {on rc : Fl4Spec.ObjRef → Bool} {σ : Fl4Spec.State Unit} {is_call blocking can_donate first_phase : Bool}
    {cptr : U64} {res : core.result.Result Unit error.Exc × S × A}
    (h : HIPostVE (L := L) arI AR MR on rc σ is_call blocking can_donate first_phase cptr res)
    (hO : ∀ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true is_call blocking can_donate first_phase
        (Fl4Spec.toBl cptr.bv)).run σ).1, y.1 = .error () →
      ∀ (s1 : S) (a1 : A), (∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s1 a1 y.2) →
        VmOrc st on rc s1 y.2) :
    syscall.after_invocation st arI res.2.1 res.2.2 res.1 ⦃ r =>
      InvAfterVE (L := L) arI AR on rc (Fl4Spec.fl4HandleInvocationVF (Z := Unit) on rc true is_call blocking
        can_donate first_phase (Fl4Spec.toBl cptr.bv)) σ r ⦄ := by
  obtain ⟨y, hy, hres, -, hX⟩ := h
  rcases hres with ⟨h1, hy1⟩ | ⟨h1, hy1⟩
  · rw [if_neg (by rw [h1]; intro e; cases e)] at hX
    rw [h1]
    unfold syscall.after_invocation
    rw [WP.spec_ok]
    exact ⟨y, hy, Or.inl ⟨rfl, hy1, hX⟩⟩
  · rw [if_pos h1] at hX
    obtain ⟨V, X, XL, hP⟩ := hX
    rw [h1]
    refine WP.spec_mono (hP.preemptPathVFk hARI hAT hVA hARI.toARKeep hnd hM hMK hPA hIA hmrt
      (fun _ => hiVF_err_nrvm on rc hy hy1) (fun _ => ⟨hmax, htu⟩) (hO y hy hy1 _ _ ⟨V, X, XL, hP⟩) .Preempted) ?_
    rintro r ⟨hr1, z, hz, ⟨Z', H', Cs', Ac', Lst', D', J'⟩, -, -⟩
    exact ⟨y, hy, Or.inr ⟨hr1, hy1, z, hz, V, X, XL, Z', H', Cs', Ac', Lst', D', J'⟩⟩

end

end

end Fl4Proofs.P3
