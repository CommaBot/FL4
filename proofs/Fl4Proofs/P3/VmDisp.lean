/-
P3 (line mmuAD, gen 42b65, the Architect's ruling 10:35Z, option (a)): **one dispatcher post for every VM-side arm
at `VmEptState`** — FL4's `syscall::decode_invocation` against the extended decoder `fl4DecodeInvocationV`, the
spec's restart, then the extended perform `fl4PerformInvocationVF`, in HandleTopX's `TopPostDMX` shape (so a later
`handle_invocation` at the record consumes it without reshaping).

* **`VEAny`**: some `VmEptState` (every set existential) at FL4's state and the spec's.
* **`VDispPostVE`** [definition]: either FL4 returned an error with its store unchanged, the decoder's single
  outcome is a related error (`ErrRel`) and `VEAny` holds at the decode's states (`TopPostDMX`'s first arm), or the
  decoder decodes `inv` (`DecOut`), the spec restarts the caller (single outcome `σ1`), and an outcome `y` of
  `fl4PerformInvocationVF onCore remoteCur blk call don inv` from `σ1` is either `.ok []` with FL4 `Ok ()` and
  `VEAny`, or `.error ()` with FL4 `Preempted` and `VmEptPre` (`TopPostDMX`'s second arm with `X` = `VEAny` and the
  preempted state's `VmEptPre`; the CSpace relation is inside `VmEptState`).
* Lifts of the existing posts: **`CnAllPostVE.toDisp`** (P3/VmCnodeCp; `MRV` dropped), **`EptInvPost.toDisp`**
  (P3/EptDecVm; the restart split off the combined `setThreadState >>= performEptInvocation` by
  `VmEptState.restartK`, so it takes `Entered σ`), **`SetEptDecPost.toDisp`** (P3/EptSetRootDec).
* **`decV_untyped_run`** (spec only): on an untyped cap `fl4DecodeInvocationV`'s single outcome is
  `fl4DecodeUntypedInvocationV`'s, mapped to `.base (.invokeUntyped _)` (both gate outcomes).
* **`VmEptState.decodeUtDisp`**: P3/RetVmUtDec's `VmEptState.decodeUt` lifted to `syscall::decode_invocation`
  (P3/VirtUtGate's `decode_invocation_untyped_eq`), post `VDispPostVE` (`UPost` / `VmUtPost` through
  `decV_untyped_run`).
* **`VDispAll`** [definition] / **`VmEptState.decodeDisp`**: every existing `VmEptState` decode top in
  `VDispPostVE`'s form, one field per arm, each with that top's own hypotheses: `cnode` (labels 25–32,
  `VmEptState.cnodeDecodeAll`), `ept` (`eptDecode`), `frameEpt` (`frameEptDecode`), `frameUnmap`
  (`frameUnmapDecode`), `pool` (`poolAssignDecode`), `setEpt` (`decodeSetEpt`), `ut` (`decodeUtDisp`). Shared:
  `J`, `Entered σ`, `ArchRefines arI AR` [P], `ZvVirtAgree arI` [P].

* Gen 42b84 adds the VCPU, owned I/O-port and EPT-mapped frame arms to `VDispAll`. The
  VCPU decoder runs at `VmEptState` with its existing binding and stale-owner semantics.
  The reply-producing routes use `VDispReplyVE` for replies sent inside the decoder.
  The other EPT-mapped frame labels use the native get-address, accessed-bit and
  subframe implementations, the invalid-capability result for native map, and the
  illegal-operation result for unsupported labels.

Premises: each field uses its source top's hypotheses. The host caller's
`ZvCtRun` is the existing syscall entry scope. The I/O-port arms use the existing
`ARMask` and `PortInValAt` platform facts.
-/
import Fl4Proofs.P3.VmCnodeAll
import Fl4Proofs.P3.EptDecVm
import Fl4Proofs.P3.EptSetRootDec
import Fl4Proofs.P3.RetVmUtDec
import Fl4Proofs.P3.VmVcpuDec
import Fl4Proofs.P3.JAtZV3HiTop
import Fl4Proofs.P3.HandleTopG
import Fl4Proofs.P3.XTopJointBudgetF
import Fl4Proofs.P3.XTopJointVsSub
import Fl4Proofs.P3.XTopJointReadFpu
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **Some `VmEptState`** at FL4's state and the spec's (module docstring). -/
def VEAny (AR : A → Fl4Spec.Cr3 → Prop) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop :=
  ∃ (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap) (Cs Ac : Set U64) (Lst : U64 → List U64)
    (D : Set U64), VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ

/-- **The VM-side dispatcher post** (module docstring): `TopPostDMX` over `fl4DecodeInvocationV` /
`fl4PerformInvocationVF` with `VEAny`, and `VmEptPre` after a preemption. -/
def VDispPostVE (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop)
    (onCore remoteCur : Fl4Spec.ObjRef → Bool) (σ : Fl4Spec.State Unit) (blk call don : Bool)
    (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV) (s : S) (res : core.result.Result Unit error.Exc × S × A) :
    Prop :=
  (∃ e, res.1 = .Err e ∧ res.2.1 = s ∧ (∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∧
    VEAny (L := L) arI AR res.2.1 res.2.2 σ) ∨
  (∃ inv, DecOut m σ inv ∧ ∃ σ1,
    Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ y ∈ ((Fl4Spec.fl4PerformInvocationVF (Z := Unit) onCore remoteCur blk call don inv).run σ1).1,
      (res.1 = .Ok () ∧ y.1 = .ok [] ∧ VEAny (L := L) arI AR res.2.1 res.2.2 y.2) ∨
      (res.1 = .Err .Preempted ∧ y.1 = .error () ∧
        ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR res.2.1 res.2.2 y.2))

theorem VmEptState.any {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) : VEAny (L := L) arI AR s a σ :=
  ⟨V, X, XL, Z, H, Cs, Ac, Lst, D, J⟩

/-- An invocation whose perform is `M; returnOk []`: an `Ok` outcome of `M` gives `.ok []`. -/
theorem perfNil_ok {M : Fl4Spec.PMonad Unit Unit} {σ1 σ' : Fl4Spec.State Unit}
    (h : (.ok (), σ') ∈ (M.run σ1).1) :
    ((.ok [], σ') : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
      ((M >>= fun _ => Fl4Spec.NonDetE.returnOk ([] : List Fl4Spec.Data)).run σ1).1 :=
  mem_bindE_ok h rfl

/-- A preempted outcome of `M` is one of `M; returnOk []`. -/
theorem perfNil_err {M : Fl4Spec.PMonad Unit Unit} {σ1 σ' : Fl4Spec.State Unit}
    (h : (.error (), σ') ∈ (M.run σ1).1) :
    ((.error (), σ') : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
      ((M >>= fun _ => Fl4Spec.NonDetE.returnOk ([] : List Fl4Spec.Data)).run σ1).1 :=
  mem_bindE_err h

/-- **The CNode post gives the dispatcher post** (module docstring; `MRV` dropped). -/
theorem CnAllPostVE.toDisp {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {res : core.result.Result Unit error.Exc × S × A}
    (h : CnAllPostVE (L := L) arI AR MR Z H Cs σ m s a res) (onCore remoteCur : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool) : VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don m s res := by
  rcases h with ⟨e, e', rfl, he, hm⟩ | ⟨inv, σ1, hd, hst, σ', G', hr, -, hW⟩
  · exact Or.inl ⟨e, rfl, rfl, ⟨e', hm, he⟩, J.any arI⟩
  · refine Or.inr ⟨_, hd, σ1, hst, ?_⟩
    rcases hr with ⟨h1, hy⟩ | ⟨h1, hy⟩
    · rw [h1] at hW
      obtain ⟨⟨V', X', XL', Vv, Ac', Lst', D', hJ⟩, -⟩ := hW
      exact ⟨_, perfNil_ok hy, Or.inl ⟨h1, rfl, hJ.any arI⟩⟩
    · rw [h1] at hW
      obtain ⟨V', X', XL', hP⟩ := hW
      exact ⟨_, perfNil_err hy, Or.inr ⟨h1, rfl, V', X', XL', hP⟩⟩

/-- **The EPT post gives the dispatcher post** (module docstring). -/
theorem EptInvPost.toDisp {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {res : core.result.Result Unit error.Exc × S × A}
    (h : EptInvPost (L := L) arI V X XL AR Z H Cs Ac D σ m s a res) (onCore remoteCur : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool) : VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don m s res := by
  rcases h with ⟨e, e', rfl, he, hm⟩ | ⟨h1, inv, σ', hd, hb, Lst', hJ⟩
  · exact Or.inl ⟨e, rfl, rfl, ⟨e', hm, he⟩, J.any arI⟩
  · obtain ⟨-, σ1, -, -, -, -, -, hst, -⟩ := J.restartK hni
    have hy : ∃ x ∈ (Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ).1,
        ((), σ') ∈ (Fl4Spec.performEptInvocation (Z := Unit) inv x.2).1 := by
      have : ((), σ') ∈ ((Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart >>= fun _ =>
          Fl4Spec.performEptInvocation (Z := Unit) inv) σ).1 := by rw [hb]; rfl
      exact this
    obtain ⟨x, hx, hpx⟩ := hy
    rw [hst] at hx
    obtain rfl : x = ((), σ1) := hx
    refine Or.inr ⟨_, hd, σ1, hst, (.ok [], σ'), ?_, Or.inl ⟨h1, rfl, hJ.any arI⟩⟩
    show ((.ok [], σ') : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit) ∈
      ((Fl4Spec.NonDetE.liftE (do Fl4Spec.performEptInvocation (Z := Unit) inv; return ([] : List Fl4Spec.Data))).run
        σ1).1
    exact mem_liftE (x := (([] : List Fl4Spec.Data), σ')) (mem_bind_nd hpx rfl)

/-- **The SetEPTRoot post gives the dispatcher post** (module docstring). -/
theorem SetEptDecPost.toDisp {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {p : U64}
    {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {res : core.result.Result Unit error.Exc × S × A}
    (h : SetEptDecPost (L := L) arI V X XL AR Z H Cs σ s a p m res) (onCore remoteCur : Fl4Spec.ObjRef → Bool)
    (blk call don : Bool) : VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don m s res := by
  rcases h with ⟨e, rfl, e', hm, he⟩ | ⟨ps, idxs, c, -, hm, h1, σ1, σ3, G', Ac', Lst', D', hst, hy, hJ, -⟩
  · exact Or.inl ⟨e, rfl, rfl, ⟨e', hm, he⟩, J.any arI⟩
  · exact Or.inr ⟨_, DecOut.of_eq hm, σ1, hst, _, perfNil_ok hy, Or.inl ⟨h1, rfl, hJ.any arI⟩⟩

end

section
open Notif Endp Ipc Classical

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
  {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- The dispatcher post for a reply written within the decoder. -/
abbrev VDispReplyVE (arI : machine.Arch A) {AR : A → Fl4Spec.Cr3 → Prop} (on rc : Fl4Spec.ObjRef → Bool) (σ : Fl4Spec.State Unit) (blk call don : Bool)
    (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV) (ct : U64) (s : S)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  TopPostRMXG (L := L) (Fl4Spec.fl4PerformInvocationVF on rc) (VEAny (L := L) arI AR)
    σ blk call don m ct s res

private theorem VmEptState.replyTailPost
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x))
    (hrun : x.tcbState = .running) (hcur : σ.curThread = ct.bv) (call : Bool) (ms : List Fl4Spec.Data)
    (hlen : ms.length ≤ Fl4Spec.msgMaxLength) {s' : S} {Lst' : U64 → List U64}
    (B : VmBaseF (L := L) arI s σ V AR Z H Cs Ac Lst' D s' a
      (stsAct (updK (if call then replyState σ ct.bv x ms else σ) ct.bv
        (.tcb { (if call then replyTcbB x (ipcBufOf true x) ms else x) with
          tcbState := .running })) ct.bv)) :
    L.mem s' (stA ct) ≠ sched.TS_RESTART ∧
    ∃ z ∈ (specTail call ct.bv ms (zcR ct.bv σ)).1, RelTopM (L := L) s' z.2 ∧
      VEAny (L := L) arI AR s' a z.2 := by
  let x' := { (if call then replyTcbB x (ipcBufOf true x) ms else x) with tcbState := .running }
  let σ' := stsAct (updK (if call then replyState σ ct.bv x ms else σ) ct.bv (.tcb x')) ct.bv
  have hk' : σ'.kheap ct.bv = some (.tcb x') := by
    simp only [σ', stsAct_kheap, updK_kheap, Function.update_self]
  have J' : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst' D s' a σ' := by
    refine J.ofFBind B (fun v _ old new ho hn => ?_)
    by_cases hv : v.bv = ct.bv
    · rw [hv, hk] at ho
      cases ho
    · have hs : σ'.kheap v.bv = σ.kheap v.bv := by
        simp only [σ', stsAct_kheap, updK_kheap, Function.update_of_ne hv]
        cases call
        · rfl
        · exact replyStateB_kheap_ne σ ct.bv x (ipcBufOf true x) ms hv
      rw [hs] at hn
      exact VcpuBindingKeep.refl σ v old new ho hn
  have hz : ((), σ') ∈ (specTail call ct.bv ms (zcR ct.bv σ)).1 := by
    rw [zc_tail hk hrun hcur call ms hlen (fun p hp z hz => J.1.1.bufFrames hct hk p hp z.1 (mrPairs_lt hz))]
    exact Set.mem_singleton _
  exact ⟨J'.1.1.notRestart hct hk' (by intro h; cases h), ((), σ'), hz, J'.1.1.xtop.relTop, J'.any arI⟩

set_option maxHeartbeats 4000000 in
private theorem VmEptState.replyWsTailPost
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (hct : ct ∈ Z.T) {x : Fl4Spec.Tcb} (hk : σ.kheap ct.bv = some (.tcb x))
    (hrun : x.tcbState = .running) (hcur : σ.curThread = ct.bv) (call : Bool) (ws : List U64)
    (hlen : (ws.map (·.bv)).length ≤ Fl4Spec.msgMaxLength) {s' : S}
    (hs : vcpuReplyWs st s ct call ws = ok s') :
    L.mem s' (stA ct) ≠ sched.TS_RESTART ∧
    ∃ z ∈ (specTail call ct.bv (ws.map (·.bv)) (zcR ct.bv σ)).1,
      RelTopM (L := L) s' z.2 ∧ VEAny (L := L) arI AR s' a z.2 := by
  let ms : List Fl4Spec.Data := ws.map (fun w => w.bv)
  let σ1 := stsAct (updK (if call then replyState σ ct.bv x ms else σ) ct.bv
    (.tcb { (if call then replyTcbB x (ipcBufOf true x) ms else x) with tcbState := .running })) ct.bv
  let Q (r : S) := ∃ Lst' : U64 → List U64,
    VmBaseF (L := L) arI s σ V AR Z H Cs Ac Lst' D r a σ1
  have hl : ws.length ≤ 120 := by
    have hm : (ws.map (fun w : U64 => w.bv)).length ≤ 120 := hlen
    simpa only [List.length_map] using hm
  have hR : vcpuReplyWs st s ct call ws ⦃ Q ⦄ :=
    VmBaseF.replyWsRun3 (sA := s) (σA := σ) J.toF hct hk hrun call ws hl
  obtain ⟨Lst', B⟩ : Q s' := spec_ok_post (P := Q) hR hs
  exact VmEptState.replyTailPost (s' := s') (Lst' := Lst') J hct hk hrun hcur call ms hlen B

set_option maxHeartbeats 4000000 in
/-- Lift both VCPU decoder tails to the VM/EPT dispatcher posts. -/
theorem VmEptState.vcpuDisp (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hK : ARKeep arI AR) (hSy : ZvSyncKeep arI AR) (hVA : ZvVirtAgree arI)
    (hCap : ∀ a', VirtSanEq.CapAgree arI a') (hAT : P0.ArchTotal arI)
    {p lbl len buf ct : U64} (hp : p ∈ V) (hcan : Canonical p)
    (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (blk call don fp : Bool) (hbuf : BufOut V buf) (ex : Array obj.Slot 3#usize)
    (args : List Fl4Spec.Data) (hargs : VArgs st s ct buf len args)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (he : ExtraOK Z.th (L.mem s) ex ec)
    (on rc : Fl4Spec.ObjRef → Bool) (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Vcpu p) blk call don fp buf ex ⦃ res =>
      let m := specDecV fp lbl.bv args ci sl (.Vcpu p) ec buffer
      VDispPostVE (L := L) arI AR MR on rc σ blk call don m s res ∨
        VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don m ct s res ⦄ := by
  have B := J.1.1
  obtain ⟨hcur, -, -⟩ := B.curEq hct
  obtain ⟨htcb, x, hk⟩ := B.xtop.curTcb hcur
  have ht : ct ∈ Z.T := B.thT ct htcb
  have hrun := hRun x hk
  have hsl := exAt_idx0 ex
  obtain ⟨b, hbn, -⟩ := P1.spec_ex_fd (P0.obj.Slot.is_null.p0 (Ipc.exAt ex 0))
  have hex := ExtraOK.vcaps B.xtop.rel.1 he hsl hbn
  have hslot := fun hb : b = false => ExtraOK.eioSlot B.xtop.rel.1 he (Ipc.exAt ex 0) hsl (hb ▸ hbn)
  have hcap : b = false → obj.Slot.cap st (Ipc.exAt ex 0) s = ok (capV (L.mem s) (Ipc.exAt ex 0)) := by
    intro hb
    rw [slot_cap_eq, capAt_capV]
  have hth : b = false → ∀ t, capV (L.mem s) (Ipc.exAt ex 0) = .Thread t → Z.th t = some .tcb := by
    intro hb t h
    obtain ⟨pc, r, idx, hpc, hidx, e⟩ := hslot hb
    have Hs : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
    have hs : IsSlot Z.th (Ipc.exAt ex 0) := by rw [e]; exact Hs.isSlot
    exact B.thrCap hs t h
  rw [VirtDispVcpu.decode_invocation_vcpu_eq arI]
  refine WP.spec_mono (J.vcpuDecodeJ hK hSy hVA hCap hAT hp hcan call hbuf ex hsl hbn hcap hslot hth) ?_
  rintro res ⟨ct', hct', hPost⟩
  have hctEq : ct' = ct := ok_inj (hct'.symm.trans hct)
  subst ct'
  rcases hPost args ec hargs hex with ⟨e, e', hr, he', hm, hs, J'⟩ |
    ⟨inv, rep, s', σ', Ac', Lst', hr, hm, hperf, J', hTail⟩
  · exact Or.inl (Or.inl ⟨e, hr, hs, ⟨e', VirtDispVcpu.decV_err hm, Or.inl he'⟩, hs.symm ▸ J'.any arI⟩)
  · have hde := VirtDispVcpu.decV_ok (fp := fp) (ci := ci) (slot := sl) (buffer := buffer) hm
    have hkc : σ.kheap σ.curThread = some (.tcb x) := by rw [hcur]; exact hk
    have hsl5 : ∀ v lo hi a sl', inv = .enableIoPort v lo hi a sl' → sl'.1 ≠ σ.curThread := by
      rintro v lo hi a sl' rfl
      have hd := zv_dec_eio_slot (zv_decV_mem hde)
      obtain ⟨c0, rest, hec⟩ := hd
      cases b
      · obtain ⟨csl, rest', ee, hAs, haa⟩ := hex.2 rfl
        obtain ⟨pc, r, idx, hpc, hidx, hps⟩ := hslot rfl
        rw [hec] at ee
        obtain rfl : sl' = csl := congrArg Prod.snd (List.cons.inj ee).1
        have hAs' : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl (by simpa [hidx] using hpc)⟩
        rw [cslotAddr_inj B.xtop.rel.1 hAs hAs' (haa.trans hps), hcur]
        intro e
        have ep : pc = ct := VirtSanEq.u64_ext e
        subst ep
        rw [htcb] at hpc
        cases hpc
      · rw [hex.1 rfl] at hec
        cases hec
    obtain ⟨hst, hpR, hk', hc'⟩ := zc_restart_perform hperf hkc (by rw [hrun]; intro h; cases h)
      hsl5 on rc blk call don
    rw [hcur] at hst hpR hk' hc'
    have hstCur : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), zcR ct.bv σ)}, False) := by
      rw [hcur]
      exact hst
    have hmem : (.ok rep, zcR ct.bv σ') ∈
        ((Fl4Spec.fl4PerformInvocationVF on rc blk call don (.vcpu inv)).run (zcR ct.bv σ)).1 := by
      rw [hpR]
      exact Set.mem_singleton _
    have hct' : sched.cur_thread st s' = ok ct := by
      obtain ⟨c', heq, -⟩ := P1.spec_ex_fd (P0.sched.cur_thread.p0 st s' (P1.LawfulStore.total (st := st)))
      rw [heq, VirtSanEq.u64_ext ((J'.1.1.curEq heq).1.symm.trans hc')]
    rcases hTail with ⟨rfl, hs⟩ | ⟨y, rfl, hs⟩ | ⟨ws, rfl, hs⟩
    · obtain ⟨s1, σ1, -, eσ1, hs1, Ac1, Lst1, D1, B1, hF⟩ :=
        J'.1.1.restartRunJ hct' hk' (by rw [hrun]; rfl)
      have eσ : σ1 = zcR ct.bv σ' := eσ1.trans (zcR_of hk').symm
      rw [ok_inj (hs1.symm.trans hs), eσ] at B1 hF
      have J1 := J'.ofNat (V' := Z.vs) B1 hF
      exact Or.inl (Or.inr ⟨_, DecOut.of_eq hde, zcR ct.bv σ, hstCur, _, hmem, Or.inl ⟨hr, rfl, J1.any arI⟩⟩)
    · have hR := J'.toF.vreply3 hct' ht hk' hrun call y
      rw [hs, WP.spec_ok] at hR
      obtain ⟨Lst1, B1⟩ := hR
      obtain ⟨hn, hz⟩ := J'.replyTailPost ht hk' hrun hc' call [y.bv] (by simp [Fl4Spec.msgMaxLength]) B1
      exact Or.inr (Or.inr ⟨hr, hn, _, DecOut.of_eq hde, zcR ct.bv σ, hstCur, _, _, hmem, hz⟩)
    · have hlen : (ws.map (·.bv)).length ≤ 64 := zv_rep_len (zv_decV_mem hde) hperf
      have hmax : (ws.map (·.bv)).length ≤ Fl4Spec.msgMaxLength :=
        Nat.le_trans hlen (by decide)
      obtain ⟨hn, hz⟩ := VmEptState.replyWsTailPost J' ht hk' hrun hc' call ws hmax hs
      exact Or.inr (Or.inr ⟨hr, hn, _, DecOut.of_eq hde, zcR ct.bv σ, hstCur, _, _, hmem, hz⟩)

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
  {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

open Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P3.Ipc Fl4Proofs.P1

private theorem pageMapEpt_label {lbl : U64} (hne : lbl ≠ fl4_abi.label.X86PageMapEPT) :
    Fl4Spec.dataToNat lbl.bv ≠ Fl4Spec.fl4PageMapEptLabel := by
  intro h
  apply hne
  apply UScalar.eq_of_val_eq
  rw [← UScalar.bv_toNat, show fl4_abi.label.X86PageMapEPT.val = 60 by
    unfold fl4_abi.label.X86PageMapEPT
    rfl]
  exact h

/-- Native PageMap rejects an EPT-mapped frame before consulting the extra caps. -/
theorem VmEptState.frameMapEptReject (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (p rt asid va len buf : U64)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageMap len (cslotAddr sl)
      (.Frame p sz rt dev true true asid va) blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR on rc σ blk call don (specDecV fp fl4_abi.label.X86PageMap.bv
          args ci sl (.Frame p sz rt dev true true asid va) ec buffer) s res ⦄ := by
  have hne : fl4_abi.label.X86PageMap ≠ fl4_abi.label.X86PageMapEPT := by
    unfold fl4_abi.label.X86PageMap fl4_abi.label.X86PageMapEPT
    decide
  have hmap : Fl4Spec.invocationType fl4_abi.label.X86PageMap.bv = .archInvocationLabel .x64PageMap := by
    rw [invocationType_eq, dataToNat_bv, show fl4_abi.label.X86PageMap.val = 55 by
      unfold fl4_abi.label.X86PageMap
      rfl]
    rfl
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, vspace.decode_frame, vspace.as_frame, hne, ↓reduceIte, error.invalid_cap, WP.spec_ok]
  refine Or.inl ⟨_, rfl, rfl, ⟨.invalidCapability 0, ?_, Or.inr ⟨0#u64, rfl, rfl⟩⟩, J.any arI⟩
  simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV, if_neg (pageMapEpt_label hne), hmap, and_self,
    Option.isSome_some, ↓reduceIte]
  rfl

/-- Labels outside the reached frame decoder return `IllegalOperation`. -/
theorem VmEptState.frameOtherAnyDisp (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct lbl : U64} (hct : sched.cur_thread st s = ok ct) (hlbl : FrameLabel lbl lbl.bv)
    (hm : lbl ≠ fl4_abi.label.X86PageMap) (hu : lbl ≠ fl4_abi.label.X86PageUnmap)
    (hg : lbl ≠ fl4_abi.label.X86PageGetAddress) (ht : lbl ≠ fl4_abi.label.X86PageTestAndClearAccessed)
    (hd : lbl ≠ fl4_abi.label.X86PageDeriveSubframe) (p rt asid va len buf : U64)
    (sz : capability.FrameSize) (dev mp ep blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt dev mp ep asid va)
      blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR on rc σ blk call don
          (specDecV fp lbl.bv args ci sl (.Frame p sz rt dev mp ep asid va) ec buffer) s res ⦄ := by
  obtain ⟨o1, o2, o3⟩ := hlbl.other hm hu hg ht hd
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, vspace.decode_frame, vspace.as_frame, hlbl.native, hm, hu, hg, ht, hd, ↓reduceIte,
    error.illegal, WP.spec_ok]
  refine Or.inl ⟨_, rfl, rfl, ⟨.illegalOperation, ?_, Or.inl trivial⟩, J.any arI⟩
  simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV, if_neg (pageMapEpt_label hlbl.native), o1, o2,
    and_false, ↓reduceIte, Fl4Spec.fl4DecodeInvocation, Fl4Spec.fl4ArchDecodeInvocation,
    if_neg (fun h => hd (hlbl.ds h)), if_neg (fun h => ht (hlbl.tac h))]
  refine run_liftME_err (run_liftME_err (run_liftME_err ?_))
  unfold Fl4Spec.archDecodeInvocation
  dsimp only
  unfold Fl4Spec.decodePageInvocation
  dsimp only
  rw [if_neg o1, if_neg o2, if_neg o3]
  rfl

/-- Labels outside the frame decoder return IllegalOperation for EPT-mapped frames. -/
theorem VmEptState.frameOtherDisp (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct lbl : U64} (hct : sched.cur_thread st s = ok ct) (hlbl : FrameLabel lbl lbl.bv)
    (hm : lbl ≠ fl4_abi.label.X86PageMap) (hu : lbl ≠ fl4_abi.label.X86PageUnmap)
    (hg : lbl ≠ fl4_abi.label.X86PageGetAddress) (ht : lbl ≠ fl4_abi.label.X86PageTestAndClearAccessed)
    (hd : lbl ≠ fl4_abi.label.X86PageDeriveSubframe) (p rt asid va len buf : U64)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt dev true true asid va)
      blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR on rc σ blk call don
          (specDecV fp lbl.bv args ci sl (.Frame p sz rt dev true true asid va) ec buffer) s res ⦄ :=
  J.frameOtherAnyDisp arI hct hlbl hm hu hg ht hd p rt asid va len buf sz dev true true blk call don fp sl ex args ci ec buffer on rc

set_option maxHeartbeats 4000000 in
/-- Derive unmapped subframe caps using the selected parent and destination lookups. -/
theorem VmEptState.frameDeriveAnyDisp
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct len buf pc p rt asid va : U64} {idx : List Bool} (hpc : Z.th pc = some (.cnode idx.length))
    (hct : sched.cur_thread st s = ok ct)
    {sz : capability.FrameSize} {dev mp ep : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt dev mp ep asid va))
    (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ i : U64, ∀ v, args[i.val]? = some v → msg.syscall_arg st s ct buf i = ok v)
    (blk call don fp : Bool) (ex : Array obj.Slot 3#usize) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : JVsExtra (L := L) Z s ex ec)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageDeriveSubframe len (cslotAddr (pc.bv, idx))
      (.Frame p sz rt dev mp ep asid va) blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR on rc σ blk call don
          (specDecV fp fl4_abi.label.X86PageDeriveSubframe.bv (args.map UScalar.bv) ci (pc.bv, idx)
            (.Frame p sz rt dev mp ep asid va) ec buffer) s res ⦄ := by
  let lbl := fl4_abi.label.X86PageDeriveSubframe
  have hn : lbl ≠ fl4_abi.label.X86PageMapEPT := by
    unfold lbl fl4_abi.label.X86PageDeriveSubframe fl4_abi.label.X86PageMapEPT
    decide
  have hm : lbl ≠ fl4_abi.label.X86PageMap := by
    unfold lbl fl4_abi.label.X86PageDeriveSubframe fl4_abi.label.X86PageMap
    decide
  have hu : lbl ≠ fl4_abi.label.X86PageUnmap := by
    unfold lbl fl4_abi.label.X86PageDeriveSubframe fl4_abi.label.X86PageUnmap
    decide
  have hg : lbl ≠ fl4_abi.label.X86PageGetAddress := by
    unfold lbl fl4_abi.label.X86PageDeriveSubframe fl4_abi.label.X86PageGetAddress
    decide
  have ht : lbl ≠ fl4_abi.label.X86PageTestAndClearAccessed := by
    unfold lbl fl4_abi.label.X86PageDeriveSubframe fl4_abi.label.X86PageTestAndClearAccessed
    decide
  have hl := frame_label lbl hn
  have hi : Fl4Spec.invocationType lbl.bv = .genInvocationLabel .invalidInvocation := by
    rw [invocationType_eq, dataToNat_bv, show lbl.val = 57 by simp [lbl, fl4_abi.label.X86PageDeriveSubframe]]
    rfl
  have hma : Fl4Spec.invocationType lbl.bv ≠ .archInvocationLabel .x64PageMap := by rw [hi]; intro h; cases h
  have hua : Fl4Spec.invocationType lbl.bv ≠ .archInvocationLabel .x64PageUnmap := by rw [hi]; intro h; cases h
  have hspec : specDecV fp lbl.bv (args.map UScalar.bv) ci (pc.bv, idx)
        (.Frame p sz rt dev mp ep asid va) ec buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
        (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
          (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.deriveSubframe
            (Fl4Spec.decodeDeriveSubframe (Z := Unit) (args.map UScalar.bv) (pc.bv, idx)
              (.pageCap dev p.bv (vmRightsOf rt) (if mp then (if ep then .vmEptMap else .vmVSpaceMap) else .vmNoMap)
                (frameSizeOf sz) (if mp then some (asid.bv, va.bv) else none)) ec))) := by
    simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV, if_neg (pageMapEpt_label hn), hma, hua,
      and_false, ↓reduceIte, Fl4Spec.fl4DecodeInvocation, Fl4Spec.fl4ArchDecodeInvocation, if_pos (hl.dsr rfl)]
  change syscall.decode_invocation st arI s a lbl len _ _ blk call don fp buf ex ⦃ _ ⦄
  rw [hspec]
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, vspace.decode_frame, vspace.as_frame, hm, hu, hg, ht, hn, if_pos (show lbl = fl4_abi.label.X86PageDeriveSubframe from rfl), ↓reduceIte]
  rcases hex.hext with ⟨hex0, rfl⟩ | ⟨y, nc, nc', nsl, rest, hex0, hcy, hnr, rfl⟩
  · unfold vspace.derive_subframe
    rw [hct, hex0]
    simp only [bind_ok, error.truncated, WP.spec_ok]
    exact Or.inl ⟨_, rfl, rfl, ⟨_, run_liftME_err (run_liftME_err (run_liftME_err
      (decodeSub_trunc (Or.inl rfl) _ _ σ))), Or.inl trivial⟩, J.any arI⟩
  have B := J.1.1
  have hM := B.xtop.rel.2.1.2.2.1
  have hVC := B.vsc.caps hM
  have hAs : AbsSlot Z.th (pc.bv, idx) := ⟨pc, rfl, Or.inl hpc⟩
  have hms := (hM.members _).2 ⟨hAs.isSlot, _, hc, by simp⟩
  have hno := NoOverlap.hno B.xtop.rel.2.2.2.2.1.1.2.2 hms (by rw [capV_of_capAt hc]; rfl)
  rw [capV_of_capAt hc] at hno
  have hy := hex.hxs y hex0
  have hnv : CapValid Z.th nc := by
    have h := Vs.capValid_slot B.xtop.rel.2.1.2.1 hy
    rwa [capV_of_capAt hcy] at h
  let Q := fun G s' σ' => ∃ Ac' Lst' D',
    VmEptState (L := L) arI V X XL AR (Z.mv G Z.vs) H Cs Ac' Lst' D' s' a σ'
  have hRestart : ∃ s1 σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 ∧ Q Z.G s1 σ1 := by
    obtain ⟨_, x, hk, hr⟩ := B.curRunnable hni hct
    obtain ⟨s1, σ1, hst, _, hs1, Ac1, Lst1, D1, B1, F1⟩ := B.restartRunJ hct hk hr
    exact ⟨s1, σ1, hst, hs1, Ac1, Lst1, D1, J.ofNat (V' := Z.vs) B1 F1⟩
  have hBase : ∀ {s1 σ1 G1}, Q G1 s1 σ1 → ∃ Ac1 Lst1 D1,
      JAtZB (L := L) arI AR (Z.mv G1 Z.vs) H Cs Ac1 Lst1 D1 s1 a σ1 := by
    rintro _ _ _ ⟨Ac1, Lst1, D1, J1⟩
    exact ⟨Ac1, Lst1, D1, J1.1.1⟩
  refine WP.spec_mono (derive_subframeQ arI B hpc rfl hc (fun _ _ => hno) hVC ct hct len buf args hlen hargs
    ex hex0 hy hcy hnr hnv nsl rest (Q := Q) hRestart hBase ?_) ?_
  · rintro si σi hQi hSi hal dp r hdp hr first count base vm hfc hb1 hb2 hvm hbal hemp hDL
    refine WP.spec_mono (insert_subframesQ (Z := Z) hQi hpc rfl hSi hal hdp hr hfc hb1 hb2 hvm hbal hemp hDL ?_) ?_
    · rintro sj σj Gj k q ⟨Acj, Lstj, Dj, Jj⟩ hSj hk hnull hq1 hq2 hqa hDLj
      refine JAtZB.subInsQ (Z := Z.mv Gj Z.vs) Jj.1.1 hpc rfl hSj hal hdp hr hk hnull hq1 hq2 hvm hqa hDLj ?_
      intro sf σf Gf Bf hw hvT hcn hmdb hOther hNew hTCB
      have hw' : P1.WritesIn st sj sf (SlotWd Z.th) :=
        ⟨hw.1, hw.2.1, fun b hb hn => hw.2.2 b hb fun h => hn (Sched.slotSpan_wd Bf.xtop.rel.1 hb h)⟩
      have hV : CnVtx Z.th (L.mem sj) (L.mem sf) := by
        refine ⟨id, fun _ hy => hy, fun _ _ _ _ h => h, fun z hz => ⟨z, hz, rfl⟩, ?_⟩
        intro y hy
        simp only [id_eq]
        by_cases e : y = slotAddr dp.bv (BitVec.ofNat 64 k)
        · subst y
          rw [hNew, capV_of_capAt hnull]
          exact Or.inl rfl
        · exact Or.inl (congrArg vkeyF (hOther y hy e))
      have h5 : EptSlotStep Z.th Z.th (L.mem sj) (L.mem sf) := by
        intro t ht
        have he : cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 5) = slotOf t 5 := by
          show slotAddr t.bv (Fl4Spec.ofBl _) = _
          rw [slotAddr_ofBl, tcbCnodeIndex_blVal 5 (by decide)]
        rw [he]
        have e := hTCB 5 (by decide) t ht
        rw [capAt_capV, capAt_capV] at e
        exact Or.inr (Or.inr ⟨ht, eq_of_ok_eq e⟩)
      exact ⟨Acj, Lstj, Dj, Jj.ofCn Bf hw' hV hmdb h5 hcn⟩
    · rintro s' ⟨σ', G', hmap, _, _, _, hQ⟩
      exact ⟨σ', G', hmap, hQ⟩
  · rintro res (⟨e, e', h1, he, hD, hs, ha⟩ | ⟨h1, ha, iv, hD, σ', hp, G', Ac', Lst', D', J'⟩)
    · exact Or.inl ⟨e, h1, hs, ⟨e', run_liftME_err (run_liftME_err (run_liftME_err hD)), Or.inl he⟩,
        hs.symm ▸ ha.symm ▸ J.any arI⟩
    · obtain ⟨s1, σ1, hst, _, _⟩ := hRestart
      rw [nd_bind_one hst] at hp
      refine Or.inr ⟨_, DecOut.of_eq (run_liftME_ok (run_liftME_ok (run_liftME_ok hD))), σ1, hst,
        (.ok [], σ'), ?_, Or.inl ⟨h1, rfl, ha.symm ▸ J'.any arI⟩⟩
      have h : ([], σ') ∈ (Fl4Spec.archNoReturn (Fl4Spec.performDeriveSubframe (Z := Unit) iv) σ1).1 := by
        unfold Fl4Spec.archNoReturn
        rw [nd_bind_one hp]
        exact Set.mem_singleton _
      exact mem_liftE (ε := Unit) (x := ([], σ')) h

/-- A large EPT-mapped frame can derive ordinary unmapped subframe caps. -/
theorem VmEptState.frameDeriveDisp
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct len buf pc p rt asid va : U64} {idx : List Bool} (hpc : Z.th pc = some (.cnode idx.length))
    (hct : sched.cur_thread st s = ok ct)
    {sz : capability.FrameSize} {dev : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt dev true true asid va))
    (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ i : U64, ∀ v, args[i.val]? = some v → msg.syscall_arg st s ct buf i = ok v)
    (blk call don fp : Bool) (ex : Array obj.Slot 3#usize) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : JVsExtra (L := L) Z s ex ec)
    (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageDeriveSubframe len (cslotAddr (pc.bv, idx))
      (.Frame p sz rt dev true true asid va) blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR on rc σ blk call don
          (specDecV fp fl4_abi.label.X86PageDeriveSubframe.bv (args.map UScalar.bv) ci (pc.bv, idx)
            (.Frame p sz rt dev true true asid va) ec buffer) s res ⦄ :=
  J.frameDeriveAnyDisp arI hni hpc hct hc args hlen hargs blk call don fp ex ci ec hex buffer on rc

set_option maxHeartbeats 4000000 in
/-- Clearing the hardware accessed bit preserves the VM/EPT relation. -/
theorem VmEptState.clearAccessed
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {b : U64}
    (hb : PtW Z.L1 b ∨ PdW Z.L2 b) (hal : Aligned b) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D
      (L.wr s b (L.mem s b &&& ~~~32#u64)) a σ := by
  let v := L.mem s b &&& ~~~32#u64
  let s1 := L.wr s b v
  have B := J.1.1
  have hS := B.xtop.fin.1
  have hP := hS.2
  have hPT := B.xtop.fin.2.2.1
  have hbA : PtWAll Z.L4 Z.L3 Z.L2 Z.L1 b := hb.elim ptWA pdWA
  have hbW : VsW Z (L.ksb s) b := Or.inl hbA
  have hsingle : WritesIn st s s1 (· = b) := writesIn_wr hal
  have hW : WritesIn st s s1 (VsW Z (L.ksb s)) := hsingle.mono fun _ e => e.symm ▸ hbW
  have hk := hW.1
  have hpt : PtRel Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s1) σ := by
    rcases hb with ⟨q, hq, i, hi, rfl⟩ | ⟨q, hq, i, hi, rfl⟩
    · obtain ⟨f, hf, hR⟩ := hPT.l1 q hq
      have h := hPT.upd_l1 hP.pt hq hf hi _ _ (PTERel_clr5 (hR _ hi))
        (fun w hw hne => L.mem_wr_ne hal hw (fun hne' => hne (UScalar.eq_of_val_eq hne').symm))
        (L.mem_wr_same hal)
      rwa [Function.update_eq_self, updK_self hf] at h
    · obtain ⟨f, hf, hR⟩ := hPT.l2 q hq
      have h := hPT.upd_l2 hP.pt hq hf hi _ _ (PDERel_clr5 (hR _ hi))
        (fun w hw hne => L.mem_wr_ne hal hw (fun hne' => hne (UScalar.eq_of_val_eq hne').symm))
        (L.mem_wr_same hal)
      rwa [Function.update_eq_self, updK_self hf] at h
  have hbO := hP.po b hbA
  have hSS : SlotsSame Z.th (L.mem s) (L.mem s1) := by
    refine slotsSame_wr (st := st) hP.pl s v hal fun w hw span => ?_
    obtain ⟨q, k, hq, h1, h2, -⟩ := slot_in_object hP.pl hw
    have := hbO.2 q k hq
    omega
  have hbA' := hbA
  obtain ⟨q, hq, i, hi, eq⟩ := hbA'
  have hSR := TopSR.step0 hS (W := (· = b)) (fun _ e => by
    rw [e, eq]
    exact table_vobj hP.pt hq hi _) hsingle (OStep.refl' σ) rfl rfl
  have hvs : VsRel Z.P (L.mem s1) (L.ksb s1) σ := by
    rw [hk]
    exact B.xtop.fin.2.1.frame (fun w hw => hsingle.mem_eq (hw.aligned hP.vs) (fun e => by
      subst w
      exact hP.pv b ⟨q, hq, i, hi, eq⟩ hw)) rfl (fun _ _ => rfl)
  obtain ⟨hPl, hCR, hFI, hD, hMO, hIA, -⟩ := B.xtop.rel
  have hK : KFoot σ σ := KFoot.refl σ
  obtain ⟨hCR1, hFI1, hMO1⟩ := cspace_step hCR hFI hMO hSS hK (hCR.1.of_caps fun _ hy => hSS.capAt hy)
  have hdom := dom_of_foot hS (Or.inr (hsingle.mono fun _ e => Or.inr (Or.inr (Or.inl (e.symm ▸ hbA)))))
  have hPI := B.xtop.fin.2.2.2.1.of_writes hsingle hP.vs (fun _ e => e.symm ▸ hP.pv b hbA)
  have hC := B.xtop.fin.2.2.2.2.of_same hSS rfl
  have hX : XTopAt (L := L) AR Z s1 a σ :=
    ⟨⟨hSR, hvs, hpt, hPI, hC⟩,
      ⟨hPl, hCR1, hFI1, by rw [hk]; exact hD.frame hdom.2 rfl rfl,
        by rw [hk]; exact hMO1, by rw [hk]; exact hIA, ScApart.of_top hSR.2⟩,
      IpcRel.of hSR.1.2.2.1 hSR.1.2.1 (sched_sc hSR.1.1), B.xtop.esa.mono hk (SzKeep.refl σ)⟩
  have hAp : ∀ p k, H p = some k → (∀ z, k ≠ .other z) → b.val + 8 ≤ p.val ∨ p.val + 2 ^ k.bits ≤ b.val := by
    intro p k hp hkind
    rcases B.vsObjW ⟨B.scOut⟩ hbW hp hkind with hlt | hle
    · left
      have hH := B.kern.heap
      have hbits : 3 ≤ k.bits := by
        cases k <;> simp only [P1.HKind.bits] <;> try decide
        · exact Nat.le_trans (by decide) (hH.scmin p _ hp)
        · exact (hkind _ rfl).elim
      have ha := Nat.mod_mod_of_dvd p.val (Nat.pow_dvd_pow 2 hbits)
      rw [hH.align p k hp] at ha
      change b.val % 8 = 0 at hal
      omega
    · exact Or.inr hle
  have hObj : ∃ o ko, σ.kheap o = some ko ∧ o.toNat ≤ b.val ∧ b.val < o.toNat + 2 ^ Fl4Spec.objBits ko := by
    obtain ⟨ao, hqK, hbit, -, -⟩ := B.vsFrSpec (Or.inr hq)
    have he := peA_val (tbl_fit (hP.pt q hq)) hi
    refine ⟨q.bv, .archObj ao, hqK, ?_, ?_⟩
    · change q.val ≤ b.val
      rw [eq, he]
      omega
    · change b.val < q.val + 2 ^ Fl4Spec.objBits (.archObj ao)
      rw [eq, he, hbit]
      omega
  have hVK := B.vkeep_of hsingle fun w e t ht => by
    rw [e]
    intro he
    have htyp : Z.th t = some .tcb := B.thTcb ht
    have ho := hbO.2 t .tcb htyp
    rw [he, tVcpuA_val B.ip.e.tcb ht] at ho
    simp only [objSize] at ho
    omega
  have B1 := B.frameWrJCore hal hAp hObj (fun _ hc => B.vsNodeW hbW hc) (B.vsKsW hbW) v hSS hX
  exact J.ofVsW (E := Z.vx) B1 hSS hW hVK (VsShr.refl σ)

set_option maxHeartbeats 4000000 in
/-- The accessed-bit decoder's one-word reply, accounting for the spec restart before that reply. -/
theorem VmEptState.clearAccessedReply
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {b ct : U64} (hb : PtW Z.L1 b ∨ PdW Z.L2 b) (hal : Aligned b)
    (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct) (call : Bool) (v : U64) :
    vspace.reply1 st (L.wr s b (L.mem s b &&& ~~~32#u64)) ct call v ⦃ s2 =>
      L.mem s2 (stA ct) ≠ sched.TS_RESTART ∧
        ∀ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
          ∃ z ∈ (specTail call ct.bv [v.bv] σ1).1,
            RelTopM (L := L) s2 z.2 ∧ VEAny (L := L) arI AR s2 a z.2 ⦄ := by
  have J0 := J.clearAccessed arI hb hal
  obtain ⟨hcur, x, hk⟩ := J.1.1.curEq hct
  have ht := J.1.1.thT ct (J.1.1.xtop.curTcb hcur).1
  have hr := hRun x hk
  refine J0.1.1.reply1Prep ht hk call v ?_
  intro s1 B F
  let y := if call then Endp.replyTcb x v.bv else x
  have hy : (if call then Notif.updK σ ct.bv (.tcb (Endp.replyTcb x v.bv)) else σ).kheap ct.bv = some (.tcb y) := by
    cases call <;> simp [y, Notif.updK, hk]
  have hyr : y.tcbState = .running := by
    cases call <;> exact hr
  refine WP.spec_mono (B.runRJDB ht hy hyr) ?_
  rintro s2 ⟨Lst2, B2, _, _, hW⟩
  let σy := if call then Notif.updK σ ct.bv (.tcb (Endp.replyTcb x v.bv)) else σ
  let ko : Fl4Spec.KernelObject := .tcb { y with tcbState := .running }
  have hF2 : NatFoot (L := L) Z s1 σy s2 (Notif.stsAct (Notif.updK σy ct.bv ko) ct.bv) :=
    NatFoot.ofT B.xtop hW (fun _ h => B.tfoot_nh h)
      (natK_tcbW hy (Notif.stsAct_kheap (Notif.updK σy ct.bv ko) ct.bv) (by intro h; cases h))
  have J2 := J0.ofNat (V' := Z.vs) B2 (J0.1.1.natTrans F hF2)
  have he : Notif.stsAct (Notif.updK (if call then Notif.updK σ ct.bv (.tcb (Endp.replyTcb x v.bv)) else σ)
        ct.bv (.tcb { y with tcbState := .running })) ct.bv =
      Notif.stsAct (Notif.updK σ ct.bv (.tcb { y with tcbState := .running })) ct.bv := by
    cases call <;> simp only [Bool.false_eq_true, ↓reduceIte, updK_updK]
  rw [he] at B2 J2
  have hk2 : (Notif.stsAct (Notif.updK σ ct.bv (.tcb { y with tcbState := .running })) ct.bv).kheap ct.bv =
      some (.tcb { y with tcbState := .running }) := by simp [Notif.stsAct_kheap, Notif.updK_kheap]
  refine ⟨B2.notRestart ht hk2 (by intro e; cases e), fun σ1 hst => ?_⟩
  rw [hcur, Notif.setThreadState_eq .restart hk] at hst
  have he1 : σ1 = Notif.stsAct (Notif.updK σ ct.bv (.tcb { x with tcbState := .restart })) ct.bv :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hst))).2.symm
  subst σ1
  exact ⟨_, specTail_one_after_restart σ ct x call v, B2.xtop.relTop, J2.any arI⟩

set_option maxHeartbeats 4000000 in
/-- TestAndClearAccessed on an EPT-mapped cap still walks the native ASID table. -/
theorem VmEptState.frameTacDisp [PlainStore st]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct len buf p rt asid va : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (hsl : AbsSlot Z.th sl) (hc : capV (L.mem s) (cslotAddr sl) = .Frame p sz rt dev true true asid va)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageTestAndClearAccessed len (cslotAddr sl)
      (.Frame p sz rt dev true true asid va) blk call don fp buf ex ⦃ res =>
        VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don
          (specDecV fp fl4_abi.label.X86PageTestAndClearAccessed.bv args ci sl
            (.Frame p sz rt dev true true asid va) ec buffer) ct s res ⦄ := by
  let lbl := fl4_abi.label.X86PageTestAndClearAccessed
  have hn : lbl ≠ fl4_abi.label.X86PageMapEPT := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageMapEPT
    decide
  have hm : lbl ≠ fl4_abi.label.X86PageMap := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageMap
    decide
  have hu : lbl ≠ fl4_abi.label.X86PageUnmap := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageUnmap
    decide
  have hg : lbl ≠ fl4_abi.label.X86PageGetAddress := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageGetAddress
    decide
  have hd : lbl ≠ fl4_abi.label.X86PageDeriveSubframe := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageDeriveSubframe
    decide
  have hl := frame_label lbl hn
  have hi : Fl4Spec.invocationType lbl.bv = .genInvocationLabel .invalidInvocation := by
    rw [invocationType_eq, dataToNat_bv, show lbl.val = 58 by simp [lbl, fl4_abi.label.X86PageTestAndClearAccessed]]
    rfl
  have hma : Fl4Spec.invocationType lbl.bv ≠ .archInvocationLabel .x64PageMap := by rw [hi]; intro h; cases h
  have hua : Fl4Spec.invocationType lbl.bv ≠ .archInvocationLabel .x64PageUnmap := by rw [hi]; intro h; cases h
  let f : vspace.FrameCap := ⟨p, sz, rt, dev, true, true, asid, va⟩
  let dec := Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
    (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.testAndClearAccessed
        (Fl4Spec.decodeTestAndClearAccessed (Z := Unit) (frameACapG f))))
  have hspec : specDecV fp lbl.bv args ci sl (.Frame p sz rt dev true true asid va) ec buffer = dec := by
    simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV, if_neg (pageMapEpt_label hn), hma, hua,
      and_false, ↓reduceIte, Fl4Spec.fl4DecodeInvocation, Fl4Spec.fl4ArchDecodeInvocation,
      if_neg (fun h => hd (hl.ds h)), if_pos (hl.tacr rfl)]
    rfl
  change syscall.decode_invocation st arI s a lbl len _ _ blk call don fp buf ex ⦃ _ ⦄
  rw [hspec]
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, vspace.decode_frame, vspace.as_frame, hm, hu, hg, hd, hn, if_pos (show lbl = fl4_abi.label.X86PageTestAndClearAccessed from rfl), ↓reduceIte]
  have B := J.1.1
  obtain ⟨hcur, x, hk⟩ := B.curEq hct
  obtain ⟨σ1, hst, -⟩ := setThreadState_eq σ ct.bv x hk .restart
  have huv : UserV va := by
    have hv := J.2.exte.vtop.2 _ hsl.isSlot p sz rt dev asid va hc
    exact Nat.le_of_lt_succ hv
  refine WP.spec_bind (tac_gen_leaf (L := L) s σ B.xtop.fin.2.1 B.xtop.fin.2.2.1 B.xtop.fin.1.2.pt
    B.xtop.fin.2.2.2.1 ct hct f (fun _ => huv) call
    (fun r => VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don dec ct s (r.1, r.2, a))
    (fun e e' he hD => Or.inl ⟨e, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err (run_liftME_err hD)), he⟩,
      J.any arI⟩) ?_) ?_
  · intro b hb hal slot hD v hv
    refine WP.spec_mono (J.clearAccessedReply arI hb hal hct hRun call v) ?_
    rintro s2 ⟨hne, htail⟩
    have hst' : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) := by
      rw [hcur]
      exact hst
    have hsel : ([v.bv], σ1) ∈ (Fl4Spec.performTestAndClearAccessed (Z := Unit) slot σ1).1 := by
      simp only [Fl4Spec.performTestAndClearAccessed, Fl4Spec.NonDet.select, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, and_true]
      rcases hv with rfl | rfl
      · right
        rfl
      · left
        rfl
    exact Or.inr ⟨rfl, hne, _, DecOut.of_eq (run_liftME_ok (run_liftME_ok (run_liftME_ok hD))), σ1, hst',
      [v.bv], σ1, mem_liftE (ε := Unit) (x := ([v.bv], σ1)) hsel, htail σ1 hst'⟩
  · rintro ⟨r, s2⟩ h
    exact (WP.spec_ok _).2 h

set_option maxHeartbeats 4000000 in
/-- TestAndClearAccessed on a selected native frame walks the native ASID table. -/
theorem VmEptState.frameTacNativeDisp [PlainStore st]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct len buf p rt asid va : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (sz : capability.FrameSize) (dev mp ep blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (hsl : AbsSlot Z.th sl) (hc : capV (L.mem s) (cslotAddr sl) = .Frame p sz rt dev mp ep asid va)
    (hnat : NativeCap (.Frame p sz rt dev mp ep asid va))
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageTestAndClearAccessed len (cslotAddr sl)
      (.Frame p sz rt dev mp ep asid va) blk call don fp buf ex ⦃ res =>
        VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don
          (specDecV fp fl4_abi.label.X86PageTestAndClearAccessed.bv args ci sl
            (.Frame p sz rt dev mp ep asid va) ec buffer) ct s res ⦄ := by
  let lbl := fl4_abi.label.X86PageTestAndClearAccessed
  have hn : lbl ≠ fl4_abi.label.X86PageMapEPT := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageMapEPT
    decide
  have hm : lbl ≠ fl4_abi.label.X86PageMap := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageMap
    decide
  have hu : lbl ≠ fl4_abi.label.X86PageUnmap := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageUnmap
    decide
  have hg : lbl ≠ fl4_abi.label.X86PageGetAddress := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageGetAddress
    decide
  have hd : lbl ≠ fl4_abi.label.X86PageDeriveSubframe := by
    unfold lbl fl4_abi.label.X86PageTestAndClearAccessed fl4_abi.label.X86PageDeriveSubframe
    decide
  have hl := frame_label lbl hn
  have hi : Fl4Spec.invocationType lbl.bv = .genInvocationLabel .invalidInvocation := by
    rw [invocationType_eq, dataToNat_bv, show lbl.val = 58 by simp [lbl, fl4_abi.label.X86PageTestAndClearAccessed]]
    rfl
  have hma : Fl4Spec.invocationType lbl.bv ≠ .archInvocationLabel .x64PageMap := by rw [hi]; intro h; cases h
  have hua : Fl4Spec.invocationType lbl.bv ≠ .archInvocationLabel .x64PageUnmap := by rw [hi]; intro h; cases h
  let f : vspace.FrameCap := ⟨p, sz, rt, dev, mp, ep, asid, va⟩
  let dec := Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base
    (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeArchObject
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4ArchInvocation.testAndClearAccessed
        (Fl4Spec.decodeTestAndClearAccessed (Z := Unit) (frameACapG f))))
  have hspec : specDecV fp lbl.bv args ci sl (.Frame p sz rt dev mp ep asid va) ec buffer = dec := by
    cases mp <;> cases ep <;> first
      | exact (hnat ⟨rfl, rfl⟩).elim
      | simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV, if_neg (pageMapEpt_label hn), hma, hua,
          and_false, false_and, ↓reduceIte, Fl4Spec.fl4DecodeInvocation, Fl4Spec.fl4ArchDecodeInvocation,
          if_neg (fun h => hd (hl.ds h)), if_pos (hl.tacr rfl)]
        rfl
  change syscall.decode_invocation st arI s a lbl len _ _ blk call don fp buf ex ⦃ _ ⦄
  rw [hspec]
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, vspace.decode_frame, vspace.as_frame, hm, hu, hg, hd, hn, if_pos (show lbl = fl4_abi.label.X86PageTestAndClearAccessed from rfl), ↓reduceIte]
  have B := J.1.1
  obtain ⟨hcur, x, hk⟩ := B.curEq hct
  obtain ⟨σ1, hst, -⟩ := setThreadState_eq σ ct.bv x hk .restart
  have hv := (B.vsc (cslotAddr sl) hsl.isSlot).okTab
    (show TabIn Z.L3 Z.L2 Z.L1 (capV (L.mem s) (cslotAddr sl)) from by rw [hc]; trivial)
  rw [hc] at hv
  have huv : mp = true → UserV va := hv.2.2
  refine WP.spec_bind (tac_gen_leaf (L := L) s σ B.xtop.fin.2.1 B.xtop.fin.2.2.1 B.xtop.fin.1.2.pt
    B.xtop.fin.2.2.2.1 ct hct f huv call
    (fun r => VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don dec ct s (r.1, r.2, a))
    (fun e e' he hD => Or.inl ⟨e, rfl, rfl, ⟨e', run_liftME_err (run_liftME_err (run_liftME_err hD)), he⟩,
      J.any arI⟩) ?_) ?_
  · intro b hb hal slot hD v hv
    refine WP.spec_mono (J.clearAccessedReply arI hb hal hct hRun call v) ?_
    rintro s2 ⟨hne, htail⟩
    have hst' : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) := by
      rw [hcur]
      exact hst
    have hsel : ([v.bv], σ1) ∈ (Fl4Spec.performTestAndClearAccessed (Z := Unit) slot σ1).1 := by
      simp only [Fl4Spec.performTestAndClearAccessed, Fl4Spec.NonDet.select, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, and_true]
      rcases hv with rfl | rfl
      · right
        rfl
      · left
        rfl
    exact Or.inr ⟨rfl, hne, _, DecOut.of_eq (run_liftME_ok (run_liftME_ok (run_liftME_ok hD))), σ1, hst',
      [v.bv], σ1, mem_liftE (ε := Unit) (x := ([v.bv], σ1)) hsel, htail σ1 hst'⟩
  · rintro ⟨r, s2⟩ h
    exact (WP.spec_ok _).2 h

set_option maxHeartbeats 4000000 in
/-- GetAddress replies with the selected frame's physical address. -/
theorem VmEptState.frameGetAddrAnyDisp (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct lbl p rt asid va len buf : U64} (hct : sched.cur_thread st s = ok ct) (hr : ZvCtRun σ ct)
    (hlbl : FrameLabel lbl lbl.bv) (hg : lbl = fl4_abi.label.X86PageGetAddress)
    (sz : capability.FrameSize) (dev mp ep blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt dev mp ep asid va)
      blk call don fp buf ex ⦃ res =>
        VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don
          (specDecV fp lbl.bv args ci sl (.Frame p sz rt dev mp ep asid va) ec buffer) ct s res ⦄ := by
  subst lbl
  have hmap : fl4_abi.label.X86PageGetAddress ≠ fl4_abi.label.X86PageMap := by
    unfold fl4_abi.label.X86PageGetAddress fl4_abi.label.X86PageMap
    decide
  have hun : fl4_abi.label.X86PageGetAddress ≠ fl4_abi.label.X86PageUnmap := by
    unfold fl4_abi.label.X86PageGetAddress fl4_abi.label.X86PageUnmap
    decide
  have hds : fl4_abi.label.X86PageGetAddress ≠ fl4_abi.label.X86PageDeriveSubframe := by
    unfold fl4_abi.label.X86PageGetAddress fl4_abi.label.X86PageDeriveSubframe
    decide
  have htac : fl4_abi.label.X86PageGetAddress ≠ fl4_abi.label.X86PageTestAndClearAccessed := by
    unfold fl4_abi.label.X86PageGetAddress fl4_abi.label.X86PageTestAndClearAccessed
    decide
  have hl := hlbl.ga rfl
  have hdec : DecOut
      (specDecV fp fl4_abi.label.X86PageGetAddress.bv args ci sl (.Frame p sz rt dev mp ep asid va) ec buffer) σ
      (.base (.invokeArchObject (.spec (.invokePage (.pageGetAddr p.bv))))) := by
    apply DecOut.of_eq
    simp only [specDecV, absCap, Fl4Spec.fl4DecodeInvocationV, if_neg (pageMapEpt_label hlbl.native), hl,
      Fl4Spec.InvocationLabel.archInvocationLabel.injEq, reduceCtorEq, and_false, false_and,
      ↓reduceIte, Fl4Spec.fl4DecodeInvocation, Fl4Spec.fl4ArchDecodeInvocation,
      if_neg (fun h => hds (hlbl.ds h)), if_neg (fun h => htac (hlbl.tac h))]
    exact run_liftME_ok (run_liftME_ok (run_liftME_ok
      (decodeGetAddr_eq hl args sl dev p.bv (vmRightsOf rt) (if mp then (if ep then .vmEptMap else .vmVSpaceMap) else .vmNoMap) (frameSizeOf sz)
        (if mp then some (asid.bv, va.bv) else none) ec σ)))
  obtain ⟨hcur, -, -⟩ := J.1.1.curEq hct
  obtain ⟨htcb, x, hk⟩ := J.1.1.xtop.curTcb hcur
  have ht := J.1.1.thT ct htcb
  obtain ⟨s1, σ1, hst, eσ1, hs1, Ac1, Lst1, D1, B1, F1⟩ :=
    J.1.1.restartRunJ hct hk (by rw [hr x hk]; rfl)
  have J1 := J.ofNat (V' := Z.vs) B1 F1
  have hk1 : σ1.kheap ct.bv = some (.tcb { x with tcbState := .restart }) := by
    simp only [eσ1, Notif.stsAct_kheap, Notif.updK_kheap, Function.update_self]
  unfold syscall.decode_invocation
  rw [hct]
  simp only [bind_ok]
  unfold vspace.decode
  rw [hct]
  simp only [bind_ok, vspace.decode_frame, vspace.as_frame, hlbl.native, hmap, hun, ↓reduceIte]
  rw [hct, bind_ok, hs1, bind_ok]
  unfold layout.paddr
  simp only [lift, bind_ok]
  refine WP.spec_bind (B1.reply1JFoot ht hk1 rfl call _) ?_
  rintro s2 ⟨hne, σ2, Lst2, hz, B2, F2⟩
  refine (WP.spec_ok _).2 (Or.inr ⟨rfl, hne, _, hdec, σ1, hst, [Fl4Spec.addrFromPPtr p.bv], σ1, ?_, ?_⟩)
  · exact mem_liftE (ε := Unit) (x := ([Fl4Spec.addrFromPPtr p.bv], σ1)) rfl
  · rw [paddr_bv] at hz
    exact ⟨((), σ2), by rw [hz]; exact Set.mem_singleton _, B2.xtop.relTop,
      (J1.ofNat (V' := Z.vs) B2 F2).any arI⟩

/-- GetAddress on an EPT-mapped frame replies with the frame's physical address. -/
theorem VmEptState.frameGetAddrDisp (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct lbl p rt asid va len buf : U64} (hct : sched.cur_thread st s = ok ct) (hr : ZvCtRun σ ct)
    (hlbl : FrameLabel lbl lbl.bv) (hg : lbl = fl4_abi.label.X86PageGetAddress)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt dev true true asid va)
      blk call don fp buf ex ⦃ res =>
        VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don
          (specDecV fp lbl.bv args ci sl (.Frame p sz rt dev true true asid va) ec buffer) ct s res ⦄ :=
  J.frameGetAddrAnyDisp arI hct hr hlbl hg sz dev true true blk call don fp sl ex args ci ec buffer on rc

end

section
open Notif Endp Ipc Sched

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
  {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}
variable {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- A two-level `liftME` outcome is the image of an inner outcome. -/
theorem DecOut.liftME2_inv {α β γ : Type} {f : β → γ} {g : α → β} {m : Fl4Spec.SEMonad Unit α}
    {σ : Fl4Spec.State Unit} {inv : γ}
    (h : DecOut (Fl4Spec.NonDetE.liftME f (Fl4Spec.NonDetE.liftME g m)) σ inv) : ∃ j, inv = f (g j) := by
  unfold DecOut Fl4Spec.NonDetE.liftME at h
  rw [ExceptT.run_bind] at h
  obtain ⟨⟨⟨r, σ'⟩, hr, hm⟩, -⟩ := h
  cases r with
  | error e => exact absurd (Set.mem_singleton_iff.1 hm) (by simp)
  | ok k =>
    have e1 := Set.mem_singleton_iff.1 hm
    simp only [Prod.mk.injEq, Except.ok.injEq] at e1
    rw [ExceptT.run_bind] at hr
    obtain ⟨⟨r', σ''⟩, -, hm'⟩ := hr
    cases r' with
    | error e => exact absurd (Set.mem_singleton_iff.1 hm') (by simp)
    | ok j =>
      have e2 := Set.mem_singleton_iff.1 hm'
      simp only [Prod.mk.injEq, Except.ok.injEq] at e2
      exact ⟨j, by rw [e1.1, e2.1]⟩

private theorem noPortPreemption (blk call don : Bool) (i : Fl4Spec.Fl4ArchInvocation) (σ : Fl4Spec.State Unit)
    (y : Except Unit (List Fl4Spec.Data) × Fl4Spec.State Unit)
    (hy : y ∈ ((Fl4Spec.fl4PerformInvocation blk call don (.invokeArchObject i)).run σ).1) :
    y.1 ≠ .error () := by
  change y ∈ ((Fl4Spec.fl4ArchPerformInvocation i).run σ).1 at hy
  have liftOk : ∀ (m : Fl4Spec.SMonad Unit (List Fl4Spec.Data)),
      y ∈ ((Fl4Spec.NonDetE.liftE (ε := Unit) m).run σ).1 → y.1 ≠ .error () := by
    intro m h
    unfold Fl4Spec.NonDetE.liftE at h
    rw [ExceptT.run_lift] at h
    obtain ⟨x, -, hx⟩ := h
    rw [Set.mem_singleton_iff.mp hx]
    intro e
    cases e
  cases i <;> first
    | exact liftOk _ hy
    | exact liftOk _ (show y ∈ ((Fl4Spec.archPerformInvocation _).run σ).1 from hy)

set_option maxHeartbeats 4000000 in
/-- Direct I/O-port dispatch is independent of the stored owner and preserves the VM/EPT relation. -/
theorem VmEptState.ioPortDisp (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hAM : ARMask arI AR) (hAT : P0.ArchTotal arI)
    {lbl len buf ct : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (hval : PortInValAt arI a σ) (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) {first last owner : U64}
    (hcap : capV (L.mem s) (cslotAddr sl) = .IoPort first last owner)
    (blk call don fp : Bool) (ex : Array obj.Slot 3#usize) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef) (on rc : Fl4Spec.ObjRef → Bool) :
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.IoPort first last owner) blk call don fp buf ex ⦃ res =>
      let m := specDecV fp lbl.bv (args.map (·.bv)) ci sl (.IoPort first last owner) ec buffer
      VDispPostVE (L := L) arI AR MR on rc σ blk call don m s res ∨
        VDispReplyVE (L := L) arI (AR := AR) on rc σ blk call don m ct s res ⦄ := by
  let m := specDec fp lbl.bv (args.map (·.bv)) ci sl (.IoPort first last 0#u64) ec buffer
  have hm : specDecV fp lbl.bv (args.map (·.bv)) ci sl (.IoPort first last owner) ec buffer =
      Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base m := rfl
  have hc : syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.IoPort first last owner) blk call don fp buf ex =
      syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.IoPort first last 0#u64) blk call don fp buf ex := by
    unfold syscall.decode_invocation
    rw [hct]
    simp only [bind_ok]
    rfl
  simp only [hm, hc]
  have B := J.1.1
  obtain ⟨hcur, -, -⟩ := B.curEq hct
  have htcb := (B.xtop.curTcb hcur).1
  obtain ⟨⟨-, hl, hfl⟩, -⟩ := slot_cap_wf B.xtop hAs hcap
  have hC : CurRun σ := fun x hx => by
    rw [hcur] at hx
    rw [hRun x hx]
    rfl
  let Q := VEAny (L := L) arI AR
  have hX : ∀ s' a' σ', Q s' a' σ' → XTop (L := L) AR s' a' σ' := by
    rintro s' a' σ' ⟨_, _, _, Z', _, _, _, _, _, J'⟩
    exact ⟨Z', J'.1.1.xtop⟩
  have hin : ∀ a p z, ∃ v a', arI.port_in a p z = ok (v, a') := by
    intro a p z
    obtain ⟨⟨v, a'⟩, h, -⟩ := P1.spec_ex_fd (hAT.port_in a p z)
    exact ⟨v, a', h⟩
  have hout : ∀ a p z d, ∃ a', arI.port_out a p z d = ok a' := by
    intro a p z d
    obtain ⟨a', h, -⟩ := P1.spec_ex_fd (hAT.port_out a p z d)
    exact ⟨a', h⟩
  have hOut : ∀ (s' : S) (a' : A) (σ1 : Fl4Spec.State Unit) (ms : Fl4Spec.MachineState) (p data : U64)
      (x : Fl4Spec.Tcb), σ.kheap ct.bv = some (.tcb x) →
      sched.set_thread_state st s ct sched.TS_RESTART = ok s' →
      Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      ms.underlyingMemory = σ1.machineState.underlyingMemory →
      arI.port_out a p ⟨BitVec.ofNat 64 (portSz lbl)⟩ data = ok a' →
      Q s' a' { σ1 with machineState := ms } := by
    intro s' a' σ1 ms p data x hk hs hst hu hport
    obtain ⟨s1, σ2, hh, -, hs1, Ac1, Lst1, D1, B1, F1⟩ :=
      B.restartRunJ hct hk (by rw [hRun x hk]; rfl)
    have es : s1 = s' := ok_inj (hs1.symm.trans hs)
    have eσ : σ2 = σ1 := (Prod.mk.inj (Set.singleton_eq_singleton_iff.mp (congrArg Prod.fst (hh.symm.trans hst)))).2
    subst s1 σ2
    have J1 := J.ofNat (V' := Z.vs) B1 F1
    have hp : ArchIrqStep arI a a' :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hport⟩)))))
    obtain ⟨Lst2, B2, F2⟩ := B1.msArJ ms a' hu (fun h => hAM _ _ _ h hp)
    exact (J1.ofNat (V' := Z.vs) B2 F2).any arI
  have hD := decode_invocation_ioportXQ arI Z.th B.xtop.rel.1 s a σ lbl lbl.bv (port_label lbl)
    len buf ct hct args hlen hargs hcur htcb B.kern.act first last hfl (by simpa using hl) call hout rfl B.xtop
    (show Q s a σ from J.any arI) hOut hX (cslotAddr sl) blk don fp ex ci sl ec buffer (fun hI => by
      refine Or.inr (decode_invocation_ioport_inQ arI s a σ B.xtop (J.any arI) lbl hI lbl.bv
        ((port_label lbl).1 hI) len buf ct hct args hlen hargs hcur first last hfl (by simpa using hl)
        call (cslotAddr sl) blk don fp ex ci sl ec buffer ?_)
      intro p
      refine WP.spec_mono (B.portInTailJFoot arI hAM hC hct p ⟨BitVec.ofNat 64 (portSz lbl)⟩ call hin
        (fun _ => hval)) ?_
      rintro res ⟨hr, hn, hh⟩
      refine ⟨hr, hn, fun σ1 hs => ?_⟩
      obtain ⟨rr, σy, hY, w, hw, hR, _, _, _, B', F'⟩ := hh σ1 hs
      exact ⟨rr, σy, hY, w, hw, hR, (J.ofNat (V' := Z.vs) B' F').any arI⟩)
  have archOut {inv : Fl4Spec.Fl4Invocation} (h : DecOut m σ inv) :
      ∃ i, inv = .invokeArchObject i := DecOut.liftME_inv h
  -- the I/O-port decoder yields a `spec` arch invocation, which the VM perform does not substitute
  have hbase {i : Fl4Spec.Fl4ArchInvocation} (h : DecOut m σ (.invokeArchObject i)) :
      Fl4Spec.fl4PerformInvocationVF (Z := Unit) on rc blk call don (.base (.invokeArchObject i)) =
        Fl4Spec.fl4PerformInvocation blk call don (.invokeArchObject i) := by
    refine VirtF13.fl4PerformInvocationVF_base on rc blk call don _ ?_
    obtain ⟨j, hj⟩ := DecOut.liftME2_inv (f := Fl4Spec.Fl4Invocation.invokeArchObject)
      (g := Fl4Spec.Fl4ArchInvocation.spec) h
    cases hj
    exact id
  rcases hD with hD | hD
  · refine WP.spec_mono hD ?_
    rintro res (⟨e, hr, hs, ⟨e', hde, he⟩, hQ⟩ | ⟨inv, hde, σ1, hs, y, hy, ⟨_, _, hret, -⟩, hQ⟩)
    · exact Or.inl (Or.inl ⟨e, hr, hs, ⟨e', run_liftME_err hde, he⟩, hQ⟩)
    · obtain ⟨i, rfl⟩ := archOut hde
      rcases hret with ⟨hr, hy1⟩ | ⟨_, hy1⟩
      · exact Or.inl (Or.inr ⟨_, hde.liftME, σ1, hs, y, by rw [hbase hde]; exact hy, Or.inl ⟨hr, hy1, hQ⟩⟩)
      · exact (noPortPreemption blk call don i σ1 y hy hy1).elim
  · refine WP.spec_mono hD ?_
    rintro res (⟨e, hr, hs, ⟨e', hde, he⟩, hQ⟩ | ⟨hr, hn, inv, hde, σ1, hs, rr, σy, hy, z, hz, ht, hQ⟩)
    · exact Or.inr (Or.inl ⟨e, hr, hs, ⟨e', run_liftME_err hde, he⟩, hQ⟩)
    · obtain ⟨i, rfl⟩ := archOut hde
      exact Or.inr (Or.inr ⟨hr, hn, _, hde.liftME, σ1, hs, rr, σy, by rw [hbase hde]; exact hy, z, hz, ht, hQ⟩)

end

/-- **The extended decoder on an untyped cap** (module docstring): `fl4DecodeUntypedInvocationV`'s single outcome,
mapped to `.base (.invokeUntyped _)`. -/
theorem decV_untyped_run {fp : Bool} {slbl : Fl4Spec.Data} {args : List Fl4Spec.Data} {ci : Fl4Spec.CapRef}
    {sl : Fl4Spec.CslotPtr} {excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)} {buffer : Option Fl4Spec.ObjRef}
    {dev : Bool} {p : Fl4Spec.ObjRef} {sb fi : Nat} {σ : Fl4Spec.State Unit}
    {r : Except Fl4Spec.SyscallError Fl4Spec.UntypedInvocation}
    (h : (Fl4Spec.fl4DecodeUntypedInvocationV (Z := Unit) slbl args sl (.untypedCap dev p sb fi)
      (excaps.map Prod.fst)).run σ = ({(r, σ)}, False)) :
    (Fl4Spec.fl4DecodeInvocationV (Z := Unit) fp slbl args ci sl (.untypedCap dev p sb fi) excaps buffer).run σ =
      ({(r.map fun i => Fl4Spec.Fl4InvocationV.base (.invokeUntyped i), σ)}, False) := by
  by_cases hg : Fl4Spec.untypedVtxGate slbl args (excaps.map Prod.fst)
  · rw [decV_untyped_gate hg σ]
    unfold Fl4Spec.fl4DecodeUntypedInvocationV at h
    rw [if_pos hg] at h
    have h2 : (({((.error (.invalidArgument 0) : Except Fl4Spec.SyscallError Fl4Spec.UntypedInvocation), σ)},
        False) : Set _ × Prop) = ({(r, σ)}, False) := h
    simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, and_true] at h2
    subst h2; rfl
  · rw [fl4DecodeUntypedInvocationV_open hg] at h
    unfold Fl4Spec.fl4DecodeInvocationV
    dsimp only
    rw [if_neg hg]
    cases r with
    | ok i => exact run_liftME_ok (run_liftME_ok h)
    | error e => exact run_liftME_err (run_liftME_err h)

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched

set_option maxHeartbeats 4000000 in
/-- **The decoded untyped invocation through FL4's dispatcher at `VmEptState`** (module docstring):
`VmEptState.decodeUt` with the dispatcher's untyped arm and `decV_untyped_run`. -/
theorem VmEptState.decodeUtDisp [Fl4Proofs.P1.PlainStore st] {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    {MR : A → Fl4Spec.MachineState → Prop}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z] (hni : Entered σ)
    (hA : P0.ArchTotal arI) (hag : ∀ r, arI.virtualization ar = ok r → r.val = Fl4Spec.virtKind.code)
    (hVA : ZvVirtAgree arI) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (lbl : U64) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    {p sb fi : U64} {dev : Bool} (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi dev))
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraRel Z.th (L.mem s) x0 (excaps.map Prod.fst))
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hc0 : Z.c = 0#u64)
    (hBO : BufObjHyp Z.B σ) (hAF : ArchFitHyp H σ) (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hUZ : dev = false → UtZero (L.mem s) Z.G σ) (hUN : dev = false → UtNodesJ (L.mem s) Z.G (L.ksb s))
    (hDA : dev = true → DevApart (L := L) Z.th H Z.G Cs s) (hDF : dev = true → DevFreeT (L.mem s) Z.G σ)
    (hGP : dev = true → DevGpm (L.mem s) Z.G σ)
    (hAK : ARKeep arI AR) (hnd : Fl4Spec.numDomains = 1) (hMP : MachPlat arI MR) (hPA : PPPlatA arI AR)
    (hrcb : Fl4Spec.resetChunkBits = 16)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → Fl4Spec.scActive y = true →
      Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hVM : (∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx))) → ∀ s1,
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1))
    (hMR : MR ar σ.machineState) (hVT : ValidMachineTime σ) (hVIM : ValidIrqMasks σ)
    (onCore remoteCur : Fl4Spec.ObjRef → Bool) (blk call don fp : Bool) (ci : Fl4Spec.CapRef)
    (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s ar lbl length (cslotAddr (pp.bv, idx)) (.Untyped p sb fi dev) blk call don fp
      buf extra ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don
        (specDecV fp slbl (args.map UScalar.bv) ci (pp.bv, idx) (.Untyped p sb fi dev) excaps buffer) s res ⦄ := by
  rw [decode_invocation_untyped_eq arI s ar lbl length _ p sb fi dev blk call don fp buf extra ct hct]
  refine WP.spec_mono (J.decodeUt hni hA hag hVA hCap lbl slbl hlbl length buf ct hct args hlen hargs hpp hidx hcap
    extra x0 hx0 (excaps.map Prod.fst) hex hfan hc0 hBO hAF hRU hUZ hUN hDA hDF hGP hAK hnd hMP hPA hrcb hRd0 hnq hVM
    hMR hVT hVIM) ?_
  rintro res (⟨e, e', rfl, hm, he⟩ | ⟨inv, hm, σ1, hst, hr⟩)
  · exact Or.inl ⟨e, rfl, rfl, ⟨e', decV_untyped_run hm, Or.inl he⟩, J.any arI⟩
  · refine Or.inr ⟨_, DecOut.of_eq (decV_untyped_run hm), σ1, hst, ?_⟩
    rcases hr with ⟨h1, σ', hy, V', X', XL', Z', H', Cs', Ac', Lst', D', hJ⟩ | ⟨h1, σ', hy, V', X', XL', hP⟩
    · exact ⟨_, perfNil_ok hy, Or.inl ⟨h1, rfl, hJ.any arI⟩⟩
    · exact ⟨_, perfNil_err hy, Or.inr ⟨h1, rfl, V', X', XL', hP⟩⟩

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P3.Ipc Fl4Proofs.P1

/-- **Every VM-side arm of FL4's dispatcher at `VmEptState`, in `VDispPostVE`'s form** (module docstring): one
field per existing decode top, each with that top's own hypotheses. -/
structure VDispAll (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop)
    (onCore remoteCur : Fl4Spec.ObjRef → Bool) (V X : Set U64) (XL : U64 → Nat) (Z : XSets) (H : P1.Heap)
    (Cs Ac : Set U64) (Lst : U64 → List U64) (D : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) : Prop where
  /-- CNode labels 25–32 (`VmEptState.cnodeDecodeAll`). -/
  cnode : ∀ (_hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (_hK : ARKeep arI AR)
    (_hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (_hnd : Fl4Spec.numDomains = 1) (_hM : MachPlatC arI MR) (_hKD : MRKeepD arI MR) (_hPA : PPPlatA arI AR)
    (_hAM : ARMask arI AR) [VxE Z] (_hsg : SpecGlob σ) (_hp0 : PPR0 σ) (_hmv : MRV MR a σ)
    (_hQ : ∀ e, EpQPre σ e) (lbl : U64) (_hrd : 25 ≤ lbl.val ∧ lbl.val ≤ 32) (slbl : Fl4Spec.Data)
    (_hlbl : Fl4Spec.genInvocationType slbl = cnodeLabelOf lbl) (length buf ct : U64)
    (_hct : sched.cur_thread st s = ok ct) (args : List U64) (_hlen : length.val = args.length)
    (_hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (_hAs : AbsSlot Z.th sl) (p r gs g : U64)
    (_hsc : capV (L.mem s) (cslotAddr sl) = .CNode p r gs g) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (x0 x1 : U64) (_hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (_hx1 : Aeneas.Std.Array.index_usize extra 1#usize = ok x1) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (_hex : ExtraRel2 Z.th (L.mem s) x0 x1 (excaps.map Prod.fst)) (blk call don fp : Bool) (ci : Fl4Spec.CapRef)
    (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.CNode p r gs g) blk call don fp buf extra
      ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don
        (specDecV fp slbl (args.map UScalar.bv) ci sl (.CNode p r gs g) excaps buffer) s res ⦄
  /-- A VCPU cap, including replies written by the decoder. -/
  vcpu : ∀ (hK : ARKeep arI AR) (hSy : ZvSyncKeep arI AR) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (hAT : P0.ArchTotal arI) {p lbl len buf ct : U64} (hp : p ∈ V) (hcan : Canonical p)
    (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (blk call don fp : Bool) (hbuf : BufOut V buf) (ex : Array obj.Slot 3#usize)
    (args : List Fl4Spec.Data) (hargs : VArgs st s ct buf len args)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (he : ExtraOK Z.th (L.mem s) ex ec)
    (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Vcpu p) blk call don fp buf ex ⦃ res =>
      let m := specDecV fp lbl.bv args ci sl (.Vcpu p) ec buffer
      VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don m s res ∨
        VDispReplyVE (L := L) arI (AR := AR) onCore remoteCur σ blk call don m ct s res ⦄
  /-- Direct invocation of an I/O port, including ports owned by a VCPU. -/
  ioPort : ∀ (hAM : ARMask arI AR) (hAT : P0.ArchTotal arI) {lbl len buf ct : U64}
    (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct) (hval : PortInValAt arI a σ)
    (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) {first last owner : U64}
    (hcap : capV (L.mem s) (cslotAddr sl) = .IoPort first last owner)
    (blk call don fp : Bool) (ex : Array obj.Slot 3#usize) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.IoPort first last owner) blk call don fp buf ex ⦃ res =>
      let m := specDecV fp lbl.bv (args.map (·.bv)) ci sl (.IoPort first last owner) ec buffer
      VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don m s res ∨
        VDispReplyVE (L := L) arI (AR := AR) onCore remoteCur σ blk call don m ct s res ⦄
  /-- A native PageMap on an EPT-mapped frame is rejected. -/
  frameMapReject : ∀ {ct : U64} (hct : sched.cur_thread st s = ok ct) (p rt asid va len buf : U64)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageMap len (cslotAddr sl)
      (.Frame p sz rt dev true true asid va) blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don (specDecV fp fl4_abi.label.X86PageMap.bv
          args ci sl (.Frame p sz rt dev true true asid va) ec buffer) s res ⦄
  /-- An EPT-mapped frame at GetAddress, which replies in the decoder. -/
  frameGetAddr : ∀ {ct lbl p rt asid va len buf : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (hlbl : FrameLabel lbl lbl.bv) (hg : lbl = fl4_abi.label.X86PageGetAddress)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt dev true true asid va)
      blk call don fp buf ex ⦃ res =>
        VDispReplyVE (L := L) arI (AR := AR) onCore remoteCur σ blk call don
          (specDecV fp lbl.bv args ci sl (.Frame p sz rt dev true true asid va) ec buffer) ct s res ⦄
  /-- Labels outside the frame decoder on an EPT-mapped frame. -/
  frameOther : ∀ {ct lbl : U64} (hct : sched.cur_thread st s = ok ct) (hlbl : FrameLabel lbl lbl.bv)
    (hm : lbl ≠ fl4_abi.label.X86PageMap) (hu : lbl ≠ fl4_abi.label.X86PageUnmap)
    (hg : lbl ≠ fl4_abi.label.X86PageGetAddress) (ht : lbl ≠ fl4_abi.label.X86PageTestAndClearAccessed)
    (hd : lbl ≠ fl4_abi.label.X86PageDeriveSubframe) (p rt asid va len buf : U64)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr sl) (.Frame p sz rt dev true true asid va)
      blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don
          (specDecV fp lbl.bv args ci sl (.Frame p sz rt dev true true asid va) ec buffer) s res ⦄
  /-- A large EPT-mapped frame can derive ordinary unmapped subframe caps. -/
  frameDerive : ∀ {ct len buf pc p rt asid va : U64} {idx : List Bool} (hpc : Z.th pc = some (.cnode idx.length))
    (hct : sched.cur_thread st s = ok ct)
    {sz : capability.FrameSize} {dev : Bool}
    (hc : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame p sz rt dev true true asid va))
    (args : List U64) (hlen : len.val = args.length)
    (hargs : ∀ i : U64, ∀ v, args[i.val]? = some v → msg.syscall_arg st s ct buf i = ok v)
    (blk call don fp : Bool) (ex : Array obj.Slot 3#usize) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : JVsExtra (L := L) Z s ex ec)
    (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageDeriveSubframe len (cslotAddr (pc.bv, idx))
      (.Frame p sz rt dev true true asid va) blk call don fp buf ex ⦃ res =>
        VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don
          (specDecV fp fl4_abi.label.X86PageDeriveSubframe.bv (args.map UScalar.bv) ci (pc.bv, idx)
            (.Frame p sz rt dev true true asid va) ec buffer) s res ⦄
  /-- TestAndClearAccessed on an EPT-mapped cap still walks the native ASID table. -/
  frameTac : ∀ {ct len buf p rt asid va : U64} (hct : sched.cur_thread st s = ok ct) (hRun : ZvCtRun σ ct)
    (sz : capability.FrameSize) (dev blk call don fp : Bool) (sl : Fl4Spec.CslotPtr)
    (hsl : AbsSlot Z.th sl) (hc : capV (L.mem s) (cslotAddr sl) = .Frame p sz rt dev true true asid va)
    (ex : Array obj.Slot 3#usize) (args : List Fl4Spec.Data) (ci : Fl4Spec.CapRef)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a fl4_abi.label.X86PageTestAndClearAccessed len (cslotAddr sl)
      (.Frame p sz rt dev true true asid va) blk call don fp buf ex ⦃ res =>
        VDispReplyVE (L := L) arI (AR := AR) onCore remoteCur σ blk call don
          (specDecV fp fl4_abi.label.X86PageTestAndClearAccessed.bv args ci sl
            (.Frame p sz rt dev true true asid va) ec buffer) ct s res ⦄
  /-- An invoked `Ept` cap, every label (`VmEptState.eptDecode`). -/
  ept : ∀ {lbl len ptr level asid va : U64} {m : Bool} (block call cd fp : Bool) (buf : U64)
    (ex : Array obj.Slot 3#usize) {pc : U64} {r : Nat} (_hpc : Z.th pc = some (.cnode r)) {idx : List Bool}
    (_hidx : idx.length = r) (_hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Ept ptr level m asid va))
    (args : List Fl4Spec.Data) (_hV : VArgs st s (L.curW s) buf len args)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (_hex : ExtraSRel Z.th (L.mem s) (exAt ex 0) ec)
    (fp' : Bool) (cref : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Ept ptr level m asid va) block call cd fp
      buf ex ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ block call cd
        (specDecV fp' lbl.bv args cref (pc.bv, idx) (.Ept ptr level m asid va) ec buffer) s res ⦄
  /-- A `Frame` cap at `X86PageMapEPT` (`VmEptState.frameEptDecode`). -/
  frameEpt : ∀ {lbl len ptr rights asid va : U64} {size : capability.FrameSize} {dev m ep : Bool}
    (_hlb : lbl.val = Fl4Spec.fl4PageMapEptLabel) (block call cd fp : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (_hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (_hidx : idx.length = r)
    (_hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame ptr size rights dev m ep asid va))
    (args : List Fl4Spec.Data) (_hV : VArgs st s (L.curW s) buf len args)
    (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (_hex : ExtraSRel Z.th (L.mem s) (exAt ex 0) ec)
    (fp' : Bool) (cref : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame ptr size rights dev m ep asid va)
      block call cd fp buf ex ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ block call cd
        (specDecV fp' lbl.bv args cref (pc.bv, idx) (.Frame ptr size rights dev m ep asid va) ec buffer) s res ⦄
  /-- An EPT-mapped `Frame` cap at `X86PageUnmap` (`VmEptState.frameUnmapDecode`). -/
  frameUnmap : ∀ {lbl len ptr rights asid va : U64} {size : capability.FrameSize} {dev : Bool}
    (_hl : lbl = fl4_abi.label.X86PageUnmap) (block call cd fp : Bool) (buf : U64) (ex : Array obj.Slot 3#usize)
    {pc : U64} {r : Nat} (_hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (_hidx : idx.length = r)
    (_hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Frame ptr size rights dev true true asid va))
    (args : List Fl4Spec.Data) (ec : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (fp' : Bool) (cref : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len (cslotAddr (pc.bv, idx)) (.Frame ptr size rights dev true true asid va)
      block call cd fp buf ex ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ block call cd
        (specDecV fp' lbl.bv args cref (pc.bv, idx) (.Frame ptr size rights dev true true asid va) ec buffer) s res ⦄
  /-- An `AsidPool` cap at `X86ASIDPoolAssign` with an unmapped level-0 `Ept` first extra cap
  (`VmEptState.poolAssignDecode`). -/
  pool : ∀ (ptr base : U64) {slot : U64} (_hsl : IsSlot Z.th slot)
    (_hcap : capAt (L.mem s) slot = ok (.AsidPool ptr base)) {lbl : U64} (_hl : lbl = fl4_abi.label.X86ASIDPoolAssign)
    (len : U64) (block call cd fp : Bool) (buf : U64) (ex : Array obj.Slot 3#usize) {pc : U64} {r : Nat}
    (_hpc : Z.th pc = some (.cnode r)) {idx : List Bool} (_hidx : idx.length = r)
    (_hex : vspace.extra ex 0#usize = ok (some (cslotAddr (pc.bv, idx))))
    {ptr1 asid0 va0 : U64} (_hcx : capAt (L.mem s) (cslotAddr (pc.bv, idx)) = ok (.Ept ptr1 0#u64 false asid0 va0))
    (args : List Fl4Spec.Data) (fp' : Bool) (cref : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr)
    (rest : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl len slot (.AsidPool ptr base) block call cd fp buf ex ⦃ res =>
      VDispPostVE (L := L) arI AR MR onCore remoteCur σ block call cd
        (specDecV fp' lbl.bv args cref sl (.AsidPool ptr base)
          ((absCap (.Ept ptr1 0#u64 false asid0 va0), (pc.bv, idx)) :: rest) buffer) s res ⦄
  /-- `TCBSetEPTRoot` on an invoked `Thread` cap (`VmEptState.decodeSetEpt`). -/
  setEpt : ∀ (length slot : U64) (p : U64) (blk call don : Bool) (buf : U64)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (_hstall : smp.remote_tcb_stall st arI s a p = ok (s, a)) (x0 : U64)
    (_hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (cps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (_hex : ExtraSRel Z.th (L.mem s) x0 cps)
    (slbl : Fl4Spec.Data) (_hl : Fl4Spec.dataToNat slbl = Fl4Spec.fl4SetEptRootLabel) (args : List Fl4Spec.Data)
    (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr) (buffer : Option Fl4Spec.ObjRef)
    (_ht : Z.th p = some .tcb) (_hsl : IsSlot Z.th slot) (_hcs : capV (L.mem s) slot = .Thread p),
    syscall.decode_invocation st arI s a fl4_abi.label.TCBSetEPTRoot length slot (.Thread p) blk call don false buf
      extra ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don
        (specDecV false slbl args ci sl (.Thread p) cps buffer) s res ⦄
  /-- An invoked `Untyped` cap, every label (`VmEptState.decodeUtDisp`). -/
  ut : ∀ [VxE Z] (_hAT : P0.ArchTotal arI) (_hag : ∀ r, arI.virtualization a = ok r → r.val = Fl4Spec.virtKind.code)
    (_hCap : ∀ a', VirtSanEq.CapAgree arI a') (lbl : U64) (slbl : Fl4Spec.Data)
    (_hlbl : Fl4Spec.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf ct : U64) (_hct : sched.cur_thread st s = ok ct) (args : List U64)
    (_hlen : length.val = args.length)
    (_hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    {pp : U64} {rs : Nat} {idx : List Bool} (_hpp : Z.th pp = some (.cnode rs)) (_hidx : idx.length = rs)
    {p sb fi : U64} {dev : Bool} (_hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi dev))
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64)
    (_hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (_hex : ExtraRel Z.th (L.mem s) x0 (excaps.map Prod.fst))
    (_hfan : Fl4Spec.retypeFanOutLimit = 256#64) (_hc0 : Z.c = 0#u64)
    (_hBO : BufObjHyp Z.B σ) (_hAF : ArchFitHyp H σ) (_hRU : RegionUnrefAt (L := L) H Cs D s)
    (_hUZ : dev = false → UtZero (L.mem s) Z.G σ) (_hUN : dev = false → UtNodesJ (L.mem s) Z.G (L.ksb s))
    (_hDA : dev = true → DevApart (L := L) Z.th H Z.G Cs s) (_hDF : dev = true → DevFreeT (L.mem s) Z.G σ)
    (_hGP : dev = true → DevGpm (L.mem s) Z.G σ)
    (_hAK : ARKeep arI AR) (_hnd : Fl4Spec.numDomains = 1) (_hMP : MachPlat arI MR) (_hPA : PPPlatA arI AR)
    (_hrcb : Fl4Spec.resetChunkBits = 16)
    (_hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → Fl4Spec.scActive y = true →
      Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (_hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (_hVM : (∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx))) → ∀ s1,
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1))
    (_hMR : MR a σ.machineState) (_hVT : ValidMachineTime σ) (_hVIM : ValidIrqMasks σ)
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef),
    syscall.decode_invocation st arI s a lbl length (cslotAddr (pp.bv, idx)) (.Untyped p sb fi dev) blk call don fp
      buf extra ⦃ res => VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don
        (specDecV fp slbl (args.map UScalar.bv) ci (pp.bv, idx) (.Untyped p sb fi dev) excaps buffer) s res ⦄

set_option maxHeartbeats 4000000 in
/-- **Every existing `VmEptState` decode top through FL4's dispatcher, in `VDispPostVE`'s form** (module
docstring). Shared premises: `ArchRefines arI AR` [P], `ZvVirtAgree arI` [P] (existing); the rest per field. -/
theorem VmEptState.decodeDisp [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop}
    {MR : A → Fl4Spec.MachineState → Prop} (hA : ArchRefines arI AR) (hVA : ZvVirtAgree arI)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (onCore remoteCur : Fl4Spec.ObjRef → Bool) :
    VDispAll (L := L) arI AR MR onCore remoteCur V X XL Z H Cs Ac Lst D s a σ := by
  constructor
  · intro hD hK hticks hnd hM hKD hPA hAM _ hsg hp0 hmv hQ lbl hrd slbl hlbl length buf ct hct args hlen hargs sl
      hAs p r gs g hsc extra x0 x1 hx0 hx1 excaps hex blk call don fp ci buffer
    exact WP.spec_mono (VmEptState.cnodeDecodeAll arI hA hD hK hVA hticks hnd hM hKD hPA hAM J hni hsg hp0 hmv hQ
      lbl hrd slbl hlbl length buf ct hct args hlen hargs sl hAs p r gs g hsc extra x0 x1 hx0 hx1 excaps hex
      blk call don fp ci buffer) fun _ h => h.toDisp arI J onCore remoteCur blk call don
  · intro hK hSy hCap hAT p lbl len buf ct hp hcan hct hRun blk call don fp hbuf ex args hargs ec he ci sl buffer
    exact J.vcpuDisp hK hSy hVA hCap hAT hp hcan hct hRun blk call don fp hbuf ex args hargs ec he
      onCore remoteCur ci sl buffer
  · intro hAM hAT lbl len buf ct hct hRun hval args hlen hargs sl hAs first last owner hcap blk call don fp ex ci ec buffer
    exact J.ioPortDisp arI hAM hAT hct hRun hval args hlen hargs sl hAs hcap blk call don fp ex ci ec buffer onCore remoteCur
  · intro ct hct p rt asid va len buf sz dev blk call don fp sl ex args ci ec buffer
    exact J.frameMapEptReject arI hct p rt asid va len buf sz dev blk call don fp sl ex args ci ec buffer onCore remoteCur
  · intro ct lbl p rt asid va len buf hct hRun hlbl hg sz dev blk call don fp sl ex args ci ec buffer
    exact J.frameGetAddrDisp arI hct hRun hlbl hg sz dev blk call don fp sl ex args ci ec buffer onCore remoteCur
  · intro ct lbl hct hlbl hm hu hg ht hd p rt asid va len buf sz dev blk call don fp sl ex args ci ec buffer
    exact J.frameOtherDisp arI hct hlbl hm hu hg ht hd p rt asid va len buf sz dev blk call don fp sl ex args ci ec buffer
      onCore remoteCur
  · intro ct len buf pc p rt asid va idx hpc hct sz dev hc args hlen hargs blk call don fp ex ci ec hex buffer
    exact J.frameDeriveDisp arI hni hpc hct hc args hlen hargs blk call don fp ex ci ec hex buffer onCore remoteCur
  · intro ct len buf p rt asid va hct hRun sz dev blk call don fp sl hsl hc ex args ci ec buffer
    exact J.frameTacDisp arI hct hRun sz dev blk call don fp sl hsl hc ex args ci ec buffer onCore remoteCur
  · intro lbl len ptr level asid va m block call cd fp buf ex pc r hpc idx hidx hcx args hV ec hex fp' cref buffer
    exact WP.spec_mono (J.eptDecode hni hA block call cd fp buf ex hpc hidx hcx args hV ec hex fp' cref buffer)
      fun _ h => h.toDisp arI J hni onCore remoteCur block call cd
  · intro lbl len ptr rights asid va size dev m ep hlb block call cd fp buf ex pc r hpc idx hidx hcx args hV ec hex
      fp' cref buffer
    exact WP.spec_mono (J.frameEptDecode hni hVA hlb block call cd fp buf ex hpc hidx hcx args hV ec hex fp' cref
      buffer) fun _ h => h.toDisp arI J hni onCore remoteCur block call cd
  · intro lbl len ptr rights asid va size dev hl block call cd fp buf ex pc r hpc idx hidx hcx args ec fp' cref buffer
    exact WP.spec_mono (J.frameUnmapDecode hni hA hl block call cd fp buf ex hpc hidx hcx args ec fp' cref buffer)
      fun _ h => h.toDisp arI J hni onCore remoteCur block call cd
  · intro ptr base slot hsl hcap lbl hl len block call cd fp buf ex pc r hpc idx hidx hex ptr1 asid0 va0 hcx args fp'
      cref sl rest buffer
    exact WP.spec_mono (J.poolAssignDecode hni ptr base hsl hcap hl len block call cd fp buf ex hpc hidx hex hcx args
      fp' cref sl rest buffer) fun _ h => h.toDisp arI J hni onCore remoteCur block call cd
  · intro length slot p blk call don buf extra hstall x0 hx0 cps hex slbl hl args ci sl buffer ht hsl hcs
    exact WP.spec_mono (VmEptState.decodeSetEpt arI hA J hni length slot p blk call don buf extra hstall x0 hx0 cps
      hex slbl hl args ci sl buffer ht hsl hcs) fun _ h => h.toDisp arI J onCore remoteCur blk call don
  · intro _ hAT hag hCap lbl slbl hlbl length buf ct hct args hlen hargs pp rs idx hpp hidx p sb fi dev hcap extra x0
      hx0 excaps hex hfan hc0 hBO hAF hRU hUZ hUN hDA hDF hGP hAK hnd hMP hPA hrcb hRd0 hnq hVM hMR hVT hVIM blk call
      don fp ci buffer
    exact J.decodeUtDisp hni hAT hag hVA hCap lbl slbl hlbl length buf ct hct args hlen hargs hpp hidx hcap extra x0
      hx0 excaps hex hfan hc0 hBO hAF hRU hUZ hUN hDA hDF hGP hAK hnd hMP hPA hrcb hRd0 hnq hVM hMR hVT hVIM onCore
      remoteCur blk call don fp ci buffer

end

end

end Fl4Proofs.P3
