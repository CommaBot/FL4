/-
P3 (line mmuAD, gen 42b67, option (b) step b4, first part): **`handle_invocation`'s native arms at `VmEptState`** —
the pieces HandleTopG's `handle_invocation_refinesMXPG` asks at `X` = `VEAny` (P3/VmDisp) besides the decode,
each a native `JAtZB` arm with the native footprint `NatFoot` transported by P3/EptReport's `VmEptState.ofNat`:

* **`VmEptState.handleFaultV`**: `handle_fault` of a cap fault (`hFL` / the fault side of `hrr`): P3/XTopJointFaultRecv's
  `JAtZB.faultHypJZ` (every handler cap; post `JAtN`, P3/XTopJointNoFault). **`VmEptState.extraV`**: the extra caps'
  lookups both succeed or both fault with `CapFaultCorr` (P3/FrontEndExtra's `JAtZB.extraJ`).
* **`VmEptState.flTailV`**: the success tail (`hRepS`): P3/XTopJointReplyTail's `JAtZB.flTailJ`.
* **`VmEptState.replyFailV`**: the decode-error reply (`hRepF`, `rep = true`): `JAtZB.replyFailJ`.
* **`VEAny.repS`** / **`VEAny.repF`**: the two in `handle_invocation_refinesMXPG`'s shape (every `VEAny` state).

No named premise; no route through `JAtZV3`. No existing statement changed. New file.
-/
import Fl4Proofs.P3.VmDisp
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
  {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Endp

/-- **`handle_fault` of a cap fault at `VmEptState`** (module docstring). -/
theorem VmEptState.handleFaultV (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    {f : error.Fault} {f' : Fl4Spec.Fault} (hf : CapFaultCorr f f') :
    faults.handle_fault st arI s a ct f ⦃ r => ∃ z ∈ (Fl4Spec.handleFault (Z := Unit) ct.bv f' σ).1,
      RelTopM (L := L) r.1 z.2 ∧ VEAny (L := L) arI AR r.1 r.2 z.2 ⦄ :=
  WP.spec_mono (J.1.1.faultHypJZ hAT hni hct hnq hvfh hf) fun _ ⟨z, hz, hR, _, _, _, _, B', F⟩ =>
    ⟨z, hz, hR, (J.ofNat B' F).any arI⟩

/-- **The extra caps' lookups at `VmEptState`** (module docstring). -/
theorem VmEptState.extraV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s ct = ok info)
    {mi : Fl4Spec.MessageInfo} (hmi : Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False))
    {buf : U64} (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf)
    {buffer : Option Fl4Spec.ObjRef}
    (hbuffer : Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False))
    {r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault}
    (hr2 : ipc.lookup_extra_caps st s ct buf info = ok r2)
    {er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr))}
    (her : (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False)) :
    (∃ e exs, r2 = .Ok e ∧ er = .ok exs) ∨ (∃ f f', r2 = .Err f ∧ er = .error f' ∧ CapFaultCorr f f') :=
  J.1.1.extraJ J.1.1.xferH.1 J.1.1.xferH.2.1 hct hinfo hmi hbuf hbuffer hr2 her

/-- **The success tail at `VmEptState`** (module docstring). -/
theorem VmEptState.flTailV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {ct : U64}
    (hcur : σ.curThread = ct.bv) (call : Bool) :
    flTail (st := st) ct call s a ⦃ res => res.1 = .Ok () ∧
      ∃ z ∈ (specTail call ct.bv [] σ).1, RelTopM (L := L) res.2.1 z.2 ∧ VEAny (L := L) arI AR res.2.1 res.2.2 z.2 ⦄ :=
  WP.spec_mono (J.1.1.flTailJ hcur call) fun _ ⟨h1, z, hz, hR, _, _, B', F⟩ =>
    ⟨h1, z, hz, hR, (J.ofNat B' F).any arI⟩

/-- **The decode-error reply at `VmEptState`** (module docstring). -/
theorem VmEptState.replyFailV (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {ct : U64}
    (hcur : σ.curThread = ct.bv) (is_call : Bool) (e : error.SysError) (e' : Fl4Spec.SyscallError)
    (he : ErrRel (.Sys e) e') :
    ((if is_call then do
        let s2 ← syscall.reply_error st s ct e
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a)
      else ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s, a)) :
      Result ((core.result.Result Unit error.Exc) × S × A)) ⦃ res =>
      res.1 = .Ok () ∧ ∃ z ∈ ((Fl4Spec.NonDet.when is_call <|
        Fl4Spec.fl4ReplyFromKernelError true ct.bv (Fl4Spec.msgFromSyscallError e')) σ).1,
        RelTopM (L := L) res.2.1 z.2 ∧ VEAny (L := L) arI AR res.2.1 res.2.2 z.2 ⦄ :=
  WP.spec_mono (J.1.1.replyFailJ hcur is_call e e' he) fun _ ⟨h1, z, hz, hR, _, B', F⟩ =>
    ⟨h1, z, hz, hR, (J.ofNat B' F).any arI⟩

/-- `handle_invocation_refinesMXPG`'s `hRepS` at `VEAny` (`VmEptState.flTailV`). -/
theorem VEAny.repS (ct : U64) (is_call : Bool) (s1 : S) (a1 : A) (σ' : Fl4Spec.State Unit)
    (_ : RelTopM (L := L) s1 σ') (hX : VEAny (L := L) arI AR s1 a1 σ') (hcur : σ'.curThread = ct.bv) :
    flTail (st := st) ct is_call s1 a1 ⦃ res => res.1 = .Ok () ∧
      ∃ z ∈ (specTail is_call ct.bv [] σ').1, RelTopM (L := L) res.2.1 z.2 ∧
        VEAny (L := L) arI AR res.2.1 res.2.2 z.2 ⦄ :=
  match hX with
  | ⟨_, _, _, _, _, _, _, _, _, J⟩ => J.flTailV arI hcur is_call

/-- `handle_invocation_refinesMXPG`'s `hRepF` at `VEAny` (`VmEptState.replyFailV`, `rep = true`). -/
theorem VEAny.repF {ct : U64} (hcur : σ.curThread = ct.bv) (is_call : Bool) (a1 : A) (e : error.SysError)
    (e' : Fl4Spec.SyscallError) (hX : VEAny (L := L) arI AR s a1 σ) (he : ErrRel (.Sys e) e') :
    ((if is_call then do
        let s2 ← syscall.reply_error st s ct e
        ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s2, a1)
      else ok ((core.result.Result.Ok () : core.result.Result Unit error.Exc), s, a1)) :
      Result ((core.result.Result Unit error.Exc) × S × A)) ⦃ res =>
      res.1 = .Ok () ∧ ∃ z ∈ ((Fl4Spec.NonDet.when is_call <|
        Fl4Spec.fl4ReplyFromKernelError true ct.bv (Fl4Spec.msgFromSyscallError e')) σ).1,
        RelTopM (L := L) res.2.1 z.2 ∧ VEAny (L := L) arI AR res.2.1 res.2.2 z.2 ⦄ :=
  match hX with
  | ⟨_, _, _, _, _, _, _, _, _, J⟩ => J.replyFailV arI hcur is_call e e' he

end

end

end Fl4Proofs.P3
