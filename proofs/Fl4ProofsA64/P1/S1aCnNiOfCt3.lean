/-
P1 (aarch64, A64-P1 Wave-22 slot 5, part 5): **`[S] hNI` and `[S] hNIp` of the C3 arms discharged from the chain's `SysL.ct : CtOff`**.

* **`lookup_op_ni_ofSlot`**: S1aCnNiOfCt's `lookup_op_ni` for the cap of any `OS` slot and either `b0` (`RootOK` from `SlotTy`, `CtOffP` from `CtOff`;
  a non-CNode root makes the lookup return an error, so the post is vacuous there). `lookup_pivot_slot` is `lookup_slot_for_cnode_op … true`.
* **`SnDecC3'`**: S1aCnRtVC's `SnDecC3` without its `hNI` / `hNIp` conjunct; **`SnDecC3'.toSnDecC3`**: both from `lookup_op_ni_ofSlot` at the inner chain
  state (`hNI` at the invoked slot `r1.slot ∈ OS`, `hNIp` at each non-null extra slot, `SysPlace.ext`).
* **`KDec.ofSnC3'`**, **`syscall.syscall.sendC3.entK'`**, **`syscall.syscall.callC3.entK'`**: S1aKsbWire's `sendC3.entK` / `callC3.entK` over `SnDecC3'`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDecC3'` (the lookups' facts without `hNI` / `hNIp`); the per-run `SnPreG` / `CaPreG`. No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aCnNiOfCt

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg Rp Nt : Set U64} {H : Heap}

local notation "wa" => core.num.U64.wrapping_add

/-- **The CNode-op lookup from the cap of an `OS` slot returns no IRQ-node slot** (module docstring). -/
theorem lookup_op_ni_ofSlot {OS : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) (hCt : CtOff st (L.ksb s) OS s)
    {x : U64} (hx : x ∈ OS) (b0 : Bool) (i d : U64) :
    cspace.lookup_slot_for_cnode_op st s b0 (capA st s x) i d ⦃ r => ∀ y, r = .Ok y → ¬ IslN (L.ksb s) y ⦄ := by
  have hd : capability.Cap.decode (L.mem s x) (L.mem s (wa x 8#u64)) = ok (capA st s x) := by
    rw [← DPF.slot_cap_dec]; exact capA_eq s x
  exact lookup_op_ni hT hCt b0 _
    ⟨⟨((hT x hx).1 _ hd).2, fun p r g b e => by rw [e] at hd; exact decode_rad hd⟩, hCt x hx⟩ i d

variable {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

variable (st) in
/-- **`SnDecC3` without `hNI` / `hNIp`** (module docstring). -/
def SnDecC3' (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmC3 cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- **`SnDecC3'` gives `SnDecC3` at a chain state** (module docstring). -/
theorem SnDecC3'.toSnDecC3 {s : S} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (h : SnDecC3' st H Cs OS U Ac s cptr) : SnDecC3 st H Cs OS U Ac s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨hsn, Dp, Pp'⟩ := h r1 cap buf info e er ec ei eb ee
  refine ⟨hsn, Dp, Pp', fun p r g b hc => ⟨cnNI_ofCt Pp'.ty D.ch.sys.ct Pp'.src ec p r g b hc, ?_⟩⟩
  intro _ e0 he0 hne i d
  unfold cspace.lookup_pivot_slot
  exact lookup_op_ni_ofSlot Pp'.ty D.ch.sys.ct (Pp'.ext e0 he0 hne) true i d

/-- **`KDec.ofSnC3` over `SnDecC3'`.** -/
theorem KDec.ofSnC3' (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDecC3' st H Cs OS U Ac s cptr) (call blk don fp : Bool) :
    KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a cptr call blk don fp :=
  KDec.ofSnC3 hA D (hDec.toSnDecC3 D) call blk don fp

set_option maxHeartbeats 2000000 in
/-- **The `Send` / `NBSend` arms over the C3 arms without `[S] hNI` / `hNIp`** (S1aKsbWire's `sendC3.entK` over `SnDecC3'`). -/
theorem syscall.syscall.sendC3.entK' (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : SnPreG st ar (fun s c => SnDecC3' st H Cs OS U Ac s c) H Cs OS Ac extra slot blk s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (syscall.send_range hnum) D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.sendGen.chainDK hA _ hnum D2 (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c)
      hQ (fun _ h => KDec.ofSnC3' hA D2 h _ _ _ _)) hU

set_option maxHeartbeats 2000000 in
/-- **`SysCall` over the C3 arms without `[S] hNI` / `hNIp`** (S1aKsbWire's `callC3.entK` over `SnDecC3'`). -/
theorem syscall.syscall.callC3.entK' (hA : P0.ArchTotal ar) {s : S} (a : A)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : CaPreG st ar (fun s c => SnDecC3' st H Cs OS U Ac s c) H Cs OS Ac extra slot s a)
    (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a fl4_abi.syscall.SysCall false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a syscall.call_range D Pz hpre
    (fun hQ D2 => syscall.dispatch_syscall.callGen.chainDK hA _ D2 (Dec := fun s c => SnDecC3' st H Cs OS U Ac s c) hQ
      (fun _ h => KDec.ofSnC3' hA D2 h _ _ _ _)) hU

end Fl4ProofsA64.P1.W7.R.ST
