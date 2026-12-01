/-
P1 (aarch64, gen 145): **CNode Delete / Revoke decode tops to `ArmQI ∧ TabKeepOrZero`** (Architect 08:06Z, item 3;
crates/fl4-core/src/cnode.rs `decode`: the target slot by `lookup_target_slot`, the caller's restart, then
`cdt.revoke` / `cdt.delete` of the target).

* **`cdt.revoke.armQI`**: `cdt.revoke` of an `OS` slot from `DelR ∧ PoolR` to `ArmQI ∧ TabKeepOrZero` (the `DelQ`
  state as MdbDomQ's `cdt.revoke.sysLT` builds it, `DomQ.of_sysL` over the domain `OSN OS (ksb s0)`; MdbRvPool's
  `cdt.revoke.poolR`; `VcCap` at the end by MdbVcCap's `VcCap.of_domQ`; MdbHiVsArm's `ArmQI.ofPR`).
* **`cnode.decode.rvDelQ`**: `cnode.decode` at `CNodeRevoke` / `CNodeDelete`: the label / length checks and a failed
  lookup leave the state (`ArmQI.ofPR` at the decode's state); the target is an `OS` slot covered by a held CNode cap
  (MdbIrqC's `lookup_tgt_irq`), so off the IRQ node (MdbIrqH's `SlotCov.offs`); the restart by MdbHiVsArm's
  `tcb.restart_caller.delRP` (no stall: `Stalled.refl0`); then `cdt.revoke.armQI` or MdbPoolDelR's
  `cdt.delete.armQI`.
* Top **`syscall.decode_invocation.cnodeRvDel_armQI`** (MdbLook's `cnodeG`).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`cdt.revoke.armQIAt`**, **`cnode.decode.rvDelQAt`**,
**`syscall.decode_invocation.cnodeRvDel_armQIAt`** post MdbPoolA's `ArmQIAt` (the same facts at the decode's own `(H,
OS)`); each is the body of the name without `At`, moved, and that name is now its `ArmQIAt.toQI` projection (statement
unchanged).

Named premises: none. Case facts: MdbDelIn's `DelIn`; MdbPoolN's ruled `PoolIdx` at the decode's state (`hPI`); the
class fact `FinKZ` (`hKZ`, MdbPoolDelR).
-/
import Fl4ProofsA64.P1.MdbRvPool
import Fl4ProofsA64.P1.MdbTcbArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- (gen 147, ruling (a)) **`cdt.revoke.armQI` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`cdt.revoke.armQI` its projection). -/
theorem cdt.revoke.armQIAt {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OS) (hF : FrC st OS s0 s) (hZ : ArmVsZ st H OS Vc s0 s) :
    cdt.revoke st ar s a x ⦃ r => ArmQIAt st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have hall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ OSN OS (L.ksb s0) := fun y hy hI => ⟨hy, hI⟩
  refine WP.spec_mono (WP.spec_and (cdt.revoke.poolR I.del I.fin I.tyk I.kl hKZ hPI hall
    ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ Q hx) (cdt.revoke.armVsZ I hKZ R hF hZ hx)) fun _ h => ?_
  obtain ⟨⟨⟨q, _⟩, p⟩, z⟩ := h
  obtain ⟨Ac', hb⟩ := q.jv.1.parts
  exact ArmQIAt.ofPR ⟨q.sys, q.sym⟩ ⟨Ac', hb.blk⟩ (fun _ => VcCap.of_domQ q.dom I.kv q.irq hall) p z.1.toVs

set_option maxHeartbeats 1000000 in
/-- **`cdt.revoke` from `DelR ∧ PoolR` to `ArmQI ∧ TabKeepOrZero`** (module docstring). -/
theorem cdt.revoke.armQI {s0 s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x : U64} (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s)
    (Q : PoolR st OS s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => ArmQI st H Cs OS Vc ia ie s0 r.2.1 ∧ TabKeepOrZero st s0 r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) I.del.heap R.jv R.sys R.vc I.ts I.s2
  rw [R.jv.ksb] at hD
  have hall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ OSN OS (L.ksb s0) := fun y hy hI => ⟨hy, hI⟩
  refine WP.spec_mono (cdt.revoke.poolR I.del I.fin I.tyk I.kl hKZ hPI hall
    ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ Q hx) fun _ h => ?_
  obtain ⟨⟨q, _⟩, p⟩ := h
  obtain ⟨Ac', hb⟩ := q.jv.1.parts
  exact ArmQI.ofPR ⟨q.sys, q.sym⟩ ⟨Ac', hb.blk⟩ (fun _ => VcCap.of_domQ q.dom I.kv q.irq hall) p

set_option hygiene false in
/-- An unchanged exit at the decode's state. -/
local macro "zleaf" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 h0
  | (simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, error.illegal,
      error.truncated]
     exact (WP.spec_ok _).2 h0))

theorem lbl_rv_c : ¬ (fl4_abi.label.CNodeRevoke ≥ fl4_abi.label.CNodeCopy) := by
  unfold fl4_abi.label.CNodeRevoke fl4_abi.label.CNodeCopy; decide

set_option maxHeartbeats 2000000 in
/-- (gen 147, ruling (a)) **`cnode.decode.rvDelQ` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here,
`cnode.decode.rvDelQ` its projection). -/
theorem cnode.decode.rvDelQAt {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have h0 : ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s :=
    ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have hh : Held st OS s cap := ⟨slot, P.src, okinj ((capA_eq s slot).symm.trans hcap)⟩
  have er : tcb.restart_caller st s = sched.set_thread_state st s (L.curW s) sched.TS_RESTART := by
    unfold tcb.restart_caller; rw [cur_thread_ok, bind_ok]
  have hnc : ¬ (lbl ≥ fl4_abi.label.CNodeCopy) := by
    rcases hl with rfl | rfl
    · exact lbl_rv_c
    · exact lbl_c1
  unfold cnode.decode
  simp only [error.illegal, error.truncated, bind_ok]
  split
  · zleaf
  split
  · zleaf
  split
  · zleaf
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun idx _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun dep _ => ?_
  refine WP.spec_bind (lookup_tgt_irq P.heap P.ty B.cn cap hc hh idx dep) fun r hr => ?_
  rcases r with v | e
  swap
  · zleaf
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hv, hvc, -, -⟩ := hr v rfl
  have hvI : ¬ IslN (L.ksb s) v := (SlotCov.offs P.heap B hvc).1
  have hst := tcb.restart_caller.delRP I D P B Y (Stalled.refl0 D) (DF.refl s) (DS.refl s) (VsKeep.refl s)
  rw [er] at hst
  clear hnc
  rcases hl with rfl | rfl <;>
  repeat (first
    | exact WP.spec_bind hst fun s1 ⟨⟨_, R1⟩, Q1, Z1⟩ => cdt.revoke.armQIAt I hKZ hPI R1 Q1 hv Z1.2 Z1.1
    | exact WP.spec_bind hst fun s1 ⟨⟨_, R1⟩, Q1, Z1⟩ => cdt.delete.armQIAt I hKZ hPI R1 Q1 ⟨hv, hvI⟩ Z1.2 Z1.1
    | (refine spec_ite (fun hc => ?_) fun hc => ?_ <;>
        try (exfalso; revert hc; first
          | decide
          | (simp only [fl4_abi.label.CNodeRevoke, fl4_abi.label.CNodeDelete, fl4_abi.label.CNodeCopy,
              fl4_abi.label.CNodeMutate, fl4_abi.label.CNodeCancelBadgedSends, fl4_abi.label.CNodeRotate]; decide)
          | (simp only [fl4_abi.label.CNodeRevoke, fl4_abi.label.CNodeDelete, fl4_abi.label.CNodeCopy,
              fl4_abi.label.CNodeMutate, fl4_abi.label.CNodeCancelBadgedSends, fl4_abi.label.CNodeRotate]; done))))

set_option maxHeartbeats 2000000 in
/-- **`cnode.decode` at `CNodeRevoke` / `CNodeDelete` to `ArmQI ∧ TabKeepOrZero`** (module docstring). -/
theorem cnode.decode.rvDelQ {s : S} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl len buf : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) :
    cnode.decode st ar s a lbl len cap buf extra ⦃ r =>
      ArmQI st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ⦄ := by
  exact WP.spec_mono (cnode.decode.rvDelQAt I hKZ hPI D P B Y hcap a hl) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

/-- (gen 147, ruling (a)) **`syscall.decode_invocation.cnodeRvDel_armQI` at the decode's own `(H, OS)`** (`ArmQIAt`;
the body moved here, `syscall.decode_invocation.cnodeRvDel_armQI` its projection). -/
theorem syscall.decode_invocation.cnodeRvDel_armQIAt {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ :=
  syscall.decode_invocation.cnodeG (P := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x)
    (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)) a len slot cap blk call don fp buf extra hf
    (WP.spec_mono (cnode.decode.rvDelQAt I hKZ hPI D P B Y hcap a hl) fun r h => by
      obtain ⟨_, s', _⟩ := r
      exact h)

/-- **The CNode arm of `decode_invocation` at Revoke / Delete to `ArmQI ∧ TabKeepOrZero`** (MdbLook's `cnodeG`). -/
theorem syscall.decode_invocation.cnodeRvDel_armQI {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (hKZ : FinKZ st ar (L.ksb s) Pt Ty K) (hPI : PoolIdx st OS s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hf : capFam cap = .cnode) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeRevoke ∨ lbl = fl4_abi.label.CNodeDelete) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ⦄ := by
  exact WP.spec_mono (syscall.decode_invocation.cnodeRvDel_armQIAt I hKZ hPI D P B Y hcap hf a hl len blk call don fp buf) fun r h => by
    first
    | exact ⟨h.1.toQI, h.2⟩
    | (obtain ⟨_, _, _⟩ := r; exact ⟨h.1.toQI, h.2⟩)
    | exact h.toQI
    | (obtain ⟨_, _, _⟩ := r; exact h.toQI)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
