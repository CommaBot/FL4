/-
P1 (aarch64, gen 145): **`cdt.revoke` with the pool carry** (Architect 08:06Z, item 2): MdbPoolDelR's `PoolR` through
the revoke loop, in the loop's own `DelQ` context (no `DelR`).

* The loop is MdbLiveY's **`cdt.revoke.gen`** (gen 145: `cdt.revoke.delQ`'s loop with an extra predicate `Pr` carried
  by each child's deletion and each preemption point from a `DelQ` state; `cdt.revoke.delQ` is now its `Pr := True`
  instance, statement unchanged). No loop text is copied.
* The steps at `Pr := PoolR st OS s0`:
  * a child off the IRQ node: MdbPoolDelR's **`cdt.delete.poolG`** (gen 145: `cdt.delete.poolR`'s body generalised to
    any domain and idle facts; `cdt.delete.poolR` is now its instance), its `XQ` from `DelQ.dom`;
  * an IRQ-node child: **`cdt.delete.poolI`** (MdbLiveY's `cdt.delete.irqME` over the field `LoopME.poolM` ∘
    `LoopME.ciM` ∘ `DelS.fieldI`, the twin of `cdt.delete.irqQ`'s field);
  * the preemption point: **`sched.preemption_point.poolR`** (`OSKeep` for the `AsidPool` caps, MdbPoolDelR's
    `sched.preemption_point.poolC` for the table and the names).
* Top **`cdt.revoke.poolR`**: `cdt.revoke` of an `OS` slot from `DelQ ∧ PoolR` keeps both (`hDall` as
  `cdt.revoke.delQ`'s).

Named premises: none. Case facts: `hDall` (as MdbLiveY's), MdbPoolN's ruled `PoolIdx` at the revoke's start (`hPI`),
the class fact `FinKZ` (`hKZ`, MdbPoolDelR).
-/
import Fl4ProofsA64.P1.MdbPoolDelR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt D : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **The preemption point keeps `PoolR`** (module docstring). -/
theorem sched.preemption_point.poolR {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (Q : PoolR st OS s0 s) :
    sched.preemption_point st ar s a ⦃ r => PoolR st OS s0 r.2.1 ⦄ :=
  WP.spec_mono (WP.spec_and (sched.preemption_point.jv E.arch E.os E.vc h (by rw [h.ksb]; exact E.wu))
    (sched.preemption_point.poolC E.arch E.os E.vc E.vr h (by rw [h.ksb]; exact E.wu) Q.2))
    fun _ ⟨⟨_, k, _⟩, c⟩ => ⟨Q.1.keepO k, c⟩

set_option maxHeartbeats 1000000 in
/-- **The exposed deletion of an IRQ-node slot on a `DelQ` state keeps `PoolR`** (module docstring). -/
theorem cdt.delete.poolI {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) {a : A} {x I Is : U64} (Qd : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s)
    (hxI : IslN (L.ksb s0) x) (Q : PoolR st OS s0 s) :
    cdt.delete st ar s a x true ⦃ r => PoolR st OS s0 r.2.1 ⦄ := by
  have hkw : (L.ksb s0).val + 788736 ≤ 2 ^ 64 := by rw [← Qd.jv.ksb]; exact Qd.sys.ly.ksw
  exact WP.spec_mono (cdt.delete.irqME (a := a) E hK hTy Qd.jv hxI Qd.dom Qd.idle Qd.isc Qd.irq Qd.ty
    (LoopME.poolM E hK hTy hKZ hkw hPI
      (LoopME.ciM (ApP.null s0) (ApP.zombie s0) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
        E.irqSt (E.fieldI hK hTy hKL s I Is) fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
      (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS) fun _ m => m.2)
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Qd.sys.sys.start, ⟨Qd.sym, Qd.sys.vr, Qd.sys.ly⟩⟩, Qd.sys.ln⟩, BufInv.of Qd.sys.cn Qd.sys.bh⟩,
      (Qd.sys.ci.idleAt Qd.idle Qd.isc).idSc Qd.sys.sc⟩, CtOff.ks Qd.jv.ksb.symm Qd.sys.ct⟩,
      FrOff.ks Qd.jv.ksb.symm Qd.sys.fo⟩, Qd.sys.ep⟩, Qd.sys.ipc⟩, Q.1⟩, Q.2⟩)
    fun _ h => ⟨h.2.2.1.1.2, h.2.2.1.2⟩

set_option maxHeartbeats 1000000 in
/-- **`cdt.revoke` of an `OS` slot from `DelQ ∧ PoolR` keeps both** (module docstring; MdbLiveY's `cdt.revoke.gen`
at `Pr := PoolR st OS s0`). -/
theorem cdt.revoke.poolR {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (hKZ : FinKZ st ar (L.ksb s0) Pt Ty K)
    (hPI : PoolIdx st OS s0) (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A} {x I Is : U64}
    (Qd : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (Q : PoolR st OS s0 s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r =>
      (DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1) ∧
        PoolR st OS s0 r.2.1 ⦄ :=
  cdt.revoke.gen (Pr := PoolR st OS s0) E hK hTy hKL hDall (fun s1 a1 y Q1 p1 hy => by
      by_cases hnI : IslN (L.ksb s0) y
      · exact cdt.delete.poolI E hK hTy hKL hKZ hPI Q1 hnI p1
      · exact cdt.delete.poolG E hK hTy hKL hKZ hPI Q1.jv hy hnI Q1.dom
          (fun c hc => Q1.dom y (hDall _ hy hnI) c hc) Q1.idle Q1.isc Q1.irq Q1.ty Q1.sys Q1.sym p1)
    (fun s1 a1 Q1 p1 => sched.preemption_point.poolR E Q1.jv p1) Qd Q hx

end ST
end R
end W7

end

end Fl4ProofsA64.P1
