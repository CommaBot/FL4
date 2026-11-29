/-
P1 (aarch64, gen 93): **the revoke loop keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-29 00:42Z, item 2).

* **`DelQ … I Is s0 s`** (record): the deletion tops' state facts at `s` — `JV` from the revoke's start `s0`, the typing
  `Ty`, `SysL`, `SymL`, the domain class `DomQ`, the idle word `I` and its `SC` field `Is`, `IrqN`. MdbLiveW's
  generalised tops return all of it (gen 93: their posts carry `DomQ`, the idle facts, `IrqN` and `IrqK`).
* **`IrqZ kb s`**: every IRQ-node slot holds `Null`; **`IrqZ.of_k`** along QueueZombieQ's `IrqK` (IRQ-node slots kept or
  emptied).
* **`same_region_null`**, **`cdt.is_mdb_parent_of.null`**: no cap is the MDB parent of a `Null` slot
  (objects.rs `same_region_as` has no `Null` arm on the right; cdt.rs:106–112).
* Steps: **`cdt.delete.delQ`** (MdbLiveW's `zqIGTsysL` on a `DelQ` state: the deleted slot in `OS`, off the IRQ node,
  `XQ` from the domain), **`sched.preemption_point.delQ`** (QueueZombieQ's `ztailQT` facts: `OSKeep`, idle word, `SC`
  fields, `VsKeep`; `SysL` through `DelS.fieldL`'s `pre`).
* Top **`cdt.revoke.delQ`**: `cdt.revoke` of an `OS` slot from a `DelQ` state with every IRQ-node slot `Null` keeps
  `DelQ` (so `SysL ∧ SymL`) — the loop by `loop.spec_decr_nat` as QueueDelVsB's `cdt.revoke.cur0`; each child `next`
  (a non-null `NEXT` link) is an `OS` slot (`MdbS.lnk`), not an IRQ-node slot (it is not `Null`, since
  `is_mdb_parent_of` held, and every IRQ-node slot is), hence in the domain and `XQ` by `DomQ`.

Named premises: none. **Case facts (reported)** of `cdt.revoke.delQ`:
* **`hDall`**: the deletion domain `D` holds every `OS` slot off the IRQ node (with `DelS.irq`'s `IrqOK`, `D` is
  exactly `OS` minus the IRQ node), so `DomQ` gives every child's `XQ`. State-free; the price is `DomQ` over all of
  them at the revoke's start (every cap of a non-IRQ `OS` slot in the class `ZQ`).
* **`IrqZ` at the revoke's start**: no IRQ-node slot holds a cap. Needed because every deletion top in the A64 chain
  (QueueZombieQ's `cdt.delete.zqIGTME` and up) requires the deleted slot off the IRQ node (`¬ IslN`), and an
  IRQ-node slot can be an MDB child: `SetIRQHandler` inserts the notification cap into the IRQ node as a child of the
  invoked slot (interrupt.rs:81–83), so revoking a notification or an untyped cap deletes it. Kept through the loop by
  `IrqK`. Discharging it needs a deletion top for an IRQ-node slot (handoff §97, plan).
-/
import Fl4ProofsA64.P1.MdbLiveX
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64} {ia ie : Nat}

/-! ## The loop's state facts -/

/-- **The deletion tops' state facts** (module docstring). -/
structure DelQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS D Vc Ub Ac Fp : Set U64)
    (K : capability.Cap → Prop) (Ty : S → Prop) (ia ie : Nat) (I Is : U64) (s0 s : S) : Prop where
  jv : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s
  ty : Ty s
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  dom : DomQ st K Vc D H.scs Fp I Is s
  idle : L.idleW s = I
  isc : L.mem s (scA I) = Is
  irq : IrqN st (L.ksb s0) s

/-- **Every IRQ-node slot holds `Null`.** -/
def IrqZ (st : machine.Store S) [L : LawfulStore st] (kb : U64) (s : S) : Prop :=
  ∀ i : U64, i.val < 5376 → obj.Slot.cap st (irqSlotA kb i) s = ok .Null

theorem IrqZ.of_k {kb : U64} {s s' : S} (h : IrqZ st kb s) (k : IrqK st kb s s') : IrqZ st kb s' := fun i hi => by
  rcases k i hi with e | e
  · rw [e]; exact h i hi
  · exact e

/-- A non-null slot is off the IRQ node when every IRQ-node slot is `Null`. -/
theorem IrqZ.not_isl {kb y : U64} {s : S} (h : IrqZ st kb s) {c : capability.Cap}
    (hc : obj.Slot.cap st y s = ok c) (hn : c ≠ .Null) : ¬ IslN kb y := fun ⟨i, hi, e⟩ => by
  rw [e, h i hi] at hc; exact hn (okinj hc).symm

/-! ## No cap is the parent of a `Null` slot -/

theorem same_region_null (c : capability.Cap) : objects.same_region_as c .Null = ok false := by
  cases c <;> simp [objects.same_region_as, objects.cap_is_physical]

theorem cdt.is_mdb_parent_of.null {s : S} {x y : U64} (hy : obj.Slot.cap st y s = ok .Null) :
    cdt.is_mdb_parent_of st s x y ⦃ b => b = false ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.is_mdb_parent_of
  refine WP.spec_bind (P0.obj.Slot.revocable.p0 st x s hS) fun b1 _ => ?_
  split
  · obtain ⟨ca, hca⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st x s hS)
    rw [hca, bind_ok, hy, bind_ok, same_region_null, bind_ok]
    simp
  · exact (WP.spec_ok _).2 rfl

/-! ## The loop's steps -/

section rv
variable {A : Type _} {ar : machine.Arch A} {D Fp Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 1000000 in
/-- **One deletion on a `DelQ` state** (MdbLiveW's `zqIGTsysL`). -/
theorem cdt.delete.delQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    {a : A} {x I Is : U64} (Q : DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hxD : x ∈ D) :
    cdt.delete st ar s a x true ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.zqIGTsysL E hK hTy hKL Q.jv hx hxI Q.dom (fun c hc => Q.dom x hxD c hc) Q.idle Q.isc
      Q.irq Q.ty Q.sys Q.sym)
    fun _ ⟨j, y, b, yy, d, i, is, n, k⟩ => ⟨⟨j, y, b, yy, d, i, is, n⟩, k⟩

set_option maxHeartbeats 1000000 in
/-- **The preemption point on a `DelQ` state** (QueueZombieQ's `ztailQT` facts; `SysL` by `DelS.fieldL`'s `pre`). -/
theorem sched.preemption_point.delQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    {a : A} {I Is : U64} (Q : DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 s) :
    sched.preemption_point st ar s a ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  have h := Q.jv
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (sched.preemption_point.jv E.arch E.os E.vc h (by
    rw [h.ksb]; exact E.wu)) (sched.preemption_point.si E.arch h)) (sched.preemption_point.vk E.arch E.vr h h.ksb))
    ((E.fieldL (Fp := Fp) hK hTy hKL s).pre s a h ⟨⟨Q.sys.sys.start, ⟨Q.sym, Q.sys.vr, Q.sys.ly⟩⟩, Q.sys.ln⟩)) ?_
  rintro ⟨rr, s6, a6⟩ ⟨⟨⟨⟨h6, k6, i6⟩, K6⟩, v6⟩, ⟨m, v⟩, ln⟩
  exact ⟨⟨h6, hTy _ _ Q.ty v6, ⟨Q.sys.sys.fin E.heap h h6 E.ub m, ln, v.vr, v.ly⟩, v.sym,
    DomQ.oka Q.dom E.irq.2 E.dom (OKA.of_osk k6), i6.trans Q.idle, (K6 I (Q.idle ▸ h.idleT)).trans Q.isc,
    IrqN.oka E.irq Q.irq (OKA.of_osk k6)⟩, IrqK.oka E.irq (OKA.of_osk k6)⟩

/-! ## The revoke loop -/

set_option maxHeartbeats 2000000 in
/-- **`cdt.revoke` of an `OS` slot keeps `DelQ`** (hence `SysL ∧ SymL`), the IRQ-node slots kept or emptied; case
facts `hDall` and `IrqZ` at the start (module docstring). -/
theorem cdt.revoke.delQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A} {x I Is : U64}
    (Q : DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 s) (hZ : IrqZ st (L.ksb s0) s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r =>
      DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 r.2.1 ∧ IrqK st (L.ksb s0) s r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold cdt.revoke cdt.revoke_loop
  apply loop.spec_decr_nat (measure := fun y => y.2.2.val)
    (inv := fun y => DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 y.1 ∧ IrqK st (L.ksb s0) s y.1)
  · rintro ⟨s1, a1, fuel⟩ ⟨Q1, k1⟩
    simp only at Q1 k1
    dsimp only
    unfold cdt.revoke_loop.body
    split
    swap
    · exact (WP.spec_ok _).2 ⟨Q1, k1⟩
    rename_i hf
    have hf' : 0 < fuel.val := by simpa using hf
    step as ⟨fuel1, hf1⟩
    rw [next_eq, bind_ok]
    simp only [obj.Slot.is_null, bind_ok]
    split
    · exact (WP.spec_ok _).2 ⟨Q1, k1⟩
    rename_i hn0
    have hn0' : NxA st s1 x ≠ 0#u64 := by simpa using hn0
    have hnx : NxA st s1 x ∈ OS := (MdbS.lnk E.os Q1.sys.sys.stz.1.1.mdbS hx).2 hn0'
    obtain ⟨c, hc⟩ := DPF.spec_tot (P0.obj.Slot.cap.p0 st (NxA st s1 x) s1 hS)
    by_cases hcn : c = .Null
    · subst hcn
      refine WP.spec_bind (cdt.is_mdb_parent_of.null hc) fun bp hbp => ?_
      subst hbp
      exact (WP.spec_ok _).2 ⟨Q1, k1⟩
    have hnI : ¬ IslN (L.ksb s0) (NxA st s1 x) := (hZ.of_k k1).not_isl hc hcn
    refine WP.spec_bind (P0.cdt.is_mdb_parent_of.p0 st s1 x (NxA st s1 x) hS) fun bp _ => ?_
    split
    · refine WP.spec_bind (cdt.delete.delQ E hK hTy hKL Q1 hnx hnI (hDall _ hnx hnI)) ?_
      rintro ⟨r, s2, a2⟩ ⟨Q2, k2⟩
      try simp only [uncurry_apply_pair] at Q2 k2 ⊢
      rcases r with _ | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine WP.spec_bind (sched.preemption_point.delQ E hK hTy hKL Q2) ?_
        rintro ⟨rr, s3, a3⟩ ⟨Q3, k3⟩
        try simp only [uncurry_apply_pair] at Q3 k3 ⊢
        rcases rr with _ | ee
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine (WP.spec_ok _).2 ⟨Q3, (k1.trans k2).trans k3, ?_⟩
          show fuel1.val < fuel.val
          omega
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
            bind_tc_ok]
          exact (WP.spec_ok _).2 ⟨Q3, (k1.trans k2).trans k3⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          bind_tc_ok]
        exact (WP.spec_ok _).2 ⟨Q2, k1.trans k2⟩
    · exact (WP.spec_ok _).2 ⟨Q1, k1⟩
  · exact ⟨Q, IrqK.refl s⟩

/-- **`cdt.revoke` keeps `SysL ∧ SymL`** (`cdt.revoke.delQ`). -/
theorem cdt.revoke.sysL {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0))
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c)
    (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A} {x I Is : U64}
    (Q : DelQ st H Cs OS D Vc Ub Ac Fp K Ty ia ie I Is s0 s) (hZ : IrqZ st (L.ksb s0) s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ :=
  WP.spec_mono (cdt.revoke.delQ E hK hTy hKL hDall Q hZ hx) fun _ h => ⟨h.1.sys, h.1.sym⟩

end rv

end ST
end R
end W7

end

end Fl4ProofsA64.P1
