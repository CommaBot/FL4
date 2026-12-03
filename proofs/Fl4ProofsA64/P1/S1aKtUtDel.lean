/-
P1 (aarch64): the kernel-table / Untyped separation (`S1aKtUt`) through the deletion primitives: delete, revoke,
the IRQ node's `delete_one`, and an insert of a capability that is not Untyped (A64-S1A gen 41).

The separation is a capability invariant holding of `Null` and the zombies, so the deletion loops keep it.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aKtUt
import Fl4ProofsA64.P1.S1aR2Install

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS D Vc Ub Pt Ac Kt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop} {I Is : U64}

theorem S1aKtUtCap.null (Kt : Set U64) : S1aKtUtCap Kt .Null := fun _ _ _ _ cap => by cases cap

theorem S1aKtUtCap.zombie (Kt : Set U64) (p t n : U64) : S1aKtUtCap Kt (.Zombie p t n) :=
  fun _ _ _ _ cap => by cases cap

/-- One deletion off the IRQ node, at the arm's `DelR`. -/
theorem cdt.delete.ktUtR {s0 s : S} (In : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OSN OS (L.ksb s0)) (sep : S1aKtUt st OS Kt s) :
    cdt.delete st ar s a x true ⦃ r => S1aKtUt st OS Kt r.2.1 ⦄ :=
  WP.spec_mono (cdt.delete.capInvR In R hx (S1aKtUtCap.null Kt) (S1aKtUtCap.zombie Kt)
    (S1aKtUt.iff_capInv.mp sep)) fun _ h => S1aKtUt.iff_capInv.mpr h

/-- One deletion from a revoke state, on or off the IRQ node. -/
theorem cdt.delete.ktUtQ {s0 s : S} (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D)
    {a : A} {y : U64} (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s) (hy : y ∈ OS)
    (sep : S1aKtUt st OS Kt s) :
    cdt.delete st ar s a y true ⦃ r => S1aKtUt st OS Kt r.2.1 ⦄ := by
  have field := LoopME.ciM (P := S1aKtUtCap Kt) (S1aKtUtCap.null Kt) (S1aKtUtCap.zombie Kt) E.arch E.os E.sca
    E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq E.irqSt
    (E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) hK hTy hKL s I Is)
    (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
  have B := Q.sys
  by_cases node : IslN (L.ksb s0) y
  · exact WP.spec_mono (cdt.delete.irqMPQ (a := a) E hK hTy Q.jv node Q.dom Q.idle Q.isc Q.irq Q.ty field.toP
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Q.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt Q.idle Q.isc).idSc B.sc⟩,
      CtOff.ks Q.jv.ksb.symm B.ct⟩, FrOff.ks Q.jv.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, S1aKtUt.iff_capInv.mp sep⟩)
      fun _ post => S1aKtUt.iff_capInv.mpr post.2.2.1.2
  · exact WP.spec_mono (cdt.delete.zqIGTMPQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
      E.irqSt Q.jv hy node Q.dom (fun c hc => Q.dom y (hDall _ hy node) c hc) Q.idle Q.isc Q.irq Q.ty field.toP
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Q.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt Q.idle Q.isc).idSc B.sc⟩,
      CtOff.ks Q.jv.ksb.symm B.ct⟩, FrOff.ks Q.jv.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, S1aKtUt.iff_capInv.mp sep⟩)
      fun _ post => S1aKtUt.iff_capInv.mpr post.2.2.1.2

/-- Revoke at the arm's `DelR`. -/
theorem cdt.revoke.ktUtR {s0 s : S} (In : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) {a : A} {x : U64}
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (hx : x ∈ OS) (sep : S1aKtUt st OS Kt s) :
    cdt.revoke st ar s a x ⦃ r => S1aKtUt st OS Kt r.2.1 ⦄ := by
  have hD := DomQ.of_sysL (K := K) In.del.heap R.jv R.sys R.vc In.ts In.s2
  rw [R.jv.ksb] at hD
  have E := In.del
  refine WP.spec_mono (cdt.revoke.gen (Pr := S1aKtUt st OS Kt) E In.fin In.tyk In.kl (fun y hy hib => ⟨hy, hib⟩)
    (fun s1 a1 y Q1 p1 hy => cdt.delete.ktUtQ E In.fin In.tyk In.kl (fun y hy hib => ⟨hy, hib⟩) Q1 hy p1)
    (fun s1 a1 Q1 p1 => ?_) ⟨R.jv, R.ty, R.sys, R.sym, hD, rfl, rfl, R.irq⟩ sep hx) fun _ done => done.2
  refine WP.spec_mono (sched.preemption_point.jv E.arch E.os E.vc Q1.jv (by rw [Q1.jv.ksb]; exact E.wu))
    fun r ⟨_, kept, _⟩ k hk y hy p b i d cap =>
    p1 k hk y hy p b i d (Eq.trans (Eq.symm ?_) cap)
  have same := kept y hy
  have words : obj.Slot.cap st y r.2.1 = obj.Slot.cap st y s1 := by
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, same.1, same.2.1]
  exact okinj ((capA_eq _ _).symm.trans (words.trans (capA_eq _ _)))

/-- The deletion of an IRQ-node slot. -/
theorem cdt.delete_one.ktUt {s0 s : S} (In : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s) (a : A) {i : U64} (hi : i.val < 5376) (sep : S1aKtUt st OS Kt s) :
    cdt.delete_one st ar s a (irqSlotA (L.ksb s0) i) ⦃ r => S1aKtUt st OS Kt r.1 ⦄ := by
  have E := In.del
  have B := R.sys
  have h := R.jv
  have field := LoopME.ciM (P := S1aKtUtCap Kt) (S1aKtUtCap.null Kt) (S1aKtUtCap.zombie Kt) E.arch E.os E.sca
    E.vc E.dom E.dcan E.vr In.fin In.tyk E.wu E.irq E.irqSt
    (E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) In.fin In.tyk In.kl s (L.idleW s) (L.mem s (scA (L.idleW s))))
    fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS
  exact WP.spec_mono (cdt.delete_one.irqM In R a hi field
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨R.sym, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt rfl rfl).idSc B.sc⟩,
      CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, S1aKtUt.iff_capInv.mp sep⟩)
    fun _ m => S1aKtUt.iff_capInv.mpr m.2

/-- An insert of a capability that is not Untyped. -/
theorem cdt.insert_with_cap.ktUt {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hm : MdbS st OS s)
    {src dest : U64} {nc sc : capability.Cap} (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest)
    (hdc : obj.sext48 dest = ok dest) (hsc : capA st s src = sc) (hsc0 : sc ≠ .Null) (hw : CapRt.EncWf nc)
    (plain : ∀ p b i d, nc ≠ .Untyped p b i d) (sep : S1aKtUt st OS Kt s) :
    cdt.insert_with_cap st s nc sc src dest ⦃ s' => S1aKtUt st OS Kt s' ⦄ := by
  have next := (hm.lnk hO hsrc).2
  refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hsrc hd hsd hdc hsc hsc0 hw next)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd hsc hw next)) fun s' ⟨⟨_, _, new, _, _, other, _⟩, turned⟩ => ?_
  have old := S1aKtUt.iff_capInv.mp sep
  refine S1aKtUt.iff_capInv.mpr fun y hy => ?_
  by_cases at_dest : y = dest
  · rw [at_dest, new]
    intro p b i dev cap
    exact absurd cap (plain p b i dev)
  by_cases at_src : y = src
  · rw [at_src]
    have before : S1aKtUtCap Kt sc := hsc ▸ old src hsrc
    rcases turned with same | ⟨p, b, i, d, i', was, now, -⟩
    · rw [same]
      exact before
    · intro p' b' j d' cap
      rw [now] at cap
      cases cap
      exact before p b i d was
  rw [other y hy at_src at_dest]
  exact old y hy

end Fl4ProofsA64.P1.W7.R.ST
