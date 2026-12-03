/-
P1 (aarch64): `cdt.delete` and `cdt.revoke` keep R2 (A64-S1A gen 41).

R2 is added to the deletion loops' field `ciM (fieldI)` with `LoopMP.r2M`; `S1aFinVs.of` discharges the
VSpace finalisation. The live HighVSpace roots stay inside the set the start's placement covers.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2FinAlias
import Fl4ProofsA64.P1.MdbLiveY
import Fl4ProofsA64.P1.S1aHiCap

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {A : Type _} {ar : machine.Arch A}
  {H : Heap} {Cs Ac OS D Vc Ub Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat}
  {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat} {s0 s : S} {x I Is : U64}

/-- What the deletion keeps for R2: R2 itself, and the live HighVSpace roots inside `Hr`. -/
def S1aDelKeep (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS Pt Pp Tb Hr Te Kt : Set U64)
    (Lv Re bits : U64 → Nat) (n : U64) (s : S) : Prop :=
  S1aDelM st H OS Pt Pp Tb Te Kt Lv Re bits n s ∧ HvRt st OS s ⊆ Hr

/-- The deletion loop's field with R2. -/
theorem LoopMP.r2Del (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (vsK : ∀ c, K c → S1aVsCap c) (hPl : ArchPlat ar)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0)) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b)
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (R : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    ∃ (Zr : S → U64 → U64 → U64 → U64 → Prop) (Pn : S → U64 → Prop) (M : S → Prop),
      LoopMP st ar OS D (JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0)
        (XQF st K Vc D H.scs H.tcbs Ty (L.ksb s0)) Zr Pn M ∧ M s ∧
      ∀ q, M q → S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa q := by
  let P : capability.Cap → Prop := fun c => ∀ p m a, c = .HighVSpace p m a → p ∈ Hr
  have closed : CapSrcClosed P := HvRootP.closed (fun p => p ∈ Hr)
  have base := LoopME.ciM closed.null closed.zombie E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
    E.irqSt (E.fieldI (Cs := Cs) (Ac := Ac) (ia := ia) (ie := ie) hK hTy hKL s I Is)
    (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
  have high : ∀ q, CapInv st P OS q → HvRt st OS q ⊆ Hr := by
    rintro q inv p ⟨y, hy, m, a, eq⟩
    exact inv y hy p m a eq
  refine ⟨_, _, _, LoopMP.r2M (Pt := Pt) (Pp := Pp) (Tb := Tb) (Te := Te) (Kt := Kt) (Lv := Lv) (Re := Re)
    (bits := bits) (n := hPl.ipa) E vsK base.toP (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)
    (S1aFinVs.of E.arch hPl E.os E.vr E.heap place ptKs (fun _ hC => hC.ksb) (fun _ m => high _ m.2)
      (fun _ m => m.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.mdbS)), ?_, fun q m => ⟨m.2, high q m.1.2⟩⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨B.sys.start, ⟨Y, B.vr, B.ly⟩⟩, B.ln⟩, BufInv.of B.cn B.bh⟩, (B.ci.idleAt hI hIs).idSc B.sc⟩,
    CtOff.ks h.ksb.symm B.ct⟩, FrOff.ks h.ksb.symm B.fo⟩, B.ep⟩, B.ipc⟩, ?_⟩, R.1⟩
  intro y hy p m a eq
  exact R.2 ⟨y, hy, m, a, eq⟩

set_option maxHeartbeats 2000000 in
/-- **One deletion off the IRQ node keeps R2.** -/
theorem cdt.delete.r2G (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (vsK : ∀ c, K c → S1aVsCap c) (hPl : ArchPlat ar)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0)) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s) (hx : x ∈ OS)
    (hxI : ¬ IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hX : XQ st K Vc D H.scs H.tcbs I Is x s)
    (hI : L.idleW s = I) (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (R : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    cdt.delete st ar s a x true ⦃ r => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  obtain ⟨Zr, Pn, M, field, start, done⟩ :=
    LoopMP.r2Del (D := D) E hK hTy hKL vsK hPl place ptKs h hI hIs B Y R
  exact WP.spec_mono (cdt.delete.zqIGTMPQ (a := a) E.arch E.os E.sca E.vc E.dom E.dcan E.vr hK hTy E.wu E.irq
    E.irqSt h hx hxI hD hX hI hIs hN hY field start) fun _ post => done _ post.2.2.1

set_option maxHeartbeats 2000000 in
/-- **The deletion of an IRQ-node slot keeps R2.** -/
theorem cdt.delete.r2I (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (vsK : ∀ c, K c → S1aVsCap c) (hPl : ArchPlat ar)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0)) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b) {a : A}
    (h : JV st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac OS Vc Ub s0 s)
    (hxI : IslN (L.ksb s0) x) (hD : DomQ st K Vc D H.scs H.tcbs I Is s) (hI : L.idleW s = I)
    (hIs : L.mem s (scA I) = Is) (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (R : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) :
    cdt.delete st ar s a x true ⦃ r => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  obtain ⟨Zr, Pn, M, field, start, done⟩ :=
    LoopMP.r2Del (D := D) E hK hTy hKL vsK hPl place ptKs h hI hIs B Y R
  exact WP.spec_mono (cdt.delete.irqMPQ (a := a) E hK hTy h hxI hD hI hIs hN hY field start)
    fun _ post => done _ post.2.2.1

set_option maxHeartbeats 2000000 in
/-- **`cdt.revoke` keeps R2** on every return, including a preempted one. -/
theorem cdt.revoke.r2 (E : DelS ar H OS D Vc Ub Pt (L.ksb s0)) (hK : FinKT st ar (L.ksb s0) Pt Ty K)
    (hTy : TyK st (L.ksb s0) Pt Ty) (hKL : ∀ c, K c → NoLiveK c) (vsK : ∀ c, K c → S1aVsCap c) (hPl : ArchPlat ar)
    (place : S1aR2Place Pt Pp Tb Hr Te Lv bits (L.ksb s0)) (ptKs : ∀ b, PtW Pt b → ¬ AsW (L.ksb s0) b)
    (hDall : ∀ y ∈ OS, ¬ IslN (L.ksb s0) y → y ∈ D) {a : A}
    (Q : DelQ st H Cs OS D Vc Ub Ac K Ty ia ie I Is s0 s)
    (R : S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa s) (hx : x ∈ OS) :
    cdt.revoke st ar s a x ⦃ r => S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa r.2.1 ⦄ := by
  refine WP.spec_mono (cdt.revoke.gen (Pr := S1aDelKeep st H OS Pt Pp Tb Hr Te Kt Lv Re bits hPl.ipa)
    E hK hTy hKL hDall (fun s1 a1 y Q1 p1 hy => ?_) (fun s1 a1 Q1 p1 => ?_) Q R hx) fun _ done => done.2
  · by_cases node : IslN (L.ksb s0) y
    · exact cdt.delete.r2I E hK hTy hKL vsK hPl place ptKs Q1.jv node Q1.dom Q1.idle Q1.isc Q1.irq Q1.ty
        Q1.sys Q1.sym p1
    · exact cdt.delete.r2G E hK hTy hKL vsK hPl place ptKs Q1.jv hy node Q1.dom
        (fun c hc => Q1.dom y (hDall _ hy node) c hc) Q1.idle Q1.isc Q1.irq Q1.ty Q1.sys Q1.sym p1
  · refine WP.spec_mono (WP.spec_and
      (sched.preemption_point.jv E.arch E.os E.vc Q1.jv (by rw [Q1.jv.ksb]; exact E.wu))
      (sched.preemption_point.vk E.arch E.vr Q1.jv Q1.jv.ksb)) fun r ⟨⟨after, kept, _⟩, mem⟩ => ?_
    have caps : ∀ y ∈ OS, capA st r.2.1 y = capA st s1 y := fun y hy => by
      have same := kept y hy
      have words : obj.Slot.cap st y r.2.1 = obj.Slot.cap st y s1 := by
        rw [DPF.slot_cap_dec, DPF.slot_cap_dec, same.1, same.2.1]
      exact okinj ((capA_eq _ _).symm.trans (words.trans (capA_eq _ _)))
    refine ⟨S1aDelM.keep p1.1 (after.ksb.trans Q1.jv.ksb.symm) (by rw [Q1.jv.ksb]; exact mem)
      (fun y hy => Or.inl (caps y hy)), ?_⟩
    rintro p ⟨y, hy, m, a, eq⟩
    exact p1.2 ⟨y, hy, m, a, (caps y hy).symm.trans eq⟩

end Fl4ProofsA64.P1.W7.R.ST
