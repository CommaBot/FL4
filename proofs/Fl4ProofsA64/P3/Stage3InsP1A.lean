/-
P3 (aarch64, A64-P3 Lift 3b labels): **the P1 facts across a `cdt::insert` from a record state**.

The Stage-3 step lemmas that follow a cap write (`setMcp_stepA`, `prio*_stepA`, `p1StepA`) take the P1 facts of their
pre-state. At the final decode state they come from `JSyscallA.decodeFinA`; a `cdt::insert` that is followed by further
steps (SetSchedParams: the fault-handler install, then `set_mcp`, `set_priority`) reaches an intermediate state whose
facts the record and the decode site do not give. `JStage3A.p1StepA` handles a scheduler-word write
(`OSKeep`); this module is its twin for the cap write of `cdt::insert`.

* **`cdt.insert.p1A`** (P1): `cdt::insert nc x y` of a cap `nc` (the `derive_cap` of the source's) keeps
  `SysL ∧ SymL`, `BlkOK`, and gives P1's `XC` (the cap carry), `XV` (the VSpace words and the frame carry) and
  `XferSlots` (one source→destination transfer): the pieces of `XJX.insQ` without the IPC package.
* **`JStage3A.insertP1A`**: from `J` at `s`, for every state `s2` that `cdt::insert nc x y` reaches: `SysL`, `SymL`,
  `UserOK`, `BXI` and `J7A` at any spec state (`ArmQIAt.ofXC`, `S1aStepFix.ofXfer2` with `XferSlots2` the one
  transfer, `J7A.of_stepFixedA`; as `J7A.of_rpPostA`, but the `OS` slots change).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3P1StepA
import Fl4ProofsA64.P3.Stage3CapInsertTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {H : Heap} {Cs OS Vc Ub Pt Ac : Set U64} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
/-- **`cdt::insert` of a derived cap: `SysL`, `SymL`, `BlkOK` and the carries** (module docstring). -/
theorem cdt.insert.p1A (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hH : HeapOK H) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (V : VcCap st Vc OS s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    {x y : U64} {nc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc)) (hyE : y ∉ EptS H.tcbs)
    (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (C : InsC nc (capA st s x)) (hE : ApE nc (capA st s x))
    (hdv : objects.derive_cap st s x (capA st s x) = ok (.Ok nc)) :
    cdt.insert st s nc x y ⦃ s2 => (SysL st H Cs OS ia ie s2 ∧ SymL st H Cs s2) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      XC st OS Vc s s2 ∧ XV st H OS Vc s s2 ∧ XferSlots st OS s s2 ⦄ := by
  have hm := B.sys.stz.1.1.mdbS
  have nn := (hm.lnk hO hx).2
  have R : cdt.insert st s nc x y ⦃ s2 => (SysL st H Cs OS ia ie s2 ∧ SymL st H Cs s2) ∧
      BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      XC st OS Vc s s2 ∧ XV st H OS Vc s s2 ⦄ := by
    unfold cdt.insert
    rw [capA_eq, bind_ok]
    refine WP.spec_mono (WP.spec_and (cdt.insert_with_cap.sysLVB hH hO hb B Y V hx hy hxy hyc rfl hy0 hyB hcd hw hnc C hyE)
      (cdt.insert_with_cap.lrF hO.inOS (LR.self s) hx hy hxy hyc rfl C.nn hw nn)) ?_
    rintro s2 ⟨⟨hS, hY, -⟩, w, -, ed, -, -, ek, es⟩
    have w' : WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) := w.mono fun b hc => by
      rcases hc with ⟨t, ht, -⟩ | hh
      · exact absurd ht (Set.notMem_empty t)
      · exact Or.inr hh
    have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w'
    have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
      fun b hb' => os_capw hO hb'.1 hb'.2
    have blk2 := (W7.blk_of_capw (BXI.blk hb) wA hB).1
    have xv' : XV st H OS Vc s s2 := by
      refine ⟨ArmVsK.ofW w fun _ _ hvr' _ b hw' hv => ?_, fun Ub' hf z hz => ?_⟩
      · rcases hw' with ⟨t, ht, -⟩ | ⟨hin, -⟩
        · exact absurd ht (Set.notMem_empty t)
        · exact hvr'.os b hv hin
      · by_cases e1 : z = y
        · rw [e1, ed]; exact FrUbP.al (Or.inl C.al) C.fe (hf x hx)
        by_cases e2 : z = x
        · subst e2
          rcases es with e | ⟨_, _, _, _, e⟩
          · rw [e]; exact hf z hz
          · rw [e]; exact fun _ _ _ _ _ _ _ h => by cases h
        · rw [ek z hz e2 e1]; exact hf z hz
    refine ⟨⟨hS, hY⟩, blk2, ⟨ApMap.ins hx hy ed es ek (ApI.of C.fe hE) hy0, ⟨fun V' z hz => ?_, fun z hz => ?_⟩,
      tabKZ_cw hvr rfl w⟩, xv'⟩
    rotate_left
    · by_cases e1 : z = y
      · rw [e1, ed]; exact CapSrc.al (Or.inl C.al) C.fe (CapSrc.of_slot hx rfl)
      by_cases e2 : z = x
      · subst e2
        rcases es with e | ⟨p, b, j, dd, e⟩
        · rw [e]; exact CapSrc.of_slot hz rfl
        · rw [e]; exact CapSrc.ut s p b j dd
      · rw [ek z hz e2 e1]; exact CapSrc.of_slot hz rfl
    by_cases e1 : z = y
    · rw [e1, ed]; exact VcCapP.al (Or.inl C.al) C.fe (V' x hx)
    by_cases e2 : z = x
    · subst e2
      rcases es with e | ⟨p, b, j, dd, e⟩
      · rw [e]; exact V' z hz
      · rw [e]; exact VcCapP.ut Vc p b j dd
    · rw [ek z hz e2 e1]; exact V' z hz
  refine WP.spec_mono (WP.spec_and R (cdt.insert.slots hO hm hx hy hxy hyc C.nn hw)) ?_
  rintro s2 ⟨hR, new, turned, others⟩
  exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2,
    Or.inr ⟨x, hx, y, hy, hxy, hy0, ⟨s, nc, hdv, new⟩, turned, others⟩⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **The P1 facts at the state a `cdt::insert` reaches** (module docstring). -/
theorem JStage3A.insertP1A (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {x y : U64} {nc : capability.Cap} (hx : x ∈ OS) (hy : y ∈ OS) (hxy : x ≠ y) (hyc : obj.sext48 y = ok y)
    (hy0 : capA st s y = .Null) (hyB : y ∉ BufS H.tcbs ∨ (BufCap nc ∧ CnOP H nc)) (hyE : y ∉ EptS H.tcbs)
    (hcd : ∃ z ∈ OS, CovZ (capA st s z) y) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (C : InsC nc (capA st s x)) (hE : ApE nc (capA st s x))
    (hdv : objects.derive_cap st s x (capA st s x) = ok (.Ok nc)) (G' : MdbGhostA) :
    cdt.insert st s nc x y ⦃ s2 => SysL st H Z.Cs OS ia ie s2 ∧ SymL st H Z.Cs s2 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) { Z with G := G' } H OS s2 σ' m' ⦄ := by
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  refine WP.spec_mono (cdt.insert.p1A (Ub := Ub) (Pt := Pt) J.sys.ent.os J.sys.ent.bxi J.sys.ent.heap J.sys.sysl J.symL
    W.vcc W.vr hx hy hxy hyc hy0 hyB hyE hcd hw hnc C hE hdv) ?_
  rintro s2 ⟨⟨sysl2, symL2⟩, blk2, xc, xv, xs⟩
  have kb : L.ksb s2 = L.ksb s := xv.1.1
  have A2 := ArmQIAt.ofXC (ia := ia) (ie := ie) ⟨sysl2, symL2⟩ ⟨Ac, blk2⟩ xc xv.1.toVs
  have Fx := S1aStepFix.ofXfer2 ⟨A2.1, A2.2, xv.1, s2, xs, xv, XferSlots.refl s2, XV.refl s2⟩ W.vr W.fu W.vcc W.col W.df
    W.r2 W.sep W.hiK
  have pn : PoolNamed st OS s2 := A2.1.2.2.2.2.2.1 W.pn
  have hsp : ∀ p, SchedPageA st { Z with G := G' } OS s2 p → p ∈ Pt := by
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := id Fx
    exact schedPage_ptA (Z := { Z with G := G' }) R' W.sp
  refine ⟨sysl2, symL2, J.sys.ent.user.ksb kb, BlkOK.bxi blk2, fun σ' m' => ?_⟩
  exact J7A.of_stepFixedA (Z := { Z with G := G' }) Fx W.vr kb W.al W.vu pn hsp
    (fun b hb o ho => by rw [kb]; exact W.ks b hb o ho) (J7R2K.of_stepFixedA (σ' := σ') (m := m') Fx W.ktK)

end

end

end Fl4ProofsA64.P3
