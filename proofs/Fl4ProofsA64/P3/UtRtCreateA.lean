/-
P3 (aarch64, A64-P3 Untyped): **the creation of a RAM retype from any creation-start state**, relation level: shared by
the decode without a reset (`P3/UtRtTopA`) and by the creation after a reset (`P3/UtRtResetCrtA`).

* **`utCreate_postA`**: from the record at the creation start, A64 P1's `CrtP` there, the decode's context (`UtCtxA`,
  read at the decode's state) and the creation's `UtEnd`, `retype` (without reset) succeeds and every outcome of the
  spec body keeps `JAtZAX` at the grown typed heap, CDT ghost, sets and view.

Premises:
* [P] `hVP` (the platform's VCPU registers), `hKt` / `hK0` (the kernel TTBR1 entries, zero below 256).
* [J] `hkw`: a new `HighVSpace` window is in the kernel window.

New theorems only.
-/
import Fl4ProofsA64.P3.UtRtDecSiteA
import Fl4ProofsA64.P3.UtRtArchA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.UtRtZeroPostA
import Fl4ProofsA64.P3.UtRtTcbPostA
import Fl4ProofsA64.P3.UtRtVcpuPostA
import Fl4ProofsA64.P3.UtRtHighPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s2 : S} {a : A} {σ2 : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The creation from a creation-start state** (module docstring). -/
theorem utCreate_postA (hA : P0.ArchTotal ar)
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s2 a σ2 m)
    {p sb fi fi1 : U64} {aligned nt us dest off win fiv : U64} {t : ApiObjectType} {rd : Nat} {reset : Bool}
    {sd s0 : S} {σ0 : State Unit} {sl : CslotPtr} {H0 H' : Heap} {OS0 : Set U64}
    (C : CrtP st H Z.Cs H.frame OS s2 (cslotAddrA sl) p sb fi1 false aligned nt us dest off win)
    (X : UtCtxA st Z.th sd σ0 sl p sb fi false nt us dest off win t rd reset fiv)
    (hcap : capA st sd (cslotAddrA sl) = .Untyped p sb fi false)
    (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (hUe : untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false ⦃ r =>
      ∃ lo hi : Nat, UtEnd st H0 Z.Cs OS0 s0 (cslotAddrA sl) p sb false H H' OS s2 r.2.1 lo hi aligned nt us dest off
        win ⦄)
    (hb0 : 0 < aligned.val) (hal8 : aligned.val % 8 = 0)
    (hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hal2 : aligned.val % 2 ^ (zA nt.val us).val = 0)
    (hP' : PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s2))
    (hno : ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
    (hkw : nt.val = 14 → 18446603336221196288 ≤ aligned.val) :
    untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false ⦃ res =>
      res.1 = .Ok () ∧
      ∀ r ∈ (utRtBodyA sl (specPtr p) (specPtr aligned) t us.val (windowSlotsA dest rd off.val win.val) false σ2).1,
        JAtZAX (L := L) AR
          (utRtZA Z ⟨utGA (cslotAddrA sl) (djA dest off) Z.G.chains win.val,
              utPA (cslotAddrA sl) (djA dest off) Z.G.par win.val⟩ nt us aligned win.val
            {t | nt.val = 1 ∧ t ∈ utBasesA aligned (zA nt.val us) win.val}
            (utCNewA nt aligned (zA nt.val us) win.val)
            {v | nt.val = 12 ∧ v ∈ utBasesA aligned (zA nt.val us) win.val})
          res.2.1 res.2.2 r.2 (utRtMA m {t | nt.val = 1 ∧ t ∈ utBasesA aligned (zA nt.val us) win.val}) ⦄ := by
  have hpos : ∀ p k, Z.th p = some k → 0 < k.size := fun p k h => by
    cases k with
    | cnode r => exact Nat.two_pow_pos _
    | tcb => exact Nat.succ_pos _
    | other z => exact J2.thPos p z h
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J2.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s2 y = .Null := J2.j5.2.2
  have hsO : cslotAddrA sl ∈ OS := C.src
  have hc2 : capA st s2 (cslotAddrA sl) = .Untyped p sb fi1 false := C.cap
  have hTr2 : TreeA st OS Z.G.chains Z.G.par s2 := J2.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hS2 : StateRelA Z.th (L.mem s2) σ2 := J2.j.1.st
  have hC2 : CdtRelA st Z.th s2 σ2 Z.G := J2.j.1.cdt
  have hrev : revA (L.mem s2) (cslotAddrA sl) = true :=
    revA_of_revocableA (J2.sys.sysl.sys.stz.1.2.1 _ hsO (by rw [hc2]; rfl))
  obtain ⟨-, -, -, h1, h2, -⟩ := id C.ar
  have hbj : ∀ j, j < win.val →
      (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := fun j hj => by
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
    exact bjA_val (by omega)
  have hfree : ∀ j, j < win.val → Z.th (bjA aligned (zA nt.val us) j) = none :=
    utThFree_ofA hpos (utEnd_thDisjA (Z := Z) J2.objAlloc hsO hc2 h1 h2) hbj
  have hus : us.val < 64 := X.size.1
  have hn : nt.val < 15 := C.hn
  have hc47 : nt.val = 4 → us.val ≤ 47 := fun h4 => by
    have h := X.size.2.1
    rw [h4] at h
    simp [zOfA] at h
    omega
  have hnewRel : ∀ j, j < win.val → CapRelA (newCapA nt.val (bjA aligned (zA nt.val us) j) us false)
      (defaultCap t (specPtr (bjA aligned (zA nt.val us) j)) us.val false) := fun j hj =>
    utNewCap_relA X.ty _ us false hus hc47 (fun h5 => by have := X.size.2.2.2.2; omega) (hno j hj)
  have horig : ∀ x, ¬ AbsSlotA Z.th x → AbsSlotA (utRtThA Z.th false nt us aligned win.val) x →
      σ2.isOriginalCap x = false := fun x hx _ => by
    cases h : σ2.isOriginalCap x with
    | false => rfl
    | true => exact absurd (J2.origLive x h) hx
  have W : UtWinZA nt aligned (zA nt.val us) win.val := by
    refine ⟨C.hz, hpf, hal2, fun h => ?_, fun h => ?_⟩
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
    · rw [zA_valA nt us hn hus]
      unfold zOfA
      rcases h with h | h <;> rw [h] <;> simp
  have hr4 : nt.val = 4 → us.val ≠ 0 := fun h4 h0 => X.size.2.2.1 ⟨h4, h0⟩
  have hsc : nt.val = 5 → 7 ≤ us.val := fun h5 => by have := X.size.2.2.2.2; omega
  have a2 : AR a Z.hw := J2.j.1.ar
  -- the per-type words
  have tcbW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 1 → UtTcbZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 1
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rwa [h, zA_1 us] at g
      have kv : (L.ksb s2).val + 788736 ≤ 2 ^ 64 := J2.sys.ent.ksw
      refine WP.spec_mono (utRetype_tcbWordsA (ar := ar) hA C hTr2 h al4 hb0 J2.j.1.rest.curDom.2
        (by
          have h := (J2.sq.nodes _ J2.sq.cur).align
          simp only [LawfulStore.nodeBase] at h
          omega) (by omega) ?_ ?_ ?_ a) (fun _ g _ => g)
      · have g := (J2.sys.sysl.sys.stz.2.2 _ hsO p sb fi1 hc2).2
        rcases g with g | g <;> omega
      · rintro ⟨y, hy, g1, g2⟩
        exact J2.sys.sysl.ly.kslo 8#u64 (by simp) y hy ⟨g1, g2⟩
      · intro y hy
        have g := J2.ko.1 y .tcb hy (fun _ e => by cases e)
        rw [show HKind.tcb.bits = 12 from rfl] at g
        rcases g with g | g <;> omega
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  have vcW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 12 → UtVcpuZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 12
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        have ez : (zA nt.val us).val = 12 := by
          rw [zA_valA nt us hn hus, h]; rfl
        rwa [ez] at g
      exact WP.spec_mono (utRetype_vcpuWordsA (ar := ar) hA C hTr2 h al4 hVP a) (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  have hiW : WP.spec (untyped.retype st ar s2 a (cslotAddrA sl) false aligned nt us dest off win false)
      (fun res => nt.val = 14 → UtHighZW st aligned (zA nt.val us) win.val res.2.1) := by
    by_cases h : nt.val = 14
    · have al4 : aligned.val % 4096 = 0 := by
        have g := hal2
        rw [h, zA_14 us] at g
        change aligned.val % 8192 = 0 at g
        omega
      exact WP.spec_mono (utRetype_highWordsA (ar := ar) hA C hTr2 h al4 (hkw h) hKt hK0 a)
        (fun _ g _ => g)
    · exact WP.spec_mono (utRetype_nfiA (ar := ar) hA C a) (fun _ _ g => absurd g h)
  -- the creation
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (utRetype_nfiA (ar := ar) hA C a)
    (utRetype_treeCrtA (ar := ar) hA C hTr2 a)) hUe)
    (WP.spec_and (WP.spec_and (WP.spec_and (untyped.retype.liveRWH (ar := ar) hA C hb0 a)
      (utRetype_frameA (ar := ar) hA C hTr2 a)) (utRetype_keepArA (R := fun b => AR b Z.hw) a2 (utRetype_nfiA (ar := ar) hA C a)))
      (WP.spec_and tcbW (WP.spec_and vcW hiW)))) ?_
  rintro res ⟨⟨⟨⟨nfi, hnv, hnc⟩, hok, htree, hr1, hr2⟩, lo, hi, Ue⟩, ⟨⟨⟨Ec, Xd, WT, -⟩, wfr⟩, har⟩,
    TW, VW, HW⟩
  refine ⟨hok, fun r hr => ?_⟩
  have rel := utSite_relsA Ue X hcap hsrc hc2 hnv hnc (ksb := L.ksb s2) hP' J2.j.1.place hsub hnul hS2 hC2 hr hfree
    hal8 hc47 hnewRel hrev htree hr1 hr2 horig
  have P2 : PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s2) := hP'
  have hdst : ∀ d ∈ windowSlotsA dest rd off.val win.val,
      ∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length) := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact (utCtx_dstA X j hj).2
  have hlen := utWindow_lengthA dest rd off.val win.val
  have noC : nt.val ≠ 5 → utCNewA nt aligned (zA nt.val us) win.val = ∅ := fun h =>
    Set.eq_empty_of_forall_notMem fun _ g => h g.1
  have noS : ∀ k : Nat, nt.val ≠ k →
      {t : U64 | nt.val = k ∧ t ∈ utBasesA aligned (zA nt.val us) win.val} = ∅ := fun k h =>
    Set.eq_empty_of_forall_notMem fun _ g => h g.1
  have yesS : ∀ k : Nat, nt.val = k →
      {t : U64 | nt.val = k ∧ t ∈ utBasesA aligned (zA nt.val us) win.val} =
        utBasesA aligned (zA nt.val us) win.val := fun k h =>
    Set.ext fun _ => ⟨fun g => g.2, fun g => ⟨h, g⟩⟩
  by_cases n1 : nt.val = 1
  · rw [yesS 1 n1, noS 12 (by omega), noC (by omega)]
    exact utRt_tcbPostA J2 hsO hc2 W h1 h2 n1 hsub Ec wfr Xd (WT n1) (TW n1) X.ty hus hlen hsrc hdst hr rel.1 rel.2
      P2 har
  rw [noS 1 n1, utRtMA_empty]
  by_cases n12 : nt.val = 12
  · rw [yesS 12 n12, noC (by omega)]
    exact utRt_vcpuPostA J2 hsO hc2 W h1 h2 n12 hsub Ec wfr (VW n12) X.ty hus hlen hsrc hdst hr rel.1 rel.2 P2 har
  rw [noS 12 n12]
  by_cases n14 : nt.val = 14
  · rw [noC (by omega)]
    exact utRt_highPostA J2 hsO hc2 W h1 h2 n14 hsub Ec wfr (HW n14) X.ty hus hlen hsrc hdst hr rel.1 rel.2 P2 har
  exact utRt_zeroPostA J2 hsO hc2 W h1 h2 n1 n12 n14 hr4 hsc hsub Ec wfr X.ty hus hlen hsrc hdst hr rel.1 rel.2
    P2 har

end

end

end Fl4ProofsA64.P3
