/-
P3 (AArch64, S4 VCPU delete-hooks plug-in): **the VCPU finaliser hook (`FinHookKA .vcpu`) and the full
`DelS4A` plug-in record** for `Stage3DelAsmA` (built against `par/a64-delhooks` `ba9ddb574`).

* **`vcpuHookA`**: `FinHookKA st .vcpu ar Z.th OS fl4FinaliseCap (DelWTopA …) (DelWxTopA …)
  (DelRdXA … (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st)`, discharging `vc ≠ 0#u64` directly from
  `Std6A.heapWin` (`layout.PPTR_BASE.val ≤ vc.val`).
* **`delS4A`**: packages `vcpuHookA`, `vcpu_detach_stage3TA`, `dissociate_comm_tcb_finA`, and
  `endRun_keep_boundA` into `DelS4A` verbatim.

Named premises: `DelPlatA` ([P] + `numNodes1` [S]) and `hCs` (`∀ c ∈ Z.Cs, c.val < numNodes`). New module.
-/
import Fl4ProofsA64.P3.VcpuDelCommA
import Fl4ProofsA64.P3.VcpuDelHookA
import Fl4ProofsA64.P3.Stage3DelAsmA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Vcpu
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-! ### Small spec helpers for `fl4FinaliseCap (.archObjectCap (.vcpuCap _))` and `curTime` -/

private theorem rngKey_vcpuA (p : U64) : RngKeyA (.Vcpu p) := by
  have h := physA_eq (.Vcpu p)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

private theorem ptrA_vcpuA (p : U64) : ptrA (.Vcpu p) = p := by
  have h := ptrA_eq (.Vcpu p)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

private theorem of_kindA_vcpuA {c : capability.Cap} (h : kindA c = kindA (.Vcpu 0#u64)) :
    ∃ p, c = .Vcpu p := by
  cases c <;> simp only [kindA] at h <;> first | exact ⟨_, rfl⟩ | omega

private theorem dissociateVcpuTcb_curTimeA {v t : ObjRef} {σ σ' : State Unit}
    (h : ((), σ') ∈ (dissociateVcpuTcb (Z := Unit) v t σ).1) : σ'.curTime = σ.curTime := by
  have h1 := h
  unfold dissociateVcpuTcb at h1
  obtain ⟨⟨tv, s0⟩, ha, hb⟩ := mem_bindA.1 h1
  have hkt : ∃ xt, σ.kheap t = some (.tcb xt) ∧ tv = xt.tcbArch.tcbVcpu ∧ s0 = σ := by
    unfold archThreadGet NonDet.getsThe getTcb readObject at ha
    obtain ⟨⟨xt, sa⟩, hc, hd⟩ := mem_bindA.1 ha
    unfold NonDet.assertOpt at hc
    cases hk : σ.kheap t with
    | none => rw [hk] at hc; simp [NonDet.fail] at hc
    | some ko =>
      cases ko with
      | tcb xt0 =>
        rw [hk] at hc; simp [NonDet.pure] at hc; rcases hc with ⟨rfl, rfl⟩
        simp [Pure.pure, NonDet.pure] at hd; rcases hd with ⟨rfl, rfl⟩
        exact ⟨xt, rfl, rfl, rfl⟩
      | _ => rw [hk] at hc; simp [NonDet.fail] at hc
  obtain ⟨xt, hkt, htv0, hs0⟩ := hkt
  rw [htv0, hs0] at hb
  obtain ⟨⟨xv, s1⟩, hc, hd⟩ := mem_bindA.1 hb
  have hkv : σ.kheap v = some (.archObj (.vcpu xv)) ∧ s1 = σ := by
    unfold getVcpu NonDet.getsMap at hc
    obtain ⟨⟨_, sa⟩, he, hf⟩ := mem_bindA.1 hc
    simp [NonDet.gets] at he; rcases he with ⟨rfl, hsa⟩
    rw [hsa] at hf; dsimp only at hf
    simp only [NonDet.assertOpt, vcpusOf, aobjsOf, optMap, vcpuOf, aobjOf] at hf
    cases hk : σ.kheap v with
    | none => rw [hk] at hf; simp [NonDet.fail] at hf
    | some ko =>
      cases ko with
      | archObj ao =>
        cases ao with
        | vcpu xv0 =>
          rw [hk] at hf; simp [NonDet.pure] at hf; rcases hf with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        | _ => rw [hk] at hf; simp [NonDet.fail] at hf
      | _ => rw [hk] at hf; simp [NonDet.fail] at hf
  obtain ⟨hkv, hs1⟩ := hkv
  rw [hs1] at hd
  obtain ⟨⟨_, s2⟩, he, _⟩ := mem_bindA.1 hd
  unfold NonDet.assert at he
  dsimp only at he
  obtain ⟨ms', -, rfl⟩ := (dissociateVcpuTcb_mem_iffA hkt hkv he.1.1 he.1.2).1 h
  rfl

private theorem fl4VcpuUnbind_curTimeA {v : ObjRef} {σ σ' : State Unit}
    (h : fl4VcpuUnbind v σ = ({((), σ')}, False)) : σ'.curTime = σ.curTime := by
  have hmem : ((), σ') ∈ (fl4VcpuUnbind v σ).1 := by rw [h]; exact Set.mem_singleton _
  unfold fl4VcpuUnbind at hmem
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := mem_bindA.1 hmem
  have e1 := fl4VcpuEndRun_curTimeA h1
  obtain ⟨⟨xv, s2⟩, h3, h4⟩ := mem_bindA.1 h2
  have e2 : s2 = s1 := by
    unfold getVcpu NonDet.getsMap at h3
    obtain ⟨⟨_, s0'⟩, ha, hb⟩ := mem_bindA.1 h3
    simp [NonDet.gets] at ha; rcases ha with ⟨rfl, hsa⟩
    rw [hsa] at hb; dsimp only at hb
    unfold NonDet.assertOpt at hb
    cases hvp : vcpusOf s1 v with
    | none => rw [hvp] at hb; simp [NonDet.fail] at hb
    | some _ => rw [hvp] at hb; simp [NonDet.pure] at hb; exact hb.2
  subst e2
  cases hv : xv.vcpuTcb with
  | none => rw [hv] at h4; simp [Pure.pure, NonDet.pure] at h4; rw [h4, e1]
  | some t => rw [hv] at h4; exact (dissociateVcpuTcb_curTimeA h4).trans e1

private theorem fl4FinaliseCap_vcpu_trueA {v : ObjRef} {σ σ' : State Unit}
    (h : fl4VcpuUnbind v σ = ({((), σ')}, False)) :
    ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ') ∈
      (fl4FinaliseCap (Z := Unit) (.archObjectCap (.vcpuCap v)) true σ).1 := by
  unfold fl4FinaliseCap
  dsimp only
  unfold NonDet.when
  simp only [↓reduceIte]
  have hmem : ((), σ') ∈ (fl4VcpuUnbind v σ).1 := by rw [h]; exact Set.mem_singleton _
  unfold fl4VcpuUnbind at hmem
  obtain ⟨⟨_, s1⟩, h1, h2⟩ := mem_bindA.1 hmem
  refine mem_bindA.2 ⟨((), s1), h1, ?_⟩
  show ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ') ∈
    (archFinaliseCap (Z := Unit) (.vcpuCap v) true s1).1
  unfold archFinaliseCap
  exact mem_bindA.2 ⟨((), σ'), h2, rfl⟩

private theorem fl4FinaliseCap_vcpu_falseA (v : ObjRef) (σ : State Unit) :
    ((Fl4SpecA64.Cap.nullCap, Fl4SpecA64.Cap.nullCap), σ) ∈
      (fl4FinaliseCap (Z := Unit) (.archObjectCap (.vcpuCap v)) false σ).1 := by
  unfold fl4FinaliseCap
  dsimp only
  unfold NonDet.when
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine mem_bindA.2 ⟨((), σ), rfl, ?_⟩
  rfl

/-! ### The VCPU finaliser hook (`FinHookKA .vcpu`) and `DelS4A` -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {m : McState}
  {Clock : A → Fl4SpecA64.MachineState → Prop}

/-- **The VCPU finaliser hook** (`DelS4A.vcpuHook` in `Stage3DelAsmA`). -/
theorem vcpuHookA {ipa : U64} (s0 : S)
    (P : DelPlatA st ar AR Clock)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) :
    FinHookKA st .vcpu ar Z.th OS fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
      (DelRdXA st ar Z H OS ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  obtain ⟨vc, rfl⟩ : ∃ vc, c = .Vcpu vc := by
    cases c <;> simp [finKindA] at hk
    exact ⟨_, rfl⟩
  have eac : ac = .archObjectCap (.vcpuCap (specPtr vc)) := hac.symm
  obtain ⟨⟨hcore, ⟨⟨Q, R, hw, Ac, Bf, stack, J, X⟩, hPA, hZT, hBH, hCT, hFx⟩, hSV⟩, hVT, hCl⟩ := hW
  have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
  have unread : ¬ S1aR2Reads (capability.Cap.Vcpu vc) := fun h => h
  have hFinalIff : f = true ↔ isFinalCap' ac σ := hf trivial
  rw [fin_cap_eq_obj (by simp)]
  cases f
  · -- Non-final VCPU cap: no-op; another OS slot holds `.Vcpu vc` for `RvVcA`.
    have e : objects.finalise_cap_object st ar s a (.Vcpu vc) false =
        ok ((capability.Cap.Null, capability.Cap.Null), s, a) := rfl
    rw [e, WP.spec_ok]
    have hnf : ¬ isFinalCap' (absCapA (.Vcpu vc)) σ := by
      intro hfin
      have : false = true := hFinalIff.2 (eac.symm ▸ hfin)
      cases this
    obtain ⟨w, hwOS, hne, -, pw, kw⟩ := other_of_nonfinalA D.toFinStA hsl hc (rngKey_vcpuA vc) hnf
    obtain ⟨vc', hcapw⟩ := of_kindA_vcpuA kw
    have hvc'_eq : vc' = vc := by
      have := ptrA_vcpuA vc'
      rw [← hcapw, pw, ptrA_vcpuA] at this
      exact this.symm
    rcases hvc'_eq.symm with rfl
    have hRv : RvVcA st OS (fun _ _ _ _ _ => True) s a σ G (cslotAddrA sl) :=
      ⟨fun v hv => (by rw [hc] at hv; cases hv; exact Or.inr ⟨w, hwOS, hne, hcapw⟩), trivial⟩
    have hRd : DelRdA st (RvVcA st OS fun _ _ _ _ _ => True) s a σ G (cslotAddrA sl) :=
      ⟨fun _ _ h => (by rw [hc] at h; cases h),
       fun _ _ h => (by rw [hc] at h; cases h),
       fun _ _ => hRv⟩
    refine ⟨rfl, trivial, trivial, σ, G,
      ⟨false, hFinalIff, eac ▸ fl4FinaliseCap_vcpu_falseA (specPtr vc) σ⟩,
      D, hc, fun _ _ _ => Or.inl rfl, ?_, ?_, fun _ _ _ h => by cases h⟩
    · exact ⟨fun h => absurd (Or.inl rfl) h, fun _ =>
        ⟨⟨hcore, ⟨⟨Q, R, hw, Ac, Bf, stack, J.mapJ7A fun _ _ => trivial, X⟩,
          hPA, hZT, hBH, hCT, hFx⟩, hSV⟩, hVT, hCl⟩⟩
    · exact fun _ => ⟨⟨hRd, rdThA_of_ne fun _ h => by rw [hc] at h; cases h⟩,
        m, J.j7.pinUnreadA (by rw [hc]; exact unread)⟩
  · -- Final VCPU cap: run `vcpu.finalise` via `vcpu_finalise_stage3TA`.
    have e : objects.finalise_cap_object st ar s a (.Vcpu vc) true = (do
        let (s1, a1) ← vcpu.finalise st ar s a vc
        ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := rfl
    rw [e]
    -- `vc ∈ Z.V` and `H vc = some (.other 12)` (hence `vc ≠ 0#u64` from `X.heapWin`).
    obtain ⟨_, _, -, -, arm, -, vcCap, -, -, -, -, -, -, -, -⟩ := J.j7
    have hvcV : vc ∈ Z.V := vcCap _ hOSx vc hc
    have hvc_nz : vc ≠ 0#u64 := by
      have hvH := arm.vh vc hvcV
      have hwin := (X.heapWin vc _ hvH).1
      intro h0
      rw [h0] at hwin
      have h0v : (0#u64 : U64).val = 0 := rfl
      have hpv : layout.PPTR_BASE.val = 18446603336221196288 := by unfold layout.PPTR_BASE; rfl
      rw [h0v, hpv] at hwin
      omega
    have R6 : VcpuRec6A st { Z with G := G, Q := Q, R := R, hw := hw } OS Bf s σ :=
      { snap := X.vcSnap, vcSym1 := X.vcSym1, vcSym2 := X.vcSym2,
        vcBack := X.vcBack, runBack := X.runBack, vcOS := X.vcOS,
        frOff := X.frOff, userFr := X.userFr, bfSpec := X.bfSpec }
    refine WP.spec_bind (vcpu_finalise_stage3TA J hSV R6 hCl
      P.del.clockVm P.del.clockVcpuFlush P.del.clockVcpuFlushState P.del.clockFr
      P.vcpuAgree P.vcpuKeeps P.vcpuVmRoot hCs P.numNodes1 hvcV hvc_nz) ?_
    rintro ⟨s', a'⟩ ⟨hw', σ', hsp, J', hSV', R6', hCl', hts, hlmt, hvc0, hvc24, hksb, hcpu, osk⟩
    change WP.spec (ok ((capability.Cap.Null, capability.Cap.Null), s', a')) _
    rw [WP.spec_ok]
    have caps : ∀ y ∈ OS, capA st s' y = capA st s y := fun y hy => osk.capA hy
    have hc' : capA st s' (cslotAddrA sl) = .Vcpu vc := (caps _ hOSx).trans hc
    have hD' : DStateA st Z.th OS s' σ' G :=
      DStateA.keepOSA (Z := { Z with G := G, Q := Q, R := R, hw := hw' }) D J' osk
    have hX' : Std6A st Z H OS Bf s' σ' :=
      { utWin := X.utWin.keepA caps
        devWin := X.devWin.keepA caps
        vcBack := R6'.vcBack
        runBack := R6'.runBack
        vcSnap := R6'.snap
        vcOS := X.vcOS
        userFr := R6'.userFr
        bfSpec := X.bfSpec
        vcSym1 := R6'.vcSym1
        vcSym2 := R6'.vcSym2
        heapWin := X.heapWin
        coresAll := X.coresAll
        zwf := fun y hy p zt k e0 => X.zwf y hy p zt k ((caps y (D.sub y hy)).symm.trans e0)
        frOff := FrOff.ks hksb (CapInv.keepO X.frOff osk) }
    have hVT' : ValidMachineTimeA σ' := by
      unfold ValidMachineTimeA at hVT ⊢
      rw [fl4VcpuUnbind_curTimeA hsp, hlmt]
      exact hVT
    have hvtNone : ∀ y, σ'.kheap (specPtr vc) = some (.archObj (.vcpu y)) → y.vcpuTcb = none := by
      intro y hy
      obtain ⟨y0, hy0, hvt, -⟩ := J'.j.2.1.obj vc hvcV
      rw [hy0] at hy; cases hy
      rw [hvt, hvc0]; rfl
    have hRv : RvVcA st OS (fun _ _ _ _ _ => True) s' a' σ' G (cslotAddrA sl) :=
      ⟨fun v hv => (by rw [hc'] at hv; cases hv; exact Or.inl ⟨hvtNone, hvc24⟩), trivial⟩
    have hRd : DelRdA st (RvVcA st OS fun _ _ _ _ _ => True) s' a' σ' G (cslotAddrA sl) :=
      ⟨fun _ _ h => (by rw [hc'] at h; cases h),
       fun _ _ h => (by rw [hc'] at h; cases h),
       fun _ _ => hRv⟩
    have hWx' : DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0 s' a' σ' G :=
      ⟨⟨⟨hksb.trans hcore.1, hcpu.trans hcore.2⟩,
        ⟨⟨Q, R, hw', Ac, Bf, stack, J'.mapJ7A fun _ _ => trivial, hX'⟩,
          ParentAdjA.keepOS D.lk osk hPA,
          J'.zombieNoVcpu,
          bufHold_sameA st hBH caps,
          ctOff_sameA st hCT hksb caps,
          hFx.keepA st D.sub caps⟩, hSV'⟩, hVT', hCl'⟩
    refine ⟨rfl, trivial, trivial, σ', G,
      ⟨true, hFinalIff, eac ▸ fl4FinaliseCap_vcpu_trueA hsp⟩,
      hD', hc', fun y hy _ => Or.inl (caps y hy),
      ⟨fun h => absurd (Or.inl rfl) h, fun _ => hWx'⟩,
      fun _ => ⟨⟨hRd, rdThA_of_ne fun _ h => by rw [hc'] at h; cases h⟩,
        m, J'.j7.pinUnreadA (by rw [hc']; exact unread)⟩,
      fun _ _ _ h => by cases h⟩

/-- **The complete S4 VCPU plug-in record (`DelS4A`)** for `Stage3DelAsmA.delHypsA_topA` /
`cnodeDeleteAsmA` / `cnodeRevokeAsmA`. -/
theorem delS4A {ipa : U64} (s0 : S)
    (P : DelPlatA st ar AR Clock)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) :
    DelS4A st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ipa Clock s0 where
  vcpuHook := vcpuHookA s0 P hCs
  detach := fun J hSV hSnap hS1 hS2 hVb hRb hVcOS hFrOff hUFr hBf hCl hClVm hClFl hClFlS hClFr
      hPA hAK hVR hCs' h1 _ ht =>
    vcpu_detach_stage3TA J hSV hSnap hS1 hS2 hVb hRb hVcOS hFrOff hUFr hBf hCl hClVm hClFl hClFlS
      hClFr hPA hAK hVR hCs' h1 ht
  comm := fun _ _ _ _ _ h1 h2 h3 h4 => fl4Dissociate_comm_tcbFinA h1 h2 h3 h4
  keepB := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 => fl4VcpuEndRun_keeps_bindA h1 h2 h3 h4 h5

end

end

end Fl4ProofsA64.P3.Vcpu
