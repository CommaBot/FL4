/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the Vs group's `InvSpecA`**, from the constructors' pins (`DecPinA`) and
the arm's outcome.

Named premises: those of the scope's arms. New module.
-/
import Fl4ProofsA64.P3.Stage3DispVsA
import Fl4ProofsA64.P3.DelSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **The Vs group's `InvSpecA`** (module docstring). -/
theorem VsScopeA.invSpecA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {kb : U64} (hP : PlaceA Z.th kb)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : VsScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m lbl len slot blk call don fp buf
      extra Out)
    (hst : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False))
    {σ' : State Unit} (hOut : Out σ')
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args' : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args') (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args' cptr sl c excaps buffer σ σ' := by
  have flags : ∀ (i : Fl4ArchInvocation),
      fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject i) = fl4ArchPerformInvocation i := fun _ => by
    cases blk <;> cases call <;> cases don <;> rfl
  have cn : ∀ (i : CnodeInvocation), fl4PerformInvocation (Z := Unit) blk call don (.invokeCNode i) =
      (do fl4InvokeCnode i; Fl4Spec.NonDetE.returnOk []) := fun _ => by
    cases blk <;> cases call <;> cases don <;> rfl
  induction h with
  | @frameMapS1 s3 a3 fp asid0 va0 rt sz dev mp bB bD bF K hnvm cte hab hcap FP slbl hl length buf args hlen hargs call extra x0 hx0 exs hex hS1 hHi hdec hcov hext hSC hpin =>
    obtain ⟨x, ivp, -, hset, hdec, hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin ivp hdec) F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @frameUnmapS1 bB bD bF K hnvm hTO length buf call ex cte hab fp rt asid va sz dev h0 hcap hS1 hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @frameUnmapX bB bD bF K hnvm hTO hEO hIpa length buf call ex cte hab fp rt asid va sz dev isEpt h0 hcap k hkA hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @frameUnmapZ bB bD bF hnvm length buf call ex cte hab fp rt va sz dev hcap hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @frameUnmapS2Z bB bD bF hnvm length buf call ex cte hab fp rt va sz dev hcap hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @frameUnmapU bB bD bF hnvm length buf call ex cte hab fp rt asid va sz dev isEpt hcap hcov hext hSC hpin hcs =>
    obtain ⟨x, hx, hperf⟩ := hOut
    obtain ⟨σ1, hset⟩ : ∃ σ1, σ1 = stUpdA σ σ.curThread x .restart := ⟨_, rfl⟩
    refine InvSpecA.ofPin hP hpin F cptr (σ1 := σ1) ?_ ?_
    · rw [hset]; exact hst x hx
    · rw [flags]
      refine liftE_memA ?_
      have e : performPgInvUnmap (Z := Unit) (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte σ1 =
          setCap (Z := Unit) (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) cte σ1 := by
        have hg := hcs x hx
        rw [← hset] at hg
        unfold performPgInvUnmap
        rw [nd_bind_oneA (show (Fl4Spec.NonDet.assert (σ := State Unit)
          ((ArchCap.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none).isFrameCap = true)) σ1 =
          ({((), σ1)}, False) from by simp [Fl4Spec.NonDet.assert, ArchCap.isFrameCap])]
        dsimp only [ArchCap.acapMapData]
        rw [nd_bind_oneA hg]
        rfl
      unfold performPageInvocation
      refine mem_bindA.2 ⟨((), σ'), ?_, Set.mem_singleton _⟩
      rw [e, hset]
      exact hperf
  | @ptMapS1 s3 a3 ptr asid0 va0 bB bC bD bF hnvm cte hab hcap UP hS2 hY slbl hl length buf args hlen hargs extra x0 hx0 exs hex hS1 hHi hdec hcov hext hSC hpin =>
    obtain ⟨x, ivp, -, hset, hdec, hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin ivp hdec) F cptr hset ?_
    rw [flags]
    refine liftE_memA ?_
    exact mem_bindA.2 ⟨_, hperf, Set.mem_singleton _⟩
  | @ptUnmapS1 bB bC bD bF K hnvm hTO hEO length buf ex cte hab ptr asid va hpS hcap hf hno hS1 hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    refine liftE_memA ?_
    exact mem_bindA.2 ⟨_, hperf, Set.mem_singleton _⟩
  | @ptUnmapX bB bC bD bF K hnvm hTO hEO hIpa length buf ex cte hab ptr asid va hpS hcap hf hno k hkR hkR1 hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @ptUnmapT2 bB bC bD bF K hnvm hTO hEO hIpa length buf ex cte hab ptr asid va hpT hcap hf k hkR hkR1 hno hUniq hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @ptUnmapT2Stale bB bC bD bF K hnvm hTO hEO length buf ex cte hab ptr asid va hpT hcap hf hno hS1 hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    refine liftE_memA ?_
    exact mem_bindA.2 ⟨_, hperf, Set.mem_singleton _⟩
  | @ptUnmapU bB bC bD bF hnvm length buf ex cte hab ptr asid va hcap hf hcov hext hSC hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    refine liftE_memA ?_
    exact mem_bindA.2 ⟨_, hperf, Set.mem_singleton _⟩
  | @asidAssign hnvm cte hab p base hpool length buf block call cd fp ex dst hd0 hex k root oldAsid oldVa hcap htab hp0 i hsearch hfull hcov hext hSC hpin =>
    obtain ⟨x, -, hset, -, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact hperf
  | @asidMakePool hnN hT hYAs hcO h1 hCs hn hnvm cte hab hcteC hcov ex hext hSC parent dest frame fi i base hAp hAd hdc hCp hCd hdr length buf block call cd fp hx0 hx1 hlen2 a0 a1 ha0 ha1 hpa hcp hnc hiOk hi hfree hbaseOk hbase hlt hcd hpin =>
    obtain ⟨x, -, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr hset ?_
    rw [flags]
    exact hperf
  | @frameMapHi x0 D dc ex s3 a3 callD lenD bufD rr bB bD bF K hnvm hTO hEO cte hab fp rt asid va sz dev mp hcap FP p1 asid1 mp1 h16 hx0 hx0c vaddr rightsMask vm attr hvmEq hD d hres hcov hext hSC hx hlen h0 h1 h2 hr hvm hpin =>
    obtain ⟨x, iv, -, hset, hD, hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin iv hD) F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @frameDeriveSub s3 a3 fp rt asid va mp e bB bD bF D hnvm cte hab hcap hcO length buf call ex args hlen hargs x0 hx0 xSlot exs hex hD hdec hcov hext hpin =>
    obtain ⟨x, iv, -, hset, hD', hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin iv hD') F cptr hset ?_
    rw [flags]
    exact liftE_memA (mem_bindA.2 ⟨((), σ'), hperf, Set.mem_singleton _⟩)
  | @ptMapHi x0 D s3 ptr asid0 va0 bB bC bD bF hnvm hTO hEO cte hab hcap UP hS2 hY length buf extra hx hlen p1 asid1 mp1 h16 hx0c vaddr h0 hD hres hcov hext hSC hpin =>
    obtain ⟨x, iv, -, hset, hD', hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin iv hD') F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf
  | @ptMapS2 x0 D s3 a3 ptr asid0 va0 bB bC bD bF hnvm hTO hEO hIpa hIpa47 cte hab hcap UP hS2 hY length buf extra hx hlen vp vasid vva ha16 hx0c vaddr h0 hD hrt hres hcov hext hSC hpin =>
    obtain ⟨x, iv, -, hset, hD', hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin iv hD') F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf

  | @frameMapS2 x0 D dc ex s3 a3 callD lenD bufD rr bB bD bF K hIpa hnvm hTO hEO cte hab hCn fp rt asid va sz dev mp e hcap FP hemp p1 asid1 va1 mp1 h16 hx0 hx0c hrt vaddr rightsMask vm attr hvmRange hvmEq hD d hres hcov hext hSC hx hlen h0 h1 h2 hr hvm hpin =>
    obtain ⟨x, iv, -, hset, hD, hperf⟩ := hOut
    refine InvSpecA.ofPin hP (hpin iv hD) F cptr hset ?_
    rw [flags]
    exact liftE_memA hperf

end

end

end Fl4ProofsA64.P3
