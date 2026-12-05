/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the Cn group's `InvSpecA`**, from the constructors' pins (`DecPinA`) and
the arm's outcome, for a decode that is not preempted (the preempted `cnodeDelRvPre` is `CnScopeA.soundOk`'s second
case, `Stage3InvSpecTopA`).

Named premises: those of the scope's arms. New module.
-/
import Fl4ProofsA64.P3.Stage3DispCnA
import Fl4ProofsA64.P3.DelSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 8000000 in
/-- **The Cn group's `InvSpecA`** (module docstring). -/
theorem CnScopeA.invSpecA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
    {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {kb : U64} (hP : PlaceA Z.th kb)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : CnScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA s a σ m Clock lbl len slot blk call don fp buf
      extra Out)
    (hst : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False))
    {σ' : State Unit} (hOut : Out σ')
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args' : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args') (cptr : CapRef)
    (hnp : ∀ s' a', syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra ≠
      ok (.Err .Preempted, s', a')) :
    InvSpecA call blk don true mi.miLabel args' cptr sl c excaps buffer σ σ' := by
  have flags : ∀ (i : Fl4ArchInvocation),
      fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject i) = fl4ArchPerformInvocation i := fun _ => by
    cases blk <;> cases call <;> cases don <;> rfl
  have cn : ∀ (i : CnodeInvocation), fl4PerformInvocation (Z := Unit) blk call don (.invokeCNode i) =
      (do fl4InvokeCnode i; Fl4Spec.NonDetE.returnOk []) := fun _ => by
    cases blk <;> cases call <;> cases don <;> rfl
  induction h with
  | @cnodeCopy ps pd nc anc slot p r gs g extra lbl length buf index depth x0 si sdp root bB bC bD hnvm ss sd hCs hCd hsn hdn hdc hwf hanc hw hn hD hrd hal hk hsh hsh1 hbd1 hbd hirq hz hut hdo hcv hsci hslot hslc hlb hl4 hl2 hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc hcop hcov hext hSC hpin =>
    obtain ⟨x, hx, hperf⟩ := hOut
    obtain ⟨σ1, hset⟩ : ∃ σ1, σ1 = stUpdA σ σ.curThread x .restart := ⟨_, rfl⟩
    refine InvSpecA.ofPin hP hpin F cptr (σ1 := σ1) (by rw [hset]; exact hst x hx) ?_
    rw [← hset] at hperf
    rw [cn]
    refine perform_thenNilA ?_
    exact liftE_memA hperf
  | @cnodeMove ps pd nc ac slot p r gs g extra lbl length buf index depth x0 si sdp root bB bC bD hnvm ss sd hCs hCd hsn hdn hdc hca hw hn hD hal hsh hbd hirq hno hok hsci hslot hslc hlb hl4 hl2 hi hd0 hres hx0 h0 h2 h3 hroot hemp hsrc hcop hcov hext hSC hpin =>
    obtain ⟨x, hx, hperf⟩ := hOut
    obtain ⟨σ1, hset⟩ : ∃ σ1, σ1 = stUpdA σ σ.curThread x .restart := ⟨_, rfl⟩
    refine InvSpecA.ofPin hP hpin F cptr (σ1 := σ1) (by rw [hset]; exact hst x hx) ?_
    rw [← hset] at hperf
    rw [cn]
    refine perform_thenNilA ?_
    exact liftE_memA hperf
  | @cnodeRotate ps pp pd np ap ns an slot p r gs g extra lbl length buf index depth x0 x1' pdata sdata bB bC bD hnvm ss sp sd hCs hCp hCd hsp hsd hsn hpn hdn hpc hdc hcp hwp hnp hDp halp hshp hbdp hirqp hop hokp hscp hcs hws hns hDs hals hshs hbds hirqs hos hoks hscs hslot hslc hlb hl8 hl2 hi hd0 hres hx0 h0 hx1 h1 h2 h5 hrot hus hup hcov hext hSC hpin =>
    obtain ⟨x, σ2, hx, h1, h2⟩ := hOut
    obtain ⟨σ1, hset⟩ : ∃ σ1, σ1 = stUpdA σ σ.curThread x .restart := ⟨_, rfl⟩
    refine InvSpecA.ofPin hP hpin F cptr (σ1 := σ1) (by rw [hset]; exact hst x hx) ?_
    rw [← hset] at h1
    rw [cn]
    refine perform_thenNilA (liftE_memA ?_)
    rw [if_neg (fun e => hsd (congrArg cslotAddrA e))]
    exact mem_bindA.2 ⟨_, h1, h2⟩
  | @cnodeRotateSw ps pp np ap ns an slot p r gs g extra lbl length buf index depth x0 x1' pdata sdata bB bC bD hnvm ss sp hCs hCp hsp hsn hpn hsx hpx hcp hwp hnp hDp halp hshp hbdp hirqp hop hokp hscp hcs hws hns hDs hals hshs hbds hirqs hos hoks hscs hslot hslc hlb hl8 hl2 hi hd0 hres hx0 h0 hx1 h1 h2 h5 hrot hus hup hcov hext hSC hpin =>
    obtain ⟨x, hx, hperf⟩ := hOut
    obtain ⟨σ1, hset⟩ : ∃ σ1, σ1 = stUpdA σ σ.curThread x .restart := ⟨_, rfl⟩
    refine InvSpecA.ofPin hP hpin F cptr (σ1 := σ1) (by rw [hset]; exact hst x hx) ?_
    rw [← hset] at hperf
    rw [cn]
    refine perform_thenNilA ?_
    refine liftE_memA ?_
    rw [if_pos rfl]
    exact hperf
  | @cnodeDelRv slot p r gs g extra lbl length buf bB bC bD slbl args ac excaps inv rr s3 a3 hCnt P hCl hCs hslot hcov hext hSC hslc hlb hlbl hlen hargs hca hcv hdec hrr hspec hpin =>
    obtain ⟨σ1, hset, hperf⟩ := hOut
    refine InvSpecA.ofPin hP hpin F cptr (σ1 := σ1) hset ?_
    rw [cn]
    exact perform_thenNilA hperf
  | @cnodeDelRvPre slot p r gs g extra lbl length buf bB bC bD slbl args ac excaps inv rr s3 a3 hCnt P hCl hCs hslot hcov hext hSC hslc hlb hlbl hlen hargs hca hcv hdec hrr hspec hpin =>
    subst hrr
    refine absurd ?_ (hnp s3 a3)
    rw [hslc, decodeCnode_programA, if_neg Bool.false_ne_true]
    exact hdec

end

end

end Fl4ProofsA64.P3
