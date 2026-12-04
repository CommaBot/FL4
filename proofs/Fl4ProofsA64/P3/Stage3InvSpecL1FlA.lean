/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the cache-maintenance group's `InvSpecA`** (`FlScopeA.invSpecA`).

The decoder's `CapRef` argument is not read by the flush decoders (`flDec_xslot*A`), so the scope's decode (at `[]`)
is the actual one at any `cptr`. A flush perform returns `[]` (`flushPerf_nilA`); the spec decode of the actual cap is
the one `FlushOutA` runs, since the scope's cap is `absCapA` of FL4's (`CapEqA` is `absCapA`-equality off a mapped
page table). An `Err` outcome is a related `Sys` error, never `Preempted`: the group is always `done`.

Named premises: those of the arms (`FlScopeA.sound`). New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecL1A
import Fl4ProofsA64.P3.Stage3DispFlushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- A related cap-lookup / decode error is never `Preempted`. -/
theorem VsErrRelA.ne_preemptedA {e : error.Exc} {e' : SyscallError} (h : VsErrRelA e e') : e ≠ .Preempted := by
  rintro rfl
  rcases h with h | ⟨n, h, -⟩
  · cases e' <;> exact h
  · cases h

/-- A lifted `m` then the empty reply returns `[]`. -/
theorem liftE_bindNilA {m : Fl4Spec.NonDet (State Unit) Unit} {σ σ' : State Unit} {rv : List Data}
    (h : (.ok rv, σ') ∈ ((Fl4Spec.NonDetE.liftE (ε := Unit) (do m; return ([] : List Data)) :
      PMonad Unit (List Data)).run σ).1) : rv = [] := by
  unfold Fl4Spec.NonDetE.liftE at h
  rw [ExceptT.run_lift] at h
  obtain ⟨y, hy, hyy⟩ := mem_bindA.1 h
  obtain ⟨z, hz, hzz⟩ := mem_bindA.1 hy
  have e1 : y = ([], z.2) := Set.mem_singleton_iff.1 hzz
  have e2 : (Except.ok rv, σ') = (Except.ok y.1, y.2) := Set.mem_singleton_iff.1 hyy
  have e3 := Except.ok.inj (Prod.mk.inj e2).1
  rw [e3, e1]

/-- **A flush invocation's perform returns `[]`.** -/
theorem flushPerf_nilA {inv : Fl4ArchInvocation} (h : FlushInvA inv) {σ σ' : State Unit} {rv : List Data}
    (hp : (.ok rv, σ') ∈ ((fl4ArchPerformInvocation (Z := Unit) inv).run σ).1) : rv = [] := by
  rcases inv with iv | iv | iv | iv | iv | iv
  all_goals try exact h.elim
  · cases iv with
    | invokeVSpace o =>
      exact liftE_bindNilA (m := performVspaceInvocation (Z := Unit) o) hp
    | invokePage p =>
      cases p with
      | pageFlush t vs ve ps sp asd =>
        exact liftE_bindNilA (m := performFlush (Z := Unit) t vs ve ps sp asd) hp
      | _ => exact h.elim
    | _ => exact h.elim
  · cases iv with
    | flush o => exact liftE_bindNilA (m := performVspaceInvocation (Z := Unit) o) hp
    | _ => exact h.elim

/-- **The front end's values are unique.** -/
theorem FrontPinA.unique {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {σ : State Unit} {slot : U64}
    {mi0 mi : MessageInfo} {sl0 sl : CslotPtr} {c0 c : Cap} {ex0 ex : List (Cap × CslotPtr)}
    {b0 b : Option ObjRef} {a0 a : List Data}
    (F0 : FrontPinA th σ slot mi0 sl0 c0 ex0 b0 a0) (F : FrontPinA th σ slot mi sl c ex b a) :
    mi0 = mi ∧ sl0 = sl ∧ c0 = c ∧ ex0 = ex ∧ b0 = b ∧ a0 = a := by
  have e1 := single_fstA (F0.hmi.symm.trans F.hmi)
  subst e1
  have e2 := cslotAddrA_inj hP F0.habs F.habs (F0.hslot.symm.trans F.hslot)
  subst e2
  have e3 := single_fstA (F0.hcap.symm.trans F.hcap)
  have e4 := single_fstA (F0.hbuf.symm.trans F.hbuf)
  subst e3 e4
  have e5 := Except.ok.inj (single_fstA (F0.hex.symm.trans F.hex))
  have e6 := single_fstA (F0.hargs.symm.trans F.hargs)
  subst e5 e6
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **One flush arm's `InvSpecA`**, from its post and `FlushOutA`. -/
theorem FlushPostA.invSpecA {call blk don : Bool} {l : Fl4Label} {args0 : List Data} {cte : CslotPtr}
    {ac : ArchCap} {exs : List (Cap × CslotPtr)}
    (hxs : ∀ x : CapRef, fl4ArchDecodeInvocation (Z := Unit) call l args0 x cte ac exs =
      fl4ArchDecodeInvocation (Z := Unit) call l args0 [] cte ac exs)
    (hshape : ∀ inv, (.ok inv, σ) ∈ ((fl4ArchDecodeInvocation (Z := Unit) call l args0 [] cte ac exs).run σ).1 →
      FlushInvA inv)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hP : FlushPostA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar nA m σ
      ((fl4ArchDecodeInvocation (Z := Unit) call l args0 [] cte ac exs).run σ) (r, s', a'))
    (hOut : FlushOutA σ ((fl4ArchDecodeInvocation (Z := Unit) call l args0 [] cte ac exs).run σ) σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {c : Cap} (hcc : c = .archObjectCap ac) (hlab : fl4LabelOf mi.miLabel = l)
    {buffer : Option ObjRef} (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args0 cptr cte c exs buffer σ σ' := by
  unfold FlushPostA at hP
  dsimp only at hP
  cases r with
  | Err e =>
    obtain ⟨-, e', -, hrel⟩ := hP
    exfalso
    rcases hdone with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    · exact hrel.ne_preemptedA (core.result.Result.Err.inj h)
  | Ok u =>
    cases u
    obtain ⟨inv0, x0, σ0, rv0, hD0, -⟩ := hP
    rcases hOut with ⟨-, e', hD⟩ | ⟨inv, x, rv, hD1, hnf, hx, hset, hperf⟩
    · exfalso
      rw [hD] at hD0
      have := Set.mem_singleton_iff.1 hD0
      cases this
    · have hdn : done = true := by
        rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact h2
        · cases h2
      subst hdn
      have hrv : rv = [] := flushPerf_nilA (hshape inv hD1) hperf
      subst hrv
      refine ⟨.invokeArchObject inv, stUpdA σ σ.curThread x .restart, ?_, hset, ?_, fun h => by first | cases h | simp_all⟩
      · have dec : fl4DecodeInvocation (Z := Unit) call false mi.miLabel args0 cptr cte c exs buffer =
            Fl4Spec.NonDetE.liftME Fl4Invocation.invokeArchObject
              (fl4ArchDecodeInvocation call (fl4LabelOf mi.miLabel) args0 cptr cte ac exs) := by
          rw [hcc]; rfl
        rw [dec, hlab, hxs cptr]
        exact mem_liftME_okPinA hD1
      · unfold PerfSpecA
        rw [if_pos rfl]
        refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
        have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject inv) =
            fl4ArchPerformInvocation inv := by
          cases blk <;> cases call <;> cases don <;> rfl
        rw [run]
        exact hperf

set_option maxHeartbeats 4000000 in
/-- **The cache-maintenance group's `InvSpecA`** (module docstring). -/
theorem FlScopeA.invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : FlScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out)
    {info : msginfo.MessageInfo} (hlI : lbl = info.label)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hlab := B.1
  cases h with
  | vsRoot K cte hab hcov ptr asid mp hcap _ _ _ hl blk call don fp extra hext args0 hlen hargs0 exs mi0
      c0 buffer0 hF =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := FrontPinA.unique J.j.1.place hF F
    subst e1 e2 e3 e4 e5 e6
    have hf : isVSpaceFlushLabel (invocationType (specLabelWord (fl4LabelOf lbl.bv))) = true := by
      rw [fl4LabelOf_bvA]; exact vsFlush_inNA hl
    have hP := J.vsFlushA K cte hab hcov ptr asid mp hcap lbl len buf hl blk call don fp extra hext args0 hlen
      hargs0 [] exs
    rw [hcap] at hd
    rw [hd, WP.spec_ok] at hP
    have hc2 : CapEqA (.Pml4 ptr mp asid) c0 := by rw [← hcap]; exact hc.2
    refine FlushPostA.invSpecA (l := fl4LabelOf lbl.bv) (ac := .pageTableCap (specPtr ptr) .vsRootPtT
      (mapDataA mp asid 0#u64)) (fun x => ?_) (fun inv h => ?_) hP hOut hdone
      (show c0 = _ from (show absCapA (.Pml4 ptr mp asid) = c0 from hc2).symm) ?_ cptr
    · rw [dec_vsFlushA call x cte exs (args0.map UScalar.bv) _ hf, dec_vsFlushA call [] cte exs (args0.map UScalar.bv) _ hf]
    · exact dec_vsFlush_okA _ _ _ _ _ _ hf _ _ σ inv σ h
    · rw [hlab, ← hlI]
  | s2Root K hIpa cte hab hcov ptr asid va mp hcap _ _ _ blk call don fp extra hext args0 hlen hargs0 exs
      mi0 c0 buffer0 hF =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := FrontPinA.unique J.j.1.place hF F
    subst e1 e2 e3 e4 e5 e6
    have hP := J.s2FlushA K hIpa cte hab hcov ptr asid va mp hcap lbl len buf blk call don fp extra hext args0
      hlen hargs0 [] exs
    rw [hcap] at hd
    rw [hd, WP.spec_ok] at hP
    have hc2 : CapEqA (.Ept ptr 0#u64 mp asid va) c0 := by rw [← hcap]; exact hc.2
    refine FlushPostA.invSpecA (l := fl4LabelOf lbl.bv) (ac := .ext (.stage2VSpaceCap (specPtr ptr)
      (asidDataA mp asid))) (fun x => rfl) (fun inv h => ?_) hP hOut hdone
      (show c0 = _ from (show absCapA (.Ept ptr 0#u64 mp asid va) = c0 from hc2).symm) ?_ cptr
    · exact dec_s2Flush_okA _ _ _ _ _ _ _ _ σ inv σ h
    · rw [hlab, ← hlI]
  | frame K hIpa cte hab hcov fpa rt asid va sz dev mp e hcap lbl len buf hl blk call don fp extra hext args0 hlen
      hargs0 x0 hx0 exs hex mi0 c0 buffer0 hF =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := FrontPinA.unique J.j.1.place hF F
    subst e1 e2 e3 e4 e5 e6
    obtain ⟨hfl, -, hd1, ht1⟩ := labNA_frFlA lbl.val hl.1 hl.2
    have hf : isPageFlushLabel (invocationType (specLabelWord (fl4LabelOf lbl.bv))) = true := by
      rw [fl4LabelOf_bvA, invType_specA]; exact hfl
    rw [← fl4LabelOf_bvA] at hd1 ht1
    have hP := J.frFlushA K hIpa cte hab hcov fpa rt asid va sz dev mp e hcap lbl len buf hl blk call don fp
      extra hext args0 hlen hargs0 x0 hx0 [] exs hex
    rw [hcap] at hd
    rw [hd, WP.spec_ok] at hP
    have hc2 : CapEqA (.Frame fpa sz rt dev mp e asid va) c0 := by rw [← hcap]; exact hc.2
    refine FlushPostA.invSpecA (l := fl4LabelOf lbl.bv) (ac := (absFrameE e (specPtr fpa) (vmRightsOfA rt)
      (frameSizeOfA sz) dev (mapDataA mp asid va))) (fun x => ?_) (fun inv h => ?_) hP hOut hdone
      (show c0 = _ from (show absCapA (.Frame fpa sz rt dev mp e asid va) = c0 from hc2).symm) ?_ cptr
    · cases e with
      | true =>
        rw [show absFrameE true (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
          .ext (.stage2FrameCap (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) from rfl,
          dec_frFlS2A call x cte exs (args0.map UScalar.bv) _ hf hd1 ht1,
          dec_frFlS2A call [] cte exs (args0.map UScalar.bv) _ hf hd1 ht1]
      | false =>
        show fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args0.map UScalar.bv) x cte
          (.frameCap (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs =
          fl4ArchDecodeInvocation (Z := Unit) call (fl4LabelOf lbl.bv) (args0.map UScalar.bv) [] cte
          (.frameCap (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs
        unfold fl4ArchDecodeInvocation
        dsimp only
        simp only [if_neg hd1, if_neg ht1, if_pos hf]
    · exact dec_frFlush_okA _ _ _ _ _ _ hf hd1 ht1 _ _ _ _ _ _ σ inv σ h
    · rw [hlab, ← hlI]

end

end

end Fl4ProofsA64.P3
