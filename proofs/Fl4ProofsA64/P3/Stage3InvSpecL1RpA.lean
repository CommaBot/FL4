/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **the one-word reply group's `InvSpecA`** (`ReplyScopeA.invSpecA`).

FL4 replies inside these two arms' decode (`ARMPageGetAddress`, `ARMPageTestAndClearAccessed`) and resumes the caller;
the spec's perform returns the one word and leaves the caller `Restart`, its own epilogue (`epiSpecA`) replying. So
the record's spec state is the state *after* that epilogue: the second disjunct of `PerfSpecA` (the perform ends at
`σ2`, the caller is `Restart` there, and `epiSpecA` reaches `σ'`). Both performs leave the state unchanged
(`ReplyArm.invSpecA`'s `hperfSt`). The spec decode does not read the `CapRef` argument of a frame's
`TestAndClearAccessed` (`tcDec_xslotA`).

Named premises: those of the arms (`ReplyScopeA.sound`). New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecL1FlA
import Fl4ProofsA64.P3.Stage3DispReplyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- A lifted state-keeping computation keeps the state. -/
theorem liftE_stateA {α : Type} {m : Fl4Spec.NonDet (State Unit) α} (hm : ∀ σ x σ', (x, σ') ∈ (m σ).1 → σ' = σ)
    {σ σ' : State Unit} {a : α}
    (h : (.ok a, σ') ∈ ((Fl4Spec.NonDetE.liftE (ε := Unit) m : PMonad Unit α).run σ).1) : σ' = σ := by
  unfold Fl4Spec.NonDetE.liftE at h
  rw [ExceptT.run_lift] at h
  obtain ⟨y, hy, hyy⟩ := mem_bindA.1 h
  have e : (Except.ok a, σ') = (Except.ok y.1, y.2) := hyy
  rw [(Prod.mk.inj e).2]
  exact hm σ y.1 y.2 hy

/-- `ARMPageGetAddress`'s perform keeps the state. -/
theorem perfSt_getAddrA (p : ObjRef) (σ1 σ2 : State Unit) (rv : List Data)
    (h : (.ok rv, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.spec (.invokePage (.pageGetAddr p)))).run σ1).1) :
    σ2 = σ1 :=
  liftE_stateA (m := performPgInvGetAddr (Z := Unit) p) (fun σ x σ' h => congrArg Prod.snd h) h

/-- `ARMPageTestAndClearAccessed`'s perform keeps the state. -/
theorem perfSt_testClearA (p : ObjRef) (σ1 σ2 : State Unit) (rv : List Data)
    (h : (.ok rv, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) (.testAndClearAccessed p)).run σ1).1) :
    σ2 = σ1 :=
  liftE_stateA (m := performTestAndClearAccessed (Z := Unit) p) (fun σ x σ' h => h.2) h

/-- The spec's `TestAndClearAccessed` decode does not read the `CapRef` argument. -/
theorem tcDec_xslotA (calling : Bool) (args : List Data) (x y : CapRef) (cte : CslotPtr) (e : Bool) (p : ObjRef)
    (R : CapRights) (sz : VMPageSize) (dev : Bool) (md : Option (Asid × VSpaceRef)) (exs : List (Cap × CslotPtr)) :
    fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args x cte
      (absFrameE e p R sz dev md) exs =
    fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args y cte
      (absFrameE e p R sz dev md) exs := by
  have h1 : ¬ ((Fl4Label.ext .armPageTestAndClearAccessed) = Fl4Label.ext .armPageDeriveSubframe) := fun h => by
    cases h
  cases e
  · show fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args x cte
      (.frameCap p R sz dev md) exs = fl4ArchDecodeInvocation (Z := Unit) calling
      (.ext .armPageTestAndClearAccessed) args y cte (.frameCap p R sz dev md) exs
    unfold fl4ArchDecodeInvocation
    dsimp only
    simp only [if_neg h1, eq_self_iff_true, if_true]
  · show fl4ArchDecodeInvocation (Z := Unit) calling (.ext .armPageTestAndClearAccessed) args x cte
      (.ext (.stage2FrameCap p R sz dev md)) exs = fl4ArchDecodeInvocation (Z := Unit) calling
      (.ext .armPageTestAndClearAccessed) args y cte (.ext (.stage2FrameCap p R sz dev md)) exs
    unfold fl4ArchDecodeInvocation
    dsimp only
    simp only [if_neg h1, eq_self_iff_true, if_true]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **One reply arm's `InvSpecA`**, from its spec outcome `ReplySpecA`. -/
theorem ReplyArm.invSpecA {call blk don : Bool} {inv : Fl4ArchInvocation} {σ σ' : State Unit}
    (hperfSt : ∀ (σ1 σ2 : State Unit) (rv : List Data),
      (.ok rv, σ2) ∈ ((fl4ArchPerformInvocation (Z := Unit) inv).run σ1).1 → σ2 = σ1)
    (hset : ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False))
    (rep : ReplySpecA σ call inv σ') {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Data} {cptr : CapRef}
    (hdec : (.ok (Fl4Invocation.invokeArchObject inv), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨x, σ2, w, hx, hp, hr⟩ := rep
  refine ⟨.invokeArchObject inv, stUpdA σ σ.curThread x .restart, hdec, hset x hx, ?_, fun h => by first | cases h | simp_all⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  refine ⟨[w], Or.inr ⟨σ2, ?_, ?_⟩⟩
  · have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeArchObject inv) =
        fl4ArchPerformInvocation inv := by
      cases blk <;> cases call <;> cases don <;> rfl
    rw [run]
    exact hp
  · have e2 := hperfSt _ _ _ hp
    have hk : σ2.kheap σ.curThread = some (.tcb { x with tcbState := .restart }) := by
      rw [e2]; simp [stUpdA, setObjA]
    have getSt : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False) :=
      threadGet_eqA Tcb.tcbState hk
    unfold epiSpecA
    rw [nd_bind_oneA getSt]
    exact hr

set_option maxHeartbeats 4000000 in
/-- **The one-word reply group's `InvSpecA`** (module docstring). -/
theorem ReplyScopeA.invSpecA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : ReplyScopeA st AR Z OS ar s σ lbl len slot blk call don fp buf extra Out)
    {info : msginfo.MessageInfo} (hlI : lbl = info.label)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hst := J.setRestartA
  cases h with
  | getAddress cte hab hcov fpa rt asid va sz dev mp e hcap _ _ _ _ _ _ _ hext hSC =>
    obtain ⟨⟨r0, s0, a0⟩, eq, hD, hr1, hrest⟩ := spec_existsA
      (J.getAddrA hA hM hPl hfm cte hab hcov fpa rt asid va sz dev mp e hcap len buf blk call don fp extra hext hSC
        args cptr excaps)
    rw [hcap] at hd
    have hr : r = r0 := (Prod.mk.inj (okinj (hd.symm.trans eq))).1
    replace hr1 : r0 = .Ok () := hr1
    have hdn : done = true := by
      rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h2
      · rw [hr, hr1] at h2; cases h2
    subst hdn
    have hcs : cte = sl := cslotAddrA_inj J.j.1.place hab F.habs F.hslot
    subst hcs
    have hc2 : CapEqA (.Frame fpa sz rt dev mp e asid va) c := by rw [← hcap]; exact hc.2
    have ec : c = .archObjectCap (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) := (show absCapA (.Frame fpa sz rt dev mp e asid va) = c from hc2).symm
    have hl : fl4LabelOf mi.miLabel = archL .armPageGetAddress := by
      rw [B.1, ← hlI, fl4_abi.label.ARMPageGetAddress]
      rfl
    refine ReplyArm.invSpecA (inv := .spec (.invokePage (.pageGetAddr (specPtr fpa)))) (perfSt_getAddrA _) hst hOut ?_
    rw [ec]
    have dec : fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr cte
        (.archObjectCap (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)))
        excaps buffer = Fl4Spec.NonDetE.liftME Fl4Invocation.invokeArchObject
          (fl4ArchDecodeInvocation call (fl4LabelOf mi.miLabel) args cptr cte
            (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) excaps) := rfl
    rw [dec, hl]
    exact mem_liftME_okPinA (by rw [hD]; exact rfl)
  | testClear K cte hab hcov fpa rt asid va sz dev mp e hcap _ _ _ _ _ _ _ hext hSC args0 exs mi0 c0 buffer0 hF =>
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := FrontPinA.unique J.j.1.place hF F
    subst e1 e2 e3 e4 e5 e6
    obtain ⟨⟨r0, s0, a0⟩, eq, hpost⟩ := spec_existsA
      (J.testClearA hA hM hPl hfm K cte hab hcov fpa rt asid va sz dev mp e hcap len buf blk call don fp extra hext
        hSC args0 [] exs)
    rw [hcap] at hd
    have hr : r = r0 := (Prod.mk.inj (okinj (hd.symm.trans eq))).1
    have hc2 : CapEqA (.Frame fpa sz rt dev mp e asid va) c0 := by rw [← hcap]; exact hc.2
    have ec : c0 = .archObjectCap (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) := (show absCapA (.Frame fpa sz rt dev mp e asid va) = c0 from hc2).symm
    have hl : fl4LabelOf mi0.miLabel = .ext .armPageTestAndClearAccessed := by
      rw [B.1, ← hlI, fl4_abi.label.ARMPageTestAndClearAccessed]
      rfl
    rcases hOut with ⟨-, e', hDe⟩ | ⟨hD, rep⟩
    · exfalso
      rcases hpost with ⟨-, e'', hDe2, ex, hrx, hrel⟩ | ⟨hD2, -⟩
      · replace hrx : r0 = .Err ex := hrx
        rcases hdone with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [hr, hrx] at h2; cases h2
        · rw [hr, hrx] at h2
          exact hrel.ne_preemptedA (core.result.Result.Err.inj h2)
      · have := single_fstA (hDe.symm.trans hD2)
        cases this
    · rcases hpost with ⟨-, e'', hDe2, -⟩ | ⟨hD2, hr1, -⟩
      · exfalso
        have := single_fstA (hDe2.symm.trans hD)
        cases this
      · replace hr1 : r0 = .Ok () := hr1
        have hdn : done = true := by
          rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
          · exact h2
          · rw [hr, hr1] at h2; cases h2
        subst hdn
        refine ReplyArm.invSpecA (inv := .testAndClearAccessed (specPtr fpa)) (perfSt_testClearA _) hst rep ?_
        rw [ec]
        have dec : fl4DecodeInvocation (Z := Unit) call false mi0.miLabel (args0.map UScalar.bv) cptr cte
            (.archObjectCap (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)))
            exs buffer0 = Fl4Spec.NonDetE.liftME Fl4Invocation.invokeArchObject
              (fl4ArchDecodeInvocation call (fl4LabelOf mi0.miLabel) (args0.map UScalar.bv) cptr cte
                (absFrameE e (specPtr fpa) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs) := rfl
        rw [dec, hl, tcDec_xslotA call _ cptr []]
        refine mem_liftME_okPinA ?_
        rw [hD]
        exact rfl

end

end

end Fl4ProofsA64.P3
