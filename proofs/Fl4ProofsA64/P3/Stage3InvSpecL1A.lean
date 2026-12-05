/-
P3 (aarch64, A64-P3 Lift 1b, T3 dispatch): **`InvSpecA` for the Lift 1 groups** (the Domain, `Err`, and shared
front-end plumbing; the other groups are in `P3/Stage3InvSpecL1{Fl,Rp,Irq}A`).

Each group's theorem has the shape of `IpcScopeA.invSpecA`: from a scope member, the FL4 decode's outcome `r`, the
scope's `Out`, and the front end's values (`FrontPinA`, `CapRelA`, `ExtraOKA`, `ArgsLabA`), the spec decode of the
actual cap and message has the operation the arm's `Out` performs. The scope constructors' spec data are pinned by
equations (`FrontPinA`), as Plan B's.

* `ArgsLabA`, `JSyscallA.argsLabA`: the spec message info's label word is FL4's, and the spec message words are FL4's
  `syscall_arg`s.
* `ErrScopeA.false_of`: an `Err` group member contradicts `done` (its `Err` is not `Preempted`): `InvSpecA` is vacuous.
* `DomScopeA.invSpecA`.

Named premises: those of the arms (`DomScopeA.sound`). New module.
-/
import Fl4ProofsA64.P3.Stage3DispTopA
import Fl4ProofsA64.P3.Stage3InvSpecIpcA
import Fl4ProofsA64.P3.Stage3InvSpecTopA
import Fl4ProofsA64.P3.DomainSetDispatchA
import Fl4ProofsA64.P3.Stage3PinCnA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A perform whose spec step is a lifted `m` followed by the empty reply. -/
theorem perform_liftThenNilA {m : Fl4Spec.NonDet (State Unit) Unit} {σ σ' : State Unit}
    (h : m σ = ({((), σ')}, False)) :
    (.ok [], σ') ∈ ((Fl4Spec.NonDetE.liftE (ε := Unit) (do m; return ([] : List Data)) :
      PMonad Unit (List Data)).run σ).1 := by
  refine liftE_memA ?_
  exact mem_bindA.2 ⟨((), σ'), by rw [h]; exact Set.mem_singleton _, Set.mem_singleton _⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **An `Err` group member contradicts a `done` outcome** (module docstring). -/
theorem ErrScopeA.false_of {lbl len slot : U64} {blk call don fp : Bool} {buf : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Out : State Unit → Prop}
    (h : ErrScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a'))
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted)) : False := by
  have key : ∀ (e : error.Exc) (s'' : S) (a'' : A), e ≠ .Preempted →
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Err e, s'', a'') → False := by
    intro e s'' a'' hne hd'
    have := (Prod.mk.inj (okinj (hd'.symm.trans hd))).1
    rcases hdone with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1] at this; cases this
    · rw [h1] at this
      exact hne (core.result.Result.Err.inj this)
  cases h with
  | nonArch hA _ _ _ _ _ _ _ _ _ hcap hCs h1 hsl e s' a' hd' hne => exact key e s' a' hne hd'
  | irqControl hA hM _ _ _ _ _ _ _ _ _ hcap e s' a' hd' hne => exact key e s' a' hne hd'

set_option maxHeartbeats 4000000 in
/-- **The Domain group's `InvSpecA`** (module docstring). -/
theorem DomScopeA.invSpecA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : DomScopeA st AR Z OS ar s a σ lbl len slot blk call don fp buf extra Out)
    {info : msginfo.MessageInfo} (hlI : lbl = info.label) (hlnI : len = msgLenA info buf)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {args : List Data} (F : FrontPinA Z.th σ slot mi sl c excaps buffer args) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  cases h with
  | set slot hsl hcov hcap len buf x0 t blk call don extra hext hSC hl0 hd0 he0 hx1 hx0 hcx hCs h1 =>
    have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hx0).1.2.2.2.2.2 t hcx
    have T := J.toJStage3A.toTA J.sact J.noSwitch
    have hon : L.mem s (affA t) = L.cpu s := T.onCore_single hCs h1 ht
    have hstall := J.stallTA hCs h1 ht
    obtain ⟨σ1, σ2, s2, -, -, hdec, -⟩ :=
      J.setDomainA hA hM hPl hfm hsl hcov hcap hext hSC hl0 hd0 he0 hx1 hx0 hcx hon hstall
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    have hdn : done = true := by
      rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h2
      · rw [hr] at h2; cases h2
    subst hdn
    obtain ⟨σ1', e1', e2'⟩ := hOut
    obtain ⟨hlab, argsU, hae, hlen, hargs⟩ := B
    have hc2 : CapEqA .Domain c := by rw [← hcap]; exact hc.2
    have ec : c = .domainCap := (show absCapA .Domain = c from hc2).symm
    -- the message words: the domain 0
    have hne : argsU ≠ [] := fun e => hl0 (by
      apply UScalar.eq_of_val_eq
      have : len.val = 0 := by rw [hlnI, hlen, e]; rfl
      simpa using this)
    obtain ⟨y0, rest, rfl⟩ : ∃ y0 rest, argsU = y0 :: rest := by
      cases argsU with
      | nil => exact absurd rfl hne
      | cons y r => exact ⟨y, r, rfl⟩
    have ey : y0 = 0#u64 := okinj ((hargs 0#u64 y0 rfl).symm.trans hd0)
    subst ey
    -- the extra thread cap
    have ex0 : x0 = exAtA extra 0 := okinj (he0.symm.trans (exAtA_idx0 extra))
    obtain ⟨cap0, sl0, erest, hexc, hcap0⟩ : ∃ cap0 sl0 erest, excaps = (cap0, sl0) :: erest ∧
        cap0 = .threadCap (specPtr t) := by
      cases hcs : excaps with
      | nil => exact absurd (ex0.trans (hx.2.2 0 (by simp [hcs]) (by omega))) hx1
      | cons y rest' =>
        obtain ⟨ps, -, -, -, hrel⟩ := hx.2.1 0 (by simp [hcs])
        refine ⟨y.1, y.2, rest', rfl, ?_⟩
        simp only [hcs, List.getElem_cons_zero] at hrel
        rw [← ex0, capAtA_eq (st := st), hcx] at hrel
        exact (show absCapA (.Thread t) = y.1 from hrel.2).symm
    subst hcap0
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .domainSetSet := by
      rw [hlab, ← hlI]
      refine genLabel_specA ?_
      rw [fl4_abi.label.DomainSetSet]
      rfl
    have hsp : (decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel))
        ((0#u64).bv :: rest.map UScalar.bv) ((.threadCap (specPtr t), sl0) :: erest)).run σ =
        ({(.ok (.invokeDomainSet (specPtr t) 0), σ)}, False) := by
      unfold decodeDomainInvocation
      rw [hg]
      dsimp only
      rw [domainSet_specA]
      have hnd : ¬ (0#u64).bv.toNat ≥ numDomains := by
        have := numDomains_not_zero
        have h0 : (0#u64).bv.toNat = 0 := rfl
        omega
      simp only [hnd, ↓reduceIte]
      rfl
    refine ⟨.invokeDomain (.invokeDomainSet (specPtr t) 0), σ1', ?_, e1', ?_, fun h => by first | cases h | simp_all⟩
    · rw [hae, hexc, ec]
      have : fl4DecodeInvocation (Z := Unit) call false mi.miLabel ((0#u64 :: rest).map UScalar.bv) cptr sl .domainCap
          ((.threadCap (specPtr t), sl0) :: erest) buffer =
          Fl4Spec.NonDetE.liftME Fl4Invocation.invokeDomain (decodeDomainInvocation
            (specLabelWord (fl4LabelOf mi.miLabel)) ((0#u64).bv :: rest.map UScalar.bv) ((.threadCap (specPtr t), sl0) :: erest)) := rfl
      rw [List.map_cons] at this ⊢
      rw [this, run_liftME_okA hsp]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeDomain (.invokeDomainSet (specPtr t) 0)) =
          Fl4Spec.NonDetE.liftE (do invokeDomain (Z := Unit) (.invokeDomainSet (specPtr t) 0)
                                    return ([] : List Data)) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run]
      exact perform_liftThenNilA e2'
  | configure slot hsl hcov hcap len buf dur blk call don extra hext hSC hl0 hi0 hd0 hu0 hmax hend =>
    obtain ⟨σ1, σ2, s2, -, -, hdec, -⟩ :=
      J.domConfigureA hA hM hPl hfm hsl hcov hcap hext hSC hl0 hi0 hd0 hu0 hmax hend (blk := blk) (call := call)
        (don := don)
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    have hdn : done = true := by
      rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h2
      · rw [hr] at h2; cases h2
    subst hdn
    obtain ⟨σ1', e1', e2'⟩ := hOut
    obtain ⟨hlab, argsU, hae, hlen, hargs⟩ := B
    have hc2 : CapEqA .Domain c := by rw [← hcap]; exact hc.2
    have ec : c = .domainCap := (show absCapA .Domain = c from hc2).symm
    have h3 : 3 ≤ argsU.length := by
      rw [← hlen, ← hlnI]; scalar_tac
    obtain ⟨y0, y1, y2, rest, rfl⟩ : ∃ y0 y1 y2 rest, argsU = y0 :: y1 :: y2 :: rest := by
      match argsU, h3 with
      | y0 :: y1 :: y2 :: rest, _ => exact ⟨y0, y1, y2, rest, rfl⟩
    have e0 : y0 = 0#u64 := okinj ((hargs 0#u64 y0 rfl).symm.trans hi0)
    have e1 : y1 = 0#u64 := okinj ((hargs 1#u64 y1 rfl).symm.trans hd0)
    have e2 : y2 = dur := okinj ((hargs 2#u64 y2 rfl).symm.trans hu0)
    subst e0 e1 e2
    have hnd := J.toJStage3A.domOK
    have hlen2 : σ.domainList.length = 2 := hnd.len.trans (by
      simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES])
    have hst : y2 = 0#u64 → σ.domainStartIndex ≠ 0 := fun h e => hend h (UScalar.eq_of_val_eq (by
      rw [hnd.start, e]; rfl))
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .domainScheduleConfigure := by
      rw [hlab, ← hlI]
      refine genLabel_specA ?_
      rw [fl4_abi.label.DomainScheduleConfigure]
      rfl
    have hsp : (decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel))
        (((0#u64 : U64) :: 0#u64 :: y2 :: rest).map UScalar.bv) excaps).run σ =
        ({(.ok (.invokeDomainScheduleConfigure 0 0 (ucast domainDurationLen y2.bv)), σ)}, False) := by
      unfold decodeDomainInvocation
      rw [hg]
      exact domainConfigure_okA hlen2 rest hmax hst
    refine ⟨.invokeDomain (.invokeDomainScheduleConfigure 0 0 (ucast domainDurationLen y2.bv)), σ1', ?_, e1', ?_,
      fun h => by first | cases h | simp_all⟩
    · rw [hae, ec]
      have : fl4DecodeInvocation (Z := Unit) call false mi.miLabel
          (((0#u64 : U64) :: 0#u64 :: y2 :: rest).map UScalar.bv) cptr sl .domainCap excaps buffer =
          Fl4Spec.NonDetE.liftME Fl4Invocation.invokeDomain (decodeDomainInvocation
            (specLabelWord (fl4LabelOf mi.miLabel)) (((0#u64 : U64) :: 0#u64 :: y2 :: rest).map UScalar.bv)
            excaps) := rfl
      rw [this, run_liftME_okA hsp]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don
          (.invokeDomain (.invokeDomainScheduleConfigure 0 0 (ucast domainDurationLen y2.bv))) =
          Fl4Spec.NonDetE.liftE (do
            invokeDomain (Z := Unit) (.invokeDomainScheduleConfigure 0 0 (ucast domainDurationLen y2.bv))
            return ([] : List Data)) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run]
      exact perform_liftThenNilA e2'
  | setStart slot hsl hcov hcap len buf idx w blk call don extra hext hSC hl0 hi0 hidx hw hw0 =>
    obtain ⟨σ1, σ2, s2, -, -, hdec, -⟩ :=
      J.domSetStartA hA hM hPl hfm hsl hcov hcap hext hSC hl0 hi0 hidx hw hw0 (blk := blk) (call := call) (don := don)
    have hr : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans hdec))).1
    have hdn : done = true := by
      rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact h2
      · rw [hr] at h2; cases h2
    subst hdn
    obtain ⟨σ1', e1', e2'⟩ := hOut
    obtain ⟨hlab, argsU, hae, hlen, hargs⟩ := B
    have hc2 : CapEqA .Domain c := by rw [← hcap]; exact hc.2
    have ec : c = .domainCap := (show absCapA .Domain = c from hc2).symm
    have h1 : 1 ≤ argsU.length := by
      rw [← hlen, ← hlnI]; scalar_tac
    obtain ⟨y0, rest, rfl⟩ : ∃ y0 rest, argsU = y0 :: rest := by
      match argsU, h1 with
      | y0 :: rest, _ => exact ⟨y0, rest, rfl⟩
    have e0 : y0 = idx := okinj ((hargs 0#u64 y0 rfl).symm.trans hi0)
    subst e0
    have hnd := J.toJStage3A.domOK
    have two : (layout.NUM_DOMAIN_SCHEDULES).val = 2 := by
      simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
    have hlen2 : σ.domainList.length = 2 := hnd.len.trans two
    have hlt : y0.val < 2 := by
      have : y0.val < layout.NUM_DOMAIN_SCHEDULES.val := hidx
      omega
    have hne : Fl4SpecA64.the σ.domainList[y0.val]? ≠ domainEndMarker := by
      obtain ⟨p, d, w', hp, -, hw', r1, -, -⟩ := hnd.table y0 hidx
      have ew : w' = w := okinj (r1.symm.trans hw)
      rw [hp]
      intro h
      have hp2 : p.2 = 0 := by
        have h' : p = domainEndMarker := h
        rw [h']; rfl
      apply hw0
      rw [← ew]
      apply UScalar.eq_of_val_eq
      have := congrArg BitVec.toNat hw'
      rw [hp2] at this
      exact this
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .domainScheduleSetStart := by
      rw [hlab, ← hlI]
      refine genLabel_specA ?_
      rw [fl4_abi.label.DomainScheduleSetStart]
      rfl
    have hsp : (decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel))
        ((y0 :: rest).map UScalar.bv) excaps).run σ = ({(.ok (.invokeDomainScheduleSetStart y0.val), σ)}, False) := by
      unfold decodeDomainInvocation
      rw [hg]
      exact domainSetStart_okA hlen2 rest hlt hne
    refine ⟨.invokeDomain (.invokeDomainScheduleSetStart y0.val), σ1', ?_, e1', ?_,
      fun h => by first | cases h | simp_all⟩
    · rw [hae, ec]
      have : fl4DecodeInvocation (Z := Unit) call false mi.miLabel ((y0 :: rest).map UScalar.bv) cptr sl .domainCap
          excaps buffer = Fl4Spec.NonDetE.liftME Fl4Invocation.invokeDomain (decodeDomainInvocation
            (specLabelWord (fl4LabelOf mi.miLabel)) ((y0 :: rest).map UScalar.bv) excaps) := rfl
      rw [this, run_liftME_okA hsp]
      exact rfl
    · unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeDomain (.invokeDomainScheduleSetStart y0.val)) =
          Fl4Spec.NonDetE.liftE (do invokeDomain (Z := Unit) (.invokeDomainScheduleSetStart y0.val)
                                    return ([] : List Data)) := by
        cases blk <;> cases call <;> cases don <;> rfl
      rw [run]
      exact perform_liftThenNilA e2'

end

end

end Fl4ProofsA64.P3
