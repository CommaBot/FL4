/-
P4 (DESIGN.md §9), confidentiality **W16-S3, AArch64: `NBSendRecv` at the pair** (`ConfEntryNBSendRecvA`; prefix `cernb_`; over `ConfEntryRecvA`, P3's `A64WitNBSendRecvA`).

`NBSendRecv` at the receive witness `witSAc cFail`: the destination register `x8` is `0`, whose CSpace walk succeeds at root CNode slot `0`, a `Null` cap. The first half
(`fl4HandleInvocationR rep false false true true`) decodes the `Null` cap to `invalidCapability 0`, swallowed (`calling = false`): one outcome, the state itself. Its
front end reads the IPC buffer's extra-cap word, so its outcome is taken from P3's refinement record at the post-budget state (`JSyscallA.firstFailRunA`), exactly as the
`Send` pair's front end (`ConfEntrySendTopA`); the theorem is therefore stated at `Unit` (no `DetEmb`). The second half is `handle_recv true true`, the cap-fault arm of
`ConfEntryRecvA`, whose body outcome is the receive family's `cefcB`.
* `cernb_pre`: at `tsS (witSAc cFail …)` the first half has the one outcome `(.ok (), tsS …)`;
* `cernb_body`: the whole entry body, `cefcB`; `cernb_core`: two runs' outcomes are `ReadsEquiv` / `AffectsEquiv` (the finish, `cerc_equiv`);
* `witPair_nbsendRecv_closed`: P3's `wit_comb_topNB` at both Rust stores `witSc cFail … mt` / `mt'`, `cernb_core`.
Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`, `hcap0` (the extra-cap word). No [J], no [W], no oracle premise. New module; nothing in the
existing files is edited.
-/
import Fl4ProofsA64.P4.ConfEntryRecvA
import Fl4ProofsA64.P3.A64WitNBSendRecvA

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

/-! ### The `x8` read -/

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

theorem cernb_x8Reg : (witTcbA cFail).tcbArch.tcbContext.userRegs nbsendRecvDest = 0 := by
  first | rfl | simp [witTcbA, witRegs, nbsendRecvDest, rootRegsA]

/-- The destination-register read: `0`. -/
theorem cernb_getCapReg {t : State Z} {T : Tcb} (hk : t.kheap t.curThread = some (.tcb T))
    (hreg : T.tcbArch.tcbContext.userRegs nbsendRecvDest = 0) :
    Outs (getCapReg nbsendRecvDest : SMonad Z CapRef) t {(toBl (0#u64 : U64).bv, t)} := by
  have e := asUser_getRegister_eqAD (σ := t) hk nbsendRecvDest
  rw [hreg] at e
  unfold getCapReg NonDet.liftM
  refine Outs.bind1 (Outs.gets' (fun s : State Z => s.curThread) t) ?_
  refine Outs.bind1 (a := (0 : BitVec 64)) (s' := t) (fun x => by rw [e]) ?_
  exact Outs.pure' _ _

end

/-! ### The first half at the post-budget state -/

section
variable {sl : U64} {uw : U64 → U64}

theorem cernb_outs_of_eq {α : Type} {m : NonDet (State Unit) α} {s : State Unit} {S : Set (α × State Unit)}
    (h : m s = (S, False)) : Outs m s S := fun x => by rw [h]

set_option maxHeartbeats 4000000 in
/-- **The first half of `NBSendRecv` at the post-budget state is a no-op** (the one outcome `(.ok (), tsS …)`). -/
theorem cernb_pre (O : OpaqueWA) {r mt : U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hcap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64) (a : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (rep : Bool) :
    (fl4HandleInvocationR (Z := Unit) rep false false true true (toBl (0#u64 : U64).bv)).run (tsS (witSAc cFail wNow mt sl uw)) =
      ({(.ok (), tsS (witSAc cFail wNow mt sl uw))}, False) := by
  have I := wit_entryIn O (c0 := cFail) (r := r) (mt := mt) (uw := uw) hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id O (c0 := cFail) hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have budget := JSyscallA.budgetOkSysA (AR' := fun _ _ => True) I.J I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsuf O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, -, tr⟩ := spec_existsA budget
  have ee := ok_inj_ff (eb.symm.trans hb)
  have hsb : sb = witSc cFail r wNow mt sl uw := congrArg (fun p => p.2.1) ee
  have hb1 : b = true := congrArg Prod.fst ee
  obtain ⟨Jr, -⟩ := tr hb1
  rw [hsb] at Jr
  have e1' : fl4BudgetOk (Z := Unit) (witSAc cFail wNow mt sl uw) = ({(true, τ)}, False) := by
    rw [hb1] at e1; exact e1
  have hτ : τ = tsS (witSAc cFail wNow mt sl uw) := by
    have := (cerc_ok O hsl (m := mt) (s := witSAc cFail wNow mt sl uw) (uw := uw) rfl (true, τ)).1
      (by rw [e1']; exact Set.mem_singleton _)
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 this)).2
  rw [← hτ]
  exact Jr.firstFailRunA rep (wit_nbPfx (r := r) (mt := mt) (sl := sl) hcap0) wit_slot0_cap .null

end

/-! ### The entry body -/

section
variable {sl : U64} {uw : U64 → U64}

/-- **The entry body of `NBSendRecv` at the witness**: one outcome, `cefcB`. -/
theorem cernb_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} (rep : Bool)
    (hf : (fl4HandleInvocationR (Z := Unit) rep false false true true (toBl (0#u64 : U64).bv)).run
      (tsS (witSAc cFail wNow m sl uw)) = ({(.ok (), tsS (witSAc cFail wNow m sl uw))}, False)) :
    Outs (cercBd (Z := Unit) rep .sysNBSendRecv) (witSAc cFail wNow m sl uw)
      {((), cefcB (witTcbA cFail) (witSAc cFail wNow m sl uw))} := by
  have hW : (witSAc cFail wNow m sl uw).toAbstractState = (witSAc cFail wNow m sl uw).toAbstractState := rfl
  obtain ⟨-, hkh, -⟩ := cerc_tsFacts (sl := sl) (uw := uw) hW
  have hct0 : (witSAc cFail wNow m sl uw).curThread = specPtr (bwv RTb) := rfl
  have hct : (tsS (witSAc cFail wNow m sl uw)).curThread = specPtr (bwv RTb) := hct0
  have hk : (witSAc cFail wNow m sl uw).kheap (specPtr (bwv RTb)) = some (.tcb (witTcbA cFail)) := cerc_rt m
  have hk' : (tsS (witSAc cFail wNow m sl uw)).kheap (tsS (witSAc cFail wNow m sl uw)).curThread =
      some (.tcb (witTcbA cFail)) := by rw [hct, hkh]; exact cerc_rt m
  have hact : (tsS (witSAc cFail wNow m sl uw)).schedulerAction = .resumeCurThread := rfl
  have hev : Outs (ExceptT.run (fl4HandleEvent rep (.syscallEvent .sysNBSendRecv) : PMonad Unit Unit)) (witSAc cFail wNow m sl uw)
      {(.ok (), cefcB (witTcbA cFail) (witSAc cFail wNow m sl uw))} := by
    unfold fl4HandleEvent
    refine outsE_bind_ok (outsE_lift (cerc_ok O hsl hW)) ?_
    unfold NonDetE.whenE
    rw [if_pos rfl]
    unfold fl4HandleSyscall fl4HandleSyscallWith
    dsimp only
    refine outsE_bind_ok (outsE_lift (cernb_getCapReg hk' cernb_x8Reg)) ?_
    refine outsE_bind_ok (cernb_outs_of_eq hf) ?_
    exact outsE_lift (cerc_handleRecv hk' cerc_hc3 cerc_ctable cerc_capReg hact true true)
  unfold cercBd
  refine Outs.bind1 (Outs.gets' _ _) ?_
  refine Outs.bind1 (cerc_ip_id (t := (witSAc cFail wNow m sl uw).curThread) (by rw [hct0]; exact hk)) ?_
  refine Outs.bind1 (outsE_handleE_ok hev) ?_
  exact Outs.pure' _ _

end

/-! ### The finish and the two-run relation (at `Unit`) -/

section
variable {sl : U64} {uw : U64 → U64}

theorem cernb_cfOut_mr {timer : State Unit → Fl4TimerView} {m : U64} {b : State Unit} {y : Unit × State Unit}
    (hy : y ∈ CfOut timer m b) :
    ∃ r, y.2 = {cefiSw b with machineState := {(cefiSw b).machineState with machineStateRest := r}, reprogramTimer := false} := by
  obtain ⟨x, hx, rfl⟩ := hy
  rcases hx with ⟨-, rfl⟩ | ⟨-, ms', hms, rfl⟩
  · exact ⟨(cefiSw b).machineState.machineStateRest, rfl⟩
  · obtain ⟨r, hr⟩ := mrl_out (f := ignoreFailure (setDeadlineImpl (cefiDl timer m (cefiSw b)))) (x := ((), ms')) hms
    exact ⟨r, by rw [show ms' = _ from hr]⟩

theorem cernb_trunc (T : Tcb) (s : State Unit) : trunc (cefiSw (cefcB T (emb s))) = cefiSw (cefcB T s) := by
  first | rfl | (cases s; rfl)

/-- **Two runs' outcomes of the entry are `ReadsEquiv` and `AffectsEquiv`.** -/
theorem cernb_core (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {mt mt' : U64} (rep : Bool)
    (hf₁ : (fl4HandleInvocationR (Z := Unit) rep false false true true (toBl (0#u64 : U64).bv)).run
      (tsS (witSAc cFail wNow mt sl uw)) = ({(.ok (), tsS (witSAc cFail wNow mt sl uw))}, False))
    (hf₂ : (fl4HandleInvocationR (Z := Unit) rep false false true true (toBl (0#u64 : U64).bv)).run
      (tsS (witSAc cFail wNow mt' sl uw)) = ({(.ok (), tsS (witSAc cFail wNow mt' sl uw))}, False))
    (view₁ view₂ : State Unit → Fl4TimerView) {τ₁ τ₂ : State Unit}
    (h₁ : ((), τ₁) ∈ ((cercBd (Z := Unit) rep .sysNBSendRecv >>= fun _ => fl4Finish kLimitA view₁) (witSAc cFail wNow mt sl uw)).1)
    (h₂ : ((), τ₂) ∈ ((cercBd (Z := Unit) rep .sysNBSendRecv >>= fun _ => fl4Finish kLimitA view₂) (witSAc cFail wNow mt' sl uw)).1) :
    ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  have eU₁ : Outs (cercBd (Z := Unit) rep .sysNBSendRecv >>= fun _ => fl4Finish kLimitA view₁ : SMonad Unit Unit)
      (witSAc cFail wNow mt sl uw) (CfOut view₁ mt (cefcB (witTcbA cFail) (witSAc cFail wNow mt sl uw))) :=
    Outs.bind1 (cernb_body O hsl rep hf₁) (cefi_outs_finish (cerc_finPre O (sl := sl) (uw := uw) rfl) O.nd kLimitA view₁)
  have eU₂ : Outs (cercBd (Z := Unit) rep .sysNBSendRecv >>= fun _ => fl4Finish kLimitA view₂ : SMonad Unit Unit)
      (witSAc cFail wNow mt' sl uw) (CfOut view₂ mt' (cefcB (witTcbA cFail) (witSAc cFail wNow mt' sl uw))) :=
    Outs.bind1 (cernb_body O hsl rep hf₂) (cefi_outs_finish (cerc_finPre O (sl := sl) (uw := uw) rfl) O.nd kLimitA view₂)
  obtain ⟨r₁, e₁⟩ := cernb_cfOut_mr ((eU₁ ((), τ₁)).1 h₁)
  obtain ⟨r₂, e₂⟩ := cernb_cfOut_mr ((eU₂ ((), τ₂)).1 h₂)
  obtain ⟨hb1, ha1⟩ := cerc_equiv (sl := sl) (uw := uw) (aag := aagW) (l := Lb3.mid) (mt := mt) (mt' := mt') cerc_reads cerc_affects
  have hRb := hb1.trunc
  have hAb := ha1.trunc
  rw [cernb_trunc, cernb_trunc] at hRb hAb
  have e₁' : τ₁ = {cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt sl uw)) with
      machineState := {(cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt sl uw))).machineState with machineStateRest := r₁},
      reprogramTimer := false} := e₁
  have e₂' : τ₂ = {cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt' sl uw)) with
      machineState := {(cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt' sl uw))).machineState with machineStateRest := r₂},
      reprogramTimer := false} := e₂
  refine ⟨?_, ?_⟩
  · rw [e₁', e₂']
    exact ((ReadsEquiv.of_mr aagW (emb (cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt sl uw)))) r₁ false).symm.trans
      (hRb.emb.trans (ReadsEquiv.of_mr aagW (emb (cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt' sl uw)))) r₂ false))).trunc
  · rw [e₁', e₂']
    exact ((AffectsEquiv.of_mr aagW Lb3.mid (emb (cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt sl uw)))) r₁ false).symm.trans
      (hAb.emb.trans (AffectsEquiv.of_mr aagW Lb3.mid (emb (cefiSw (cefcB (witTcbA cFail) (witSAc cFail wNow mt' sl uw)))) r₂ false))).trunc

end

/-! ### The closed pair -/

section
variable {sl : U64} {uw : U64 → U64}

/-- **The closed Rust-level two-run non-interference theorem of `NBSendRecv`** (`x8 = 0` names the `Null` slot 0: first half a swallowed decode error,
receive half the cap-fault arm, no handler): P3's `wit_comb_topNB` at both Rust stores `witSc cFail … mt` / `mt'` and `cernb_core`. Named premises: [P] `OpaqueWA`, the
witness facts `hsl`, `hr`, `ha`, `ha'`, `hcap0`. No [J], no [W], no oracle premise. -/
theorem witPair_nbsendRecv_closed {r mt mt' : U64} (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hcap0 : ∀ b : U64, b.val = IPb + 976 → uw b = 2#u64)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSAc cFail wNow mt sl uw).machineState)
    (ha' : WClock a' (witSAc cFail wNow mt' sl uw).machineState) (number : I64) (rep : Bool)
    (hnum : number = syscallNumberA .sysNBSendRecv) :
    witSc cFail r wNow mt sl uw ≠ witSc cFail r wNow mt' sl uw ∧ PasRefined aagW (witSAc cFail wNow mt sl uw) ∧
      PasRefined aagW (witSAc cFail wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      AffectsEquiv aagW Lb3.mid (witSAc cFail wNow mt sl uw) (witSAc cFail wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBSendRecv)) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBSendRecv)) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.syscall number rep .sysNBSendRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt sl uw) a (.syscall number rep .sysNBSendRecv)))) (witSAc cFail wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.syscall number rep .sysNBSendRecv) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kBodyA bst AR1 (witSc cFail r wNow mt' sl uw) a' (.syscall number rep .sysNBSendRecv)))) (witSAc cFail wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  refine ⟨cerc_rust_ne h, cerc_refined _, cerc_refined _, cerc_reads, cerc_affects, ?_⟩
  obtain ⟨-, H₁⟩ := wit_comb_topNB (r := r) (mt := mt) (uw := uw) O hsl hr hcap0 a ha number rep hnum
  obtain ⟨-, H₂⟩ := wit_comb_topNB (r := r) (mt := mt') (uw := uw) O hsl hr hcap0 a' ha' number rep hnum
  have hf₁ := cernb_pre (sl := sl) (uw := uw) O (r := r) (mt := mt) hsl hr hcap0 a ha rep
  have hf₂ := cernb_pre (sl := sl) (uw := uw) O (r := r) (mt := mt') hsl hr hcap0 a' ha' rep
  refine WP.spec_mono H₁ fun o₁ k₁ => WP.spec_mono H₂ fun o₂ k₂ => ?_
  obtain ⟨τ₁, m₁, k₁⟩ := k₁
  obtain ⟨τ₂, m₂, k₂⟩ := k₂
  have core := cernb_core (sl := sl) (uw := uw) O hsl (mt := mt) (mt' := mt') rep hf₁ hf₂ _ _ m₁ m₂
  exact ⟨τ₁, τ₂, m₁, m₂, k₁, k₂, core.1, core.2⟩

end

end

end Fl4ProofsA64.P4
