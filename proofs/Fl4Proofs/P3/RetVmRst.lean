/-
P3 (line mmuAD, gen 42b37): **the decoded retype with FL4's reset (`reset = true`) at `VmEptState`** — the
Architect's ruling (2026-11-29 03:55Z) items 1 and 2.

* **`fl4InvokeUntypedV_reset_ok`** / **`_err`**: P3/UtResetTopJ's `invoke_reset_ok` / `invoke_reset_err` for the
  spec's VCPU-extended invocation `fl4InvokeUntypedV` (its `vcpu::init` tail reads only the window).
* **`VmUtPost`**: the decoded retype's post at `VmEptState`: the spec's restart, then either `Ok ()` with an `ok`
  outcome of `fl4InvokeUntypedV` and `VmEptState` after, or `Preempted` with an `error` outcome and P3/RetVmReset's
  `VmEptPre` (the sets existential).
* **`ZvVirtAgree.code`**: `ZvVirtAgree` [P] (existing) gives `VirtCodeAgree` at every arch state.
* **`VmEptState.retypeRst`** (item 1, RAM): P3/RetVmDec's `VmEptState.restartK`; an unused cap (`fi = 0`): FL4's
  reset does nothing (`retype_reset_unused`, the spec's likewise `VirtUtInvV.fl4InvokeUntypedV_reset_unused`), so
  `VmEptState.retypeRG`; a used cap: P3/RetVmResetQ's `VmEptState.reset_untyped` at the restart's state (`PPR0` by
  `JAtZB.ppr0_start` and the restart, the kept references by `dead_childless` + `RegionUnrefAt`, `VsReachMiss` as
  `JAtZ.utResetJM`'s `hVM`); done: P3/UtDevReset's `retEntry_of_reset` (the entry facts factored out of
  `JAtZ.utResetJM`), then P3/RetVmAll's `VmEptState.retype` at the reset state (`XOff X p sb`); preempted:
  `ResetPostQ.vmPre`.
* **`VmEptState.reset_untypedD`** (item 2): P3/UtDevReset's `JAtZB.reset_untypedDQ` for `Q = VcpuCore ∧ EptCore` at
  the dropped sets, `Q` at the dropped state by P3/RetVmDrop's `VmEptState.dropD`, across the free-index write by
  P3/RetVmResetQ's `VmQ.setFi` (generalised over the device flag).
* **`VmEptState.retypeRstD`** (item 2, device): as `retypeRst`, the reset by `reset_untypedD` (no preemption).

The VCPU type's facts (`h14`): `∀ a, CapAgree arI a` (the arch state changes across the reset: virt gen 11's [P],
existing, as P3/JAtZV3Vmcs takes it), `ZvVirtAgree arI` [P] (existing) and FL4's gate (`virtualization() ≠ 0`).
Named premises otherwise those of `VmEptState.retype` / `reset_untyped`, `RegionUnrefAt` [J] (existing),
`hRd0` [J] (existing, `JAtZ.ppr0_start`'s), `DevApart` / `DevFreeT` / `DevGpm` [J] (existing). No new premise.
No `sorry`; only the three standard axioms. New file.
-/
import Fl4Proofs.P3.RetVmResetQ
import Fl4Proofs.P3.VirtUtInvV
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section SpecV
open Fl4Spec

/-- **The spec's VCPU-extended retype with a reset**, a done reset. -/
theorem fl4InvokeUntypedV_reset_ok (sl : CslotPtr) (base rb : Word) (t : ApiObjectType) (us : Nat)
    (slots : List CslotPtr) (dev : Bool) {σ σr : State Unit}
    (hr : ((.ok (), σr) : Except Unit Unit × State Unit) ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1)
    {y : Except Unit Unit × State Unit}
    (hy : y ∈ ((fl4InvokeUntypedV (Z := Unit) (.retype sl false base rb t us slots dev)).run σr).1) :
    y ∈ ((fl4InvokeUntypedV (Z := Unit) (.retype sl true base rb t us slots dev)).run σ).1 := by
  unfold fl4InvokeUntypedV at hy ⊢
  dsimp only at hy ⊢
  rw [ExceptT.run_bind] at hy ⊢
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨x, invoke_reset_ok fl4ObjBitsApi sl base rb t us slots dev hr hx, hxy⟩

/-- **The spec's VCPU-extended retype with a reset**, a preempted reset. -/
theorem fl4InvokeUntypedV_reset_err (sl : CslotPtr) (base rb : Word) (t : ApiObjectType) (us : Nat)
    (slots : List CslotPtr) (dev : Bool) {σ σr : State Unit}
    (hr : ((.error (), σr) : Except Unit Unit × State Unit) ∈ ((resetUntypedCap (Z := Unit) sl).run σ).1) :
    ((.error (), σr) : Except Unit Unit × State Unit) ∈
      ((fl4InvokeUntypedV (Z := Unit) (.retype sl true base rb t us slots dev)).run σ).1 := by
  unfold fl4InvokeUntypedV
  exact mem_bindE_err (invoke_reset_err fl4ObjBitsApi sl base rb t us slots dev hr)

end SpecV

/-- **`ZvVirtAgree` gives `VirtCodeAgree` at every arch state** (its first two conjuncts). -/
theorem ZvVirtAgree.code {A : Type} {arI : machine.Arch A} (h : ZvVirtAgree arI) (a : A) :
    VirtInitWalk.VirtCodeAgree arI a := by
  obtain ⟨i, hi, h2, -⟩ := h a
  exact ⟨i, hi, h2⟩

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type}

variable (arI : machine.Arch A) in
/-- **The decoded retype's post at `VmEptState`** (module docstring). -/
def VmUtPost (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (σ : Fl4Spec.State Unit)
    (inv : Fl4Spec.UntypedInvocation) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ((res.1 = .Ok () ∧ ∃ σ', (.ok (), σ') ∈ ((Fl4Spec.fl4InvokeUntypedV (Z := Unit) inv).run σ1).1 ∧
      ∃ (V' X' : Set U64) (XL' : U64 → Nat) (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
        (Lst' : U64 → List U64) (D' : Set U64),
        VmEptState (L := L) arI V' X' XL' AR Z' H' Cs' Ac' Lst' D' res.2.1 res.2.2 σ') ∨
     (res.1 = .Err .Preempted ∧ ∃ σ', (.error (), σ') ∈ ((Fl4Spec.fl4InvokeUntypedV (Z := Unit) inv).run σ1).1 ∧
      ∃ (V' X' : Set U64) (XL' : U64 → Nat), VmEptPre (L := L) arI V' X' XL' AR MR res.2.1 res.2.2 σ'))

variable {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **`VmUtPost` from `VmEptState.retypeRG`'s post through an unused cap's reset** (`VirtUtInvV.fl4InvokeUntypedV_reset_unused`;
the spec's restart is deterministic, so its state is the one the cap is read at). -/
theorem VmUtPost.ofUnused {MR : A → Fl4Spec.MachineState → Prop} {σ σ1 : Fl4Spec.State Unit}
    {sl : Fl4Spec.CslotPtr} {base rb : Fl4Spec.Word} {t : Fl4Spec.ApiObjectType} {us : Nat}
    {slots : List Fl4Spec.CslotPtr} {dev d : Bool} {pu : Fl4Spec.ObjRef} {sz : Nat}
    {res : core.result.Result Unit error.Exc × S × A}
    (hst1 : Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hg : Fl4Spec.getCap (Z := Unit) sl σ1 = ({(.untypedCap d pu sz 0, σ1)}, False))
    (h : ∃ σ1', Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1')}, False) ∧
      ∃ σ', (Fl4Spec.fl4InvokeUntypedV (Z := Unit) (.retype sl false base rb t us slots dev)).run σ1' =
          ({(.ok (), σ')}, False) ∧
        res.1 = .Ok () ∧ ∃ (V' X' : Set U64) (XL' : U64 → Nat) (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
          (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI V' X' XL' AR Z' H' Cs' Ac' Lst' D' res.2.1 res.2.2 σ') :
    VmUtPost (L := L) arI AR MR σ (.retype sl true base rb t us slots dev) res := by
  obtain ⟨σ1', hst', σ', hrun, hok, hJ⟩ := h
  have e : σ1' = σ1 := by
    have h2 := hst'.symm.trans hst1
    simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, true_and, and_true] at h2
    exact h2
  subst e
  exact ⟨σ1', hst', Or.inl ⟨hok, σ', mem_of_run
    ((VirtUtInvV.fl4InvokeUntypedV_reset_unused sl base rb t us slots dev σ1' hg).trans hrun), hJ⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The decoded retype with FL4's reset of a RAM cap at `VmEptState`** (module docstring, the ruling's item 1). -/
theorem VmEptState.retypeRst {s : S} {ar : A} {σ : Fl4Spec.State Unit} {MR : A → Fl4Spec.MachineState → Prop}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z]
    (hni : Entered σ) {ct : U64} (hct : sched.cur_thread st s = ok ct) {pp : U64} {rs : Nat} {idx : List Bool}
    (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {p sb fi : U64}
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi false))
    {nt us dest off win : U64} {t : Fl4Spec.ApiObjectType} {r : Nat} {fiv : U64} (hc0 : Z.c = 0#u64)
    (hctx : RetCtx (L := L) Z.th s σ (pp.bv, idx) sb fi false nt us dest off win t r true fiv)
    (hBO : BufObjHyp Z.B σ) (hAF : ArchFitHyp H σ) (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1) (hMP : MachPlat arI MR)
    (hPA : PPPlatA arI AR) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → Fl4Spec.scActive y = true →
      Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hVM : (∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx))) → ∀ s1,
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1))
    (hUZ : UtZero (L.mem s) Z.G σ) (hUN : UtNodesJ (L.mem s) Z.G (L.ksb s))
    (hMR : MR ar σ.machineState) (hVT : ValidMachineTime σ) (hVIM : ValidIrqMasks σ)
    (h14 : nt.val = 14 → (∀ a', VirtSanEq.CapAgree arI a') ∧ ZvVirtAgree arI ∧
      ∃ v, arI.virtualization ar = ok v ∧ v ≠ 0#u64) :
    (do
      let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
      untyped.retype st arI s2 ar (cslotAddr (pp.bv, idx)) true
        ⟨Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)⟩ nt us dest off win false) ⦃ res =>
      VmUtPost (L := L) arI AR MR σ (.retype (pp.bv, idx) true p.bv
        (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) t us.val (windowSlots dest r off.val win.val) false)
        res ⦄ := by
  have hc2 : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  have hctE : ct = L.curW s := by rw [hct] at hc2; exact eq_of_ok_eq hc2
  subst hctE
  have B := J.1.1
  obtain ⟨hP, ⟨-, -, hM, hC, hI⟩, -⟩ := B.xtop.rel
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hxG : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hcap, by simp⟩
  have hcv := capV_of_capAt hcap
  have U := B.utc _ p sb fi false hAs hcap rfl
  have hnc : ¬ ∃ y, σ.cdt y = some (pp.bv, idx) := by
    have e := hctx.resetEq; exact of_decide_eq_true e.symm
  have hfiv0 : fiv = 0#u64 := by rw [hctx.fidx]; rfl
  have h14' : ∀ a', nt.val = 14 → P0.ArchTotal arI ∧ VirtSanEq.CapAgree arI a' ∧
      VirtInitWalk.VirtCodeAgree arI a' ∧ (Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm) := fun a' e => by
    obtain ⟨hCA, hVA, v, hv, hv0⟩ := h14 e
    exact ⟨hA, hCA a', hVA.code a', hVA.x86 hv hv0⟩
  -- the restart (`VmEptState.restartK`)
  obtain ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst1, J1, he1, hSS1, hks1, hni1⟩ := J.restartK hni
  have hσ1k : ∀ o, o ≠ (L.curW s).bv → σ1.kheap o = σ.kheap o := fun o ho => by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; exact Function.update_of_ne ho _ _
  have hσ1c : σ1.kheap (L.curW s).bv = some (.tcb { x with tcbState := .restart }) := by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; simp
  have hσ1cdt : σ1.cdt = σ.cdt := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hcap1 : capAt (L.mem s1) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi false) :=
    (hSS1.capAt hAs.isSlot).trans hcap
  have hg1 : Fl4Spec.getCap (Z := Unit) (pp.bv, idx) σ1 =
      ({(.untypedCap false p.bv sb.val fi.val, σ1)}, False) := by
    obtain ⟨c, a, hc, hca, hg⟩ := J1.1.1.xtop.rel.2.1.1.slot_cap (sl := (pp.bv, idx)) (p := pp) rfl
      (by simpa [hidx] using hpp)
    rw [hcap1] at hc; have := eq_of_ok_eq hc; subst this
    rw [hg, hca.abs]; rfl
  by_cases hf0 : fi.val = 0
  · -- an unused cap: the reset does nothing (`retype_reset_unused`), the retype by `retypeRG`
    have hfi : fi = 0#u64 := UScalar.eq_of_val_eq (by rw [hf0]; rfl)
    subst hfi
    have hR := J.retypeRG (ct := L.curW s) hni (cur_thread_eq s) hpp hidx hcap hc0 hctx hfiv0 hBO hAF hRU (fun _ => hUZ)
      (fun _ => hUN) (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
      (fun e => ⟨(h14' ar e).1, (h14' ar e).2.1, (h14' ar e).2.2.1, (h14 e).2⟩)
    rw [hs1] at hR ⊢
    simp only [bind_ok] at hR ⊢
    rw [retype_reset_unused arI s1 ar _ _ nt us dest off win false hcap1]
    exact WP.spec_mono hR fun res h => VmUtPost.ofUnused hst1 hg1
      (let ⟨σ1', h1, σ', h2, h3, Z', H', Cs', Ac', Lst', D', h4⟩ := h; ⟨σ1', h1, σ', h2, h3, _, _, _, Z', H', Cs', Ac',
        Lst', D', h4⟩)
  -- a used cap: `reset_untyped` at the restart's state
  have hctx1 := hctx.restart hSS1 hσ1cdt
  have hBO1 := hBO.restart hk hσ1k hσ1c
  have hAF1 := hAF.restart hσ1k hσ1c
  have hnc1 : ¬ ∃ y, σ1.cdt y = some (pp.bv, idx) := by rw [hσ1cdt]; exact hnc
  have hKN1 : UtNodesAt (L.ksb s1) p sb := by rw [hks1]; exact hUN _ hxG p sb fi hcv
  have hnd' : ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx)) := nodesc_of_cdt hP hC hAs hnc
  have hRD := (dead_childless B.jcov B.ut hI hxG hcv hnd').2
  obtain ⟨hKR, hDT⟩ := hRU s1 hs1 p.val (p.val + 2 ^ sb.val) (fun q k hq hr =>
    (hRD q k hq (by unfold RegionD MeetsR at hr; rw [hq] at hr; simpa using hr)).1)
  have hres1 : σ1.schedulerAction ≠ .chooseNewThread := by rw [hni1.2]; simp
  have hR0 : PPR0 σ := B.ppr0_start arI hni hRd0 hnq
  have hR01 : PPR0 σ1 := by
    rw [he1]
    have h := hR0.of_ppk (PPK.updTcbSc (y := { x with tcbState := .restart }) hk rfl (hi := fun _ => Or.inr hcur.symm))
    unfold Notif.stsAct; split_ifs
    all_goals first | exact h | exact ⟨⟨h.1.1, fun u e => (by cases e), h.1.2.2⟩, h.2⟩
  have hms1 : σ1.machineState = σ.machineState := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hcT1 : σ1.curTime = σ.curTime := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have his1 : σ1.interruptStates = σ.interruptStates := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hMR1 : MR ar σ1.machineState := hms1 ▸ hMR
  have hVT1 : ValidMachineTime σ1 := by unfold ValidMachineTime; rw [hms1, hcT1]; exact hVT
  have hVI1 : ValidIrqMasks σ1 := by unfold ValidIrqMasks; rw [hms1, his1]; exact hVIM
  rw [hs1]; simp only [bind_ok]
  refine retype_reset_wp arI s1 ar _ _ nt us dest off win false
    (J1.reset_untyped hAK hA hnd hMP hPA hrcb hc0 hR01 hres1 hpp hidx hcap1 hnc1 hf0 hKR hDT hAF1
      J1.1.1.vsc.needR.1 J1.1.1.vsc.needR.2.1 J1.1.1.vsc.needR.2.2.1 J1.1.1.vsc.needR.2.2.2.1
      J1.1.1.vsc.needR.2.2.2.2 (hVM hnd' s1 hs1) Vs.needR_roots hMR1 hVT1 hVI1) ?_ ?_
  swap
  · -- preempted: `ResetPostQ.vmPre`
    intro e s2 a2 hpost
    have hp : ((.Err e, s2, a2) : core.result.Result Unit error.Exc × S × A).1 = .Err .Preempted := by
      rcases hpost with ⟨h, -⟩ | ⟨h, -⟩
      · simp at h
      · exact h
    obtain ⟨σ', hmem, hpre⟩ := ResetPostQ.vmPre hpost hp
    exact ⟨σ1, hst1, Or.inr ⟨hp, σ', fl4InvokeUntypedV_reset_err _ _ _ _ _ _ _ hmem, _, _, _, hpre⟩⟩
  -- done: the entry facts at the reset's state (`retEntry_of_reset`), then `VmEptState.retype`
  intro s2 a2 hpost
  rcases hpost with ⟨-, σ2, Ac2, Lst2, D2, hmem, B2, ⟨C2, E2⟩, hcap2, hkb2, -, -, hnc2, -, hz2, -, hSl2⟩ | ⟨h, -⟩
  swap
  · simp at h
  have hxout := U.ns hnc _ hxG
  have hppout : ¬ (p.val ≤ pp.val ∧ pp.val < p.val + 2 ^ sb.val) := by
    obtain ⟨q, j, hj, hq, he'⟩ := hAs.at
    have : pp = q := bv_inj hq
    subst this
    exact hj.obj_out hP U.nostr (by rw [← he']; exact hxout)
  obtain ⟨hni2, hpp2, hctx2, hBO2, hAF2, hRU2⟩ := retEntry_of_reset J1.1.1.xtop.rel.1 J1.1.1.xtop.rel.2.1.2.2.1
    J1.1.1.ut J1.1.1.xtop.rel.2.1.2.2.2.2 hni1 hpp hidx hcap1 U.pfit U.fiLe hctx1 hppout U.nostr (U.ns hnc) hnd'
    hBO1 (J1.1.1.sfree _ hxG p sb fi (capV_of_capAt hcap1)) hAF1 hg1 hf0 hmem hnc2 hSl2
  have hZ2 : UtFreeZ σ2 (p.val + (0#u64 : U64).val) (p.val + 2 ^ sb.val) := fun a h1 h2 => hz2 a (by
    have e0 : (0#u64 : U64).val = 0 := rfl
    omega) h2
  have hKN2 : UtNodesAt (L.ksb s2) p sb := by rw [hkb2]; exact hKN1
  have J2 : VmEptState (L := L) arI V (XOff X p sb) XL AR _ _ Cs Ac2 Lst2 D2 s2 a2 σ2 := ⟨⟨B2, C2⟩, E2⟩
  refine WP.spec_mono (J2.retype hni2 hpp2 hidx hcap2 hc0 hctx2 hfiv0 hBO2 hAF2 hRU2 (fun _ => hZ2) (fun _ => hKN2)
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (h14' a2)) fun res h => ?_
  obtain ⟨σ', hrun, hok, Z3, H3, Cs3, Ac3, Lst3, D3, J3⟩ := h
  exact ⟨σ1, hst1, Or.inl ⟨hok, σ', fl4InvokeUntypedV_reset_ok _ _ _ _ _ _ _ hmem (mem_of_run hrun), _, _, _, Z3,
    H3, Cs3, Ac3, Lst3, D3, J3⟩⟩

set_option maxHeartbeats 4000000 in
/-- **FL4's `reset_untyped` of a used device cap at `VmEptState`** (module docstring, the ruling's item 2). -/
theorem VmEptState.reset_untypedD {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) [VxE Z]
    (hrcb : Fl4Spec.resetChunkBits = 16) (hres : σ.schedulerAction ≠ .chooseNewThread)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    {p sb fi : U64} (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi true))
    (hnc : ¬ ∃ y, σ.cdt y = some (pp.bv, idx)) (hfi0 : fi.val ≠ 0)
    (hDA : DevApart (L := L) Z.th H Z.G Cs s) (hDF : DevFreeT (L.mem s) Z.G σ) (hGP : DevGpm (L.mem s) Z.G σ)
    (hKR : KeptRefsP3 (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) s)
    (hDT : DbgTimerKept (L := L) H (P1.RegionD H p.val (p.val + 2 ^ sb.val)) Cs s)
    (hAF : ArchFitHyp H σ)
    {XP X4 X3 X2 X1 : Set U64} (hXP : XP ⊆ Z.P) (hX4 : X4 ⊆ Z.L4) (hX3 : X3 ⊆ Z.L3) (hX2 : X2 ⊆ Z.L2)
    (hX1 : X1 ⊆ Z.L1) (hM : Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s) (L.ksb s) XP X4 X3 X2 X1)
    (hXc : ∀ y, IsSlot Z.th y → ∀ k q, Vs.VNeed (capV (L.mem s) y) k q → q ∈ Vs.lvlSet XP X4 X3 X2 X1 k) :
    untyped.reset_untyped st arI s a (cslotAddr (pp.bv, idx)) ⦃ res =>
      ResetJPostDQ (L := L) arI AR (fun s' _ σ' =>
          VcpuCore (L := L) V ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
            (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) s' σ' ∧
          EptCore (L := L) (XOff X p sb) XL
            ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s)).th s' σ')
        ((Z.keep (KOff (RgOf p sb)) (KBOf p sb)).dropV p.val (p.val + 2 ^ sb.val) (L.mem s))
        (H.drop (P1.RegionD H p.val (p.val + 2 ^ sb.val))) Cs (L.ksb s) σ (L.mem s) pp idx p sb res ⦄ := by
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hxm : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten :=
    (J.1.1.xtop.rel.2.1.2.2.1.members _).2 ⟨hAs.isSlot, _, hcap, by simp⟩
  have hsb : sb.val < 64 := capAt_untyped_inv hcap
  obtain ⟨hpal, -⟩ := hDA _ hxm p sb fi (capV_of_capAt hcap)
  have hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := fit_of_al (show p.val < 2 ^ 64 from p.bv.isLt) hsb hpal
  obtain ⟨hSD, hcdt, horig, hrepr, hcdom, hdtime, hist, hinode, harch, hdl, hdsi, hum, -⟩ :=
    delSt_facts p sb hsb hfit σ
  have JD := J.dropD hres hAs hcap hnc hDA hDF hGP hKR hDT hAF hSD hcdt horig hrepr hcdom hdtime hist hinode harch
    hdl hdsi hum hXP hX4 hX3 hX2 hX1 hM hXc
  exact J.1.1.reset_untypedDQ hrcb hres hpp hidx hcap hnc hfi0 hDA hDF hGP hKR hDT hAF hXP hX4 hX3 hX2 hX1 hM hXc
    fun _ _ B B2 hkc hwf hc hc2 hks hcpu hfr hv _ => VmQ.setFi B B2 hkc hwf hc hc2 hks hcpu hfr hv ⟨JD.1.2, JD.2⟩

set_option maxHeartbeats 4000000 in
/-- **The decoded retype with FL4's reset of a device cap at `VmEptState`** (module docstring, the ruling's
item 2). -/
theorem VmEptState.retypeRstD {s : S} {ar : A} {σ : Fl4Spec.State Unit} {MR : A → Fl4Spec.MachineState → Prop}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z]
    (hni : Entered σ) {ct : U64} (hct : sched.cur_thread st s = ok ct) {pp : U64} {rs : Nat} {idx : List Bool}
    (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {p sb fi : U64}
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi true))
    {nt us dest off win : U64} {t : Fl4Spec.ApiObjectType} {r : Nat} {fiv : U64} (hc0 : Z.c = 0#u64)
    (hctx : RetCtx (L := L) Z.th s σ (pp.bv, idx) sb fi true nt us dest off win t r true fiv)
    (hBO : BufObjHyp Z.B σ) (hAF : ArchFitHyp H σ) (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hDA : DevApart (L := L) Z.th H Z.G Cs s) (hDF : DevFreeT (L.mem s) Z.G σ) (hGP : DevGpm (L.mem s) Z.G σ)
    (hA : P0.ArchTotal arI) (hrcb : Fl4Spec.resetChunkBits = 16)
    (hVM : (∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx))) → ∀ s1,
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1))
    (h14 : nt.val = 14 → (∀ a', VirtSanEq.CapAgree arI a') ∧ ZvVirtAgree arI ∧
      ∃ v, arI.virtualization ar = ok v ∧ v ≠ 0#u64) :
    (do
      let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
      untyped.retype st arI s2 ar (cslotAddr (pp.bv, idx)) true
        ⟨Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)⟩ nt us dest off win true) ⦃ res =>
      VmUtPost (L := L) arI AR MR σ (.retype (pp.bv, idx) true p.bv
        (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) t us.val (windowSlots dest r off.val win.val) true)
        res ⦄ := by
  have hc2 : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  have hctE : ct = L.curW s := by rw [hct] at hc2; exact eq_of_ok_eq hc2
  subst hctE
  have B := J.1.1
  obtain ⟨hP, ⟨-, -, hM, hC, hI⟩, -⟩ := B.xtop.rel
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hxG : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hcap, by simp⟩
  have hcv := capV_of_capAt hcap
  have hsb : sb.val < 64 := capAt_untyped_inv hcap
  obtain ⟨hpal, -, -, -, -, hrf, -, -, -⟩ := hDA _ hxG p sb fi hcv
  have hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64 := fit_of_al (show p.val < 2 ^ 64 from p.bv.isLt) hsb hpal
  have hfib : fi.val ≤ 2 ^ sb.val := B.ut.fib _ hxG p sb fi true hcv
  have hN : NoStraddle Z.th p.val (p.val + 2 ^ sb.val) := fun q k hq =>
    (hrf q k hq).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
  have hns : ∀ y ∈ Z.G.chains.flatten, y.val < p.val ∨ p.val + 2 ^ sb.val ≤ y.val := by
    intro y hy
    obtain ⟨q, kq, hq, h1, h2, -⟩ := slot_in_object hP ((hM.members y).1 hy).1
    rcases hrf q kq hq with e | e <;> omega
  have hnc : ¬ ∃ y, σ.cdt y = some (pp.bv, idx) := by
    have e := hctx.resetEq; exact of_decide_eq_true e.symm
  have hfiv0 : fiv = 0#u64 := by rw [hctx.fidx]; rfl
  have h14' : ∀ a', nt.val = 14 → P0.ArchTotal arI ∧ VirtSanEq.CapAgree arI a' ∧
      VirtInitWalk.VirtCodeAgree arI a' ∧ (Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm) := fun a' e => by
    obtain ⟨hCA, hVA, v, hv, hv0⟩ := h14 e
    exact ⟨hA, hCA a', hVA.code a', hVA.x86 hv hv0⟩
  -- the restart (`VmEptState.restartK`)
  obtain ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst1, J1, he1, hSS1, hks1, hni1⟩ := J.restartK hni
  have hσ1k : ∀ o, o ≠ (L.curW s).bv → σ1.kheap o = σ.kheap o := fun o ho => by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; exact Function.update_of_ne ho _ _
  have hσ1c : σ1.kheap (L.curW s).bv = some (.tcb { x with tcbState := .restart }) := by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; simp
  have hσ1cdt : σ1.cdt = σ.cdt := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hid1 : σ1.idleThread = σ.idleThread := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hcap1 : capAt (L.mem s1) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi true) :=
    (hSS1.capAt hAs.isSlot).trans hcap
  have hg1 : Fl4Spec.getCap (Z := Unit) (pp.bv, idx) σ1 =
      ({(.untypedCap true p.bv sb.val fi.val, σ1)}, False) := by
    obtain ⟨c, a, hc, hca, hg⟩ := J1.1.1.xtop.rel.2.1.1.slot_cap (sl := (pp.bv, idx)) (p := pp) rfl
      (by simpa [hidx] using hpp)
    rw [hcap1] at hc; have := eq_of_ok_eq hc; subst this
    rw [hg, hca.abs]; rfl
  by_cases hf0 : fi.val = 0
  · -- an unused cap: the reset does nothing (`retype_reset_unused`), the retype by `retypeRG`
    have hfi : fi = 0#u64 := UScalar.eq_of_val_eq (by rw [hf0]; rfl)
    subst hfi
    have hR := J.retypeRG (ct := L.curW s) hni (cur_thread_eq s) hpp hidx hcap hc0 hctx hfiv0 hBO hAF hRU
      (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (fun _ => hDA) (fun _ => hDF)
      (fun e => ⟨(h14' ar e).1, (h14' ar e).2.1, (h14' ar e).2.2.1, (h14 e).2⟩)
    rw [hs1] at hR ⊢
    simp only [bind_ok] at hR ⊢
    rw [retype_reset_unused arI s1 ar _ _ nt us dest off win true hcap1]
    exact WP.spec_mono hR fun res h => VmUtPost.ofUnused hst1 hg1
      (let ⟨σ1', h1, σ', h2, h3, Z', H', Cs', Ac', Lst', D', h4⟩ := h; ⟨σ1', h1, σ', h2, h3, _, _, _, Z', H', Cs', Ac',
        Lst', D', h4⟩)
  -- a used cap: the device facts after the restart, then `reset_untypedD`
  have hctx1 := hctx.restart hSS1 hσ1cdt
  have hBO1 := hBO.restart hk hσ1k hσ1c
  have hAF1 := hAF.restart hσ1k hσ1c
  have hcvK : ∀ y ∈ Z.G.chains.flatten, capV (L.mem s1) y = capV (L.mem s) y := fun y hy =>
    capV_of_capAt ((hSS1.capAt ((hM.members y).1 hy).1).trans (capAt_capV _ _))
  have hidK : IdleKeep (L := L) s s1 :=
    B.idleW_keep J1.1.1.xtop.fin.1.1.1 hid1 (by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl)
  have hDA1 := hDA.restart hcvK hks1 hidK
  have hDF1 := hDF.restart hcvK hk hσ1k hσ1c
  have hσ1a : σ1.archState = σ.archState := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hGP1 : DevGpm (L.mem s1) Z.G σ1 := by
    intro y hy p0 sb0 fi0 hc
    rw [hσ1a]
    rw [hcvK y hy] at hc
    exact hGP y hy p0 sb0 fi0 hc
  have hnc1 : ¬ ∃ y, σ1.cdt y = some (pp.bv, idx) := by rw [hσ1cdt]; exact hnc
  have hnd' : ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx)) := nodesc_of_cdt hP hC hAs hnc
  obtain ⟨hKR, hDT⟩ := hRU s1 hs1 p.val (p.val + 2 ^ sb.val) (devRegion_dead B.jcov B.ut hI hDA hxG hcv hnd')
  have hres1 : σ1.schedulerAction ≠ .chooseNewThread := by rw [hni1.2]; simp
  rw [hs1]; simp only [bind_ok]
  refine retype_reset_wp arI s1 ar _ _ nt us dest off win true
    (J1.reset_untypedD hrcb hres1 hpp hidx hcap1 hnc1 hf0 hDA1 hDF1 hGP1 hKR hDT hAF1
      J1.1.1.vsc.needR.1 J1.1.1.vsc.needR.2.1 J1.1.1.vsc.needR.2.2.1 J1.1.1.vsc.needR.2.2.2.1
      J1.1.1.vsc.needR.2.2.2.2 (hVM hnd' s1 hs1) Vs.needR_roots) ?_ ?_
  swap
  · intro e s2 a2 hpost
    exact absurd hpost.1 (by simp)
  intro s2 a2 hpost
  obtain ⟨-, σ2, Ac2, Lst2, D2, hmem, B2, ⟨C2, E2⟩, hcap2, -, hnc2, hDA2, hDF2, -, hSl2⟩ := hpost
  obtain ⟨hni2, hpp2, hctx2, hBO2, hAF2, hRU2⟩ := retEntry_of_reset J1.1.1.xtop.rel.1 J1.1.1.xtop.rel.2.1.2.2.1
    J1.1.1.ut J1.1.1.xtop.rel.2.1.2.2.2.2 hni1 hpp hidx hcap1 hfit hfib hctx1
    (by
      have h0 : 0 < objSize (ObjKind.cnode rs) := by simp only [objSize]; positivity
      rcases hrf pp _ hpp with h | h <;> omega) hN hns hnd' hBO1
    (hDF1 _ hxG p sb fi true (capV_of_capAt hcap1) ⟨rfl, trivial⟩) hAF1 hg1 hf0 hmem hnc2 hSl2
  have J2 : VmEptState (L := L) arI V (XOff X p sb) XL AR _ _ Cs Ac2 Lst2 D2 s2 a2 σ2 := ⟨⟨B2, C2⟩, E2⟩
  refine WP.spec_mono (J2.retype hni2 hpp2 hidx hcap2 hc0 hctx2 hfiv0 hBO2 hAF2 hRU2 (fun h => absurd h (by simp))
    (fun h => absurd h (by simp)) (fun _ => hDA2) (fun _ => hDF2) (h14' a2)) fun res h => ?_
  obtain ⟨σ', hrun, hok, Z3, H3, Cs3, Ac3, Lst3, D3, J3⟩ := h
  exact ⟨σ1, hst1, Or.inl ⟨hok, σ', fl4InvokeUntypedV_reset_ok _ _ _ _ _ _ _ hmem (mem_of_run hrun), _, _, _, Z3,
    H3, Cs3, Ac3, Lst3, D3, J3⟩⟩

end

end

end Fl4Proofs.P3
