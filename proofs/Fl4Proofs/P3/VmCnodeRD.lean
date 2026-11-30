/-
P3 (line mmuAD, gen 42b62, the Architect's ruling 07:30Z): **CNode Revoke and Delete at the record, against
`invokeCnodeVF`** — FL4's `cnode::decode` at `CNodeRevoke` / `CNodeDelete` (cnode.rs: `cdt::revoke`, the loop over
`cdt::delete(child, true)` with a preemption point after each delete; `cdt::delete(slot, true)`) from a `VmEptState`,
against l4v's `decode_cnode_invocation`, the restart and Ext/VirtKernelF's `invokeCnodeVF` (`capRevokeVF` /
`capDeleteVF`), and the same through FL4's dispatcher (`syscall::decode_invocation`'s CNode arm) against the extended
decoder `fl4DecodeInvocationV`.

The native proof is reused, not copied: P3/CnodeRevoke's `revoke_loop_refinesWG` / `cnode_revoke_refinesWG` /
`cnode_delete_refinesWG` (gen 42b62: the native loop over a spec deletion `Dl` and an `invoke_cnode` `Inv`) at
`Dl := capDeleteVF` (`capRevokeG capDeleteVF` is `capRevokeVF`, P3/DelVF's `capRevokeG_vf`) and `Inv := invokeCnodeVF`.
The loop runs, as the native one at `EJLM`, at `DelE ∧ WMR MR WVE` (**`EVE`**) and after a preemption at `DelE ∧ WpVE`
(**`EpVE`**), the ruled `WMR MR WVE` / `WpVE` shape of P3/VmDelCap:

* **`delHypWVE`**: the children's deletes, `DelHypWG capDeleteVF psiD` at `EVE` / `EpVE` — P3/DelFull's
  `delHyp_fullWRZG` at `finaliseCapVF` on P3/VmDelCap's bundle `delHypsVE` (the one `VmEptState.capDelete` runs).
* **`rppHypVE`**: the preemption points, `RPPHypW` at `EVE` / `EpVE` — P3/DelFull's `rppHyp_fullW` on P3/VmDelCap's
  `ppHypVE`.
* **`VmEptState.restartEVE`**: the caller's restart (`set_thread_state(ct, Restart)` against `setThreadState
  curThread Restart`) gives `EVE` — P3/RetVmDec's `VmEptState.restartK` (the record), `NoSwitch` from the restarted
  state's `Entered`, `SpecGlob.sts`, `PPR0.of_ppk` / `PPK.restart`, `mrv_keepC`, `delE_restart`.
* **`VmEptState.cnodeRevoke`** / **`VmEptState.cnodeDelete`**: `cnode::decode` at the two labels against
  `PInvPostWG invokeCnodeVF` with `EVE` / `EpVE` after (`DelE` from the base's `DelBound`; an empty slot's delete by
  P3/EptSetRoot's `capDeleteVF_null`).
* **`CnInvPostVE`** / **`VmEptState.cnodeDecodeRD`**: the dispatcher at labels 25 / 26 on an invoked `CNode` cap: an
  error with FL4's state unchanged and the extended decoder's single related error (`ErrRel`; the first phase's
  `InvalidCapability 0` included), or the extended decoder's `.base (.invokeCNode inv)`, the restart, and an outcome of
  `invokeCnodeVF inv` of FL4's kind (Ok / preempted) with the CSpace relations and `WMR MR WVE` (Ok) / `WpVE`
  (preempted) at the record (**`PInvPostWG.toVE`**).

Premises: those of `VmEptState.capDelete` — `ArchRefines` [P], `P0.StoreTotal` / `P0.ArchTotal` / `MRKeepD` [P],
`ARKeep` [P], `ZvVirtAgree` [P], the platform's `ticks_to_us` [P], `numDomains = 1`, `MachPlatC` [P], `MRKeepD arI MR`
[P], `PPPlatA` [P], `ARMask` [P]; with the record's start facts `Entered`, `SpecGlob`, `PPR0` and `MRV` [J] as
there. No named premise added. No route through `JAtZV3`. New file (root import after P3/VmDelCap).
-/
import Fl4Proofs.P3.VmDelCap
import Fl4Proofs.P3.RetVmDec
import Fl4Proofs.P3.XTopJointWJLRestart
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **The revoke loop's invariant at the record** (module docstring): `DelE` and `WMR MR WVE`. -/
abbrev EVE (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (kb : U64) (K : Nat) (s : S) (a : A) (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  DelE (L := L) Z.th K s σ ∧ WMR MR (WVE (L := L) arI AR Z H Cs kb) s a σ G

/-- **After a preemption** (module docstring): `DelE` and `WpVE`. -/
abbrev EpVE (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (kb : U64) (K : Nat) (s : S) (a : A) (σ : Fl4Spec.State Unit) (G : MdbGhost) : Prop :=
  DelE (L := L) Z.th K s σ ∧ WpVE (L := L) arI AR MR Z H Cs kb s a σ G

/-- **The children's deletes at the record** (module docstring). -/
theorem delHypWVE [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) (Z : XSets) [VxE Z] (H : P1.Heap) (Cs : Set U64) (kb : U64) (hP : Placed Z.th)
    (K : Nat) (hKc : ∀ p r, Z.th p = some (.cnode r) → 2 ^ r ≤ K) (hK6 : 6 ≤ K) :
    DelHypWG (L := L) arI Fl4Spec.capDeleteVF psiD Z.th (EVE (L := L) arI AR MR Z H Cs kb K)
      (EpVE (L := L) arI AR MR Z H Cs kb K) :=
  delHyp_fullWRZG arI Fl4Spec.finaliseCapVF _ _ _ _ _ Z.th hP (finalHyp_full Z.th hP)
    (delHypsVE arI hA hD hK hVA hticks hnd hM hKD hPA hAM Z H Cs kb) K hKc hK6

/-- **The preemption points at the record** (module docstring). -/
theorem rppHypVE (hK : ARKeep arI AR) (hT : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) (Z : XSets) [VxE Z] (H : P1.Heap) (Cs : Set U64) (kb : U64)
    (K : Nat) :
    RPPHypW (L := L) arI Z.th (EVE (L := L) arI AR MR Z H Cs kb K) (EpVE (L := L) arI AR MR Z H Cs kb K) :=
  rppHyp_fullW arI _ _ Z.th K (ppHypVE arI hK hT hnd hM hPA Z H Cs kb)

set_option maxHeartbeats 4000000 in
/-- **The caller's restart gives `EVE`** (module docstring). -/
theorem VmEptState.restartEVE (hM : MachPlatC arI MR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hp0 : PPR0 σ) (hmv : MRV MR a σ) {K : Nat} (hDE : DelE (L := L) Z.th K s σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) :
    ∀ s1 σ1, sched.set_thread_state st s ct sched.TS_RESTART = ok s1 → SlotsSame Z.th (L.mem s) (L.mem s1) →
      Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) →
      EVE (L := L) arI AR MR Z H Cs (L.ksb s) K s1 a σ1 Z.G := by
  intro s1 σ1 hs1 hS hst
  obtain rfl : ct = L.curW s := (eq_of_ok_eq ((cur_thread_eq (L := L) s).symm.trans hct)).symm
  obtain ⟨s2, σ2, Lst1, x, hcur, hk, hs2, hst2, J1, he2, -, hks, hni1⟩ := J.restartK hni
  obtain rfl : s2 = s1 := eq_of_ok_eq (hs2.symm.trans hs1)
  obtain rfl : σ2 = σ1 := by
    have h := hst2.symm.trans hst
    simp only [Prod.mk.injEq, Set.singleton_eq_singleton_iff, true_and, and_true] at h
    exact h
  refine ⟨delE_restart hDE hS (ksub_of_eq (setThreadState_nks _ _) hst),
    ⟨V, X, XL, Z.vs, Ac, Lst1, D, ⟨J1, fun u e => ?_, SpecGlob.sts (mem_of_single hst) hsg, ?_⟩, hks⟩,
    mrv_keepC hM hmv (MachT.mtk_setThreadState' _ _ σ ((), σ2) (mem_of_single hst))⟩
  · rw [hni1.2] at e; cases e
  · rw [he2]; exact hp0.of_ppk (PPK.restart hk .restart (Or.inl hcur.symm))

/-! ## CNode Revoke and Delete at the record -/

set_option maxHeartbeats 4000000 in
/-- **CNode Revoke at `VmEptState` against `invokeCnodeVF`** (module docstring). -/
theorem VmEptState.cnodeRevoke [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hp0 : PPR0 σ) (hmv : MRV MR a σ)
    (slbl : Fl4Spec.Data) (hlbl : Fl4Spec.genInvocationType slbl = .cnodeRevoke)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (cap : capability.Cap) (ac : Fl4Spec.Cap) (hca : CapRel cap ac) (hcv : CapValid Z.th cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List Fl4Spec.Cap) :
    ∃ K, cnode.decode st arI s a fl4_abi.label.CNodeRevoke length cap buf extra ⦃ res =>
      PInvPostWG (L := L) Fl4Spec.invokeCnodeVF Z.th σ Z.G
        (Fl4Spec.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps)
        (EVE (L := L) arI AR MR Z H Cs (L.ksb s) K) (EpVE (L := L) arI AR MR Z H Cs (L.ksb s) K) s a res ⦄ := by
  have B := J.1.1
  have hX := B.xtop
  obtain ⟨hcur, -⟩ := B.curEq hct
  obtain ⟨K, hKc, hK6, hDE⟩ := B.bound.delE B.del hX.rel.2.2.1.kt B.finM
  obtain ⟨hR, hV, hMl, hCd, hI⟩ := hX.rel.2.1
  have hfew : psiD (L.mem s) Z.G < 2 ^ 64 - 1 := by
    have := hDE.2.1 Z.G hMl
    omega
  exact ⟨K, cnode_revoke_refinesWG arI Fl4Spec.capDeleteVF Fl4Spec.invokeCnodeVF (fun _ => rfl) Z.th s a σ Z.G hR hV
    hX.rel.1 hMl hCd slbl hlbl length buf ct hct args hlen hargs cap ac hca hcv extra excaps hI B.kern.act hcur
    (hX.curTcb hcur).1 _ _ psiD psiD_slotsSame
    (delHypWVE arI hA hD hK hVA hticks hnd hM hKD hPA hAM Z H Cs (L.ksb s) hX.rel.1 K hKc hK6)
    (rppHypVE arI hK hD.2.1 hnd hM hPA Z H Cs (L.ksb s) K) (J.restartEVE arI hM hni hsg hp0 hmv hDE hct)
    (fun _ _ _ G1 hCR hE1 => ⟨hE1.1.2.2.1, hE1.1.2.2.2 G1 hCR.2.2.1⟩)
    (fun _ _ _ G1 hCR hE1 => ⟨hE1.1.2.2.1, hE1.1.2.2.2 G1 hCR.2.2.1⟩) hfew⟩

set_option maxHeartbeats 4000000 in
/-- **CNode Delete at `VmEptState` against `invokeCnodeVF`**, for any cap (module docstring). -/
theorem VmEptState.cnodeDelete [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hp0 : PPR0 σ) (hmv : MRV MR a σ)
    (slbl : Fl4Spec.Data) (hlbl : Fl4Spec.genInvocationType slbl = .cnodeDelete)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (cap : capability.Cap) (ac : Fl4Spec.Cap) (hca : CapRel cap ac) (hcv : CapValid Z.th cap)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List Fl4Spec.Cap) :
    ∃ K, cnode.decode st arI s a fl4_abi.label.CNodeDelete length cap buf extra ⦃ res =>
      PInvPostWG (L := L) Fl4Spec.invokeCnodeVF Z.th σ Z.G
        (Fl4Spec.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps)
        (EVE (L := L) arI AR MR Z H Cs (L.ksb s) K) (EpVE (L := L) arI AR MR Z H Cs (L.ksb s) K) s a res ⦄ := by
  have B := J.1.1
  have hX := B.xtop
  obtain ⟨hcur, -⟩ := B.curEq hct
  obtain ⟨K, hKc, hK6, hDE⟩ := B.bound.delE B.del hX.rel.2.2.1.kt B.finM
  obtain ⟨hR, hV, hMl, hCd, hI⟩ := hX.rel.2.1
  exact ⟨K, cnode_delete_refinesWG arI Fl4Spec.capDeleteVF Fl4Spec.invokeCnodeVF (fun _ => rfl)
    (fun _ _ hg => capDeleteVF_null hg) Z.th s a σ Z.G hR hV hX.rel.1 hMl hCd slbl hlbl length buf ct hct args hlen
    hargs cap ac hca hcv extra excaps hI B.kern.act hcur (hX.curTcb hcur).1 _ _ psiD
    (delHypWVE arI hA hD hK hVA hticks hnd hM hKD hPA hAM Z H Cs (L.ksb s) hX.rel.1 K hKc hK6)
    (J.restartEVE arI hM hni hsg hp0 hmv hDE hct)
    (fun _ _ _ G1 hCR hE1 => ⟨hE1.1.2.2.1, hE1.1.2.2.2 G1 hCR.2.2.1⟩)
    (fun _ _ _ G1 hCR hE1 => ⟨hE1.1.2.2.1, hE1.1.2.2.2 G1 hCR.2.2.1⟩)⟩

/-! ## Through FL4's dispatcher -/

/-- **The post of CNode Revoke / Delete at FL4's dispatcher at the record** (module docstring). -/
def CnInvPostVE (AR : A → Fl4Spec.Cr3 → Prop) (MR : A → Fl4Spec.MachineState → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (kb : U64) (σ : Fl4Spec.State Unit) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV) (s : S)
    (a : A) (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e e', res = (.Err e, s, a) ∧ ErrRel e e' ∧ m.run σ = ({(.error e', σ)}, False)) ∨
  (∃ (inv : Fl4Spec.CnodeInvocation) (σ1 : Fl4Spec.State Unit), DecOut m σ (.base (.invokeCNode inv)) ∧
    Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧ ∃ σ' G',
      ((res.1 = .Ok () ∧ (.ok (), σ') ∈ ((Fl4Spec.invokeCnodeVF (Z := Unit) inv).run σ1).1) ∨
        (res.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((Fl4Spec.invokeCnodeVF (Z := Unit) inv).run σ1).1)) ∧
      CRel Z.th (L.mem res.2.1) σ' G' ∧
      WPost (WMR MR (WVE (L := L) arI AR Z H Cs kb)) (WpVE (L := L) arI AR MR Z H Cs kb) res.1 res.2.1 res.2.2 σ' G')

/-- **`PInvPostWG invokeCnodeVF` at `EVE` / `EpVE` gives `CnInvPostVE`** of the lifted decode (module docstring). -/
theorem PInvPostWG.toVE {Z : XSets} {H : P1.Heap} {Cs : Set U64} {kb : U64} {K : Nat} {σ : Fl4Spec.State Unit}
    {G : MdbGhost} {m : Fl4Spec.SEMonad Unit Fl4Spec.CnodeInvocation} {s : S} {a : A}
    {res : core.result.Result Unit error.Exc × S × A}
    (h : PInvPostWG (L := L) Fl4Spec.invokeCnodeVF Z.th σ G m (EVE (L := L) arI AR MR Z H Cs kb K)
      (EpVE (L := L) arI AR MR Z H Cs kb K) s a res) :
    CnInvPostVE (L := L) arI AR MR Z H Cs kb σ
      (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4InvocationV.base (Fl4Spec.NonDetE.liftME Fl4Spec.Fl4Invocation.invokeCNode m))
      s a res := by
  obtain ⟨r, s', a'⟩ := res
  rcases h with ⟨e, rfl, rfl, rfl, e', h1, h2⟩ | ⟨inv, hrun, σ1, hst, σ', G', hcase, hCR', -, -, hE'⟩
  · exact Or.inl ⟨e, e', rfl, Or.inl h2, run_liftME_err (run_liftME_err h1)⟩
  · exact Or.inr ⟨inv, σ1, DecOut.of_eq (run_liftME_ok (run_liftME_ok hrun)), hst, σ', G', hcase, hCR',
      hE'.mono (fun h => h.2) (fun h => h.2)⟩

set_option maxHeartbeats 4000000 in
/-- **CNode Revoke / Delete through FL4's dispatcher at `VmEptState`** (module docstring): labels 25 / 26 on an
invoked `CNode` cap of a slot of the typed heap. -/
theorem VmEptState.cnodeDecodeRD [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (hD : P0.StoreTotal st ∧ P0.ArchTotal arI ∧ MRKeepD arI AR) (hK : ARKeep arI AR) (hVA : ZvVirtAgree arI)
    (hticks : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv ∧
      ∀ (a : A) (v : U64), arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlatC arI MR) (hKD : MRKeepD arI MR) (hPA : PPPlatA arI AR)
    (hAM : ARMask arI AR) {V X : Set U64} {XL : U64 → Nat} {Z : XSets} [VxE Z] {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) (hsg : SpecGlob σ)
    (hp0 : PPR0 σ) (hmv : MRV MR a σ)
    (lbl : U64) (hrd : 25 ≤ lbl.val ∧ lbl.val ≤ 26) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = cnodeLabelOf lbl)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (sl : Fl4Spec.CslotPtr) (hAs : AbsSlot Z.th sl) (p r gs g : U64)
    (hsc : capV (L.mem s) (cslotAddr sl) = .CNode p r gs g)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (excaps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr))
    (blk call don fp : Bool) (ci : Fl4Spec.CapRef) (buffer : Option Fl4Spec.ObjRef) :
    syscall.decode_invocation st arI s a lbl length (cslotAddr sl) (.CNode p r gs g) blk call don fp buf extra
      ⦃ res => CnInvPostVE (L := L) arI AR MR Z H Cs (L.ksb s) σ
        (Fl4Spec.fl4DecodeInvocationV fp slbl (args.map UScalar.bv) ci sl (absCap (.CNode p r gs g)) excaps buffer)
        s a res ⦄ := by
  obtain ⟨hwf, hcv⟩ := slot_cap_wf J.1.1.xtop hAs hsc
  rcases (show lbl.val = 25 ∨ lbl.val = 26 by omega) with h | h
  · have e : lbl = fl4_abi.label.CNodeRevoke := UScalar.eq_of_val_eq (by rw [h, lbl_revoke_val])
    subst e
    unfold syscall.decode_invocation
    rw [hct]; simp only [bind_ok]
    cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨K, hK'⟩ := J.cnodeRevoke arI hA hD hK hVA hticks hnd hM hKD hPA hAM hni hsg hp0 hmv slbl
        (by rw [hlbl]; simp [cnodeLabelOf]) length buf ct hct args hlen hargs _ _ ⟨hwf, rfl⟩ hcv extra
        (excaps.map Prod.fst)
      exact WP.spec_mono hK' fun _ h => h.toVE arI
    · simp only [↓reduceIte]
      rw [WP.spec_ok]
      exact Or.inl ⟨_, _, rfl, Or.inr ⟨0#u64, rfl, rfl⟩, run_liftME_err rfl⟩
  · have e : lbl = fl4_abi.label.CNodeDelete := UScalar.eq_of_val_eq (by rw [h, lbl_delete_val])
    subst e
    unfold syscall.decode_invocation
    rw [hct]; simp only [bind_ok]
    cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨K, hK'⟩ := J.cnodeDelete arI hA hD hK hVA hticks hnd hM hKD hPA hAM hni hsg hp0 hmv slbl
        (by rw [hlbl]; simp [cnodeLabelOf]) length buf ct hct args hlen hargs _ _ ⟨hwf, rfl⟩ hcv extra
        (excaps.map Prod.fst)
      exact WP.spec_mono hK' fun _ h => h.toVE arI
    · simp only [↓reduceIte]
      rw [WP.spec_ok]
      exact Or.inl ⟨_, _, rfl, Or.inr ⟨0#u64, rfl, rfl⟩, run_liftME_err rfl⟩

end

end

end Fl4Proofs.P3
