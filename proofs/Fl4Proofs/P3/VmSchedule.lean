/-
P3 (line mmuAD, gen 42b76, the Architect's ruling 20:50Z item 2): **`sched.awaken` and `schedule` at `VmEptState`
against the extended spec's TCB timers (`fl4AwakenVF`)**.

The native scheduler chain is stated over a fire relation `F` (in place, gen 42b76: ScAwaken `awaken_refinesW`,
ScScheduleTop `schedule_refinesWP` / `schedule_refinesW`, ScNextDomC `awaken_refinesW0` / `schedule_refinesWP0`,
ScNextDomCFR `awaken_refinesW0R`, G7eChain `schedule_refinesWP0FRA`, JAtZBSchedR **`JAtZB.jat_scheduleFRG`**, whose
`F := Fires` instance is `jat_scheduleFR`), so the TCB timers enter as `VmEptState.fireVF` (P3/VmPreempt).

* **`VmEptState.awakenVF`**: FL4's `sched.awaken` from `VmEptState ∧ VmOrc`: the timers are an outcome of
  `fl4AwakenVF on rc`, then the spec's `awaken`, with `VmOrc` kept across the release-queue loop (P2/FootN6
  `awaken_loop.kwN`, a `FootN ∅ True` step, and `FootN.vmOrc`; the spec heap is kept, `Calm`) and the timers'
  outcome `VmFireP`.
* **`VmEptState.scheduleVF`**: FL4's `schedule` from `VmEptState ∧ VmOrc`: some `fl4AwakenVF on rc` outcome `σ1`,
  `Fl4Spec.schedule σ1 = {σ'}`, `VmEptState` (fresh VSpace sets), `CurInv` and `CurRunW` at `σ'`. The scheduler's
  native writes after the timers are in `KFootN` and its spec step a `SchStep` without thread-state change,
  so `VmEptState.ofNat` keeps the VCPU and EPT records.

(gen 42b80, the Architect's ruling 01:07Z item 3) **The scheduler tail discharged**:
* `Vs.owk_sendSignalVF` / `Vs.crk_sendSignalVF` (with the `OWK` / `CRK` leaves `lookupIpcBuffer`, `zipWithMx`,
  `storeWordOffs`, `setMrs`), `Vs.fk_fl4AwakenVF` (a field every `sendSignalVF` keeps is kept along
  `fl4AwakenVF`), `Vs.owF_awakenVF`, `Vs.crF_awakenVF`, `Vs.awakenVF_dom` (FPU owner, CR3 / ASID table / global PML4
  / idle thread, domain fields kept by the extended timers).
* The `JAtZB` helpers, each the native core at `JAtZB`'s fields (the `JAtZR` names are 1-line corollaries of the
  same cores): `JAtZB.vsRootOK` (`vsRootOK_ofJ`), `JAtZB.rootFr` (`rootFr_of`), `JAtZB.fire_ks` (`JKern.fire_ks`),
  `JAtZB.ndOK_awakenVF` (`JKern.ndOK_fire`), `JAtZB.fpuOwnOK_awakenVF` (`fpuOwnOK_of_own`), `JAtZB.idleVt_awakenVF`
  (`idleVt_ofSlots`).
* **`kfin_tail_ofB`**: native `kfin_tail_of` at `JAtZB` and `fl4AwakenVF` (its step `SInvR.G5.kfin_tail_at`), in the
  form of `JAtZB.jat_scheduleFRG`'s `hTail` (which now receives FL4's timers' outcome, `JAtZB` and `Pf` there).
  `scheduleVF` no longer takes `hTail`.

(gen 42b83) **`JAtZB.jat_scheduleFRGF`** uses `schedule_refinesWP0FRA` for the schedule outcome and CR3.
It applies the joint scheduler tail from the state normalized by `ndF` and returns the native footprint from the
actual timer outcome, including the domain words. The VSpace-root cap fact follows from `JPlaced` and `VsSlotsW`.
`scheduleVF` uses the native domain disjunction, `ArchRefines` [P], `ArchSwF` [P], `ArchNdF` [P], `FpuOwnOK σ` [J], `IdleVt σ` [J],
`SniHyp`, `SendHyp`, `TimeAgree` and `fireVF`'s platform facts.
-/
import Fl4Proofs.P3.VmPreempt
import Fl4Proofs.P3.JAtZBSchedR
import Fl4Proofs.P3.XTopJointSchedRF3
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.Vs
open Fl4Spec Classical

noncomputable section

/-! (gen 42b80) The FPU owner, domain index and `crF` (CR3, ASID table, global PML4, idle thread, platform record)
kept by the extended spec's TCB timers: `sendSignalVF`'s VMEnter report as `OWK` / `CRK` leaves. -/

theorem owk_lookupIpcBuffer' (b : Bool) (t : ObjRef) : OWK (lookupIpcBuffer (Z := Unit) b t) := by
  unfold lookupIpcBuffer; owk_auto
macro_rules | `(tactic| owk_leaf) => `(tactic| with_reducible exact owk_lookupIpcBuffer' _ _)

theorem owk_zipWithMx' {α β γ : Type} {g : α → β → NonDet (State Unit) γ} (h : ∀ a b, OWK (g a b)) :
    ∀ l1 l2, OWK (NonDet.zipWithMx g l1 l2)
  | a :: l1, b :: l2 => dk_bind (h a b) (fun _ => owk_zipWithMx' h l1 l2)
  | [], _ => dk_pure' _
  | _ :: _, [] => dk_pure' _
macro_rules | `(tactic| owk_leaf) => `(tactic| with_reducible refine owk_zipWithMx' (fun _ _ => ?_) _ _)

theorem owk_storeWordOffs' (p : ObjRef) (o : Nat) (v : Word) : OWK (storeWordOffs (Z := Unit) p o v) := by
  unfold storeWordOffs; owk_auto
macro_rules | `(tactic| owk_leaf) => `(tactic| with_reducible exact owk_storeWordOffs' _ _ _)

theorem owk_setMrs' (t : ObjRef) (b : Option ObjRef) (m : List Message) : OWK (setMrs (Z := Unit) t b m) := by
  unfold setMrs; owk_auto
macro_rules | `(tactic| owk_leaf) => `(tactic| with_reducible exact owk_setMrs' _ _ _)

/-- **`sendSignalVF` keeps the FPU owner and the domain index.** -/
theorem owk_sendSignalVF (on rc : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    OWK (sendSignalVF (Z := Unit) on rc n b) := by
  unfold sendSignalVF vmSignalCompletes vmReportF vcpuUpdate setVcpu getTcbVcpu vmFullReply vmFaultIpNext getVcpu
  try unfold getScActive
  owk_auto
  all_goals exact owk_sendSignal _ _

theorem crk_lookupIpcBuffer' (b : Bool) (t : ObjRef) : CRK (lookupIpcBuffer (Z := Unit) b t) := by
  unfold lookupIpcBuffer; crk_auto
macro_rules | `(tactic| crk_leaf) => `(tactic| with_reducible exact crk_lookupIpcBuffer' _ _)

theorem crk_zipWithMx' {α β γ : Type} {g : α → β → NonDet (State Unit) γ} (h : ∀ a b, CRK (g a b)) :
    ∀ l1 l2, CRK (NonDet.zipWithMx g l1 l2)
  | a :: l1, b :: l2 => dk_bind (h a b) (fun _ => crk_zipWithMx' h l1 l2)
  | [], _ => dk_pure' _
  | _ :: _, [] => dk_pure' _
macro_rules | `(tactic| crk_leaf) => `(tactic| with_reducible refine crk_zipWithMx' (fun _ _ => ?_) _ _)

theorem crk_storeWordOffs' (p : ObjRef) (o : Nat) (v : Word) : CRK (storeWordOffs (Z := Unit) p o v) := by
  unfold storeWordOffs; crk_auto
macro_rules | `(tactic| crk_leaf) => `(tactic| with_reducible exact crk_storeWordOffs' _ _ _)

theorem crk_setMrs' (t : ObjRef) (b : Option ObjRef) (m : List Message) : CRK (setMrs (Z := Unit) t b m) := by
  unfold setMrs; crk_auto
macro_rules | `(tactic| crk_leaf) => `(tactic| with_reducible exact crk_setMrs' _ _ _)

/-- **`sendSignalVF` keeps `crF`.** -/
theorem crk_sendSignalVF (on rc : ObjRef → Bool) (n : ObjRef) (b : Badge) :
    CRK (sendSignalVF (Z := Unit) on rc n b) := by
  unfold sendSignalVF vmSignalCompletes vmReportF vcpuUpdate setVcpu getTcbVcpu vmFullReply vmFaultIpNext getVcpu
  try unfold getScActive
  crk_auto
  all_goals exact crk_sendSignal _ _

/-- **The extended spec's TCB timers keep any field every `sendSignalVF` keeps** (and `reprogramTimer` does not
read): induction along `fl4AwakenVF`'s `ReflTransGen`, as ScFpuOwnK's `owF_firesP` / G7cCr3K's `crF_fires`. -/
theorem fk_fl4AwakenVF {β : Type} {f : State Unit → β} {on rc : ObjRef → Bool}
    (hS : ∀ n b, FK f (sendSignalVF (Z := Unit) on rc n b))
    (hrt : ∀ σ : State Unit, f { σ with reprogramTimer := true } = f σ)
    {σ σ1 : State Unit} (h : ((), σ1) ∈ (fl4AwakenVF (Z := Unit) on rc σ).1) : f σ1 = f σ := by
  change Relation.ReflTransGen (fl4TimerFireVF (Z := Unit) on rc) σ σ1 at h
  induction h with
  | refl => rfl
  | tail _ hf ih =>
    obtain ⟨σa, ho, rfl⟩ := hf
    rw [hrt]
    rcases ho with rfl | ⟨_, _, n, b, _, _, he⟩
    · exact ih
    · exact (hS n b _ ((), σa) (by rw [he]; exact Set.mem_singleton _)).trans ih

/-- `fl4AwakenVF` keeps the FPU owner and the domain index. -/
theorem owF_awakenVF {on rc : ObjRef → Bool} {σ σ1 : State Unit}
    (h : ((), σ1) ∈ (fl4AwakenVF (Z := Unit) on rc σ).1) : owF σ1 = owF σ :=
  fk_fl4AwakenVF (owk_sendSignalVF on rc) (fun _ => rfl) h

/-- `fl4AwakenVF` keeps `crF`. -/
theorem crF_awakenVF {on rc : ObjRef → Bool} {σ σ1 : State Unit}
    (h : ((), σ1) ∈ (fl4AwakenVF (Z := Unit) on rc σ).1) : crF σ1 = crF σ :=
  fk_fl4AwakenVF (crk_sendSignalVF on rc) (fun _ => rfl) h

/-- `fl4AwakenVF` keeps the domain schedule (`domain_list`, `domain_index`, `domain_start_index`; as ScFpuOwnK's
`fires_dom`). -/
theorem awakenVF_dom {on rc : ObjRef → Bool} {σ σ1 : State Unit}
    (h : ((), σ1) ∈ (fl4AwakenVF (Z := Unit) on rc σ).1) :
    σ1.domainList = σ.domainList ∧ σ1.domainIndex = σ.domainIndex ∧ σ1.domainStartIndex = σ.domainStartIndex := by
  have e := fk_fl4AwakenVF (f := schedF) (fun n b => dk_sendSignalVF on rc n b) (fun _ => rfl) h
  simp only [schedF, Prod.mk.injEq] at e
  exact ⟨e.1, congrArg Prod.snd (owF_awakenVF h), e.2.1⟩

end

end Fl4Proofs.P3.Vs

namespace Fl4Proofs.P3
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V X : Set U64} {XL : U64 → Nat}

/-! (gen 42b80) The `JAtZB` / `fl4AwakenVF` helper chain for the tail (G7eRoot / G7dVsRoot / XTopJointJAtZRB cores
at `JAtZB`'s fields). -/

/-- `VsRootOK` at a `JAtZB` state (`vsRootOK_ofJ`). -/
theorem JAtZB.vsRootOK {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) :
    VsRootOK Z.T σ :=
  vsRootOK_ofJ J.xtop J.jpl J.zH.1 J.vsc

/-- `RootFr` at a `JAtZB` state, given `IdleVt` (`rootFr_of`). -/
theorem JAtZB.rootFr {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hIV : IdleVt σ) : RootFr (L := L) AR Z.T Z.P Z.c s a σ :=
  rootFr_of J.xtop J.kern J.nk J.jpl J.zH.1 J.vsc hIV

/-- FL4's timers keep the kernel-global words below 256 (`JKern.fire_ks`). -/
theorem JAtZB.fire_ks {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s1 : S} {U : Set U64}
    (hf : P1.FootDU st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) U s s1)
    (hU : ∀ b ∈ U, ∀ o : U64, o.val < 13568 → o.val % 8 = 0 → core.num.U64.wrapping_add (L.ksb s) o ≠ b) :
    ∀ o : U64, o.val < 256 → o.val % 8 = 0 → L.mem s1 (ksW (L.ksb s) o) = L.mem s (ksW (L.ksb s) o) :=
  J.kern.fire_ks (fun c hc => J.blk.2.2.1.2.2.tm.npl c hc) hf hU

/-- `NdOK` after FL4's timers, the spec's by `fl4AwakenVF` (`JKern.ndOK_fire`, the domain schedule by
`Vs.awakenVF_dom`). -/
theorem JAtZB.ndOK_awakenVF {on rc : Fl4Spec.ObjRef → Bool} {s : S} {a : A} {σ σ1 : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hNd : NdOK (L := L) s σ) {s1 : S} {U : Set U64}
    (hf : P1.FootDU st (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H) U s s1)
    (hU : ∀ b ∈ U, ∀ o : U64, o.val < 13568 → o.val % 8 = 0 → core.num.U64.wrapping_add (L.ksb s) o ≠ b)
    (hF : ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1) : NdOK (L := L) s1 σ1 := by
  obtain ⟨hdl, hdi, hds⟩ := Vs.awakenVF_dom hF
  exact J.kern.ndOK_fire (fun c hc => J.blk.2.2.1.2.2.tm.npl c hc) hNd hf hU hdl hdi hds

/-- `FpuOwnOK` after `fl4AwakenVF` from `FpuOwnOK` before (`fpuOwnOK_of_own`, the owner by `Vs.owF_awakenVF`). -/
theorem JAtZB.fpuOwnOK_awakenVF {on rc : Fl4Spec.ObjRef → Bool} {s : S} {a : A} {σ σ1 : Fl4Spec.State Unit}
    {m : U64 → U64} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hF : ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1) (hN : NtfnStateRel Z.N Z.T m σ1)
    (hfo : FpuOwnOK σ) : FpuOwnOK σ1 :=
  fpuOwnOK_of_own J.obj hN (congrArg Prod.fst (Vs.owF_awakenVF hF)) hfo

set_option maxHeartbeats 2000000 in
/-- `IdleVt` after FL4's timers, the spec's by `fl4AwakenVF` (`idleVt_ofSlots`, the idle thread by
`Vs.crF_awakenVF`). -/
theorem JAtZB.idleVt_awakenVF (hAT : P0.ArchTotal arI) {on rc : Fl4Spec.ObjRef → Bool} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hIV : IdleVt σ) {s1 : S} {a1 : A}
    (hfr : timer.fire st arI s a = ok (s1, a1)) {σ1 : Fl4Spec.State Unit}
    (hF : ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1)
    {V1 : XVs} {Ac1 : Set U64} {Lst1 : U64 → List U64} {D1 : Set U64}
    (J1 : JAtZB (L := L) arI AR (Z.mv Z.G V1) H Cs Ac1 Lst1 D1 s1 a1 σ1) : IdleVt σ1 := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have hNt : ∀ n ∈ P1.Heap.ntfns H, H n = some .ntfn := fun _ h => h
  have hfk := spec_ok_post (P1.timer.fire.kw hAT (P1.ibKeep_holds hAT) hNt s a J.blk J.bufAtJ) hfr
  simp only [WP.uncurry'_pair] at hfk
  obtain ⟨⟨Q', R', hq⟩, -⟩ := J.blk
  exact idleVt_ofSlots J.xtop J.jpl J.zH.1 J1.xtop
    (slotsSame_of_footDU J.xtop.rel.1 (hJ.kwOutBlk J.blk) hq.tcbs hq.nodes hfk J.bufU_noSlot)
    (congrArg (fun q => q.2.2.2.1) (Vs.crF_awakenVF hF)) hIV

set_option maxHeartbeats 4000000 in
/-- (ruling 01:07Z item 3) **The scheduler tail at a `JAtZB` state against `fl4AwakenVF`** (native G7eTail's
`kfin_tail_of`, at `JAtZB` and the extended spec's timers; module docstring): at FL4's actual timers' outcome
`rf` (related by `JAtZB` to an `fl4AwakenVF` outcome `σ1` with `schedule σ1 = {σ'}`), FL4's `schedule` loads a
CR3 `AR`-related to `σ'`'s (`SInvR.G5.kfin_tail_at`). Premises as native `KFinAtR8`: `hd`, `ArchSwF`, `ArchNdF`,
`IdleVt σ` [J] (INV-PLAN §1.U3L D7), and `FpuOwnOK σ`. -/
theorem kfin_tail_ofB {on rc : Fl4Spec.ObjRef → Bool} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hd : σ.domainTime ≠ 0 ∨ NdOK (L := L) s σ) (hnd : Fl4Spec.numDomains = 1)
    (hAT : P0.ArchTotal arI) (hK : ARKeep arI AR) (hRef : ArchRefines arI AR)
    (hA : ArchSwF st arI Z.N Z.T Z.C Z.c) (hAN : ArchNdF st Z.N Z.T Z.C Z.c)
    (hsni : SniHyp st arI Z.N Z.T Z.C Z.c) (hsend : SendHyp st arI Z.N Z.T Z.C Z.c) (hT : TimeAgree arI)
    (hFO : FpuOwnOK σ) (hIV : IdleVt σ) {Pf : S × A → Fl4Spec.State Unit → Prop} :
    sched.schedule st arI s a ⦃ r => ∀ (rf : S × A) σ1 σ' (D1 : Set U64),
      ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1 →
      timer.fire st arI s a = ok rf →
      (∃ (V1 : XVs) (Ac1 : Set U64) (Lst1 : U64 → List U64) (D2 : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V1) H Cs Ac1 Lst1 D2 rf.1 rf.2 σ1) → Pf rf σ1 →
      Fl4Spec.schedule (Z := Unit) σ1 = ({((), σ')}, False) →
      P1.WritesIn st rf.1 r.1 (KFoot st Z.T Z.N Z.C Z.c rf.1 σ1) →
      SchedRel st Z.N Z.T Z.C Z.c r.1 σ' → Inv σ' → CurInv σ' → ActIdle σ' →
      SchTailHypsR AR Z H D1 r.1 r.2 σ' ⦄ := by
  have hSt : P0.StoreTotal st := P1.LawfulStore.total
  refine WP.spec_mono (P1.spec_eq' (Fl4Proofs.P0.sched.schedule.p0 st arI s a hSt hAT)) ?_
  rintro r ⟨hr, -⟩ ⟨s1, a1⟩ σ1 σ' D1 hF hfr ⟨V1, Ac1, Lst1, D2, J1⟩ - hsc - - - - -
  have hNt : ∀ n ∈ P1.Heap.ntfns H, H n = some .ntfn := fun _ h => h
  have hfk := spec_ok_post (P1.timer.fire.kw hAT (P1.ibKeep_holds hAT) hNt s a J.blk J.bufAtJ) hfr
  simp only [WP.uncurry'_pair] at hfk
  have hUk := fun b hb o ho h8 => (J.bufAtJ.1 b hb).ks o ho h8
  have hdt1 : σ1.domainTime ≠ 0 ∨ NdOK (L := L) s1 σ1 :=
    hd.imp (fun h => by rw [fire_dt J.xtop.fin.1.1.1 J1.xtop.fin.1.1.1 hfk.1 (J.fire_ks hfk hUk)]; exact h)
      (fun h => J.ndOK_awakenVF h hfk hUk hF)
  exact ⟨SInvR.G5.kfin_tail_at J.xtop.fin.1.1.1 J.xtop.fin.1.1.2.2.1 J.nsc hnd hAT hK hRef hA hAN hsni hsend hT
    hr hfr hF hsc J1.xtop.fin.1.1.1 J1.xtop.fin.1.1.2.2.1 J1.nsc ⟨J1.inv, curInvR_of J1.cur, J1.off, J1.act, J1.own⟩
    hdt1 J1.nk (J.fpuOwnOK_awakenVF hF J1.xtop.fin.1.1.2.2.1 hFO) J1.vsRootOK
    (J1.rootFr (J.idleVt_awakenVF hAT hIV hfr hF J1)) J1.xtop.fin.1.1.2.2.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- (ruling 20:50Z item 2) **FL4's `sched.awaken` at `VmEptState` against `fl4AwakenVF` and the spec's `awaken`**
(module docstring): `awaken_refinesW` at the timers of `fireVF`, `VmOrc` after the release-queue loop. -/
theorem VmEptState.awakenVF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) {on rc : Fl4Spec.ObjRef → Bool}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hO : VmOrc st on rc s σ) (hd : σ.domainTime ≠ 0) :
    sched.awaken st arI s a ⦃ r => ∃ σ1 σ2 : Fl4Spec.State Unit, ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1 ∧
      Fl4Spec.awaken (Z := Unit) σ1 = ({((), σ2)}, False) ∧
      SchedRel st Z.N Z.T Z.C Z.c r.1 σ2 ∧ NtfnStateRel Z.N Z.T (L.mem r.1) σ2 ∧ NSC Z.N Z.C σ2 ∧
      SchedPreW Z.T Z.C σ2 ∧ Calm σ1 σ2 ∧ VmOrc st on rc r.1 σ2 ∧
      ∃ rf : S × A, timer.fire st arI s a = ok rf ∧ r.2 = rf.2 ∧
        VmFireP (st := st) (arI := arI) (AR := AR) V X XL Z H Cs on rc rf.1 rf.2 σ1 ∧
        P1.WritesIn st rf.1 r.1 (SFoot st Z.T Z.c rf.1) ⦄ := by
  have hF := P1.spec_eq' (VmEptState.fireVF hAT hVA hK hmb J hO)
  -- the native release-queue loop is a `FootN ∅ True` step
  have hN : sched.awaken st arI s a ⦃ r => ∃ rf : S × A, timer.fire st arI s a = ok rf ∧
      P1.FootN st ∅ True (P1.Heap.tcbs H) Cs (P1.Heap.frame H) (P1.Heap.scs H) (P1.Heap.scBits H) (P1.EH H)
        rf.1 r.1 ⦄ := by
    unfold sched.awaken
    refine WP.spec_bind hF ?_
    rintro ⟨s1, a1⟩ ⟨hf, σ1, -, -, V1, Ac1, Lst1, D1, J1, -⟩
    obtain ⟨⟨Q1, R1, h1⟩, hB1, -, -, hS1⟩ := J1.1.1.blk
    refine WP.spec_bind (P1.sched.awaken_loop.kwN (Kp := (∅ : Set U64)) (Scs := P1.Heap.scs H)
      (Z := P1.Heap.scBits H) s1 _ Q1 R1 h1 hB1 hS1
      (fun _ hy => absurd hy (Set.notMem_empty _)) (fun _ hy => absurd hy (Set.notMem_empty _))) ?_
    intro s2 F2
    rw [WP.spec_ok]
    exact ⟨(s1, a1), hf, F2⟩
  have hfire : timer.fire st arI s a ⦃ r => ∃ σ1, ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1 ∧
      SchedRel st Z.N Z.T Z.C Z.c r.1 σ1 ∧ NtfnStateRel Z.N Z.T (L.mem r.1) σ1 ∧ NSC Z.N Z.C σ1 ∧
      SchedPreW Z.T Z.C σ1 ∧ (VmFireP (st := st) (arI := arI) (AR := AR) V X XL Z H Cs on rc r.1 r.2 σ1 ∧
        timer.fire st arI s a = ok r) ⦄ := by
    refine WP.spec_mono hF ?_
    rintro r ⟨hf, σ1, h1, hd1, hP⟩
    obtain ⟨V1, Ac1, Lst1, D1, J1, -⟩ := id hP
    have B1 := J1.1.1
    exact ⟨σ1, h1, B1.xtop.fin.1.1.1, B1.xtop.fin.1.1.2.2.1, B1.nsc, B1.schedPreW (by rw [hd1]; exact hd), hP, hf⟩
  refine WP.spec_mono (WP.spec_and (awaken_refinesW s a σ hfire) hN) ?_
  rintro r ⟨⟨σ1, σ2, h1, h2, hS2, hR2, hN2, hP2, hc2, -, -, -, rf, ⟨hP, hf⟩, hr2, hw⟩, rf', hf', F2⟩
  obtain rfl : rf = rf' := by rw [hf] at hf'; exact P1.ok_inj_ff hf'
  obtain ⟨V1, Ac1, Lst1, D1, J1, hO1⟩ := id hP
  have B1 := J1.1.1
  obtain ⟨⟨Q1, R1, h01⟩, -⟩ := B1.blk
  have hk : σ2.kheap = σ1.kheap := hc2.1
  refine ⟨σ1, σ2, h1, h2, hS2, hR2, hN2, hP2, hc2, FootN.vmOrc h01 hO1 F2
    (fun t y' h hr => ⟨y', by rw [← hk]; exact h, hr⟩)
    (fun t y' h => by
      rw [hk] at h
      obtain ⟨u, hu, rfl⟩ := B1.obj.tcb t y' h
      exact ⟨u, B1.zH.1 u hu, rfl⟩), rf, hf, hr2, hP, hw⟩

private theorem NdW.val_bounds {kb b : U64} (h : NdW kb b) (hk : kb.val + 13568 ≤ 2 ^ 64) :
    kb.val + 16 ≤ b.val ∧ b.val ≤ kb.val + 40 := by
  rcases h with rfl | rfl | rfl
  · rw [ksW_val (by change kb.val + 16 < 2 ^ 64; omega : kb.val + (16#u64 : U64).val < 2 ^ 64)]; simp <;> omega
  · rw [ksW_val (by change kb.val + 24 < 2 ^ 64; omega : kb.val + (24#u64 : U64).val < 2 ^ 64)]; simp <;> omega
  · rw [ksW_val (by change kb.val + 40 < 2 ^ 64; omega : kb.val + (40#u64 : U64).val < 2 ^ 64)]; simp <;> omega

private theorem JAtZB.ndFBase (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (v16 v24 v40 : U64) (di : Nat) (h24 : v24 = 0#u64) :
    ∃ (Ac0 : Set U64) (Lst0 : U64 → List U64) (D0 : Set U64),
      JAtZB (L := L) arI AR Z H Cs Ac0 Lst0 D0 (ndF (L := L) s (L.ksb s) v16 v24 v40) a (ndFSt σ v16.bv di) := by
  have hdom := schedStep_dom2 Z.th s σ v16 v24 di rfl J.kern.ksbFit J.kern.ksbAl h24
  obtain ⟨Ac1, Lst1, D1, J1⟩ := J.schedJ hdom
  obtain ⟨Ac2, Lst2, J2, -⟩ := (J1.workUnitsJD_ws arI v40).2
  have e : core.num.U64.wrapping_add (L.ksb (ndF2 (L := L) s (L.ksb s) v16 v24)) layout.ks.WORK_UNITS =
      ksW (L.ksb s) 40#u64 := by
    simp only [ndF2, P1.LawfulStore.ksb_wr]
    unfold layout.ks.WORK_UNITS
    rfl
  rw [e] at J2
  exact ⟨Ac2, Lst2, D1, J2⟩

private theorem JAtZB.ndFDbg (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (v16 v24 v40 : U64) : P1.DbgKeep st (P1.Heap.tcbs H) Cs
      (ndF (L := L) s (L.ksb s) v16 v24 v40) s := by
  have hks := ndF_ksb (L := L) s (L.ksb s) v16 v24 v40
  refine ⟨hks.symm, fun b hb => ?_⟩
  have hb' := P1.DbgW.ksb hks hb
  refine (ndF_mem_ne s v16 v24 v40 J.kern.ksbFit J.kern.ksbAl (P1.dbgW_aligned J.blk hb') ?_).symm
  intro hnd
  have hval := hnd.val_bounds J.kern.ksbFit
  exact J.notDbg' (fun p hp => by
    obtain ⟨⟨_, _, hq⟩, -⟩ := J.blk
    have hOut := hq.ksOut p hp
    change b.val < p.val ∨ p.val + 4096 ≤ b.val
    rcases hOut with h | h <;> omega)
    (fun c _ => by
      change b.val ≠ (L.ksb s).val + 13568 + c.val * 4288 + 88
      omega) hb'

private theorem JAtZB.scheduleFootN (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s' : S} {σ' : Fl4Spec.State Unit}
    (hw : P1.WritesIn st s s' (KFootN st Z.T Z.N Z.C Z.c s σ))
    (hK : SchStep (fun _ => False) σ σ') : NatFoot (L := L) Z s σ s' σ' := by
  have hS := J.xtop.fin.1.1.1
  have hb := fun b (h : NdW (L.ksb s) b) => h.val_bounds J.kern.ksbFit
  refine NatFoot.ofW J.xtop hw (fun b h => ?_) (fun b h => ?_) (fun b h => ?_)
    (natK_otk hK.kh fun _ h => h.elim)
  · rcases h with h | h
    · exact tfoot_oobj hS (Or.inl h)
    · obtain ⟨hlo, hhi⟩ := hb b h
      exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
  · rcases h with h | h
    · exact tfoot_nv hS (Or.inl h)
    · obtain ⟨hlo, hhi⟩ := hb b h
      exact J.ks_nv (by omega) (by omega)
  · rcases h with h | h
    · exact J.tfoot_nh (Or.inl h)
    · obtain ⟨-, hhi⟩ := hb b h
      intro e
      rw [e] at hhi
      change (core.num.U64.wrapping_add (L.ksb s) layout.ks.VCPU_HEAD).val ≤ (L.ksb s).val + 40 at hhi
      rw [vHead_val J.kern.ksbFit] at hhi
      omega

private theorem JAtZB.schTailF (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {Ac' : Set U64}
    (hSch : SchS σ σ') (hik : σ'.idleThread = σ.idleThread ∧ σ'.idleSc = σ.idleSc)
    (hw : P1.WritesIn st s s' (KFoot st Z.T Z.N Z.C Z.c s σ))
    (hS : SchedRel st Z.N Z.T Z.C Z.c s' σ') (hR : NtfnStateRel Z.N Z.T (L.mem s') σ')
    (hN : NSC Z.N Z.C σ') (hI : Inv σ') (hC : CurInv σ') (hA : ActIdle σ')
    (hcr : CurRunW σ') (hoff : Sched.OffOK σ') (hbsa : Sched.BlockedScActive σ')
    (hT : SchTailHyps (L := L) AR Z H Cs D s s' a' σ' Ac') :
    ∃ Lst' : U64 → List U64, JAtZB (L := L) arI AR Z H Cs Ac' Lst' D s' a' σ' := by
  have hK := hSch.1
  have hwT := WritesIn.tfoot_of_kfoot hw
  have hX := xtop_sched_step J.xtop J.ip J.nk hwT (ct := σ.curThread)
    { hK with kh := fun p => (hK.kh p).mono False.elim } hS hR hT.curOK hT.ar
  obtain ⟨-, hY, hM, ⟨Lst', hCR, hRF⟩, hRP, -⟩ :=
    ScAll.of_k J.xtop.fin.1.1.1 J.rp J.yld J.mcp J.call J.rfree ⟨⟨hS, hR, hN, hI⟩, hw, hSch.2⟩
  have hIdle := J.idleW_keep hS hik.1 hik.2
  have hCov := J.sc_jcov (D' := D) hwT hT.dead (fun _ h hnot => (hnot h).elim) hIdle hT.dbgK subset_rfl
  have hKern := J.sch_kern hwT hK hS hT.dbg hT.dwNe (J.sch_csc hwT hK hS hI hC hT.dead).1
  exact ⟨Lst', J.sch_frame hwT hK hX hCR hRF hY hM (J.sch_buf hwT hK) hRP (J.sch_apart hwT hK)
    (J.sch_jpl hwT hK hIdle.2) hCov hKern (J.sch_utc hwT hK hT.dbg) hN hI (Or.inr hC)
    (Or.inl (curOwn_of_curInv hS hI hC)) hoff hA hbsa (Or.inr hcr) hT.blk hT.dbgK hIdle.1 J.zD⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
/-- The FPU-aware and domain-switching sibling of `JAtZB.jat_scheduleFRG`. -/
theorem JAtZB.jat_scheduleFRGF (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hd : σ.domainTime ≠ 0 ∨ NdOK (L := L) s σ) (hnd : Fl4Spec.numDomains = 1)
    (hAT : P0.ArchTotal arI) (hAK : ARKeep arI AR) (hRef : ArchRefines arI AR)
    {F : Fl4Spec.State Unit → Fl4Spec.State Unit → Prop} {Pf : S × A → Fl4Spec.State Unit → Prop}
    (hfJ : timer.fire st arI s a ⦃ r => ∃ σ1, F σ σ1 ∧ (σ1.domainTime ≠ 0 ∨ NdOK (L := L) r.1 σ1) ∧
      (∃ (V1 : XVs) (Ac1 : Set U64) (Lst1 : U64 → List U64) (D1 : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V1) H Cs Ac1 Lst1 D1 r.1 r.2 σ1) ∧
      FpuOwnOK σ1 ∧ IdleVt σ1 ∧ Pf r σ1 ⦄)
    (hAF : ArchSwF st arI Z.N Z.T Z.C Z.c) (hAN : ArchNdF st Z.N Z.T Z.C Z.c)
    (hsni : SniHyp st arI Z.N Z.T Z.C Z.c) (hsend : SendHyp st arI Z.N Z.T Z.C Z.c) (hT : TimeAgree arI) :
    sched.schedule st arI s a ⦃ r => ∃ σ1 σ', F σ σ1 ∧
      Fl4Spec.schedule (Z := Unit) σ1 = ({((), σ')}, False) ∧
      (∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.1 r.2 σ') ∧ CurInv σ' ∧ CurRunW σ' ∧
      ∃ rf, Pf rf σ1 ∧ NatFoot (L := L) Z rf.1 σ1 r.1 σ' ⦄ := by
  have hB := J.blk
  obtain ⟨⟨Q, R, hq⟩, hBd, hXi, hSc, hSg⟩ := id hB
  have hNt : ∀ n ∈ P1.Heap.ntfns H, H n = some .ntfn := fun _ h => h
  obtain ⟨rf, hfr, σ1, hF, hdt, ⟨V1, Ac1, Lst1, D1, J1⟩, hFO, hIV, hPf⟩ := spec_exists hfJ
  have hkf : L.ksb rf.1 = L.ksb s := by
    obtain ⟨s1, a1⟩ := rf
    exact (spec_ok_post (P1.timer.fire.kw hAT (P1.ibKeep_holds hAT) hNt s a hB J.bufAtJ) hfr).1
  have hfire : timer.fire st arI s a ⦃ r => ∃ τ, F σ τ ∧ SchedRel st Z.N Z.T Z.C Z.c r.1 τ ∧
      NtfnStateRel Z.N Z.T (L.mem r.1) τ ∧ NSC Z.N Z.C τ ∧ SchedPreW0R Z.T Z.C τ ∧
      ((τ.domainTime ≠ 0 ∨ NdOK (L := L) r.1 τ) ∧
        (∀ n ∈ Z.N, n.val + 40 ≤ (L.ksb r.1).val ∨ (L.ksb r.1).val + 13568 ≤ n.val) ∧
        (r = rf ∧ τ = σ1)) ⦄ := by
    rw [hfr, WP.spec_ok]
    exact ⟨σ1, hF, J1.xtop.fin.1.1.1, J1.xtop.fin.1.1.2.2.1, J1.nsc,
      ⟨J1.inv, curInvR_of J1.cur, J1.off, J1.act, J1.own⟩, hdt, J1.nk, rfl, rfl⟩
  have hSched := schedule_refinesWP0FRA (P := (Z.mv Z.G V1).P) hRef L.total hAT hAK s a σ J.xtop.fin.1.1.1
    J.xtop.fin.1.1.2.2.1 J.nsc hnd hfire
    (fun _ _ h => h.2.symm ▸ hFO) (fun _ _ h => h.2.symm ▸ J1.vsRootOK)
    (fun _ _ h => by
      rcases h with ⟨rfl, rfl⟩
      exact ⟨J1.rootFr hIV, J1.xtop.fin.1.1.2.2.2.2.2.2⟩)
    hAF hAN hsni hsend hT
  have hIdx := P1.sched.schedule.idx hAT (P1.ibKeep_holds hAT) hNt s a hB J.kern.ksbFit J.kern.ksbAl
    (J.kern.kwApartJ (s' := s) rfl (fun c hc => J.blk.2.2.1.2.2.tm.npl c hc)) J.bufAtJ
    (fun s1 hf => J.fire_ks hf (fun b hb o ho h8 => (J.bufAtJ.1 b hb).ks o ho h8))
    (idxI_of J.xtop.rel.2.2.2.1 J.xtop.fin.1.1.1 hd)
  refine WP.spec_mono (WP.spec_and hSched
    (WP.spec_and (P1.sched.schedule.kw hAT (P1.ibKeep_holds hAT) hNt s a hB J.bufAtJ)
      (WP.spec_and (P1.sched.schedule.tinv hAT (P1.ibKeep_holds hAT) hNt s a Q R hq hBd hSc hXi hSg J.bufAtJ) hIdx))) ?_
  rintro ⟨s', a'⟩ ⟨⟨τ, σ', -, hsc, hS', hR', hN', hI', hC', hA', rf1, ⟨hRf, hτ⟩, hw, σ3, ho, hr, he, hAR⟩,
    hkw, htinv, hidx⟩
  subst rf1
  subst τ
  simp only [WP.uncurry'_pair] at hkw htinv
  try simp only [WP.uncurry'_pair] at hidx
  obtain ⟨rf', hrf', -, hkw⟩ := hkw
  have er : rf = rf' := P1.ok_inj_ff (hfr.symm.trans hrf')
  subst rf'
  obtain ⟨⟨Q', R', hq'⟩, hBd', hXi', hSc', -, -, -, -⟩ := htinv
  let v16 := L.mem s' (ksW (L.ksb rf.1) 16#u64)
  let v24 := L.mem s' (ksW (L.ksb rf.1) 24#u64)
  let v40 := L.mem s' (ksW (L.ksb rf.1) 40#u64)
  let s0 := ndF (L := L) rf.1 (L.ksb rf.1) v16 v24 v40
  let σ0 := ndFSt σ1 v16.bv σ'.domainIndex
  have hv24 : v24 = 0#u64 := by dsimp [v24]; rw [hkf]; exact hidx
  obtain ⟨Ac0, Lst0, D0, J0⟩ := J1.ndFBase v16 v24 v40 σ'.domainIndex hv24
  have hw0 : P1.WritesIn st s0 s' (KFoot st Z.T Z.N Z.C Z.c s0 σ0) :=
    ndF_writes σ'.domainIndex J1.kern.ksbFit J1.kern.ksbAl hw
  have hdbgK := (J1.ndFDbg v16 v24 v40).trans (P1.dbgKeep_schedW J1.blk J1.kern.ksbFit hkw)
  have hdbg := hdbgK.2 _ (Or.inr ⟨0#u64, J0.kern.cs0, rfl⟩)
  have hdw : (L.nodeAt s0 0#u64 layout.node.DEBUG_TCBS).val ≠ (P1.stA (L.curW s')).val := by
    rw [← P1.nodeAt_of_ksb hdbgK.1]
    have hNode := hq'.nodes 0#u64 J0.kern.cs0
    have ht : L.curW s' ∈ P1.Heap.tcbs H := hq'.curT
    have hv := P1.field_val (hq'.tcbs _ ht) (K := 3328#u64) (by decide)
    have hStateVal : (P1.stA (L.curW s')).val = (L.curW s').val + 3328 := by
      rw [P1.stA_eq, hv]
      rfl
    rw [P1.nodeAt_val hNode (off := layout.node.DEBUG_TCBS) (by simp), P1.debug_val, hStateVal]
    have := hNode.disj _ ht
    simp only [Nat.reducePow] at this
    omega
  have hSch : SchS σ1 σ' := schs_schedule.of_eq hsc
  have hSch0 : SchS σ0 σ' := SchS.ndF hSch v16.bv σ'.domainIndex
  have hwT := WritesIn.tfoot_of_kfoot hw0
  have hSS := slotsSame_of_iw J0.xtop.rel.1 J0.xtop.rel.2.2.2.2.2.1 J0.xtop.rel.2.2.2.2.2.2 hwT
    (fun b hb => tfoot_iw J0.xtop.fin.1.1.1 hb)
  obtain ⟨_, _, hc, hcT⟩ := hS'.lists
  let t := Sched.nodeW st s' Z.c layout.node.CUR_THREAD
  have hth : Z.th t = some .tcb := J0.thTcb hc.curT
  have hSlot : IsSlot Z.th (slotOf t 1) := ⟨t, 1, Or.inr ⟨hth, by decide⟩, rfl⟩
  have hCur : Vs.CurOK st Z.th s' σ' := by
    refine ⟨t, hcT.curThread.symm, hth, fun p asid h => ?_⟩
    rw [hSS.capAt hSlot] at h
    have hV := J0.vsc _ hSlot
    rw [capV_of_capAt h] at hV
    exact (hV.2.2 rfl).1
  have hX := xtop_sched_step J0.xtop J0.ip J0.nk hwT (ct := σ0.curThread)
    { hSch0.1 with kh := fun p => (hSch0.1.kh p).mono False.elim } hS' hR' hCur hAR
  have hY := (ScAll.of_k J0.xtop.fin.1.1.1 J0.rp J0.yld J0.mcp J0.call J0.rfree
    ⟨⟨hS', hR', hN', hI'⟩, hw0, hSch0.2⟩).2.1
  have hL : LK (fun _ => False) σ0 σ' := lkm_schedule σ1 ((), σ') (by rw [hsc]; exact Set.mem_singleton _)
  have hDead : ∀ q ∈ D0, Sched.DeadP (L := L) H s' q := fun q hq =>
    J0.deadP_sch_step hX hwT hSch0.1 hL hA' (J0.ymd hS' hY ((hSch0.2.ykeep rfl).dk q.bv))
      (fun h => h) (J0.jcov.dead q hq)
  have hIdle : σ'.idleThread = σ0.idleThread ∧ σ'.idleSc = σ0.idleSc :=
    ik_schedule σ1 ((), σ') (by rw [hsc]; exact Set.mem_singleton _)
  have hRun := RunW.scAndTimer (hr J1.curRun) he
  have hTail : SchTailHyps (L := L) AR (Z.mv Z.G V1) H Cs D0 s0 s' a' σ' Ac :=
    ⟨hCur, hAR, hdbg, hdw, hDead,
      ⟨⟨Q', R', hq'⟩, hBd', hXi', hSc', hSg.ksb' (hkw.1.trans hkf)⟩, hdbgK⟩
  obtain ⟨Lst', J'⟩ := J0.schTailF hSch0 hIdle hw0 hS' hR' hN' hI' hC' hA' hRun
    (OffOK.scAndTimer ho he) (bsa_schedule J1.bsa hsc) hTail
  exact ⟨σ1, σ', hF, hsc, ⟨V1, Ac, Lst', D0, J'⟩, hC', hRun, rf, hPf, (J1.scheduleFootN hw hSch.1).cast⟩


set_option maxHeartbeats 4000000 in
/-- **FL4's FPU-aware `schedule` at `VmEptState`**, after `fl4AwakenVF` (module docstring).
The timer outcome supplies the facts for `jat_scheduleFRGF` and its native footprint carries the VM relations. -/
theorem VmEptState.scheduleVF (hAT : P0.ArchTotal arI) (hVA : ZvVirtAgree arI) (hK : ARKeep arI AR)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄) {on rc : Fl4Spec.ObjRef → Bool}
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (hO : VmOrc st on rc s σ) (hd : σ.domainTime ≠ 0 ∨ NdOK (L := L) s σ) (hnd : Fl4Spec.numDomains = 1)
    (hsni : SniHyp st arI Z.N Z.T Z.C Z.c) (hsend : SendHyp st arI Z.N Z.T Z.C Z.c) (hT : TimeAgree arI)
    (hRef : ArchRefines arI AR) (hAF : ArchSwF st arI Z.N Z.T Z.C Z.c) (hAN : ArchNdF st Z.N Z.T Z.C Z.c)
    (hFO : FpuOwnOK σ) (hIV : IdleVt σ) :
    sched.schedule st arI s a ⦃ r => ∃ σ1 σ' : Fl4Spec.State Unit,
      ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1 ∧
      Fl4Spec.schedule (Z := Unit) σ1 = ({((), σ')}, False) ∧
      (∃ (V' : XVs) (Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
        VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' r.1 r.2 σ') ∧ CurInv σ' ∧ CurRunW σ' ⦄ := by
  have B := J.1.1
  have hNt : ∀ n ∈ P1.Heap.ntfns H, H n = some .ntfn := fun _ h => h
  refine WP.spec_mono (B.jat_scheduleFRGF hd hnd hAT hK hRef
    (F := fun σ σ1 => ((), σ1) ∈ (Fl4Spec.fl4AwakenVF (Z := Unit) on rc σ).1)
    (Pf := fun r σ1 => VmFireP (st := st) (arI := arI) (AR := AR) V X XL Z H Cs on rc r.1 r.2 σ1)
    (WP.spec_mono (P1.spec_eq' (WP.spec_and (J.fireVF hAT hVA hK hmb hO)
      (P1.timer.fire.kw hAT (P1.ibKeep_holds hAT) hNt s a B.blk B.bufAtJ))) fun r h => by
      obtain ⟨hfr, ⟨σ1, h1, hdt, hP⟩, hkw⟩ := h
      obtain ⟨V1, Ac1, Lst1, D1, J1, -⟩ := id hP
      obtain ⟨s1, a1⟩ := r
      simp only [WP.uncurry'_pair] at hkw
      have hdt1 : σ1.domainTime ≠ 0 ∨ NdOK (L := L) s1 σ1 :=
        hd.imp (fun h => by rw [hdt]; exact h)
          (fun h => B.ndOK_awakenVF h hkw (fun b hb o ho h8 => (B.bufAtJ.1 b hb).ks o ho h8) h1)
      exact ⟨σ1, h1, hdt1, ⟨V1, Ac1, Lst1, D1, J1.1.1⟩,
        B.fpuOwnOK_awakenVF h1 J1.1.1.xtop.fin.1.1.2.2.1 hFO, B.idleVt_awakenVF hAT hIV hfr h1 J1.1.1, hP⟩)
      hAF hAN hsni hsend hT) ?_
  rintro r ⟨σ1, σ', h1, h2, ⟨V', Ac', Lst', D', B'⟩, hC, hR, rf, ⟨V1, Ac1, Lst1, D1, J1, -⟩, NF⟩
  exact ⟨σ1, σ', h1, h2, ⟨V', Ac', Lst', D', J1.ofNat B' NF.cast⟩, hC, hR⟩

end

end

end Fl4Proofs.P3
