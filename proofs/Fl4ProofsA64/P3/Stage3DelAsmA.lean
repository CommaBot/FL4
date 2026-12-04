/-
P3 (AArch64, delete hooks, contract §90): **the assembly** of the CNode Delete / Revoke deletion hypotheses at
`DelWTopA`, and the twin tops without `Hk` / `hXr` / `hPA`.

* **`DelPlatA`**: the platform premises of the hooks, the preemption point and the post-cleanup, in one record.
* **`DelS4A`**: the S4 plug-ins: the VCPU hook (`FinHookKA .vcpu`) and the Thread hook's detach premises
  (`finHookThreadA`'s `hDetS` / `hComm` / `hKeepB`, copied verbatim).
* **`j7FrA_j7LA`**, **`DelVcpuHookA`**, **`DelS4A.ofHookA`** (§93): `DelS4A` from the VCPU hook alone (`detach` /
  `comm` / `keepB` are S4's `vcpu_detach_stage3TA` / `fl4Dissociate_comm_tcbFinA` / `fl4VcpuEndRun_keeps_bindA`).
* **`delHypsA_topA`**: `DelHypsA` at `DelWTopA` / `DelWxTopA` / `DelWTopA`.
* **`JSyscallA.delRestartWA`**: `DelWTopA` at the restarted state (the tops' `hXr`).
* **`JSyscallA.cnodeDeleteAsmA`** / **`JSyscallA.cnodeRevokeAsmA`**: the twin tops from the syscall record, the
  platform premises, the plug-ins and the decode-site facts.

Named premises: `DelPlatA` ([P]; `numNodes1` / `numDomains1` [S]); `hVc : DelVcpuHookA` (S4 deliverable 2); `hCs` [S]; [J] decode-site facts:
those of the twin tops; `PlainStore` (the Frame hook). The MDB parent adjacency comes from the record
(`J.j5.1.1.parentAdj`) and the caller not running a VCPU from `JStage3EntryA.curNotVmA` (§91). New module.
-/
import Fl4ProofsA64.P3.Stage3DelSvScA
import Fl4ProofsA64.P3.Stage3DelSvThrA
import Fl4ProofsA64.P3.DelThrHookA
import Fl4ProofsA64.P3.DelPpA
import Fl4ProofsA64.P3.DelStepAsmA
import Fl4ProofsA64.P3.DelNtfnHookA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3OffAsEA
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.VcpuDelHookA
import Fl4ProofsA64.P3.VcpuDelCommA
import Fl4ProofsA64.P3.VcpuDelSpecA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

variable (st) in
/-- **[P]** The platform premises of the deletion. -/
structure DelPlatA (ar : machine.Arch A) (AR : A → HwRootA → Prop)
    (Clock : A → Fl4SpecA64.MachineState → Prop) : Prop where
  total : P0.ArchTotal ar
  keeps : ArchKeepsA ar AR
  del : DelArchA st ar AR Clock
  s2Ipa : ∀ a, S2IpaE ar a
  vcpuAgree : VcpuPlatAgreeA ar
  vcpuKeeps : VcpuArchKeepsA ar AR
  vcpuVmRoot : VcpuVmRootA st ar AR
  minBudget : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄
  maxTicks : maxTicksToUs = core.num.U64.MAX.bv
  ticksUs : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄
  /-- [S] -/
  numNodes1 : fl4A64Platform.numNodes = 1
  /-- [S] -/
  numDomains1 : numDomains = 1
  now : NowAgreeA ar Clock
  counter : ∀ σ : Fl4SpecA64.State Unit, ValidMachineTimeA σ → CounterStepA σ
  rawNow : ∀ σ : Fl4SpecA64.State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState
  arStamp : ∀ (s : S) (a : A) (hw : HwRootA), AR a hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 hw ⦄
  irqPending : ∀ (a : A) (σ : Fl4SpecA64.State Unit) (hw : HwRootA), AR a hw → Clock a σ.machineState →
    ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
      (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
      ms.underlyingMemory = σ.machineState.underlyingMemory ∧
      ms.lastMachineTime = σ.machineState.lastMachineTime ∧ Clock r.2 ms ∧ AR r.2 hw ⦄

variable (st) in
/-- **The S4 plug-ins** (VCPU line): the VCPU finaliser hook and the Thread hook's detach premises. -/
structure DelS4A (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : McState) (ipa : U64)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : Prop where
  vcpuHook : FinHookKA st .vcpu ar Z.th OS fl4FinaliseCap
    (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
    (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
    (DelRdXA st ar Z H OS ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st)
  detach : ∀ {Z' : XSetsA} {Ac : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
      {s : S} {a : A} {σ : State Unit} {m : McState}
      (_ : JStage3TA st AR Z' H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
      (_ : SchedValidA σ) (_ : VcpuStateSnapA Z'.V (L.mem s) σ) (_ : VcSym1A st Z'.T s) (_ : VcSym2A st Z'.V s)
      (_ : ∀ v ∈ Z'.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v)
      (_ : ∀ u ∈ Z'.T, L.mem s (runVcpuA u) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA u)) 24#u64) = u)
      (_ : ∀ b, VcW Z'.V b → ¬ InOS OS b) (_ : FrOff st Z'.Cs OS (L.ksb s) s) (_ : UserFrSpecA st OS s σ) (_ : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
      (_ : Clock a σ.machineState)
      (_ : ∀ s' a' ms (u : U64), Clock a' ms → vspace.set_vm_root st ar s' a' u ⦃ r => Clock r.2 ms ⦄)
      (_ : ∀ a' ms (vc : U64), Clock a' ms → ar.vcpu_flush a' vc ⦃ a'' => Clock a'' ms ⦄)
      (_ : ∀ a' ms (vc om : U64), Clock a' ms → ar.vcpu_flush_state a' vc om ⦃ a'' => Clock a'' ms ⦄)
      (_ : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
        ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
      (_ : VcpuPlatAgreeA ar) (_ : VcpuArchKeepsA ar AR) (_ : VcpuVmRootA st ar AR)
      (_ : ∀ c ∈ Z'.Cs, c.val < fl4A64Platform.numNodes) (_ : fl4A64Platform.numNodes = 1)
      {t : U64} (_ : t ∈ Z'.T),
      vcpu.detach st ar s a t ⦃ res =>
        ∃ (Q' : U64 → U64 → List U64) (R' : U64 → List U64) (hw' : HwRootA) (σ' : State Unit),
          ((), σ') ∈ (fl4VcpuDetach (specPtr t) σ).1 ∧
          JStage3TA st AR { Z' with Q := Q', R := R', hw := hw' } H OS U Ac Pp Tb Lv ia ie
            N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) res.1 res.2 σ' m ∧
          SchedValidA σ' ∧
          VcpuStateSnapA Z'.V (L.mem res.1) σ' ∧
          VcSym1A st Z'.T res.1 ∧ VcSym2A st Z'.V res.1 ∧
          (∀ v ∈ Z'.V, L.mem res.1 v ≠ 0#u64 → L.mem res.1 (wa (L.mem res.1 v) 3664#u64) = v) ∧
          (∀ u ∈ Z'.T, L.mem res.1 (runVcpuA u) ≠ 0#u64 →
            L.mem res.1 (wa (L.mem res.1 (runVcpuA u)) 24#u64) = u) ∧
          UserFrSpecA st OS res.1 σ' ∧
          Clock res.2 σ'.machineState ∧
          σ'.machineState.timeState = σ.machineState.timeState ∧
          σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
          L.mem res.1 (wa t 3664#u64) = 0#u64 ∧
          L.mem res.1 (runVcpuA t) = 0#u64 ∧
          (L.mem s (wa t 3664#u64) ≠ 0#u64 →
            L.mem res.1 (L.mem s (wa t 3664#u64)) = 0#u64 ∧
            L.mem res.1 (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64) ∧
          L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧ OSKeep st OS s res.1 ∧
          (∀ y ∈ OS, capA st res.1 y = capA st s y) ∧
          L.mem res.1 (boundA t) = L.mem s (boundA t) ∧
          L.mem res.1 (scA t) = L.mem s (scA t) ∧
          L.mem res.1 (stA t) = L.mem s (stA t) ∧
          (∀ x, σ.kheap (specPtr t) = some (.tcb x) →
            ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
              x'.tcbArch.tcbVcpu = none ∧ x'.tcbExt.tcbRunVcpu = none ∧
              x'.tcbBoundNotification = x.tcbBoundNotification ∧
              x'.tcbSchedContext = x.tcbSchedContext ∧
              x'.tcbState = x.tcbState) ⦄
  comm : ∀ (τ τ1 τ2 : State Unit) (t v : ObjRef),
      (∃ xt, τ.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) →
      (∃ xv, τ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t) →
      ((), τ1) ∈ (dissociateVcpuTcb (Z := Unit) v t τ).1 →
      ((), τ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t) : SMonad Unit Unit) τ1).1 →
      ((), τ2) ∈ (((do unbindNotification t; unbindFromSc t; suspend t; dissociateVcpuTcb v t) :
        SMonad Unit Unit) τ).1
  keepB : ∀ (σ σc σe : State Unit) (t v : ObjRef) (xc : Fl4SpecA64.Tcb),
      (∃ xv, σ.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t) →
      ((), σc) ∈ (fl4CancelRun (Z := Unit) t σ).1 → σc.kheap t = some (.tcb xc) → xc.tcbArch.tcbVcpu = some v →
      ((), σe) ∈ (fl4VcpuEndRun (Z := Unit) v σc).1 →
      (∃ xt, σe.kheap t = some (.tcb xt) ∧ xt.tcbArch.tcbVcpu = some v) ∧
        (∃ xv, σe.kheap v = some (.archObj (.vcpu xv)) ∧ xv.vcpuTcb = some t)

/-- **`J7FrA` at the loop's `J7`** (`J7LA (J7R2A ..)`; as `j7FrA_j7A`, with the loop's `UbFr ∧ FrameOK` pair in
place of `S1aCapCol`), for S4's `vcpu_detach_stage3TA` at the loop record. -/
instance j7FrA_j7LA (ar : machine.Arch A) (nA : U64) : J7FrA st (J7LA st (J7R2A st ar nA)) where
  fr := fun _ _ _ s _ _ J => by
    obtain ⟨Pt, Ub, vr, -, arm, capc, -, -, -, link, -, frub, ubal, vcub,
      Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, -⟩ := J
    refine ⟨Pt, Ub, vr, arm, capc.1, capc.2, link, frub, ubal, vcub, fun Pp Tb Lv hty p hp => ?_⟩
    have hpools : PoolSet st Pp s ⊆ PoolSet st Pp' s := fun q ⟨_, o, h1, h2, h3, h4, h5⟩ => by
      rw [← h4]; exact R2.core.stage1.tbl o h1 h2 h3 (by rw [h4]; exact h5)
    rcases hp with hP | ⟨-, hr⟩
    · exact R2.place.pools (hpools hP)
    · exact R2.place.tables (vsReach_bridgeA hty R2.core.stage1 hpools hr).2.2.1
  keepFr := fun Z _ H OS s s' _ _ _ J kb osk vsk => by
    obtain ⟨Pt, Ub, vr, pn, arm, cc, vcc, dfa, hi, link, vcw, fu, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, R2, Kut,
      KLv, ktK, hik⟩ := J
    have vsr := vsk Pt Ub vr fu
    have tab : TabKeep st s s' := ⟨kb, fun i => by rw [kb]; exact vsr _ (Or.inr (asW_at _ i))⟩
    have cc' : UbFr st OS Ub s' ∧ FrameOK st H OS s' := by
      refine ⟨fun b hb => ?_, fun y hy ptr size rights x1 x2 x3 x4 hc => ?_⟩
      · obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, h⟩ := cc.1 b hb
        exact ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, (osk.capA hy).trans hc, h⟩
      · exact cc.2 y hy ptr size rights x1 x2 x3 x4 ((osk.capA hy).symm.trans hc)
    refine ⟨Pt, Ub, by rw [kb]; exact vr, PoolNamed.ofTab kb (fun j => tab.2 j) osk pn, S1aArmCol.ofTab tab arm,
      cc', CapInv.keepO vcc osk, CapInv.keepO dfa osk,
      HiCap511.keep hi (fun y hy => osk.capA hy) (fun y hy p m a e => ?_), fun p hp => link p (pp_pageA osk hp),
      by rw [kb]; exact vcw, FrUb.keepO fu osk, ual, vcu, Pp', Tb', Hr, Te, Kt, Lv', Re, bits,
      R2.ofImage kb vsr (S1aSlotImage.ofSame R2.capRefs.refs fun _ hy => Or.inl (osk.capA hy)), Kut.keep osk, KLv, ktK,
      S1aHiK.keep hik ⟨EdgeKeepOn.ofVsKeep R2 vsr, fun y hy R m a c => ⟨y, hy, m, a, by rwa [osk.capA hy] at c⟩⟩⟩
    · have live : p ∈ Hr := by rw [R2.highRoots]; exact ⟨y, hy, m, a, e⟩
      exact vsr _ (Or.inl ⟨p, R2.place.tables (R2.place.high.sub live), 4088#u64, by decide, by decide, rfl⟩)

variable (st) in
/-- **[S4] The VCPU finaliser hook** at `DelWTopA` / `DelWxTopA` (`DelS4A.vcpuHook`; S4 deliverable 2). -/
def DelVcpuHookA (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : McState) (ipa : U64)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (s0 : S) : Prop :=
  FinHookKA st .vcpu ar Z.th OS fl4FinaliseCap
    (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
    (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
    (DelRdXA st ar Z H OS ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st)

/-- **`DelS4A` from the VCPU hook alone** (§93): `detach` is S4's `vcpu_detach_stage3TA` at the loop's `J7`, `comm` is
`fl4Dissociate_comm_tcbFinA`, `keepB` is `fl4VcpuEndRun_keeps_bindA`. -/
theorem DelS4A.ofHookA {ipa : U64} {s0 : S}
    (hV : DelVcpuHookA st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ipa Clock s0) :
    DelS4A st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ipa Clock s0 where
  vcpuHook := hV
  detach := fun J => vcpu_detach_stage3TA J
  comm := fun _ _ _ _ _ htv hvt h1 h2 => fl4Dissociate_comm_tcbFinA htv hvt h1 h2
  keepB := fun _ _ _ _ _ _ hv hc hkc htv he => fl4VcpuEndRun_keeps_bindA hv hc hkc htv he

/-- **`Rd` at the caps the loop finalises itself.** -/
theorem rdTrivHyp_topA {ipa : U64} {s0 : S} {Rv : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop} :
    RdTrivHypA st Z.th OS (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelRdXA st ar Z H OS ipa Rv) := by
  intro s a σ G sl c D hW hsl hc hn hk h1 h2
  have rd := rdTrivHyp_delRdA (st := st) (W := DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
    (Rv := Rv) s a σ G sl c D hW hsl hc hn hk h1 h2
  obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac', Bf', stack', J, -⟩, -⟩, -⟩, -⟩ := hW
  have unread : ¬ S1aR2Reads (capA st s (cslotAddrA sl)) := by
    rw [hc]
    intro h
    exact hk (by cases c <;> simp [S1aR2Reads] at h <;> trivial)
  have pin := J7LA.pinUnreadA J.j7 unread
  exact ⟨⟨rd, rdThA_of_ne fun t e => hk (by rw [← hc, e]; trivial)⟩, m, pin⟩

/-- **`DelHypsA` at `DelWTopA`** (module docstring). -/
theorem delHypsA_topA [PlainStore st] (hPl : ArchPlat ar) (P : DelPlatA st ar AR Clock) (s0 : S)
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s0) (peAF y j))
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (S4 : DelS4A st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m hPl.ipa Clock s0) :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)) := by
    intro Q R hw G Ac' Bf' stack' m' s a σ J b hb p hp i hi
    have e := wm8_valA hi
    exact J.bufOff.page b hb p hp (core.num.U64.wrapping_mul i 8#u64) (by omega) (by omega)
  have fin : ∀ k, FinHookKA st k ar Z.th OS fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
    intro k
    cases k
    case frame => exact finHookFrameSvA P.total hPl P.keeps P.del P.s2Ipa s0 hT hbf _
    case pageTable => exact finHookPtSvA P.total hPl P.keeps P.del P.s2Ipa s0 hT hbf _
    case pml4 => exact finHookPml4SvA P.total hPl P.keeps P.del s0 hT hbf _
    case highVSpace => exact finHookHighSvA P.total hPl P.keeps P.del s0 hT hbf _
    case ept => exact finHookEptSvA P.total hPl P.keeps P.del s0 hT hbf _
    case asidPool => exact finHookPoolSvA P.total hPl P.keeps P.del s0 hT hYAs _
    case endpoint => exact finHookEpSvA P.del s0 _ hCs P.minBudget P.maxTicks P.ticksUs P.numNodes1
    case notification => exact finHookNtfnSvA P.del s0 _ hCs P.minBudget P.maxTicks P.ticksUs P.numNodes1
    case reply => exact finHookReplySvA P.del s0 P.total P.numNodes1 _ hCs P.minBudget P.maxTicks P.ticksUs
    case irqHandler => exact finHookIrqSvA P.del s0 _ F hCs P.minBudget P.maxTicks P.ticksUs P.numNodes1
    case thread =>
      exact finHookThreadSvA (finHookThreadA s0 _ P.total hCs P.numNodes1 P.minBudget P.maxTicks P.ticksUs P.del
        P.vcpuAgree P.vcpuKeeps P.vcpuVmRoot S4.detach S4.comm S4.keepB)
    case schedContext => exact finHookScSvA P.del s0 _ P.total hCs P.maxTicks P.ticksUs P.numNodes1
    case vcpu => exact S4.vcpuHook
  exact
    { agree := finAgreeA_fl4
      fin := finHookA_of_kinds fin
      triv := rdTrivHyp_topA
      pp := delPp_topA (delPp_hookA ar P.numDomains1 P.now s0 P.counter P.rawNow P.arStamp P.irqPending P.minBudget)
      post := postDel_topA (postDelHookA P.del s0)
      zomb := zombieHyp_topA F
      swap := swapHyp_topA F
      empty := emptyHyp_topA F
      wx := delWx_topA }

/-- **`DelHypsA` at a syscall entry's own state.** -/
theorem JSyscallA.delHypsTopA [PlainStore st] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hVc : DelVcpuHookA st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m hPl.ipa Clock s) :
    DelHypsA st ar H.tcbs Z.th OS Fl4SpecA64.fl4FinaliseCap
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelWxTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s)
      (DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s)
      (DelRdXA st ar Z H OS hPl.ipa (RvVcA st OS fun _ _ _ _ _ => True)) (DelRzA st) := by
  have hY : PtHA H Z.Y := by
    intro y hy
    obtain ⟨q', z, hq', h1, h2⟩ := J.setsInH.roots y (Or.inr hy)
    obtain ⟨g1, g2, -, -⟩ := root_pageA J.sys.ent.heap hq' h1 h2 (Or.inl rfl)
    exact ⟨q', z, hq', g1, g2⟩
  exact delHypsA_topA hPl P s (DelFootA.of_entA J.toJEntA) J.toJStage3A.offAsE
    (fun y hy j hj => ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw hY hy hj) hCs (DelS4A.ofHookA hVc)

/-- **`DelWTopA` at the caller's restarted state** (the twin tops' `hXr`). -/
theorem JSyscallA.delRestartWA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hCl : Clock a σ.machineState)
    (x : Fl4SpecA64.Tcb) (hkx : σ.kheap σ.curThread = some (.tcb x)) :
    DelWTopA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x .restart) Z.G := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hsl hcov J.actW J.running J.cur
  have hPar : ParentAdjA st Z.G.chains Z.G.par s := J.j5.1.1.parentAdj
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨x', hkx', -, -, J', -, hOK, -⟩ := J.toJStage3A.of_restartCurA (J.toJStage3A.sysPlace hext hsl hcov)
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  obtain rfl : x' = x := by
    rw [hkx] at hkx'
    cases hkx'
    rfl
  have noSw : ∀ u, (stUpdA σ σ.curThread x' .restart).schedulerAction ≠ .switchThread u := fun u h => by
    have h' : σ.schedulerAction = .switchThread u := h
    rw [J.act] at h'
    cases h'
  have sact : SActA (stUpdA σ σ.curThread x' .restart) :=
    { f1 := fun u h => absurd h (noSw u)
      f2 := ⟨{ x' with tcbState := .restart }, by simp [stUpdA, setObjA], Or.inr (Or.inl rfl)⟩ }
  have JT := J'.toTA sact noSw
  have JL : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x' .restart) m :=
    { JT with j7 := J7A.toLA JT.j7 }
  have fx : DelCapFxA st Z H (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
    { fhSlot := fun t ht => isSlot_fhA ((J'.sr.thT t).2 ht)
      fhOK := J'.fhOK
      ptCapIn := J'.ptCapIn }
  have X : DelXA6 st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar hPl.ipa))
      (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (stUpdA σ σ.curThread x' .restart) Z.G :=
    ⟨⟨Z.Q, Z.R, Z.hw, Ac, Bf, stack, JL, Std6A.ofJA J'⟩, ParentAdjA.keepOS hT.lk hOK hPar, J'.zombieNoVcpu,
      J'.sys.sysl.bh, J'.sys.sysl.ct, fx⟩
  have V : ValidMachineTimeA (stUpdA σ σ.curThread x' .restart) := J.validTime
  exact ⟨⟨⟨L.ksb_wr _ _ _, by rw [LawfulStore.cpu_wr]⟩, X, J'.schedValid⟩, V, hCl⟩

set_option maxHeartbeats 4000000 in
/-- **CNode Delete at a syscall entry**, from the platform premises and the S4 plug-ins. -/
theorem JSyscallA.cnodeDeleteAsmA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hVc : DelVcpuHookA st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m hPl.ipa Clock s)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 22) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) :=
  JSyscallA.cnodeDeleteA s a σ m P.total hPl J hsl hcov hext hSC hvs hvc hT hsub hnul site hCan
    (J.delHypsTopA hPl P hCs hVc)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext hT hCl x hkx)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv hcap excaps hdec

set_option maxHeartbeats 4000000 in
/-- **CNode Revoke at a syscall entry**, from the platform premises and the S4 plug-ins. -/
theorem JSyscallA.cnodeRevokeAsmA [PlainStore st] (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {slot : U64} (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot)
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (site : DelSiteA st Z.th OS s σ Z.G.chains)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hVc : DelVcpuHookA st ar AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m hPl.ipa Clock s)
    (lbl : U64) (slbl : Fl4SpecA64.Data) (hlbl : Fl4SpecA64.genInvocationType slbl = cnodeLabelOfA lbl)
    (hl : lbl.val = 21) (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap)
    (hcap : capA st s slot = cap) (excaps : List Fl4SpecA64.Cap)
    {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hdec : cnode.decode st ar s a lbl length cap buf extra = ok (r, s3, a3)) :
    CnodeDelOutA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa s a σ
      (Fl4SpecA64.decodeCnodeInvocation slbl (args.map UScalar.bv) ac excaps) (r, s3, a3) :=
  JSyscallA.cnodeRevokeA s a σ m P.total hPl J hsl hcov hext hSC hvs hvc hT hsub hnul site hCan
    (J.delHypsTopA hPl P hCs hVc)
    (fun _ _ _ _ _ hW => hW.1.2.1.2.1)
    (fun x hkx => J.delRestartWA hPl hsl hcov hext hT hCl x hkx)
    lbl slbl hlbl hl length buf args hlen hargs cap ac hca hcv hcap excaps hdec

end

end

end Fl4ProofsA64.P3
