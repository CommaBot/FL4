/-
P4 (DESIGN.md §9), X2 W9, x86: **the user-level-fault and VM-fault entries' integrity is not vacuous**. State: `σw = JBootQ.σ1` (the root thread running on the root SC,
no endpoint, notification or reply). Policy `witAagS`: the subject `true` owns every object and has only `notify` over the bystander `false`.
Discharged concretely: `PasRefined`, `FaultPre` (`BudgetSuff` from `WClockX`; `IpcInvA` and `VfhSpecA` from the heap), and the exit `SigInv witAagS ∅`
(the root thread has no fault handler, so the fault only sets it inactive). Named premises: `OpaqueWX`.
**Limit:** every object of the state carries the subject's label, so this witness shows the premises are jointly satisfiable, not that the entry
protects a bystander's object.
-/
import Fl4Proofs.P4.AcWitIrq
import Fl4Proofs.P4.AcEntryFaultTops
import Fl4Proofs.P4.AcVsFin

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.JBootQ

noncomputable section

/-! ## The policy -/

def witPolS : Set (Bool × Auth × Bool) := {p | p.1 = p.2.2 ∨ (p.1 = true ∧ p.2.1 = .notify)}

def witAagS : PASX Bool :=
  { objAbs := fun _ => true, asidAbs := fun _ => true, irqAbs := fun _ => true, policy := witPolS, subject := true,
    mayActivate := True, mayEditReadyQueues := True, maySendIrqs := True, mayFireTimers := True, mayChangeDomains := False,
    domainAbs := fun _ => {true}, replyGrantLabels := Set.univ }

theorem witPolS_refl (l : Bool) (a : Auth) : (l, a, l) ∈ witPolS := Or.inl rfl

theorem witPolS_same {l l' : Bool} {a : Auth} (h : (l, a, l') ∈ witPolS) (hn : a ≠ .notify) : l = l' := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h hn

theorem witPolS_notify (l : Bool) : (true, Auth.notify, l) ∈ witPolS := Or.inr ⟨rfl, rfl⟩

theorem witAagS_wf : witAagS.PolicyWf := by
  have same : ∀ {l l' : Bool} {a : Auth}, (l, a, l') ∈ witAagS.policy → a ≠ .notify → l = l' := fun h => witPolS_same h
  refine ⟨fun a' h => same h (by decide), fun a => witPolS_refl _ _, fun s r ep hg hr => ?_, fun _ _ n _ => witPolS_notify n,
    fun s ep h => ?_, fun s r ep hc hr => ?_, fun s r h => ?_, fun l1 l2 l3 h1 h2 => ?_, fun s r ep hc hr _ => ?_,
    fun t n sc hr hs => ?_, fun _ l n _ => witPolS_notify n, fun h => absurd h id,
    fun s t ep sc h1 h2 h3 => ?_, fun t c sc h1 h2 => ?_, fun s n h => ?_,
    fun s t ep h1 h2 _ => ?_⟩
  · obtain rfl := same hg (by decide); obtain rfl := same hr (by decide)
    exact ⟨witPolS_refl _ _, witPolS_refl _ _⟩
  · obtain rfl := same h (by decide); exact witPolS_refl _ _
  · obtain rfl := same hc (by decide); obtain rfl := same hr (by decide); exact witPolS_refl _ _
  · obtain rfl := same h (by decide); exact witPolS_refl _ _
  · obtain rfl := same h1 (by decide); obtain rfl := same h2 (by decide); exact witPolS_refl _ _
  · obtain rfl := same hc (by decide); obtain rfl := same hr (by decide)
    exact ⟨witPolS_refl _ _, witPolS_refl _ _⟩
  · obtain rfl := same hr (by decide); obtain rfl := same hs (by decide); exact witPolS_refl _ _
  · obtain rfl := same h1 (by decide); obtain rfl := same h2 (by decide); obtain rfl := same h3 (by decide)
    exact witPolS_refl _ _
  · obtain rfl := same h1 (by decide); obtain rfl := same h2 (by decide); exact witPolS_refl _ _
  · obtain rfl := same h (by decide); exact witPolS_refl _ _
  · obtain rfl := same h1 (by decide); obtain rfl := same h2 (by decide)
    exact ⟨witPolS_refl _ _, fun _ => witPolS_refl _ _⟩

theorem witAagS_nontrivial : (witAagS.subject, Auth.control, false) ∉ witAagS.policy := fun h =>
  Bool.noConfusion (witPolS_same h (by decide))

theorem witAagS_refined (σ : State Unit) : PasRefined witAagS σ where
  wf := witAagS_wf
  irqMap := fun _ => rfl
  domMap := fun _ _ _ => rfl
  replyCapLabel := fun _ _ _ _ => rfl
  replyGrantLabel := fun _ _ _ _ _ => Set.mem_univ _
  recvReplyLabel := fun _ _ _ _ _ _ _ => rfl
  objs := fun _ _ _ _ => witPolS_refl true _
  asids := fun _ _ _ h => by cases h <;> exact witPolS_refl true _
  irqs := fun _ _ _ h => by cases h <;> exact witPolS_refl true _
  io := fun _ _ _ h => by cases h <;> exact witPolS_refl true _

/-! ## The state's objects and caps -/

theorem σw_tcbF {σ : State Unit} (hk : σ.kheap = kh1) {p : ObjRef} {t : Tcb} (h : σ.kheap p = some (.tcb t)) :
    (p = rT.bv ∧ t = rootTcbV) ∨ (p = idleThreadPtr ∧ t = idleTcbV) := kh1_tcb_of (hk ▸ h)

/-- Every cap held in a slot is null, or one of the three caps of the root thread's CSpace. -/
theorem σw_caps {σ : State Unit} (hk : σ.kheap = kh1) {sl : CslotPtr} {c : Cap} (h : capsOfState σ sl = some c) :
    c = .nullCap ∨ c = rootCnCap ∨ c = .threadCap rT.bv ∨ c = .schedContextCap rS.bv 0 := by
  obtain ⟨p, cref⟩ := sl
  unfold capsOfState at h
  rw [hk] at h
  cases ho : kh1 p with
  | none => rw [ho] at h; cases h
  | some ko =>
    rw [ho] at h
    simp only at h
    rcases kh1_some ho with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, h2⟩
    · subst e
      simp only [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, rootTcbV, idleTcbV] at h
      split_ifs at h <;> cases h <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
    · subst e; simp [Fl4Spec.capOf] at h
    · subst e
      simp only [Fl4Spec.capOf, rootCs] at h
      split_ifs at h <;> cases h <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
    · rcases Fl4Proofs.P3.JBoot.fInit_objs (p := p) (o := ko) h2 with e | e | e | e | e | e <;> subst e
      · simp only [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, idleTcbV] at h
        split_ifs at h <;> cases h <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
      · simp [Fl4Spec.capOf] at h
      · simp [Fl4Spec.capOf, cn0, emptyCnode] at h
        exact Or.inl h.2.symm
      all_goals simp [Fl4Spec.capOf] at h

theorem rootCs_wf : wellFormedCnodeN 1 rootCs := by
  unfold wellFormedCnodeN dom
  ext l
  rcases l with _ | ⟨b, _ | ⟨b', l⟩⟩
  · simp [rootCs]
  · cases b <;> simp [rootCs]
  · simp [rootCs]

/-- The [S] premise of `archFinOk` at the σw policy. -/
theorem witAagS_asidTagClass : AsidTagClass witAagS := fun _ => rfl

/-! ## `IpcInvA`, `VfhSpecA` -/

/-- The only table children of the boot heap's VSpace objects: none in the user half of the global PML4, the global PD under the global PDPT. -/
theorem kh1_tableAligned {q p : ObjRef} {ko : KernelObject} (h : kh1 q = some ko) (ht : VsTable ko p) : p.toNat % 4096 = 0 := by
  rcases kh1_objs h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> subst e
  all_goals try (simp [VsTable] at ht; done)
  · obtain ⟨i, t, a, r, hu, hf, -⟩ := ht
    by_cases hi : i = 0x1FF
    · subst hi; simp [UserPml4] at hu
    · rw [globalPml4, Function.update_of_ne hi] at hf; cases hf
  · obtain ⟨i, t, a, r, hf, rfl⟩ := ht
    by_cases hi : i = 0x1FF
    · rw [hi, globalPdpt, Function.update_self] at hf
      have key : ∀ g : ObjRef, g.toNat % 4096 = 0 → PDPTE.pageDirectoryPDPTE (addrFromPPtr g) ∅ ∅ = .pageDirectoryPDPTE t a r →
          (ptrFromPAddr t).toNat % 4096 = 0 := fun g hg e => by
        cases e
        unfold ptrFromPAddr addrFromPPtr
        rwa [BitVec.sub_add_cancel]
      have hv : initGlobalPd.toNat = 18446744071562092544 := by decide
      exact key initGlobalPd (by omega) hf
    · rw [globalPdpt, Function.update_of_ne hi] at hf; cases hf
  · obtain ⟨i, t, a, r, hf, -⟩ := ht
    simp [globalPd] at hf

theorem σw_ipcInv {σ : State Unit} (hk : σ.kheap = kh1) (hc : σ.curThread = rT.bv) : IpcInvA σ := by
  have noEp : ∀ p y, σ.kheap p ≠ some (.endpoint y) := fun p y h => kh1_no_ep (hk ▸ h)
  have noNt : ∀ p y, σ.kheap p ≠ some (.notification y) := fun p y h => kh1_no_ntfn (hk ▸ h)
  have noRp : ∀ p y, σ.kheap p ≠ some (.reply y) := fun p y h => kh1_no_reply (hk ▸ h)
  have st : ∀ t x, σ.kheap t = some (.tcb x) → x.tcbState = .running ∨ x.tcbState = .idleThreadState := fun t x h => by
    rcases σw_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have sc : ∀ p y n, σ.kheap p = some (.schedContext y n) → y.scReplies = [] ∧ y.scNtfn = none := fun p y n h => by
    rcases kh1_sc_of (hk ▸ h) with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have krT : σ.kheap rT.bv = some (.tcb rootTcbV) := by rw [hk]; exact kh1_rT
  have kidT : σ.kheap idleThreadPtr = some (.tcb idleTcbV) := by rw [hk]; exact kh1_idleT
  have krS : σ.kheap rS.bv = some (.schedContext rootScV 0) := by rw [hk]; exact kh1_rS
  have kidS : σ.kheap idleScPtr = some (.schedContext idleScV 0) := by rw [hk]; exact kh1_idleS
  refine
    { q := ?_, qr := ?_, k := ?_, al := ?_, dv := ?_, dir := ?_, cur := ?_, cn := ?_ }
  · refine
      { blkEp := fun t x e h hb => ?_, blkNtfn := fun t x n h hb => ?_, tcbBound := fun t x n h hb => ?_,
        tcbSc := fun t x s h hs => ?_, scTcb := fun p y n t h ht => ?_, scNtfn := fun p y n m h _ hn => ?_,
        tcbReply := fun t x r h hb => ?_ }
    · rcases st t x h with e' | e' <;> rw [e'] at hb <;> simp [epBlocked] at hb
    · rcases st t x h with e' | e' <;> rw [e'] at hb <;> cases hb
    · rcases σw_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV] at hb
    · rcases σw_tcbF hk h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : rS.bv = s := by simpa [rootTcbV] using hs
        exact ⟨_, _, krS, rfl⟩
      · obtain rfl : idleScPtr = s := by simpa [idleTcbV] using hs
        exact ⟨_, _, kidS, rfl⟩
    · rcases kh1_sc_of (hk ▸ h) with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · obtain rfl : rT.bv = t := by simpa [rootScV] using ht
        exact ⟨_, krT, rfl⟩
      · obtain rfl : idleThreadPtr = t := by simpa [idleScV] using ht
        exact ⟨_, kidT, rfl⟩
    · rw [(sc p y n h).2] at hn; cases hn
    · rcases st t x h with e' | e' <;> rw [e'] at hb <;> rcases hb with hb | ⟨_, _, hb⟩ <;> cases hb
  · refine { scStack := fun p y n h => ?_, scStackUniq := fun p y n _ _ _ r h _ hr _ => ?_,
             tcbReplySc := fun _ _ r z _ _ _ h _ => absurd h (noRp r z),
             capReplySc := fun _ r _ z _ _ _ h _ => absurd h (noRp r z) }
    · rw [(sc p y n h).1]; exact ⟨List.nodup_nil, fun r hr => absurd hr (by simp)⟩
    · rw [(sc p y n h).1] at hr; exact absurd hr (by simp)
  · refine
      { epCap := fun sl p b r _ h => ?_, ntfnCap := fun sl p b r _ h => ?_, replyCap := fun sl r rr _ h => ?_,
        frame := fun sl dev p R mt sz md _ h => ?_,
        rootAligned := fun _ pl ko r _ h hp => ?_,
        vsAligned := fun _ ko p _ h ht => ?_, capVa := fun c ⟨sl, _, h⟩ ac a v ec m => ?_ }
    · rcases σw_caps hk h with e | e | e | e <;> cases e
    · rcases σw_caps hk h with e | e | e | e <;> cases e
    · rcases σw_caps hk h with e | e | e | e <;> cases e
    · rcases σw_caps hk h with e | e | e | e <;> cases e
    · have hv : IsVsObj ko := hp.vs
      rcases kh1_objs (hk ▸ h) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | e | e | e | e | e | e <;> subst e <;>
        cases hp
    · exact kh1_tableAligned (hk ▸ h) ht
    · subst ec
      rcases σw_caps hk h with e | e | e | e <;> cases e
  · intro t x h
    rcases σw_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV]
  · intro t x dev p R mt sz md h hf
    rcases σw_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [rootTcbV, idleTcbV] at hf
  · intro p y h; exact absurd h (noEp p y)
  · refine ⟨⟨rootTcbV, rS.bv, by rw [hc]; exact krT, rfl, rfl⟩⟩
  · intro sl c _ h o r g e
    rcases σw_caps hk h with e' | e' | e' | e' <;> rw [e'] at e <;> cases e
    exact ⟨rootCs, by rw [hk]; exact kh1_rC, rootCs_wf⟩

theorem σw_vfh {σ : State Unit} (hk : σ.kheap = kh1) : VfhSpecA σ := by
  intro t x h
  rcases σw_tcbF hk h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨Or.inr rfl, Or.inr rfl⟩

/-! ## The entry -/

theorem updateTimeStamp_cur {σ : State Unit} {x : Unit × State Unit}
    (h : x ∈ ((updateTimeStamp : SMonad Unit Unit) σ).1) :
    x.2.kheap = σ.kheap ∧ x.2.curThread = σ.curThread := by
  unfold updateTimeStamp at h
  obtain ⟨⟨p, s1⟩, h1, h2⟩ := bind_mem h
  have e1 : (p, s1) = (σ.curTime, σ) := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨⟨c, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨ms', e2, hm⟩ := doMachineOp_mem h3
  have e2' : s2 = { s1 with machineState := ms' } := e2
  obtain ⟨⟨cn, s3⟩, h5, h6⟩ := bind_mem h4
  have e3 : (cn, s3) = (c - s1.curTime, s2) := pure_mem h5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
  obtain ⟨⟨u4, s4⟩, h7, h8⟩ := bind_mem h6
  have e4 : (u4, s4) = ((), { s3 with curTime := c }) := h7
  obtain ⟨-, rfl⟩ := Prod.mk.inj e4
  obtain ⟨⟨u5, s5⟩, h9, h10⟩ := bind_mem h8
  have e5 : (u5, s5) = ((), { { s3 with curTime := c } with consumedTime := s3.consumedTime + (c - s1.curTime) }) := h9
  obtain ⟨-, rfl⟩ := Prod.mk.inj e5
  obtain ⟨⟨dt, s6⟩, h11, h12⟩ := bind_mem h10
  have e6 : (dt, s6) = (({ { s3 with curTime := c } with consumedTime := s3.consumedTime + (c - s1.curTime) } : State Unit).domainTime,
      ({ { s3 with curTime := c } with consumedTime := s3.consumedTime + (c - s1.curTime) } : State Unit)) := h11
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e6
  unfold NonDet.when at h12
  split_ifs at h12 with c1 c2
  · have hx : x = ((), _) := h12
    rw [hx, e2']; exact ⟨rfl, rfl⟩
  · have hx : x = ((), _) := h12
    rw [hx, e2']; exact ⟨rfl, rfl⟩
  · have hx : x = ((), _) := h12
    rw [hx, e2']; exact ⟨rfl, rfl⟩


theorem σw_faultPre (hc : WClockX) : FaultPre witAagS σw := by
  intro x hx
  obtain ⟨hk, hcur⟩ := updateTimeStamp_cur hx
  have hk' : x.2.kheap = kh1 := hk
  have hcur' : x.2.curThread = rT.bv := hcur
  exact ⟨σw_budgetSuff hc x hx, rfl, σw_ipcInv hk' hcur', σw_vfh hk'⟩

/-- A thread-state write keeps "no TCB is bound to a notification". -/
theorem setThreadState_unbound {σ : State Unit} {t : ObjRef} {st : ThreadState} {x : Unit × State Unit}
    (H : ∀ p (tc : Tcb), σ.kheap p = some (.tcb tc) → tc.tcbBoundNotification = none)
    (h : x ∈ ((setThreadState t st : SMonad Unit Unit) σ).1) :
    ∀ p (tc : Tcb), x.2.kheap p = some (.tcb tc) → tc.tcbBoundNotification = none := by
  obtain ⟨tc0, htc0, fr⟩ := setThreadState_out h
  intro p tc hp
  have hh : (updHeap σ t (.tcb { tc0 with tcbState := st })).kheap p = some (.tcb tc) := by
    rw [← fr.kheap]; exact hp
  by_cases e : p = t
  · subst e
    simp [updHeap] at hh
    rw [← hh]
    exact H p tc0 htc0
  · exact H p tc (by simpa [updHeap, Function.update_of_ne e] using hh)

/-- No TCB is bound to a notification. -/
def Unb (s : State Unit) : Prop := ∀ t (tc : Tcb), s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none

theorem σw_unbound {s : State Unit} (hs : s.kheap = kh1) :
    ∀ t (tc : Tcb), s.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none :=
  fun t tc h => by rcases σw_tcbF hs h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- The root thread's fault-handler slot holds `nullCap`. -/
theorem fh_cap_null {σ : State Unit} (hk : σ.kheap = kh1) :
    capsOfState σ (getTcbFaultHandlerPtr rT.bv) = some .nullCap := by
  unfold capsOfState getTcbFaultHandlerPtr
  rw [hk, kh1_rT]
  simp [Fl4Spec.capOf, tcbCnodeMap, Function.update_apply, tcbCnodeIndex, rootTcbV, idleTcbV]
  try decide

/-- A fault of the root thread, with a null fault-handler slot, only sets it inactive: no TCB becomes bound to a notification. -/
theorem handleFault_unb {σ : State Unit} (hu : Unb σ) (hn : capsOfState σ (getTcbFaultHandlerPtr rT.bv) = some .nullCap)
    (ex : Fault) {x : Unit × State Unit} (g2 : x ∈ ((handleFault rT.bv ex : SMonad Unit Unit) σ).1) : Unb x.2 := by
    unfold handleFault at g2
    obtain ⟨⟨slot, s2⟩, f1, g3⟩ := bind_mem g2
    have e3 := pure_mem f1
    obtain ⟨esl, es2⟩ := Prod.mk.inj e3
    rw [esl, es2] at g3
    obtain ⟨⟨fh, s3⟩, f2, g4⟩ := bind_mem g3
    obtain ⟨hcap, es3⟩ := getCap_memC f2
    have es3' : s3 = σ := es3
    have hfh : fh = .nullCap := by
      rw [hn] at hcap; exact (Option.some.inj hcap).symm
    rw [es3', hfh] at g4
    obtain ⟨⟨sco, s4⟩, f3, g5⟩ := bind_mem g4
    obtain ⟨tc, -, e4⟩ := threadGet_memF f3
    have es4 : s4 = σ := (Prod.mk.inj e4).2
    rw [es4] at g5
    obtain ⟨⟨has, s5⟩, f4, g6⟩ := bind_mem g5
    unfold sendFaultIpc at f4
    have e5 := pure_mem f4
    obtain ⟨ehas, es5⟩ := Prod.mk.inj e5
    rw [ehas, es5] at g6
    obtain ⟨⟨u6, s6⟩, f5, g7⟩ := bind_mem g6
    have e7 := pure_mem g7
    rw [e7]
    show ∀ t tc, s6.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none
    exact setThreadState_unbound hu f5

/-- The root thread has no fault handler, so its fault only sets it inactive. -/
theorem σw_handleFault_unbound {σ : State Unit} (hk : σ.kheap = kh1) (ex : Fault) {x : Unit × State Unit}
    (g2 : x ∈ ((handleFault rT.bv ex : SMonad Unit Unit) σ).1) :
    ∀ t (tc : Tcb), x.2.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none :=
  handleFault_unb (σw_unbound hk) (fh_cap_null hk) ex g2

/-- The exit state of a gated body at `σw`: no TCB is bound to a notification, if the body keeps that. -/
theorem σw_gatedSig [X86HwP] (hc : WClockX) (body : SMonad Unit Unit)
    (hbody : ∀ τ : State Unit, τ.kheap = kh1 → τ.curThread = rT.bv → ∀ x ∈ (body τ).1,
      ∀ t (tc : Tcb), x.2.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none) :
    ∀ x ∈ (gatedBody body σw).1, SigInv witAagS (∅ : Set ObjRef) x.2 := by
  intro x hx
  suffices hb : ∀ t tc, x.2.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none by
    exact
      { pas := witAagS_refined _
        qb := fun n y q hn => absurd hn (Set.notMem_empty _)
        bs := fun n hn => absurd hn (Set.notMem_empty _)
        bnd := fun t tc n hk h => by rw [hb t tc hk] at h; cases h }
  unfold gatedBody at hx
  obtain ⟨⟨u0, τ⟩, h0, h1⟩ := bind_mem hx
  obtain ⟨hk, hcur⟩ := updateTimeStamp_cur h0
  have hk' : τ.kheap = kh1 := hk
  have hcur' : τ.curThread = rT.bv := hcur
  obtain ⟨⟨r, τ1⟩, h2, h3⟩ := bind_mem h1
  have R := checkBudgetRestart_spec (aag := witAagS) trivial (witAagS_refined τ) (σw_budgetSuff hc _ h0) rfl (r, τ1) h2
  rcases when_cases h3 with ⟨hr, e⟩ | ⟨hr, h4⟩
  · rw [e]
    show ∀ t tc, τ1.kheap t = some (.tcb tc) → tc.tcbBoundNotification = none
    unfold checkBudgetRestart at h2
    obtain ⟨⟨b, s1⟩, g1, g⟩ := bind_mem h2
    have es1 : s1 = τ := checkBudget_suff_state (σw_budgetSuff hc _ h0) (b, s1) g1
    rw [es1] at g
    obtain ⟨⟨c, s2⟩, g2, g'⟩ := bind_mem g
    have e2 : (c, s2) = (τ.curThread, τ) := g2
    obtain ⟨-, es2⟩ := Prod.mk.inj e2
    rw [es2] at g'
    obtain ⟨⟨st, s3⟩, g3, g''⟩ := bind_mem g'
    unfold getThreadState at g3
    obtain ⟨tc, -, e3⟩ := threadGet_memF g3
    have es3 : s3 = τ := (Prod.mk.inj e3).2
    rw [es3] at g''
    obtain ⟨⟨u4, s4⟩, g4, g5⟩ := bind_mem g''
    have es4 : τ1 = s4 := (Prod.mk.inj (pure_mem g5)).2
    rw [es4]
    rcases when_cases g4 with ⟨-, e4⟩ | ⟨-, g6⟩
    · have : s4 = τ := (Prod.mk.inj e4).2
      rw [this]; exact σw_unbound hk'
    · exact setThreadState_unbound (σw_unbound hk') g6
  · have e1 : τ1 = τ := R.2.2 hr
    rw [e1] at h4
    exact hbody τ hk' hcur' x h4

theorem σw_faultSig [X86HwP] (hc : WClockX) (ex : Fault) :
    ∀ x ∈ (gatedBody (do
        let thread ← NonDet.gets fun s : State Unit => s.curThread
        handleFault thread ex) σw).1, SigInv witAagS (∅ : Set ObjRef) x.2 := by
  refine σw_gatedSig hc _ fun τ hk hcur x hx => ?_
  obtain ⟨⟨th, s1⟩, g1, g2⟩ := bind_mem hx
  have e2 : (th, s1) = (τ.curThread, τ) := g1
  obtain ⟨eth, es1⟩ := Prod.mk.inj e2
  rw [eth, es1, hcur] at g2
  exact σw_handleFault_unbound hk ex g2

theorem σw_vmFaultSig [X86HwP] (hc : WClockX) (ft : VMFaultType) :
    ∀ x ∈ (gatedBody (do
        let thread ← NonDet.gets fun s : State Unit => s.curThread
        NonDetE.catch (handleVmFault thread ft) (handleFault thread)) σw).1, SigInv witAagS (∅ : Set ObjRef) x.2 := by
  refine σw_gatedSig hc _ fun τ hk hcur x hx => ?_
  obtain ⟨⟨th, s1⟩, g1, g2⟩ := bind_mem hx
  have e2 : (th, s1) = (τ.curThread, τ) := g1
  obtain ⟨eth, es1⟩ := Prod.mk.inj e2
  rw [eth, es1, hcur] at g2
  unfold NonDetE.catch at g2
  obtain ⟨⟨r, s2⟩, f1, f2⟩ := bind_mem g2
  obtain ⟨⟨f, ef⟩, S⟩ := handleVmFault_throws _ _ _ _ f1
  have er : r = .error f := ef
  rw [er] at f2
  exact σw_handleFault_unbound (S.heap.trans hk) f f2

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntryUser_integrity` is not vacuous** (module docstring). -/
theorem wit_user_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (n c : U64) (s : S) :
    witAagS.PolicyWf ∧ PasRefined witAagS σw ∧ (witAagS.subject, Auth.control, false) ∉ witAagS.policy ∧
      EntryIntegrityX (st := st) (A := A) witAagS (S3Ev.user n c) s σw := by
  haveI := O.hw
  refine ⟨witAagS_wf, witAagS_refined _, witAagS_nontrivial, ?_⟩
  exact kernelEntryUser_integrity (aag := witAagS) (Sg := (∅ : Set ObjRef)) trivial trivial trivial
    ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) n c s σw Fl4Proofs.P3.VirtWit10.nr_σ1Q (witAagS_refined _)
    (σw_faultPre O.clk) (σw_faultSig O.clk _)

open fl4_core Fl4Proofs.P1 in
/-- **`kernelEntryVmFault_integrity` is not vacuous** (same state and policy). -/
theorem wit_vmFault_integrity (O : OpaqueWX) {S : Type} {st : machine.Store S} [LawfulStore st] {A : Type} (ad c : U64)
    (ft : VMFaultType) (s : S) :
    witAagS.PolicyWf ∧ PasRefined witAagS σw ∧ (witAagS.subject, Auth.control, false) ∉ witAagS.policy ∧
      EntryIntegrityX (st := st) (A := A) witAagS (S3Ev.vmf ad c ft) s σw := by
  haveI := O.hw
  refine ⟨witAagS_wf, witAagS_refined _, witAagS_nontrivial, ?_⟩
  exact kernelEntryVmFault_integrity (aag := witAagS) (Sg := (∅ : Set ObjRef)) trivial trivial trivial
    ((Fl4Proofs.P3.VirtWit10.hvk_iff_agree_w).2 O.agree) ad c ft s σw Fl4Proofs.P3.VirtWit10.nr_σ1Q (witAagS_refined _)
    (σw_faultPre O.clk) (σw_vmFaultSig O.clk _)

end

end Fl4Proofs.P4
