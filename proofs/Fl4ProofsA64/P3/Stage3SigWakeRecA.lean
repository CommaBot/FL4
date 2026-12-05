/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **Notification send waking a waiter, at the record** (the footprint part).

The wake writes the notification's words, the state word and `Ep` links of the queued threads `Q` (`SigWrA`), the woken
head's badge register, and the scheduler words (`MWrA`). `JStage3TA.sigWk_stepNWA`: that write set is a
`SchedStepNWA` set; `JStage3TA.tcbWord_offWkA`: a TCB word at an offset none of these writes is off it.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.Stage3WakePInvA
import Fl4ProofsA64.P3.SendSignalDetA
import Fl4ProofsA64.P3.Stage3SigWakeFoot3A
import Fl4ProofsA64.P3.Stage3SigSchedValidA
import Fl4ProofsA64.P3.DelNtfnLoopFrA
import Fl4ProofsA64.P3.DelNtfnRecA
import Fl4ProofsA64.P3.Stage3WkKeepA
import Fl4ProofsA64.P3.Stage3WakeMsA
import Fl4ProofsA64.P3.Stage3EpWakeFrA
import Fl4ProofsA64.P3.Stage3WakeInvA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.Stage3SchedOpsTA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.Stage3SortA
import Fl4ProofsA64.P3.Stage3BodyCurA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  {Q : Set U64} {q d : U64} [J7PpA st J7]

/-- The wake's write set is a scheduler / IPC-object write set. -/
theorem JStage3BA.sigWk_stepNWA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) (hd : d ∈ Z.T) {b : U64}
    (h : (SigWrA Q q b ∨ b = badgeRegA d) ∨ MWrA (st := st) Z m σ s b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with (h | rfl) | h
  · exact J.sigW_stepNWA hq hQ (Or.inl h)
  · have hfit := (J.sr.core.tcbs d hd).fits
    have hv : ∀ K : U64, K.val < 4096 → (wa d K).val = d.val + K.val := fun K hK => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have key : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3664 → K.val ≠ 3672 →
        TcbStepWA Z.T (wa d K) := by
      intro K k1 k2 k3 k4
      have e1 := hv K k2
      refine ⟨d, hd, by omega, by omega, fun h => k3 ?_, fun h => k4 ?_⟩
      · have := congrArg (fun w : U64 => w.val) h
        simp only [e1, hv 3664#u64 (by simp)] at this
        simpa using this
      · unfold runVcpuA at h
        have := congrArg (fun w : U64 => w.val) h
        simp only [e1, hv 3672#u64 (by simp)] at this
        simpa using this
    refine Or.inl (Or.inr ?_)
    rw [badgeRegA_eq]
    exact key 256#u64 (by simp) (by simp) (by simp) (by simp)
  · exact J.sigW_stepNWA hq hQ (Or.inr h)

/-- `JStage3BA.sigWk_stepNWA` at `JStage3TA`. -/
theorem JStage3TA.sigWk_stepNWA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) (hd : d ∈ Z.T) {b : U64}
    (h : (SigWrA Q q b ∨ b = badgeRegA d) ∨ MWrA (st := st) Z m σ s b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b :=
  J.toBA.sigWk_stepNWA hq hQ hd h

/-- A TCB word at an offset the wake does not write. -/
theorem JStage3BA.tcbWord_offWkA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) (hd : d ∈ Z.T) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h8 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 256 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧
      K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ ((SigWrA Q q (wa t K) ∨ wa t K = badgeRegA d) ∨ MWrA (st := st) Z m σ s (wa t K)) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have htH : H t = some .tcb := by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  have other : ∀ u ∈ Z.T, ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa t K ≠ wa u K' := by
    intro u hu K' k1 k2 h
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, hv'] at h'
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT t).2 ht) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  rintro (((⟨h1, h2⟩ | ⟨u, hu, e⟩) | h) | h)
  · exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩
      (Or.inl ⟨q, hq, h1, by omega⟩)
  · have huT := hQ hu
    rcases e with e | e | e
    · rw [stA_eq] at e; exact other u huT _ (by simp) (by simpa using h8.1) e
    · exact other u huT 3496#u64 (by simp) (by simpa using h8.2.1) e
    · exact other u huT 3504#u64 (by simp) (by simpa using h8.2.2.1) e
  · rw [badgeRegA_eq] at h
    exact other d hd 256#u64 (by simp) (by simpa using h8.2.2.2.1) h
  · exact J.tcbWord_offMA ht hK ⟨h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2⟩ h

/-- `JStage3BA.tcbWord_offWkA` at `JStage3TA`. -/
theorem JStage3TA.tcbWord_offWkA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) (hd : d ∈ Z.T) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h8 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 256 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧
      K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ ((SigWrA Q q (wa t K) ∨ wa t K = badgeRegA d) ∨ MWrA (st := st) Z m σ s (wa t K)) :=
  J.toBA.tcbWord_offWkA hq hQ hd ht hK h8

/-- A reply object's words are not written by the wake. -/
theorem JStage3BA.reply_offWkA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) (hd : d ∈ Z.T) {r b : U64} (hr : r ∈ Rp)
    (lo : r.val ≤ b.val) (hi : b.val < r.val + 32) :
    ¬ ((SigWrA Q q b ∨ b = badgeRegA d) ∨ MWrA (st := st) Z m σ s b) := by
  rintro ((h | h) | h)
  · exact J.reply_offFinA hq hQ hr lo hi (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hw : IpcObjWA N E Rp b := Or.inr (Or.inr ⟨r, hr, lo, hi⟩)
    have hfit := (J.sr.core.tcbs d hd).fits
    have dH : H d = some .tcb := by
      have : d ∈ H.tcbs := by rw [J.tcbs]; exact hd
      exact this
    have g : (256#u64).val = 256 := by simp
    have hv : (wa d 256#u64).val = d.val + 256 := by rw [wa_valm, g]; exact Nat.mod_eq_of_lt (by omega)
    rw [h, badgeRegA_eq] at hw
    exact J.ipc_off_hobjA (v := d) (kv := .tcb) dH (by simp)
      ⟨by rw [hv]; omega, by rw [hv]; simp only [HKind.bits]; omega⟩ hw
  · exact (replyWordOffSchedA J.sr.toSchedSRN J.ipcPlace hr lo hi).2 h

/-- `JStage3BA.reply_offWkA` at `JStage3TA`. -/
theorem JStage3TA.reply_offWkA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) (hd : d ∈ Z.T) {r b : U64} (hr : r ∈ Rp)
    (lo : r.val ≤ b.val) (hi : b.val < r.val + 32) :
    ¬ ((SigWrA Q q b ∨ b = badgeRegA d) ∨ MWrA (st := st) Z m σ s b) :=
  J.toBA.reply_offWkA hq hQ hd hr lo hi

/-- **The donation clause at the record** under `numNodes = 1`: the notification's SC (if any) is a related SC, and
its core and the current core are both `0`. -/
theorem JStage3BA.donLocal_single
    (T : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1) {p : U64} (hp : p ∈ N) :
    DonLocalA (st := st) Z.C s p := by
  intro sc e h0
  have hnH : p ∈ H.ntfns := T.utIpc.ntfn p hp
  have nsc := T.blkA.2.2.1.2.2.nsc p hnH
  have e' : L.mem s (ntfnScA p) = sc := e
  have hs := nsc (by rw [e']; exact h0)
  rw [e', T.scs] at hs
  refine ⟨hs.1, ?_⟩
  have c1 := T.sr.scCore sc hs.1
  have c2 := T.scCpu sc hs.1
  have c3 := hCs _ T.j.1.sch.cpuCs
  apply UScalar.eq_of_val_eq
  rw [c1]
  omega

/-- `JStage3BA.donLocal_single` at `JStage3TA`. -/
theorem JStage3TA.donLocal_single
    (T : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1) {p : U64} (hp : p ∈ N) :
    DonLocalA (st := st) Z.C s p :=
  T.toBA.donLocal_single hCs h1 hp

/-- **`r.2 = a` of the wake tail** at the MCS scheduler relation (`wake_tail_frameA`). -/
theorem wakeTailArchA {ar : machine.Arch A} {Z : XSetsA} {m : McState} {κ : U64 → U64} {N : Set U64}
    (hc : m.curCore < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄) :
    ∀ s (a : A) (σ : State Unit) (t n : U64) (x : Tcb), NtfnStateRel N Z.T (L.mem s) σ →
      IpcSchedRelA st Z m κ s σ → t ∈ Z.T → n ∈ N → σ.kheap (specPtr t) = some (.tcb x) →
      x.tcbState = .running → NotQueued σ (specPtr t) → L.mem s (affA t) = L.cpu s →
      DonLocalA (st := st) Z.C s n → rustWakeTail st ar s a t n ⦃ r => r.2 = a ⦄ := by
  rintro s a σ t n x hRel ⟨Q, R, H⟩ ht hn hk hrun hq hon hd
  have hr : ∀ y, σ.kheap (specPtr t) = some (.tcb y) → runnable y.tcbState = true := by
    intro y hy
    rw [hk] at hy
    cases hy
    rw [hrun]
    rfl
  refine WP.spec_mono (wake_tail_frameA H a (hmb a) ht hon (notifScWord hn hRel H.inv hc)
    (fun _ ht' _ hx => (hRel.at_tcb ht' hx).st) hq.1 hq.2 hr hd) ?_
  rintro r ⟨har, -⟩
  exact har

/-! ## The spec chain of a wake -/

section spec
variable {np dsp : ObjRef} {x' : Notification} {xd : Tcb} {b : Word} {σ σ' σ3 : State Unit}

/-- **The wake's spec chain**: the dequeue, the state write and the badge write, then the tail, which keeps `WkKeepA`. -/
theorem wake_chainA (hkd : σ.kheap dsp = some (.tcb xd)) (hnd : np ≠ dsp)
    (hm : ((), σ') ∈ (specWake dsp np b (updK σ np (.notification x'))).1) :
    ∃ σ3 : State Unit, WkKeepA σ3 σ' ∧
      σ3.kheap = Function.update (Function.update σ.kheap np (some (.notification x'))) dsp
        (some (.tcb (setReg { xd with tcbState := .running } badge_register b))) ∧
      σ3.machineState = σ.machineState := by
  have hk1 : (updK σ np (.notification x')).kheap dsp = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hnd.symm]; exact hkd
  rw [specWake_eq hk1] at hm
  exact ⟨_, specWakeTail_wkA dsp np _ ((), σ') hm, by simp only [updK_kheap, stsAct_kheap, Function.update_idem],
    by unfold stsAct; split_ifs <;> rfl⟩

end spec

section derived
variable {np dsp : ObjRef} {x x' : Notification} {xd : Tcb} {b : Word} {σ σ' σ3 : State Unit}

/-- **What the wake keeps of the TCBs, endpoints and replies** (`WakeKeepA`), from the chain. -/
theorem wake_wakeKeepA (hkn : σ.kheap np = some (.notification x)) (hkd : σ.kheap dsp = some (.tcb xd))
    (h3 : σ3.kheap = Function.update (Function.update σ.kheap np (some (.notification x'))) dsp
      (some (.tcb (setReg { xd with tcbState := .running } badge_register b))))
    (hms : σ3.machineState = σ.machineState) (hW : WkKeepA σ3 σ') : WakeKeepA σ σ' dsp := by
  have k3 : ∀ q, q ≠ np → q ≠ dsp → σ3.kheap q = σ.kheap q := fun q h1 h2 => by
    rw [h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have kd : σ3.kheap dsp = some (.tcb (setReg { xd with tcbState := .running } badge_register b)) := by
    rw [h3, Function.update_self]
  have ne_np : ∀ q ko, σ.kheap q = some ko → (∀ y, ko ≠ .notification y) → q ≠ np := fun q ko h hn e => by
    rw [e, hkn] at h; exact hn x (Option.some.inj h).symm
  have ne_d : ∀ q ko, σ.kheap q = some ko → (∀ y, ko ≠ .tcb y) → q ≠ dsp := fun q ko h hn e => by
    rw [e, hkd] at h; exact hn xd (Option.some.inj h).symm
  refine ⟨fun q y h => ?_, fun q y h => ?_, fun q xq h => ?_, ?_⟩
  · exact hW.2.1 q _ (by rw [k3 q (ne_np q _ h fun _ e => by cases e) (ne_d q _ h fun _ e => by cases e)]; exact h)
      (fun _ _ e => by cases e) (fun _ e => by cases e)
  · exact hW.2.1 q _ (by rw [k3 q (ne_np q _ h fun _ e => by cases e) (ne_d q _ h fun _ e => by cases e)]; exact h)
      (fun _ _ e => by cases e) (fun _ e => by cases e)
  · have a := ne_np q _ h (fun _ e => by cases e)
    by_cases e : q = dsp
    · subst e
      have hxq : xq = xd := by rw [hkd] at h; exact (KernelObject.tcb.inj (Option.some.inj h)).symm
      subst hxq
      obtain ⟨y, hy, ey⟩ := hW.2.2.2.1 q _ kd
      refine ⟨y, hy, (congrArg Tcb.tcbFault ey).trans rfl, (congrArg Tcb.tcbBoundNotification ey).trans rfl,
        (congrArg Tcb.tcbPriority ey).trans rfl, (congrArg Tcb.tcbIpcframe ey).trans rfl,
        (congrArg Tcb.tcbIpcBuffer ey).trans rfl, fun hne => absurd rfl hne, fun _ => ⟨fun r hr => ?_, ?_⟩⟩
      · exact (congrArg (fun t : Tcb => t.tcbArch.tcbContext.userRegs r) ey).trans
          (by simp [setReg, setRegUc, archTcbContextSet, archTcbContextGet, Function.update_of_ne hr])
      · exact (congrArg Tcb.tcbState ey).trans rfl
    · obtain ⟨y, hy, ey⟩ := hW.2.2.2.1 q xq (by rw [k3 q a e]; exact h)
      exact ⟨y, hy, by rw [ey] <;> rfl, by rw [ey] <;> rfl, by rw [ey] <;> rfl, by rw [ey] <;> rfl, by rw [ey] <;> rfl,
        fun _ => ⟨by rw [ey] <;> rfl, by rw [ey] <;> rfl⟩, fun h' => absurd h' e⟩
  · exact hW.2.2.2.2.2.2.trans (congrArg (fun ms : MachineState => ms.underlyingMemory) hms)

/-- The notification after the dequeue keeps a queue's other members as a sublist. -/
theorem afterDequeue_sub (x : Notification) (d : U64) :
    (afterDequeue x d).ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue := by
  have hs : (Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x)).Sublist x.ntfnObj.ntfnQueue :=
    by unfold Fl4SpecA64.removeAll; exact List.filter_sublist
  unfold afterDequeue Fl4SpecA64.ntfnObjUpdate
  cases hrm : Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) with
  | nil => simp [hrm, Fl4SpecA64.Ntfn.ntfnQueue]
  | cons a l =>
    rw [hrm] at hs
    simpa [hrm, Fl4SpecA64.Ntfn.ntfnQueue] using hs

/-- A queued member other than the head is still queued after the dequeue. -/
theorem afterDequeue_mem {x : Notification} {d t : U64} {q : List ObjRef} (hw : x.ntfnObj = .waitingNtfn q)
    (hm : specPtr t ∈ q) (hne : specPtr t ≠ specPtr d) :
    ∃ q', (afterDequeue x d).ntfnObj = .waitingNtfn q' ∧ specPtr t ∈ q' := by
  have hmem : specPtr t ∈ Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) := by
    unfold Fl4SpecA64.removeAll
    refine List.mem_filter.2 ⟨?_, by simpa using fun e => hne e.symm⟩
    show specPtr t ∈ x.ntfnObj.ntfnQueue
    rw [hw]; exact hm
  unfold afterDequeue Fl4SpecA64.ntfnObjUpdate
  cases hrm : Fl4SpecA64.removeAll (specPtr d) (Fl4SpecA64.ntfnQueueOf x) with
  | nil => rw [hrm] at hmem; cases hmem
  | cons a l => rw [hrm] at hmem; exact ⟨a :: l, by simp [hrm], hmem⟩

/-- **The wake keeps `NtfnSpecKeepA`** (`mcp`, yield-to, SC reply stacks and yield-from). -/
theorem wake_ntfnSpecKeepA (hkn : σ.kheap np = some (.notification x)) (hkd : σ.kheap dsp = some (.tcb xd))
    (hnd : np ≠ dsp)
    (h3 : σ3.kheap = Function.update (Function.update σ.kheap np (some (.notification x'))) dsp
      (some (.tcb (setReg { xd with tcbState := .running } badge_register b)))) (hW : WkKeepA σ3 σ') :
    NtfnSpecKeepA σ σ' := by
  have k1 : NtfnSpecKeepA σ { σ with kheap := Function.update σ.kheap np (some (.notification x')) } :=
    NtfnSpecKeepA.of_upd hkn rfl ⟨_, rfl⟩
  have hq : ({ σ with kheap := Function.update σ.kheap np (some (.notification x')) } : State Unit).kheap dsp =
      some (.tcb xd) := by
    show Function.update σ.kheap np _ dsp = _
    rw [Function.update_of_ne hnd.symm]; exact hkd
  have k2 : NtfnSpecKeepA { σ with kheap := Function.update σ.kheap np (some (.notification x')) } σ3 :=
    NtfnSpecKeepA.of_upd (q := dsp) hq h3 ⟨_, rfl, rfl, rfl, rfl⟩
  exact (k1.trans k2).trans hW.1

instance (t n : ObjRef) (b : Badge) : Sched.QInst (specWake t n b) :=
  ⟨by unfold specWake specWakeTail ifSporadicCurScTestRefillUnblockCheck; qpres⟩

/-- **The wake's queue ingredients** (`QKeepA`): the dequeue shrinks the notification's queue to a sublist, and the
wake itself (`specWake`) keeps the queue ingredients (`QInst`). -/
theorem wake_qKeepA {np dsp : ObjRef} {x x' : Notification} {b : Word} {σ σ' : State Unit}
    (hkn : σ.kheap np = some (.notification x)) (hsub : x'.ntfnObj.ntfnQueue.Sublist x.ntfnObj.ntfnQueue)
    (hm : ((), σ') ∈ (specWake dsp np b (updK σ np (.notification x'))).1) : QKeepA σ σ' :=
  (QKeepA.upd hkn (QObjA.ofNtfn hsub)).trans (Sched.qk_of hm)

/-- An object that is neither a TCB, an SC nor the notification survives the wake. -/
theorem wake_kept (hkn : σ.kheap np = some (.notification x)) (hnd : np ≠ dsp)
    (h3 : σ3.kheap = Function.update (Function.update σ.kheap np (some (.notification x'))) dsp
      (some (.tcb (setReg { xd with tcbState := .running } badge_register b)))) (hW : WkKeepA σ3 σ')
    {q : ObjRef} (hq : q ≠ np) (hqd : q ≠ dsp) {ko : KernelObject} (h : σ.kheap q = some ko)
    (ht : ∀ y, ko ≠ .tcb y) (hs : ∀ sc k, ko ≠ .schedContext sc k) : σ'.kheap q = some ko := by
  have : σ3.kheap q = σ.kheap q := by rw [h3, Function.update_of_ne hqd, Function.update_of_ne hq]
  exact hW.2.1 q ko (by rw [this]; exact h) hs ht

/-- The notification after the wake. -/
theorem wake_np (hnd : np ≠ dsp)
    (h3 : σ3.kheap = Function.update (Function.update σ.kheap np (some (.notification x'))) dsp
      (some (.tcb (setReg { xd with tcbState := .running } badge_register b)))) (hW : WkKeepA σ3 σ') :
    σ'.kheap np = some (.notification x') := by
  have : σ3.kheap np = some (.notification x') := by
    rw [h3, Function.update_of_ne hnd, Function.update_self]
  exact hW.2.1 np _ this (fun _ _ e => by cases e) (fun _ e => by cases e)

end derived

theorem sufficient_of_rrokA {y : SchedContext} (h : RRokA y) : refillSufficient 0 (refillHd y) = true := by
  unfold refillSufficient refillCapacity
  have h0 : ¬ (refillHd y).rAmount < 0 := by rw [BitVec.lt_def]; simp
  simp only [h0, ↓reduceIte, decide_eq_true_eq]
  have e : (refillHd y).rAmount - 0 = (refillHd y).rAmount := by bv_omega
  rw [e]; exact h.2.2

section recA
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`RqDomPrio` at the record**: a ready-queue member sits in the queue of its own domain and priority. -/
theorem JStage3A.rqDomPrio
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m) :
    RqDomPrio σ := by
  intro f d p x hx hm
  by_cases hd : d = 0
  · subst hd
    have hlt : p.toNat < 256 := p.isLt
    let pp : U64 := ⟨BitVec.ofNat 64 p.toNat⟩
    have hpp : pp.val = p.toNat := by
      show (BitVec.ofNat 64 p.toNat).toNat = p.toNat
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hrq := J.sr.rest.rq pp (by rw [hpp]; exact hlt)
    have e8 : BitVec.ofNat 8 pp.val = p := by
      rw [hpp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    rw [e8] at hrq
    rw [hrq] at hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    have hcpu := J.sr.sch.cpuCs
    have hq := J.sr.core.inQ _ hcpu pp (by rw [hpp]; exact hlt) u hu
    have huT := J.sr.core.memT hcpu (by rw [hpp]; exact hlt) hu
    obtain ⟨x', hx', hdom, -, hpr⟩ := J.sr.rest.prio u huT
    rw [hx] at hx'
    have := KernelObject.tcb.inj (Option.some.inj hx')
    subst this
    refine ⟨hdom.symm, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [← hpr, hq.2, hpp]
  · have := J.sr.rest.rqDom d p hd
    rw [this] at hm
    cases hm

/-- **A notification's wait queue is blocked on it** (`SigQ`). -/
theorem JStage3A.sigQ
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p : U64} (hp : p ∈ N) : SigQ (specPtr p) σ := by
  intro x q t hk hw ht
  have hx := J.ntfn.at_ntfn hp hk
  have hobj := hx.obj
  rw [hw] at hobj
  obtain ⟨-, xs, -, rfl, hQ, hB⟩ := hobj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have huT := hQ.mem u hu
  obtain ⟨xd, hkd, -⟩ := J.ntfn.tcb u huT
  refine ⟨xd, hkd, ?_⟩
  have h6 := (hB u hu).1
  have hst := (J.ntfn.at_tcb huT hkd).st
  rw [h6] at hst
  obtain ⟨m0, hm0⟩ := tsCode_six' hst.symm
  have hb := (J.ntfn.at_tcb huT hkd).blk m0 hm0
  have hbu := (hB u hu).2
  rw [hm0]
  congr 1
  rw [← hb, hbu]

end recA

section recB
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- A notification's SC has a sufficient head refill (`ntfnIdle` / `ntfnIdleOf`, then `refills` / `rr`). -/
theorem JStage3A.ntfnScSufA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {q : ObjRef} {x : Notification} (hk : σ.kheap q = some (.notification x)) {sc : ObjRef} (hsc : x.ntfnSc = some sc)
    {y : SchedContext} {k : Nat} (hy : σ.kheap sc = some (.schedContext y k)) (ha : scActive y = true) :
    refillSufficient 0 (refillHd y) = true := by
  by_cases per : y.scPeriod = 0
  · have NI : NotIdleScA m sc := ⟨fun e => J.sr.inv.ntfnIdle q x hk (e ▸ hsc),
      fun c hc e => J.sr.inv.ntfnIdleOf q x hk c hc (e ▸ hsc)⟩
    exact sufficient_of_rrokA ((J.sr.inv.rr _ y k hy ha per).2 NI)
  · exact sufficient_of_refOKA (J.sr.inv.refills _ y k hy ha per)

/-- **`send_signal` waking the head of a waiting notification, at the record** (module docstring of
`P3/Stage3SigWakeFootA`, `P3/Stage3SigWakeRecA`). -/
theorem JStage3A.sigWaiting_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {q : List ObjRef} (hw : x.ntfnObj = .waitingNtfn q) (badge : U64) :
    notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧
      ∃ σ', sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), σ')}, False) ∧
        BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ∧ RunVcpuInv st Z.T r.1 ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ σ'.machineState = σ.machineState ∧
        (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
          Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.1 →
          J7A st (J7R2A st ar nA) Z H OS r.1 σ' m →
          ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar nA)) r.1 a σ' m) ⦄ := by
  have T := J.toBA
  have hP := J.iplaced
  have hc := T.curCore_lt hCs
  obtain ⟨hH, hO, -⟩ := T.schedOpsA (ar := ar) hc hmb hmax htu
  have hF := T.schedFootNA (ar := ar) hc hmb
  have hdl := T.donLocal_single hCs h1 hp
  have hon : ∀ d ∈ Z.T, specPtr d ∈ q → L.mem s (affA d) = L.cpu s := fun d hd _ => T.onCore_single hCs h1 hd
  have hAr := wakeTailArchA (st := st) (ar := ar) (Z := Z) (m := m) (κ := κ) (N := N) hc hmb
  have pH : H p = some .ntfn := J.utIpc.ntfn p hp
  have pNt : p ∈ H.ntfns := pH
  have rv1 : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
  have blk := Fl4ProofsA64.P1.notification.send_signal.tinv0 (ar := ar) hA s a p badge (BXI.blk J.sys.ent.bxi) pNt pH rv1
  have rvi := Fl4ProofsA64.P1.notification.send_signal.rvi (ar := ar) hA s a p badge (BXI.blk J.sys.ent.bxi) pNt pH rv1
  let Q : Set U64 := {w | w ∈ Z.T ∧ specPtr w ∈ q}
  have hQ : Q ⊆ Z.T := fun _ h => h.1
  have body := send_signal_waitingW hH hO hF hP.n hAr s a σ J.ntfn T.ipcSchedA hp hk hw badge hon hdl (Q := Q)
    (fun w hw hq => ⟨hw, hq⟩)
  refine WP.spec_mono (WP.spec_and (WP.spec_and body blk) rvi) ?_
  rintro r ⟨⟨⟨har, hnf, σ', hm0, Rn, SR', d, hdT, rest, hq, fp, hmw⟩, blk'⟩, rv'⟩
  have hdQ : d ∈ Q := ⟨hdT, by rw [hq]; simp⟩
  obtain ⟨xd, hkd, -⟩ := J.ntfn.tcb d hdT
  have hnd : specPtr p ≠ specPtr d := fun e => by rw [e, hkd] at hk; cases hk
  obtain ⟨σ3, hW, h3, hms⟩ := wake_chainA hkd hnd hmw
  have WK := wake_wakeKeepA hk hkd h3 hms hW
  have NK := wake_ntfnSpecKeepA hk hkd hnd h3 hW
  have QK := wake_qKeepA hk (afterDequeue_sub x d) hmw
  have F : SchedFrameA σ σ' :=
    (inferInstance : SPresInst (sendSignal (Z := Unit) (specPtr p) badge.bv)).pres σ ((), σ') hm0
  have wk : WritesIn st s r.1 (fun b => (SigWrA Q p b ∨ b = badgeRegA d) ∨ MWrA (st := st) Z m σ s b) := fp
  have w : WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    wk.mono fun _ h => T.sigWk_stepNWA hp hQ hdT h
  refine ⟨har, σ', Det.sendSignal_singletonA hnf hm0, blk', J.tcbs ▸ rv', w, wake_msA hkd hnd hmw,
    fun sysl symL userOK j7 => ?_⟩
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 256 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧
        K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem r.1 (wa t K) = L.mem s (wa t K) :=
    fun t ht K k1 k2 k3 => wk.mem_eq (field_aligned (J.sr.core.tcbs t ht) k1 k2) (T.tcbWord_offWkA hp hQ hdT ht k1 k3)
  obtain ⟨Q', R', H3⟩ := SR'
  -- the endpoint relation
  have hQb : ∀ w ∈ Q, w ∈ Z.T ∧ L.mem s (tBlockA w) = p := by
    intro w hwQ
    obtain ⟨hwT, hwq⟩ := hwQ
    have hobj := (J.ntfn.at_ntfn hp hk).obj
    rw [hw] at hobj
    obtain ⟨-, xs, -, hxs, -, hB⟩ := hobj
    rw [hxs] at hwq
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 hwq
    have e : y = w := specPtr_inj ey
    subst e
    exact ⟨hwT, (hB y hy).2⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem r.1) σ' :=
    EpStateRel.frameW J.ep hP hp hQb hdQ
      (fun b hb hf hn hbd => wk.mem_eq hb fun h =>
        h.elim (fun h1 => h1.elim hn hbd) (endpFootOffWrite J.sr.toSchedSRN J.ipcPlace hf))
      (fun t ht z hz => (Rn.at_tcb ht hz).st) (fun z hz => (Rn.at_tcb hdT hz).badge) WK
  have reply : ReplyStackRelA (L.mem r.1) Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.ntfnFr NK fun r' hr' => ?_
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r' hr'
    have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem r.1 (wa r' o) = L.mem s (wa r' o) := by
      intro o o1 o2
      have v : (wa r' o).val = r'.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine wk.mem_eq ?_ (T.reply_offWkA hp hQ hdT hr' (by omega) (by omega))
      show (wa r' o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
  have K : IpcKeepA σ σ' := by
    refine ⟨fun t xq h => ?_, fun p0 y k h => ?_, fun p0 y' k' h => ?_⟩
    · obtain ⟨y, hy, f1, -, -, f4, f5, -, -⟩ := WK.tcb t xq h
      obtain ⟨y2, hy2, m1, m2⟩ := NK.tcb h
      rw [hy] at hy2
      cases hy2
      exact ⟨_, hy, f1, f4, f5, m1, m2.1, m2.2⟩
    · obtain ⟨z, hz, -, k2⟩ := NK.sc h
      exact ⟨z, k, hz, k2⟩
    · obtain ⟨z, hz, -, k2⟩ := NK.sc_back h
      exact ⟨z, k', hz, k2⟩
  -- the spec invariants
  have hL : SPairA σ m n := ⟨J.sinv, J.sidle⟩
  have R1 : RefK σ (updK σ (specPtr p) (.notification (afterDequeue x d))) := by
    refine ⟨rfl, fun q' => ?_, fun g => g.updNs _ _ (fun _ _ e => by cases e)⟩
    show RefObjA (σ.kheap q') (Function.update σ.kheap (specPtr p) _ q')
    by_cases e : q' = specPtr p
    · subst e; rw [Function.update_self, hk]; exact .ntfn _ _
    · rw [Function.update_of_ne e]; exact .same _
  have hL1 := hL.refK R1
  have hkn1 : (updK σ (specPtr p) (.notification (afterDequeue x d))).kheap (specPtr p) =
      some (.notification (afterDequeue x d)) := by simp
  have hkd1 : (updK σ (specPtr p) (.notification (afterDequeue x d))).kheap (specPtr d) = some (.tcb xd) := by
    rw [updK_kheap, Function.update_of_ne hnd.symm]; exact hkd
  have hsc : ∀ sc, (afterDequeue x d).ntfnSc = some sc → sc ≠ idleScPtr := fun sc h e => by
    subst e
    exact J.sr.inv.ntfnIdle (specPtr p) x hk h
  have hxd : ∃ o, xd.tcbState = .blockedOnNotification o := by
    have hobj := (J.ntfn.at_ntfn hp hk).obj
    rw [hw] at hobj
    obtain ⟨-, xs, -, hxs, -, hB⟩ := hobj
    have hdq : specPtr d ∈ q := by rw [hq]; simp
    rw [hxs] at hdq
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 hdq
    have e : y = d := specPtr_inj ey
    subst e
    have h6 := (hB y hy).1
    have hst := (J.ntfn.at_tcb hdT hkd).st
    rw [h6] at hst
    exact tsCode_six' hst.symm
  have hsuf1 : (afterDequeue x d).ntfnSc =
        some (updK σ (specPtr p) (.notification (afterDequeue x d))).curSc → ∀ z k,
      (updK σ (specPtr p) (.notification (afterDequeue x d))).kheap
        (updK σ (specPtr p) (.notification (afterDequeue x d))).curSc = some (.schedContext z k) →
      z.scTcb = none → scActive z = true → refillSufficient 0 (refillHd z) = true := fun e y k hy _ ha => by
    change Function.update σ.kheap (specPtr p) _ σ.curSc = _ at hy
    by_cases ec : σ.curSc = specPtr p
    · rw [ec, Function.update_self] at hy; cases hy
    · rw [Function.update_of_ne ec] at hy
      exact J.ntfnScSufA hk e hy ha
  have tidle : specPtr d ≠ (updK σ (specPtr p) (.notification (afterDequeue x d))).idleThread := fun e => by
    obtain ⟨z, hz, hz'⟩ := hL1.sinv.idleTcb
    rw [← e, hkd1] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    obtain ⟨o, ho⟩ := hxd
    rw [ho] at hz'
    cases hz'
  have tidles : ∀ c < n, m.idleThreadOf c ≠ specPtr d := fun c hc e => by
    obtain ⟨z, hz, hz'⟩ := hL1.sidle.f3 c hc
    rw [e, hkd1] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    obtain ⟨o, ho⟩ := hxd
    rw [ho] at hz'
    cases hz'
  have hrun : runnable xd.tcbState = false := by
    obtain ⟨o, ho⟩ := hxd
    rw [ho]; rfl
  have hfn : xd.tcbFault = none := FaultStOkA.none hL1.sinv.faultSt hkd1 (by
    obtain ⟨o, ho⟩ := hxd
    rw [ho]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h)
  have hdom : xd.tcbDomain = σ.curDomain := by
    obtain ⟨x', hx', e0, -⟩ := J.sr.rest.prio d hdT
    rw [hkd] at hx'
    have := KernelObject.tcb.inj (Option.some.inj hx')
    subst this
    rw [e0, J.sr.rest.curDom.1]
  have hLoop := hL1.wake hkn1 hsc hkd1 hrun hfn tidle tidles hdom badge.bv hsuf1 hmw
  -- blocked queues
  have bq : BlkQueuedA Z.T E N (L.mem r.1) σ' := by
    refine ⟨fun t ht y h e hb => ?_, fun t ht y h q' hb => ?_⟩
    · obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb t ht
      obtain ⟨y0, hy0, -, -, -, -, -, hne, heq⟩ := WK.tcb _ x0 hx0
      rw [h] at hy0
      cases hy0
      by_cases ed : specPtr t = specPtr d
      · rw [(heq ed).2] at hb
        simp [Fl4SpecA64.epBlocked] at hb
      · have hs := (hne ed).2
        obtain ⟨c, z, hz, hm⟩ := J.blkQ.ep t ht x0 hx0 e (by rw [← hs]; exact hb)
        refine ⟨by rw [Notif.tBlockA_eq, tw t ht 3336#u64 (by simp) (by simp) (by simp)]; exact c,
          z, WK.ep _ _ hz, hm⟩
    · obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb t ht
      obtain ⟨y0, hy0, -, -, -, -, -, hne, heq⟩ := WK.tcb _ x0 hx0
      rw [h] at hy0
      cases hy0
      by_cases ed : specPtr t = specPtr d
      · rw [(heq ed).2] at hb
        cases hb
      · have hs := (hne ed).2
        obtain ⟨c, z, l, hz, hl, hm⟩ := J.blkQ.ntfn t ht x0 hx0 q' (by rw [← hs]; exact hb)
        have tb : L.mem r.1 (tBlockA t) = L.mem s (tBlockA t) := by
          rw [Notif.tBlockA_eq]; exact tw t ht 3336#u64 (by simp) (by simp) (by simp)
        by_cases eq : q' = specPtr p
        · subst eq
          rw [hk] at hz
          cases hz
          rw [hw] at hl
          cases hl
          obtain ⟨q2, hq2, hm2⟩ := afterDequeue_mem hw hm ed
          exact ⟨by rw [tb]; exact c, afterDequeue x d, q2, wake_np hnd h3 hW, hq2, hm2⟩
        · have hnt : q' ≠ specPtr d := fun e' => by rw [e', hkd] at hz; cases hz
          exact ⟨by rw [tb]; exact c, z, l,
            wake_kept hk hnd h3 hW eq hnt hz (fun _ e => by cases e) (fun _ _ e => by cases e), hl, hm⟩
  -- F8
  have sv : SchedValidA σ' := by
    have hI := SchedValidA.toFIA J.schedValid
    have hid : IdleSt σ := fun x0 hx0 => by
      obtain ⟨x1, hx1, hs⟩ := J.sinv.idleTcb
      rw [hx1] at hx0
      cases hx0
      exact hs
    have := sendSignal_fia (specPtr p) badge.bv σ σ ⟨rfl, hI, J.rqDomPrio, hid, J.sigQ hp⟩ ((), σ') hm0
    exact SchedValidB.toA this.1.1 this.1.2
  refine ⟨Q', R', ?_⟩
  exact J.of_ipcStepA (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) w F.1 F.2.1 QK F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 H3 ep Rn reply K
    (fun t ht O h h8 => tw t ht O (by omega) h8 (by omega)) hLoop.sinv hLoop.sidle (J.tcbs ▸ rv') bq sv

end recB

section armA
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **Notification send waking a waiter, at a syscall entry**: `decode_invocation` on a Notification send cap naming a
notification with a waiting queue (module docstring). -/
theorem JSyscallA.signalWaitingA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    {q : List ObjRef} (hw : x.ntfnObj = .waitingNtfn q) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      (FIA σ1 ∧ RqDomPrio σ1 ∧ IdleSt σ1 ∧ SigQ (specPtr p) σ1) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  have body := J1.sigWaiting_stepA hA hCs h1 hmb hmax htu hp hk1 hw badge
  obtain ⟨⟨s2, a2⟩, eb, ha2, σ2, hs2, blk', rv', -, -, K⟩ := exists_of_specA body
  have hm2 : ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1 := by
    rw [hs2]; exact Set.mem_singleton _
  simp only at ha2 eb
  have ha2' : a = a2 := ha2.symm
  subst ha2'
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeNotification_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, hst]
    rw [show notification.send_signal st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a p badge = ok (s2, a)
      from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := F
  obtain ⟨Q, Rl, J2⟩ := K sysl symL userOK j7
  have hid1 : IdleSt σ1 := fun x0 hx0 => by
    obtain ⟨x1, hx1, hs1⟩ := J1.sinv.idleTcb
    rw [hx1] at hx0; cases hx0; exact hs1
  exact ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, hm2, hdec,
    ⟨Sched.SchedValidA.toFIA J1.schedValid, J1.rqDomPrio, hid1, J1.sigQ hp⟩, Q, Rl, J2⟩

end armA

end

end

end Fl4ProofsA64.P3
