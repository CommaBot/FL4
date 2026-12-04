/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **SetPriority of a queued or current thread at the record**
(`JStage3A.prioQ_stepA`): the ready-queue step of `dequeue` (`YieldQueueRelA`, heap kept), the `PRIO` word write of
`set_prio`, then `enqueue` and `reschedule_required` (heap kept, scheduler words), composed into one record step.

* `ipcRelsQueueA`: the endpoint, notification and reply relations across a ready-queue-only step (the first half of
  `consumedMidA`).
* `replyPrioA`: the reply relation across the `PRIO` word write.
* **`JStage3A.prioQ_stepA`**: the relations stage by stage (`ipcRelsQueueA`, `*.prioWrA`, `ipcRelsQueueA`), the words
  of the composite footprint (`MWrA` and the `PRIO` word) for `JStage3A.prioG_stepA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbPrioQInvA
import Fl4ProofsA64.P3.Stage3ScConsumedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem ipcRelsQueueA {s sq : S} {σ σq : State Unit}
    (SR : SchedSRN st Z m κ s σ) (hP : IPlacedA N Z.T E Rp Bf) (pl : IpcSchedPlacementA Z.th N E Rp Bf)
    (ep : EpStateRel Z.T E Rp Bf (L.mem s) σ) (nt : NtfnStateRel N Z.T (L.mem s) σ)
    (rp : ReplyStackRelA (L.mem s) Rp Z.C σ (scNameA m) stack)
    (wq : WritesIn st s sq (MWrA (st := st) Z m σ s)) (kq : σq.kheap = σ.kheap)
    (um : σq.machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    EpStateRel Z.T E Rp Bf (L.mem sq) σq ∧ NtfnStateRel N Z.T (L.mem sq) σq ∧
      ReplyStackRelA (L.mem sq) Rp Z.C σq (scNameA m) stack := by
  refine ⟨ep.frame hP.e (fun b hb hf => wq.mem_eq hb fun h => endpFootOffWrite SR pl hf h)
      ⟨fun _ _ h => by rw [kq]; exact h, fun _ x h => ⟨x, by rw [kq]; exact h, rfl⟩,
        fun _ y h => ⟨y, by rw [kq]; exact h, rfl, rfl, rfl, rfl, rfl⟩, um⟩,
    nt.frame hP.n (fun b hb hf => wq.mem_eq hb fun h => notifFootOffMWrA SR pl.notification hf h)
      ⟨fun _ _ h => by rw [kq]; exact h, fun _ y h => ⟨y, by rw [kq]; exact h, rfl, rfl, rfl⟩⟩, ?_⟩
  refine rp.frame (fun r hr => ?_) (fun _ _ y k h => ⟨y, k, by rw [kq]; exact h, rfl⟩)
    (fun r _ x' h => ⟨x', by rw [kq] at h; exact h, rfl⟩)
  have hr3 := hP.e.rep r hr
  have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem sq (wa r O) = L.mem s (wa r O) := by
    intro O hO
    have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine wq.mem_eq (by unfold Aligned; rw [hv]; omega) fun h => ?_
    exact otherWordOffMWrA SR (pl.reply r hr) (by omega) (by omega) h
  exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩

theorem replyPrioA {s : S} {σ : State Unit} {t v : U64} {y : Tcb} (ht : t ∈ Z.T) (hP : IPlacedA N Z.T E Rp Bf)
    (hy : σ.kheap (specPtr t) = some (.tcb y))
    (rp : ReplyStackRelA (L.mem s) Rp Z.C σ (scNameA m) stack) :
    ReplyStackRelA (L.mem (L.wr s (prioA t) v)) Rp Z.C (prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val))
      (scNameA m) stack := by
  have hta := hP.e.tcb t ht
  have aP := (a_prio hta).1
  have vP := val_prio hta
  have off : ∀ b : U64, Aligned b → b.val ≠ t.val + 3448 → L.mem (L.wr s (prioA t) v) b = L.mem s b :=
    fun b hb h => mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  refine rp.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, prioKeepA hy h (fun _ e => by cases e), rfl⟩)
    (fun r _ x' h => ⟨x', prioBackA h (fun _ e => by cases e), rfl⟩)
  have hr3 := hP.e.rep r hr
  have dis := hP.e.rt r hr t ht
  have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem (L.wr s (prioA t) v) (wa r O) = L.mem s (wa r O) := by
    intro O hO
    have hv' : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact off _ (by unfold Aligned; rw [hv']; omega) (by omega)
  exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩

set_option maxHeartbeats 4000000 in
/-- **SetPriority of a queued or current thread at the record** (module docstring). -/
theorem JStage3A.prioQ_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t v : U64} (ht : t ∈ Z.T) (hv : v.val < 256) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y))
    (hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4) (hnb : ∀ p, y.tcbState ≠ .blockedOnNotification p)
    {sd sr : S} {σd σr : State Unit} {Qd Qr : U64 → U64 → List U64}
    (Hd : SchedSRA st { Z with Q := Qd } m κ sd σd) (Fd : MFrA (st := st) Z m s sd σ σd)
    (eqd : σd = { σ with readyQueues := σd.readyQueues, schedulerAction := σd.schedulerAction })
    (hq0 : (L.mem sd (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (F2 : MFrA (st := st) { Z with Q := Qd } m (L.wr sd (prioA t) v) sr
      (prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val)) σr)
    (Hr : SchedSRA st { Z with Q := Qr } m κ sr σr)
    (eqr : σr = { prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val) with
      readyQueues := σr.readyQueues, schedulerAction := σr.schedulerAction })
    (LI : LoopInvA σr m n) (sv : SchedValidA σr)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac sr)
    (sysl : SysL st H Z.Cs OS ia ie sr) (symL : SymL st H Z.Cs sr)
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U sr)
    (j7 : J7A st (J7R2A st ar nA) Z H OS sr σr m) :
    JStage3A st AR { Z with Q := Qr } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) sr a σr m := by
  have kd : σd.kheap = σ.kheap := congrArg (fun z => z.kheap) eqd
  have hyd : σd.kheap (specPtr t) = some (.tcb y) := by rw [kd]; exact hy
  have hP := J.iplaced
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have aP : Aligned (prioA t) := (a_prio hta).1
  have vP := val_prio hta
  have um1 : σd.machineState.underlyingMemory = σ.machineState.underlyingMemory :=
    congrArg (fun z => z.machineState.underlyingMemory) eqd
  have kr : σr.kheap = (prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val)).kheap :=
    congrArg (fun z => z.kheap) eqr
  have um2 : σr.machineState.underlyingMemory =
      (prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val)).machineState.underlyingMemory :=
    congrArg (fun z => z.machineState.underlyingMemory) eqr
  -- the relations, stage by stage
  obtain ⟨ep1, nt1, rp1⟩ := ipcRelsQueueA J.sr.toSchedSRN hP J.ipcPlace J.ep J.ntfn J.reply Fd.wr kd um1
  have SR2 := Hd.prioWrA ht hyd hq0 hv
  have ep2 := EpStateRel.prioWrA ep1 hP.e ht hyd hv
  have nt2 := NtfnStateRel.prioWrA nt1 hP.n hP.e ht hyd hv
  have rp2 := replyPrioA (v := v) ht hP hyd rp1
  obtain ⟨ep3, nt3, rp3⟩ := ipcRelsQueueA SR2.toSchedSRN hP J.ipcPlace ep2 nt2 rp2 F2.wr kr um2
  -- the composite footprint
  have wp : WritesIn st sd (L.wr sd (prioA t) v) (fun b => b = prioA t) := writesIn_wr aP
  have SSz1 : SSzA σ (prioStateA σd (specPtr t) y (BitVec.ofNat 8 v.val)) :=
    Fd.sz.trans (fun p z k h => ⟨z, prioBackA h (fun _ c => by cases c)⟩)
  have wF : WritesIn st s sr (fun b => MWrA (st := st) Z m σ s b ∨ b = prioA t) :=
    (Fd.wr.trans (wp.trans F2.wr)).mono fun b hb =>
      hb.elim Or.inl fun h => h.elim Or.inr fun h2 => Or.inl (mwr_back rfl rfl SSz1 (wp.1.trans Fd.wr.1) h2)
  have wN : WritesIn st s sr (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wF.mono fun b hb => hb.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h =>
      Or.inl (Or.inl (Or.inr (Endp.tcbStepWA_of_off hP.e.tcb ht 3448 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by rw [h]; exact vP))))
  have tw : ∀ u ∈ Z.T, ∀ O : U64, (O.val < 224 ∨ O.val ∈ [3328, 3336, 3440, 3456, 3472, 3512, 3672]) → O.val % 8 = 0 →
      L.mem sr (wa u O) = L.mem s (wa u O) := fun u hu O h1 h2 => by
    have h1' : O.val < 224 ∨ O.val = 3328 ∨ O.val = 3336 ∨ O.val = 3440 ∨ O.val = 3456 ∨ O.val = 3472 ∨ O.val = 3512 ∨
        O.val = 3672 := by simpa using h1
    have hua : TcbAddr u := J.sr.core.tcbs u hu
    refine wF.mem_eq (field_aligned hua (by omega) h2) fun h => h.elim
      (tcbWordNotMWrA J.sr.toSchedSRN hu (by omega) (by omega) (by omega) (by omega) (by omega)) fun e => ?_
    have e' : (wa u O).val = t.val + 3448 := by rw [e]; exact vP
    rw [Notif.tfield_val hua (by omega)] at e'
    by_cases e2 : u = t
    · subst e2; omega
    · have := tcb_disj hP.e ht hu e2
      omega
  have key : ∀ q, σr.kheap q = if q = specPtr t then
      some (.tcb { y with tcbPriority := BitVec.ofNat 8 v.val }) else σ.kheap q := fun q => by
    rw [kr, prioKhA, kd]
  have eσ : σr = { prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) with
      readyQueues := σr.readyQueues, schedulerAction := σr.schedulerAction } :=
    eqr.trans (by rw [prioStateRq_congrA eqd])
  exact J.prioG_stepA (Q := Qr) ht hy hcq hnb key eσ wN tw bxi sysl symL userOK j7 Hr ep3 nt3 rp3 LI.sinv
    LI.sidle sv

end

end

end Fl4ProofsA64.P3
