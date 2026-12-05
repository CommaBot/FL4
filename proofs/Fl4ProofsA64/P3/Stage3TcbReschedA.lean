/-
P3 (aarch64, A64-P3 setipcbuf2): **`reschedule_required` of the current thread with no switch pending, at the record**
(`JStage3A.reschedSelf_stepA`): concretely one word, `SCHED_ACTION := CHOOSE_NEW`; in the spec
`schedulerAction := chooseNewThread`. The record step is `JStage3A.prioG_stepA` at the thread's own priority.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbTlsSelfA
import Fl4ProofsA64.P3.Stage3TcbPrioA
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

set_option maxHeartbeats 4000000 in
/-- **`reschedule_required` with no switch pending, at the record** (module docstring). -/
theorem JStage3A.reschedSelf_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (nsw : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    ∃ s' σ', sched.reschedule_required st s = ok s' ∧ L.curW s' = L.curW s ∧
      rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) ∧
      σ' = { σ with schedulerAction := .chooseNewThread } ∧
      WritesIn st s s' (SWrA (st := st) Z s) ∧
      (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' σ' m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m) := by
  set s' := L.wr s (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) 1#u64 with hs'
  set σ' : State Unit := { σ with schedulerAction := .chooseNewThread } with hσ'
  have hP := J.iplaced
  have ht : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with htdef
  have hcur : σ.curThread = specPtr t := J.sr.sch.curThread
  have heq : sched.reschedule_required st s = ok s' := by
    have h01 : L.actionW s = 0#u64 ∨ L.actionW s = 1#u64 := by
      by_cases e0 : L.actionW s = 0#u64
      · exact Or.inl e0
      by_cases e1 : L.actionW s = 1#u64
      · exact Or.inr e1
      exact absurd (by rw [J.sr.sch.act]; simp [actOfA, e0, e1]) (nsw (specPtr (L.actionW s)))
    rcases h01 with e0 | e1
    · exact eq_of_spec_fd (sched.reschedule_required.resume (st := st) s e0)
    · refine eq_of_spec_fd ?_
      unfold sched.reschedule_required
      refine WP.spec_bind (sched.action.spec s) ?_
      rintro i rfl
      rw [if_pos (bne_iff_ne.2 (by rw [e1, resume_valSc]; simp)), if_neg (by rw [e1, choose_valSc]; simp), bind_ok]
      refine WP.spec_mono (sched.set_action.spec s _) ?_
      rintro s1 rfl
      simp [hs', sched.ACTION_CHOOSE_NEW]
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have R := sched.reschedule_required.blk (st := st) s (BXI.blk J.sys.ent.bxi)
    rw [heq, WP.spec_ok] at R
    exact R.1
  have W : WritesIn st s s' (SWrA (st := st) Z s) := J.sr.toSchedSRN.act_wr 1#u64
  have SR : SchedSRA st Z m κ s' σ' := J.sr.set_action 1#u64 (by simp [actOfA]) (fun u h => by cases h)
  have hno : NodePlaced st Z.T s (L.cpu s) := J.sr.core.nodes _ J.sr.sch.cpuCs
  have c0 : layout.node.SCHED_ACTION.val < 4288 := by simp [layout.node.SCHED_ACTION]
  have hcurW : L.curW s' = L.curW s := by
    have e := SR.sch.curThread.symm.trans (show σ'.curThread = specPtr t from hcur)
    exact specPtr_inj e
  have hres : rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) := rescheduleRequired_noswitchA nsw
  refine ⟨s', σ', heq, hcurW, hres, rfl, W, fun sysl symL userOK j7 => ?_⟩
  have hT : TcbPlaced Z.T := hP.e.tcb
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 => by
      have hua := hT u hu
      exact mem_wr_ne' (nodeAt_aligned hno c0 (by simp [layout.node.SCHED_ACTION])) (field_aligned hua h1 h2)
        (node_ne_field hno c0 hu hua h1)
  obtain ⟨y, hy, -⟩ := J.mcp t ht
  obtain ⟨x, hx, hst⟩ := sact.f2
  rw [hcur, hy] at hx
  cases hx
  have hcq : tsCode y.tcbState ≠ 3 ∧ tsCode y.tcbState ≠ 4 := by
    rcases hst with h | h | h | h <;> rw [h] <;> simp [Notif.tsCode]
  have hnb : ∀ p, y.tcbState ≠ .blockedOnNotification p := fun p h => by
    rcases hst with e | e | e | e <;> rw [e] at h <;> cases h
  -- the relations across the action word
  have F : SchedFrameA σ σ' := SchedFrameA.of_eq (σ := σ) (σ' := σ') rfl rfl rfl rfl rfl rfl rfl rfl
  have feE : Endp.FootEq Z.T E Rp Bf (L.mem s) (L.mem s') := by
    intro b hb hf
    exact W.mem_eq hb (fun h => endpFootOffWrite J.sr.toSchedSRN J.ipcPlace hf (Or.inr h))
  have kvE : Endp.KView σ σ' :=
    ⟨fun q z h => h, fun q z h => ⟨z, h, rfl⟩, fun q z h => ⟨z, h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' := J.ep.frame hP.e feE kvE
  have feN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := by
    intro b hb hf
    exact W.mem_eq hb (fun h => notifFootOffMWrA J.sr.toSchedSRN J.ipcPlace.notification hf (Or.inr h))
  have kvN : Notif.KView σ σ' := ⟨fun q z h => h, fun q z h => ⟨z, h, rfl, rfl, rfl⟩⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' := J.ntfn.frame hP.n feN kvN
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, h, rfl⟩) (fun r _ x' h => ⟨x', h, rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa r O) := by unfold Aligned; rw [hv]; omega
      refine W.mem_eq hal fun hb => ?_
      exact otherWordOffMWrA J.sr.toSchedSRN (J.ipcPlace.reply r hr) (by omega) (by omega) (Or.inr hb)
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have L1 : LoopInvA σ' m n := (show LoopInvA σ m n from ⟨J.sinv, J.sidle, sact⟩).reschedule
    (r := ((), σ')) (by rw [hres]; exact Set.mem_singleton _)
  have sv : SchedValidA σ' :=
    ⟨fun d p u hm => J.schedValid.rq d p u hm, fun e1 _ => by exfalso; revert e1; simp [hσ'],
      fun u x sc e1 e2 e3 => J.schedValid.blk u x sc e1 e2 e3, fun u hu => J.schedValid.rls u hu⟩
  set v : U64 := ⟨y.tcbPriority.setWidth 64⟩ with hv
  have hp : (BitVec.ofNat 8 v.val : Priority) = y.tcbPriority := by
    apply BitVec.eq_of_toNat_eq
    have h8 : y.tcbPriority.toNat < 256 := y.tcbPriority.isLt
    show (BitVec.ofNat 8 (y.tcbPriority.setWidth 64).toNat).toNat = y.tcbPriority.toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  have ey : ({ y with tcbPriority := BitVec.ofNat 8 v.val } : Tcb) = y := by rw [hp]
  have key : ∀ q, σ'.kheap q =
      if q = specPtr t then some (.tcb { y with tcbPriority := BitVec.ofNat 8 v.val }) else σ.kheap q := by
    intro q
    rw [ey]
    split
    · rename_i e; rw [e]; exact hy
    · rfl
  have eσ : σ' = { prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) with
      readyQueues := σ'.readyQueues, schedulerAction := σ'.schedulerAction } := by
    have e : prioStateA σ (specPtr t) y (BitVec.ofNat 8 v.val) = σ := by
      unfold prioStateA updKSc
      rw [ey, ← hy, Function.update_eq_self]
    rw [e]
  have h := JStage3A.prioG_stepA (J := J) (t := t) (v := v) ht hy hcq hnb (s' := s') (σ' := σ') (Q := Z.Q) key eσ
    (W.mono fun _ hb => Or.inl (Or.inl (Or.inl (Or.inr hb))))
    (fun u hu O h1 h2 => tw u hu O (by
      rcases h1 with h1 | h1
      · omega
      · simp at h1; omega) h2)
    (BlkOK.bxi blk') sysl symL userOK j7 SR ep ntfn reply L1.sinv L1.sidle sv
  exact h

end

end

end Fl4ProofsA64.P3
