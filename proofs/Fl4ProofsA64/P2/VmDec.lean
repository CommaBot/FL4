/-
# P2 (AArch64): the VM-fault local path's declines, `PathObl.dec_alt` (#110, Part A step 3)

AArch64's own proof, over `VmPre` / `VmRd` (`P2/VmPre.lean`, `P2/VmRd.lean`), `AgreeRun` and the guard
lemmas of `P2/AccessLeaf.lean` / `P2/AccessSched.lean`:

* `tr_bind_same`, `tr_ite`: moving a run to another store along a bind / an `if`;
* `faultTailG_fst`: the fast path's tail, when it returns, accepts; **`fault_fst_of_checks`**: a fast path
  whose checks (`FaultChecks`) hold accepts;
* **`vm_fault_dec_gs'`**, **`vm_local_dec_gs'`**: a declined run on `st` runs the same on any store answering
  as `st` on `R` (`GRd`) and writing as `st` on `W` (`GWr`), `R` holding the words `VmRd` names after
  `update_timestamp` and the queue head's `REPLY_OBJ` / `IN_QUEUES` (`HeadRd`), `W` the two timestamp words;
  `vm_fault_dec_gs` / `vm_local_dec_gs`: the same with every handler's two words in `R` (`HeadRd.of_all`);
  `VmRd.triv`;
* `vm_local_inv`: what a run of the body did up to `fastpath_vm.vm_fault`;
* **`vm_checks_back`**: checks passing at a state `Agr` on `R` with `X` pass at `X` (`VmRd R T X`); the racy
  `REPLY_OBJ` read is covered since an accepted `schedulable_here` checked the handler is homed here, and
  its `AFFINITY` is a gate word of `R`;
* **`vm_alt_not_acc`**: a run that declines at the entry state declines at every alternative;
* `own_far`, **`stepOK_node`**: a write of this core's node word keeps `own` and is `StepOK`;
* **`vm_dec_alt`**: `PathObl.dec_alt` for `syscall.handle_vm_fault_local` with `VmRS` / `VmDS`, `Acc` the
  accepted flag, `OwnMap.own` / `cls` / `ko`, user words `K.user`.

Premises: `VmPre`'s, and as hypotheses `MasksWr` [P] (`P2/E2E.lean`), `RegionOK` [J], `UserOK` [J]
(`P2/E2E.lean`), a total Arch instance (`P0.ArchTotal`, as `vm_total`).
-/
import Fl4ProofsA64.P2.VmRd
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InNode InW fld TcbSlot RegionOK GateField TimerField GField
  tcbOwner)

/-! ## Moving a run along a bind or an `if` -/

theorem tr_bind_same {α β : Type _} {m : Result α} {k k' : α → Result β} {y : β}
    (h2 : ∀ x, m = ok x → k x = ok y → k' x = ok y) : Std.bind m k = ok y → Std.bind m k' = ok y := by
  intro h
  obtain ⟨x, hx, hk⟩ := bind_eq_ok h
  rw [hx, bind_ok]; exact h2 x hx hk

theorem tr_ite {β : Type _} {c : Prop} [Decidable c] {x z x' z' : Result β} {y : β}
    (h1 : c → x = ok y → x' = ok y) (h2 : ¬ c → z = ok y → z' = ok y) :
    (if c then x else z) = ok y → (if c then x' else z') = ok y := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h1 hc
  · rw [if_neg hc, if_neg hc]; exact h2 hc

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

theorem ep_head_ok (X : S) (p : U64) : obj.Ep.head st p X = ok (L.mem X (epHeadA p)) := by
  unfold obj.Ep.head epHeadA; simp only [lift, bind_ok, L.read_eq]

theorem consumed_ok (X : S) : sched.consumed st X = ok (L.mem X (cnA (L := L) X)) := by
  unfold sched.consumed; rw [L.cur_cpu_eq]; simp only [bind_ok]; exact node_get_ok X _ _

/-! ## Accepting fast paths -/

theorem faultTailG_fst {X : S} {a : A} {t : obj.Tcb} {f : error.Fault} {ty ptr badge d r0 : U64}
    {r : Bool × S × A} (h : faultTailG st ar X a t f ty ptr badge d r0 = ok r) : r.1 = true := by
  unfold faultTailG at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  rw [← ok_inj_ff h]

/-- **A fault fast path whose checks hold accepts.** -/
theorem fault_fst_of_checks {X : S} {a : A} {t : obj.Tcb} {f : error.Fault} {ty ptr badge dest rr : U64}
    {r0 : Bool × S × A} (C : FaultChecks st X t ptr badge dest rr) (h : fastFaultG st ar X a t f ty = ok r0) :
    r0.1 = true := by
  obtain ⟨sl, x, y, g, gr, hsl, hcap, hg⟩ := C.cap
  obtain ⟨d, p, hd, hp, hhp⟩ := C.prio
  unfold fastFaultG at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  rw [C.act] at hi; rw [← ok_inj_ff hi] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨sl', hsl', h⟩ := bind_eq_ok h
  rw [hsl] at hsl'; rw [← ok_inj_ff hsl'] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  rw [hcap] at hc; rw [← ok_inj_ff hc] at h
  try dsimp only at h
  have key : ∀ {m : Result (Bool × S × A)},
      (do
        let i1 ← obj.Ep.state st ptr X
        if i1 != obj.EP_RECV then ok (false, X, a)
        else
          let i2 ← obj.Ep.head st ptr X
          let i3 ← obj.Tcb.reply_obj st i2 X
          if i3 = 0#u64 then ok (false, X, a)
          else
            let b ← fastpath.schedulable_here st X i2
            if b then
              let i4 ← vcpu.bound st X i2
              if i4 != 0#u64 then ok (false, X, a)
              else
                let i5 ← sched.cur_domain st X
                let i6 ← obj.Tcb.prio st i2 X
                let b1 ← sched.is_highest_prio st X i5 i6
                if b1 then faultTailG st ar X a t f ty ptr badge i2 i3 else ok (false, X, a)
            else ok (false, X, a)) = m → m = ok r0 → r0.1 = true := by
    intro m e hm
    rw [← e] at hm
    obtain ⟨i1, hi1, hm⟩ := bind_eq_ok hm
    rw [C.ep] at hi1; rw [← ok_inj_ff hi1] at hm
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨i2, hi2, hm⟩ := bind_eq_ok hm
    rw [C.head] at hi2; rw [← ok_inj_ff hi2] at hm
    obtain ⟨i3, hi3, hm⟩ := bind_eq_ok hm
    rw [C.reply] at hi3; rw [← ok_inj_ff hi3, if_neg C.r0] at hm
    obtain ⟨b, hb, hm⟩ := bind_eq_ok hm
    rw [C.here] at hb; rw [← ok_inj_ff hb, if_pos rfl] at hm
    obtain ⟨iv, hiv, hm⟩ := bind_eq_ok hm
    rw [C.vcpu] at hiv; rw [← ok_inj_ff hiv] at hm
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨i4, hi4, hm⟩ := bind_eq_ok hm
    rw [hd] at hi4; rw [← ok_inj_ff hi4] at hm
    obtain ⟨i5, hi5, hm⟩ := bind_eq_ok hm
    rw [hp] at hi5; rw [← ok_inj_ff hi5] at hm
    obtain ⟨b1, hb1, hm⟩ := bind_eq_ok hm
    rw [hhp] at hb1; rw [← ok_inj_ff hb1, if_pos rfl] at hm
    exact faultTailG_fst hm
  by_cases hg' : g = true
  · rw [if_pos hg'] at h; exact key rfl h
  · rw [if_neg hg', if_pos (hg.resolve_left hg')] at h; exact key rfl h

/-! ## Declined runs on another store -/

section walk
variable {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

/-- The words of the head of the handler endpoint's receive queue the fast path reads at `X`: its `REPLY_OBJ`,
and its `IN_QUEUES` (`schedulable_here`). -/
def HeadRd (R : U64 → Prop) (X : S) : Prop :=
  ∀ sl ptr badge x y g gr, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    obj.Slot.cap st sl X = ok (capability.Cap.Endpoint ptr badge x y g gr) → L.epState X ptr = obj.EP_RECV →
    R (replyA (L.mem X (epHeadA ptr))) ∧ R (inqA (L.mem X (epHeadA ptr)))

theorem HeadRd.of_all {R' : U64 → Prop} {X : S} (D : VmRd (st := st) R' T X)
    (hfor : ∀ d ∈ T, R' (replyA d) ∧ R' (inqA d)) : HeadRd (st := st) R' X :=
  fun sl ptr badge x y g gr hsl hcap hst => hfor _ ((D.ep sl ptr badge x y g gr hsl hcap).2.2 hst)

/-- **A fast path runs the same on `gS`** (`R` holding `VmRd`'s words and the queue head's `REPLY_OBJ` /
`IN_QUEUES`, `HeadRd`) when its tail `faultTailG`, reached with the checks `FaultChecks` passed, does
(`htail`; a declined run never reaches it). -/
theorem vm_fault_gs_of {X : S} {a : A} {f : error.Fault} {r : Bool × S × A}
    (D : VmRd (st := st) R T X) (hH : HeadRd (st := st) R X)
    (htail : ∀ ptr badge d rr, FaultChecks st X (L.curW X) ptr badge d rr →
      faultTailG st ar X a (L.curW X) f fl4_abi.consts.fault.VMFault ptr badge d rr = ok r →
      faultTailG gS ar X a (L.curW X) f fl4_abi.consts.fault.VMFault ptr badge d rr = ok r)
    (h : fastpath_vm.vm_fault st ar X a (L.curW X) f = ok r) :
    fastpath_vm.vm_fault gS ar X a (L.curW X) f = ok r := by
  have nd := D.nd
  change fastFaultG st ar X a (L.curW X) f fl4_abi.consts.fault.VMFault = ok r at h
  show fastFaultG gS ar X a (L.curW X) f fl4_abi.consts.fault.VMFault = ok r
  unfold fastFaultG at h ⊢
  revert h
  rw [sched.action.guard (gS := gS) X (nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))]
  refine tr_bind_same (fun i0 ei0 => ?_)
  refine tr_ite (fun _ h' => h') (fun hi0 => ?_)
  have hact : sched.action st X = ok sched.ACTION_RESUME_CURRENT := by
    rw [ei0, Classical.not_not.mp (fun h => hi0 (bne_iff_ne.mpr h))]
  refine tr_bind_same (fun sl hsl => ?_)
  rw [obj.Slot.cap.guard (gS := gS) sl X (D.fh sl hsl).1 (D.fh sl hsl).2]
  refine tr_bind_same (fun c hc => ?_)
  cases c
  case Endpoint ptr badge x y g gr =>
    obtain ⟨hs, hh, hd⟩ := D.ep sl ptr badge x y g gr hsl hc
    refine tr_ite (fun hg1 => ?_) (fun hg1 => tr_ite (fun hg2 => ?_) (fun _ h' => h'))
    all_goals
      have hgg : g = true ∨ gr = true := by first | exact Or.inl hg1 | exact Or.inr hg2
      rw [obj.Ep.state.guard (gS := gS) ptr X hs]
      refine tr_bind_same (fun i1 ei1 => ?_)
      refine tr_ite (fun _ h' => h') (fun hne => ?_)
      have e1 : i1 = obj.EP_RECV := Classical.not_not.mp (fun h => hne (bne_iff_ne.mpr h))
      have hst : L.epState X ptr = obj.EP_RECV := by
        rw [← e1]; exact ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec X ptr)).symm.trans ei1)
      rw [obj.Ep.head.guard (gS := gS) ptr X hh]
      refine tr_bind_same (fun d ed => ?_)
      have e2 : d = L.mem X (epHeadA ptr) := ok_inj_ff (ed.symm.trans (ep_head_ok X ptr))
      have hdT : d ∈ T := by rw [e2]; exact hd hst
      have hfd : R (replyA d) ∧ R (inqA d) := by rw [e2]; exact hH sl ptr badge x y g gr hsl hc hst
      rw [obj.Tcb.reply_obj.guard (gS := gS) d X hfd.1]
      refine tr_bind_same (fun i3 ei3 => ?_)
      refine tr_ite (fun _ h' => h') (fun hi3 => ?_)
      rw [fastpath.schedulable_here.guard (gS := gS) X d
        (nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
        (nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]))
        (nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) D.td D.rs
        (D.ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
        (D.ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]))
        (D.gate d hdT 3520#u64 (by simp) (by simp) (by simp) (by simp [GateField]))
        (D.gate d hdT 3432#u64 (by simp) (by simp) (by simp) (by simp [GateField]))
        (D.gate d hdT 3464#u64 (by simp) (by simp) (by simp) (by simp [GateField])) hfd.2]
      refine tr_bind_same (fun b eb => ?_)
      refine tr_ite (fun hb => ?_) (fun _ h' => h')
      rw [vcpu.bound.guard (gS := gS) X d (D.gate d hdT 3664#u64 (by simp) (by simp) (by simp) (by simp [GateField]))]
      refine tr_bind_same (fun iv eiv => ?_)
      refine tr_ite (fun _ h' => h') (fun hiv => ?_)
      rw [sched.cur_domain.guard (gS := gS) X (D.ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])),
        obj.Tcb.prio.guard (gS := gS) d X (D.gate d hdT 3448#u64 (by simp) (by simp) (by simp) (by simp [GateField]))]
      refine tr_bind_same (fun dm edm => ?_)
      refine tr_bind_same (fun pr epr => ?_)
      rw [sched.is_highest_prio.guard (gS := gS) X _ _ ⟨nd l1Off (by simp [l1Off]) (by simp [l1Off]),
        fun inv hinv => nd _ (by simp only [w64_val]; omega) (by simp only [w64_val]; omega)⟩]
      refine tr_bind_same (fun b1 eb1 => ?_)
      refine tr_ite (fun hb1 hk => htail ptr badge d i3 ?_ hk) (fun _ h' => h')
      refine ⟨hact, ⟨sl, x, y, g, gr, hsl, hc, hgg⟩, ?_, ed, ei3, hi3, by rw [eb, hb], ?_, ⟨dm, pr, edm, epr, by rw [eb1, hb1]⟩⟩
      · rw [ei1, e1]
      · rw [eiv, Classical.not_not.mp (fun h => hiv (bne_iff_ne.mpr h))]
  all_goals exact fun h' => h'

/-- **A declined fast path runs the same on `gS`** (`vm_fault_gs_of`: a declined run never reaches its
tail). -/
theorem vm_fault_dec_gs' {X : S} {a : A} {f : error.Fault} {r : Bool × S × A}
    (D : VmRd (st := st) R T X) (hH : HeadRd (st := st) R X)
    (h : fastpath_vm.vm_fault st ar X a (L.curW X) f = ok r) (hn : r.1 ≠ true) :
    fastpath_vm.vm_fault gS ar X a (L.curW X) f = ok r :=
  vm_fault_gs_of D hH (fun _ _ _ _ _ hk => absurd (faultTailG_fst hk) hn) h

/-- `vm_fault_dec_gs'` with every handler's `REPLY_OBJ` / `IN_QUEUES` in `R`. -/
theorem vm_fault_dec_gs {X : S} {a : A} {f : error.Fault} {r : Bool × S × A}
    (D : VmRd (st := st) R T X) (hfor : ∀ d ∈ T, R (replyA d) ∧ R (inqA d))
    (h : fastpath_vm.vm_fault st ar X a (L.curW X) f = ok r) (hn : r.1 ≠ true) :
    fastpath_vm.vm_fault gS ar X a (L.curW X) f = ok r :=
  vm_fault_dec_gs' D (HeadRd.of_all D hfor) h hn

/-- **The VM-fault local path runs the same on `gS`**: the timestamp words, then `VmRd` and `HeadRd`
after `update_timestamp`, when the fast path's tail does (`hfin`, as `vm_fault_gs_of`'s `htail`). -/
theorem vm_local_gs_of {X : S} {a : A} {addr code : U64} {r : Bool × S × A}
    (hct : R (ctA (L := L) X)) (hwct : W (ctA (L := L) X)) (hcn : R (cnA (L := L) X))
    (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → VmRd (st := st) R T X1)
    (hH : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → HeadRd (st := st) R X1)
    (hfin : ∀ X1 a1 f, sched.update_timestamp st ar X a = ok (X1, a1) →
      (∃ ins, f = error.Fault.VmFault addr code ins) → ∀ ptr badge d rr,
      FaultChecks st X1 (L.curW X1) ptr badge d rr →
      faultTailG st ar X1 a1 (L.curW X1) f fl4_abi.consts.fault.VMFault ptr badge d rr = ok r →
      faultTailG gS ar X1 a1 (L.curW X1) f fl4_abi.consts.fault.VMFault ptr badge d rr = ok r)
    (h : syscall.handle_vm_fault_local st ar X a addr code = ok r) :
    syscall.handle_vm_fault_local gS ar X a addr code = ok r := by
  unfold syscall.handle_vm_fault_local at h ⊢
  revert h
  refine tr_ite (fun _ h' => h') (fun _ => ?_)
  rw [sched.update_timestamp.guard (gS := gS) ar X a hct hwct hcn hwcn]
  refine tr_bind_same (fun y eu => ?_)
  obtain ⟨X1, a1⟩ := y
  have D := hmid X1 a1 eu
  have hH1 := hH X1 a1 eu
  try simp only [uncurry_apply_pair]
  rw [sched.cur_sc.guard (gS := gS) X1 (D.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]))]
  refine tr_bind_same (fun csc ecsc => ?_)
  rw [sched.consumed.guard (gS := gS) X1 (D.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
  refine tr_bind_same (fun i _ => ?_)
  have e1 : csc = L.cscW X1 := ok_inj_ff (ecsc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec X1)))
  subst e1
  rw [sporadic.sufficient.guard (gS := gS) ar X1 a1 _ _ D.suf]
  refine tr_bind_same (fun b _ => ?_)
  refine tr_ite (fun _ => ?_) (fun _ h' => h')
  rw [sched.cur_thread.guard (gS := gS) X1 (D.nd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))]
  refine tr_bind_same (fun t et => ?_)
  have e2 : t = L.curW X1 := ok_inj_ff (et.symm.trans (eq_of_spec_fd (sched.cur_thread.spec X1)))
  subst e2
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun _ _ => ?_)
  refine tr_bind_same (fun f ef => ?_)
  have hf : ∃ ins, f = error.Fault.VmFault addr code ins := by
    unfold vspace.vm_fault at ef; exact ⟨_, (ok_inj_ff ef).symm⟩
  exact fun h' => vm_fault_gs_of D hH1 (hfin X1 a1 f eu hf) h'

/-- **A declined VM-fault local path runs the same on `gS`** (`vm_local_gs_of`). -/
theorem vm_local_dec_gs' {X : S} {a : A} {addr code : U64} {r : Bool × S × A}
    (hct : R (ctA (L := L) X)) (hwct : W (ctA (L := L) X)) (hcn : R (cnA (L := L) X))
    (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → VmRd (st := st) R T X1)
    (hH : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → HeadRd (st := st) R X1)
    (h : syscall.handle_vm_fault_local st ar X a addr code = ok r) (hn : r.1 ≠ true) :
    syscall.handle_vm_fault_local gS ar X a addr code = ok r :=
  vm_local_gs_of hct hwct hcn hwcn hmid hH (fun _ _ _ _ _ _ _ _ _ _ hk => absurd (faultTailG_fst hk) hn) h

/-- `vm_local_dec_gs'` with every handler's `REPLY_OBJ` / `IN_QUEUES` in `R`. -/
theorem vm_local_dec_gs {X : S} {a : A} {addr code : U64} {r : Bool × S × A}
    (hct : R (ctA (L := L) X)) (hwct : W (ctA (L := L) X)) (hcn : R (cnA (L := L) X))
    (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → VmRd (st := st) R T X1)
    (hfor : ∀ d ∈ T, R (replyA d) ∧ R (inqA d))
    (h : syscall.handle_vm_fault_local st ar X a addr code = ok r) (hn : r.1 ≠ true) :
    syscall.handle_vm_fault_local gS ar X a addr code = ok r :=
  vm_local_dec_gs' hct hwct hcn hwcn hmid (fun X1 a1 eu => HeadRd.of_all (hmid X1 a1 eu) hfor) h hn

end walk

/-- `VmRd` for the whole memory. -/
theorem VmRd.triv (X : S) : VmRd (st := st) (fun _ => True) Set.univ X :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩,
    fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial, fun _ => trivial⟩, fun _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ => trivial, fun _ => trivial, fun _ => ⟨trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial⟩⟩

/-! ## A run of the body, and checks moved back from an alternative -/

/-- What a run of the body did up to `fastpath_vm.vm_fault`. -/
theorem vm_local_inv {X0 : S} {a : A} {addr code : U64} {r : Bool × S × A}
    (h : syscall.handle_vm_fault_local st ar X0 a addr code = ok r) :
    ∃ X a1 b, sched.update_timestamp st ar X0 a = ok (X, a1) ∧
      sporadic.sufficient st ar X a1 (L.cscW X) (L.mem X (cnA (L := L) X)) = ok b ∧
      (b = false → r = (false, X, a1)) ∧
      (b = true → ∃ i1 i2 f, code >>> 26#i32 = ok i1 ∧ lift (i1 &&& 63#u64) = ok i2 ∧
        vspace.vm_fault addr code (i2 = 32#u64) = ok f ∧
        fastpath_vm.vm_fault st ar X a1 (L.curW X) f = ok r) := by
  unfold syscall.handle_vm_fault_local at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨X, a1⟩, e1, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨csc, ecsc, h⟩ := bind_eq_ok h
  obtain ⟨c, ec, h⟩ := bind_eq_ok h
  obtain ⟨b, eb, h⟩ := bind_eq_ok h
  have e2 : csc = L.cscW X := ok_inj_ff (ecsc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec X)))
  have e3 : c = L.mem X (cnA (L := L) X) := ok_inj_ff (ec.symm.trans (consumed_ok X))
  subst e2 e3
  refine ⟨X, a1, b, e1, eb, fun hb => ?_, fun hb => ?_⟩
  · subst hb; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact (ok_inj_ff h).symm
  · subst hb; simp only [↓reduceIte] at h
    obtain ⟨t, et, h⟩ := bind_eq_ok h
    have e4 : t = L.curW X := ok_inj_ff (et.symm.trans (eq_of_spec_fd (sched.cur_thread.spec X)))
    subst e4
    obtain ⟨i1, ei1, h⟩ := bind_eq_ok h
    obtain ⟨i2, ei2, h⟩ := bind_eq_ok h
    obtain ⟨f, ef, h⟩ := bind_eq_ok h
    exact ⟨i1, i2, f, ei1, ei2, ef, h⟩

/-- **Checks passing at a state equal on `R` pass at `X`.** -/
theorem vm_checks_back (hmk : E2E.MasksWr st) {R : U64 → Prop} (hRa : ∀ b, R b → Aligned b) (ar : machine.Arch A) (a : A)
    {X X' : S} (D : VmRd (st := st) R T X) (G : Agr st R X X') {ptr badge dest rr : U64}
    (C : FaultChecks st X' (L.curW X) ptr badge dest rr) : FaultChecks st X (L.curW X) ptr badge dest rr := by
  have nodeEq : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem X' (L.nodeAt X' (L.cpu X') o) = L.mem X (L.nodeAt X (L.cpu X) o) := fun o ho h8 => by
    rw [G.node]; exact G.mem _ (D.nd o ho h8)
  obtain ⟨sl, x, y, g, gr, hsl, hcap, hg⟩ := C.cap
  have hfh := D.fh sl hsl
  have ecap : obj.Slot.cap st sl X' = obj.Slot.cap st sl X := by
    unfold obj.Slot.cap; rw [L.read_pair_eq, L.read_pair_eq, G.mem _ hfh.1, G.mem _ hfh.2]
  rw [ecap] at hcap
  obtain ⟨hs, hh, hd⟩ := D.ep sl ptr _ _ _ _ _ hsl hcap
  have hep' := C.ep
  rw [eq_of_spec_fd (obj.Ep.state.spec X' ptr)] at hep'
  have hst : L.epState X ptr = obj.EP_RECV := by
    have e := ok_inj_ff hep'
    unfold LawfulStore.epState at e ⊢; rw [G.mem _ hs] at e; exact e
  have hhd' := C.head
  rw [ep_head_ok, G.mem _ hh] at hhd'
  have edest : L.mem X (epHeadA ptr) = dest := ok_inj_ff hhd'
  have hdT : dest ∈ T := edest ▸ hd hst
  have HF := here_facts (L := L) C.here
  have raff := D.gate dest hdT 3520#u64 (by simp) (by simp) (by simp) (by simp [GateField])
  have haff : L.mem X (affA dest) = L.cpu X := by
    have e : L.mem X' (affA dest) = L.mem X (affA dest) := G.mem _ raff
    rw [← e, HF.aff, G.cpu]
  have hhome := fun (off : U64) (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h8 : off.val % 8 = 0)
    (hg : ¬ GateField off.val) (htm : ¬ TimerField off.val) (hG : ¬ GField off.val) =>
      D.home dest hdT haff off h1 h2 h8 hg htm hG
  have hrep : R (replyA dest) :=
    hhome 3360#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
  have hiq : R (inqA dest) :=
    hhome 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
  obtain ⟨d, p, hd', hp', hhp'⟩ := C.prio
  refine ⟨?_, ⟨sl, x, y, g, gr, hsl, hcap, hg⟩, ?_, ?_, ?_, C.r0, ?_, ?_, ⟨d, p, ?_, ?_, ?_⟩⟩
  · have e := C.act
    rw [eq_of_spec_fd (sched.action.spec X')] at e
    rw [eq_of_spec_fd (sched.action.spec X)]
    unfold LawfulStore.actionW at e ⊢
    rw [nodeEq _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])] at e
    exact e
  · rw [eq_of_spec_fd (obj.Ep.state.spec X ptr), hst]
  · rw [ep_head_ok, edest]
  · have e := C.reply
    rw [eq_of_spec_fd (obj.Tcb.reply_obj.spec X' dest), G.mem _ hrep] at e
    rw [eq_of_spec_fd (obj.Tcb.reply_obj.spec X dest)]; exact e
  · obtain ⟨v, ev, -⟩ := spec_ex_fd (P0.fastpath.schedulable_here.p0 st X dest L.total)
    have e := read_congr (ar := ar) (a := a) hmk hRa (G := fun m Y => fastpath.schedulable_here m Y dest)
      (fun m Y => PathObl.R.fastpath.schedulable_here_eq m ar dest Y a) (PathObl.R.fastpath.schedulable_here_nz dest)
      (fastpath.schedulable_here.guard X dest
        (D.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
        (D.nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]))
        (D.nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) D.td D.rs
        (D.ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
        (D.ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])) raff
        (D.gate dest hdT 3432#u64 (by simp) (by simp) (by simp) (by simp [GateField]))
        (D.gate dest hdT 3464#u64 (by simp) (by simp) (by simp) (by simp [GateField])) hiq) ev G
    have ev' := ok_inj_ff (C.here.symm.trans e)
    rw [ev, ← ev']
  · have e := C.vcpu
    have rv := D.gate dest hdT 3664#u64 (by simp) (by simp) (by simp) (by simp [GateField])
    rw [eq_of_spec_fd (vcpu.bound.spec X' dest), G.mem (core.num.U64.wrapping_add dest 3664#u64) rv] at e
    rw [eq_of_spec_fd (vcpu.bound.spec X dest)]; exact e
  · have rc := D.ks layout.ks.CUR_DOMAIN (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN])
    rw [cur_domain_ok] at hd'
    rw [cur_domain_ok]
    rw [G.ksb, G.mem _ rc] at hd'
    exact hd'
  · have rp := D.gate dest hdT 3448#u64 (by simp) (by simp) (by simp) (by simp [GateField])
    rw [eq_of_spec_fd (obj.Tcb.prio.spec X' dest), G.mem (prioA dest) rp] at hp'
    rw [eq_of_spec_fd (obj.Tcb.prio.spec X dest)]; exact hp'
  · obtain ⟨v, ev, -⟩ := spec_ex_fd (P0.sched.is_highest_prio.p0 st X d p L.total)
    have e := read_congr (ar := ar) (a := a) hmk hRa (G := fun m Y => sched.is_highest_prio m Y d p)
      (fun m Y => PathObl.R.sched.is_highest_prio_eq m ar d p Y a) (PathObl.R.sched.is_highest_prio_nz d p)
      (sched.is_highest_prio.guard X d p ⟨D.nd l1Off (by simp [l1Off]) (by simp [l1Off]),
        fun inv hinv => D.nd _ (by simp only [w64_val]; omega) (by simp only [w64_val]; omega)⟩) ev G
    have ev' := ok_inj_ff (hhp'.symm.trans e)
    rw [ev, ← ev']

/-- **A run that declines at the entry state declines at every state equal to it on `VmRS`.** -/
theorem vm_alt_not_acc (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) {s : S}
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {s' : S} {a : A} {addr code : U64}
    {r r' : Bool × S × A} (G : Agr st (VmRS (st := st) K Locks s) s s')
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 ≠ true)
    (h' : syscall.handle_vm_fault_local st ar s' a addr code = ok r') : r'.1 ≠ true := by
  intro hr'
  have hRa : ∀ b, VmRS (st := st) K Locks s b → Aligned b := fun _ hb => hb.1
  obtain ⟨X, a1, b, eu, eb, -, hb1⟩ := vm_local_inv h
  obtain ⟨X', a1', b', eu', eb', hb0', hb1'⟩ := vm_local_inv h'
  have hb' : b' = true := by
    cases b' with
    | true => rfl
    | false => rw [hb0' rfl] at hr'; simp at hr'
  have eu0 := eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [G.cpu]; exact np_of_ksb P.np G.ksb
  rw [update_timestamp_ok ar P.np hn] at eu
  rw [update_timestamp_ok ar hN' hn] at eu'
  have ex : X = utW (L := L) s n := (Prod.mk.inj (ok_inj_ff eu)).1.symm
  have ex' : X' = utW (L := L) s' n := (Prod.mk.inj (ok_inj_ff eu')).1.symm
  have ea : a1' = a1 := (Prod.mk.inj (ok_inj_ff eu')).2.symm.trans (Prod.mk.inj (ok_inj_ff eu)).2
  rw [ea] at eb' hb1'
  have D := vm_rdOf hA P eu0
  have G1 : Agr st (VmRS (st := st) K Locks s) X X' := by
    rw [ex, ex']
    exact agr_ut hmk hRa G (P.rdNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
      (P.rdNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) n
  have nodeEq : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem X' (L.nodeAt X' (L.cpu X') o) = L.mem X (L.nodeAt X (L.cpu X) o) := fun o ho h8 => by
    rw [G1.node]; exact G1.mem _ (D.nd o ho h8)
  have ecs : L.cscW X' = L.cscW X := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    exact nodeEq _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have ecn : L.mem X' (cnA (L := L) X') = L.mem X (cnA (L := L) X) :=
    nodeEq _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  have ecu : L.curW X' = L.curW X := nodeEq _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  rw [ecs, ecn] at eb'
  have hsuf := read_congr (ar := ar) (a := a1) hmk hRa
    (G := fun m Y => sporadic.sufficient m ar Y a1 (L.cscW X) (L.mem X (cnA (L := L) X)))
    (fun m Y => R.sporadic.sufficient_eq m ar _ _ Y a1) (R.sporadic.sufficient_nz _ _)
    (sporadic.sufficient.guard ar X a1 _ _ D.suf) eb G1
  have hb : b = true := by rw [hb'] at eb'; exact ok_inj_ff (hsuf.symm.trans eb')
  obtain ⟨i1, i2, f, ei1, ei2, ef, hv⟩ := hb1 hb
  obtain ⟨i1', i2', f', ei1', ei2', ef', hv'⟩ := hb1' hb'
  have e1 : i1' = i1 := ok_inj_ff (ei1'.symm.trans ei1)
  subst e1
  have e2 : i2' = i2 := ok_inj_ff (ei2'.symm.trans ei2)
  subst e2
  have e3 : f' = f := ok_inj_ff (ef'.symm.trans ef)
  subst e3
  rw [ecu] at hv'
  obtain ⟨rb, rs, ra⟩ := r'
  simp only at hr'
  subst hr'
  obtain ⟨ptr, badge, dest, rr, C, -⟩ := vm_fault_acc st ar hv'
  have C0 := vm_checks_back hmk hRa ar a1 D G1 C
  exact hr (fault_fst_of_checks C0 hv)

/-! ## The per-write check for this core's node words -/

/-- `own` depends only on aligned words outside the nodes. -/
theorem own_far (hK : RegionOK K) (hU : E2E.UserOK K) {m m' : U64 → U64}
    (h : ∀ d, Aligned d → (∀ c, region K d ≠ .node c) → m d = m' d) : own K m = own K m' := by
  have nn : ∀ d r, region K d = r → (∀ c, r ≠ .node c) → ∀ c, region K d ≠ .node c :=
    fun d r e hr c e' => hr c (e ▸ e')
  have ht : ∀ t, K.heap t = some .tcb → ∀ o, tcbOwner m t o = tcbOwner m' t o := by
    intro t ht o
    have g : ∀ off, off = OwnMap.oAFFINITY ∨ off = OwnMap.oSTATE ∨ off = OwnMap.oBLOCK_OBJ ∨
        off = OwnMap.oTIMER_DEADLINE ∨ off = OwnMap.oTIMER_HEIGHT → m (fld t off) = m' (fld t off) := by
      intro off ho
      refine h _ (hU.tcb t ht off ho).1 (nn _ _ (hK.tcb t ht off ?_).1 (fun c e => by cases e))
      rcases ho with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
    unfold tcbOwner
    rw [g OwnMap.oAFFINITY (by simp), g OwnMap.oSTATE (by simp), g OwnMap.oBLOCK_OBJ (by simp),
      g OwnMap.oTIMER_DEADLINE (by simp), g OwnMap.oTIMER_HEIGHT (by simp)]
  funext b
  unfold own
  cases hr : region K b with
  | node c => rfl
  | slot p =>
    have hp := hK.slotOf p b hr
    dsimp only
    unfold OwnMap.slotOwner
    rw [h p (hU.slot p hp).1 (nn _ _ (hK.slot p hp) (fun c e => by cases e))]
  | tcb t => exact ht t (hK.tcbOf t b hr) _
  | ntfn p =>
    have hp := hK.ntfnOf p b hr
    dsimp only
    unfold OwnMap.ntfnOwner
    rw [h _ (hU.ntfn p hp).1 (nn _ _ (hK.ntfn p hp).1 (fun c e => by cases e))]
    split_ifs with h3 h4
    · rfl
    · rw [h _ (hU.tcb _ h4 OwnMap.oAFFINITY (Or.inl rfl)).1
        (nn _ _ (hK.tcb _ h4 OwnMap.oAFFINITY (Or.inl rfl)).1 (fun c e => by cases e))]
    · rfl
  | obj p => rfl
  | sc p =>
    dsimp only
    rw [h _ (hU.sc p b hr).1 (nn _ _ (hK.scw p b hr).1 (fun c e => by cases e))]
  | none => rfl

/-- **A write of a node word is `StepOK`**: owners are kept, and nobody tracks a node word's class. -/
theorem stepOK_node (hK : RegionOK K) (hU : E2E.UserOK K) (hL : VmLayA K) {c c' : U64} {lk : U64 → Prop}
    {m0 : U64 → U64} {x : S} {b v : U64} (hb : Aligned b) (hr : region K b = .node c') :
    StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) c lk (L.mem x) (L.mem (L.wr x b v)) := by
  have heq : own K (L.mem (L.wr x b v)) = own K (L.mem x) := own_far hK hU (fun d hd hn => by
    rw [L.mem_wr _ _ _ _ hb hd, if_neg (fun (e : b = d) => hn c' (e ▸ hr))])
  refine ⟨fun z hz => absurd (by rw [heq]) hz, fun z hz _ => Or.inr (Or.inr ?_)⟩
  by_cases ha : Aligned z
  · have e : z = b := by
      by_contra hne; exact hz (by rw [L.mem_wr _ _ _ _ hb ha, if_neg (Ne.symm hne)])
    subst e
    simp only [OwnMap.ko, hr]
  · by_contra hne; exact ha (vm_ko_aligned hK hL m0 z hne)

/-! ## `dec_alt` -/

/-- **`PathObl.dec_alt` for the AArch64 VM-fault local path.** -/
theorem vm_dec_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K)
    (m0 : U64 → U64) (addr code : U64) :
    ∀ s a r, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      syscall.handle_vm_fault_local st ar s a addr code = ok r → ¬ (r.1 = true) →
      ∀ s' r', Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' →
        syscall.handle_vm_fault_local st ar s' a addr code = ok r' →
        ¬ (r'.1 = true) ∧
        syscall.handle_vm_fault_local (guard st (fun _ => True) (VmDS (st := st) s)) ar s' a addr code = ok r' ∧
        syscall.handle_vm_fault_local (mguard st (fun x y => StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m0)
          (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a addr code = ok r' := by
  intro s a r P h hr s' r' hAlt h'
  have G : Agr st (VmRS (st := st) K Locks s) s s' := ⟨hAlt.cpu, hAlt.ksb, hAlt.masks, hAlt.read⟩
  have hna := vm_alt_not_acc hmk hA P G h hr h'
  have eT : ctA (L := L) s' = ctA (L := L) s := G.node _
  have eN : cnA (L := L) s' = cnA (L := L) s := G.node _
  have hg : syscall.handle_vm_fault_local (guard st (fun _ => True) (VmDS (st := st) s)) ar s' a addr code =
      ok r' :=
    vm_local_dec_gs (R := fun _ => True) (W := VmDS (st := st) s) (T := Set.univ) trivial
      (by rw [eT]; exact Or.inl rfl) trivial (by rw [eN]; exact Or.inr rfl) (fun X1 _ _ => VmRd.triv X1)
      (fun _ _ => ⟨trivial, trivial⟩) h' hna
  refine ⟨hna, hg, ?_⟩
  have hp : ∀ m : machine.Store S, syscall.handle_vm_fault_local m ar s' a addr code =
      interp m ar (R.syscall.handle_vm_fault_local addr code) s' a :=
    fun m => congrFun (congrFun (vm_isProg S addr code A ar m) s') a
  have hg' := hg
  rw [hp] at hg'
  obtain ⟨hst, hW⟩ := interp_guard _ s' a r' hg'
  rw [hp]
  refine interp_mguard_of (W := VmDS (st := st) s) (fun x b v hb => ?_) _ (vm_noZero addr code) s' a r' hW hst
  obtain ⟨hct, hcn, -⟩ := ct_cn P.np
  rcases hb with rfl | rfl
  · exact stepOK_node hK hU P.lay hct (P.lay.node _ _ (P.inNode _ (by simp [layout.node.CUR_TIME])))
  · exact stepOK_node hK hU P.lay hcn (P.lay.node _ _ (P.inNode _ (by simp [layout.node.CONSUMED])))

end

end Fl4ProofsA64.P2.PathObl
