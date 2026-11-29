/-
# P2 (AArch64): `ReadOnce` of the VM-fault local path (#110, Part A step 5)

AArch64's own proof, over the generic walk tools of `P2/OnceTree.lean` (x86_64 `OnceGuard` / `OnceTree`) and
the declines of `P2/VmDec.lean`; the tree is `R.syscall.handle_vm_fault_local addr code` (`P2/ProgVmF.lean`).

* **`vm_once_alt`**: a declined run of the tree at an alternative `x` of the entry `s` (`Agr` on `VmRS s`) is
  `Once` for `VmRS s`. Two cases, at the alternative's post-`update_timestamp` state `X1`:
  - the head of the handler endpoint's queue (when the run reaches it) has its `REPLY_OBJ` / `IN_QUEUES` in
    `VmRS s` (`HeadRd`): the whole run is guarded (`vm_local_dec_gs'`, then `once_of_guardG`);
  - otherwise that head is homed on another core (a head homed here has both words in `VmRS s`, `VmRd.home`),
    and the walk shows the run's reads: the prefix (`update_timestamp`, `cur_sc`, `consumed`, `sufficient`,
    `cur_thread`) and the fast path up to `Ep.head` on `VmRS s`, then **one** read of the head's `REPLY_OBJ`
    (the only racy read, nothing touched before it), then either `false` or `schedulable_here` on `VmRS s`,
    which answers `false` on the head's `AFFINITY` (a gate word) before reading anything else of it
    (`schedulable_here.guard_far`), and the run ends. AArch64's extra `vcpu.bound` read comes only after an
    accepted `schedulable_here`, so it is not reached.
* **`vm_readOnce`**: `E2E.ReadOnce` of the tree. A declining entry: the alternative declines (`vm_dec_alt`) and
  `vm_once_alt` applies. An accepting entry: its guarded run (`hacc`) reads only `VmRS s` words, `interp_agr`
  gives the same accesses at the alternative (`Within`), and `once_of_within` concludes.

Premises: `VmPre`'s; hypotheses `MasksWr` [P], `RegionOK` / `UserOK` [J], a total Arch instance, and `hacc` [W]
(`PathObl.acc` of the path, Part B's `vm_acc`, as in `vm_pathSide`).
-/
import Fl4ProofsA64.P2.VmSide
import Fl4ProofsA64.P2.OnceTree
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld RegionOK GateField TimerField GField)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

/-- Walks a `NoZero` goal of a generated subtree (as the generated `_nz` proofs; x86_64 `P2/VmOnce.lean`). -/
macro "nz_walk" : tactic => `(tactic| (
  try simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret]
  repeat' (first
    | (with_reducible apply NoZero.sbind) | (with_reducible apply NoZero.blk) | (with_reducible apply NoZero.ite')
    | (with_reducible exact NoZero.liftR _) | (with_reducible exact NoZero.read _)
    | (with_reducible exact NoZero.readPair _) | (with_reducible exact NoZero.write _ _)
    | (with_reducible exact NoZero.ksBase) | (with_reducible exact NoZero.curCpu)
    | (with_reducible exact NoZero.frameMasks) | (intro; try dsimp only) | (simp only [reif_nz]) | split
    | (exact trivial) | (dsimp only))))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

/-- **One walk step over a pure `liftR` step**: the continuation at its value, same state. -/
theorem once_lift {R0 W0 R User : U64 → Prop} (hR0 : ∀ q, R0 q → R q ∧ ¬ User q) (hW0 : ∀ q, W0 q → ¬ User q)
    {X Y : Type} {e : Result X} {f : X → SProg Y} {s : S} {a : A} {Wd Tc : Set U64} {r' : Y × S × A}
    (h : interp st ar ((SProg.liftR e).sbind f) s a = ok r')
    (hk : ∀ v, e = ok v → interp st ar (f v) s a = ok r' → ∀ Wd', Wd ⊆ Wd' → Once st ar R User Wd' Tc (f v) s a) :
    Once st ar R User Wd Tc ((SProg.liftR e).sbind f) s a := by
  refine once_step (W0 := W0) hR0 hW0 (NoZero.liftR e) h
    (fun r h1 => by rw [interp_liftR_store _ st]; exact h1) (fun r h1 h2 => ?_)
  obtain ⟨v, s1, a1⟩ := r
  obtain ⟨e1, e2, e3⟩ := interp_liftR_ok h1
  dsimp only at e1 e2 e3
  subst e2 e3
  exact hk v e1 h2

set_option maxHeartbeats 4000000 in
/-- **A declined run of the VM-fault tree at an alternative reads each racy word once** (module docstring). -/
theorem vm_once_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) {s x : S}
    (P : VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s) (G : Agr st (VmRS (st := st) K Locks s) s x)
    {a : A} {addr code : U64} {r' : Bool × S × A}
    (h' : interp st ar (R.syscall.handle_vm_fault_local addr code) x a = ok r') (hn : r'.1 ≠ true) :
    Once st ar (VmRS (st := st) K Locks s) (· ∈ K.user) ∅ ∅ (R.syscall.handle_vm_fault_local addr code) x a := by
  have hU : ∀ q, VmRS (st := st) K Locks s q → q ∉ K.user := fun q hq => hq.2.1
  have hR0 : ∀ q, VmRS (st := st) K Locks s q → VmRS (st := st) K Locks s q ∧ q ∉ K.user :=
    fun q hq => ⟨hq, hq.2.1⟩
  have hx : syscall.handle_vm_fault_local st ar x a addr code = ok r' := by
    rw [R.syscall.handle_vm_fault_local_eq, bind_proj3] at h'; exact h'
  obtain ⟨X1, a1, -, eu, -, -, -⟩ := vm_local_inv hx
  have D := vm_rdAlt hmk hA P G eu
  have hct : VmRS (st := st) K Locks s (ctA (L := L) x) := by
    rw [show ctA (L := L) x = ctA (L := L) s from G.node _]
    exact P.rdNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  have hcn : VmRS (st := st) K Locks s (cnA (L := L) x) := by
    rw [show cnA (L := L) x = cnA (L := L) s from G.node _]
    exact P.rdNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  by_cases hH : HeadRd (st := st) (VmRS (st := st) K Locks s) X1
  · -- the whole run is guarded
    have hg := vm_local_dec_gs' (gS := guard st (VmRS (st := st) K Locks s) (VmRS (st := st) K Locks s)) (T := T)
      hct hct hcn hcn (fun _ _ eu' => vm_rdAlt hmk hA P G eu')
      (fun X1' _ eu' => by rw [(Prod.mk.inj (ok_inj_ff (eu'.symm.trans eu))).1]; exact hH) hx hn
    have hg' : interp (guard st (VmRS (st := st) K Locks s) (VmRS (st := st) K Locks s)) ar
        (R.syscall.handle_vm_fault_local addr code) x a = ok r' := by
      rw [R.syscall.handle_vm_fault_local_eq, bind_proj3]; exact hg
    exact once_of_guardG (User := (· ∈ K.user)) hU _ (vm_noZero addr code) ∅ ∅ x a r' hg'
  -- the queue head is homed on another core: walk the tree
  unfold HeadRd at hH
  push_neg at hH
  obtain ⟨sl, ptr, badge, x', y, g, gr, hsl, hcap, hst, hno⟩ := hH
  have hdT : L.mem X1 (epHeadA ptr) ∈ T := (D.ep sl ptr badge x' y g gr hsl hcap).2.2 hst
  have hfar : L.mem X1 (affA (L.mem X1 (epHeadA ptr))) ≠ L.cpu X1 := fun haff =>
    hno (D.home _ hdT haff 3360#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
        (by simp [GField]))
      (D.home _ hdT haff 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
        (by simp [GField]))
  unfold R.syscall.handle_vm_fault_local at h' ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret] at h' ⊢
  by_cases hd : (layout.NUM_DOMAINS != 1#u64) = true
  · rw [if_pos hd]; simp only [Once]
  rw [if_neg hd] at h' ⊢
  -- update_timestamp
  refine once_step hR0 hU R.sched.update_timestamp_nz h' (fun r h1 => ?_) (fun r h1 h2 Wd _ => ?_)
  · rw [R.sched.update_timestamp_eq] at h1 ⊢
    rw [sched.update_timestamp.guard (gS := guard st (VmRS (st := st) K Locks s) (VmRS (st := st) K Locks s))
      ar x a hct hct hcn hcn]
    exact h1
  rw [R.sched.update_timestamp_eq] at h1
  obtain ⟨v, hv, rfl⟩ := bind_shape h1
  obtain rfl := ok_inj_ff (hv.symm.trans eu)
  dsimp only at h2 ⊢
  -- cur_sc, consumed, sufficient
  refine once_ro hR0 hU (F := fun m => sched.cur_sc m X1) (fun m => R.sched.cur_sc_eq m ar X1 a1)
    R.sched.cur_sc_nz (sched.cur_sc.guard X1 (D.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])))
    h2 (fun csc ecsc h2 Wd _ => ?_)
  obtain rfl : csc = L.cscW X1 := ok_inj_ff (ecsc.symm.trans (eq_of_spec_fd (sched.cur_sc.spec X1)))
  refine once_ro hR0 hU (F := fun m => sched.consumed m X1) (fun m => R.sched.consumed_eq m ar X1 a1)
    R.sched.consumed_nz
    (sched.consumed.guard X1 (D.nd _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])))
    h2 (fun u _ h2 Wd _ => ?_)
  refine once_ro hR0 hU (F := fun m => sporadic.sufficient m ar X1 a1 (L.cscW X1) u)
    (fun m => R.sporadic.sufficient_eq m ar _ _ X1 a1) (R.sporadic.sufficient_nz _ _)
    (sporadic.sufficient.guard ar X1 a1 _ _ D.suf) h2 (fun b _ h2 Wd _ => ?_)
  cases b
  · rw [if_neg Bool.false_ne_true]; simp only [Once]
  rw [if_pos rfl] at h2 ⊢
  -- cur_thread, then the two pure steps
  refine once_ro hR0 hU (F := fun m => sched.cur_thread m X1) (fun m => R.sched.cur_thread_eq m ar X1 a1)
    R.sched.cur_thread_nz
    (sched.cur_thread.guard X1 (D.nd _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])))
    h2 (fun t et h2 Wd _ => ?_)
  obtain rfl : t = L.curW X1 := ok_inj_ff (et.symm.trans (eq_of_spec_fd (sched.cur_thread.spec X1)))
  refine once_lift hR0 hU h2 (fun i1 _ h2 Wd _ => ?_)
  simp only [SProg.sbind] at h2 ⊢
  refine once_lift hR0 hU h2 (fun f _ h2 Wd _ => ?_)
  -- the fast path
  unfold R.fastpath_vm.vm_fault at h2 ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret] at h2 ⊢
  refine once_ro hR0 hU (F := fun m => sched.action m X1) (fun m => R.sched.action_eq m ar X1 a1)
    R.sched.action_nz
    (sched.action.guard X1 (D.nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])))
    h2 (fun i _ h2 Wd _ => ?_)
  by_cases hi : (i != sched.ACTION_RESUME_CURRENT) = true
  · rw [if_pos hi]; simp only [Once]
  rw [if_neg hi] at h2 ⊢
  refine once_lift hR0 hU h2 (fun sl' esl h2 Wd _ => ?_)
  obtain rfl : sl = sl' := (ok_inj_ff (esl.symm.trans hsl)).symm
  refine once_ro hR0 hU (F := fun m => obj.Slot.cap m sl X1) (fun m => R.obj.Slot.cap_eq m ar sl X1 a1)
    (R.obj.Slot.cap_nz _) (obj.Slot.cap.guard sl X1 (D.fh sl hsl).1 (D.fh sl hsl).2) h2 (fun c ec h2 Wd _ => ?_)
  obtain rfl := ok_inj_ff (ec.symm.trans hcap)
  dsimp only at h2 ⊢
  obtain ⟨rts, rhd, -⟩ := D.ep sl ptr badge x' y g gr hsl hcap
  cases g <;> cases gr <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
  all_goals try (simp only [Once]; done)
  all_goals
    refine once_ro hR0 hU (F := fun m => obj.Ep.state m ptr X1) (fun m => R.obj.Ep.state_eq m ar ptr X1 a1)
      (R.obj.Ep.state_nz _) (obj.Ep.state.guard ptr X1 rts) h2 (fun i1 _ h2 Wd _ => ?_)
    by_cases hi1 : (i1 != obj.EP_RECV) = true
    · rw [if_pos hi1]; simp only [Once]
    rw [if_neg hi1] at h2 ⊢
    refine once_ro hR0 hU (F := fun m => obj.Ep.head m ptr X1) (fun m => R.obj.Ep.head_eq m ar ptr X1 a1)
      (R.obj.Ep.head_nz _) (obj.Ep.head.guard ptr X1 rhd) h2 (fun d ed h2 Wd _ => ?_)
    obtain rfl : d = L.mem X1 (epHeadA ptr) := ok_inj_ff (ed.symm.trans (ep_head_ok X1 ptr))
    -- the head's reply word: its one read
    unfold R.obj.Tcb.reply_obj at h2 ⊢
    simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc] at h2 ⊢
    refine once_lift hR0 hU h2 (fun o _ h2 Wd _ => ?_)
    simp only [SProg.sbind, SProg.read] at h2 ⊢
    refine once_rd_first hR0 hU _ _ (fun v => by nz_walk) Wd ∅ X1 a1 (Set.notMem_empty _) (fun v _ => ?_)
    beta_reduce
    by_cases hz0 : v = 0#u64
    · rw [if_pos hz0]; exact ⟨_, interp_ret' _ _ _ _ _⟩
    rw [if_neg hz0]
    -- `schedulable_here` answers `false` on the head's `AFFINITY`
    obtain ⟨bh, ebh, -⟩ := spec_ex_fd (P0.fastpath.schedulable_here.p0 st X1 (L.mem X1 (epHeadA ptr)) L.total)
    obtain rfl : bh = false := by
      cases bh
      · rfl
      · exact absurd (here_facts (L := L) ebh).aff hfar
    refine ⟨(false, X1, a1), ?_⟩
    rw [interp_sbind, R.fastpath.schedulable_here_eq,
      fastpath.schedulable_here.guard_far (gS := guard st (VmRS (st := st) K Locks s) (VmRS (st := st) K Locks s))
        X1 _ (D.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
        (D.nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]))
        (D.nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])) D.td D.rs
        (D.ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]))
        (D.gate _ hdT 3520#u64 (by simp) (by simp) (by simp) (by simp [GateField])) hfar, ebh]
    first
      | rfl
      | simp only [bind_tc_ok, bind_ok, Bool.false_eq_true, ↓reduceIte, interp_ret']

/-- **`ReadOnce` of the AArch64 VM-fault local path** (module docstring). -/
theorem vm_readOnce (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K)
    (m0 : U64 → U64) (addr code : U64)
    (hacc : ∀ s a r, VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s →
      syscall.handle_vm_fault_local st ar s a addr code = ok r → r.1 = true →
      syscall.handle_vm_fault_local (guard st (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s)) ar s a
        addr code = ok r) :
    ReadOnce st ar (R.syscall.handle_vm_fault_local addr code) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user)
      (VmPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks) (VmRS (st := st) K Locks) := by
  intro s s' a r P Al h
  have G : Agr st (VmRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  have hp : ∀ (m : machine.Store S) (y : S), syscall.handle_vm_fault_local m ar y a addr code =
      interp m ar (R.syscall.handle_vm_fault_local addr code) y a :=
    fun m y => congrFun (congrFun (vm_isProg S addr code A ar m) y) a
  obtain ⟨r0, h0⟩ := vm_total (L.total) hA addr code s a
  by_cases hb : r0.1 = true
  · have hg := hacc s a r0 P h0 hb
    rw [hp] at hg h0
    obtain ⟨-, hW⟩ := interp_guard _ s a r0 hg
    obtain ⟨-, -, -, hW'⟩ := interp_agr hmk (fun _ hq => hq.1) (fun _ hq => hq.1) _ (vm_noZero addr code)
      s s' a r0 G hW h0
    exact once_of_within (User := (· ∈ K.user)) (fun q hq => hq.2.1) _ (vm_noZero addr code) ∅ ∅ s' a r hW' h
  · have h' : syscall.handle_vm_fault_local st ar s' a addr code = ok r := by rw [hp]; exact h
    exact vm_once_alt hmk hA P G h (vm_dec_alt (m0 := m0) hmk hA hK hU addr code s a r0 P h0 hb s' r Al h').1

end

end Fl4ProofsA64.P2.PathObl
