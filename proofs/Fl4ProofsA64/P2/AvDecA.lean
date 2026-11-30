/-
# P2 (AArch64 top, stage-2 prep): **`AvDecA`, the declines at the rule-7/8 read cut**, and the VM-fault path's

A lift to `ownV` with the cut read set `rs7 ∘ rsW` (`P2/AvoidW7A.lean`) needs `dec_alt` for the cut set (x86_64
`E2EVCutP.cut_dec_alt` from `AvDec`): from every alternative (for the path's own read set) of a declining entry,
the run reads no cut word. Here:

* `VDataA` (a rule-7 lock word or a rule-8 lock word, x86_64 `VData`'s counterpart), **`AvDecA`** (x86_64
  `AvDec` with `VDataA`, at entries with `VcEnt` / `VcOut`);
* `VmRdH`: `VmRd` (`P2/VmRd.lean`) with its `home` field restricted to offsets outside rule 8's (`¬ RegOffA`):
  in a decline the endpoint head may be a bound guest homed here (the fast path declines exactly at
  `vcpu.bound d ≠ 0`), whose registers no cut read set holds; `vm_fault_gs_ofH` / `vm_local_gs_ofH`:
  `P2/VmDec.lean`'s `vm_fault_gs_of` / `vm_local_gs_of` over `VmRdH` (copies; the walks use no `home`), and
  `vm_local_dec_gsH'`;
* `VmRdH.agr`: `VmRdH` moves to a state equal on a read set `R0` holding `VmRd`'s words;
* `vm_rdCutH`: `VmRdH` for the words outside `VDataA` after the entry's `update_timestamp`, for P1's threads `T`
  (node, slot, endpoint and SC words by region; the kernel globals by `VcOut`; TCB words at gate / home offsets
  outside rule 8's);
* **`vm_avDecA`**: `AvDecA` for `vm_localPath`: the alternative declines too (`vm_alt_not_acc`), and its run
  after `update_timestamp` reads `VmRdH`'s words at the alternative (`VmRdH.agr` of `vm_rdCutH`, the alternative
  equal to the entry on `VmRS`, `agr_ut`).

Premises: `VcNone` [J], `VcOut` [J] (at each entry) and `vm_localPath`'s own. No [W]. (`TCB_SetTimer` / timer
IRQ: not here, see the P2-A64E gen-4 handoff: their decline walks are stated for `MaxR` only.)
-/
import Fl4ProofsA64.P2.AvoidW7A
import Fl4ProofsA64.P2.AvoidWAVm
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InNode InW fld TcbSlot RegionOK GateField TimerField GField
  tcbOwner)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}

/-- **`VmRd` with `home` outside rule 8's offsets** (module docstring). -/
structure VmRdH (R : U64 → Prop) (T : Set U64) (X : S) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt X (L.cpu X) o)
  ks : ∀ o : U64, o.val < 256 → o.val % 8 = 0 → R (core.num.U64.wrapping_add (L.ksb X) o)
  fh : ∀ sl, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)
  ep : ∀ sl ptr badge x y g gr, obj.Tcb.slot (L.curW X) layout.tcb.SLOT_FAULT_HANDLER = ok sl →
    obj.Slot.cap st sl X = ok (capability.Cap.Endpoint ptr badge x y g gr) →
    R (epTSA ptr) ∧ R (epHeadA ptr) ∧ (L.epState X ptr = obj.EP_RECV → L.mem X (epHeadA ptr) ∈ T)
  gate : ∀ d ∈ T, ∀ off : U64, 224 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → GateField off.val →
    R (fld d off)
  home : ∀ d ∈ T, L.mem X (affA d) = L.cpu X → ∀ off : U64, 224 ≤ off.val → off.val < 4096 →
    off.val % 8 = 0 → ¬ GateField off.val → ¬ TimerField off.val → ¬ GField off.val →
    ¬ AvoidWA.RegOffA off.val → R (fld d off)
  td : L.mem X (tmA (L := L) X) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem X (tmA (L := L) X)) 3528#u64)
  rs : L.mem X (rhA (L := L) X) ≠ 0#u64 → R (scA (L.mem X (rhA (L := L) X))) ∧
    RdHead (L := L) R X (L.mem X (scA (L.mem X (rhA (L := L) X))))
  suf : RdHead (L := L) R X (L.cscW X)

/-- **`VmRdH` at a state equal on `R0`**, `R0` holding `VmRd`'s words. -/
theorem VmRdH.agr {R R0 : U64 → Prop} {X X' : S} (D : VmRd (st := st) R0 T X) (G : Agr st R0 X X')
    (E : VmRdH (st := st) R T X) : VmRdH (st := st) R T X' := by
  have nodeEq : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem X' (L.nodeAt X' (L.cpu X') o) = L.mem X (L.nodeAt X (L.cpu X) o) := fun o ho h8 => by
    rw [G.node]; exact G.mem _ (D.nd o ho h8)
  have ecu : L.curW X' = L.curW X :=
    nodeEq _ (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  have ecs : L.cscW X' = L.cscW X := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    exact nodeEq _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have etm : L.mem X' (tmA (L := L) X') = L.mem X (tmA (L := L) X) :=
    nodeEq _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
  have erh : L.mem X' (rhA (L := L) X') = L.mem X (rhA (L := L) X) :=
    nodeEq _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
  have rh : ∀ {c : U64}, RdHead (L := L) R0 X c → RdHead (L := L) R X c → RdHead (L := L) R X' c := by
    intro c h0 h
    have e : L.rhead X' c = L.rhead X c := G.mem _ h0.1
    unfold RdHead at h ⊢
    rw [e]; exact h
  refine
    { nd := fun o ho h8 => by rw [G.node]; exact E.nd o ho h8
      ks := fun o ho h8 => by rw [G.ksb]; exact E.ks o ho h8
      fh := fun sl hsl => E.fh sl (by rw [ecu] at hsl; exact hsl)
      ep := fun sl ptr badge x y g gr hsl hcap => ?_
      gate := E.gate
      home := fun d hd haff off h1 h2 h8 hg htm hG hr => E.home d hd (by
          have e : L.mem X' (affA d) = L.mem X (affA d) :=
            G.mem _ (D.gate d hd 3520#u64 (by simp) (by simp) (by simp) (by simp [GateField]))
          rw [← e, haff, G.cpu]) off h1 h2 h8 hg htm hG hr
      td := fun h0 => by rw [etm] at h0 ⊢; exact E.td h0
      rs := fun h0 => ?_
      suf := by rw [ecs]; exact rh D.suf E.suf }
  · rw [ecu] at hsl
    have ecap : obj.Slot.cap st sl X' = obj.Slot.cap st sl X := by
      unfold obj.Slot.cap
      rw [L.read_pair_eq, L.read_pair_eq, G.mem _ (D.fh sl hsl).1, G.mem _ (D.fh sl hsl).2]
    rw [ecap] at hcap
    obtain ⟨hs, hh, -⟩ := D.ep sl ptr badge x y g gr hsl hcap
    obtain ⟨e1, e2, e3⟩ := E.ep sl ptr badge x y g gr hsl hcap
    refine ⟨e1, e2, fun hst => ?_⟩
    have hst' : L.epState X ptr = obj.EP_RECV := by
      unfold LawfulStore.epState at hst ⊢; rw [G.mem _ hs] at hst; exact hst
    rw [G.mem _ hh]; exact e3 hst'
  · rw [erh] at h0 ⊢
    obtain ⟨d1, d2⟩ := D.rs h0
    obtain ⟨e1, e2⟩ := E.rs h0
    rw [G.mem _ d1]
    exact ⟨e1, rh d2 e2⟩

section walk
variable {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

/-- `vm_fault_gs_of` over `VmRdH` (a copy: the walk uses no `VmRd.home`). -/
theorem vm_fault_gs_ofH {X : S} {a : A} {f : error.Fault} {r : Bool × S × A}
    (D : VmRdH (st := st) R T X) (hH : HeadRd (st := st) R X)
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

/-- `vm_local_gs_of` over `VmRdH` (a copy: the walk uses no `VmRd.home`). -/
theorem vm_local_gs_ofH {X : S} {a : A} {addr code : U64} {r : Bool × S × A}
    (hct : R (ctA (L := L) X)) (hwct : W (ctA (L := L) X)) (hcn : R (cnA (L := L) X))
    (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → VmRdH (st := st) R T X1)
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
  exact fun h' => vm_fault_gs_ofH D hH1 (hfin X1 a1 f eu hf) h'


/-- **A declined VM-fault local path runs the same on `gS`**, over `VmRdH` (`vm_local_dec_gs'`). -/
theorem vm_local_dec_gsH' {X : S} {a : A} {addr code : U64} {r : Bool × S × A}
    (hct : R (ctA (L := L) X)) (hwct : W (ctA (L := L) X)) (hcn : R (cnA (L := L) X))
    (hwcn : W (cnA (L := L) X))
    (hmid : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → VmRdH (st := st) R T X1)
    (hH : ∀ X1 a1, sched.update_timestamp st ar X a = ok (X1, a1) → HeadRd (st := st) R X1)
    (h : syscall.handle_vm_fault_local st ar X a addr code = ok r) (hn : r.1 ≠ true) :
    syscall.handle_vm_fault_local gS ar X a addr code = ok r :=
  vm_local_gs_ofH hct hwct hcn hwcn hmid hH (fun _ _ _ _ _ _ _ _ _ _ hk => absurd (faultTailG_fst hk) hn) h

end walk

end

end Fl4ProofsA64.P2.PathObl

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-- A word of the cut: a rule-7 lock word or a rule-8 lock word (x86_64 `OwnMapV.VData`'s counterpart). -/
def VDataA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (b : U64) : Prop := V7A Vc b ∨ GRegA K vcpuOf b

section path
variable {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- **`AvDecA`** (x86_64 `E2EVCutP.AvDec` with `VDataA`): from every alternative (for the path's own read set) of
a declining entry satisfying `Pre`, `VcEnt` and `VcOut`, the run is the same on the store guarded to the words
outside `VDataA`. -/
def AvDecA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (P : E2E.LocalPath (own K) cls ko User) : Prop :=
  ∀ s a r, P.Pre s → VcQ K vcpuOf P s → VcOutQ Vc P s → P.F P.ar P.st s a = ok r → ¬ P.Acc r.1 →
    ∀ s' r', @Alt P.S P.st P.L (P.RS s) cls ko User s s' → P.F P.ar P.st s' a = ok r' →
      P.F P.ar (guard P.st (fun b => ¬ VDataA K Vc vcpuOf b) (fun _ => True)) s' a = ok r'

end path

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

theorem nvd_of {b : U64} (h1 : ¬ GRegA K vcpuOf b) (h2 : ¬ V7A Vc b) : ¬ VDataA K Vc vcpuOf b :=
  fun h => h.elim h2 h1

theorem nvd_rnode (hVn : VcNone K Vc) {b c : U64} (hr : region K b = .node c) : ¬ VDataA K Vc vcpuOf b :=
  nvd_of (ngR_rnode hr) (n7_of_ne hVn (by rw [hr]; intro e; cases e))

theorem nvd_robj (hVn : VcNone K Vc) {b p : U64} (hr : region K b = .obj p) : ¬ VDataA K Vc vcpuOf b :=
  nvd_of (ngR_robj hr) (n7_of_ne hVn (by rw [hr]; intro e; cases e))

theorem nvd_rslot (hVn : VcNone K Vc) {b p : U64} (hr : region K b = .slot p) : ¬ VDataA K Vc vcpuOf b :=
  nvd_of (ngR_rslot hr) (n7_of_ne hVn (by rw [hr]; intro e; cases e))

theorem nvd_rsc (hVn : VcNone K Vc) {b p : U64} (hr : region K b = .sc p) : ¬ VDataA K Vc vcpuOf b :=
  nvd_of (ngR_rsc hr) (n7_of_ne hVn (by rw [hr]; intro e; cases e))

/-- **A read cut below the words outside `VDataA`** (P2-A64X gen 19: the excluded-set generalisation of the
route-C word lemmas, x86_64 `P2/E2EPSl.lean`'s pattern): `R` holds every word outside `VDataA` that lies in a region
other than `.none`, and every such word of the kernel-state globals `[ksb, ksb + 223488)`. Instances: the words
outside `VDataA` (`rdCutA_nv`) and, for an excluded set `Ex` with `ExOKA Ex`, the words outside `VDataA ∨ Ex`
(`P2/AvoidPA.lean`'s `exOKA_rdCut`). -/
structure RdCutA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (R : U64 → Prop) : Prop where
  reg : ∀ b, ¬ VDataA K Vc vcpuOf b → region K b ≠ .none → R b
  ks : ∀ o : U64, o.val < 223488 → ¬ VDataA K Vc vcpuOf (core.num.U64.wrapping_add K.ksb o) →
    R (core.num.U64.wrapping_add K.ksb o)

theorem rdCutA_nv : RdCutA K Vc vcpuOf (fun b => ¬ VDataA K Vc vcpuOf b) :=
  ⟨fun _ h _ => h, fun _ _ h => h⟩

end words

section vm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64} {R : U64 → Prop}
variable {A : Type} {ar : machine.Arch A} {s : S}

theorem vnd_fld (hVn : VcNone K Vc) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y off : U64}
    (hy : K.heap y = some .tcb) (h1 : 224 ≤ off.val) (h2 : off.val < 4096)
    (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA off.val) : ¬ VDataA K Vc vcpuOf (fld y off) :=
  nvd_of (vngR_fld P hy h1 h2 h) (n7_of_ne hVn (by rw [P.lay.tcbw y hy off h1 h2]; intro e; cases e))

theorem vnd_tslot (hVn : VcNone K Vc) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y i sl : U64}
    (hy : K.heap y = some .tcb) (h : obj.Tcb.slot y i = ok sl) (hi : i.val < 7) :
    ¬ VDataA K Vc vcpuOf sl ∧ ¬ VDataA K Vc vcpuOf (core.num.U64.wrapping_add sl 8#u64) := by
  obtain ⟨hs, -⟩ := P.lay.tslot _ hy _ sl h hi
  have hf := P.lay.slotf sl hs
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  exact ⟨nvd_rslot hVn (P.lay.slotw sl hs sl ⟨le_refl _, by omega⟩),
    nvd_rslot hVn (P.lay.slotw sl hs _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩)⟩

theorem vnd_rdHead (hVn : VcNone K Vc) {c : U64} (h : ScRd (st := st) K s c) :
    RdHead (L := L) (fun b => ¬ VDataA K Vc vcpuOf b) s c := by
  obtain ⟨-, hw⟩ := h
  exact ⟨nvd_rsc hVn (hw _ (Or.inl rfl)).2, nvd_rsc hVn (hw _ (Or.inr (Or.inl rfl))).2,
    nvd_rsc hVn (hw _ (Or.inr (Or.inr rfl))).2⟩

/-! The same words in a read cut `R` (`RdCutA`, P2-A64X gen 19). -/

theorem vnd_fldR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc)
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y off : U64}
    (hy : K.heap y = some .tcb) (h1 : 224 ≤ off.val) (h2 : off.val < 4096)
    (h : vcpuOf y = 0#u64 ∨ ¬ RegOffA off.val) : R (fld y off) :=
  hR.reg _ (vnd_fld hVn P hy h1 h2 h) (by rw [P.lay.tcbw y hy off h1 h2]; intro e; cases e)

theorem vnd_tslotR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc)
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {y i sl : U64}
    (hy : K.heap y = some .tcb) (h : obj.Tcb.slot y i = ok sl) (hi : i.val < 7) :
    R sl ∧ R (core.num.U64.wrapping_add sl 8#u64) := by
  obtain ⟨hs, -⟩ := P.lay.tslot _ hy _ sl h hi
  have hf := P.lay.slotf sl hs
  have hv : (core.num.U64.wrapping_add sl 8#u64).val = sl.val + 8 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  obtain ⟨n0, n8⟩ := vnd_tslot (vcpuOf := vcpuOf) hVn P hy h hi
  exact ⟨hR.reg _ n0 (by rw [P.lay.slotw sl hs sl ⟨le_refl _, by omega⟩]; intro e; cases e),
    hR.reg _ n8 (by rw [P.lay.slotw sl hs _ ⟨by rw [hv]; omega, by rw [hv]; omega⟩]; intro e; cases e)⟩

theorem vnd_rdHeadR (hR : RdCutA K Vc vcpuOf R) (hVn : VcNone K Vc) {c : U64} (h : ScRd (st := st) K s c) :
    RdHead (L := L) R s c := by
  obtain ⟨-, hw⟩ := h
  have g : ∀ b, (b = headA c ∨ b = rtA c (L.rhead s c) ∨ b = raA c (L.rhead s c)) → R b := fun b hb =>
    hR.reg _ (nvd_rsc hVn (hw b hb).2) (by rw [(hw b hb).2]; intro e; cases e)
  exact ⟨g _ (Or.inl rfl), g _ (Or.inr (Or.inl rfl)), g _ (Or.inr (Or.inr rfl))⟩

/-- **`VmRdH` in a read cut `R`** (`RdCutA`) after the entry's `update_timestamp` (module docstring). -/
theorem vm_rdCutHR (hA : P0.ArchTotal ar) (hR : RdCutA K Vc vcpuOf R) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hVn : VcNone K Vc) (hO : VcOut Vc (L.ksb s) (L.mem s)) {a a1 : A} {X : S}
    (eu : sched.update_timestamp st ar s a = ok (X, a1)) :
    VmRdH (st := st) R T X := by
  have D := vm_rdOf hA P eu
  have eu0 := eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  have eS := (Prod.mk.inj (ok_inj_ff eu)).1
  subst eS
  have etm : L.mem (utW (L := L) s n) (tmA (L := L) (utW (L := L) s n)) = L.mem s (tmA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.TIMER_MIN) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have erh : L.mem (utW (L := L) s n) (rhA (L := L) (utW (L := L) s n)) = L.mem s (rhA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.RELEASE_HEAD) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
  refine
    { nd := fun o ho h8 => by
        rw [ut_nodeAt]
        exact hR.reg _ (nvd_rnode hVn (P.lay.node _ _ (P.inNode o ho)))
          (by rw [P.lay.node _ _ (P.inNode o ho)]; intro e; cases e)
      ks := fun o ho h8 => by
        rw [utW_ksb, ← P.kb]
        exact hR.ks o (by omega) (by rw [P.kb]; exact nvd_of (vngR_ks P ho h8) (hO.n7 (by omega)))
      fh := fun sl hsl => by
        rw [P.utCur n] at hsl
        exact vnd_tslotR hR hVn P (P.hT _ P.cT) hsl (by simp [layout.tcb.SLOT_FAULT_HANDLER])
      ep := fun sl ptr badge x y g gr hsl hcap => ?_
      gate := fun d hd off h1 h2 h8 hg => vnd_fldR hR hVn P (P.hT d hd) h1 h2
        (Or.inr (by unfold GateField at hg; unfold RegOffA FpOffA; omega))
      home := fun d hd haff off h1 h2 h8 hg htm hG hr => vnd_fldR hR hVn P (P.hT d hd) h1 h2 (Or.inr hr)
      td := fun h0 => ?_
      rs := fun h0 => ?_
      suf := by rw [P.utCsc n]; exact P.utRdHead n P.cscR (vnd_rdHeadR hR hVn P.cscR) }
  · obtain ⟨-, -, -, -, rTS, rHd, -⟩ := P.epAt eu0 hsl hcap
    exact ⟨hR.reg _ (nvd_robj hVn rTS) (by rw [rTS]; intro e; cases e),
      hR.reg _ (nvd_robj hVn rHd) (by rw [rHd]; intro e; cases e), (D.ep sl ptr badge x y g gr hsl hcap).2.2⟩
  · rw [etm] at h0 ⊢
    exact vnd_fldR hR hVn P (P.hT _ (P.tmcT h0).1) (off := 3528#u64) (by simp) (by simp)
      (Or.inr (by unfold RegOffA FpOffA; simp))
  · rw [erh] at h0 ⊢
    obtain ⟨hT, hsc⟩ := P.rhR h0
    have esc : L.mem (utW (L := L) s n) (scA (L.mem s (rhA (L := L) s))) =
        L.mem s (scA (L.mem s (rhA (L := L) s))) :=
      P.utTcb n (off := 3464#u64) (P.hT _ hT) (by simp) (by simp) (by simp)
    rw [esc]
    exact ⟨vnd_fldR hR hVn P (P.hT _ hT) (off := 3464#u64) (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp)),
      P.utRdHead n hsc (vnd_rdHeadR hR hVn hsc)⟩

/-- **`VmRdH` outside `VDataA`** after the entry's `update_timestamp` (module docstring). -/
theorem vm_rdCutH (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hVn : VcNone K Vc) (hO : VcOut Vc (L.ksb s) (L.mem s)) {a a1 : A} {X : S}
    (eu : sched.update_timestamp st ar s a = ok (X, a1)) :
    VmRdH (st := st) (fun b => ¬ VDataA K Vc vcpuOf b) T X :=
  vm_rdCutHR hA rdCutA_nv P hVn hO eu

/-- **`VmRdH` in a read cut `R` at an alternative's post-`update_timestamp` state** (`VmRdH.agr` of `vm_rdCutH`,
the alternative equal to the entry on `VmRS`). -/
theorem vm_rdH_altR (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hR : RdCutA K Vc vcpuOf R)
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (hVn : VcNone K Vc)
    (hO : VcOut Vc (L.ksb s) (L.mem s)) {s' X1' : S} {a a1' : A}
    (G : Agr st (VmRS (st := st) K Locks s) s s') (eu' : sched.update_timestamp st ar s' a = ok (X1', a1')) :
    VmRdH (st := st) R T X1' := by
  have hRa : ∀ b, VmRS (st := st) K Locks s b → Aligned b := fun _ hb => hb.1
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have hN' : NodePlaced st T s' (L.cpu s') := by rw [G.cpu]; exact np_of_ksb P.np G.ksb
  have eu0 := update_timestamp_ok ar P.np hn
  rw [update_timestamp_ok ar hN' hn] at eu'
  have ex' : X1' = utW (L := L) s' n := (Prod.mk.inj (ok_inj_ff eu')).1.symm
  subst ex'
  have G1 : Agr st (VmRS (st := st) K Locks s) (utW (L := L) s n) (utW (L := L) s' n) :=
    agr_ut hm hRa G (P.rdNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
      (P.rdNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])) n
  exact VmRdH.agr (vm_rdOf hA P eu0) G1 (vm_rdCutHR hA hR P hVn hO eu0)

/-- **`VmRdH` outside `VDataA` at an alternative's post-`update_timestamp` state** (`VmRdH.agr` of `vm_rdCutH`,
the alternative equal to the entry on `VmRS`). -/
theorem vm_rdH_alt (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar)
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (hVn : VcNone K Vc)
    (hO : VcOut Vc (L.ksb s) (L.mem s)) {s' X1' : S} {a a1' : A}
    (G : Agr st (VmRS (st := st) K Locks s) s s') (eu' : sched.update_timestamp st ar s' a = ok (X1', a1')) :
    VmRdH (st := st) (fun b => ¬ VDataA K Vc vcpuOf b) T X1' :=
  vm_rdH_altR hm hA rdCutA_nv P hVn hO G eu'

/-- **A declining VM-fault run at an alternative, on the guard to a read cut `R`** (`RdCutA`; P2-A64X gen 19:
`vm_avDecA`'s walk at `R`). -/
theorem vm_decR (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hR : RdCutA K Vc vcpuOf R)
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) (hVn : VcNone K Vc)
    (hO : VcOut Vc (L.ksb s) (L.mem s)) {s' : S} {a : A} {addr code : U64} {r r' : Bool × S × A}
    (G : Agr st (VmRS (st := st) K Locks s) s s') (h : syscall.handle_vm_fault_local st ar s a addr code = ok r)
    (hr : r.1 ≠ true) (h' : syscall.handle_vm_fault_local st ar s' a addr code = ok r') :
    syscall.handle_vm_fault_local (guard st R (fun _ => True)) ar s' a addr code = ok r' := by
  have hna := vm_alt_not_acc hm hA P G h hr h'
  have eT : ctA (L := L) s' = ctA (L := L) s := G.node _
  have eN : cnA (L := L) s' = cnA (L := L) s := G.node _
  have rnd : ∀ o : U64, o.val < 4288 → R (L.nodeAt s (L.cpu s) o) := fun o ho =>
    hR.reg _ (nvd_rnode hVn (P.lay.node _ _ (P.inNode o ho))) (by rw [P.lay.node _ _ (P.inNode o ho)]; intro e; cases e)
  refine vm_local_dec_gsH' (R := R) (W := fun _ => True) (T := T)
    (by rw [eT]; exact rnd _ (by simp [layout.node.CUR_TIME])) trivial
    (by rw [eN]; exact rnd _ (by simp [layout.node.CONSUMED])) trivial
    (fun X1 a1 eu => vm_rdH_altR hm hA hR P hVn hO G eu) (fun X1 a1 eu => ?_) h' hna
  have E := vm_rdH_altR hm hA hR P hVn hO G eu
  intro sl ptr badge x y g gr hsl hcap hst
  have hd := (E.ep sl ptr badge x y g gr hsl hcap).2.2 hst
  exact ⟨vnd_fldR hR hVn P (P.hT _ hd) (off := 3360#u64) (by simp) (by simp)
      (Or.inr (by unfold RegOffA FpOffA; simp)),
    vnd_fldR hR hVn P (P.hT _ hd) (off := 3592#u64) (by simp) (by simp) (Or.inr (by unfold RegOffA FpOffA; simp))⟩

end vm

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64}
variable {A : Type} (ar : machine.Arch A)

/-- **`AvDecA` for the VM-fault local path** (module docstring). Premises: `VcNone` [J], `VcOut` [J] at each
entry, and the path's own. No [W]. -/
theorem vm_avDecA (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLay : VmLayA K)
    {addr code : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s)
    (hVn : VcNone K Vc) :
    AvDecA K Vc vcpuOf (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
      ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf) := by
  intro s a r hE _ hO h hr s' r' hAlt h'
  have P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s := hE
  have hO' : VcOut Vc (L.ksb s) (L.mem s) := hO
  change syscall.handle_vm_fault_local st ar s a addr code = ok r at h
  change syscall.handle_vm_fault_local st ar s' a addr code = ok r' at h'
  change syscall.handle_vm_fault_local (guard st (fun b => ¬ VDataA K Vc vcpuOf b) (fun _ => True)) ar s' a
    addr code = ok r'
  have hAlt' : Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
  have G : Agr st (VmRS (st := st) K Locks s) s s' := ⟨hAlt'.cpu, hAlt'.ksb, hAlt'.masks, hAlt'.read⟩
  have hr' : r.1 ≠ true := hr
  exact vm_decR hm hA rdCutA_nv P hVn hO' G h hr' h'

end path

end
end Fl4ProofsA64.P2.AvoidWA
