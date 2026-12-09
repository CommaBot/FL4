/-
P4 (DESIGN.md §9), confidentiality **C10-V5 witnesses, slice C1 (`ConfWitSchedVcpuC`)**: the premises of the VCPU scheduler's arch steps on the two entry
pairs of slice A, and `archPrepareNextDomainV_rr` in the readable domain (VCPU `6`) and in the silent one (VCPU `8`), each a real save and invalidate.
No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSchedVcpuA
import Fl4ProofsA64.P4.ConfSchedVcpu1b
import Fl4ProofsA64.P4.ConfWitSched2
import Fl4ProofsA64.P4.ConfWitVcpuSwitchTop

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem c10s_distinct : wAagS.DomainsDistinct := fun d => by
  by_cases h : d = hiD
  · exact ⟨ExL.hi, by simp [wAagS, h]⟩
  · exact ⟨ExL.lo, by simp [wAagS, h]⟩

theorem c10s_schedV {d : Domain} {th w : ObjRef} {c : Option (ObjRef × Bool)} {q : Priority}
    (h : c10s_Inv w (c10s_W d th c q)) : SchedV wAagS ExL.lo (c10s_W d th c q) where
  link := h.2.2.2.1
  vdom := h.2.2.1
  lab t x v hk hv := by
    rcases c10s_obj hk with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    · cases hv; rw [wvc_lo, lo1]
    · cases hv; rw [c10s_hi8, c10s_hi3]
  idleT := h.2.2.2.2.1
  sil := h.2.1
  smask _ := h.2.2.2.2.2

theorem c10s_vrel (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q q' : Priority) :
    VRel wAagS (c10s_W d th c q) (c10s_W d th c q') :=
  ⟨(c10s_W d th c q).interruptStates irqVTimerEvent, 2, by omega, rfl, rfl, rfl, rfl⟩

theorem c10s_fpuDom (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : FpuDom (c10s_W d th c q) := fun x h => by
  have e : (c10s_W d th c q).archState.armCurrentFpuOwner = none := rfl
  rw [e] at h; cases h

/-- What the runs keep: refinement, the hidden thread `3`, the VCPU `w`, the current VCPU `c`, no FPU owner. -/
def c10s_Q (w : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) (s : State DetExt) : Prop :=
  PasRefined wAagS s ∧ s.kheap 3 = some (.tcb (c10s_t3L q)) ∧ (∃ g, s.kheap w = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none) ∧
    s.archState.armCurrentVcpu = c ∧ s.archState.armCurrentFpuOwner = none

theorem c10s_Q.mach {w : ObjRef} {c : Option (ObjRef × Bool)} {q : Priority} {s : State DetExt} (h : c10s_Q w c q s) (ms : MachineState) :
    c10s_Q w c q { s with machineState := ms } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩

theorem c10s_Qget (w : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : Lv (c10s_Q w c q) (getVcpu (Z := DetExt) w) := fun s hs => by
  obtain ⟨g, hg, -⟩ := hs.2.2.1
  exact ⟨(g, s), by rw [getK_eq hg]; exact Set.mem_singleton _, hs⟩

theorem c10s_Qupd {w : ObjRef} (hw : w ≠ 3) (c : Option (ObjRef × Bool)) (q : Priority) (f : Vcpu → Vcpu)
    (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt = v.vcpuExt) : Lv (c10s_Q w c q) (vcpuUpdate (Z := DetExt) w f) := fun s hs => by
  obtain ⟨hp, k3, ⟨g, hg, hr⟩, hc, ho⟩ := hs
  have e : vcpuUpdate (Z := DetExt) w f s = ({((), updKScD s w (.archObj (.vcpu (f g))))}, False) := by
    unfold vcpuUpdate setVcpu
    rw [nd_bind_one (getK_eq hg)]
    exact setObject_eqScD hg rfl
  have atw : ∀ x, (updKScD s w (.archObj (.vcpu (f g)))).kheap x ≠ s.kheap x → x = w := fun x hx => by
    by_contra hn; exact hx (Function.update_of_ne hn _ _)
  refine ⟨_, by rw [e]; exact Set.mem_singleton _, ?_, ?_, ⟨f g, ?_, by rw [(hf g).2]; exact hr⟩, hc, ho⟩
  · refine PasRefined.of_noEdgeHeap hp (fun x hx => Or.inr ?_) (fun x t hx hk => ?_) rfl rfl rfl
    · obtain rfl := atw x hx
      exact ⟨g, f g, hg, by simp [updKScD], (hf g).1, by rw [(hf g).2]; exact hr⟩
    · obtain rfl := atw x hx
      simp [updKScD] at hk
  · show Function.update s.kheap w (some (.archObj (.vcpu (f g)))) 3 = _
    rw [Function.update_of_ne hw.symm]; exact k3
  · simp [updKScD]

macro "c10s_lq" hw:term : tactic => `(tactic| repeat' (first
  | exact Lv.pure _ | exact Lv.gets _ | exact c10s_Qget _ _ _ | refine c10s_Qupd $hw _ _ _ (fun _ => ⟨rfl, rfl⟩)
  | exact Lv.lift _ | (refine Lv.modify _ ?_; intros; trivial)
  | refine Lv.dmo (fun s ms h => c10s_Q.mach h ms) ?_
  | (refine Lv.bind ?_ (fun _ => ?_); on_goal 2 => try (rename_i p; rcases (p : _ × _) with ⟨_, _⟩))
  | refine Lv.when (fun _ => ?_) | refine Lv.ite (fun _ => ?_) (fun _ => ?_)
  | refine Lv.mapMx (fun _ => ?_) _ | refine Lv.mapM (fun _ => ?_) _))

/-- A real `archPrepareNextDomain` run with the active VCPU `w`: save, invalidate, release the FPU. -/
theorem c10s_exPrep {w : ObjRef} (hw : w ≠ 3) {q : Priority} {s : State DetExt} (hs : c10s_Q w (some (w, true)) q s) :
    ∃ x ∈ ((archPrepareNextDomain : SMonad DetExt Unit) s).1, x.2.kheap 3 = some (.tcb (c10s_t3L q)) ∧ x.2.archState.armCurrentVcpu = none := by
  obtain ⟨u, hu, pu⟩ := (show Lv (c10s_Q w (some (w, true)) q) (vcpuSave (some (w, true)) : SMonad DetExt Unit) by
    unfold vcpuSave disableVirtTimer vcpuSaveRegRange vcpuSaveReg vgicUpdateLr vgicUpdate; dsimp only; c10s_lq hw) s hs
  obtain ⟨v, hv, pv⟩ := (show Lv (c10s_Q w (some (w, true)) q) (vcpuDisable none : SMonad DetExt Unit) by
    unfold vcpuDisable disableVirtTimer; dsimp only; c10s_lq hw) u.2 pu
  let z : State DetExt := { v.2 with archState := { v.2.archState with armCurrentVcpu := none } }
  have fl : ((), z) ∈ ((vcpuFlush : SMonad DetExt Unit) s).1 := by
    unfold vcpuFlush
    refine ⟨(some (w, true), s), by rw [← hs.2.2.2.1]; rfl, ?_⟩
    dsimp only
    unfold NonDet.when
    rw [if_pos (by simp)]
    refine ⟨u, hu, ?_⟩
    unfold vcpuInvalidateActive
    refine ⟨(some (w, true), u.2), by rw [← pu.2.2.2.1]; rfl, ?_⟩
    exact ⟨v, hv, rfl⟩
  have zo : z.archState.armCurrentFpuOwner = none := pv.2.2.2.2
  have zq : c10s_Q w none q z :=
    ⟨PasRefined.of_noEdgeHeap pv.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, pv.2.1, pv.2.2.1, rfl, zo⟩
  have off : ∃ y, y ∈ ((switchLocalFpuOwner none : SMonad DetExt Unit) z).1 := by
    obtain ⟨a, ha, pa⟩ := (show Lv (c10s_Q w none q) (doMachineOp enableFpu : SMonad DetExt Unit) by
      unfold enableFpu; exact Lv.dmo (fun s ms h => c10s_Q.mach h ms) (Lv.bind (Lv.lift _) fun _ => Lv.modify _ fun _ _ => trivial)) z zq
    obtain ⟨b, hb, pb⟩ := (show Lv (c10s_Q w none q) (doMachineOp disableFpu : SMonad DetExt Unit) by
      unfold disableFpu; exact Lv.dmo (fun s ms h => c10s_Q.mach h ms) (Lv.bind (Lv.lift _) fun _ => Lv.modify _ fun _ _ => trivial)) a.2 pa
    refine ⟨((), { b.2 with archState := { b.2.archState with armCurrentFpuOwner := none } }), ?_⟩
    unfold switchLocalFpuOwner setArmCurrentFpuOwner
    refine ⟨(none, z), by rw [← zo]; rfl, a, ha, ((), a.2), rfl, b, hb, (none, b.2), by rw [← pb.2.2.2.2]; rfl, ((), b.2), rfl, _, rfl, rfl⟩
  obtain ⟨y, hy⟩ := off
  obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval hy
  refine ⟨y, ⟨((), z), fl, hy⟩, ?_, ?_⟩
  · rw [e]; show fpuKh z 3 = _
    rw [fpuKh_other _ (by rw [zo]; exact fun h => (nomatch h))]; exact zq.2.1
  · rw [e]; rfl

/-- The two-run conclusion of `archPrepareNextDomain` on a pair, with real outcomes. -/
def c10s_Prep (s t : State DetExt) : Prop :=
  ∃ x ∈ ((archPrepareNextDomain : SMonad DetExt Unit) s).1, ∃ y ∈ ((archPrepareNextDomain : SMonad DetExt Unit) t).1,
    SchedEq wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧
    x.2.archState.armCurrentVcpu = none ∧ y.2.archState.armCurrentVcpu = none

theorem c10s_prep (d : Domain) (th w : ObjRef) (hw : w ≠ 3) (inv : ∀ p, c10s_Inv w (c10s_W d th (some (w, true)) p))
    (vc : ∀ p, ∃ g, (c10s_W d th (some (w, true)) p).kheap w = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none)
    {q q' : Priority} (hne : q ≠ q') : c10s_Prep (c10s_W d th (some (w, true)) q) (c10s_W d th (some (w, true)) q') := by
  have Q : ∀ p, c10s_Q w (some (w, true)) p (c10s_W d th (some (w, true)) p) := fun p =>
    ⟨c10s_ref _ _ _ _, (c10s_k _ _ _ _).2.1, vc p, rfl, rfl⟩
  obtain ⟨x, hx, x3, xc⟩ := c10s_exPrep hw (Q q)
  obtain ⟨y, hy, y3, yc⟩ := c10s_exPrep hw (Q q')
  have P := c10s_pair d th (some (w, true)) hne
  have r := archPrepareNextDomainV_rr (aag := wAagS) (l := ExL.lo) P.1.sched P.2.1 (c10s_schedV (inv q)) (c10s_schedV (inv q'))
    (c10s_vrel _ _ _ _ _) (c10s_ref _ _ _ _).domMap (c10s_ref _ _ _ _).domMap c10s_distinct hcls_w hx hy
  refine ⟨x, hx, y, hy, r.1, r.2, fun h => hne ?_, xc, yc⟩
  have e := x3.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans y3)
  exact congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e))

/-- **`archPrepareNextDomainV_rr` on the world**: the readable domain with VCPU `6` and the silent domain with VCPU `8`. -/
theorem c10s_prepare_witness {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧
    (wAagS.canReadDomain loD ∧ c10s_Pair 6 (c10s_W loD 1 (some (6, true)) q) (c10s_W loD 1 (some (6, true)) q') ∧
      c10s_Prep (c10s_W loD 1 (some (6, true)) q) (c10s_W loD 1 (some (6, true)) q')) ∧
    (¬ wAagS.canReadDomain hiD ∧ c10s_Pair 8 (c10s_W hiD 3 (some (8, true)) q) (c10s_W hiD 3 (some (8, true)) q') ∧
      c10s_Prep (c10s_W hiD 3 (some (8, true)) q) (c10s_W hiD 3 (some (8, true)) q')) := by
  have W := c10s_world hne
  exact ⟨W.1, ⟨W.2.1.1, W.2.1.2.2, c10s_prep _ _ _ (by decide) c10s_invLo (fun _ => ⟨vLk, (c10s_k _ _ _ _).2.2.1, rfl⟩) hne⟩,
    W.2.2.1, W.2.2.2.2, c10s_prep _ _ _ (by decide) c10s_invHi (fun _ => ⟨c10s_v8L, (c10s_k _ _ _ _).2.2.2, rfl⟩) hne⟩

end

end Fl4ProofsA64.P4
