/-
P4 (DESIGN.md §9), confidentiality **C10-V5 witnesses, slice B (`ConfWitSchedVcpuB`)**: `v5s_vcpuSwitch_silent` on the hidden-domain states of slice A.
Three branches of `vcpuSwitch` on the silent VCPU `8`: switch away (`(8, true)` → `none`), restore (no current VCPU → `8`), re-enable (`(8, false)` → `8`).
Not covered: switching between two different silent VCPUs (`wAagS` has no second free hidden address). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitSchedVcpuA
import Fl4ProofsA64.P4.ConfWitVcpuSwitchTop

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- What a run on the silent VCPU `8` keeps. -/
def c10s_P (q : Priority) (s : State DetExt) : Prop :=
  PasRefined wAagS s ∧ s.kheap 3 = some (.tcb (c10s_t3L q)) ∧
    ∃ g, s.kheap 8 = some (.archObj (.vcpu g)) ∧ g.vcpuTcb = some 3 ∧ g.vcpuExt.runCaller = none

theorem c10s_P.mach {q : Priority} {s : State DetExt} (h : c10s_P q s) (ms : MachineState) : c10s_P q { s with machineState := ms } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩
theorem c10s_P.cur {q : Priority} {s : State DetExt} (h : c10s_P q s) (c : Option (ObjRef × Bool)) :
    c10s_P q { s with archState := { s.archState with armCurrentVcpu := c } } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩

theorem c10s_lvGet (q : Priority) : Lv (c10s_P q) (getVcpu (Z := DetExt) 8) := fun s hs => by
  obtain ⟨g, hg, -⟩ := hs.2.2
  exact ⟨(g, s), by rw [getK_eq hg]; exact Set.mem_singleton _, hs⟩

theorem c10s_lvUpd (q : Priority) (f : Vcpu → Vcpu) (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt = v.vcpuExt) :
    Lv (c10s_P q) (vcpuUpdate (Z := DetExt) 8 f) := fun s hs => by
  obtain ⟨hp, k3, g, hg, ht, hr⟩ := hs
  have e : vcpuUpdate (Z := DetExt) 8 f s = ({((), updKScD s 8 (.archObj (.vcpu (f g))))}, False) := by
    unfold vcpuUpdate setVcpu
    rw [nd_bind_one (getK_eq hg)]
    exact setObject_eqScD hg rfl
  have at8 : ∀ x, (updKScD s 8 (.archObj (.vcpu (f g)))).kheap x ≠ s.kheap x → x = 8 := fun x hx => by
    by_contra hn; exact hx (Function.update_of_ne hn _ _)
  refine ⟨_, by rw [e]; exact Set.mem_singleton _, ?_, ?_, f g, ?_, (hf g).1.trans ht, by rw [(hf g).2]; exact hr⟩
  · refine PasRefined.of_noEdgeHeap hp (fun x hx => Or.inr ?_) (fun x t hx hk => ?_) rfl rfl rfl
    · obtain rfl := at8 x hx
      exact ⟨g, f g, hg, by simp [updKScD], (hf g).1, by rw [(hf g).2]; exact hr⟩
    · obtain rfl := at8 x hx
      simp [updKScD] at hk
  · show Function.update s.kheap 8 (some (.archObj (.vcpu (f g)))) 3 = _
    rw [Function.update_of_ne (by decide : (3 : ObjRef) ≠ 8)]; exact k3
  · simp [updKScD]

macro "c10s_lv" : tactic => `(tactic| repeat' (first
  | exact Lv.pure _ | exact Lv.gets _ | exact c10s_lvGet _ | refine c10s_lvUpd _ _ (fun _ => ⟨rfl, rfl⟩)
  | exact Lv.lift _ | (refine Lv.modify _ (fun _ h => c10s_P.cur h _)) | (refine Lv.modify _ ?_; intros; trivial)
  | refine Lv.dmo (fun s ms h => c10s_P.mach h ms) ?_
  | (refine Lv.bind ?_ (fun _ => ?_); on_goal 2 => try (rename_i p; rcases (p : _ × _) with ⟨_, _⟩))
  | refine Lv.when (fun _ => ?_) | refine Lv.ite (fun _ => ?_) (fun _ => ?_)
  | refine Lv.mapMx (fun _ => ?_) _ | refine Lv.mapM (fun _ => ?_) _))

/-- The hidden-domain entry state with current VCPU `c`. -/
abbrev c10s_H (c : Option (ObjRef × Bool)) (q : Priority) : State DetExt := c10s_W hiD 3 c q

theorem c10s_pH (c : Option (ObjRef × Bool)) (q : Priority) : c10s_P q (c10s_H c q) :=
  ⟨c10s_ref _ _ _ _, (c10s_k _ _ _ _).2.1, c10s_v8L, (c10s_k _ _ _ _).2.2.2, rfl, rfl⟩

/-- A run of `m` that ends with current VCPU `c'` and keeps `c10s_P`. -/
def c10s_Ex (m : SMonad DetExt Unit) (c' : Option (ObjRef × Bool)) (q : Priority) (s : State DetExt) : Prop :=
  ∃ x ∈ (m s).1, c10s_P q x.2 ∧ x.2.archState.armCurrentVcpu = c'

theorem c10s_exOff (q : Priority) : c10s_Ex (vcpuSwitch none) (some (8, false)) q (c10s_H (some (8, true)) q) := by
  obtain ⟨u, hu, p⟩ := (show Lv (c10s_P q) (vcpuDisable (some 8) : SMonad DetExt Unit) by
    unfold vcpuDisable disableVirtTimer vgicUpdate vcpuSaveReg; dsimp only; c10s_lv) _ (c10s_pH (some (8, true)) q)
  let w : State DetExt := { u.2 with archState := { u.2.archState with armCurrentVcpu := some (8, false) } }
  refine ⟨((), w), ?_, p.cur _, rfl⟩
  unfold vcpuSwitch; dsimp only
  refine ⟨(some (8, true), _), rfl, ?_⟩
  dsimp only
  refine ⟨((), w), ?_, rfl⟩
  unfold NonDet.when
  rw [if_pos rfl]
  exact ⟨u, hu, rfl⟩

theorem c10s_exRestore (q : Priority) : c10s_Ex (vcpuSwitch (some 8)) (some (8, true)) q (c10s_H none q) := by
  obtain ⟨u, hu, p⟩ := (show Lv (c10s_P q) (vcpuRestore 8 : SMonad DetExt Unit) by
    unfold vcpuRestore vcpuEnable restoreVirtTimer vcpuRestoreReg isIrqActive; c10s_lv) _ (c10s_pH none q)
  refine ⟨((), { u.2 with archState := { u.2.archState with armCurrentVcpu := some (8, true) } }), ?_, p.cur _, rfl⟩
  unfold vcpuSwitch; dsimp only
  refine ⟨(none, _), rfl, ?_⟩
  dsimp only
  exact ⟨u, hu, rfl⟩

theorem c10s_exEnable (q : Priority) : c10s_Ex (vcpuSwitch (some 8)) (some (8, true)) q (c10s_H (some (8, false)) q) := by
  obtain ⟨u, hu, p⟩ := (show Lv (c10s_P q) (doMachineOp isb >>= fun _ => vcpuEnable 8 : SMonad DetExt Unit) by
    unfold isb vcpuEnable restoreVirtTimer vcpuRestoreReg isIrqActive; c10s_lv) _ (c10s_pH (some (8, false)) q)
  obtain ⟨a, ha, hb⟩ := bind_mem hu
  let w : State DetExt := { u.2 with archState := { u.2.archState with armCurrentVcpu := some (8, true) } }
  refine ⟨((), w), ?_, p.cur _, rfl⟩
  unfold vcpuSwitch; dsimp only
  refine ⟨(some (8, false), _), rfl, ?_⟩
  dsimp only
  rw [if_neg (show ¬ (8 : ObjRef) ≠ 8 from fun h => h rfl)]
  unfold NonDet.when
  rw [if_pos (show ¬ false = true by decide)]
  exact ⟨a, ha, u, hb, rfl⟩

/-- The statement for one silent branch: entry pair, a run on each side, each invisible to its own start, outcomes related and different. -/
def c10s_SW (c c' : Option (ObjRef × Bool)) (v : Option ObjRef) (q q' : Priority) : Prop :=
  PasRefined wAagS (c10s_H c q) ∧ PasRefined wAagS (c10s_H c q') ∧ c10s_H c q ≠ c10s_H c q' ∧
  ∃ x y : Unit × State DetExt, x ∈ ((vcpuSwitch v : SMonad DetExt Unit) (c10s_H c q)).1 ∧ y ∈ ((vcpuSwitch v : SMonad DetExt Unit) (c10s_H c q')).1 ∧
    (ReadsEquiv wAagS (c10s_H c q) x.2 ∧ AffectsEquiv wAagS ExL.lo (c10s_H c q) x.2) ∧
    ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧ PasRefined wAagS x.2 ∧ PasRefined wAagS y.2 ∧
    x.2.archState.armCurrentVcpu = c' ∧ VtM x.2 ∧ v5s_SilVMasked wAagS ExL.lo x.2

theorem c10s_pack {c c' : Option (ObjRef × Bool)} {v : Option ObjRef} {q q' : Priority} (hne : q ≠ q') (hc : ∀ w en, c = some (w, en) → w = 8)
    (hv : ∀ new, v = some new → new = 8) (ex : ∀ p, c10s_Ex (vcpuSwitch v) c' p (c10s_H c p)) : c10s_SW c c' v q q' := by
  have P := c10s_pair hiD 3 c hne
  have run : ∀ p (x : Unit × State DetExt), x ∈ ((vcpuSwitch v : SMonad DetExt Unit) (c10s_H c p)).1 → _ := fun p x hx =>
    v5s_vcpuSwitch_silent (aag := wAagS) (l := ExL.lo) (fun n e => by rw [hv n e]; exact c10s_silent8)
      (fun w en (e : c = some (w, en)) => by rw [hc w en e]; exact c10s_silent8) (c10s_masked _ _ _ _) rfl hx
  obtain ⟨x, hx, px, cx⟩ := ex q
  obtain ⟨y, hy, py, -⟩ := ex q'
  have rx := run q x hx
  have ry := run q' y hy
  refine ⟨c10s_ref _ _ _ _, c10s_ref _ _ _ _, P.2.2, x, y, hx, hy, rx.1, (rx.1.1.symm.trans P.1).trans ry.1.1,
    (rx.1.2.symm.trans P.2.1).trans ry.1.2, fun h => hne ?_, px.1, py.1, cx, rx.2.1, rx.2.2.1⟩
  have e := px.2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans py.2.1)
  exact congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e))

variable {q q' : Priority} (hne : q ≠ q')
include hne

theorem c10s_off_witness : c10s_SW (some (8, true)) (some (8, false)) none q q' :=
  c10s_pack hne (fun _ _ e => by cases e; rfl) (fun _ e => (nomatch e)) c10s_exOff
theorem c10s_restore_witness : c10s_SW none (some (8, true)) (some 8) q q' :=
  c10s_pack hne (fun _ _ e => (nomatch e)) (fun _ e => by cases e; rfl) c10s_exRestore
theorem c10s_enable_witness : c10s_SW (some (8, false)) (some (8, true)) (some 8) q q' :=
  c10s_pack hne (fun _ _ e => by cases e; rfl) (fun _ e => by cases e; rfl) c10s_exEnable

end

end Fl4ProofsA64.P4
