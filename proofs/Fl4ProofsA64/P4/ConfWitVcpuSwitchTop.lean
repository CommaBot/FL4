/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuSwitchTop`**: witnesses of the top of `vcpuSwitch` (`ConfVcpuSwitchTop`, `ConfVcpuSwitch2`):
`inval_rr`, `flush_rr`, `restoreSet_rr`, `disableSet_rr` on the runs `hSvh o` of `ConfWitVcpuHw` (current VCPU `6` active, two list registers), `sameSet_rr` on the same
runs with `6` inactive. The runs differ only in the hidden notification `3`; `VTimerSt` holds with `stV`. Outcomes exist by `Lv`/`vcpuSave_rrk` from the definitions, no hook.
Each witness gives `PolicyWfNI`, `PasRefined` of both entry states and both outcomes, `s ≠ t`, related and different outcomes. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitVcpuSw
import Fl4ProofsA64.P4.ConfVcpuSwitchTop

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

theorem Pn.cur {o : Notification} {s : State DetExt} (h : Pn o s) (c : Option (ObjRef × Bool)) :
    Pn o { s with archState := { s.archState with armCurrentVcpu := c } } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩

macro "lvt2" : tactic => `(tactic| repeat' (first
  | exact Lv.pure _ | exact Lv.gets _ | exact lv_getV _ | refine lv_vupd _ _ (fun _ => ⟨rfl, rfl⟩)
  | exact Lv.lift _ | (refine Lv.modify _ (fun _ h => Pn.cur h _)) | (refine Lv.modify _ ?_; intros; trivial)
  | refine Lv.dmo (fun s ms h => Pn.mach h ms) ?_
  | (refine Lv.bind ?_ (fun _ => ?_); on_goal 2 => try (rename_i p; rcases (p : _ × _) with ⟨_, _⟩))
  | refine Lv.when (fun _ => ?_) | refine Lv.ite (fun _ => ?_) (fun _ => ?_)
  | refine Lv.mapMx (fun _ => ?_) _ | refine Lv.mapM (fun _ => ?_) _))

theorem Lv.at {P : State DetExt → Prop} {α : Type} {m : SMonad DetExt α} {s : State DetExt} (hs : P s) (h : Lv P m) : ∃ x ∈ (m s).1, P x.2 := h s hs

theorem ex_gets {α β : Type} {g : State DetExt → α} {f : α → SMonad DetExt β} {s : State DetExt} {Q : State DetExt → Prop}
    (h : ∃ x ∈ (f (g s) s).1, Q x.2) : ∃ x ∈ ((NonDet.gets g >>= f) s).1, Q x.2 := by
  obtain ⟨x, hx, hq⟩ := h
  exact ⟨x, ⟨(g s, s), rfl, hx⟩, hq⟩

/-- The witness statement for one run family `B`. -/
def GW {α : Type} (B : Notification → State DetExt) (m : SMonad DetExt α) (o o' : Notification) : Prop :=
  PolicyWfNI wAagS ∧ PasRefined wAagS (B o) ∧ PasRefined wAagS (B o') ∧ B o ≠ B o' ∧
  ∃ x y : α × State DetExt, x ∈ (m (B o)).1 ∧ y ∈ (m (B o')).1 ∧ x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧
    AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ PasRefined wAagS x.2 ∧ PasRefined wAagS y.2 ∧ x.2 ≠ y.2

theorem gw_packR {α : Type} {B : Notification → State DetExt} {Q : State DetExt → Prop} {m : SMonad DetExt α} {o o' : Notification}
    {R : Notification → State DetExt → Prop} (hR : ∀ o s, R o s → PasRefined wAagS s ∧ s.kheap 3 = some (.notification o)) (hne : o ≠ o')
    (hP : ReadsEquiv wAagS (B o) (B o') ∧ AffectsEquiv wAagS ExL.lo (B o) (B o') ∧ B o ≠ B o') (r1 : PasRefined wAagS (B o)) (r2 : PasRefined wAagS (B o'))
    (e1 : ∃ x ∈ (m (B o)).1, R o x.2) (e2 : ∃ y ∈ (m (B o')).1, R o' y.2)
    (rr : ReadsRespects wAagS ExL.lo Q m) (q1 : Q (B o)) (q2 : Q (B o')) : GW B m o o' := by
  obtain ⟨x, hx, px⟩ := e1
  obtain ⟨y, hy, py⟩ := e2
  have r := rr _ _ hP.1 hP.2.1 q1 q2 x hx y hy
  refine ⟨wAagS_wfNI, r1, r2, hP.2.2, x, y, hx, hy, r.1, r.2.1, r.2.2, (hR _ _ px).1, (hR _ _ py).1, fun h => ?_⟩
  have e := (hR _ _ px).2.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (hR _ _ py).2)
  first | exact hne (KernelObject.notification.inj (Option.some.inj e)) | exact hne (KernelObject.notification.inj (Option.some.inj e.symm)).symm

theorem gw_pack {α : Type} {B : Notification → State DetExt} {Q : State DetExt → Prop} {m : SMonad DetExt α} {o o' : Notification} (hne : o ≠ o')
    (hP : ReadsEquiv wAagS (B o) (B o') ∧ AffectsEquiv wAagS ExL.lo (B o) (B o') ∧ B o ≠ B o') (r1 : PasRefined wAagS (B o)) (r2 : PasRefined wAagS (B o'))
    (e1 : ∃ x ∈ (m (B o)).1, Pn o x.2) (e2 : ∃ y ∈ (m (B o')).1, Pn o' y.2)
    (rr : ReadsRespects wAagS ExL.lo Q m) (q1 : Q (B o)) (q2 : Q (B o')) : GW B m o o' :=
  gw_packR (fun _ _ h => ⟨h.1, h.2.1⟩) hne hP r1 r2 e1 e2 rr q1 q2

theorem ex_inval {o : Notification} {s : State DetExt} (hp : Pn o s) (hc : s.archState.armCurrentVcpu = some (6, true)) :
    ∃ x ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) s).1, Pn o x.2 := by
  unfold vcpuInvalidateActive
  refine ex_gets ?_
  simp only [hc]
  exact Lv.at hp (by lvt2)

theorem ex_flush {o : Notification} {s : State DetExt} (hp : Pn o s) (hc : CurVcpu 6 true 2 s) :
    ∃ x ∈ ((vcpuFlush : SMonad DetExt Unit) s).1, Pn o x.2 := by
  unfold vcpuFlush
  refine ex_gets ?_
  simp only [hc.1]
  unfold NonDet.when
  rw [if_pos (by simp)]
  obtain ⟨u, hu, hq⟩ := Lv.at hp (m := (vcpuSave (some (6, true)) : SMonad DetExt Unit)) (by lvt2)
  have k := (vcpuSave_rrk wvc_read : RrK wAagS ExL.lo (CurVcpu 6 true 2) _) s s (ReadsEquiv.refl wAagS s) (AffectsEquiv.refl wAagS ExL.lo s) hc hc u hu u hu
  obtain ⟨x, hx, hq2⟩ := ex_inval hq k.2.2.2.1.1
  exact ⟨x, ⟨u, hu, hx⟩, hq2⟩

theorem vag_refl (en : Bool) (n : Nat) (ms : VcpuState) : VstAgree en n ms ms := ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The runs `hSvh o` with the current VCPU `c`. -/
def cSv (c : Option (ObjRef × Bool)) (o : Notification) : State DetExt := { hSvh o with archState := { (hSvh o).archState with armCurrentVcpu := c } }

theorem cSv_pair (c : Option (ObjRef × Bool)) (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (cSv c o) (cSv c o') ∧ AffectsEquiv wAagS ExL.lo (cSv c o) (cSv c o') ∧ cSv c o ≠ cSv c o' := by
  have P := hS_pair o o' hne
  have hm : (hSvh o).machineState = (hSvh o').machineState := rfl
  have r := setCur_rr wAagS ExL.lo P.1 P.2.1 c (fun x e' _ => by rw [hm]; exact vag_refl _ _ _)
  refine ⟨r.1, r.2, fun h => hne ?_⟩
  have e := (wvc_k3 o).symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (wvc_k3 o'))
  cases e; rfl

theorem ex_sw {o : Notification} {s : State DetExt} {v : Option ObjRef} {c : Option (ObjRef × Bool)} (hp : Pn o s)
    (hc : s.archState.armCurrentVcpu = c) (hv : v = none ∨ v = some 6) (hcc : c = none ∨ ∃ e, c = some (6, e)) :
    ∃ x ∈ ((vcpuSwitch v : SMonad DetExt Unit) s).1, Pn o x.2 := by
  rcases hv with rfl | rfl <;> (unfold vcpuSwitch; refine ex_gets ?_; rw [hc]; rcases hcc with rfl | ⟨e, rfl⟩ <;> (dsimp only; exact Lv.at hp (by lvt2)))

/-! ### Two VCPUs (`6`, `7`) for `diffSet_rr` -/
def Pw (o : Notification) (s : State DetExt) : Prop :=
  PasRefined wAagS s ∧ s.kheap 3 = some (.notification o) ∧ ∀ j, (j = 6 ∨ j = 7) → ∃ g, s.kheap j = some (.archObj (.vcpu g)) ∧ g.vcpuExt.runCaller = none
theorem Pw.mach {o : Notification} {s : State DetExt} (h : Pw o s) (ms : MachineState) : Pw o { s with machineState := ms } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩
theorem Pw.cur {o : Notification} {s : State DetExt} (h : Pw o s) (c : Option (ObjRef × Bool)) :
    Pw o { s with archState := { s.archState with armCurrentVcpu := c } } :=
  ⟨PasRefined.of_noEdgeHeap h.1 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl, h.2⟩
theorem getK_eq {s : State DetExt} {k : ObjRef} {g : Vcpu} (hk : s.kheap k = some (.archObj (.vcpu g))) : getVcpu (Z := DetExt) k s = ({(g, s)}, False) := by
  have h : vcpusOf s k = some g := by
    unfold vcpusOf aobjsOf aobjOf vcpuOf optMap
    first | (simp only [optMap, hk]; done) | (simp only [optMap, hk]; rfl) | simp [optMap, hk]
  unfold getVcpu NonDet.getsMap
  rw [nd_bind_one' (show NonDet.gets vcpusOf s = ({(vcpusOf s, s)}, False) from rfl), h]
  rfl
theorem lv_getK (o : Notification) (k : ObjRef) (hk : k = 6 ∨ k = 7) : Lv (Pw o) (getVcpu (Z := DetExt) k) := fun s hs => by
  obtain ⟨g, hg, -⟩ := hs.2.2 k hk
  exact ⟨(g, s), by rw [getK_eq hg]; exact Set.mem_singleton _, hs⟩
theorem lv_vupK (o : Notification) (k : ObjRef) (hk : k = 6 ∨ k = 7) (f : Vcpu → Vcpu) (hf : ∀ v, (f v).vcpuTcb = v.vcpuTcb ∧ (f v).vcpuExt = v.vcpuExt) :
    Lv (Pw o) (vcpuUpdate (Z := DetExt) k f) := fun s hs => by
  obtain ⟨hp, k3, hv⟩ := hs
  obtain ⟨g, hg, hr⟩ := hv k hk
  have e : vcpuUpdate (Z := DetExt) k f s = ({((), updKScD s k (.archObj (.vcpu (f g))))}, False) := by
    unfold vcpuUpdate setVcpu
    rw [nd_bind_one (getK_eq hg)]
    exact setObject_eqScD hg rfl
  have n3 : k ≠ 3 := by rcases hk with rfl | rfl <;> decide
  refine ⟨_, by rw [e]; exact Set.mem_singleton _, ?_, ?_, fun j hj => ?_⟩
  · refine PasRefined.of_noEdgeHeap hp (fun x hx => Or.inr ?_) (fun x t hx ht => ?_) rfl rfl rfl
    · obtain rfl : x = k := by by_contra hn; exact hx (Function.update_of_ne hn _ _)
      exact ⟨g, f g, hg, by simp [updKScD], (hf g).1, by rw [(hf g).2]; exact hr⟩
    · obtain rfl : x = k := by by_contra hn; exact hx (Function.update_of_ne hn _ _)
      simp [updKScD] at ht
  · show Function.update s.kheap k _ 3 = _
    rw [Function.update_of_ne n3.symm]; exact k3
  · by_cases hjk : j = k
    · subst hjk; exact ⟨f g, by simp [updKScD], by rw [(hf g).2]; exact hr⟩
    · obtain ⟨g', hg', hr'⟩ := hv j hj
      exact ⟨g', by simp [updKScD, Function.update_of_ne hjk, hg'], hr'⟩

macro "lvt3" : tactic => `(tactic| repeat' (first
  | exact Lv.pure _ | exact Lv.gets _ | exact lv_getK _ _ (by first | exact Or.inl rfl | exact Or.inr rfl)
  | refine lv_vupK _ _ (by first | exact Or.inl rfl | exact Or.inr rfl) _ (fun _ => ⟨rfl, rfl⟩)
  | exact Lv.lift _ | (refine Lv.modify _ (fun _ h => Pw.cur h _)) | (refine Lv.modify _ ?_; intros; trivial)
  | refine Lv.dmo (fun s ms h => Pw.mach h ms) ?_
  | (refine Lv.bind ?_ (fun _ => ?_); on_goal 2 => try (rename_i p; rcases (p : _ × _) with ⟨_, _⟩))
  | refine Lv.when (fun _ => ?_) | refine Lv.ite (fun _ => ?_) (fun _ => ?_)
  | refine Lv.mapMx (fun _ => ?_) _ | refine Lv.mapM (fun _ => ?_) _))

theorem ex_sw7 {o : Notification} {s : State DetExt} (hp : Pw o s) (hc : s.archState.armCurrentVcpu = some (6, true)) :
    ∃ x ∈ ((vcpuSwitch (some 7) : SMonad DetExt Unit) s).1, Pw o x.2 := by
  unfold vcpuSwitch; refine ex_gets ?_; rw [hc]; dsimp only; exact Lv.at hp (by lvt3)

theorem wvc7_read : wAagS.canRead 7 := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs 7)
  have : wAagS.objAbs 7 = ExL.lo := by
    show (if (7 : ObjRef) = 3 ∨ (7 : ObjRef) = 8 ∨ (7 : ObjRef) = idleThreadPtr ∨ (7 : ObjRef) = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
    exact if_neg (by decide)
  rw [this]; exact SubjectReads.lrefl
theorem wvcV_ne : NoEdgeObj (some (.archObj (.vcpu wvcV))) := by
  simp only [NoEdgeObj]
  refine ⟨fun _ _ h => ?_, fun t h => ?_, fun vc h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ h => ?_, fun e h => ?_, fun r h => ?_⟩
  · simp [capOf] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · simp [PteIn] at h
  · simp [PoolEnt] at h

/-- The runs `hSvh o` with a second VCPU at `7`. -/
def eS (o : Notification) : State DetExt := hA (updK (wvcS o) 7 (.archObj (.vcpu wvcV)))
theorem eS_k (o : Notification) : (eS o).kheap 3 = some (.notification o) ∧ (eS o).kheap 6 = some (.archObj (.vcpu wvcV)) ∧ (eS o).kheap 7 = some (.archObj (.vcpu wvcV)) := by
  refine ⟨?_, ?_, ?_⟩
  · show Function.update (wvcS o).kheap 7 (some (.archObj (.vcpu wvcV))) 3 = _; rw [Function.update_of_ne (by decide)]; exact wvc_k3 o
  · show Function.update (wvcS o).kheap 7 (some (.archObj (.vcpu wvcV))) 6 = _; rw [Function.update_of_ne (by decide)]; exact wvc_k6 o
  · show Function.update (wvcS o).kheap 7 (some (.archObj (.vcpu wvcV))) 7 = _; simp
theorem eS_ref (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (eS o) := by
  have ne : ∀ x, (eS o).kheap x ≠ (wvcS o).kheap x → x = 7 := fun x h => by
    by_contra hx; exact h (by show Function.update (wvcS o).kheap 7 (some (.archObj (.vcpu wvcV))) x = _; rw [Function.update_of_ne hx])
  refine PasRefined.of_noEdgeHeap (wvc_refined o ho) (fun x h => Or.inl ?_) (fun x t h hk => ?_) rfl rfl rfl
  · rw [ne x h, (eS_k o).2.2]; exact wvcV_ne
  · rw [ne x h, (eS_k o).2.2] at hk; cases hk
theorem eS_pw (o : Notification) (ho : o.ntfnSc = none) : Pw o (eS o) :=
  ⟨eS_ref o ho, (eS_k o).1, fun j hj => by rcases hj with rfl | rfl; exacts [⟨_, (eS_k o).2.1, rfl⟩, ⟨_, (eS_k o).2.2, rfl⟩]⟩
theorem eS_swap (o : Notification) : updK (wvcS o) 7 (.archObj (.vcpu wvcV)) =
    tmF (updK (updK (updK (u0 maxTime) 6 (.archObj (.vcpu wvcV))) 7 (.archObj (.vcpu wvcV))) 3 (.notification o)) := by
  show ({ tmF (u0 maxTime) with kheap := Function.update (Function.update (Function.update (u0 maxTime).kheap 3 (some (.notification o))) 6 (some (.archObj (.vcpu wvcV)))) 7 (some (.archObj (.vcpu wvcV))) } : State DetExt) =
    ({ tmF (u0 maxTime) with kheap := Function.update (Function.update (Function.update (u0 maxTime).kheap 6 (some (.archObj (.vcpu wvcV)))) 7 (some (.archObj (.vcpu wvcV)))) 3 (some (.notification o)) } : State DetExt)
  rw [Function.update_comm (show (3 : ObjRef) ≠ 6 by decide), Function.update_comm (show (3 : ObjRef) ≠ 7 by decide)]
theorem eS_pair (o o' : Notification) (hne : o ≠ o') : ReadsEquiv wAagS (eS o) (eS o') ∧ AffectsEquiv wAagS ExL.lo (eS o) (eS o') ∧ eS o ≠ eS o' := by
  have R := ((ReadsEquiv.refl wAagS (updK (updK (u0 maxTime) 6 (.archObj (.vcpu wvcV))) 7 (.archObj (.vcpu wvcV)))).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF
  have A := ((AffectsEquiv.refl wAagS ExL.lo (updK (updK (u0 maxTime) 6 (.archObj (.vcpu wvcV))) 7 (.archObj (.vcpu wvcV)))).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF
  refine ⟨?_, ?_, fun h => hne ?_⟩
  · unfold eS; rw [eS_swap, eS_swap]; exact { R with states := fun d hd => StatesEquivFor.hA (R.states d hd) rfl }
  · unfold eS; rw [eS_swap, eS_swap]; exact fun hc => StatesEquivFor.hA (A hc) rfl
  · have e := (eS_k o).1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (eS_k o').1)
    cases e; rfl

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

theorem vcpuInval_witness : GW hSvh (vcpuInvalidateActive : SMonad DetExt Unit) o o' :=
  gw_pack hne (Q := fun s => s.archState.armCurrentVcpu = some (6, true)) (hS_pair o o' hne) (hSvh_ref o ho) (hSvh_ref o' ho')
    (ex_inval (hSvh_pn o ho) rfl) (ex_inval (hSvh_pn o' ho') rfl)
    (fun s t hI hA hs ht x hx y hy => ⟨rfl, inval_rr wAagS ExL.lo (some (6, true)) hI hA hs ht hx hy⟩) rfl rfl

theorem vcpuFlush_witness : GW hSvh (vcpuFlush : SMonad DetExt Unit) o o' :=
  gw_pack hne (Q := CurVcpu 6 true 2) (hS_pair o o' hne) (hSvh_ref o ho) (hSvh_ref o' ho')
    (ex_flush (hSvh_pn o ho) ⟨rfl, rfl, _, wvc_at o⟩) (ex_flush (hSvh_pn o' ho') ⟨rfl, rfl, _, wvc_at o'⟩)
    (fun s t hI hA hs ht x hx y hy => ⟨rfl, flush_rr wAagS ExL.lo 6 true wvc_read 2 hI hA hs ht hx hy⟩) ⟨rfl, rfl, _, wvc_at o⟩ ⟨rfl, rfl, _, wvc_at o'⟩

theorem sw_gw {v : Option ObjRef} {c : Option (ObjRef × Bool)} (hv : v = none ∨ v = some 6) (hc : c = none ∨ ∃ e, c = some (6, e)) :
    GW (cSv c) (vcpuSwitch v : SMonad DetExt Unit) o o' := by
  have hr : ∀ vr en, c = some (vr, en) → wAagS.canRead vr := fun vr en h => by
    rcases hc with rfl | ⟨e, rfl⟩
    · cases h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact wvc_read
  have hn : ∀ new, v = some new → wAagS.canRead new := fun new h => by
    rcases hv with rfl | rfl
    · cases h
    · obtain rfl := Option.some.inj h; exact wvc_read
  have sp : ∀ o, SwP stV 2 v c (cSv c o) := fun o => ⟨rfl, rfl, rfl,
    fun vr en h => by
      rcases hc with rfl | ⟨e, rfl⟩
      · cases h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨_, wvc_at o⟩,
    fun new h => by
      rcases hv with rfl | rfl
      · cases h
      · obtain rfl := Option.some.inj h; exact ⟨_, wvc_at o⟩⟩
  exact gw_pack hne (Q := SwP stV 2 v c) (cSv_pair c o o' hne) (Pn.cur (hSvh_pn o ho) c).1 (Pn.cur (hSvh_pn o' ho') c).1
    (ex_sw (Pn.cur (hSvh_pn o ho) c) rfl hv hc) (ex_sw (Pn.cur (hSvh_pn o' ho') c) rfl hv hc)
    (fun s t hI hA hs ht x hx y hy => ⟨rfl, vcpuSwitch_rr wAagS ExL.lo v c stV 2 (by norm_num) hr hn hI hA hs ht hx hy⟩) (sp o) (sp o')

/-- `vcpuSwitch none` from an active current VCPU: disable it (`disableSet_rr`). -/
theorem vcpuSwitchDisable_witness : GW (cSv (some (6, true))) (vcpuSwitch none : SMonad DetExt Unit) o o' := sw_gw ho ho' hne (Or.inl rfl) (Or.inr ⟨_, rfl⟩)
/-- `vcpuSwitch 6` from the same inactive VCPU: enable it (`sameSet_rr`). -/
theorem vcpuSwitchSame_witness : GW (cSv (some (6, false))) (vcpuSwitch (some 6) : SMonad DetExt Unit) o o' := sw_gw ho ho' hne (Or.inr rfl) (Or.inr ⟨_, rfl⟩)
/-- `vcpuSwitch 6` with no current VCPU: restore it (`restoreSet_rr`). -/
theorem vcpuSwitchRestore_witness : GW (cSv none) (vcpuSwitch (some 6) : SMonad DetExt Unit) o o' := sw_gw ho ho' hne (Or.inr rfl) (Or.inl rfl)
/-- `vcpuSwitch 6` from the same active VCPU: nothing to do. -/
theorem vcpuSwitchActive_witness : GW (cSv (some (6, true))) (vcpuSwitch (some 6) : SMonad DetExt Unit) o o' := sw_gw ho ho' hne (Or.inr rfl) (Or.inr ⟨_, rfl⟩)

/-- `vcpuSwitch 7` from the active VCPU `6`: two different VCPUs, `vcpuSave` then `vcpuRestore` (`diffSet_rr`). -/
theorem vcpuSwitchDiff_witness : GW eS (vcpuSwitch (some 7) : SMonad DetExt Unit) o o' :=
  gw_packR (R := Pw) (fun _ _ h => ⟨h.1, h.2.1⟩) hne (eS_pair o o' hne) (eS_ref o ho) (eS_ref o' ho')
    (ex_sw7 (eS_pw o ho) rfl) (ex_sw7 (eS_pw o' ho') rfl)
    (fun s t hI hA hs ht x hx y hy => ⟨rfl, vcpuSwitch_rr wAagS ExL.lo (some 7) (some (6, true)) stV 2 (by norm_num)
      (fun vr en h => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact wvc_read)
      (fun new h => by obtain rfl := Option.some.inj h; exact wvc7_read) hI hA hs ht hx hy⟩)
    (Q := SwP stV 2 (some 7) (some (6, true)))
    ⟨rfl, rfl, rfl, fun vr en h => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨_, by unfold vcpuAt; rw [(eS_k o).2.1]⟩, fun new h => by obtain rfl := Option.some.inj h; exact ⟨_, by unfold vcpuAt; rw [(eS_k o).2.2]⟩⟩
    ⟨rfl, rfl, rfl, fun vr en h => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨_, by unfold vcpuAt; rw [(eS_k o').2.1]⟩, fun new h => by obtain rfl := Option.some.inj h; exact ⟨_, by unfold vcpuAt; rw [(eS_k o').2.2]⟩⟩

end
end Fl4ProofsA64.P4
