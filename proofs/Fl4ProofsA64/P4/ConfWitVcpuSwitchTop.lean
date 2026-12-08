/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, `ConfWitVcpuSwitchTop`**: witnesses of the top of `vcpuSwitch` (`ConfVcpuSwitchTop`, `ConfVcpuSwitch2`):
`inval_rr`, `flush_rr`, `restoreSet_rr`, `disableSet_rr` on the runs `hS o` of `ConfWitVcpuHw` (current VCPU `6` active, two list registers), `sameSet_rr` on the same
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

theorem gw_pack {α : Type} {B : Notification → State DetExt} {Q : State DetExt → Prop} {m : SMonad DetExt α} {o o' : Notification} (hne : o ≠ o')
    (hP : ReadsEquiv wAagS (B o) (B o') ∧ AffectsEquiv wAagS ExL.lo (B o) (B o') ∧ B o ≠ B o') (r1 : PasRefined wAagS (B o)) (r2 : PasRefined wAagS (B o'))
    (e1 : ∃ x ∈ (m (B o)).1, Pn o x.2) (e2 : ∃ y ∈ (m (B o')).1, Pn o' y.2)
    (rr : ReadsRespects wAagS ExL.lo Q m) (q1 : Q (B o)) (q2 : Q (B o')) : GW B m o o' := by
  obtain ⟨x, hx, px⟩ := e1
  obtain ⟨y, hy, py⟩ := e2
  have r := rr _ _ hP.1 hP.2.1 q1 q2 x hx y hy
  refine ⟨wAagS_wfNI, r1, r2, hP.2.2, x, y, hx, hy, r.1, r.2.1, r.2.2, px.1, py.1, fun h => ?_⟩
  have e := px.2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans py.2.1)
  cases e; rfl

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

variable {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o')
include ho ho' hne

theorem vcpuInval_witness : GW hS (vcpuInvalidateActive : SMonad DetExt Unit) o o' :=
  gw_pack hne (Q := fun s => s.archState.armCurrentVcpu = some (6, true)) (hS_pair o o' hne) (hS_ref o ho) (hS_ref o' ho')
    (ex_inval (hS_pn o ho) rfl) (ex_inval (hS_pn o' ho') rfl)
    (fun s t hI hA hs ht x hx y hy => ⟨rfl, inval_rr wAagS ExL.lo (some (6, true)) hI hA hs ht hx hy⟩) rfl rfl

theorem vcpuFlush_witness : GW hS (vcpuFlush : SMonad DetExt Unit) o o' :=
  gw_pack hne (Q := CurVcpu 6 true 2) (hS_pair o o' hne) (hS_ref o ho) (hS_ref o' ho')
    (ex_flush (hS_pn o ho) ⟨rfl, rfl, _, wvc_at o⟩) (ex_flush (hS_pn o' ho') ⟨rfl, rfl, _, wvc_at o'⟩)
    (fun s t hI hA hs ht x hx y hy => ⟨rfl, flush_rr wAagS ExL.lo 6 true wvc_read 2 hI hA hs ht hx hy⟩) ⟨rfl, rfl, _, wvc_at o⟩ ⟨rfl, rfl, _, wvc_at o'⟩

end
end Fl4ProofsA64.P4
