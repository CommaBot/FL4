/-
P4 (DESIGN.md §9), confidentiality **C10-VcpuPres, part 1: `VcpuLink`, `VcpuDom` and `VTimerIdle` across VCPU removal**.
`dissociateVcpuTcb`, `vcpuFinalise` / the VCPU branch of `archFinaliseCap`, `fpuRelease` and `prepareThreadDelete`.
`VcpuLink` and `VTimerIdle` are preserved on their own; `VcpuDom` also needs `VcpuLink`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuSetTcb2
import Fl4ProofsA64.P4.ConfVcpuTimer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- A run of `dissociateVcpuTcb`, with what `v4b_dissoc_char` leaves open: the old link, the new TCB's domain and VCPU word,
and `s1`, the state after the optional invalidation, which fixes the machine and arch state. -/
theorem vlp_dissoc {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) σ).1) :
    ∃ (x z : Tcb) (g : Vcpu) (s1 : State DetExt),
      σ.kheap t = some (.tcb x) ∧ x.tcbArch.tcbVcpu = some vr ∧ σ.kheap vr = some (.archObj (.vcpu g)) ∧ g.vcpuTcb = some t ∧
      (s1 = σ ∨ ∃ u ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1, s1 = u.2) ∧
      s1.curDomain = σ.curDomain ∧ s1.archState.armCurrentVcpu = v4b_curAfter vr σ.archState.armCurrentVcpu ∧
      z.tcbDomain = x.tcbDomain ∧ z.tcbArch.tcbVcpu = none ∧
      y.2 = { s1 with kheap := Function.update (Function.update σ.kheap vr (some (.archObj (.vcpu { g with vcpuTcb := none })))) t (some (.tcb z)) } := by
  unfold dissociateVcpuTcb at h
  obtain ⟨a1, h1, h2⟩ := bind_mem h
  obtain ⟨x, kx, rfl⟩ := archThreadGet_mem h1
  obtain ⟨⟨g, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨kg, e2⟩ := getVcpu_mem h3
  dsimp only at kg e2
  rw [e2] at h4
  obtain ⟨a3, h5, h6⟩ := bind_mem h4
  obtain ⟨hlink, rfl⟩ := h5
  obtain ⟨a4, h7, h8⟩ := bind_mem h6
  obtain rfl : a4 = (σ.archState.armCurrentVcpu, σ) := h7
  dsimp only at h8
  obtain ⟨a5, h9, h10⟩ := bind_mem h8
  have key : (a5.2 = σ ∨ ∃ u ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1, a5.2 = u.2) ∧ a5.2.kheap = σ.kheap ∧
      a5.2.curDomain = σ.curDomain ∧ a5.2.archState.armCurrentVcpu = v4b_curAfter vr σ.archState.armCurrentVcpu := by
    by_cases hc : ∃ a, σ.archState.armCurrentVcpu = some (vr, a)
    · simp only [NonDet.when, if_pos hc] at h9
      obtain ⟨ms, e⟩ := v4b_inval_char h9
      obtain ⟨a, ha⟩ := hc
      exact ⟨Or.inr ⟨a5, h9, rfl⟩, by rw [e], by rw [e], by rw [e]; simp [v4b_curAfter, ha]⟩
    · simp only [NonDet.when, if_neg hc] at h9
      obtain rfl : a5 = ((), σ) := pure_mem h9
      refine ⟨Or.inl rfl, rfl, rfl, ?_⟩
      rcases hcur : σ.archState.armCurrentVcpu with _ | ⟨w, a⟩
      · rfl
      · have : w ≠ vr := fun e => hc ⟨a, by rw [hcur, e]⟩
        simp [v4b_curAfter, this]
  obtain ⟨k1, k2, k3, k4⟩ := key
  obtain ⟨a6, h11, h12⟩ := bind_mem h10
  unfold archThreadSet at h11
  obtain ⟨⟨tc, s6⟩, hz, h11'⟩ := bind_mem h11
  obtain ⟨hx6, e6⟩ := getsThe_mem' hz
  simp only at hx6 e6
  have etc : tc = x := by
    have a := getTcb_some hx6
    rw [k2, kx] at a
    exact (KernelObject.tcb.inj (Option.some.inj a)).symm
  rw [e6, etc] at h11'
  obtain ⟨_, _, e6'⟩ := setObject_memC h11'
  obtain ⟨a7, h13, h14⟩ := bind_mem h12
  unfold setVcpu at h13
  obtain ⟨_, _, e7⟩ := setObject_memC h13
  obtain ⟨x8, uc, k8, e8⟩ := asUser_mem h14
  have ne : t ≠ vr := fun e => by subst e; simp [kx] at kg
  have e78 : a7.2.kheap t = some (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := none } }) := by
    rw [e7, e6']; simp [updHeap, Function.update_apply, ne]
  obtain rfl : x8 = { x with tcbArch := { x.tcbArch with tcbVcpu := none } } :=
    KernelObject.tcb.inj (Option.some.inj (k8.symm.trans e78))
  refine ⟨x, { x with tcbArch := archTcbContextSet uc { x.tcbArch with tcbVcpu := none } }, g, a5.2,
    kx, hlink.1, kg, hlink.2, k1, k3, k4, rfl, rfl, ?_⟩
  have k5 : ∀ a b d : Option KernelObject, Function.update (Function.update (Function.update σ.kheap t a) vr b) t d =
      Function.update (Function.update σ.kheap vr b) t d := by
    intro a b d; funext p
    by_cases p1 : p = t <;> by_cases p2 : p = vr <;> simp [Function.update_apply, p1, p2]
  rw [e8, e7, e6']
  simp only [updHeap, k2, k5]

theorem VcpuLink.dissociate {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hL : VcpuLink σ)
    (h : y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) σ).1) : VcpuLink y.2 := by
  obtain ⟨x, z, g, s1, kx, xv, kg, gt, _, _, _, _, zv, e⟩ := vlp_dissoc h
  have ne : vr ≠ t := fun e => by subst e; simp [kx] at kg
  have hk : ∀ p, p ≠ t → p ≠ vr → y.2.kheap p = σ.kheap p := fun p a b => by rw [e]; simp [Function.update_apply, a, b]
  have yt : y.2.kheap t = some (.tcb z) := by rw [e]; simp
  have yv : y.2.kheap vr = some (.archObj (.vcpu { g with vcpuTcb := none })) := by rw [e]; simp [Function.update_apply, ne]
  have gat : vcpuAt σ vr = some g := by simp [vcpuAt, kg]
  refine ⟨fun t' tcb v e1 e2 => ?_, fun v g2 t' e1 e2 => ?_⟩
  · have n1 : t' ≠ t := fun r => by
      subst r; rw [yt] at e1; obtain rfl := KernelObject.tcb.inj (Option.some.inj e1); rw [zv] at e2; cases e2
    have n2 : t' ≠ vr := fun r => by subst r; rw [yv] at e1; cases e1
    rw [hk t' n1 n2] at e1
    obtain ⟨g', a1, a2⟩ := hL.1 t' tcb v e1 e2
    have n3 : v ≠ vr := fun r => by
      subst r; obtain rfl : g' = g := Option.some.inj (a1.symm.trans gat)
      exact n1 (Option.some.inj (a2.symm.trans gt))
    have n4 : v ≠ t := fun r => by subst r; simp [vcpuAt, kx] at a1
    exact ⟨g', by simpa [vcpuAt, hk v n4 n3] using a1, a2⟩
  · have n4 : v ≠ t := fun r => by subst r; simp [vcpuAt, yt] at e1
    have n3 : v ≠ vr := fun r => by subst r; simp [vcpuAt, yv] at e1; subst e1; cases e2
    obtain ⟨tcb, b1, b2⟩ := hL.2 v g2 t' (by simpa [vcpuAt, hk v n4 n3] using e1) e2
    have n1 : t' ≠ t := fun r => by
      subst r; obtain rfl := KernelObject.tcb.inj (Option.some.inj (b1.symm.trans kx))
      exact n3 (Option.some.inj (b2.symm.trans xv))
    have n2 : t' ≠ vr := fun r => by subst r; rw [kg] at b1; cases b1
    exact ⟨tcb, by rw [hk t' n1 n2]; exact b1, b2⟩

theorem VcpuDom.dissociate {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hL : VcpuLink σ) (hD : VcpuDom σ)
    (h : y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) σ).1) : VcpuDom y.2 := by
  obtain ⟨x, z, g, s1, kx, xv, kg, _, _, sd, sc, _, _, e⟩ := vlp_dissoc h
  have hk : ∀ p, p ≠ t → p ≠ vr → y.2.kheap p = σ.kheap p := fun p a b => by rw [e]; simp [Function.update_apply, a, b]
  intro w a hw
  have hw' : v4b_curAfter vr σ.archState.armCurrentVcpu = some (w, a) := by rw [← sc, ← hw, e]
  have hcur := v4b_cur_some hw'
  have n3 : w ≠ vr := fun r => by rw [hcur] at hw'; simp [v4b_curAfter, r] at hw'
  obtain ⟨g', t', tcb, a1, a2, a3, a4⟩ := hD w a hcur
  obtain ⟨tcb', b1, b2⟩ := hL.2 w g' t' a1 a2
  have n1 : t' ≠ t := fun r => by
    subst r; obtain rfl := KernelObject.tcb.inj (Option.some.inj (b1.symm.trans kx))
    exact n3 (Option.some.inj (b2.symm.trans xv))
  have n2 : t' ≠ vr := fun r => by subst r; rw [kg] at a3; cases a3
  have n4 : w ≠ t := fun r => by subst r; simp [vcpuAt, kx] at a1
  have yd : y.2.curDomain = σ.curDomain := by rw [e]; exact sd
  exact ⟨g', t', tcb, by simpa [vcpuAt, hk w n4 n3] using a1, a2, by rw [hk t' n1 n2]; exact a3, by rw [yd]; exact a4⟩

theorem VTimerIdle.dissociate {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hV : VTimerIdle σ)
    (h : y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) σ).1) : VTimerIdle y.2 := by
  obtain ⟨_, _, _, s1, _, _, _, _, k, _, _, _, _, e⟩ := vlp_dissoc h
  have hs : VTimerIdle s1 := by
    rcases k with rfl | ⟨u, hu, rfl⟩
    · exact hV
    · exact VTimerIdle.inval hV hu
  rw [e]; exact hs

variable {P : State DetExt → Prop}

theorem vlp_finalise (hd : ∀ a b, Kp P (dissociateVcpuTcb a b : SMonad DetExt Unit)) (v : ObjRef) :
    Kp P (vcpuFinalise v : SMonad DetExt Unit) := by
  intro σ hP y hy
  unfold vcpuFinalise at hy
  obtain ⟨⟨g, s1⟩, h1, h2⟩ := bind_mem hy
  obtain ⟨_, e⟩ := getVcpu_mem h1
  dsimp only at e h2
  rw [e] at h2
  generalize g.vcpuTcb = o at h2
  rcases o with _ | t <;> dsimp only at h2
  · obtain rfl : y = ((), σ) := h2
    exact hP
  · exact hd v t σ hP y h2

theorem vlp_archFinalise (hd : ∀ a b, Kp P (dissociateVcpuTcb a b : SMonad DetExt Unit)) (v : ObjRef) (final : Bool) :
    Kp P (Fl4SpecA64.archFinaliseCap (.vcpuCap v) final : SMonad DetExt (Cap × Cap)) := by
  unfold Fl4SpecA64.archFinaliseCap
  cases final <;> dsimp only
  · exact Kp.pure _
  · exact Kp.bind (vlp_finalise hd v) fun _ => Kp.pure _

theorem vlp_fpuRelease (hF : ∀ σ mr, P σ → P (fpuOff σ mr)) (t : ObjRef) : Kp P (Fl4SpecA64.fpuRelease t : SMonad DetExt Unit) := by
  intro σ hP y hy
  unfold Fl4SpecA64.fpuRelease at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hy
  obtain rfl : a = (σ.archState.armCurrentFpuOwner, σ) := ha
  unfold NonDet.when at h1
  split at h1
  · obtain ⟨mr, rfl⟩ := switchLocalFpuOwner_none_eval h1
    exact hF _ _ hP
  · obtain rfl : y = ((), σ) := h1
    exact hP

theorem vlp_prepareDelete (hd : ∀ a b, Kp P (dissociateVcpuTcb a b : SMonad DetExt Unit)) (hF : ∀ σ mr, P σ → P (fpuOff σ mr))
    (t : ObjRef) : Kp P (Fl4SpecA64.prepareThreadDelete t : SMonad DetExt Unit) := by
  intro σ hP y hy
  unfold Fl4SpecA64.prepareThreadDelete at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hy
  obtain ⟨x, _, rfl⟩ := archThreadGet_mem ha
  dsimp only at h1
  generalize x.tcbArch.tcbVcpu = o at h1
  rcases o with _ | v <;> dsimp only at h1
  · exact vlp_fpuRelease hF t σ hP y h1
  · obtain ⟨u, hu, h2⟩ := bind_mem h1
    exact vlp_fpuRelease hF t u.2 (hd v t σ hP u hu) y h2

theorem vlp_link_dis (a b : ObjRef) : Kp VcpuLink (dissociateVcpuTcb a b : SMonad DetExt Unit) := fun _ h _ hy => VcpuLink.dissociate h hy
theorem vlp_idle_dis (a b : ObjRef) : Kp VTimerIdle (dissociateVcpuTcb a b : SMonad DetExt Unit) := fun _ h _ hy => VTimerIdle.dissociate h hy
theorem vlp_dom_dis (a b : ObjRef) : Kp (fun σ => VcpuLink σ ∧ VcpuDom σ) (dissociateVcpuTcb a b : SMonad DetExt Unit) :=
  fun _ h _ hy => ⟨VcpuLink.dissociate h.1 hy, VcpuDom.dissociate h.1 h.2 hy⟩
theorem vlp_link_off (σ : State DetExt) (mr : MachineStateRest) (h : VcpuLink σ) : VcpuLink (fpuOff σ mr) := (VKeep.off σ mr).link h
theorem vlp_idle_off (σ : State DetExt) (mr : MachineStateRest) (h : VTimerIdle σ) : VTimerIdle (fpuOff σ mr) := h
theorem vlp_dom_off (σ : State DetExt) (mr : MachineStateRest) (h : VcpuLink σ ∧ VcpuDom σ) :
    VcpuLink (fpuOff σ mr) ∧ VcpuDom (fpuOff σ mr) := ⟨vlp_link_off σ mr h.1, (VKeep.off σ mr).dom h.2⟩

/-- `vcpuFinalise` and the VCPU branch of `archFinaliseCap`. -/
theorem VcpuLink.finaliseVcpu (v : ObjRef) (final : Bool) :
    Kp VcpuLink (vcpuFinalise v : SMonad DetExt Unit) ∧ Kp VcpuLink (Fl4SpecA64.archFinaliseCap (.vcpuCap v) final : SMonad DetExt (Cap × Cap)) :=
  ⟨vlp_finalise vlp_link_dis v, vlp_archFinalise vlp_link_dis v final⟩
theorem VTimerIdle.finaliseVcpu (v : ObjRef) (final : Bool) :
    Kp VTimerIdle (vcpuFinalise v : SMonad DetExt Unit) ∧ Kp VTimerIdle (Fl4SpecA64.archFinaliseCap (.vcpuCap v) final : SMonad DetExt (Cap × Cap)) :=
  ⟨vlp_finalise vlp_idle_dis v, vlp_archFinalise vlp_idle_dis v final⟩
theorem VcpuDom.finaliseVcpu (v : ObjRef) (final : Bool) :
    Kp (fun σ => VcpuLink σ ∧ VcpuDom σ) (vcpuFinalise v : SMonad DetExt Unit) ∧
    Kp (fun σ => VcpuLink σ ∧ VcpuDom σ) (Fl4SpecA64.archFinaliseCap (.vcpuCap v) final : SMonad DetExt (Cap × Cap)) :=
  ⟨vlp_finalise vlp_dom_dis v, vlp_archFinalise vlp_dom_dis v final⟩

/-- `fpuRelease` and `prepareThreadDelete`. -/
theorem VcpuLink.threadDelete (t : ObjRef) :
    Kp VcpuLink (Fl4SpecA64.fpuRelease t : SMonad DetExt Unit) ∧ Kp VcpuLink (Fl4SpecA64.prepareThreadDelete t : SMonad DetExt Unit) :=
  ⟨vlp_fpuRelease vlp_link_off t, vlp_prepareDelete vlp_link_dis vlp_link_off t⟩
theorem VTimerIdle.threadDelete (t : ObjRef) :
    Kp VTimerIdle (Fl4SpecA64.fpuRelease t : SMonad DetExt Unit) ∧ Kp VTimerIdle (Fl4SpecA64.prepareThreadDelete t : SMonad DetExt Unit) :=
  ⟨vlp_fpuRelease vlp_idle_off t, vlp_prepareDelete vlp_idle_dis vlp_idle_off t⟩
theorem VcpuDom.threadDelete (t : ObjRef) :
    Kp (fun σ => VcpuLink σ ∧ VcpuDom σ) (Fl4SpecA64.fpuRelease t : SMonad DetExt Unit) ∧
    Kp (fun σ => VcpuLink σ ∧ VcpuDom σ) (Fl4SpecA64.prepareThreadDelete t : SMonad DetExt Unit) :=
  ⟨vlp_fpuRelease vlp_dom_off t, vlp_prepareDelete vlp_dom_dis vlp_dom_off t⟩

end

end Fl4ProofsA64.P4
