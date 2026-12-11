/-
P4 (DESIGN.md §9), confidentiality **C10-VcpuPres, part 2: `VcpuLink`, `VcpuDom` and `VTimerIdle` across `associateVcpuTcb`**.
`VcpuLink` and `VTimerIdle` are preserved on their own. `VcpuDom` also needs `VcpuLink` and the one-state premise that the thread,
if it is the current one, is in the current domain. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuLinkPres

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- The two writes that make the new link. -/
def vlp2_link (S : State DetExt) (vr t : ObjRef) (x : Tcb) (g : Vcpu) : State DetExt :=
  updHeap (updHeap S t (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := some vr } })) vr (.archObj (.vcpu { g with vcpuTcb := some t }))

/-- `associateVcpuTcb` after both old links are gone. -/
def vlp2_tail (vr t : ObjRef) (v : Vcpu) : SMonad DetExt Unit := do
  archThreadSet (fun x => { x with tcbVcpu := some vr }) t
  setVcpu vr { v with vcpuTcb := some t }
  let ct ← NonDet.gets fun s : State DetExt => s.curThread
  NonDet.when (t = ct) (vcpuSwitch (some vr))

theorem vlp2_tail_run {vr t : ObjRef} {v g : Vcpu} {x : Tcb} {S : State DetExt} {y : Unit × State DetExt}
    (kt : S.kheap t = some (.tcb x)) (hv : ({ v with vcpuTcb := some t } : Vcpu) = { g with vcpuTcb := some t })
    (h : y ∈ ((vlp2_tail vr t v) S).1) :
    y ∈ ((NonDet.when (t = S.curThread) (vcpuSwitch (some vr)) : SMonad DetExt Unit) (vlp2_link S vr t x g)).1 := by
  unfold vlp2_tail at h
  obtain ⟨a, h1, h2⟩ := bind_mem h
  unfold archThreadSet at h1
  obtain ⟨⟨tc, s1⟩, hz, h1'⟩ := bind_mem h1
  obtain ⟨hx, e1⟩ := getsThe_mem' hz
  simp only at hx e1
  have etc : tc = x := by
    have k := getTcb_some hx
    rw [kt] at k
    exact (KernelObject.tcb.inj (Option.some.inj k)).symm
  rw [e1, etc] at h1'
  obtain ⟨_, _, ea⟩ := setObject_memC h1'
  obtain ⟨b, h3, h4⟩ := bind_mem h2
  unfold setVcpu at h3
  obtain ⟨_, _, eb⟩ := setObject_memC h3
  obtain ⟨c, h5, h6⟩ := bind_mem h4
  obtain rfl : c = (b.2.curThread, b.2) := h5
  have e3 : b.2 = vlp2_link S vr t x g := by rw [eb, ea, hv]; rfl
  dsimp only at h6
  rw [e3] at h6
  exact h6

/-- A run of `associateVcpuTcb`: a state `S` without either old link (keeping whatever `dissociateVcpuTcb` keeps), the two writes, the switch. -/
theorem vlp2_run {P : State DetExt → Prop} (hd : ∀ a b, Kp P (dissociateVcpuTcb a b : SMonad DetExt Unit))
    {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hP : P σ)
    (h : y ∈ ((associateVcpuTcb vr t : SMonad DetExt Unit) σ).1) :
    ∃ (S : State DetExt) (x x0 : Tcb) (g : Vcpu), P S ∧ σ.kheap t = some (.tcb x0) ∧ x.tcbDomain = x0.tcbDomain ∧
      S.curThread = σ.curThread ∧ S.curDomain = σ.curDomain ∧ S.kheap t = some (.tcb x) ∧ x.tcbArch.tcbVcpu = none ∧
      S.kheap vr = some (.archObj (.vcpu g)) ∧ g.vcpuTcb = none ∧
      y ∈ ((NonDet.when (t = S.curThread) (vcpuSwitch (some vr)) : SMonad DetExt Unit) (vlp2_link S vr t x g)).1 := by
  have cur : ∀ {a b : ObjRef} {s : State DetExt} {u : Unit × State DetExt}, u ∈ ((dissociateVcpuTcb a b : SMonad DetExt Unit) s).1 →
      u.2.curThread = s.curThread ∧ u.2.curDomain = s.curDomain := fun hu => by
    obtain ⟨_, _, _, _, _, e⟩ := v4b_dissoc_char hu
    rw [e]; exact ⟨rfl, rfl⟩
  have rest : ∀ (s : State DetExt) (x x0 : Tcb), P s → σ.kheap t = some (.tcb x0) → x.tcbDomain = x0.tcbDomain →
      s.curThread = σ.curThread → s.curDomain = σ.curDomain → s.kheap t = some (.tcb x) → x.tcbArch.tcbVcpu = none →
      y ∈ ((v4b_rest vr t) s).1 → ∃ (S : State DetExt) (x x0 : Tcb) (g : Vcpu), P S ∧ σ.kheap t = some (.tcb x0) ∧
        x.tcbDomain = x0.tcbDomain ∧ S.curThread = σ.curThread ∧ S.curDomain = σ.curDomain ∧ S.kheap t = some (.tcb x) ∧
        x.tcbArch.tcbVcpu = none ∧ S.kheap vr = some (.archObj (.vcpu g)) ∧ g.vcpuTcb = none ∧
        y ∈ ((NonDet.when (t = S.curThread) (vcpuSwitch (some vr)) : SMonad DetExt Unit) (vlp2_link S vr t x g)).1 := by
    intro s x x0 hs k0 hdom hct hcd kt xv h
    unfold v4b_rest at h
    obtain ⟨⟨v, s1⟩, h1, h2⟩ := bind_mem h
    obtain ⟨kv, e1⟩ := getVcpu_mem h1
    dsimp only at kv e1 h2
    rw [e1] at h2
    obtain ⟨o, ho⟩ : ∃ o, v.vcpuTcb = o := ⟨_, rfl⟩
    rw [ho] at h2
    rcases o with _ | q <;> dsimp only at h2
    · have h3 : y ∈ ((vlp2_tail vr t v) s).1 := h2
      exact ⟨s, x, x0, v, hs, k0, hdom, hct, hcd, kt, xv, kv, ho, vlp2_tail_run kt rfl h3⟩
    · obtain ⟨u, hu, h3⟩ := bind_mem h2
      have h4 : y ∈ ((vlp2_tail vr t v) u.2).1 := h3
      obtain ⟨xq, _, g1, _, kq, qv, kg, _, _, _, _, _, _, e⟩ := vlp_dissoc hu
      obtain rfl : g1 = v := ArchKernelObj.vcpu.inj (KernelObject.archObj.inj (Option.some.inj (kg.symm.trans kv)))
      have n1 : t ≠ q := fun r => by
        subst r; obtain rfl := KernelObject.tcb.inj (Option.some.inj (kq.symm.trans kt)); rw [xv] at qv; cases qv
      have n2 : t ≠ vr := fun r => by subst r; rw [kt] at kv; cases kv
      have n3 : vr ≠ q := fun r => by subst r; rw [kq] at kv; cases kv
      have kt' : u.2.kheap t = some (.tcb x) := by rw [e]; simp [Function.update_apply, n1, n2, kt]
      have kv' : u.2.kheap vr = some (.archObj (.vcpu { g1 with vcpuTcb := none })) := by rw [e]; simp [Function.update_apply, n3]
      exact ⟨u.2, x, x0, _, hd vr q s hs u hu, k0, hdom, (cur hu).1.trans hct, (cur hu).2.trans hcd, kt', xv, kv', rfl,
        vlp2_tail_run kt' rfl h4⟩
  unfold associateVcpuTcb at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  obtain ⟨x0, k0, rfl⟩ := archThreadGet_mem ha
  dsimp only at h1
  obtain ⟨o, ho⟩ : ∃ o, x0.tcbArch.tcbVcpu = o := ⟨_, rfl⟩
  rw [ho] at h1
  rcases o with _ | p <;> dsimp only at h1
  · exact rest σ x0 x0 hP k0 rfl rfl rfl k0 ho h1
  · obtain ⟨u, hu, h2⟩ := bind_mem h1
    obtain ⟨xt, z, _, _, kx, _, _, _, _, _, _, zd, zv, e⟩ := vlp_dissoc hu
    obtain rfl : xt = x0 := KernelObject.tcb.inj (Option.some.inj (kx.symm.trans k0))
    exact rest u.2 z xt (hd p t σ hP u hu) k0 zd (cur hu).1 (cur hu).2 (by rw [e]; simp) zv h2

theorem vlp2_link_VcpuLink {S : State DetExt} {vr t : ObjRef} {x : Tcb} {g : Vcpu} (hL : VcpuLink S) (kt : S.kheap t = some (.tcb x))
    (xv : x.tcbArch.tcbVcpu = none) (kv : S.kheap vr = some (.archObj (.vcpu g))) (gv : g.vcpuTcb = none) :
    VcpuLink (vlp2_link S vr t x g) := by
  have ne : t ≠ vr := fun r => by subst r; rw [kt] at kv; cases kv
  have hk : ∀ p, p ≠ t → p ≠ vr → (vlp2_link S vr t x g).kheap p = S.kheap p := fun p a b => by
    simp [vlp2_link, updHeap, Function.update_apply, a, b]
  have yt : (vlp2_link S vr t x g).kheap t = some (.tcb { x with tcbArch := { x.tcbArch with tcbVcpu := some vr } }) := by
    simp [vlp2_link, updHeap, Function.update_apply, ne]
  have yv : (vlp2_link S vr t x g).kheap vr = some (.archObj (.vcpu { g with vcpuTcb := some t })) := by simp [vlp2_link, updHeap]
  refine ⟨fun t' tcb v e1 e2 => ?_, fun v g2 t' e1 e2 => ?_⟩
  · by_cases n1 : t' = t
    · subst n1; rw [yt] at e1; obtain rfl := KernelObject.tcb.inj (Option.some.inj e1); obtain rfl := Option.some.inj e2
      exact ⟨{ g with vcpuTcb := some t' }, by simp [vcpuAt, yv], rfl⟩
    have n2 : t' ≠ vr := fun r => by subst r; rw [yv] at e1; cases e1
    rw [hk t' n1 n2] at e1
    obtain ⟨g', a1, a2⟩ := hL.1 t' tcb v e1 e2
    have n3 : v ≠ vr := fun r => by
      subst r; simp [vcpuAt, kv] at a1; subst a1; rw [gv] at a2; cases a2
    have n4 : v ≠ t := fun r => by subst r; simp [vcpuAt, kt] at a1
    exact ⟨g', by simpa [vcpuAt, hk v n4 n3] using a1, a2⟩
  · by_cases n3 : v = vr
    · subst n3; simp [vcpuAt, yv] at e1; subst e1; obtain rfl := Option.some.inj e2
      exact ⟨_, yt, rfl⟩
    have n4 : v ≠ t := fun r => by subst r; simp [vcpuAt, yt] at e1
    obtain ⟨tcb, b1, b2⟩ := hL.2 v g2 t' (by simpa [vcpuAt, hk v n4 n3] using e1) e2
    have n1 : t' ≠ t := fun r => by
      subst r; obtain rfl := KernelObject.tcb.inj (Option.some.inj (b1.symm.trans kt)); rw [xv] at b2; cases b2
    have n2 : t' ≠ vr := fun r => by subst r; rw [kv] at b1; cases b1
    exact ⟨tcb, by rw [hk t' n1 n2]; exact b1, b2⟩

theorem vlp2_link_VcpuDom {S : State DetExt} {vr t : ObjRef} {x : Tcb} {g : Vcpu} (hL : VcpuLink S) (hD : VcpuDom S)
    (kt : S.kheap t = some (.tcb x)) (xv : x.tcbArch.tcbVcpu = none) (kv : S.kheap vr = some (.archObj (.vcpu g))) (gv : g.vcpuTcb = none) :
    VcpuDom (vlp2_link S vr t x g) := by
  intro w a hw
  obtain ⟨g', t', tcb, a1, a2, a3, a4⟩ := hD w a hw
  have n3 : w ≠ vr := fun r => by subst r; simp [vcpuAt, kv] at a1; subst a1; rw [gv] at a2; cases a2
  have n4 : w ≠ t := fun r => by subst r; simp [vcpuAt, kt] at a1
  obtain ⟨tcb', b1, b2⟩ := hL.2 w g' t' a1 a2
  have n1 : t' ≠ t := fun r => by
    subst r; obtain rfl := KernelObject.tcb.inj (Option.some.inj (b1.symm.trans kt)); rw [xv] at b2; cases b2
  have n2 : t' ≠ vr := fun r => by subst r; rw [kv] at a3; cases a3
  have hk : ∀ p, p ≠ t → p ≠ vr → (vlp2_link S vr t x g).kheap p = S.kheap p := fun p a b => by
    simp [vlp2_link, updHeap, Function.update_apply, a, b]
  exact ⟨g', t', tcb, by simpa [vcpuAt, hk w n4 n3] using a1, a2, by rw [hk t' n1 n2]; exact a3, a4⟩

theorem VcpuLink.associate {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hL : VcpuLink σ)
    (h : y ∈ ((associateVcpuTcb vr t : SMonad DetExt Unit) σ).1) : VcpuLink y.2 := by
  obtain ⟨S, x, _, g, hS, _, _, _, _, kt, xv, kv, gv, hy⟩ := vlp2_run vlp_link_dis hL h
  exact Kp.when (Kp.switch Stab.link (fun _ _ h => h) _) _ (vlp2_link_VcpuLink hS kt xv kv gv) y hy

theorem VTimerIdle.associate {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hV : VTimerIdle σ)
    (h : y ∈ ((associateVcpuTcb vr t : SMonad DetExt Unit) σ).1) : VTimerIdle y.2 := by
  obtain ⟨S, x, _, g, hS, _, _, _, _, _, _, _, _, hy⟩ := vlp2_run vlp_idle_dis hV h
  have h3 : VTimerIdle (vlp2_link S vr t x g) := hS
  unfold NonDet.when at hy
  split at hy
  · exact VTimerIdle.switch h3 _ hy
  · obtain rfl : y = ((), _) := hy; exact h3

theorem VcpuDom.associate {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt} (hL : VcpuLink σ) (hD : VcpuDom σ)
    (hcur : ∀ x, σ.kheap t = some (.tcb x) → t = σ.curThread → x.tcbDomain = σ.curDomain)
    (h : y ∈ ((associateVcpuTcb vr t : SMonad DetExt Unit) σ).1) : VcpuDom y.2 := by
  obtain ⟨S, x, x0, g, hS, k0, hdom, hct, hcd, kt, xv, kv, gv, hy⟩ := vlp2_run vlp_dom_dis ⟨hL, hD⟩ h
  have d3 := vlp2_link_VcpuDom hS.1 hS.2 kt xv kv gv
  unfold NonDet.when at hy
  split at hy
  next c =>
    have ne : t ≠ vr := fun r => by subst r; rw [kt] at kv; cases kv
    refine VcpuDom.switch d3 (fun new e => ?_) hy
    obtain rfl := Option.some.inj e
    exact ⟨{ g with vcpuTcb := some t }, t, { x with tcbArch := { x.tcbArch with tcbVcpu := some vr } },
      by simp [vcpuAt, vlp2_link, updHeap], rfl, by simp [vlp2_link, updHeap, Function.update_apply, ne],
      hdom.trans ((hcur x0 k0 (c.trans hct)).trans hcd.symm)⟩
  next => obtain rfl : y = ((), _) := hy; exact d3

end

end Fl4ProofsA64.P4
