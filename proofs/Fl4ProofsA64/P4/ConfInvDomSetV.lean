/-
P4 (DESIGN.md §9), confidentiality **C11-A1a: `invokeDomainSet` with a current VCPU** (`DomSetPre` without "no current VCPU").

`archPrepareSetDomain p d` flushes the current VCPU when the domain changes and the VCPU is `p`'s. With `p` readable and its VCPU
labelled as `p` is, the two runs agree on that test (`EquivHyp`), so both flush (`flush_rr`) or neither does. Then the FPU release and
`setDomain_rr`, as in `ConfInvDomSet`. Premises: [S] `NoSwitch`; `VcpuLink` and the VCPU label fact (single state). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvDomSet
import Fl4ProofsA64.P4.ConfVcpuTimer

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- `vcpuFlush` keeps `p`'s TCB and the scheduler action. -/
theorem dsv_kpFlush (p : ObjRef) (x0 : Tcb) (a : SchedulerAction) :
    Kp (fun σ : State DetExt => σ.kheap p = some (.tcb x0) ∧ σ.schedulerAction = a) (vcpuFlush : SMonad DetExt Unit) := by
  have hS : Stab (fun σ : State DetExt => σ.kheap p = some (.tcb x0) ∧ σ.schedulerAction = a) := by
    refine ⟨fun _ _ h => h, fun vr f σ g _ h hg => ⟨?_, h.2⟩⟩
    have e : p ≠ vr := fun r => by subst r; simp [vcpuAt, h.1] at hg
    simpa [updHeap, Function.update_apply, e] using h.1
  obtain ⟨sv, _, _, ds⟩ := Stab.ops hS
  intro σ hP y h
  unfold vcpuFlush at h
  obtain ⟨b, hb, h1⟩ := bind_mem h
  obtain rfl : b = (σ.archState.armCurrentVcpu, σ) := hb
  unfold NonDet.when at h1
  by_cases e : σ.archState.armCurrentVcpu ≠ none
  · rw [if_pos e] at h1
    obtain ⟨u, hu, h2⟩ := bind_mem h1
    have P1 := sv _ σ hP u hu
    rcases vt_inval h2 with ⟨w, hw, rfl⟩ | ⟨rfl, _⟩
    · exact ds none _ P1 w hw
    · exact P1
  · rw [if_neg e] at h1
    obtain rfl : y = ((), σ) := h1
    exact hP

/-- One run of `vcpuFlushIfCurrent p`: a flush exactly when `p`'s VCPU word is the current one. -/
theorem dsv_eval {p : ObjRef} {x0 : Tcb} {σ : State DetExt} (k : σ.kheap p = some (.tcb x0)) {z : Unit × State DetExt}
    (hz : z ∈ ((vcpuFlushIfCurrent p : SMonad DetExt Unit) σ).1) :
    (x0.tcbArch.tcbVcpu = σ.archState.armCurrentVcpu.map Prod.fst ∧ z ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1) ∨
    (x0.tcbArch.tcbVcpu ≠ σ.archState.armCurrentVcpu.map Prod.fst ∧ z = ((), σ)) := by
  unfold vcpuFlushIfCurrent at hz
  obtain ⟨a, ha, h1⟩ := bind_mem hz
  obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  obtain ⟨b, hb, h2⟩ := bind_mem h1
  obtain ⟨tcb, k', rfl⟩ := archThreadGet_mem hb
  obtain rfl : tcb = x0 := by rw [k] at k'; exact (KernelObject.tcb.inj (Option.some.inj k')).symm
  rcases when_memS h2 with ⟨c, h3⟩ | ⟨c, e⟩
  · exact Or.inl ⟨c, h3⟩
  · exact Or.inr ⟨c, e⟩

/-- **`vcpuFlushIfCurrent p` in two runs**, `p` readable: both runs flush or both do nothing. -/
theorem dsv_flushIf_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef} {x0 : Tcb}
    (hp : aag.canRead p) (ks : s.kheap p = some (.tcb x0)) (lab : ∀ v, x0.tcbArch.tcbVcpu = some v → aag.objAbs v = aag.objAbs p)
    (ls : VcpuLink s) (lt : VcpuLink t) {x y : Unit × State DetExt} (hx : x ∈ ((vcpuFlushIfCurrent p : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((vcpuFlushIfCurrent p : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have kt : t.kheap p = some (.tcb x0) := (kheap_eq_of_obs hI hA (Or.inl hp)) ▸ ks
  have noop : ∀ σ : State DetExt, σ.archState.armCurrentVcpu = none → ∀ z ∈ ((vcpuFlush : SMonad DetExt Unit) σ).1, z = ((), σ) :=
    fun σ e0 z hz => by
      unfold vcpuFlush at hz
      obtain ⟨a, ha, k⟩ := bind_mem hz
      obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
      unfold NonDet.when at k
      rw [if_neg (by simp [e0])] at k
      exact k
  rcases hv : x0.tcbArch.tcbVcpu with _ | v
  · have same : ∀ σ : State DetExt, σ.kheap p = some (.tcb x0) → ∀ z ∈ ((vcpuFlushIfCurrent p : SMonad DetExt Unit) σ).1, z = ((), σ) :=
      fun σ k z hz => by
        rcases dsv_eval k hz with ⟨c, h⟩ | ⟨-, e⟩
        · rw [hv] at c
          exact noop σ (Option.map_eq_none_iff.1 c.symm) z h
        · exact e
    rw [same s ks x hx, same t kt y hy]
    exact ⟨hI, hA⟩
  have hcv : aag.canRead v := by
    show SubjectReads aag.policy aag.subject (aag.objAbs v)
    rw [lab v hv]; exact hp
  have h := hI.states (aag.objAbs v) hcv
  unfold StatesEquivForLabels at h
  obtain ⟨hn, hc, -⟩ := h.hyp v rfl
  have isCur : ∀ c : Option (ObjRef × Bool), some v = c.map Prod.fst ↔ ∃ en, curVcpuOf c v = some en := fun c => by
    rcases c with _ | ⟨w, b⟩
    · simp [curVcpuOf]
    · by_cases e : v = w <;> simp [curVcpuOf, e]
  rcases dsv_eval ks hx with ⟨cs, fs⟩ | ⟨cs, es⟩ <;> rcases dsv_eval kt hy with ⟨ct, ft⟩ | ⟨ct, et⟩ <;> simp only [hv, ne_eq, isCur] at cs ct
  · obtain ⟨en, es⟩ := cs
    have et : curVcpuOf t.archState.armCurrentVcpu v = some en := hc ▸ es
    have cur : ∀ c : Option (ObjRef × Bool), curVcpuOf c v = some en → c = some (v, en) := fun c e => by
      rcases c with _ | ⟨w, b⟩
      · cases e
      · by_cases q : v = w
        · subst q; simp [curVcpuOf] at e; rw [e]
        · simp [curVcpuOf, q] at e
    obtain ⟨gs, ks1, -⟩ := ls.1 p x0 v ks hv
    obtain ⟨gt, kt1, -⟩ := lt.1 p x0 v kt hv
    exact flush_rr aag l v en hcv _ hI hA ⟨cur _ es, rfl, gs, ks1⟩ ⟨cur _ et, hn.symm, gt, kt1⟩ fs ft
  · exact absurd (hc ▸ cs) ct
  · exact absurd (hc.symm ▸ ct) cs
  · rw [es, et]
    exact ⟨hI, hA⟩

/-- `DomSetPre` with the current VCPU allowed: `VcpuLink`, and `p`'s VCPU carries `p`'s label, instead of "no current VCPU". -/
def DomSetPreV (aag : PASA L) (p : ObjRef) (s : State DetExt) : Prop :=
  aag.canRead p ∧ (∃ x, s.kheap p = some (.tcb x) ∧ (∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∧
    ∀ v, x.tcbArch.tcbVcpu = some v → aag.objAbs v = aag.objAbs p) ∧ NoSwitch s ∧ VcpuLink s

/-- **`invokeSetDomain` respects the equivalence, with a current VCPU.** -/
theorem invokeSetDomain_rrV (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef} {d : Domain}
    (hs : DomSetPreV aag p s) (ht : DomSetPreV aag p t) {x y : Unit × State DetExt} (hx : x ∈ ((invokeSetDomain p d : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeSetDomain p d : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨hp, ⟨x0, ks, hsc, lab⟩, ns, ls⟩ := hs; obtain ⟨-, -, nt, lt⟩ := ht
  have kt : t.kheap p = some (.tcb x0) := (kheap_eq_of_obs hI hA (Or.inl hp)) ▸ ks
  unfold invokeSetDomain archPrepareSetDomain at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx; obtain ⟨b, hb, g1⟩ := bind_mem hy
  obtain ⟨c, hc, ha1⟩ := bind_mem ha; obtain ⟨c', hc', hb1⟩ := bind_mem hb
  obtain rfl : c = (s.curDomain, s) := hc; obtain rfl : c' = (t.curDomain, t) := hc'
  have hd : s.curDomain = t.curDomain := hI.curDomain
  rcases when_memS ha1 with ⟨ne, ha2⟩ | ⟨ne, es⟩ <;> rcases when_memS hb1 with ⟨ne', hb2⟩ | ⟨ne', et⟩
  rotate_left
  · exact absurd (hd ▸ ne) ne'
  · exact absurd (hd.symm ▸ ne') ne
  · rw [es] at h1; rw [et] at g1
    exact setDomain_rr aag l hI hA hp ks hsc ns nt h1 g1
  obtain ⟨u, hu, ha3⟩ := bind_mem ha2; obtain ⟨w, hw, hb3⟩ := bind_mem hb2
  obtain ⟨I1, A1⟩ := dsv_flushIf_rr aag l hI hA hp ks lab ls lt hu hw
  have keep : ∀ σ : State DetExt, σ.kheap p = some (.tcb x0) → NoSwitch σ → ∀ z ∈ ((vcpuFlushIfCurrent p : SMonad DetExt Unit) σ).1,
      z.2.kheap p = some (.tcb x0) ∧ NoSwitch z.2 := fun σ k n z hz => by
    rcases dsv_eval k hz with ⟨-, f⟩ | ⟨-, e⟩
    · have q := dsv_kpFlush p x0 σ.schedulerAction σ ⟨k, rfl⟩ z f
      exact ⟨q.1, fun r => q.2 ▸ n r⟩
    · rw [e]; exact ⟨k, n⟩
  obtain ⟨k1, n1⟩ := keep s ks ns u hu; obtain ⟨-, n2⟩ := keep t kt nt w hw
  have rel : ∀ σ : State DetExt, ∀ z ∈ ((fpuRelease p : SMonad DetExt Unit) σ).1,
      (σ.archState.armCurrentFpuOwner = some p ∧ ∃ mr, z = ((), fpuOff σ mr)) ∨ (σ.archState.armCurrentFpuOwner ≠ some p ∧ z = ((), σ)) := fun σ z hz => by
    unfold fpuRelease at hz
    obtain ⟨o, ho, h2⟩ := bind_mem hz; obtain rfl : o = (σ.archState.armCurrentFpuOwner, σ) := ho
    rcases when_memS h2 with ⟨c, h3⟩ | ⟨c, e⟩
    · exact Or.inl ⟨c, switchLocalFpuOwner_none_eval h3⟩
    · exact Or.inr ⟨c, e⟩
  have agree := fpuOwner_agree I1 hp
  rcases rel _ a ha3 with ⟨os, mr, es⟩ | ⟨os, es⟩ <;> rcases rel _ b hb3 with ⟨ot, mr', et⟩ | ⟨ot, et⟩
  · rw [es] at h1; rw [et] at g1
    have k' : (fpuOff u.2 mr).kheap p = some (.tcb (fpuTcb u.2.machineState.fpuState x0)) := show fpuKh u.2 p = _ by simp [fpuKh, os, k1]
    exact setDomain_rr aag l (I1.fpuOff mr mr') (A1.fpuOff mr mr') hp k' (fun sc h => hsc sc h) n1 n2 h1 g1
  · exact absurd (agree.1 os) ot
  · exact absurd (agree.2 ot) os
  · rw [es] at h1; rw [et] at g1
    exact setDomain_rr aag l I1 A1 hp k1 hsc n1 n2 h1 g1

/-- **The `invokeDomainSet` arm of `performInvocation`, with a current VCPU.** -/
theorem perf_domainSetV (aag : PASA L) (l : L) (block call canDonate : Bool) (p : ObjRef) (d : Domain) :
    PerfArm aag l (DomSetPreV aag p) (performInvocation block call canDonate (.invokeDomain (.invokeDomainSet p d))) := fun _ _ hI hA hs ht =>
  perfLiftRet_rr aag l (n := invokeDomain (.invokeDomainSet p d)) fun _ hx _ hy => invokeSetDomain_rrV aag l hI hA hs ht hx hy

end

end Fl4ProofsA64.P4
