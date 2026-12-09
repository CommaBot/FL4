/-
P4 (DESIGN.md §9), confidentiality **C10-V5, stage 2a: `ChInV` and the one-run forms of the scheduler's switch steps with VCPUs**.
Premises: those of `ChIn` with `SchedV` in place of the VCPU-free scope. No new premise. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpuKeep

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L}

/-- `ChIn` with the VCPU facts `SchedV` instead of "no VCPU". -/
structure ChInV (aag : PASA L) (l : L) (σ : State DetExt) : Prop where
  dom : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain
  pick : ∀ d, PickDom σ d
  v : SchedV aag l σ
  fpu : FpuDom σ
  idle : Silent aag l σ.idleThread

/-- `vcpuFlush` keeps every `Stab` invariant that does not depend on which VCPU is current. -/
theorem v5_kpFlush {P : State DetExt → Prop} (hS : Stab P)
    (hC : ∀ (σ : State DetExt) c, P σ → P { σ with archState := { σ.archState with armCurrentVcpu := c } }) :
    Kp P (vcpuFlush : SMonad DetExt Unit) := by
  obtain ⟨sv, -, -, ds⟩ := Stab.ops hS
  have md : ∀ c, Kp P (NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := c } }) :=
    fun c σ h y hy => by
      obtain rfl : y = ((), { σ with archState := { σ.archState with armCurrentVcpu := c } }) := hy
      exact hC σ c h
  unfold vcpuFlush vcpuInvalidateActive
  repeat' first
    | exact sv _ | exact ds _ | exact md _ | with_reducible apply Kp.bind | with_reducible apply Kp.when | with_reducible exact Kp.pure _
    | with_reducible exact Kp.gets _ | split | with_reducible intro _

/-- `ChInV` survives the domain switch. -/
theorem ChInV.nd2 {σ : State DetExt} (h : ChInV aag l σ) {p q : Unit × State DetExt}
    (hp : p ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) (hq : q ∈ ((nextDomain : SMonad DetExt Unit) p.2).1) : ChInV aag l q.2 := by
  have P := SchedV.prepare h.v hp
  have N := (SchedV.nextDomain P.1 P.2.1 hq).1
  unfold archPrepareNextDomain at hp
  obtain ⟨y, hy, h1⟩ := bind_mem hp
  obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval h1
  have Q := (v5k_flush (σ0 := σ) σ ⟨fun _ => Or.inl rfl, rfl, rfl, rfl⟩ y hy).1
  have R : y.2.readyQueues = σ.readyQueues ∧ y.2.idleThread = σ.idleThread :=
    v5_kpFlush (P := fun s => s.readyQueues = σ.readyQueues ∧ s.idleThread = σ.idleThread)
      ⟨fun _ _ h => h, fun _ _ _ _ _ h _ => h⟩ (fun _ _ h => h) σ ⟨rfl, rfl⟩ y hy
  have tcb : ∀ a x, y.2.kheap a = some (.tcb x) ↔ σ.kheap a = some (.tcb x) := fun a x => by
    rcases Q a with r | ⟨_, _, b, c, _⟩
    · rw [r]
    · rw [b, c]; simp
  have eq : q.2 = wuReset (ndF (fpuOff y.2 mr)) := by rw [nextDomain_eval hq, e]
  refine { dom := fun a x' hk => ?_, pick := fun d hne => ?_, v := N, fpu := fun o ho => ?_, idle := ?_ }
  · rw [eq] at hk
    obtain ⟨x, hx, hd, -⟩ := fpuKh_inv (σ := y.2) (p := a) (x' := x') hk
    rw [hd]; exact h.dom a x ((tcb a x).1 hx)
  · rw [eq] at hne ⊢
    have rq : (wuReset (ndF (fpuOff y.2 mr))).readyQueues = σ.readyQueues := R.1
    rw [rq] at hne ⊢
    obtain ⟨x, hx, hdx⟩ := h.pick d hne
    obtain ⟨x', hx', hd', -⟩ := fpuKh_fwd (σ := y.2) ((tcb _ x).2 hx)
    exact ⟨x', hx', hd'.trans hdx⟩
  · rw [eq] at ho; exact absurd ho (by simp [wuReset, ndF, fpuOff])
  · have it : q.2.idleThread = σ.idleThread := by rw [eq]; exact R.2
    rw [it]; exact h.idle

/-- The scheduler fields `vcpuSwitch` leaves alone. -/
def v5_SK (s : State DetExt) := (s.curDomain, s.curSc, s.consumedTime, s.schedulerAction, s.reprogramTimer, s.idleThread)

theorem v5_swSK {σ : State DetExt} {v : Option ObjRef} {y : Unit × State DetExt} (h : y ∈ ((vcpuSwitch v : SMonad DetExt Unit) σ).1) :
    v5_SK y.2 = v5_SK σ :=
  v5_kpSwitch (P := fun s => v5_SK s = v5_SK σ) ⟨fun _ _ h => h, fun _ _ _ _ _ h _ => h⟩ (fun _ _ h => h) v σ rfl y h

/-- `arch_facts` with VCPUs. -/
theorem v5_archFacts {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {z : Unit × State DetExt}
    (hz : z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1) :
    (∃ x', z.2.kheap t = some (.tcb x') ∧ x'.tcbDomain = x.tcbDomain ∧ x'.tcbPriority = x.tcbPriority) ∧ z.2.curDomain = σ.curDomain ∧
      z.2.curSc = σ.curSc ∧ z.2.consumedTime = σ.consumedTime ∧ z.2.schedulerAction = σ.schedulerAction ∧ z.2.reprogramTimer = σ.reprogramTimer := by
  obtain ⟨y, hy, a', mr, -, hl⟩ := v5_prefix hk hz
  have F := v5_swSK hy
  simp only [v5_SK, Prod.mk.injEq] at F
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := F
  have K : y.2.kheap t = some (.tcb x) := v5_swTcb (a := t) (tcb := x) _ σ hk y hy
  have K' : (swF y.2 a' mr y.2.machineState.fpuEnabled).kheap t = some (.tcb x) := K
  by_cases hf : TcbFlag.fpuDisabled ∈ x.tcbFlags
  · obtain ⟨m2, e⟩ := v5_lazyOff K' hf hl
    rw [e]; exact ⟨⟨x, K, rfl, rfl⟩, f1, f2, f3, f4, f5⟩
  · obtain ⟨m2, e⟩ := lazyFpuOn_eval K' hf hl
    rw [e]
    refine ⟨?_, f1, f2, f3, f4, f5⟩
    simp only [fpuPost]
    split_ifs
    · exact ⟨curFpuT true x, by simp, rfl, rfl⟩
    · exact ⟨x, K, rfl, rfl⟩

/-- `switchToIdleThread` is `archSwitchToIdleThread`, then `curThread := idleThread`; the arch step keeps the scheduler fields. -/
theorem v5_idleEval {σ : State DetExt} {r : Unit × State DetExt} (hr : r ∈ ((switchToIdleThread : SMonad DetExt Unit) σ).1) :
    ∃ z ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) σ).1, r.2 = { z.2 with curThread := σ.idleThread } ∧ v5_SK z.2 = v5_SK σ := by
  unfold switchToIdleThread at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain rfl : y1 = (σ.idleThread, σ) := hy1
  dsimp only at h1
  obtain ⟨z, hz, h2⟩ := bind_mem h1
  obtain rfl : r = ((), { z.2 with curThread := σ.idleThread }) := h2
  obtain ⟨y, hy, mr, e⟩ := v5_idlePrefix hz
  exact ⟨z, hz, rfl, by rw [e]; exact v5_swSK hy⟩

/-- One run of `archSwitchToIdleThread` in a silent current domain is equivalent to its own start. -/
theorem v5_idleSil {σ : State DetExt} (h : SchedV aag l σ) (hm : ∀ p x, σ.kheap p = some (.tcb x) → aag.objAbs p ∈ aag.domainAbs x.tcbDomain)
    (hd : DomSil aag l σ.curDomain) {z : Unit × State DetExt} (hz : z ∈ ((archSwitchToIdleThread : SMonad DetExt Unit) σ).1) :
    SchedEq aag σ z.2 ∧ AffectsEquiv aag l σ z.2 := by
  obtain ⟨y, hy, mr, e⟩ := v5_idlePrefix hz
  have r := (v5s_vcpuSwitch_silent (fun _ e => by cases e) (v5_curSil h hm hd) h.sil (h.smask hd) hy).1
  obtain ⟨a, b⟩ := restSet_selfX aag l y.2 mr
  rw [e]
  exact ⟨r.1.sched.trans a, r.2.trans b⟩

/-- `guardedSwitchTo_eval` with VCPUs. -/
theorem guardedSwitchToV_eval {σ : State DetExt} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) {r : Unit × State DetExt} (hr : r ∈ ((guardedSwitchTo t : SMonad DetExt Unit) σ).1) :
    x.tcbDomain = σ.curDomain ∧ ∃ z ∈ ((archSwitchToThread t : SMonad DetExt Unit) σ).1,
      r.2 = { rqMap z.2 x.tcbDomain x.tcbPriority (tcbSchedDequeue t) with curThread := t } := by
  unfold guardedSwitchTo at hr
  obtain ⟨y1, hy1, h1⟩ := bind_mem hr
  obtain ⟨x1, hk1, e1⟩ := threadGet_memZ hy1
  have hx1 : x1 = x := KernelObject.tcb.inj (Option.some.inj (hk1.symm.trans hk))
  subst hx1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  obtain ⟨-, hs2⟩ := assertOpt_memZ hy2
  have e2 : y2 = (y2.1, σ) := Prod.ext rfl hs2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 : y3 = (schedulable t σ, σ) := hy3
  rw [e3] at h3
  dsimp only at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 : y4 = ((), σ) := hy4.2
  rw [e4] at h4
  dsimp only at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have e5 : y5 = (σ.curDomain, σ) := hy5
  rw [e5] at h5
  dsimp only at h5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨x6, hk6, e6⟩ := threadGet_memZ hy6
  have hx6 : x6 = x1 := KernelObject.tcb.inj (Option.some.inj (hk6.symm.trans hk))
  subst hx6
  rw [e6] at h6
  dsimp only at h6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have hd : x6.tcbDomain = σ.curDomain := hy7.1
  have e7 : y7 = ((), σ) := hy7.2
  rw [e7] at h7
  dsimp only at h7
  refine ⟨hd, ?_⟩
  unfold switchToThread at h7
  obtain ⟨z1, hz1, g1⟩ := bind_mem h7
  have f1 : z1 = (σ, σ) := hz1
  rw [f1] at g1
  dsimp only at g1
  obtain ⟨z2, hz2, g2⟩ := bind_mem g1
  have f2 : z2 = ((), σ) := hz2.2
  rw [f2] at g2
  dsimp only at g2
  obtain ⟨z3, hz3, g3⟩ := bind_mem g2
  obtain ⟨z4, hz4, g4⟩ := bind_mem g3
  obtain ⟨⟨x', hk', hdx', hpx'⟩, -⟩ := v5_archFacts hk hz3
  rw [tcbSchedAction_eq _ hk'] at hz4
  have ez4 : z4 = ((), rqMap z3.2 x'.tcbDomain x'.tcbPriority (tcbSchedDequeue t)) := Set.mem_singleton_iff.mp hz4
  have er : r = ((), { z4.2 with curThread := t }) := g4
  refine ⟨z3, hz3, ?_⟩
  rw [er, ez4, hdx', hpx']

end

end Fl4ProofsA64.P4
