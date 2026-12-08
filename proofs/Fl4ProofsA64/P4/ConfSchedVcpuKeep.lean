/-
P4 (DESIGN.md §9), confidentiality **C10-V5, `SchedV` across `archPrepareNextDomain` and `nextDomain`** (what `scheduleChooseNewThread` needs).
No new premise. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpu1b

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type} {aag : PASA L} {l : L}

/-- `SchedV` survives in-place TCB writes that keep domain and VCPU, if the interrupt masks are unchanged. -/
theorem v5k_vkeep {σ σ' : State DetExt} (h : SchedV aag l σ) (hk : VKeep σ σ') (hm : σ'.machineState.irqMasks = σ.machineState.irqMasks) :
    SchedV aag l σ' :=
  { link := hk.link h.link
    vdom := hk.dom h.vdom
    lab := fun t x v e ev => by
      rcases hk.2.2 t with q | ⟨y, y', a, b, _, d⟩
      · exact h.lab t x v (q.symm.trans e) ev
      · obtain rfl : y' = x := KernelObject.tcb.inj (Option.some.inj (b.symm.trans e))
        exact h.lab t y v a (d ▸ ev)
    idleT := fun n => by rw [hm]; exact h.idleT fun vr => hk.2.1 ▸ n vr
    sil := fun v g s e => h.sil v g s ((hk.vat v) ▸ e)
    smask := fun s => by unfold VtM; rw [hm]; exact h.smask (hk.1 ▸ s) }

/-- `σ` differs from `σ0` on the heap only in VCPU registers (links and virtual-timer masks kept), and keeps the interrupt states, the
list-register count and the current domain. -/
def v5k_Q (σ0 σ : State DetExt) : Prop :=
  (∀ p, σ.kheap p = σ0.kheap p ∨ ∃ g g', σ0.kheap p = some (.archObj (.vcpu g)) ∧ σ.kheap p = some (.archObj (.vcpu g')) ∧
    g'.vcpuTcb = g.vcpuTcb ∧ g'.vcpuVppiMasked = g.vcpuVppiMasked) ∧
  σ.interruptStates = σ0.interruptStates ∧ σ.archState.armGicvcpuNumlistregs = σ0.archState.armGicvcpuNumlistregs ∧ σ.curDomain = σ0.curDomain

theorem v5k_mop {σ0 : State DetExt} {α : Type} (m : MachineMonad α) : Kp (v5k_Q σ0) (doMachineOp m : SMonad DetExt α) :=
  Kp.mop fun _ _ h => h

theorem v5k_upd {σ0 : State DetExt} {vr : ObjRef} {f : Vcpu → Vcpu} (ht : ∀ g, (f g).vcpuTcb = g.vcpuTcb)
    (hm : ∀ g, (f g).vcpuVppiMasked = g.vcpuVppiMasked) : Kp (v5k_Q σ0) (vcpuUpdate vr f : SMonad DetExt Unit) := fun σ h y hy => by
  unfold vcpuUpdate setVcpu at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hy
  obtain ⟨ka, ea⟩ := getVcpu_mem ha
  rw [ea] at h1
  obtain ⟨_, _, e2⟩ := setObject_memC h1
  rw [e2]
  refine ⟨fun p => ?_, h.2⟩
  by_cases e : p = vr
  · subst e
    refine Or.inr ?_
    rcases h.1 p with r | ⟨g, g', h0, h2, h3, h4⟩
    · exact ⟨a.1, f a.1, r ▸ ka, by simp [updHeap], ht _, hm _⟩
    · obtain rfl : g' = a.1 := by rw [ka] at h2; injection h2 with h2; injection h2 with h2; injection h2 with h2; exact h2.symm
      exact ⟨g, f a.1, h0, by simp [updHeap], (ht _).trans h3, (hm _).trans h4⟩
  · simpa [updHeap, Function.update_apply, e] using h.1 p

theorem v5k_flush {σ0 : State DetExt} : Kp (v5k_Q σ0) (vcpuFlush : SMonad DetExt Unit) := by
  have sv : ∀ c, Kp (v5k_Q σ0) (vcpuSave c : SMonad DetExt Unit) := fun c => by
    rcases c with _ | ⟨vr, en⟩
    · exact fun _ _ _ hy => absurd hy (by unfold vcpuSave; exact fun h => h.elim)
    unfold vcpuSave disableVirtTimer vcpuSaveRegRange vcpuSaveReg vgicUpdateLr vgicUpdate
    dsimp only
    repeat' first
      | with_reducible apply Kp.bind | with_reducible apply Kp.when | with_reducible apply Kp.mapMx | with_reducible apply Kp.mapM
      | with_reducible exact Kp.pure _ | with_reducible exact Kp.gets _ | with_reducible exact v5k_mop _
      | with_reducible exact v5k_upd (fun _ => rfl) (fun _ => rfl) | with_reducible intro _
  have ds : Kp (v5k_Q σ0) (vcpuDisable none : SMonad DetExt Unit) := by
    unfold vcpuDisable disableVirtTimer
    dsimp only
    repeat' first
      | with_reducible apply Kp.bind | with_reducible exact Kp.pure _ | with_reducible exact v5k_mop _ | with_reducible intro _
  have md : Kp (v5k_Q σ0) (NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := none } }) :=
    fun σ h y hy => by
      obtain rfl : y = ((), { σ with archState := { σ.archState with armCurrentVcpu := none } }) := hy
      exact h
  unfold vcpuFlush vcpuInvalidateActive
  repeat' first
    | exact sv _ | exact ds | exact md | with_reducible apply Kp.bind | with_reducible apply Kp.when | with_reducible exact Kp.pure _
    | with_reducible exact Kp.gets _ | split | with_reducible intro _

/-- **`archPrepareNextDomain`** keeps `SchedV`, leaves no current VCPU (so the virtual timer is masked), and keeps what `VRel` reads. -/
theorem SchedV.prepare {σ : State DetExt} (h : SchedV aag l σ) {x : Unit × State DetExt}
    (hx : x ∈ ((archPrepareNextDomain : SMonad DetExt Unit) σ).1) :
    SchedV aag l x.2 ∧ x.2.archState.armCurrentVcpu = none ∧ x.2.interruptStates = σ.interruptStates ∧
      x.2.archState.armGicvcpuNumlistregs = σ.archState.armGicvcpuNumlistregs ∧ x.2.curDomain = σ.curDomain := by
  unfold archPrepareNextDomain at hx
  obtain ⟨y, hy, h1⟩ := bind_mem hx
  obtain ⟨mr, e⟩ := switchLocalFpuOwner_none_eval h1
  have Q := v5k_flush (σ0 := σ) σ ⟨fun _ => Or.inl rfl, rfl, rfl, rfl⟩ y hy
  have hc := flush_cur hy
  have idle := VTimerIdle.flush h.idleT hy
  have F : SchedV aag l y.2 :=
    { link := VcpuLink.flush h.link hy
      vdom := VcpuDom.ofNone hc
      lab := fun t z v ek ev => by
        rcases Q.1 t with q | ⟨_, _, _, b, _, _⟩
        · exact h.lab t z v (q.symm.trans ek) ev
        · rw [b] at ek; cases ek
      idleT := idle
      sil := fun v g s ev => by
        rcases Q.1 v with q | ⟨g0, g', a, b, _, m⟩
        · exact h.sil v g s (by simpa only [vcpuAt, q] using ev)
        · obtain rfl : g' = g := by simpa [vcpuAt, b] using ev
          rw [m]; exact h.sil v g0 s (by simp [vcpuAt, a])
      smask := fun _ => idle fun vr => by rw [hc]; simp }
  rw [e]
  exact ⟨v5k_vkeep F (VKeep.off y.2 mr) rfl, hc, Q.2.1, Q.2.2.1, Q.2.2.2⟩

/-- **`nextDomain`** keeps `SchedV` when no VCPU is current (after `archPrepareNextDomain`): the virtual timer is masked, so a silent new domain
starts with `VtM`. -/
theorem SchedV.nextDomain {σ : State DetExt} (h : SchedV aag l σ) (hc : σ.archState.armCurrentVcpu = none) {x : Unit × State DetExt}
    (hx : x ∈ ((nextDomain : SMonad DetExt Unit) σ).1) :
    SchedV aag l x.2 ∧ x.2.archState = σ.archState ∧ x.2.interruptStates = σ.interruptStates := by
  rw [nextDomain_eval hx]
  exact ⟨{ link := h.link, vdom := VcpuDom.ofNone hc, lab := h.lab, idleT := h.idleT, sil := h.sil
           smask := fun _ => h.idleT fun vr => by rw [hc]; simp }, rfl, rfl⟩

end

end Fl4ProofsA64.P4
