/-
P3 (aarch64, A64-P3 sigwake2): **`SInvXA ∧ SIdleA` across `cancel_ipc` of a receiver, without `SActA`**
(`SPairA.cancelRecv`). The cancel of a receiver commutes with `hatA` (no switch pending there, so `set_thread_state`'s
action step does nothing), so the object steps are `cancelIpc_invA`'s own at `hatA σ`. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3WakePInvA
import Fl4ProofsA64.P3.DelSuspendSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Endp

noncomputable section

/-- At `hatA` the action step does nothing, and it only changes the action. -/
theorem stsAct_hatA (σ : State Unit) (t : ObjRef) : stsAct (hatA σ) t = hatA (stsAct σ t) := by
  have e1 : stsAct (hatA σ) t = hatA σ := by
    unfold stsAct; exact if_neg (fun c => by cases c.2.1)
  rw [e1]; unfold stsAct; split_ifs <;> rfl

/-- The cancel of a receiver at `σ` and at `hatA σ`. -/
theorem cancelIpc_recv_hatA {σ : State Unit} {t e : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {ro : Option ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e ro d) {z : Endpoint}
    (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) (hrep : RepOKA σ t) :
    ∃ τ, cancelIpc (Z := Unit) t σ = ({((), τ)}, False) ∧
      cancelIpc (Z := Unit) t (hatA σ) = ({((), hatA τ)}, False) ∧
      (τ.schedulerAction = .resumeCurThread → σ.schedulerAction = .resumeCurThread) ∧
      τ.readyQueues = σ.readyQueues ∧ τ.curThread = σ.curThread ∧
      (∀ q y, σ.kheap q = some (.tcb y) → ∃ y', τ.kheap q = some (.tcb y')) ∧ τ.machineState = σ.machineState := by
  have het : e ≠ t := by intro c; rw [c, hk] at hkz; cases hkz
  let σ1 := updK σ t (.tcb { x with tcbFault := none })
  have hkz1 : σ1.kheap e = some (.endpoint z) := by
    simp only [σ1, updK_kheap, Function.update_of_ne het]; exact hkz
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  have hdqh := tcbEpDequeue_eq (Z := Unit) (σ := hatA σ1) (p := e) (x := z) (t := t) hkz1 hq
  let σ2 := updK σ1 e (.endpoint (epDeq z t))
  have hk2 : σ2.kheap t = some (.tcb { x with tcbFault := none }) := by
    simp only [σ2, σ1, updK_kheap, Function.update_of_ne het.symm, Function.update_self]
  have sa : ∀ (τ : State Unit) (u : ObjRef), (stsAct τ u).kheap = τ.kheap ∧
      (stsAct τ u).readyQueues = τ.readyQueues ∧ (stsAct τ u).curThread = τ.curThread ∧
      ((stsAct τ u).schedulerAction = .resumeCurThread → τ.schedulerAction = .resumeCurThread) ∧
      (stsAct τ u).machineState = τ.machineState := by
    intro τ u
    unfold stsAct; split_ifs
    · exact ⟨rfl, rfl, rfl, fun c => (by cases c), rfl⟩
    · exact ⟨rfl, rfl, rfl, id, rfl⟩
  have tcbU : ∀ (f : ObjRef → Option KernelObject) (q p : ObjRef) (v : Tcb), (∃ y, f q = some (.tcb y)) →
      ∃ y, Function.update f p (some (.tcb v)) q = some (.tcb y) := fun f q p v hf => by
    by_cases c : q = p
    · subst c; exact ⟨v, Function.update_self _ _ _⟩
    · rw [Function.update_of_ne c]; exact hf
  have tcbO : ∀ (f : ObjRef → Option KernelObject) (q p : ObjRef) (o : KernelObject), q ≠ p →
      (∃ y, f q = some (.tcb y)) → ∃ y, Function.update f p (some o) q = some (.tcb y) := fun f q p o c hf => by
    rw [Function.update_of_ne c]; exact hf
  cases ro with
  | none =>
    have hb : epBlocked x.tcbState = some e := by rw [hs]; rfl
    refine ⟨_, cancelIpc_blocked hk none (Or.inr ⟨e, d, hs⟩) (bci_none hb hdq hk2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← stsAct_hatA]
      exact cancelIpc_blocked (σ := hatA σ) hk none (Or.inr ⟨e, d, hs⟩) (bci_none hb hdqh hk2)
    · intro c
      have c1 := (sa _ _).2.2.2.1 c
      exact c1
    · rw [(sa _ _).2.1]; rfl
    · rw [(sa _ _).2.2.1]; rfl
    · intro q y hy
      rw [(sa _ _).1]
      refine tcbU _ _ _ _ (tcbO _ _ _ _ (fun c => ?_) (tcbU _ _ _ _ ⟨y, hy⟩))
      rw [c, hkz] at hy; cases hy
    · rw [(sa _ _).2.2.2.2]; rfl
  | some rp =>
    obtain ⟨xr, hkr, hback⟩ := hrep x hk e rp d hs
    have hrt : rp ≠ t := by intro c; rw [c, hk] at hkr; cases hkr
    have hre : rp ≠ e := by intro c; rw [c, hkz] at hkr; cases hkr
    have hkr2 : σ2.kheap rp = some (.reply xr) := by
      simp only [σ2, σ1, updK_kheap, Function.update_of_ne hre, Function.update_of_ne hrt]; exact hkr
    have hun := replyUnlinkTcb_eq hkr2 hback hk2 (ep := e) (d := d) (by exact hs)
    have hunh := replyUnlinkTcb_eq (σ := hatA σ2) hkr2 hback hk2 (ep := e) (d := d) (by exact hs)
    let σ3 := updK σ2 rp (.reply { xr with replyTcb := none })
    have hk3 : σ3.kheap t = some (.tcb { x with tcbFault := none }) := by
      simp only [σ3, updK_kheap, Function.update_of_ne hrt.symm]; exact hk2
    let x1 : Tcb := { { x with tcbFault := none } with tcbState := .inactive }
    let σ4 := stsAct (updK σ3 t (.tcb x1)) t
    have hk4 : σ4.kheap t = some (.tcb x1) := by simp only [σ4, stsAct_kheap, updK_kheap, Function.update_self]
    have e4 : stsAct (updK (updK (hatA σ2) rp (.reply { xr with replyTcb := none })) t (.tcb x1)) t = hatA σ4 :=
      stsAct_hatA (updK σ3 t (.tcb x1)) t
    refine ⟨_, cancelIpc_blocked hk (some rp) (Or.inr ⟨e, d, hs⟩) (bci_reply (by rw [hs]; rfl) hdq hun hk4),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← stsAct_hatA]
      refine cancelIpc_blocked (σ := hatA σ) hk (some rp) (Or.inr ⟨e, d, hs⟩)
        (bci_reply (ts := x.tcbState) (x4 := x1) (σ4 := hatA σ4) (show epBlocked x.tcbState = some e by rw [hs]; rfl) hdqh
          (hunh.trans (by rw [e4])) hk4)
    · intro c
      have c1 := (sa _ _).2.2.2.1 c
      have c2 := (sa _ _).2.2.2.1 c1
      exact c2
    · rw [(sa _ _).2.1]; exact (sa (updK σ3 t (.tcb x1)) t).2.1
    · rw [(sa _ _).2.2.1]; exact (sa (updK σ3 t (.tcb x1)) t).2.2.1
    · intro q y hy
      rw [(sa _ _).1]
      refine tcbU _ _ _ _ ?_
      show ∃ y, σ4.kheap q = some (.tcb y)
      rw [show σ4.kheap = (updK σ3 t (.tcb x1)).kheap from (sa _ _).1]
      refine tcbU _ _ _ _ (tcbO _ _ _ _ (fun c => ?_) (tcbO _ _ _ _ (fun c => ?_) (tcbU _ _ _ _ ⟨y, hy⟩)))
      · rw [c, hkr] at hy; cases hy
      · rw [c, hkz] at hy; cases hy
    · rw [(sa _ _).2.2.2.2]; exact (sa (updK σ3 t (.tcb x1)) t).2.2.2.2

/-- **The cancel of a receiver keeps the machine state.** -/
theorem cancelIpc_recv_msA {σ σ' : State Unit} {t e : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {ro : Option ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e ro d) {z : Endpoint}
    (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) (hrep : RepOKA σ t)
    (hr : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) : σ'.machineState = σ.machineState := by
  obtain ⟨τ, h1, -, -, -, -, -, hm⟩ := cancelIpc_recv_hatA hk hs hkz hq hrep
  rw [h1] at hr
  have er : σ' = τ := congrArg Prod.snd (show ((), σ') = ((), τ) from hr)
  rw [er]; exact hm

theorem SPairA.cancelRecv {σ : State Unit} {m : McState} {n : Nat} (h : SPairA σ m n) {t e : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) {ro : Option ObjRef} {d : ReceiverPayload}
    (hs : x.tcbState = .blockedOnReceive e ro d) {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z))
    (hq : t ∈ z.epQueue) (hrep : RepOKA σ t)
    {σ' : State Unit} (hr : ((), σ') ∈ (cancelIpc (Z := Unit) t σ).1) : SPairA σ' m n := by
  obtain ⟨τ, h1, h2, ha, hrq, hct, htcb, -⟩ := cancelIpc_recv_hatA hk hs hkz hq hrep
  rw [h1] at hr
  have er : σ' = τ := congrArg Prod.snd (show ((), σ') = ((), τ) from hr)
  rw [er]
  have H := (cancelIpc_invA (σ := hatA σ) (m := m) (n := n) (t := t) (x := x) h.hat (fun u c => by cases c) hk
    (fun e1 c => by
      rw [hs] at c
      cases c
      exact ⟨z, hkz, hq⟩)
    (fun n' c => by rw [hs] at c; cases c) hrep (r := ((), hatA τ))
    (by rw [h2]; exact Set.mem_singleton _)).1
  refine SPairA.ofHat H ?_ (fun c dm p => ?_)
  · obtain ⟨y, hy⟩ := h.sinv.curTcb
    obtain ⟨y', hy'⟩ := htcb _ _ hy
    exact ⟨y', by rw [hct]; exact hy'⟩
  · rw [hct, hrq]; exact h.sinv.ctQ (ha c) dm p

end

end Fl4ProofsA64.P3
