/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V4b: `associateVcpuTcb` and the `setTCB` arm** (l4v `associate_vcpu_tcb_reads_respects`).
`v4b_dissoc_char`: a run of `dissociateVcpuTcb vr t` changes only `kheap` at `t`/`vr`, `machineState` and `armCurrentVcpu`; hence a
successful run itself shows that its TCB and VCPU exist, and no `VcpuLink` premise is needed.
Premises: the VCPU, the thread, the thread's old VCPU, the VCPU's old thread and the current VCPU are readable; both runs have the same
current VCPU `c`, [S] `VTimerSt st` and `n ≤ 2^64` list registers. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuSetTcb
import Fl4ProofsA64.P4.AcVcpuFlush
import Fl4ProofsA64.P4.AcTcbBase

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

theorem v4b_dis_kp {P : State DetExt → Prop} (hM : ∀ σ ms, P σ → P { σ with machineState := ms }) : Kp P (vcpuDisable none : SMonad DetExt Unit) := by
  unfold vcpuDisable disableVirtTimer
  repeat' first | exact Kp.mop hM | exact Kp.pure _ | apply Kp.bind | intro _

/-- The current VCPU after `vcpuInvalidateActive`-if-`vr`. -/
def v4b_curAfter (vr : ObjRef) : Option (ObjRef × Bool) → Option (ObjRef × Bool)
  | some (w, a) => if w = vr then none else some (w, a)
  | none => none

theorem v4b_inval_char {σ : State DetExt} {y : Unit × State DetExt} (h : y ∈ ((vcpuInvalidateActive : SMonad DetExt Unit) σ).1) :
    ∃ ms, y.2 = { σ with machineState := ms, archState := { σ.archState with armCurrentVcpu := none } } := by
  have dis : Kp (fun τ : State DetExt => ∃ ms, τ = { σ with machineState := ms }) (vcpuDisable none : SMonad DetExt Unit) :=
    v4b_dis_kp fun τ ms ⟨m, e⟩ => ⟨ms, by subst e; rfl⟩
  unfold vcpuInvalidateActive at h
  obtain ⟨a, ha, h1⟩ := bind_mem h
  obtain rfl : a = (σ.archState.armCurrentVcpu, σ) := ha
  generalize σ.archState.armCurrentVcpu = c at h1
  rcases c with _ | ⟨_, _ | _⟩ <;> (try dsimp only at h1) <;>
    first
    | (obtain ⟨u, hu, h2⟩ := bind_mem h1
       obtain ⟨ms, e⟩ := dis σ ⟨σ.machineState, rfl⟩ u hu
       obtain rfl : y = _ := h2
       exact ⟨ms, by rw [e]⟩)
    | (obtain ⟨u, hu, h2⟩ := bind_mem h1
       obtain rfl : u = ((), σ) := pure_mem hu
       obtain rfl : y = _ := h2
       exact ⟨σ.machineState, rfl⟩)
    | (obtain rfl : y = _ := h1
       exact ⟨σ.machineState, rfl⟩)

theorem v4b_dissoc_char {vr t : ObjRef} {σ : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) σ).1) :
    ∃ (g : Vcpu) (z : Tcb) (ms : MachineState), (∃ x, σ.kheap t = some (.tcb x)) ∧ σ.kheap vr = some (.archObj (.vcpu g)) ∧
      y.2 = { σ with
        kheap := Function.update (Function.update σ.kheap vr (some (.archObj (.vcpu { g with vcpuTcb := none })))) t (some (.tcb z)),
        machineState := ms, archState := { σ.archState with armCurrentVcpu := v4b_curAfter vr σ.archState.armCurrentVcpu } } := by
  unfold dissociateVcpuTcb at h
  obtain ⟨a1, h1, h2⟩ := bind_mem h
  obtain ⟨x, kx, rfl⟩ := archThreadGet_mem h1
  obtain ⟨⟨g, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨kg, e2⟩ := getVcpu_mem h3
  dsimp only at kg e2
  rw [e2] at h4
  obtain ⟨a3, h5, h6⟩ := bind_mem h4
  obtain ⟨_, rfl⟩ := h5
  obtain ⟨a4, h7, h8⟩ := bind_mem h6
  obtain rfl : a4 = (σ.archState.armCurrentVcpu, σ) := h7
  dsimp only at h8
  obtain ⟨a5, h9, h10⟩ := bind_mem h8
  have key5 : ∃ ms, a5.2 = { σ with machineState := ms, archState := { σ.archState with armCurrentVcpu := v4b_curAfter vr σ.archState.armCurrentVcpu } } := by
    by_cases hc : ∃ a, σ.archState.armCurrentVcpu = some (vr, a)
    · simp only [NonDet.when, if_pos hc] at h9
      obtain ⟨ms, e⟩ := v4b_inval_char h9
      obtain ⟨a, ha⟩ := hc
      exact ⟨ms, by rw [e]; simp [v4b_curAfter, ha]⟩
    · simp only [NonDet.when, if_neg hc] at h9
      obtain rfl : a5 = ((), σ) := pure_mem h9
      have same : v4b_curAfter vr σ.archState.armCurrentVcpu = σ.archState.armCurrentVcpu := by
        rcases hcur : σ.archState.armCurrentVcpu with _ | ⟨w, a⟩
        · rfl
        · have : w ≠ vr := fun e => hc ⟨a, by rw [hcur, e]⟩
          simp [v4b_curAfter, this]
      exact ⟨σ.machineState, by rw [same]⟩
  obtain ⟨ms, e5⟩ := key5
  obtain ⟨a6, h11, h12⟩ := bind_mem h10
  unfold archThreadSet at h11
  obtain ⟨⟨tc, s6⟩, hz, h11'⟩ := bind_mem h11
  obtain ⟨hx6, e6⟩ := getsThe_mem' hz
  simp only at hx6 e6
  subst e6
  obtain ⟨_, _, e6'⟩ := setObject_memC h11'
  obtain ⟨a7, h13, h14⟩ := bind_mem h12
  unfold setVcpu at h13
  obtain ⟨_, _, e7⟩ := setObject_memC h13
  obtain ⟨x8, uc, k8, e8⟩ := asUser_mem h14
  have k3 : ∀ a b d : Option KernelObject, Function.update (Function.update (Function.update σ.kheap t a) vr b) t d =
      Function.update (Function.update σ.kheap vr b) t d := by
    intro a b d; funext p
    by_cases p1 : p = t <;> by_cases p2 : p = vr <;> simp [Function.update_apply, p1, p2]
  refine ⟨g, { x8 with tcbArch := archTcbContextSet uc x8.tcbArch }, ms, ⟨x, kx⟩, kg, ?_⟩
  rw [e8]
  obtain rfl := e7
  obtain rfl := e6'
  simp only [updHeap, e5, k3]

variable {L : Type} {aag : PASA L} {l : L} {st : IrqState} {n : Nat} {c : Option (ObjRef × Bool)}

/-- One-state facts both runs share: current VCPU `c` (an existing VCPU object), timer IRQ state, list register count. -/
def v4b_I (st : IrqState) (n : Nat) (c : Option (ObjRef × Bool)) (σ : State DetExt) : Prop :=
  σ.archState.armCurrentVcpu = c ∧ VTimerSt st σ ∧ σ.archState.armGicvcpuNumlistregs = n ∧
    ∀ w en, c = some (w, en) → ∃ g, σ.kheap w = some (.archObj (.vcpu g))

theorem v4b_cur_some {a : ObjRef} {p : ObjRef × Bool} (h : v4b_curAfter a c = some p) : c = some p := by
  rcases c with _ | ⟨w, en⟩
  · simp [v4b_curAfter] at h
  · by_cases e : w = a
    · simp [v4b_curAfter, e] at h
    · simpa [v4b_curAfter, e] using h

theorem v4b_keep {a b : ObjRef} {σ : State DetExt} {y : Unit × State DetExt}
    (h : y ∈ ((dissociateVcpuTcb a b : SMonad DetExt Unit) σ).1) :
    (∀ w, (∃ g, σ.kheap w = some (.archObj (.vcpu g))) → ∃ g, y.2.kheap w = some (.archObj (.vcpu g))) ∧
    (∀ w, (∃ x, σ.kheap w = some (.tcb x)) → ∃ x, y.2.kheap w = some (.tcb x)) ∧
    (v4b_I st n c σ → v4b_I st n (v4b_curAfter a c) y.2) := by
  obtain ⟨g, z, ms, ⟨x, kx⟩, kg, e⟩ := v4b_dissoc_char h
  have hV : ∀ w, (∃ g, σ.kheap w = some (.archObj (.vcpu g))) → ∃ g, y.2.kheap w = some (.archObj (.vcpu g)) := by
    intro w ⟨gw, hw⟩
    have n1 : w ≠ b := fun e1 => by subst e1; simp [kx] at hw
    rw [e]
    by_cases n2 : w = a
    · subst n2; exact ⟨_, by simp [Function.update_apply, n1]; rfl⟩
    · exact ⟨gw, by simp [Function.update_apply, n1, n2, hw]⟩
  refine ⟨hV, ?_, ?_⟩
  · intro w ⟨xw, hw⟩
    rw [e]
    by_cases n1 : w = b
    · exact ⟨z, by simp [n1]⟩
    · have n2 : w ≠ a := fun e1 => by subst e1; simp [kg] at hw
      exact ⟨xw, by simp [Function.update_apply, n1, n2, hw]⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨by rw [e, ← h1], by rw [e]; exact h2, by rw [e]; exact h3, fun w en hc => hV w (h4 w en (v4b_cur_some hc))⟩

theorem v4b_dis (aag : PASA L) (l : L) (a b : ObjRef) (ha : aag.canRead a) (hb : aag.canRead b) {s s' : State DetExt}
    (hR : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s') (hs : v4b_I st n c s) (hs' : v4b_I st n c s')
    {x y : Unit × State DetExt} (hx : x ∈ ((dissociateVcpuTcb a b : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((dissociateVcpuTcb a b : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have di : ∀ {σ : State DetExt} {z : Unit × State DetExt}, z ∈ ((dissociateVcpuTcb a b : SMonad DetExt Unit) σ).1 → DI a b σ := fun h => by
    obtain ⟨g, _, _, ht, kg, _⟩ := v4b_dissoc_char h
    exact ⟨⟨g, kg⟩, ht⟩
  exact dissociateVcpuTcb_rr aag l a b c ha hb hR hA ⟨di hx, hs.1⟩ ⟨di hy, hs'.1⟩ hx hy

/-- What the two writes and the final switch need. -/
def v4b_J (st : IrqState) (n : Nat) (c : Option (ObjRef × Bool)) (vr t : ObjRef) (σ : State DetExt) : Prop :=
  v4b_I st n c σ ∧ (∃ x, σ.kheap t = some (.tcb x)) ∧ ∃ g, σ.kheap vr = some (.archObj (.vcpu g))

theorem v4b_updT {vr t : ObjRef} {σ : State DetExt} {x z : Tcb} (h : v4b_J st n c vr t σ) (hx : σ.kheap t = some (.tcb x)) :
    v4b_J st n c vr t (updHeap σ t (.tcb z)) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, _, g, hg⟩ := h
  have keep : ∀ w, (∃ g, σ.kheap w = some (.archObj (.vcpu g))) → ∃ g, (updHeap σ t (.tcb z)).kheap w = some (.archObj (.vcpu g)) := by
    intro w ⟨gw, hw⟩
    have ne : w ≠ t := fun e => by subst e; simp [hx] at hw
    exact ⟨gw, by simp [updHeap, Function.update_apply, ne, hw]⟩
  exact ⟨⟨h1, h2, h3, fun w en e => keep w (h4 w en e)⟩, ⟨z, by simp [updHeap]⟩, keep vr ⟨g, hg⟩⟩

theorem v4b_updV {vr t : ObjRef} {σ : State DetExt} {g v' : Vcpu} (h : v4b_J st n c vr t σ)
    (hg : σ.kheap vr = some (.archObj (.vcpu g))) : v4b_J st n c vr t (updHeap σ vr (.archObj (.vcpu v'))) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨x, hx⟩, _⟩ := h
  have ne : t ≠ vr := fun e => by subst e; simp [hg] at hx
  have keep : ∀ w, (∃ g, σ.kheap w = some (.archObj (.vcpu g))) →
      ∃ g, (updHeap σ vr (.archObj (.vcpu v'))).kheap w = some (.archObj (.vcpu g)) := by
    intro w ⟨gw, hw⟩
    by_cases e : w = vr
    · exact ⟨v', by simp [updHeap, e]⟩
    · exact ⟨gw, by simp [updHeap, Function.update_apply, e, hw]⟩
  exact ⟨⟨h1, h2, h3, fun w en e => keep w (h4 w en e)⟩, ⟨x, by simp [updHeap, Function.update_apply, ne, hx]⟩, v', by simp [updHeap]⟩

/-- The part of `associateVcpuTcb` after both old links are gone. -/
theorem v4b_link_rr (aag : PASA L) (l : L) (vr t : ObjRef) (v : Vcpu) (h64 : n ≤ 2 ^ 64) (hv : aag.canRead vr) (ht : aag.canRead t)
    (hc : ∀ w en, c = some (w, en) → aag.canRead w) :
    Rr2 aag l (v4b_J st n c vr t) (fun _ => True) (do
      archThreadSet (fun x => { x with tcbVcpu := some vr }) t
      setVcpu vr { v with vcpuTcb := some t }
      let ct ← NonDet.gets fun s : State DetExt => s.curThread
      NonDet.when (t = ct) (vcpuSwitch (some vr)) : SMonad DetExt Unit) := by
  refine Rr2.bind (tcbSet_rr ht (fun σ h => h.2.1) _ fun σ x hx h => v4b_updT h hx) fun _ =>
    Rr2.bind (setVcpu_rr hv (fun σ h => h.2.2) _ fun σ g hg h => v4b_updV h hg) fun _ => ?_
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain rfl : a = (s.curThread, s) := ha
  obtain rfl : b = (s'.curThread, s') := hb
  dsimp only at hx1 hy1
  rw [← hR.curThread] at hy1
  by_cases e : t = s.curThread
  · simp only [NonDet.when, if_pos e] at hx1 hy1
    have sw : ∀ σ, v4b_J st n c vr t σ → SwP st n (some vr) c σ := fun σ h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2.1,
        fun w en e => by obtain ⟨g, hg⟩ := h.1.2.2.2 w en e; exact ⟨g, by simp [vcpuAt, hg]⟩,
        fun new e => by obtain rfl := Option.some.inj e; obtain ⟨g, hg⟩ := h.2.2; exact ⟨g, by simp [vcpuAt, hg]⟩⟩
    have r := vcpuSwitch_rr aag l (some vr) c st n h64 hc (fun new e => Option.some.inj e ▸ hv) hR hA (sw s hs) (sw s' hs') hx1 hy1
    exact ⟨rfl, r.1, r.2, trivial, trivial⟩
  · simp only [NonDet.when, if_neg e] at hx1 hy1
    obtain rfl : x = ((), s) := hx1
    obtain rfl : y = ((), s') := hy1
    exact ⟨rfl, hR, hA, trivial, trivial⟩

/-- `associateVcpuTcb` after its first step. -/
def v4b_rest (vr t : ObjRef) : SMonad DetExt Unit := do
  let v ← getVcpu vr
  match v.vcpuTcb with
  | some p => dissociateVcpuTcb vr p
  | _ => pure ()
  archThreadSet (fun x => { x with tcbVcpu := some vr }) t
  setVcpu vr { v with vcpuTcb := some t }
  let ct ← NonDet.gets fun s : State DetExt => s.curThread
  NonDet.when (t = ct) (vcpuSwitch (some vr))

/-- The part of `associateVcpuTcb` after the thread's old VCPU is gone. -/
theorem v4b_second_rr (aag : PASA L) (l : L) (vr t : ObjRef) (h64 : n ≤ 2 ^ 64) (hv : aag.canRead vr) (ht : aag.canRead t)
    (hc : ∀ w en, c = some (w, en) → aag.canRead w) {s s' : State DetExt} (hR : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : v4b_I st n c s) (hs' : v4b_I st n c s') (hts : ∃ x, s.kheap t = some (.tcb x)) (hts' : ∃ x, s'.kheap t = some (.tcb x))
    (hq : ∀ g q, s.kheap vr = some (.archObj (.vcpu g)) → g.vcpuTcb = some q → aag.canRead q)
    {x y : Unit × State DetExt} (hx : x ∈ ((v4b_rest vr t : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((v4b_rest vr t : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold v4b_rest at hx hy
  obtain ⟨⟨v, s1⟩, ha, hx1⟩ := bind_mem hx
  obtain ⟨⟨v', s2⟩, hb, hy1⟩ := bind_mem hy
  obtain ⟨kv, e1⟩ := getVcpu_mem ha
  obtain ⟨kv', e2⟩ := getVcpu_mem hb
  dsimp only at kv kv' e1 e2 hx1 hy1
  rw [e1] at hx1; rw [e2] at hy1
  obtain rfl : v' = v := by
    rw [← kheap_eq_of_obs hR hA (Or.inl hv), kv] at kv'
    injection kv' with k; injection k with k; injection k with k; exact k.symm
  have ro : ∀ q, v'.vcpuTcb = some q → aag.canRead q := fun q h => hq v' q kv h
  generalize v'.vcpuTcb = o at hx1 hy1 ro
  rcases o with _ | q <;> (try dsimp only at hx1 hy1)
  · have r := v4b_link_rr aag l vr t v' h64 hv ht hc s s' hR hA ⟨hs, hts, _, kv⟩ ⟨hs', hts', _, kv'⟩ x hx1 y hy1
    exact ⟨r.2.1, r.2.2.1⟩
  · obtain ⟨u, hu, hx2⟩ := bind_mem hx1
    obtain ⟨u', hu', hy2⟩ := bind_mem hy1
    have d := v4b_dis aag l vr q hv (ro q rfl) hR hA hs hs' hu hu'
    have k := v4b_keep (st := st) (n := n) (c := c) hu
    have k' := v4b_keep (st := st) (n := n) (c := c) hu'
    have r := v4b_link_rr (c := v4b_curAfter vr c) aag l vr t v' h64 hv ht (fun w en e => hc w en (v4b_cur_some e)) u.2 u'.2 d.1 d.2
      ⟨k.2.2 hs, k.2.1 t hts, k.1 vr ⟨_, kv⟩⟩ ⟨k'.2.2 hs', k'.2.1 t hts', k'.1 vr ⟨_, kv'⟩⟩ x hx2 y hy2
    exact ⟨r.2.1, r.2.2.1⟩

/-- Premises of `setTCB`: shared one-state facts, and the two old links point at readable objects. -/
def v4b_Pre (aag : PASA L) (st : IrqState) (n : Nat) (c : Option (ObjRef × Bool)) (vr t : ObjRef) (σ : State DetExt) : Prop :=
  v4b_I st n c σ ∧ (∀ x p, σ.kheap t = some (.tcb x) → x.tcbArch.tcbVcpu = some p → aag.canRead p) ∧
    ∀ g q, σ.kheap vr = some (.archObj (.vcpu g)) → g.vcpuTcb = some q → aag.canRead q

/-- **`associateVcpuTcb`** respects `ReadsEquiv`/`AffectsEquiv`. -/
theorem associateVcpuTcb_rr (aag : PASA L) (l : L) (vr t : ObjRef) (h64 : n ≤ 2 ^ 64) (hv : aag.canRead vr) (ht : aag.canRead t)
    (hc : ∀ w en, c = some (w, en) → aag.canRead w) {s s' : State DetExt} (hR : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : v4b_Pre aag st n c vr t s) (hs' : v4b_Pre aag st n c vr t s') {x y : Unit × State DetExt}
    (hx : x ∈ ((associateVcpuTcb vr t : SMonad DetExt Unit) s).1) (hy : y ∈ ((associateVcpuTcb vr t : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨hs, hp, hq⟩ := hs
  have hs' := hs'.1
  unfold associateVcpuTcb at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨xt, kx, rfl⟩ := archThreadGet_mem ha
  obtain ⟨xt', kx', rfl⟩ := archThreadGet_mem hb
  have kt : s'.kheap t = some (.tcb xt) := by rw [← kheap_eq_of_obs hR hA (Or.inl ht)]; exact kx
  obtain rfl : xt' = xt := by
    rw [kt] at kx'
    injection kx' with k; injection k with k; exact k.symm
  dsimp only at hx1 hy1
  have ro : ∀ p, xt'.tcbArch.tcbVcpu = some p → aag.canRead p := fun p h => hp xt' p kx h
  have old : ∀ p, xt'.tcbArch.tcbVcpu = some p → ∀ u : Unit × State DetExt, u ∈ ((dissociateVcpuTcb p t : SMonad DetExt Unit) s).1 →
      ∀ g q, u.2.kheap vr = some (.archObj (.vcpu g)) → g.vcpuTcb = some q → aag.canRead q := by
    intro p _ u hu g q kg hg
    obtain ⟨g0, z, ms, _, _, e⟩ := v4b_dissoc_char hu
    rw [e] at kg
    by_cases n1 : vr = t
    · simp [n1] at kg
    by_cases n2 : vr = p
    · subst n2
      simp [Function.update_apply, n1] at kg
      subst kg; simp at hg
    · simp [Function.update_apply, n1, n2] at kg
      exact hq g q kg hg
  generalize xt'.tcbArch.tcbVcpu = o at hx1 hy1 ro old
  rcases o with _ | p <;> (try dsimp only at hx1 hy1)
  · exact v4b_second_rr aag l vr t h64 hv ht hc hR hA hs hs' ⟨_, kx⟩ ⟨_, kt⟩ hq hx1 hy1
  · obtain ⟨u, hu, hx2⟩ := bind_mem hx1
    obtain ⟨u', hu', hy2⟩ := bind_mem hy1
    have d := v4b_dis aag l p t (ro p rfl) ht hR hA hs hs' hu hu'
    have k := v4b_keep (st := st) (n := n) (c := c) hu
    have k' := v4b_keep (st := st) (n := n) (c := c) hu'
    exact v4b_second_rr (c := v4b_curAfter p c) aag l vr t h64 hv ht (fun w en e => hc w en (v4b_cur_some e)) d.1 d.2
      (k.2.2 hs) (k'.2.2 hs') (k.2.1 t ⟨_, kx⟩) (k'.2.1 t ⟨_, kt⟩) (old p rfl u hu) hx2 hy2

/-- **The `setTCB` VCPU invocation arm.** -/
theorem performVcpuSetTcb_rr (aag : PASA L) (l : L) (vr t : ObjRef) (h64 : n ≤ 2 ^ 64) (hv : aag.canRead vr) (ht : aag.canRead t)
    (hc : ∀ w en, c = some (w, en) → aag.canRead w) :
    ReadsRespects aag l (v4b_Pre aag st n c vr t) (performVcpuInvocation (.vcpuSetTCB vr t) : SMonad DetExt (List Data)) := by
  intro s s' hR hA hs hs' x hx y hy
  unfold performVcpuInvocation at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have r := associateVcpuTcb_rr aag l vr t h64 hv ht hc hR hA hs hs' ha hb
  obtain rfl : x = ([], a.2) := hx1
  obtain rfl : y = ([], b.2) := hy1
  exact ⟨rfl, r⟩

end

end Fl4ProofsA64.P4
