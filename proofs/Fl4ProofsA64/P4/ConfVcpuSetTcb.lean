/-
P4 (DESIGN.md §9), confidentiality **C9-VCPU, stage V4a: `dissociateVcpuTcb`** (l4v `dissociate_vcpu_tcb_reads_respects`).
Bricks: `archThreadGet`/`archThreadSet`/`setVcpu`/`asUser` on a readable TCB or VCPU. Premises: both objects readable and of the right kind;
the current VCPU is the same `c` in both runs. The spec's `assert (link)` needs no link premise (a failing run has no result). No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfVcpuDom
import Fl4ProofsA64.P4.ConfInvGenLemmas

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- Two-run step from invariant `I` to `J` (`RrK` with distinct pre/post invariants). -/
def Rr2 (aag : PASA L) (l : L) (I J : State DetExt → Prop) {α : Type} (m : SMonad DetExt α) : Prop :=
  ∀ s t, ReadsEquiv aag s t → AffectsEquiv aag l s t → I s → I t → ∀ x ∈ (m s).1, ∀ y ∈ (m t).1,
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ J x.2 ∧ J y.2

/-- The VCPU `vr` and the TCB `t` exist. -/
def DI (vr t : ObjRef) (σ : State DetExt) : Prop :=
  (∃ g, σ.kheap vr = some (.archObj (.vcpu g))) ∧ ∃ x, σ.kheap t = some (.tcb x)

variable {aag : PASA L} {l : L} {I J K : State DetExt → Prop} {vr t : ObjRef} {α : Type}

theorem Rr2.bind {m : SMonad DetExt α} {β : Type} {f : α → SMonad DetExt β} (hm : Rr2 aag l I J m) (hf : ∀ a, Rr2 aag l J K (f a)) :
    Rr2 aag l I K (m >>= f) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain ⟨e, hR', hA', is, it⟩ := hm s s' hR hA hs hs' a ha b hb
  rw [← e] at hy1
  exact hf a.1 a.2 b.2 hR' hA' is it x hx1 y hy1

theorem Rr2.mono {I' J' : State DetExt → Prop} {m : SMonad DetExt α} (h : Rr2 aag l I J m) (hI : ∀ σ, I' σ → I σ) (hJ : ∀ σ, J σ → J' σ) :
    Rr2 aag l I' J' m := fun s s' a b i j x hx y hy =>
  let r := h s s' a b (hI _ i) (hI _ j) x hx y hy
  ⟨r.1, r.2.1, r.2.2.1, hJ _ r.2.2.2.1, hJ _ r.2.2.2.2⟩

theorem Rr2.assert (P : Prop) : Rr2 aag l I I (NonDet.assert P : SMonad DetExt Unit) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  exact ⟨rfl, hR, hA, hs, hs'⟩

theorem Rr2.getsArm {c : Option (ObjRef × Bool)} {f : Option (ObjRef × Bool) → SMonad DetExt α} (hc : ∀ σ, I σ → σ.archState.armCurrentVcpu = c)
    (h : Rr2 aag l I J (f c)) : Rr2 aag l I J (NonDet.gets (fun s : State DetExt => s.archState.armCurrentVcpu) >>= f) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  obtain rfl : a = (s.archState.armCurrentVcpu, s) := ha
  obtain rfl : b = (s'.archState.armCurrentVcpu, s') := hb
  have e1 := hc s hs
  have e2 := hc s' hs'
  dsimp only at hx1 hy1
  rw [e1] at hx1; rw [e2] at hy1
  exact h s s' hR hA hs hs' x hx1 y hy1

theorem tcbGet_rr (ht : aag.canRead t) (hI : ∀ σ, I σ → ∃ x, σ.kheap t = some (.tcb x)) (f : ArchTcb → α) :
    Rr2 aag l I I (archThreadGet f t : SMonad DetExt α) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨xs, ks⟩ := hI s hs
  have kt : s'.kheap t = some (.tcb xs) := by rw [← kheap_eq_of_obs hR hA (Or.inl ht)]; exact ks
  unfold archThreadGet at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [Fl4ProofsA64.P3.getTcb_oneAD ks] at ha
  rw [Fl4ProofsA64.P3.getTcb_oneAD kt] at hb
  obtain rfl : a = (xs, s) := ha
  obtain rfl : b = (xs, s') := hb
  obtain rfl : x = (f xs.tcbArch, s) := hx1
  obtain rfl : y = (f xs.tcbArch, s') := hy1
  exact ⟨rfl, hR, hA, hs, hs'⟩

theorem tcbSet_rr (ht : aag.canRead t) (hI : ∀ σ, I σ → ∃ x, σ.kheap t = some (.tcb x)) (f : ArchTcb → ArchTcb)
    (hJ : ∀ σ x, σ.kheap t = some (.tcb x) → I σ → J (updHeap σ t (.tcb { x with tcbArch := f x.tcbArch }))) :
    Rr2 aag l I J (archThreadSet f t : SMonad DetExt Unit) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨xs, ks⟩ := hI s hs
  have kt : s'.kheap t = some (.tcb xs) := by rw [← kheap_eq_of_obs hR hA (Or.inl ht)]; exact ks
  unfold archThreadSet at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  rw [Fl4ProofsA64.P3.getTcb_oneAD ks] at ha
  rw [Fl4ProofsA64.P3.getTcb_oneAD kt] at hb
  obtain rfl : a = (xs, s) := ha
  obtain rfl : b = (xs, s') := hb
  obtain ⟨_, _, ex⟩ := setObject_memC hx1
  obtain ⟨_, _, ey⟩ := setObject_memC hy1
  rw [ex, ey]
  exact ⟨rfl, hR.write_same t (NonArch.tcb _), hA.write_same t (NonArch.tcb _), hJ s xs ks hs, hJ s' xs kt hs'⟩

theorem setVcpu_rr (hv : aag.canRead vr) (hI : ∀ σ, I σ → ∃ g, σ.kheap vr = some (.archObj (.vcpu g))) (v' : Vcpu)
    (hJ : ∀ σ g, σ.kheap vr = some (.archObj (.vcpu g)) → I σ → J (updHeap σ vr (.archObj (.vcpu v')))) :
    Rr2 aag l I J (setVcpu vr v' : SMonad DetExt Unit) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨g, gs⟩ := hI s hs
  have gt : s'.kheap vr = some (.archObj (.vcpu g)) := by rw [← kheap_eq_of_obs hR hA (Or.inl hv)]; exact gs
  unfold setVcpu at hx hy
  obtain ⟨_, _, ex⟩ := setObject_memC hx
  obtain ⟨_, _, ey⟩ := setObject_memC hy
  rw [ex, ey]
  exact ⟨rfl, { hR with states := fun d hd => StatesEquivFor.write_same_vcpu (hR.states d hd) _ gs gt },
    fun h => StatesEquivFor.write_same_vcpu (hA h) _ gs gt, hJ s g gs hs, hJ s' g gt hs'⟩

/-- A deterministic `asUser` step on a readable TCB. -/
theorem asUser_rr (ht : aag.canRead t) (hI : ∀ σ, I σ → ∃ x, σ.kheap t = some (.tcb x)) {f : UserMonad Unit}
    (hf : ∀ uc, ∃ u, f uc = ({((), u)}, False))
    (hJ : ∀ σ x u, σ.kheap t = some (.tcb x) → I σ → J (updK σ t (.tcb { x with tcbArch := archTcbContextSet u x.tcbArch }))) :
    Rr2 aag l I J (asUser t f : SMonad DetExt Unit) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨xs, ks⟩ := hI s hs
  have kt : s'.kheap t = some (.tcb xs) := by rw [← kheap_eq_of_obs hR hA (Or.inl ht)]; exact ks
  obtain ⟨u, hu⟩ := hf (archTcbContextGet xs.tcbArch)
  rw [Fl4ProofsA64.P3.Endp.asUser_writeAD ks hu] at hx
  rw [Fl4ProofsA64.P3.Endp.asUser_writeAD kt hu] at hy
  obtain rfl : x = ((), _) := hx
  obtain rfl : y = ((), _) := hy
  exact ⟨rfl, hR.write_same t (NonArch.tcb _), hA.write_same t (NonArch.tcb _), hJ s xs u ks hs, hJ s' xs u kt hs'⟩

theorem getV_rr (hv : aag.canRead vr) (hI : ∀ σ, I σ → ∃ g, σ.kheap vr = some (.archObj (.vcpu g))) :
    Rr2 aag l I I (getVcpu vr : SMonad DetExt Vcpu) := by
  intro s s' hR hA hs hs' x hx y hy
  obtain ⟨ks, es⟩ := getVcpu_mem hx
  obtain ⟨kt, et⟩ := getVcpu_mem hy
  rw [← kheap_eq_of_obs hR hA (Or.inl hv), ks] at kt
  injection kt with kt; injection kt with kt; injection kt with kt
  rw [es, et]; exact ⟨kt, hR, hA, hs, hs'⟩

theorem inval_kp {P : State DetExt → Prop} (hM : ∀ σ ms, P σ → P { σ with machineState := ms })
    (hA : ∀ σ a, P σ → P { σ with archState := a }) : Kp P (vcpuInvalidateActive : SMonad DetExt Unit) := by
  have dis : Kp P (vcpuDisable none : SMonad DetExt Unit) := by
    unfold vcpuDisable disableVirtTimer
    repeat' first | exact Kp.mop hM | exact Kp.pure _ | apply Kp.bind | intro _
  have md : Kp P (NonDet.modify fun s : State DetExt => { s with archState := { s.archState with armCurrentVcpu := none } } :
      SMonad DetExt Unit) := fun σ h y hy => by obtain rfl : y = _ := hy; exact hA _ _ h
  unfold vcpuInvalidateActive
  intro σ h y hy
  obtain ⟨z, hz, h2⟩ := bind_mem hy
  obtain rfl : z = (σ.archState.armCurrentVcpu, σ) := hz
  dsimp only at h2
  generalize σ.archState.armCurrentVcpu = c at h2
  rcases c with _ | ⟨_, _ | _⟩ <;> (try dsimp only at h2) <;>
    first
    | (obtain ⟨w, hw, h3⟩ := bind_mem h2
       exact md w.2 (dis σ h w hw) y h3)
    | (obtain ⟨w, hw, h3⟩ := bind_mem h2
       exact md w.2 ((Kp.pure () : Kp P (Pure.pure () : SMonad DetExt Unit)) σ h w hw) y h3)
    | exact md σ h y (by simpa using h2)

theorem DI.tcbUpd {σ : State DetExt} {x : Tcb} (h : DI vr t σ) (hx : σ.kheap t = some (.tcb x)) (y : KernelObject) (hy : ∃ z, y = .tcb z) :
    DI vr t (updHeap σ t y) := by
  obtain ⟨⟨g, hg⟩, _⟩ := h
  obtain ⟨z, rfl⟩ := hy
  have ne : vr ≠ t := fun e => by subst e; simp [hg] at hx
  exact ⟨⟨g, by simp [updHeap, Function.update_apply, ne, hg]⟩, z, by simp [updHeap]⟩

theorem DI.vcpuUpd {σ : State DetExt} {g : Vcpu} (h : DI vr t σ) (hg : σ.kheap vr = some (.archObj (.vcpu g))) (v' : Vcpu) :
    DI vr t (updHeap σ vr (.archObj (.vcpu v'))) := by
  obtain ⟨_, x, hx⟩ := h
  have ne : t ≠ vr := fun e => by subst e; simp [hg] at hx
  exact ⟨⟨v', by simp [updHeap]⟩, x, by simp [updHeap, Function.update_apply, ne, hx]⟩

/-- **`dissociateVcpuTcb`** respects `ReadsEquiv`/`AffectsEquiv`: the VCPU and the TCB are readable and exist; both runs start with the same current VCPU `c`. -/
theorem dissociateVcpuTcb_rr (aag : PASA L) (l : L) (vr t : ObjRef) (c : Option (ObjRef × Bool)) (hv : aag.canRead vr) (ht : aag.canRead t)
    {s s' : State DetExt} (hR : ReadsEquiv aag s s') (hA : AffectsEquiv aag l s s')
    (hs : DI vr t s ∧ s.archState.armCurrentVcpu = c) (hs' : DI vr t s' ∧ s'.archState.armCurrentVcpu = c)
    {x y : Unit × State DetExt} (hx : x ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) s').1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have key : Rr2 aag l (fun σ => DI vr t σ ∧ σ.archState.armCurrentVcpu = c) (DI vr t) (dissociateVcpuTcb vr t : SMonad DetExt Unit) := by
    unfold dissociateVcpuTcb
    refine Rr2.bind (tcbGet_rr ht (fun σ h => h.1.2) _) fun tV => Rr2.bind (getV_rr hv (fun σ h => h.1.1)) fun v =>
      Rr2.bind (Rr2.assert _) fun _ => Rr2.getsArm (fun σ h => h.2) ?_
    refine Rr2.bind (J := DI vr t) ?_ fun _ => Rr2.bind (tcbSet_rr ht (fun σ h => h.2) _ fun σ x hx h => h.tcbUpd hx _ ⟨_, rfl⟩) fun _ =>
      Rr2.bind (setVcpu_rr hv (fun σ h => h.1) _ fun σ g hg h => h.vcpuUpd hg _) fun _ =>
      asUser_rr ht (fun σ h => h.2) (fun uc => ⟨⟨uc.userFpuState, Function.update uc.userRegs .spsrEl1
          (sanitiseRegister false .spsrEl1 (uc.userRegs .spsrEl1))⟩, ?_⟩) fun σ x u hx h => h.tcbUpd hx _ ⟨_, rfl⟩
    · by_cases h : ∃ a, c = some (vr, a)
      · simp only [NonDet.when, if_pos h]
        intro s s' hR hA hs hs' x hx y hy
        have r := inval_rr aag l c hR hA hs.2 hs'.2 hx hy
        exact ⟨rfl, r.1, r.2, inval_kp (fun _ _ h => h) (fun _ _ h => h) s hs.1 x hx,
          inval_kp (fun _ _ h => h) (fun _ _ h => h) s' hs'.1 y hy⟩
      · simp only [NonDet.when, if_neg h]
        intro s s' hR hA hs hs' x hx y hy
        obtain rfl : x = ((), s) := hx
        obtain rfl : y = ((), s') := hy
        exact ⟨rfl, hR, hA, hs.1, hs'.1⟩
    · show (getRegister _ >>= _) uc = _
      rw [nd_bind_one (rfl : getRegister .spsrEl1 uc = ({(_, uc)}, False))]
      rfl
  have r := key s s' hR hA hs hs' x hx y hy
  exact ⟨r.2.1, r.2.2.1⟩

end

end Fl4ProofsA64.P4
