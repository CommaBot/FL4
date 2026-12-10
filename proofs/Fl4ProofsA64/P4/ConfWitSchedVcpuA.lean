/-
P4 (DESIGN.md §9), confidentiality **C10-V5 witnesses, slice A (`ConfWitSchedVcpuA`)**: a two-domain world for the VCPU scheduler premises, under `wAagS`.
Subject domain: TCB `1` ↔ VCPU `6`. Hidden domain `hiD`: TCB `3` ↔ VCPU `8`, whose virtual-timer event is masked. `idleThreadPtr` / `idleScPtr` are left free.
Two entry pairs: `6` current and active in `loD`; `8` current and active in `hiD` (a silent, unreadable current domain). The two runs of a pair differ only in the
hidden TCB `3`'s priority. Each state satisfies `v5s_SilVMasked`, `VcpuDom`, `VcpuLink`, `VTimerIdle` and `VtM`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfSchedVcpuSil
import Fl4ProofsA64.P4.ConfWitVcpuDom

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

/-- The hidden thread, unlinked and linked; `q` is the hidden difference of the two runs. -/
def c10s_t3 (q : Priority) : Tcb := { tcbF .running none with tcbDomain := hiD, tcbPriority := q }
def c10s_t3L (q : Priority) : Tcb := { c10s_t3 q with tcbArch := { (c10s_t3 q).tcbArch with tcbVcpu := some 8 } }
/-- The hidden VCPU: every VPPI event masked. -/
def c10s_v8 : Vcpu := { wvcV with vcpuVppiMasked := fun _ => true }
def c10s_v8L : Vcpu := { c10s_v8 with vcpuTcb := some 3 }

def c10s_o : Notification := ⟨.idleNtfn, none, none⟩

/-- The linked heap over `wvcS`: the hidden objects `3`, `8` unlinked first, then the four link fields. -/
def c10s_S (q : Priority) : State DetExt :=
  updK (updK (updK (updK (updK (updK (wvcS c10s_o) 3 (.tcb (c10s_t3 q))) 8 (.archObj (.vcpu c10s_v8))) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk)))
    3 (.tcb (c10s_t3L q))) 8 (.archObj (.vcpu c10s_v8L))

/-- The world: current domain `d`, current thread `th`, current VCPU `c`. -/
def c10s_W (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : State DetExt :=
  { c10s_S q with curDomain := d, curThread := th, archState := { (c10s_S q).archState with armCurrentVcpu := c, armGicvcpuNumlistregs := 2 } }

def c10s_base (d : Domain) (th : ObjRef) : State DetExt :=
  { updK (updK (updK (u0 maxTime) 1 (.tcb tLk)) 6 (.archObj (.vcpu vLk))) 8 (.archObj (.vcpu c10s_v8L)) with curDomain := d, curThread := th }

theorem c10s_swap (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : c10s_W d th c q =
    { hA (tmF (updK (c10s_base d th) 3 (.tcb (c10s_t3L q)))) with
      archState := { (hA (tmF (updK (c10s_base d th) 3 (.tcb (c10s_t3L q))))).archState with armCurrentVcpu := c } } := by
  have hk : (c10s_S q).kheap = (updK (c10s_base d th) 3 (.tcb (c10s_t3L q))).kheap := by
    funext p
    simp only [c10s_S, c10s_base, wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]
    split_ifs <;> simp_all
  exact congrArg (fun k => ({ c10s_W d th c q with kheap := k } : State DetExt)) hk

theorem c10s_obj {d : Domain} {th : ObjRef} {c : Option (ObjRef × Bool)} {q : Priority} {p : ObjRef} {ko : KernelObject}
    (hk : (c10s_W d th c q).kheap p = some ko) :
    (p = 1 ∧ ko = .tcb tLk) ∨ (p = 3 ∧ ko = .tcb (c10s_t3L q)) ∨ (p = 6 ∧ ko = .archObj (.vcpu vLk)) ∨
      (p = 7 ∧ ko = .schedContext scT 0) ∨ (p = 8 ∧ ko = .archObj (.vcpu c10s_v8L)) := by
  rw [c10s_swap] at hk
  change (updK (c10s_base d th) 3 (.tcb (c10s_t3L q))).kheap p = some ko at hk
  simp only [c10s_base, u0, updK_kheap, Function.update_apply] at hk
  split_ifs at hk <;> simp_all

theorem c10s_k (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) :
    (c10s_W d th c q).kheap 1 = some (.tcb tLk) ∧ (c10s_W d th c q).kheap 3 = some (.tcb (c10s_t3L q)) ∧
    (c10s_W d th c q).kheap 6 = some (.archObj (.vcpu vLk)) ∧ (c10s_W d th c q).kheap 8 = some (.archObj (.vcpu c10s_v8L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c10s_W, c10s_S, wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]

theorem c10s_hi3 : wAagS.objAbs 3 = ExL.hi := by simp [wAagS]
theorem c10s_hi8 : wAagS.objAbs 8 = ExL.hi := by simp [wAagS]
theorem c10s_edge {a b : ObjRef} (h : wAagS.objAbs a = wAagS.objAbs b) : (wAagS.objAbs a, Auth.control, wAagS.objAbs b) ∈ wAagS.policy := by
  have m : ∀ a b : ObjRef, wAagS.objAbs a = wAagS.objAbs b → (wAagS.objAbs a, Auth.control, wAagS.objAbs b) ∈ wAagS.policy := fun a b h => h
  exact m a b h

theorem c10s_ref (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : PasRefined wAagS (c10s_W d th c q) := by
  have w := wvc_refined c10s_o rfl
  have ne3 : NoEdgeObj (some (.tcb (c10s_t3 q))) := by
    refine ⟨fun idx cap h => ?_, fun t h => ?_, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ _ h => (nomatch h), fun e h => ?_, fun r h => ?_⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [c10s_t3, tcbF, defaultTcb, ExtTcb.default]
    · cases h; simp [c10s_t3, tcbF, tcbStToAuth, defaultTcb, defaultArchTcb, ExtTcb.default]
    · simp [PteIn] at h
    · simp [PoolEnt] at h
  have ne8 : NoEdgeObj (some (.archObj (.vcpu c10s_v8))) := by
    simp only [NoEdgeObj]
    refine ⟨fun _ _ h => ?_, fun t h => (nomatch h), fun vc h => ?_, fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ _ h => (nomatch h), fun e h => ?_, fun r h => ?_⟩
    · simp [capOf] at h
    · cases h; exact ⟨rfl, rfl⟩
    · simp [PteIn] at h
    · simp [PoolEnt] at h
  have r0 : PasRefined wAagS (updK (updK (wvcS c10s_o) 3 (.tcb (c10s_t3 q))) 8 (.archObj (.vcpu c10s_v8))) := by
    have ch : ∀ x, (updK (updK (wvcS c10s_o) 3 (.tcb (c10s_t3 q))) 8 (.archObj (.vcpu c10s_v8))).kheap x ≠ (wvcS c10s_o).kheap x →
        x = 8 ∧ (updK (updK (wvcS c10s_o) 3 (.tcb (c10s_t3 q))) 8 (.archObj (.vcpu c10s_v8))).kheap x = some (.archObj (.vcpu c10s_v8)) ∨
        x = 3 ∧ (updK (updK (wvcS c10s_o) 3 (.tcb (c10s_t3 q))) 8 (.archObj (.vcpu c10s_v8))).kheap x = some (.tcb (c10s_t3 q)) := fun x h => by
      by_cases h8 : x = 8
      · subst h8; exact Or.inl ⟨rfl, by simp [updK_kheap]⟩
      by_cases h3 : x = 3
      · subst h3; exact Or.inr ⟨rfl, by simp [updK_kheap, Function.update_apply]⟩
      exact absurd (by simp only [updK_kheap]; rw [Function.update_of_ne h8, Function.update_of_ne h3]) h
    refine PasRefined.of_noEdgeHeap w (fun x h => Or.inl ?_) (fun x t h hk => ?_) rfl rfl rfl
    · rcases ch x h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [ne8, ne3]
    · rcases ch x h with ⟨-, e⟩ | ⟨rfl, e⟩ <;> rw [e] at hk <;> cases hk
      rw [c10s_hi3]; show ExL.hi ∈ wAagS.domainAbs hiD
      simp [wAagS]
  have r1 := PasRefined.of_grow (p := 1) (old := .tcb tLo) (new := .tcb tLk) r0
    (by simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply])
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨6, rfl, c10s_edge (by rw [lo1, wvc_lo])⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have r2 := PasRefined.of_grow (p := 6) (old := .archObj (.vcpu wvcV)) (new := .archObj (.vcpu vLk)) r1
    (by simp [updHeap, updK, Function.update_apply]; exact wvc_k6 c10s_o)
    ⟨Or.inr (Or.inr ⟨1, rfl, c10s_edge (by rw [wvc_lo, lo1])⟩), Or.inl rfl⟩
  have r3 := PasRefined.of_grow (p := 3) (old := .tcb (c10s_t3 q)) (new := .tcb (c10s_t3L q)) r2
    (by simp [updHeap, updK, Function.update_apply])
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨8, rfl, c10s_edge (by rw [c10s_hi3, c10s_hi8])⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have r4 := PasRefined.of_grow (p := 8) (old := .archObj (.vcpu c10s_v8)) (new := .archObj (.vcpu c10s_v8L)) r3
    (by simp [updHeap, updK, Function.update_apply])
    ⟨Or.inr (Or.inr ⟨3, rfl, c10s_edge (by rw [c10s_hi8, c10s_hi3])⟩), Or.inl rfl⟩
  exact PasRefined.of_noEdgeHeap r4 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl

theorem c10s_pair (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) {q q' : Priority} (hne : q ≠ q') :
    ReadsEquiv wAagS (c10s_W d th c q) (c10s_W d th c q') ∧ AffectsEquiv wAagS ExL.lo (c10s_W d th c q) (c10s_W d th c q') ∧
    c10s_W d th c q ≠ c10s_W d th c q' := by
  have R := ((ReadsEquiv.refl wAagS (c10s_base d th)).write_unobs (NonArch.tcb (c10s_t3L q)) (NonArch.tcb (c10s_t3L q')) not_read3).tmF
  have A := ((AffectsEquiv.refl wAagS ExL.lo (c10s_base d th)).write_unobs (NonArch.tcb (c10s_t3L q)) (NonArch.tcb (c10s_t3L q'))
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF
  have R' : ReadsEquiv wAagS (hA (tmF (updK (c10s_base d th) 3 (.tcb (c10s_t3L q))))) (hA (tmF (updK (c10s_base d th) 3 (.tcb (c10s_t3L q'))))) :=
    { R with states := fun e he => StatesEquivFor.hA (R.states e he) rfl }
  have A' : AffectsEquiv wAagS ExL.lo (hA (tmF (updK (c10s_base d th) 3 (.tcb (c10s_t3L q))))) (hA (tmF (updK (c10s_base d th) 3 (.tcb (c10s_t3L q'))))) :=
    fun hc => StatesEquivFor.hA (A hc) rfl
  have r := setCur_rr wAagS ExL.lo R' A' c (fun x e' _ => vag_refl _ _ _)
  refine ⟨by rw [c10s_swap d th c q, c10s_swap d th c q']; exact r.1, by rw [c10s_swap d th c q, c10s_swap d th c q']; exact r.2, fun h => hne ?_⟩
  have e := (c10s_k d th c q).2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (c10s_k d th c q').2.1)
  exact congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e))

theorem c10s_link (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : VcpuLink (c10s_W d th c q) := by
  obtain ⟨k1, k3, k6, k8⟩ := c10s_k d th c q
  refine ⟨fun t tcb v e1 e2 => ?_, fun v g t e1 e2 => ?_⟩
  · rcases c10s_obj e1 with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
    · cases e2; exact ⟨vLk, by unfold vcpuAt; rw [k6], rfl⟩
    · cases e2; exact ⟨c10s_v8L, by unfold vcpuAt; rw [k8], rfl⟩
  · have e : (c10s_W d th c q).kheap v = some (.archObj (.vcpu g)) := by
      unfold vcpuAt at e1
      split at e1
      · rename_i x h; obtain rfl := Option.some.inj e1; exact h
      · cases e1
    rcases c10s_obj e with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨rfl, h⟩ <;> cases h
    · cases e2; exact ⟨tLk, k1, rfl⟩
    · cases e2; exact ⟨_, k3, rfl⟩

theorem c10s_silent8 : Silent wAagS ExL.lo 8 :=
  ⟨not_read8, fun h => not_read8 (by have := gD_reads (d := wAagS.objAbs 8) h.2; rw [c10s_hi8] at this; cases this)⟩

theorem c10s_masked (d : Domain) (th : ObjRef) (c : Option (ObjRef × Bool)) (q : Priority) : v5s_SilVMasked wAagS ExL.lo (c10s_W d th c q) := by
  intro v g hs hv
  have e : (c10s_W d th c q).kheap v = some (.archObj (.vcpu g)) := by
    unfold vcpuAt at hv
    split at hv
    · rename_i x h; obtain rfl := Option.some.inj hv; exact h
    · cases hv
  rcases c10s_obj e with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  · exact absurd wvc_read hs.1
  · rfl

theorem c10s_loRead : wAagS.canReadDomain loD :=
  ⟨ExL.lo, by simp [wAagS, lo_ne_hi], SubjectReads.lrefl⟩

theorem c10s_hiUnread : ¬ wAagS.canReadDomain hiD := fun ⟨l, hl, hr⟩ => by
  rw [show wAagS.domainAbs hiD = {ExL.hi} by simp [wAagS]] at hl
  have := gD_reads hr
  rw [show l = ExL.hi from hl] at this; cases this

/-- The single-state premises of the VCPU scheduler, with an active current VCPU `w`. -/
def c10s_Inv (w : ObjRef) (σ : State DetExt) : Prop :=
  σ.archState.armCurrentVcpu = some (w, true) ∧ v5s_SilVMasked wAagS ExL.lo σ ∧ VcpuDom σ ∧ VcpuLink σ ∧ VTimerIdle σ ∧ VtM σ

/-- One entry pair of the world: refined, related, different, both with the premises. -/
def c10s_Pair (w : ObjRef) (s t : State DetExt) : Prop :=
  PasRefined wAagS s ∧ PasRefined wAagS t ∧ s ≠ t ∧ ReadsEquiv wAagS s t ∧ AffectsEquiv wAagS ExL.lo s t ∧ c10s_Inv w s ∧ c10s_Inv w t

theorem c10s_invLo (q : Priority) : c10s_Inv 6 (c10s_W loD 1 (some (6, true)) q) := by
  refine ⟨rfl, c10s_masked _ _ _ _, fun vr a e => ?_, c10s_link _ _ _ _, fun h => absurd rfl (h 6), rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨vLk, 1, tLk, by unfold vcpuAt; rw [(c10s_k _ _ _ _).2.2.1], rfl, (c10s_k _ _ _ _).1, rfl⟩

theorem c10s_invHi (q : Priority) : c10s_Inv 8 (c10s_W hiD 3 (some (8, true)) q) := by
  refine ⟨rfl, c10s_masked _ _ _ _, fun vr a e => ?_, c10s_link _ _ _ _, fun h => absurd rfl (h 8), rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨c10s_v8L, 3, c10s_t3L q, by unfold vcpuAt; rw [(c10s_k _ _ _ _).2.2.2], rfl, (c10s_k _ _ _ _).2.1, rfl⟩

/-- **The two-domain VCPU world**: a readable current domain with the subject's active linked VCPU `6`, and an unreadable current domain with the silent
active linked VCPU `8`. -/
theorem c10s_world {q q' : Priority} (hne : q ≠ q') :
    PolicyWfNI wAagS ∧
    (wAagS.canReadDomain loD ∧ wAagS.canRead 6 ∧
      c10s_Pair 6 (c10s_W loD 1 (some (6, true)) q) (c10s_W loD 1 (some (6, true)) q')) ∧
    (¬ wAagS.canReadDomain hiD ∧ Silent wAagS ExL.lo 8 ∧
      c10s_Pair 8 (c10s_W hiD 3 (some (8, true)) q) (c10s_W hiD 3 (some (8, true)) q')) := by
  have mk : ∀ (d : Domain) (th w : ObjRef), (∀ p, c10s_Inv w (c10s_W d th (some (w, true)) p)) →
      c10s_Pair w (c10s_W d th (some (w, true)) q) (c10s_W d th (some (w, true)) q') := fun d th w h =>
    let P := c10s_pair d th (some (w, true)) hne
    ⟨c10s_ref _ _ _ _, c10s_ref _ _ _ _, P.2.2, P.1, P.2.1, h q, h q'⟩
  exact ⟨wAagS_wfNI, ⟨c10s_loRead, wvc_read, mk _ _ _ c10s_invLo⟩, c10s_hiUnread, c10s_silent8, mk _ _ _ c10s_invHi⟩

end

end Fl4ProofsA64.P4
