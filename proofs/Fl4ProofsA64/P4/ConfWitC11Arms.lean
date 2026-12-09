/-
P4 (DESIGN.md §9), confidentiality **C11 witness: `invokeDomainSet` with an active current VCPU** (`perf_domainSetV`).
On `lA o` (thread `1` of domain `loD`, linked to the active current VCPU `6`) the move to `hiD` really flushes: the exits have no current
VCPU, and the old `DomSetPre` is false on the entry states. No FPU release happens on these runs. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfInvDomSetV
import Fl4ProofsA64.P4.ConfWitVcpuDom
import Fl4ProofsA64.P4.ConfWitSetDom
import Fl4ProofsA64.P4.ConfWitDomFpu

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

/-- `vcpuFlush` keeps the FPU owner. -/
theorem c11w_owner (w : Option ObjRef) : Kp (fun σ : State DetExt => σ.archState.armCurrentFpuOwner = w) (vcpuFlush : SMonad DetExt Unit) := by
  have hS : Stab (fun σ : State DetExt => σ.archState.armCurrentFpuOwner = w) := ⟨fun _ _ h => h, fun _ _ _ _ _ h _ => h⟩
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
    rcases vt_inval h2 with ⟨z, hz, rfl⟩ | ⟨rfl, _⟩
    · exact ds none _ P1 z hz
    · exact P1
  · rw [if_neg e] at h1
    obtain rfl : y = ((), σ) := h1
    exact hP

/-- The run of the domain change from `lA o`. -/
theorem c11w_run (o : Notification) (ho : o.ntfnSc = none) : ∃ s' : State DetExt,
    ((Except.ok [] : Except Unit (List Data)), s') ∈ ((performInvocation false false false (.invokeDomain (.invokeDomainSet 1 hiD)) : PMonad DetExt (List Data)) (lA o)).1 ∧
    s'.archState.armCurrentVcpu = none ∧ s'.kheap 1 = some (.tcb { tLk with tcbDomain := hiD }) ∧ s'.kheap 3 = some (.notification o) := by
  have k1 : (lA o).kheap 1 = some (.tcb tLk) := (lB_k o).1
  have ns : NoSwitch (lA o) := fun _ h => nomatch h
  obtain ⟨u, hu, -, hp⟩ := lA_flush o ho
  have k := dsv_kpFlush 1 tLk (lA o).schedulerAction (lA o) ⟨k1, rfl⟩ u hu
  have own : u.2.archState.armCurrentFpuOwner ≠ some 1 := by
    rw [c11w_owner (lA o).archState.armCurrentFpuOwner (lA o) rfl u hu]
    intro h; cases h
  have g : (some (6 : ObjRef), lA o) ∈ ((archThreadGet ArchTcb.tcbVcpu 1 : SMonad DetExt (Option ObjRef)) (lA o)).1 := by
    unfold archThreadGet
    exact ⟨(tLk, lA o), by rw [getTcb_oneAD k1]; rfl, rfl⟩
  have fl : ((), u.2) ∈ ((vcpuFlushIfCurrent 1 : SMonad DetExt Unit) (lA o)).1 := by
    refine mem_bind_ndD (x := (some (6, true), lA o)) rfl (mem_bind_ndD (x := (some 6, lA o)) g ?_)
    unfold NonDet.when
    rw [if_pos (by rfl)]
    exact hu
  have rel : ((), u.2) ∈ ((fpuRelease 1 : SMonad DetExt Unit) u.2).1 := by
    refine mem_bind_ndD (x := (u.2.archState.armCurrentFpuOwner, u.2)) rfl ?_
    unfold NonDet.when
    rw [if_neg own]
    rfl
  have pr : ((), u.2) ∈ ((archPrepareSetDomain 1 hiD : SMonad DetExt Unit) (lA o)).1 := by
    refine mem_bind_ndD (x := ((lA o).curDomain, lA o)) rfl ?_
    unfold NonDet.when
    rw [if_pos (show (lA o).curDomain ≠ hiD by show loD ≠ hiD; decide)]
    exact mem_bind_ndD (x := ((), u.2)) fl rel
  obtain ⟨s', h2, ss⟩ := setDomain_new k.1 (fun p h => ns p (k.2 ▸ h)) hiD
  have all : ((), s') ∈ ((invokeSetDomain 1 hiD : SMonad DetExt Unit) (lA o)).1 := mem_bind_ndD (x := ((), u.2)) pr h2
  refine ⟨s', mem_liftED (mem_bind_ndD (x := ((), s')) all rfl), ?_, ?_, ?_⟩
  · rw [ss.2.2.2]; exact flush_cur hu
  · rw [congrFun ss.1 1, updK_kheap, Function.update_self]
  · rw [congrFun ss.1 3, updK_kheap, Function.update_of_ne (show (3 : ObjRef) ≠ 1 by decide)]
    exact hp.2.1

/-- **The witness**: two related, different `PasRefined` states with an active current VCPU satisfy `DomSetPreV` and not `DomSetPre`; both
domain changes run through `perf_domainSetV`, flush, move the thread and end related and different. -/
theorem c11w_domSet {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    PolicyWfNI wAagS ∧ PasRefined wAagS (lA o) ∧ PasRefined wAagS (lA o') ∧ DomSetPreV wAagS 1 (lA o) ∧ DomSetPreV wAagS 1 (lA o') ∧
    ¬ DomSetPre wAagS 1 (lA o) ∧ ¬ DomSetPre wAagS 1 (lA o') ∧ lA o ≠ lA o' ∧
    (lA o).archState.armCurrentVcpu = some (6, true) ∧ (lA o).curDomain ≠ hiD ∧
    ∃ x y : Except Unit (List Data) × State DetExt,
      x ∈ ((performInvocation false false false (.invokeDomain (.invokeDomainSet 1 hiD)) : PMonad DetExt (List Data)) (lA o)).1 ∧
      y ∈ ((performInvocation false false false (.invokeDomain (.invokeDomainSet 1 hiD)) : PMonad DetExt (List Data)) (lA o')).1 ∧
      x.1 = y.1 ∧ ReadsEquiv wAagS x.2 y.2 ∧ AffectsEquiv wAagS ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧
      x.2.archState.armCurrentVcpu = none ∧ y.2.archState.armCurrentVcpu = none ∧
      x.2.kheap 1 = some (.tcb { tLk with tcbDomain := hiD }) ∧ y.2.kheap 1 = some (.tcb { tLk with tcbDomain := hiD }) := by
  have lo7 : wAagS.objAbs 7 = ExL.lo := by
    show (if (7 : ObjRef) = 3 ∨ (7 : ObjRef) = 8 ∨ (7 : ObjRef) = idleThreadPtr ∨ (7 : ObjRef) = idleScPtr then ExL.hi else ExL.lo) = ExL.lo
    exact if_neg (by decide)
  have pre : ∀ n : Notification, DomSetPreV wAagS 1 (lA n) := fun n =>
    ⟨canRead_of_owned lo1, ⟨tLk, (lB_k n).1, fun sc h => by obtain rfl : (7 : ObjRef) = sc := Option.some.inj h
                                                            exact canRead_of_owned lo7,
      fun v h => by obtain rfl : (6 : ObjRef) = v := Option.some.inj h
                    rw [wvc_lo, lo1]⟩, (fun _ h => nomatch h), lB_link n rfl⟩
  have P := lA_pair o o' hne
  obtain ⟨s', hs, cs, ks, ns⟩ := c11w_run o ho
  obtain ⟨t', ht, ct, kt, nt⟩ := c11w_run o' ho'
  have rr := perf_domainSetV wAagS ExL.lo false false false 1 hiD _ _ P.1 P.2.1 (pre o) (pre o') _ hs _ ht
  refine ⟨wAagS_wfNI, lA_ref o ho, lA_ref o' ho', pre o, pre o', (fun h => nomatch h.2.2.2), (fun h => nomatch h.2.2.2), P.2.2, rfl,
    show loD ≠ hiD by decide, _, _, hs, ht, rr.1, rr.2.1, rr.2.2, fun h => hne ?_, cs, ct, ks, kt⟩
  have h' : s' = t' := h
  rw [h', nt] at ns
  exact (KernelObject.notification.inj (Option.some.inj ns)).symm

end

end Fl4ProofsA64.P4
