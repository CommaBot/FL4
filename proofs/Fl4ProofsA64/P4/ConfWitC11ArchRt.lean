/-
P4 (DESIGN.md §9), confidentiality **C11 witness: an architecture retype with an active current VCPU** (`arv_perf_archRetype`).
The `ckS` objects with the untyped's free index `0`, plus a VCPU `8` linked to thread `1` and active; a real 4 KiB `smallPageObj` retype
without reset into `hS`. The old `ArchRtPre` is false. A non-VCPU type never uses the `arv_CurV` premise, so this does not exercise it.
Premise `hcb3` [P]. No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfInvUntypedArchV
import Fl4ProofsA64.P4.ConfWitArchRetype
import Fl4ProofsA64.P4.ConfWitRdCtx
import Fl4ProofsA64.P4.AcVcpuGrow

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

def c11r_cu : CnodeContents := Function.update csF [false] (some (.untypedCap false 4096 12 0))
def c11r_K (o : Notification) : State Unit := updK (jS (fBase o)) 4 (.cnode 1 c11r_cu)
def c11r_t : Tcb := { tcbF .running none with tcbArch := { (tcbF .running none).tcbArch with tcbVcpu := some 8 } }
def c11r_v0 : Vcpu := default
def c11r_v : Vcpu := { c11r_v0 with vcpuTcb := some 1 }
def c11r_H (o : Notification) : State DetExt :=
  updK (updK (updK (emb (c11r_K o)) 8 (.archObj (.vcpu c11r_v0))) 1 (.tcb c11r_t)) 8 (.archObj (.vcpu c11r_v))
/-- VCPU `8` is current and active; the current domain is its thread's. -/
def c11r_S (o : Notification) : State DetExt :=
  { c11r_H o with curDomain := c11r_t.tcbDomain, archState := { (c11r_H o).archState with armCurrentVcpu := some (8, true) } }

theorem c11r_cu_wf : wellFormedCnodeN 1 c11r_cu := wf_updA _ csF_wf rfl

theorem c11r_k (o : Notification) (p : ObjRef) : (c11r_S o).kheap p =
    if p = 8 then some (.archObj (.vcpu c11r_v)) else if p = 1 then some (.tcb c11r_t) else if p = 4 then some (.cnode 1 c11r_cu) else jK (fBase o) p := by
  show Function.update (Function.update (Function.update (Function.update (jK (fBase o)) 4 (some (.cnode 1 c11r_cu))) 8 (some (.archObj (.vcpu c11r_v0)))) 1
    (some (.tcb c11r_t))) 8 (some (.archObj (.vcpu c11r_v))) p = _
  simp only [Function.update_apply]
  split_ifs <;> rfl

theorem c11r_ref (o : Notification) (ho : o = nIdle ∨ o = nAct) : PasRefined aagC (c11r_S o) := by
  have w : WitSt (c11r_K o) := (jS_witSt (fBase_ok o (ntfn_ok ho))).upd 4 (cnode_wo (fun l c hc => by
    simp only [c11r_cu, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by norm_num))))
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc; exact Or.inl rfl)
      | (cases hc)))
  have r0 : PasRefined aagC (emb (c11r_K o)) := pasRefined_emb.2 (wit_refinedD w)
  have r1 : PasRefined aagC (updK (emb (c11r_K o)) 8 (.archObj (.vcpu c11r_v0))) := by
    refine PasRefined.of_noEdgeHeap r0 (fun x hx => ?_) (fun x t hx e => ?_) rfl rfl rfl
    all_goals
      have q : x = 8 := by
        by_contra n; exact hx (Function.update_of_ne n _ _)
      subst q
    · refine Or.inl ?_
      show NoEdgeObj (Function.update (emb (c11r_K o)).kheap (8 : ObjRef) (some (KernelObject.archObj (.vcpu c11r_v0))) 8)
      rw [Function.update_self]
      refine ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun vc h => by cases h; exact ⟨rfl, rfl⟩, fun _ _ h => (nomatch h),
        fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    · replace e : Function.update (emb (c11r_K o)).kheap (8 : ObjRef) (some (.archObj (.vcpu c11r_v0))) 8 = some (.tcb t) := e
      rw [Function.update_self] at e
      cases e
  have m : ∀ a b : ObjRef, aagC.objAbs a = aagC.objAbs b → (aagC.objAbs a, Auth.control, aagC.objAbs b) ∈ aagC.policy := fun _ _ h => h
  have l18 : aagC.objAbs 1 = aagC.objAbs 8 := (ownA 1 (by decide)).trans (ownA 8 (by decide)).symm
  have r2 := PasRefined.of_grow (p := 1) (old := .tcb (tcbF .running none)) (new := .tcb c11r_t) r1
    (show Function.update (Function.update (jK (fBase o)) 4 (some (.cnode 1 c11r_cu))) 8 (some (.archObj (.vcpu c11r_v0))) 1 = _ by
      simp [Function.update_apply, jK, fBase])
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨8, rfl, m _ _ l18⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have r3 := PasRefined.of_grow (p := 8) (old := .archObj (.vcpu c11r_v0)) (new := .archObj (.vcpu c11r_v)) r2
    (show Function.update (Function.update (Function.update (jK (fBase o)) 4 (some (.cnode 1 c11r_cu))) 8 (some (.archObj (.vcpu c11r_v0))))
      1 (some (.tcb c11r_t)) 8 = _ by simp [Function.update_apply])
    ⟨Or.inr (Or.inr ⟨1, rfl, m _ _ l18.symm⟩), Or.inl rfl⟩
  exact PasRefined.of_noEdgeHeap r3 (fun _ h => absurd rfl h) (fun _ _ h _ => absurd rfl h) rfl rfl rfl

theorem c11r_pair : ReadsEquiv aagC (c11r_S nIdle) (c11r_S nAct) ∧ AffectsEquiv aagC ExL.lo (c11r_S nIdle) (c11r_S nAct) := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨R0, A0⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 c11r_cu) [4]
  obtain ⟨R1, A1⟩ := rgSt_equiv_any R0 A0 rfl (.archObj (.vcpu c11r_v0)) [8]
  obtain ⟨R2, A2⟩ := rgSt_equiv_any R1 A1 rfl (.tcb c11r_t) [1]
  obtain ⟨R3, A3⟩ := rgSt_equiv_any R2 A2 rfl (.archObj (.vcpu c11r_v)) [8]
  obtain ⟨R, A⟩ := setCur_rr aagC ExL.lo R3 A3 (some (8, true)) (fun _ _ _ => ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩)
  refine ⟨{ R with curDomain := rfl, states := fun d hd => ?_ }, fun hc => ?_⟩
  · have h := R.states d hd; unfold StatesEquivForLabels at h ⊢; exact { h with }
  · have h := A hc; unfold StatesEquivForLabels at h ⊢; exact { h with }

/-- This retype body keeps the arch state. -/
theorem c11r_arch {σ : State DetExt} {x : Unit × State DetExt} (h : x ∈ ((retypeBody csSlot 4096 4096 rtT 0 [hS] false : SMonad DetExt Unit) σ).1) :
    x.2.archState = σ.archState := by
  have loop : ∀ (zs : List (CslotPtr × ObjRef)) (s : State DetExt) (y : Unit × State DetExt),
      y ∈ ((NonDet.mapMx (createCap rtT 0 csSlot false) zs : SMonad DetExt Unit) s).1 → y.2.archState = s.archState := by
    intro zs
    induction zs with
    | nil =>
      intro s y h
      rw [show y = ((), s) from h]
    | cons z zs ih =>
      intro s y h
      unfold NonDet.mapMx at h; obtain ⟨u, hu, k⟩ := bind_mem h
      obtain ⟨_, _, -, -, e⟩ := setCap_mem (p := z.1.1) (cref := z.1.2) (createCap_decomp hu)
      exact (ih _ _ k).trans (congrArg (fun w : Unit × State DetExt => w.2.archState) e)
  unfold retypeBody at h
  obtain ⟨⟨c, s1⟩, h1, k1⟩ := bind_mem h
  obtain rfl : s1 = σ := (getCap_memC h1).2
  obtain ⟨y2, h2, k2⟩ := bind_mem k1; obtain rfl := pure_mem h2
  obtain ⟨y3, h3, k3⟩ := bind_mem k2; obtain rfl := pure_mem h3
  obtain ⟨⟨u4, s4⟩, h4, k4⟩ := bind_mem k3; obtain ⟨⟨r5, s5⟩, h5, k5⟩ := bind_mem k4
  obtain ⟨⟨u6, s6⟩, h6, k6⟩ := bind_mem k5
  obtain ⟨_, _, -, -, a4⟩ := setCap_mem (p := csSlot.1) (cref := csSlot.2) h4
  have a5 : s5.archState = s4.archState := by
    rcases (retypeRegion_mem h5).2 with ⟨-, e⟩ | ⟨-, e⟩ <;> exact (congrArg (fun w : State DetExt => w.archState) e).trans rfl
  obtain ⟨mr, a6⟩ := initArchObjects_rest h6
  exact (loop _ _ _ k6).trans ((congrArg (fun w : State DetExt => w.archState) a6).trans
    (a5.trans (congrArg (fun w : Unit × State DetExt => w.2.archState) a4)))

/-- **The witness** ([P] `hcb3`): both states have the active linked VCPU, satisfy `arv_ArchRtPre` and not `ArchRtPre`; both retypes run through `arv_perf_archRetype`. -/
theorem c11r_retype (hcb3 : 3 ≤ resetChunkBits) (i : Invocation) (hi : i = .invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false)) :
    PolicyWfNI aagC ∧ PasRefined aagC (c11r_S nIdle) ∧ PasRefined aagC (c11r_S nAct) ∧ c11r_S nIdle ≠ c11r_S nAct ∧
    (∀ o, (c11r_S o).archState.armCurrentVcpu = some (8, true) ∧ VcpuDom (c11r_S o) ∧ (c11r_S o).kheap 1 = some (.tcb c11r_t) ∧ ∀ K, ¬ ArchRtPre aagC K i (c11r_S o)) ∧
    ∃ x y : Except Unit (List Data) × State DetExt, x ∈ ((performInvocation false false false i : PMonad DetExt (List Data)) (c11r_S nIdle)).1 ∧
      y ∈ ((performInvocation false false false i : PMonad DetExt (List Data)) (c11r_S nAct)).1 ∧ x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧
      capsOfState x.2 hS = some rtC ∧ capsOfState y.2 hS = some rtC ∧ x.2.archState.armCurrentVcpu = some (8, true) ∧ y.2.archState.armCurrentVcpu = some (8, true) := by
  subst hi
  have k0 : ∀ o, (c11r_S o).kheap 0 = some (.notification o) := fun o => by rw [c11r_k]; simp [jK, fBase]
  have k1 : ∀ o, (c11r_S o).kheap 1 = some (.tcb c11r_t) := fun o => by rw [c11r_k]; simp
  have run : ∀ o, ∃ s' : State DetExt, ((Except.ok [] : Except Unit (List Data)), s') ∈ ((performInvocation false false false (.invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false)) :
      PMonad DetExt (List Data)) (c11r_S o)).1 ∧ s'.kheap 0 = some (.notification o) ∧ capsOfState s' hS = some rtC ∧ s'.archState.armCurrentVcpu = some (8, true) := fun o => by
    obtain ⟨s', hb, e0, cp⟩ := rt_body (c11r_S o) c11r_cu 0 (by rw [c11r_k]; simp) c11r_cu_wf (Function.update_self ..)
    have iu : ((Except.ok () : Except Unit Unit), s') ∈ ((invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false) : PMonad DetExt Unit) (c11r_S o)).1 := by
      unfold invokeUntyped
      refine mem_bindE_okD (s' := c11r_S o) (a := ()) ?_ (mem_liftED hb)
      unfold NonDetE.whenE; rw [if_neg (by simp)]; rfl
    exact ⟨s', mem_bindE_okD (s' := s') (a := ()) iu rfl, e0.trans (k0 o), cp, by rw [c11r_arch hb]; rfl⟩
  have pre : ∀ o, o = nIdle ∨ o = nAct → arv_ArchRtPre aagC (fun σ => RdK aagC (trunc σ)) (.invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false)) (c11r_S o) := fun o ho =>
    ⟨⟨canRead_of_owned (ownA 4 (by decide)), fun d hd => by obtain rfl := List.mem_singleton.1 hd; exact ⟨canRead_of_owned (ownA 4 (by decide)), by simp [csSlot, hS]⟩⟩,
      c11r_ref o ho, fun _ h => (nomatch h), fun h => (nomatch h)⟩
  obtain ⟨s', hs, a0, ac, av⟩ := run nIdle; obtain ⟨t', ht, b0, bc, bv⟩ := run nAct
  have rr := arv_perf_archRetype aagC ExL.lo (rdCtx_rdK ExL.lo) hcb3 false false false (inv := .invokeUntyped (.retype csSlot false 4096 4096 rtT 0 [hS] false)) ⟨_, rfl⟩
    _ _ c11r_pair.1 c11r_pair.2 (pre _ (Or.inl rfl)) (pre _ (Or.inr rfl)) _ hs _ ht
  exact ⟨gD_policyWfNI, c11r_ref _ (Or.inl rfl), c11r_ref _ (Or.inr rfl), k0_diff (k0 _) (k0 _), fun o => ⟨rfl, fun vr a e => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨c11r_v, 1, c11r_t, by unfold vcpuAt; rw [c11r_k]; simp, rfl, k1 o, rfl⟩, k1 o, fun _ h => nomatch h.2.2.1⟩,
    _, _, hs, ht, rr.1, rr.2.1, rr.2.2, k0_diff a0 b0, ac, bc, av, bv⟩

end

end Fl4ProofsA64.P4
