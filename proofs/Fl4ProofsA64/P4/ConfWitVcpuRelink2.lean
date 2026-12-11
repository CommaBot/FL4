/-
P4 (DESIGN.md §9), confidentiality **C10-W1, `ConfWitVcpuRelink2`** (Neon C9 P2-2, both `dissociate` branches of `associateVcpuTcb`).
Two threads and two VCPUs, linked `1 ↔ 5` and `9 ↔ 6` (`5`, not `7`: `7` is thread `1`'s scheduling context). `setTCB 6 1` runs
`dissociateVcpuTcb 5 1` (the thread's old VCPU), `dissociateVcpuTcb 6 9` (the VCPU's old thread), links `6 ↔ 1` and runs `vcpuSwitch (some 6)`.
Two list registers, no current VCPU; the runs differ only in the hidden notification `3`. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitVcpuSetTcb

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical
noncomputable section

def c10r_t9 : Tcb := { tLo with tcbSchedContext := none }
def c10r_t1L : Tcb := { tLo with tcbArch := { tLo.tcbArch with tcbVcpu := some 5 } }
def c10r_t9L : Tcb := { c10r_t9 with tcbArch := { c10r_t9.tcbArch with tcbVcpu := some 6 } }
def c10r_v5 : Vcpu := { wvcV with vcpuTcb := some 1 }
def c10r_v6 : Vcpu := { wvcV with vcpuTcb := some 9 }

/-- Two list registers, no current VCPU. -/
def c10r_nr (s : State DetExt) : State DetExt :=
  { s with archState := { s.archState with armCurrentVcpu := none, armGicvcpuNumlistregs := 2 } }

/-- The linked heap over `wvcS o`: first the unlinked objects `9`, `5`, then the four link fields. -/
def c10r_S (o : Notification) : State DetExt :=
  updK (updK (updK (updK (updK (updK (wvcS o) 9 (.tcb c10r_t9)) 5 (.archObj (.vcpu wvcV))) 1 (.tcb c10r_t1L)) 5 (.archObj (.vcpu c10r_v5)))
    9 (.tcb c10r_t9L)) 6 (.archObj (.vcpu c10r_v6))
def c10r_B (o : Notification) : State DetExt := c10r_nr (c10r_S o)
def c10r_base : State DetExt :=
  updK (updK (updK (updK (u0 maxTime) 1 (.tcb c10r_t1L)) 5 (.archObj (.vcpu c10r_v5))) 9 (.tcb c10r_t9L)) 6 (.archObj (.vcpu c10r_v6))

theorem c10r_k (o : Notification) : (c10r_B o).kheap 1 = some (.tcb c10r_t1L) ∧ (c10r_B o).kheap 3 = some (.notification o) ∧
    (c10r_B o).kheap 5 = some (.archObj (.vcpu c10r_v5)) ∧ (c10r_B o).kheap 6 = some (.archObj (.vcpu c10r_v6)) ∧
    (c10r_B o).kheap 9 = some (.tcb c10r_t9L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [c10r_B, c10r_nr, c10r_S, wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]

theorem c10r_lo {p : ObjRef} (h : ¬ (p = 3 ∨ p = 8 ∨ p = idleThreadPtr ∨ p = idleScPtr)) : wAagS.objAbs p = ExL.lo := if_neg h
theorem c10r_lo5 : wAagS.objAbs 5 = ExL.lo := c10r_lo (by decide)
theorem c10r_lo9 : wAagS.objAbs 9 = ExL.lo := c10r_lo (by decide)
theorem c10r_read {p : ObjRef} (h : wAagS.objAbs p = ExL.lo) : wAagS.canRead p := by
  show SubjectReads wAagS.policy wAagS.subject (wAagS.objAbs p)
  rw [h]; exact SubjectReads.lrefl
theorem c10r_ctl {a b : ObjRef} (ha : wAagS.objAbs a = ExL.lo) (hb : wAagS.objAbs b = ExL.lo) :
    (wAagS.objAbs a, Auth.control, wAagS.objAbs b) ∈ wAagS.policy := by
  have m : ∀ a b : ObjRef, wAagS.objAbs a = wAagS.objAbs b → (wAagS.objAbs a, Auth.control, wAagS.objAbs b) ∈ wAagS.policy := fun a b h => h
  exact m a b (by rw [ha, hb])

theorem c10r_ref (o : Notification) (ho : o.ntfnSc = none) : PasRefined wAagS (c10r_B o) := by
  have w := wvc_refined o ho
  have k1 : (wvcS o).kheap 1 = some (.tcb tLo) := by simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]
  have ne9 : NoEdgeObj (some (.tcb c10r_t9)) := by
    refine ⟨fun idx cap h => ?_, fun t h => ?_, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ _ h => (nomatch h), fun e h => ?_, fun r h => ?_⟩
    · simp only [capOf, tcbCnodeMap, Function.update_apply] at h
      split_ifs at h <;> simp_all [c10r_t9, tLo, tcbF, defaultTcb, ExtTcb.default]
    · cases h; simp [c10r_t9, tLo, tcbF, tcbStToAuth, defaultTcb, defaultArchTcb, ExtTcb.default]
    · simp [PteIn] at h
    · simp [PoolEnt] at h
  have r0 : PasRefined wAagS (updK (updK (wvcS o) 9 (.tcb c10r_t9)) 5 (.archObj (.vcpu wvcV))) := by
    have ch : ∀ x, (updK (updK (wvcS o) 9 (.tcb c10r_t9)) 5 (.archObj (.vcpu wvcV))).kheap x ≠ (wvcS o).kheap x →
        x = 5 ∧ (updK (updK (wvcS o) 9 (.tcb c10r_t9)) 5 (.archObj (.vcpu wvcV))).kheap x = some (.archObj (.vcpu wvcV)) ∨
        x = 9 ∧ (updK (updK (wvcS o) 9 (.tcb c10r_t9)) 5 (.archObj (.vcpu wvcV))).kheap x = some (.tcb c10r_t9) := fun x h => by
      by_cases h5 : x = 5
      · subst h5; exact Or.inl ⟨rfl, by simp [updK_kheap]⟩
      by_cases h9 : x = 9
      · subst h9; exact Or.inr ⟨rfl, by simp [updK_kheap, Function.update_apply]⟩
      exact absurd (by simp only [updK_kheap]; rw [Function.update_of_ne h5, Function.update_of_ne h9]) h
    refine PasRefined.of_noEdgeHeap w (fun x h => Or.inl ?_) (fun x t h hk => ?_) rfl rfl rfl
    · rcases ch x h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      exacts [wvcV_ne, ne9]
    · rcases ch x h with ⟨-, e⟩ | ⟨rfl, e⟩ <;> rw [e] at hk <;> cases hk
      rw [c10r_lo9, ← lo1]; exact w.domMap 1 tLo k1
  have r1 := PasRefined.of_grow (p := 1) (old := .tcb tLo) (new := .tcb c10r_t1L) r0
    (by simp [wvcS, sT, tmF, u0, updK_kheap, Function.update_apply])
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨5, rfl, c10r_ctl lo1 c10r_lo5⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have r2 := PasRefined.of_grow (p := 5) (old := .archObj (.vcpu wvcV)) (new := .archObj (.vcpu c10r_v5)) r1
    (by simp [updHeap, updK, Function.update_apply])
    ⟨Or.inr (Or.inr ⟨1, rfl, c10r_ctl c10r_lo5 lo1⟩), Or.inl rfl⟩
  have r3 := PasRefined.of_grow (p := 9) (old := .tcb c10r_t9) (new := .tcb c10r_t9L) r2
    (by simp [updHeap, updK, Function.update_apply])
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨6, rfl, c10r_ctl c10r_lo9 wvc_lo⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have r4 := PasRefined.of_grow (p := 6) (old := .archObj (.vcpu wvcV)) (new := .archObj (.vcpu c10r_v6)) r3
    (by simp [updHeap, updK, Function.update_apply]; exact wvc_k6 o)
    ⟨Or.inr (Or.inr ⟨9, rfl, c10r_ctl wvc_lo c10r_lo9⟩), Or.inl rfl⟩
  exact PasRefined.of_noEdgeHeap r4 (fun x hx => absurd rfl hx) (fun x t hx _ => absurd rfl hx) rfl rfl rfl

theorem c10r_swap (o : Notification) : c10r_B o = c10r_nr (tmF (updK c10r_base 3 (.notification o))) := by
  have hk : (c10r_B o).kheap = (c10r_nr (tmF (updK c10r_base 3 (.notification o)))).kheap := by
    funext p
    simp only [c10r_B, c10r_nr, c10r_S, c10r_base, wvcS, sT, tmF, u0, updK_kheap, Function.update_apply]
    split_ifs <;> simp_all
  exact congrArg (fun k => ({ c10r_nr (tmF (u0 maxTime)) with kheap := k } : State DetExt)) hk

theorem c10r_pair (o o' : Notification) (hne : o ≠ o') :
    ReadsEquiv wAagS (c10r_B o) (c10r_B o') ∧ AffectsEquiv wAagS ExL.lo (c10r_B o) (c10r_B o') ∧ c10r_B o ≠ c10r_B o' := by
  have R := ((ReadsEquiv.refl wAagS c10r_base).write_unobs (NonArch.notification o) (NonArch.notification o') not_read3).tmF
  have A := ((AffectsEquiv.refl wAagS ExL.lo c10r_base).write_unobs (NonArch.notification o) (NonArch.notification o')
      (fun h => not_read3 (by have := gD_reads (d := wAagS.objAbs 3) h.2; simp [wAagS] at this))).tmF
  have R' : ReadsEquiv wAagS (hA (tmF (updK c10r_base 3 (.notification o)))) (hA (tmF (updK c10r_base 3 (.notification o')))) :=
    { R with states := fun d hd => StatesEquivFor.hA (R.states d hd) rfl }
  have A' : AffectsEquiv wAagS ExL.lo (hA (tmF (updK c10r_base 3 (.notification o)))) (hA (tmF (updK c10r_base 3 (.notification o')))) :=
    fun hc => StatesEquivFor.hA (A hc) rfl
  have r := setCur_rr wAagS ExL.lo R' A' none (fun x e' _ => vag_refl _ _ _)
  refine ⟨by rw [c10r_swap o, c10r_swap o']; exact r.1, by rw [c10r_swap o, c10r_swap o']; exact r.2, fun h => hne ?_⟩
  have e := (c10r_k o).2.1.symm.trans ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (c10r_k o').2.1)
  cases e; rfl

/-- Existence of a `dissociateVcpuTcb vr t` run on a linked pair when there is no current VCPU. -/
theorem c10r_dis {s : State DetExt} {vr t : ObjRef} {x : Tcb} {g : Vcpu} (ne : vr ≠ t) (hx : s.kheap t = some (.tcb x))
    (hg : s.kheap vr = some (.archObj (.vcpu g))) (l1 : x.tcbArch.tcbVcpu = some vr) (l2 : g.vcpuTcb = some t)
    (hc : s.archState.armCurrentVcpu = none) (hp : PasRefined wAagS s) :
    ∃ y ∈ ((dissociateVcpuTcb vr t : SMonad DetExt Unit) s).1, ∃ x' : Tcb, PasRefined wAagS y.2 ∧ x'.tcbArch.tcbVcpu = none ∧
      y.2.kheap = Function.update (Function.update s.kheap vr (some (.archObj (.vcpu { g with vcpuTcb := none })))) t (some (.tcb x')) ∧
      y.2.curThread = s.curThread ∧ y.2.archState = s.archState := by
  let T : Tcb := { x with tcbArch := { x.tcbArch with tcbVcpu := none } }
  let V : Vcpu := { g with vcpuTcb := none }
  let s1 := updKScD s t (.tcb T)
  let s2 := updKScD s1 vr (.archObj (.vcpu V))
  have v1 : s1.kheap vr = some (.archObj (.vcpu g)) := by
    show Function.update s.kheap t (some (.tcb T)) vr = _
    rw [Function.update_of_ne ne]; exact hg
  have w1 : s2.kheap t = some (.tcb T) := by
    show Function.update (Function.update s.kheap t (some (.tcb T))) vr (some (.archObj (.vcpu V))) t = _
    rw [Function.update_of_ne ne.symm, Function.update_self]
  have p1 : PasRefined wAagS s1 := PasRefined.of_grow (old := .tcb x) hp hx
    ⟨rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have p2 : PasRefined wAagS s2 := PasRefined.of_grow (old := .archObj (.vcpu g)) p1 v1 ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  have hf : ∀ uc : UserContext, (do let sr ← getRegister .spsrEl1; setRegister .spsrEl1 (sanitiseRegister false .spsrEl1 sr) : UserMonad Unit) uc =
      ({((), (⟨uc.userFpuState, Function.update uc.userRegs .spsrEl1 (sanitiseRegister false .spsrEl1 (uc.userRegs .spsrEl1))⟩ : UserContext))}, False) := by
    intro uc
    show (getRegister _ >>= _) uc = _
    rw [nd_bind_one (rfl : getRegister .spsrEl1 uc = ({(_, uc)}, False))]
    rfl
  unfold dissociateVcpuTcb
  refine svt_step (a := some vr) (s1 := s) ?_ ?_
  · unfold archThreadGet
    exact ⟨(x, s), by rw [getTcb_oneAD hx]; rfl, by rw [← l1]; rfl⟩
  refine svt_step (a := g) (s1 := s) (by rw [getK_eq hg]; rfl) ?_
  refine svt_step (a := ()) (s1 := s) ⟨⟨rfl, l2⟩, rfl⟩ ?_
  refine svt_step (a := s.archState.armCurrentVcpu) (s1 := s) rfl ?_
  refine svt_step (a := ()) (s1 := s) ?_ ?_
  · have n : ¬ ∃ a, s.archState.armCurrentVcpu = some (vr, a) := fun ⟨_, h⟩ => by rw [hc] at h; cases h
    unfold NonDet.when; rw [if_neg n]; rfl
  refine svt_step (a := ()) (s1 := s1) ?_ ?_
  · unfold archThreadSet
    exact ⟨(x, s), by rw [getTcb_oneAD hx]; rfl, by
      show _ ∈ (setObject t (.tcb T) s).1
      rw [setObject_eqScD (o' := .tcb T) hx rfl]; rfl⟩
  refine svt_step (a := ()) (s1 := s2) ?_ ?_
  · unfold setVcpu
    show _ ∈ (setObject vr (.archObj (.vcpu V)) s1).1
    rw [setObject_eqScD (o' := .archObj (.vcpu V)) v1 rfl]; rfl
  let uc := archTcbContextGet T.tcbArch
  let u : UserContext := ⟨uc.userFpuState, Function.update uc.userRegs .spsrEl1 (sanitiseRegister false .spsrEl1 (uc.userRegs .spsrEl1))⟩
  let T2 : Tcb := { T with tcbArch := archTcbContextSet u T.tcbArch }
  rw [asUser_writeAD w1 (hf _)]
  have p3 : PasRefined wAagS (updK s2 t (.tcb T2)) := PasRefined.of_grow (old := .tcb T) p2 w1
    ⟨rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have hk : (updK s2 t (.tcb T2)).kheap = Function.update (Function.update s.kheap vr (some (.archObj (.vcpu V)))) t (some (.tcb T2)) := by
    funext p
    show Function.update (Function.update (Function.update s.kheap t (some (.tcb T))) vr (some (.archObj (.vcpu V)))) t (some (.tcb T2)) p = _
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | simp_all
  exact ⟨((), updK s2 t (.tcb T2)), Set.mem_singleton _, T2, p3, rfl, hk, rfl, rfl⟩

/-- Existence of the run of `setTCB 6 1`: both `dissociate`s, the new link, the switch. -/
theorem c10r_ex (o : Notification) (ho : o.ntfnSc = none) :
    ∃ x ∈ ((performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) (c10r_B o)).1, Pn o x.2 := by
  obtain ⟨k1, k3, k5, k6, k9⟩ := c10r_k o
  obtain ⟨d, hd, x1, p1, e1, h1, t1, a1⟩ := c10r_dis (vr := 5) (t := 1) (by decide) k1 k5 rfl rfl rfl (c10r_ref o ho)
  have at1 : ∀ p : ObjRef, p ≠ 5 → p ≠ 1 → d.2.kheap p = (c10r_B o).kheap p := fun p a b => by
    rw [h1, Function.update_of_ne b, Function.update_of_ne a]
  have d6 : d.2.kheap 6 = some (.archObj (.vcpu c10r_v6)) := (at1 6 (by decide) (by decide)).trans k6
  have d9 : d.2.kheap 9 = some (.tcb c10r_t9L) := (at1 9 (by decide) (by decide)).trans k9
  have dc : d.2.archState.armCurrentVcpu = none := by rw [a1]; rfl
  obtain ⟨e, he, x9, p2, -, h2, t2, a2⟩ := c10r_dis (vr := 6) (t := 9) (by decide) d9 d6 rfl rfl dc p1
  have at2 : ∀ p : ObjRef, p ≠ 6 → p ≠ 9 → e.2.kheap p = d.2.kheap p := fun p a b => by
    rw [h2, Function.update_of_ne b, Function.update_of_ne a]
  have f1 : e.2.kheap 1 = some (.tcb x1) := by
    rw [at2 1 (by decide) (by decide), h1, Function.update_self]
  have f3 : e.2.kheap 3 = some (.notification o) := by
    rw [at2 3 (by decide) (by decide), at1 3 (by decide) (by decide)]; exact k3
  have f6 : e.2.kheap 6 = some (.archObj (.vcpu { c10r_v6 with vcpuTcb := none })) := by
    rw [h2, Function.update_of_ne (by decide : (6 : ObjRef) ≠ 9), Function.update_self]
  let T : Tcb := { x1 with tcbArch := { x1.tcbArch with tcbVcpu := some 6 } }
  let s1 := updKScD e.2 1 (.tcb T)
  let s2 := updKScD s1 6 (.archObj (.vcpu vLk))
  have v6 : s1.kheap 6 = some (.archObj (.vcpu { c10r_v6 with vcpuTcb := none })) := by
    show Function.update e.2.kheap 1 (some (.tcb T)) 6 = _
    rw [Function.update_of_ne (by decide : (6 : ObjRef) ≠ 1)]; exact f6
  have q1 : PasRefined wAagS s1 := PasRefined.of_grow (old := .tcb x1) p2 f1
    ⟨rfl, Or.inl rfl, Or.inr (Or.inr ⟨6, rfl, c10r_ctl lo1 wvc_lo⟩), Or.inl rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h⟩
  have q2 : PasRefined wAagS s2 := PasRefined.of_grow (old := .archObj (.vcpu { c10r_v6 with vcpuTcb := none })) q1 v6
    ⟨Or.inr (Or.inr ⟨1, rfl, c10r_ctl wvc_lo lo1⟩), Or.inl rfl⟩
  have pn : Pn o s2 := by
    have w6 : s2.kheap 6 = some (.archObj (.vcpu vLk)) := by
      show Function.update s1.kheap 6 (some (.archObj (.vcpu vLk))) 6 = _
      rw [Function.update_self]
    refine ⟨q2, ?_, vLk, w6, rfl⟩
    show Function.update (Function.update e.2.kheap 1 (some (.tcb T))) 6 (some (.archObj (.vcpu vLk))) 3 = _
    rw [Function.update_of_ne (by decide : (3 : ObjRef) ≠ 6), Function.update_of_ne (by decide : (3 : ObjRef) ≠ 1)]; exact f3
  have ec : e.2.archState.armCurrentVcpu = none := by rw [a2]; exact dc
  obtain ⟨z, hz, q⟩ := ex_sw (v := some 6) (c := none) (s := s2) pn ec (Or.inr rfl) (Or.inl rfl)
  have a : ∃ u ∈ ((associateVcpuTcb 6 1 : SMonad DetExt Unit) (c10r_B o)).1, Pn o u.2 := by
    unfold associateVcpuTcb
    refine svt_step (a := some 5) (s1 := c10r_B o) ?_ ?_
    · unfold archThreadGet
      exact ⟨(c10r_t1L, c10r_B o), by rw [getTcb_oneAD k1]; rfl, rfl⟩
    dsimp only
    refine svt_step (a := d.1) (s1 := d.2) hd ?_
    refine svt_step (a := c10r_v6) (s1 := d.2) (by rw [getK_eq d6]; rfl) ?_
    rw [show c10r_v6.vcpuTcb = some 9 from rfl]
    dsimp only
    refine svt_step (a := e.1) (s1 := e.2) he ?_
    refine svt_step (a := ()) (s1 := s1) ?_ ?_
    · unfold archThreadSet
      exact ⟨(x1, e.2), by rw [getTcb_oneAD f1]; rfl, by
        show _ ∈ (setObject 1 (.tcb T) e.2).1
        rw [setObject_eqScD (o' := .tcb T) f1 rfl]; rfl⟩
    refine svt_step (a := ()) (s1 := s2) ?_ ?_
    · unfold setVcpu
      show _ ∈ (setObject 6 (.archObj (.vcpu vLk)) s1).1
      rw [setObject_eqScD (o' := .archObj (.vcpu vLk)) v6 rfl]; rfl
    refine svt_step (a := 1) (s1 := s2) ?_ ?_
    · show (1, s2) ∈ ({(s2.curThread, s2)} : Set (ObjRef × State DetExt))
      rw [show s2.curThread = 1 from t2.trans (t1.trans rfl)]; rfl
    unfold NonDet.when
    rw [if_pos rfl]
    exact ⟨z, hz, q⟩
  obtain ⟨u, hu, p⟩ := a
  unfold performVcpuInvocation
  exact svt_step (a := u.1) (s1 := u.2) hu ⟨([], u.2), rfl, p⟩

/-- Both old-link clauses of `v4b_Pre` are about real links, and both branches run. -/
theorem c10r_pre (o : Notification) : v4b_Pre wAagS svtSt 2 none 6 1 (c10r_B o) := by
  obtain ⟨k1, -, -, k6, -⟩ := c10r_k o
  refine ⟨⟨rfl, rfl, rfl, fun _ _ h => (nomatch h)⟩, fun x p hx hp => ?_, fun g q hg hq => ?_⟩
  · cases k1.symm.trans hx; cases hp; exact c10r_read c10r_lo5
  · cases k6.symm.trans hg; cases hq; exact c10r_read c10r_lo9

/-- `setTCB 6 1` with both objects already linked elsewhere. -/
theorem c10r_witness {o o' : Notification} (ho : o.ntfnSc = none) (ho' : o'.ntfnSc = none) (hne : o ≠ o') :
    GW c10r_B (performVcpuInvocation (.vcpuSetTCB 6 1) : SMonad DetExt (List Data)) o o' :=
  gw_pack hne (c10r_pair o o' hne) (c10r_ref o ho) (c10r_ref o' ho') (c10r_ex o ho) (c10r_ex o' ho')
    (performVcpuSetTcb_rr (st := svtSt) (n := 2) (c := none) wAagS ExL.lo 6 1 (by omega) wvc_read svt_read1 (fun _ _ h => (nomatch h)))
    (c10r_pre o) (c10r_pre o')

end

end Fl4ProofsA64.P4
