/-
x86_64 P4 S0 prep (on a pilot branch, not for merge): **the run that broke `Integrity` now satisfies it on every
outcome.** `At s` is `pilotStR` with only the guest thread (state `s`, registers within `vcpuCompleteRegs`), the VCPU
(unchanged or reported) and the scheduler action different. No premises.
-/
import Fl4Proofs.P4.PilotRefined
import Fl4Proofs.P4.AcTrans

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec

noncomputable section

def pTcb (s : ThreadState) (r : UserRegs) : Tcb :=
  { pilotTcb with tcbArch := setRegs pilotTcb.tcbArch r, tcbState := s }

def At (s : ThreadState) (σ : State Unit) : Prop :=
  ∃ (r : UserRegs) (u : VcpuState) (a : SchedulerAction),
    RegsKeep vcpuCompleteRegs pilotTcb.tcbArch.tcbContext.userRegs r ∧ (u = pilotVcpu ∨ u = pilotVcpu.reported) ∧
    σ = { pilotStR with
      kheap := Function.update (Function.update pilotStR.kheap 1 (some (.tcb (pTcb s r)))) 2 (some (.archObj (.vcpu u)))
      schedulerAction := a }

def Tr (s s' : ThreadState) {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, At s σ → ∀ x ∈ (m σ).1, At s' x.2

theorem Tr.bind {α β : Type} {s s1 s2 : ThreadState} {m : SMonad Unit α} {f : α → SMonad Unit β} (hm : Tr s s1 m)
    (hf : ∀ a, Tr s1 s2 (f a)) : Tr s s2 (m >>= f) := by
  intro σ h x hx
  obtain ⟨y, hy, hx⟩ := hx
  exact hf y.1 y.2 (hm σ h y hy) x hx

theorem At.tcb {s : ThreadState} {σ : State Unit} (h : At s σ) :
    ∃ r, RegsKeep vcpuCompleteRegs pilotTcb.tcbArch.tcbContext.userRegs r ∧ σ.kheap 1 = some (.tcb (pTcb s r)) := by
  obtain ⟨r, u, a, hr, -, rfl⟩ := h
  have h12 : (1 : ObjRef) ≠ 2 := by decide
  exact ⟨r, hr, by simp [h12]⟩

theorem At.vcpu {s : ThreadState} {σ : State Unit} (h : At s σ) :
    ∃ u, (u = pilotVcpu ∨ u = pilotVcpu.reported) ∧ σ.kheap 2 = some (.archObj (.vcpu u)) := by
  obtain ⟨r, u, a, -, hu, rfl⟩ := h
  exact ⟨u, hu, by simp⟩

theorem set_mem {σ : State Unit} {p : ObjRef} {o : KernelObject} {x : Unit × State Unit}
    (hx : x ∈ (setObject p o σ).1) : x.2 = { σ with kheap := Function.update σ.kheap p (some o) } := by
  unfold setObject getObject at hx
  obtain ⟨y, hy, z, hz, g, hg, hx⟩ := hx
  have ey : y.2 = σ := by
    unfold NonDet.getsThe at hy
    cases h : readObject p σ with
    | none => rw [h] at hy; exact absurd hy (Set.notMem_empty _)
    | some a => rw [h] at hy; rw [Set.mem_singleton_iff.1 hy]
  have ez : z.2 = σ := by rw [hz.2]; exact ey
  change g ∈ ({(z.2, z.2)} : Set _) at hg
  rw [Set.mem_singleton_iff.1 hg] at hx
  change x ∈ ({((), _)} : Set _) at hx
  rw [Set.mem_singleton_iff.1 hx, ← ez]

/-- Writing the thread with a new state and registers moves `At`. -/
theorem At.setTcb {s s' : ThreadState} {σ : State Unit} (h : At s σ) {r' : UserRegs}
    (hr : RegsKeep vcpuCompleteRegs pilotTcb.tcbArch.tcbContext.userRegs r') {x : Unit × State Unit}
    (hx : x ∈ (setObject 1 (.tcb (pTcb s' r')) σ).1) : At s' x.2 := by
  obtain ⟨r, u, a, -, hu, rfl⟩ := h
  have h12 : (1 : ObjRef) ≠ 2 := by decide
  refine ⟨r', u, a, hr, hu, ?_⟩
  rw [set_mem hx]
  simp only [Function.update_comm h12.symm, Function.update_idem]

theorem getTcb_mem {s : ThreadState} {σ : State Unit} {r : UserRegs} (h : σ.kheap 1 = some (.tcb (pTcb s r)))
    {x : Tcb × State Unit} (hx : x ∈ (NonDet.getsThe (getTcb 1) σ).1) : x = (pTcb s r, σ) := by
  unfold NonDet.getsThe at hx
  rw [getTcb_some h] at hx
  exact Set.mem_singleton_iff.1 hx

theorem tr_asUser {α : Type} {s : ThreadState} (f : UserMonad α)
    (hf : ∀ uc, ∀ y ∈ (f uc).1, y.2.userFpuState = uc.userFpuState ∧ RegsKeep vcpuCompleteRegs uc.userRegs y.2.userRegs) :
    Tr s s (asUser (Z := Unit) 1 f) := by
  intro σ h x hx
  obtain ⟨r, hr, hk⟩ := h.tcb
  unfold asUser at hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, hx⟩ := hx
  rw [getTcb_mem hk ha] at hb hd
  change b ∈ ({(_, σ)} : Set _) at hb
  rw [Set.mem_singleton_iff.1 hb] at hc
  obtain ⟨hc1, hc2⟩ := hc
  change d ∈ ({(_, c.2)} : Set _) at hd
  rw [Set.mem_singleton_iff.1 hd, hc2] at he
  obtain ⟨f1, f2⟩ := hf _ _ hc1
  change x ∈ ({(c.1.1, e.2)} : Set _) at hx
  rw [Set.mem_singleton_iff.1 hx]
  have et : ({ pTcb s r with tcbArch := archTcbContextSet c.1.2 (pTcb s r).tcbArch } : Tcb) = pTcb s c.1.2.userRegs := by
    have : c.1.2 = { (pTcb s r).tcbArch.tcbContext with userRegs := c.1.2.userRegs } := by
      change _ = ({ userFpuState := _, userRegs := _ } : UserContext)
      rw [← show c.1.2.userFpuState = (pTcb s r).tcbArch.tcbContext.userFpuState from f1]
    unfold archTcbContextSet
    rw [this]; rfl
  rw [et] at he
  exact h.setTcb (fun q hq => (f2 q hq).trans (hr q hq)) he

theorem tr_setRegister {s : ThreadState} {q : Register} (hq : q ∈ vcpuCompleteRegs) (v : Word) :
    Tr s s (asUser (Z := Unit) 1 (setRegister q v)) :=
  tr_asUser _ fun uc y hy => by
    change y ∈ ({((), _)} : Set _) at hy
    rw [Set.mem_singleton_iff.1 hy]
    exact ⟨rfl, fun p hp => Function.update_of_ne (fun e => hp (by rw [e]; exact hq)) _ _⟩

theorem tr_setMrs {s : ThreadState} (ms : List Message) : Tr s s (setMrs (Z := Unit) 1 none ms) := by
  intro σ h x hx
  obtain ⟨r, hr, hk⟩ := h.tcb
  unfold setMrs at hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, hx⟩ := hx
  rw [getTcb_mem hk ha] at hb hd
  change b ∈ ({(_, σ)} : Set _) at hb
  rw [Set.mem_singleton_iff.1 hb] at hc
  change c ∈ ({(_, σ)} : Set _) at hc
  rw [Set.mem_singleton_iff.1 hc] at hd
  change e ∈ ({(_, d.2)} : Set _) at he
  rw [Set.mem_singleton_iff.1 he] at hx
  change x ∈ ({(_, d.2)} : Set _) at hx
  rw [Set.mem_singleton_iff.1 hx]
  refine h.setTcb (fun q hq => ?_) hd
  refine (if_neg fun m => hq ?_).trans (hr q hq)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take m)))

theorem tr_setRunning : Tr .runningVM .running (setThreadState (Z := Unit) 1 .running) := by
  unfold setThreadState threadSet setThreadStateAct
  refine Tr.bind (s1 := .running) (fun σ h x hx => ?_) fun _ => ?_
  · obtain ⟨r, hr, hk⟩ := h.tcb
    obtain ⟨a, ha, hx⟩ := hx
    rw [getTcb_mem hk ha] at hx
    exact h.setTcb hr hx
  have ro : ∀ {β : Type} (g : State Unit → β), Tr .running .running (NonDet.gets g) := fun g σ h x hx => by
    change x ∈ ({(g σ, σ)} : Set _) at hx
    rw [Set.mem_singleton_iff.1 hx]; exact h
  refine (ro _).bind fun _ => (ro _).bind fun _ => (ro _).bind fun _ => fun σ h x hx => ?_
  unfold NonDet.when at hx
  split at hx
  · change x ∈ ({((), _)} : Set _) at hx
    rw [Set.mem_singleton_iff.1 hx]
    obtain ⟨r, u, a, hr, hu, rfl⟩ := h
    exact ⟨r, u, _, hr, hu, rfl⟩
  · change x ∈ ({((), σ)} : Set _) at hx
    rw [Set.mem_singleton_iff.1 hx]; exact h

theorem lookup_mem {s : ThreadState} {σ : State Unit} (h : At s σ) (b : Bool) {x : Option ObjRef × State Unit}
    (hx : x ∈ (lookupIpcBuffer (Z := Unit) b 1 σ).1) : x = (none, σ) := by
  obtain ⟨r, -, hk⟩ := h.tcb
  have hc : tcbCnodeMap (pTcb s r) (tcbCnodeIndex 2) = some .nullCap := by
    have e : ∀ i j : Nat, i < 6 → j < 6 → tcbCnodeIndex i = tcbCnodeIndex j → i = j := fun i j hi hj =>
      Fl4Proofs.P3.tcbCnodeIndex_inj (by simp [Fl4Proofs.P3.tcbSlots]; omega) (by simp [Fl4Proofs.P3.tcbSlots]; omega)
    unfold tcbCnodeMap
    rw [Function.update_of_ne (fun q => by have := e 2 5 (by omega) (by omega) q; omega),
      Function.update_of_ne (fun q => by have := e 2 4 (by omega) (by omega) q; omega),
      Function.update_of_ne (fun q => by have := e 2 3 (by omega) (by omega) q; omega), Function.update_self]
    rfl
  unfold lookupIpcBuffer threadGet at hx
  obtain ⟨a, ⟨a0, ha0, ha⟩, c, hc', d, hd, hx⟩ := hx
  rw [getTcb_mem hk ha0] at ha
  change a ∈ ({(_, σ)} : Set _) at ha
  rw [Set.mem_singleton_iff.1 ha] at hc'
  change c ∈ ({(_, σ)} : Set _) at hc'
  rw [Set.mem_singleton_iff.1 hc'] at hd
  unfold getCap getObject at hd
  obtain ⟨o, ho, hd⟩ := hd
  unfold NonDet.getsThe readObject at ho
  rw [hk] at ho
  change o ∈ ({(KernelObject.tcb (pTcb s r), σ)} : Set _) at ho
  rw [Set.mem_singleton_iff.1 ho] at hd
  dsimp only at hd
  obtain ⟨p, hp, hd⟩ := hd
  rw [show p = (tcbCnodeMap (pTcb s r), σ) from Set.mem_singleton_iff.1 hp] at hd
  change d ∈ (NonDet.assertOpt (tcbCnodeMap (pTcb s r) (tcbCnodeIndex 2)) σ).1 at hd
  rw [hc] at hd
  have ed : d = (Cap.nullCap, σ) := Set.mem_singleton_iff.1 hd
  rw [ed] at hx
  exact Set.mem_singleton_iff.1 hx

theorem tr_report (badge : Word) (σ : State Unit) (h : At .runningVM σ) (hb : tcbVcpuOf σ 1 = some 2)
    (hv : vcpuAt σ 2 = some pilotVcpu) : ∀ x ∈ (vmReportF (Z := Unit) 1 badge σ).1, At .running x.2 := by
  intro x hx
  unfold vmReportF getTcbVcpu at hx
  obtain ⟨a, ha, hx⟩ := hx
  change a ∈ ({(tcbVcpuOf σ 1, σ)} : Set _) at ha
  rw [Set.mem_singleton_iff.1 ha, hb] at hx
  simp only at hx
  obtain ⟨b, hb', hx⟩ := hx
  rw [getVcpu_mem hv hb'] at hx
  obtain ⟨p0, hp0, hx⟩ := hx
  change p0 ∈ ({(some pilotVcpu, σ)} : Set _) at hp0
  rw [Set.mem_singleton_iff.1 hp0] at hx
  obtain ⟨f, hf, hx⟩ := hx
  have kf : At .runningVM f.2 :=
    (show Tr .runningVM .runningVM (vmFullReply (Z := Unit) 1) from by
      unfold vmFullReply
      refine (tr_asUser _ fun uc y hy => ?_).bind (s1 := .runningVM) fun _ σ h x hx => ?_
      · change y ∈ ({(_, uc)} : Set _) at hy
        rw [Set.mem_singleton_iff.1 hy]; exact ⟨rfl, fun _ _ => rfl⟩
      · change x ∈ ({(_, σ)} : Set _) at hx
        rw [Set.mem_singleton_iff.1 hx]; exact h) σ h f hf
  obtain ⟨r, hr, hx⟩ := hx
  change r ∈ ({(vmenterReportF virtKind (some pilotVcpu) f.1 badge, f.2)} : Set _) at hr
  rw [Set.mem_singleton_iff.1 hr] at hx
  have hcp : (vmenterReportF virtKind (some pilotVcpu) f.1 badge).clearPending = true := by
    unfold vmenterReportF; simp [pilotVcpu]
  obtain ⟨g, hg, hx⟩ := hx
  rw [lookup_mem kf _ hg] at hx
  obtain ⟨m, hm, hx⟩ := hx
  have km := tr_setMrs _ _ kf m hm
  simp only [hcp] at hx
  have upd : Tr .runningVM .runningVM (vcpuUpdate (Z := Unit) 2 VcpuState.reported) := by
    intro σ h y hy
    obtain ⟨u, hu, hk⟩ := h.vcpu
    have hv : vcpuAt σ 2 = some u := by unfold vcpuAt; rw [hk]
    unfold vcpuUpdate setVcpu at hy
    obtain ⟨c, hc, hy⟩ := hy
    rw [getVcpu_mem hv hc] at hy
    obtain ⟨rr, u0, a, hr, -, rfl⟩ := h
    refine ⟨rr, u.reported, a, hr, Or.inr (by rcases hu with rfl | rfl <;> rfl), ?_⟩
    rw [set_mem hy]
    simp only [Function.update_idem]
  have ip : Tr .running .running (vmFaultIpNext (Z := Unit) 1) := by
    unfold vmFaultIpNext
    refine tr_asUser _ fun uc y hy => ?_
    obtain ⟨n, hn, hy⟩ := hy
    change n ∈ ({(_, uc)} : Set _) at hn
    rw [Set.mem_singleton_iff.1 hn] at hy
    change y ∈ ({((), _)} : Set _) at hy
    rw [Set.mem_singleton_iff.1 hy]
    exact ⟨rfl, fun p hp => Function.update_of_ne (fun e => hp (by rw [e]; simp [vcpuCompleteRegs])) _ _⟩
  exact (upd.bind fun _ => (tr_setRegister (by simp [vcpuCompleteRegs]) _).bind fun _ =>
    (tr_setRegister (by simp [vcpuCompleteRegs]) _).bind fun _ => tr_setRunning.bind fun _ => ip) _ km x hx

theorem At.integrity {σ : State Unit} (h : At .running σ) : Integrity aag1 pilotStR σ := by
  obtain ⟨r, u, a, hr, hu, rfl⟩ := h
  have h12 : (1 : ObjRef) ≠ 2 := by decide
  have k1 : pilotStR.kheap 1 = some (.tcb pilotTcb) := by simp [pilotStR, pilotSt]
  have k2 : pilotStR.kheap 2 = some (.archObj (.vcpu pilotVcpu)) := by simp [pilotStR, pilotSt, h12.symm]
  have R := Integrity.refl aag1 pilotStR
  refine { R with obj := fun p => ?_, asids := fun x s => ?_, hyp := fun x _ v hv => ?_, fpu := fun x _ => ?_,
                  mem := fun _ => .orefl rfl }
  · by_cases p2 : p = 2
    · subst p2
      simp only [Function.update_self, k2]
      exact .single (.vcpu _ _)
    by_cases p1 : p = 1
    · subst p1
      simp only [Function.update_of_ne p2, Function.update_self, k1]
      exact .single (.tcbVcpuComplete pilotTcb r rfl trivial hr)
    simp only [Function.update_of_ne p2, Function.update_of_ne p1]
    exact IntegrityObj.refl _ _
  · refine ⟨fun h => absurd rfl h, fun _ pool hy => ?_⟩
    rcases pilotStR_heap hy with ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  · by_cases x2 : x = 2
    · subst x2
      obtain rfl : pilotVcpu = v := by unfold vcpuAt at hv; rw [k2] at hv; exact Option.some.inj hv
      rcases hu with rfl | rfl
      · exact Or.inl (by simp [vcpuAt])
      · exact Or.inr ⟨trivial, rfl, by simp [vcpuAt]⟩
    by_cases x1 : x = 1
    · subst x1; unfold vcpuAt at hv; rw [k1] at hv; cases hv
    refine Or.inl (Eq.trans ?_ hv)
    simp only [vcpuAt, Function.update_of_ne x2, Function.update_of_ne x1]
  · by_cases x2 : x = 2
    · subst x2
      have e : tcbOf pilotStR 2 = none := by unfold tcbOf; rw [k2]
      simp [tcbOf]
      exact e
    by_cases x1 : x = 1
    · subst x1
      have e : tcbOf pilotStR 1 = some pilotTcb := by unfold tcbOf; rw [k1]
      simp [tcbOf, Function.update_of_ne x2, pTcb, setRegs]
      exact ⟨pilotTcb, e, rfl⟩
    simp only [tcbOf, Function.update_of_ne x2, Function.update_of_ne x1]

/-- **The fix covers the violating run**: from the refined state `pilotStR`, `vmCheckF 1` has an outcome and every
outcome is `Integrity`-related to it. -/
theorem pilot_fixed : PasRefined aag1 pilotStR ∧ (∃ y, y ∈ (vmCheckF (Z := Unit) 1 pilotStR).1) ∧
    ∀ y ∈ (vmCheckF (Z := Unit) 1 pilotStR).1, Integrity aag1 pilotStR y.2 := by
  refine ⟨pilotStR_refined, pilotStR_run.1, fun y hy => At.integrity ?_⟩
  have h12 : (1 : ObjRef) ≠ 2 := by decide
  have k1 : pilotStR.kheap 1 = some (.tcb pilotTcb) := by simp [pilotStR, pilotSt]
  have k2 : pilotStR.kheap 2 = some (.archObj (.vcpu pilotVcpu)) := by simp [pilotStR, pilotSt, h12.symm]
  have hv : vcpuAt pilotStR 2 = some pilotVcpu := by unfold vcpuAt; rw [k2]
  have at0 : At .runningVM pilotStR := by
    refine ⟨pilotTcb.tcbArch.tcbContext.userRegs, pilotVcpu, pilotStR.schedulerAction, fun _ _ => rfl, Or.inl rfl, ?_⟩
    have e1 : Function.update pilotStR.kheap 1 (some (.tcb (pTcb .runningVM pilotTcb.tcbArch.tcbContext.userRegs))) =
        pilotStR.kheap := Function.update_eq_self_iff.2 k1.symm
    have e2 : Function.update pilotStR.kheap 2 (some (.archObj (.vcpu pilotVcpu))) = pilotStR.kheap :=
      Function.update_eq_self_iff.2 k2.symm
    rw [e1, e2]
  unfold vmCheckF getThreadState threadGet at hy
  obtain ⟨a, ⟨c, hc, ha⟩, hy⟩ := hy
  have ec : c = (pilotTcb, pilotStR) := by
    unfold NonDet.getsThe at hc
    rw [getTcb_some k1] at hc
    exact Set.mem_singleton_iff.1 hc
  rw [ec] at ha
  change a ∈ ({(ThreadState.runningVM, pilotStR)} : Set _) at ha
  rw [Set.mem_singleton_iff.1 ha] at hy
  simp only [NonDet.when, if_true] at hy
  obtain ⟨b, hb', hy⟩ := hy
  change b ∈ ({(tcbVcpuOf pilotStR 1, pilotStR)} : Set _) at hb'
  rw [Set.mem_singleton_iff.1 hb', pilotStR_run.2] at hy
  simp only at hy
  obtain ⟨d, hd, hy⟩ := hy
  rw [getVcpu_mem hv hd] at hy
  obtain ⟨p0, hp0, hy⟩ := hy
  change p0 ∈ ({(pilotVcpu.exit.pending, pilotStR)} : Set _) at hp0
  rw [Set.mem_singleton_iff.1 hp0] at hy
  simp only [show pilotVcpu.exit.pending = true from rfl, ite_true] at hy
  exact tr_report 0 pilotStR at0 pilotStR_run.2 hv y hy

end

end Fl4Proofs.P4
