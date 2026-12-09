/-
P4 (DESIGN.md §9), confidentiality **concrete inhabitation of the `RdCtx` instance and the `perf_tcb_caps` arm.**

Policy `wAag gD ExL.lo`. The two-run pair `emb (qS nIdle)` / `emb (qS nAct)` differs at the hidden `hi` notification `0`; the subject's TCB `1` is
default (no capabilities), `curSc = 1` is readable, so the narrow loop invariant `RdK` holds and the states are `PasRefined`.
Exercised: `threadControlCaps 1 slot none none none none none` (every optional install absent, so the run is `returnOk []`). Not exercised:
the `some` arms (they need a non-null source cap, outside `RdK`'s declared limit).
No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfWitRdCtx
import Fl4ProofsA64.P4.ConfWitEmb
import Fl4ProofsA64.P4.ConfWitFam
import Fl4ProofsA64.P4.ConfWitRefined
import Fl4ProofsA64.P4.ConfInvTcbCapsTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

theorem gD_canRead {x : ObjRef} (hx : x ≠ 0) : (wAag gD ExL.lo).canRead x := by
  show SubjectReads gD ExL.lo ((wAag gD ExL.lo).objAbs x)
  have e : (wAag gD ExL.lo).objAbs x = ExL.lo := if_neg hx
  rw [e]; exact .lrefl

theorem gD_hidden : ¬ (wAag gD ExL.lo).canRead (0 : ObjRef) := fun h => by
  have all : ∀ d, SubjectReads gD ExL.lo d → d = ExL.lo := fun d hd => by
    induction hd <;> simp_all [gD]
  have := all _ h
  simp [wAag] at this

/-- The base state: the subject's default TCB `1`, no CDT, `curSc = 1`. -/
def qB : State Unit :=
  { exS with kheap := fun x => if x = 1 then some (.tcb { defaultTcb 0 with tcbState := .inactive }) else none,
             cdt := fun _ => none, interruptIrqNode := fun _ => 100, curSc := 1 }

/-- The pair's member: `qB` plus the hidden notification `0`. -/
def qS (o : Notification) : State Unit := updK qB 0 (.notification o)

theorem qB_simple : SimpleSt qB where
  cdt := fun _ => rfl
  irq := fun _ => rfl
  asid := fun _ => rfl
  shape := fun p ko h => by
    by_cases e : p = 1
    · subst e; simp [qB] at h; subst h; exact Or.inr ⟨.inactive, rfl, Or.inr (Or.inl rfl)⟩
    · simp [qB] at h; exact absurd h.1 e

theorem qS_simple {o : Notification} (h : o = nIdle ∨ o = nAct) : SimpleSt (qS o) :=
  qB_simple.upd 0 (by rcases h with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩)

theorem qS_refined {o : Notification} (h : o = nIdle ∨ o = nAct) : PasRefined (wAag gD ExL.lo) (qS o) :=
  pasRefined_simple_gen _ (qS_simple h) (gD_wfNI.wfAll ExL.lo (Or.inl ⟨1, by simp [wAag]⟩)) (fun i => by simp [wAag])
    (fun p t hk => by
      by_cases e : p = 0
      · subst e; simp [qS, qB, updK] at hk
      · show (wAag gD ExL.lo).objAbs p ∈ ({ExL.lo} : Set ExL)
        rw [show (wAag gD ExL.lo).objAbs p = ExL.lo from if_neg e]; rfl)
    (fun p hk => by
      by_cases e : p = 0
      · subst e; simp [qS, qB, updK] at hk
      · by_cases e1 : p = 1
        · subst e1; simp [qS, qB, updK, e] at hk
        · simp only [qS, qB, updK, Function.update_apply] at hk
          split_ifs at hk <;> first | (exfalso; contradiction) | cases hk | simp_all)

theorem qS_rdK {o : Notification} (h : o = nIdle ∨ o = nAct) : RdK (wAag gD ExL.lo) (qS o) :=
  ⟨fun q c hq => Or.inl ((qS_simple h).caps hq), gD_canRead (by simp [qS, qB, updK])⟩

theorem qS_pair : ReadsEquiv (wAag gD ExL.lo) (qS nIdle) (qS nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (qS nIdle) (qS nAct) ∧ qS nIdle ≠ qS nAct := by
  refine ⟨(ReadsEquiv.refl _ qB).write_unobs (NonArch.notification _) (NonArch.notification _) gD_hidden,
    (show AffectsEquiv (wAag gD ExL.lo) ExL.lo qB qB from fun _ => StatesEquivForLabels.refl _ _ _).write_unobs
      (NonArch.notification _) (NonArch.notification _) fun h => gD_hidden h.2, fun h => ?_⟩
  have := congrArg (fun σ : State Unit => σ.kheap 0) h
  simp [qS, qB, updK, nIdle, nAct] at this

/-! ### `perf_tcb_caps`, every optional install absent -/

theorem rb_mem {ε α β : Type} {σ : State DetExt} {a : α} {g : α → NonDetE (State DetExt) ε β} {y : Except ε β × State DetExt}
    (h : y ∈ ((g a) σ).1) : y ∈ ((NonDetE.returnOk a >>= g : NonDetE (State DetExt) ε β) σ).1 :=
  ⟨(Except.ok a, σ), rfl, h⟩

/-- `threadControlCaps` with no installs is `returnOk []`: the state is unchanged. -/
theorem caps_none_run (block call canDonate : Bool) (slot : CslotPtr) (s : State DetExt) :
    (Except.ok ([] : List Data), s) ∈ ((performInvocation block call canDonate
      (.invokeTCB (.threadControlCaps 1 slot none none none none none)) : PMonad DetExt (List Data)) s).1 := by
  show (Except.ok ([] : List Data), s) ∈ ((invokeTcb (.threadControlCaps 1 slot none none none none none) : PMonad DetExt (List Data)) s).1
  exact rb_mem (rb_mem (rb_mem (rb_mem (rb_mem rfl))))

theorem capsPre_none (K : State DetExt → Prop) (target : ObjRef) (slot : CslotPtr) (s : State DetExt) :
    CapsPre (wAag gD ExL.lo) K target slot none none none none none s := by
  simp [CapsPre, CapsThen, CapsInstOk, CapsFrameOk]

/-- **`perf_tcb_caps` on a real two-run pair** (`threadControlCaps 1 slot none none none none none`): the pair is distinct, `ReadsEquiv`,
`PasRefined`, in `RdK`; both runs have the outcome `ok []` and the outcomes are distinct, `ReadsEquiv`, `PasRefined`. -/
theorem perf_tcb_caps_wit (block call canDonate : Bool) (slot : CslotPtr) (hslot : (wAag gD ExL.lo).canRead slot.1) :
    ∃ s t : State DetExt, s ≠ t ∧ ReadsEquiv (wAag gD ExL.lo) s t ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo s t ∧
      PasRefined (wAag gD ExL.lo) s ∧ PasRefined (wAag gD ExL.lo) t ∧ RdK (wAag gD ExL.lo) (trunc s) ∧ RdK (wAag gD ExL.lo) (trunc t) ∧
      ∃ x ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlCaps 1 slot none none none none none)) : PMonad DetExt (List Data)) s).1,
      ∃ y ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlCaps 1 slot none none none none none)) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧
        PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, hne⟩ := qS_pair
  have ps := pasRefined_emb.2 (qS_refined (Or.inl rfl) : PasRefined (wAag gD ExL.lo) (qS nIdle))
  have pt := pasRefined_emb.2 (qS_refined (Or.inr rfl) : PasRefined (wAag gD ExL.lo) (qS nAct))
  have key := perf_tcb_caps (wAag gD ExL.lo) ExL.lo (rdCtx_rdK ExL.lo) block call canDonate (target := 1) (slot := slot)
    (hown := by simp [wAag]) (hr := gD_canRead (by decide)) (hslot := hslot) (fh := none) (th := none) (cr := none) (vr := none) (buffer := none) (h3 := fun _ _ h => nomatch h) (h4 := fun _ _ h => nomatch h)
    (h0 := fun _ _ h => nomatch h) (h1 := fun _ _ h => nomatch h) (hb := fun _ _ h => nomatch h) (emb (qS nIdle)) (emb (qS nAct)) hR.emb hA.emb
    (capsPre_none _ _ _ _) (capsPre_none _ _ _ _) _ (caps_none_run block call canDonate slot _) _ (caps_none_run block call canDonate slot _)
  exact ⟨emb (qS nIdle), emb (qS nAct), fun h => hne (emb_injective h), hR.emb, hA.emb, ps, pt,
    by rw [trunc_emb]; exact qS_rdK (Or.inl rfl), by rw [trunc_emb]; exact qS_rdK (Or.inr rfl),
    _, caps_none_run block call canDonate slot _, _, caps_none_run block call canDonate slot _,
    key.1, key.2.1, key.2.2, ps, pt, fun h => hne (emb_injective h)⟩


theorem lb_mem {β : Type} {σ : State DetExt} {g : Unit → NonDetE (State DetExt) Unit β} {y : Except Unit β × State DetExt}
    (h : y ∈ ((g ()) σ).1) : y ∈ ((NonDetE.liftE (NonDet.pure ()) >>= g : NonDetE (State DetExt) Unit β) σ).1 :=
  ⟨(Except.ok (), σ), ⟨((), σ), rfl, rfl⟩, h⟩

/-! ### `perf_tcb_sched_none`, nothing to install, set or bind -/

theorem sched_none_run (block call canDonate : Bool) (slot : CslotPtr) (s : State DetExt) :
    ∃ r, (Except.ok r, s) ∈ ((performInvocation block call canDonate
      (.invokeTCB (.threadControlSched 1 slot none none none none)) : PMonad DetExt (List Data)) s).1 := by
  show ∃ r, (Except.ok r, s) ∈ ((invokeTcb (.threadControlSched 1 slot none none none none) : PMonad DetExt (List Data)) s).1
  exact ⟨_, rb_mem (lb_mem (lb_mem (lb_mem rfl)))⟩

theorem schedPre_qS {o : Notification} : SchedPre (wAag gD ExL.lo) 1 none none (emb (qS o)) := by
  have : ∃ x, (emb (qS o)).kheap 1 = some (.tcb x) := by simp [emb, qS, qB, updK]
  obtain ⟨x, hx⟩ := this
  exact ⟨⟨x, hx, fun h => absurd rfl h⟩, trivial⟩

/-- **`perf_tcb_sched_none` on the same pair** (`fh = mcp = prio = sc = none`): both runs succeed, outcomes distinct, `ReadsEquiv`, `PasRefined`. -/
theorem perf_tcb_sched_wit (block call canDonate : Bool) (slot : CslotPtr) :
    ∃ s t : State DetExt, s ≠ t ∧ ReadsEquiv (wAag gD ExL.lo) s t ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo s t ∧
      PasRefined (wAag gD ExL.lo) s ∧ PasRefined (wAag gD ExL.lo) t ∧
      ∃ x ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlSched 1 slot none none none none)) : PMonad DetExt (List Data)) s).1,
      ∃ y ∈ ((performInvocation block call canDonate (.invokeTCB (.threadControlSched 1 slot none none none none)) : PMonad DetExt (List Data)) t).1,
        x.1 = y.1 ∧ ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧
        PasRefined (wAag gD ExL.lo) x.2 ∧ PasRefined (wAag gD ExL.lo) y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, hne⟩ := qS_pair
  obtain ⟨r1, m1⟩ := sched_none_run block call canDonate slot (emb (qS nIdle))
  obtain ⟨r2, m2⟩ := sched_none_run block call canDonate slot (emb (qS nAct))
  have key := perf_tcb_sched_none (wAag gD ExL.lo) ExL.lo block call canDonate (target := 1) (slot := slot) (mcp := none) (prio := none) (sc := none)
    (by simp [wAag]) (gD_canRead (by decide)) (emb (qS nIdle)) (emb (qS nAct)) hR.emb hA.emb schedPre_qS schedPre_qS _ m1 _ m2
  have ps := pasRefined_emb.2 (qS_refined (Or.inl rfl) : PasRefined (wAag gD ExL.lo) (qS nIdle))
  have pt := pasRefined_emb.2 (qS_refined (Or.inr rfl) : PasRefined (wAag gD ExL.lo) (qS nAct))
  exact ⟨emb (qS nIdle), emb (qS nAct), fun h => hne (emb_injective h), hR.emb, hA.emb, ps, pt, _, m1, _, m2, key.1, key.2.1, key.2.2, ps, pt, fun h => hne (emb_injective h)⟩

end

end Fl4ProofsA64.P4
