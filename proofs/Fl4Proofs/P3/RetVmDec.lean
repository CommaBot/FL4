/-
P3 (line mmuAD, gen 42b31): **the decoded retype at `VmEptState`** — the Architect's ruling (2026-11-28 22:58Z)
item 2, the no-reset half: from `VmEptState` at the decode, the decoded arguments (`RetCtx`, no reset: the source
cap has a child), FL4's restart (`set_thread_state(curW, Restart)`) and `untyped::retype` of any of the 19 types, RAM
or device source, against the spec's restart and `fl4InvokeUntypedV`, with `VmEptState` after. This is the
continuation P3/VirtUtDecV's `untyped_decode_refines_withV` asks (`hQ`), with `VmEptState` in place of the CSpace
relations.

* **`RetCtx.restart`**, **`BufObjHyp.restart`**, **`ArchFitHyp.restart`**, **`DevApart.restart`**,
  **`DevFreeT.restart`**: the body's entry facts across the restart (it changes only the current TCB's state, the
  CNode slots are kept: `restart_dstate`'s `SlotsSame`, the kernel-state base and the idle words kept).
* **`VmEptState.retypeR`**: the composition: P3/EptSetRoot's `VmEptState.restart`, the facts above, then
  P3/RetVmAll's `VmEptState.retype` at the restart's state. The VCPU type's backend (`virtKind` an x86 one) comes
  from FL4's gate: `h14` gives `virtualization() = v ≠ 0` (what `untyped_decode_refines_withV`'s `hGate` gives for
  types 14..18) and `ZvVirtAgree` [P] (existing), through `ZvVirtAgree.x86`.

Gen 42b37: `RetCtx.restart` moved to P3/UtDevReset (its users there); **`VmEptState.restartK`** (the restart and
its facts, factored out of `retypeR`); **`VmEptState.retypeRG`** (`retypeR`'s proof for any `RetCtx` reset flag,
`fiv = fi` given; `retypeR` its corollary, statement unchanged). The retype with a reset: P3/RetVmRst.

Named premises: `ZvVirtAgree arI` [P] (existing, P3/JAtZV3Vmcs), `RegionUnrefAt` [J] (existing, ScJoint) and those
of `VmEptState.retype`. No new premise. No `sorry`; only the three standard axioms.
-/
import Fl4Proofs.P3.RetVmAll
import Fl4Proofs.P3.EptSetRoot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st]

open Classical Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **`BufObjHyp` across a TCB's state change** (`o` keeps its TCB, every other object kept). -/
theorem BufObjHyp.restart {B : Set (U64 × Fl4Spec.Word)} {σ σ1 : Fl4Spec.State Unit} (h : BufObjHyp B σ) {o : U64}
    {x : Fl4Spec.Tcb} (hk : σ.kheap o.bv = some (.tcb x)) (hk1 : ∀ q, q ≠ o.bv → σ1.kheap q = σ.kheap q)
    {y : Fl4Spec.Tcb} (hc1 : σ1.kheap o.bv = some (.tcb y)) : BufObjHyp B σ1 := fun wp hw => by
  obtain ⟨q, ko, hq, h1, h2⟩ := h wp hw
  by_cases hqo : q = o.bv
  · subst hqo; rw [hk] at hq; cases hq
    exact ⟨_, _, hc1, h1, by simpa [Fl4Spec.objBits] using h2⟩
  · exact ⟨q, ko, by rw [hk1 q hqo]; exact hq, h1, h2⟩

/-- **`ArchFitHyp` across a TCB's state change**. -/
theorem ArchFitHyp.restart {H : P1.Heap} {σ σ1 : Fl4Spec.State Unit} (h : ArchFitHyp H σ) {o : U64}
    (hk1 : ∀ q, q ≠ o.bv → σ1.kheap q = σ.kheap q) {y : Fl4Spec.Tcb} (hc1 : σ1.kheap o.bv = some (.tcb y)) :
    ArchFitHyp H σ1 := fun q ao n hq hH => h q ao n (by
  by_cases hqo : q = o.bv
  · subst hqo; rw [hc1] at hq; cases hq
  · rwa [hk1 q hqo] at hq) hH

/-- **`DevApart` across a step keeping the MDB members' caps, the kernel-state base and the idle words**. -/
theorem DevApart.restart {th : TypedHeap} {H : P1.Heap} {G : MdbGhost} {Cs : Set U64} {s s1 : S}
    (h : DevApart (L := L) th H G Cs s)
    (hcvK : ∀ x ∈ G.chains.flatten, capV (L.mem s1) x = capV (L.mem s) x) (hks : L.ksb s1 = L.ksb s)
    (hidK : IdleKeep (L := L) s s1) : DevApart (L := L) th H G Cs s1 := by
  intro x hx p0 sb0 fi0 hc
  rw [hcvK x hx] at hc
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h x hx p0 sb0 fi0 hc
  have hnb : ∀ c, L.nodeBase s1 c = L.nodeBase s c := fun c => by simp only [P1.LawfulStore.nodeBase, hks]
  refine ⟨a1, by rw [hks]; exact a2, fun c hc => by rw [hnb]; exact a3 c hc, by rw [hks]; exact a4,
    fun q hq => a5 q ?_, a6, a7, a8⟩
  unfold IdleAt at hq ⊢; rw [hidK.1, hidK.2] at hq; exact hq

/-- **`DevFreeT` across a TCB's state change keeping the MDB members' caps**. -/
theorem DevFreeT.restart {m m1 : U64 → U64} {G : MdbGhost} {σ σ1 : Fl4Spec.State Unit} (h : DevFreeT m G σ)
    (hcvK : ∀ x ∈ G.chains.flatten, capV m1 x = capV m x) {o : U64} {x : Fl4Spec.Tcb}
    (hk : σ.kheap o.bv = some (.tcb x)) (hk1 : ∀ q, q ≠ o.bv → σ1.kheap q = σ.kheap q) {y : Fl4Spec.Tcb}
    (hc1 : σ1.kheap o.bv = some (.tcb y)) : DevFreeT m1 G σ1 :=
  SpecFreeP.frame h (fun x hx p0 sb0 fi0 d hc => ⟨x, hx, fi0, by rw [← hcvK x hx]; exact hc, le_rfl⟩)
    (fun q ko hq => by
      by_cases hqo : q = o.bv
      · subst hqo; rw [hc1] at hq; cases hq; exact ⟨_, hk, rfl⟩
      · exact ⟨ko, by rw [← hk1 q hqo]; exact hq, rfl⟩)

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **The caller's restart at `VmEptState`, with its facts** (mmuAD gen 42b37, factored out of `VmEptState.retypeR`):
P3/EptSetRoot's `VmEptState.restart`, the current TCB `x`, the spec's state the TCB's state change, the slots and the
kernel-state base kept (`restart_dstate`), `Entered` after. -/
theorem VmEptState.restartK {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ) :
    ∃ (s1 : S) (σ1 : Fl4Spec.State Unit) (Lst1 : U64 → List U64) (x : Fl4Spec.Tcb),
      σ.curThread = (L.curW s).bv ∧ σ.kheap (L.curW s).bv = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 ∧
      Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst1 D s1 ar σ1 ∧
      σ1 = Notif.stsAct (Notif.updK σ (L.curW s).bv (.tcb { x with tcbState := .restart })) (L.curW s).bv ∧
      SlotsSame Z.th (L.mem s) (L.mem s1) ∧ L.ksb s1 = L.ksb s ∧ Entered σ1 := by
  have hc2 : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  have B := J.1.1
  have hP := B.xtop.rel.1
  -- the restart (`VmEptState.restart`), its spec state, the slots kept (`restart_dstate`)
  obtain ⟨hcur, x, hk, -⟩ := B.curRunnable hni hc2
  obtain ⟨s1, σ1, Lst1, hs1, hst1, J1⟩ := J.restart hni
  have he1 : σ1 = Notif.stsAct (Notif.updK σ (L.curW s).bv (.tcb { x with tcbState := .restart })) (L.curW s).bv := by
    have hst := hst1
    rw [hcur, Notif.setThreadState_eq .restart hk] at hst
    have := congrArg (fun q => ((), σ1) ∈ q.1) hst
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and] at this
    exact of_eq_true this
  have hDS : DState (L := L) Z.th s σ Z.G := ⟨B.xtop.rel.2.1, B.del, B.xtop.rel.2.2.1⟩
  obtain ⟨s1', -, -, hs1', -, hSS1, -, -, hks1, -⟩ :=
    restart_dstate Z.th hP s σ Z.G hDS (L.curW s) hc2 hcur (B.xtop.curTcb hcur).1 B.kern.act
  rw [hs1] at hs1'; cases eq_of_ok_eq hs1'
  have hσ1k : ∀ o, o ≠ (L.curW s).bv → σ1.kheap o = σ.kheap o := fun o ho => by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; exact Function.update_of_ne ho _ _
  have hσ1c : σ1.kheap (L.curW s).bv = some (.tcb { x with tcbState := .restart }) := by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; simp
  have hσ1cdt : σ1.cdt = σ.cdt := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hid1 : σ1.idleThread = σ.idleThread := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hni1 : Entered σ1 := by
    refine ⟨?_, by rw [he1]; exact B.restart_keeps_resume hni hk hcur⟩
    rw [hid1, he1]; unfold Notif.stsAct; split_ifs <;> exact hni.1
  exact ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst1, J1, he1, hSS1, hks1, hni1⟩

set_option maxHeartbeats 4000000 in
/-- **The decoded retype without FL4's reset at `VmEptState`, any `RetCtx` reset flag** (mmuAD gen 42b37:
`VmEptState.retypeR`'s proof with `fiv = fi` given; the reset of an unused cap reduces to it, `retype_reset_unused`). -/
theorem VmEptState.retypeRG {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z]
    (hni : Entered σ) {ct : U64} (hct : sched.cur_thread st s = ok ct) {pp : U64} {rs : Nat} {idx : List Bool}
    (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {p sb fi : U64} {dev : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi dev))
    {nt us dest off win : U64} {t : Fl4Spec.ApiObjectType} {r : Nat} {reset : Bool} {fiv : U64} (hc0 : Z.c = 0#u64)
    (hctx : RetCtx (L := L) Z.th s σ (pp.bv, idx) sb fi dev nt us dest off win t r reset fiv) (hfiv : fiv = fi)
    (hBO : BufObjHyp Z.B σ) (hAF : ArchFitHyp H σ) (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hUZ : dev = false → UtZero (L.mem s) Z.G σ) (hUN : dev = false → UtNodesJ (L.mem s) Z.G (L.ksb s))
    (hDA : dev = true → DevApart (L := L) Z.th H Z.G Cs s) (hDF : dev = true → DevFreeT (L.mem s) Z.G σ)
    (h14 : nt.val = 14 → P0.ArchTotal arI ∧ VirtSanEq.CapAgree arI ar ∧ VirtInitWalk.VirtCodeAgree arI ar ∧
      ZvVirtAgree arI ∧ ∃ v, arI.virtualization ar = ok v ∧ v ≠ 0#u64) :
    (do
      let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
      untyped.retype st arI s2 ar (cslotAddr (pp.bv, idx)) false
        ⟨Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)⟩ nt us dest off win dev) ⦃ res =>
      ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ σ', (Fl4Spec.fl4InvokeUntypedV (Z := Unit) (.retype (pp.bv, idx) false p.bv
          (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) t us.val (windowSlots dest r off.val win.val)
          dev)).run σ1 = ({(.ok (), σ')}, False) ∧
        res.1 = .Ok () ∧ ∃ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI
            (if nt.val = 14 then VirtRetypeLoop.VsI V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
              (windowSlots dest r off.val win.val).length else V)
            (RetTabs nt.val us.val (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
              (windowSlots dest r off.val win.val).length ∪ X)
            (RetLvl nt.val us.val (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
              (windowSlots dest r off.val win.val).length XL) AR Z' H' Cs' Ac' Lst' D' res.2.1 res.2.2 σ' ⦄ := by
  have hc2 : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  have hctE : ct = L.curW s := by rw [hct] at hc2; exact eq_of_ok_eq hc2
  subst hctE
  have B := J.1.1
  obtain ⟨hP, ⟨-, -, hM, -, -⟩, -⟩ := B.xtop.rel
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hxG : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hAs.isSlot, _, hcap, by simp⟩
  -- the restart (`VmEptState.restartK`)
  obtain ⟨s1, σ1, Lst1, x, hcur, hk, hs1, hst1, J1, he1, hSS1, hks1, hni1⟩ := J.restartK hni
  have hσ1k : ∀ o, o ≠ (L.curW s).bv → σ1.kheap o = σ.kheap o := fun o ho => by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; exact Function.update_of_ne ho _ _
  have hσ1c : σ1.kheap (L.curW s).bv = some (.tcb { x with tcbState := .restart }) := by
    rw [he1, Notif.stsAct_kheap, Notif.updK_kheap]; simp
  have hσ1cdt : σ1.cdt = σ.cdt := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hid1 : σ1.idleThread = σ.idleThread := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
  have hcap1 : capAt (L.mem s1) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi dev) :=
    (hSS1.capAt hAs.isSlot).trans hcap
  have hctx1 := hctx.restart hSS1 hσ1cdt
  have hBO1 := hBO.restart hk hσ1k hσ1c
  have hAF1 := hAF.restart hσ1k hσ1c
  have h14' : nt.val = 14 → P0.ArchTotal arI ∧ VirtSanEq.CapAgree arI ar ∧ VirtInitWalk.VirtCodeAgree arI ar ∧
      (Fl4Spec.virtKind = .vmx ∨ Fl4Spec.virtKind = .svm) := fun e => by
    obtain ⟨hA0, hcA, hkA, hVA, v, hv, hv0⟩ := h14 e
    exact ⟨hA0, hcA, hkA, hVA.x86 hv hv0⟩
  rw [hs1]; simp only [bind_ok]
  cases dev
  · -- a RAM source: the region's objects of `H` dead (`free_dead`), the free part zero, the nodes outside
    have hRU1 : ∀ lo hi : Nat, p.val + fi.val ≤ lo → hi ≤ p.val + 2 ^ sb.val →
        KeptRefsP3 (L := L) H (RegionD H lo hi) s1 ∧ DbgTimerKept (L := L) H (RegionD H lo hi) Cs s1 :=
      fun lo hi h1 h2 => hRU s1 hs1 lo hi (B.free_dead hxG (capV_of_capAt hcap) h1 h2)
    have hms1 : σ1.machineState = σ.machineState := by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl
    have hZ1 : UtFreeZ σ1 (p.val + fi.val) (p.val + 2 ^ sb.val) := fun a h1 h2 => by
      rw [hms1]; exact hUZ rfl _ hxG p sb fi (capV_of_capAt hcap) a h1 h2
    have hKN1 : UtNodesAt (L.ksb s1) p sb := by rw [hks1]; exact hUN rfl _ hxG p sb fi (capV_of_capAt hcap)
    exact WP.spec_mono (J1.retype hni1 hpp hidx hcap1 hc0 hctx1 hfiv hBO1 hAF1 hRU1 (fun _ => hZ1) (fun _ => hKN1)
      (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) h14') fun res h => ⟨σ1, hst1, h⟩
  · -- a device source: the device facts after the restart, the region's free part dead (no `H` object meets it)
    have hDA0 := hDA rfl
    have hcvK : ∀ y ∈ Z.G.chains.flatten, capV (L.mem s1) y = capV (L.mem s) y := fun y hy =>
      capV_of_capAt ((hSS1.capAt ((hM.members y).1 hy).1).trans (capAt_capV _ _))
    have hidK : IdleKeep (L := L) s s1 :=
      B.idleW_keep J1.1.1.xtop.fin.1.1.1 hid1 (by rw [he1]; unfold Notif.stsAct; split_ifs <;> rfl)
    have hRU1 : ∀ lo hi : Nat, p.val + fi.val ≤ lo → hi ≤ p.val + 2 ^ sb.val →
        KeptRefsP3 (L := L) H (RegionD H lo hi) s1 ∧ DbgTimerKept (L := L) H (RegionD H lo hi) Cs s1 := by
      intro lo hi h1 h2
      refine hRU s1 hs1 lo hi (fun q kd hq hr => ?_)
      exfalso
      unfold RegionD MeetsR at hr
      rw [hq] at hr
      simp only [Option.elim] at hr
      exact meets_off hr h1 h2 ((hDA0 _ hxG p sb fi (capV_of_capAt hcap)).2.2.2.2.2.2.1 q kd hq |>.imp_right
        (Or.imp_right fun h => ⟨h.1, h.2.1⟩))
    exact WP.spec_mono (J1.retype hni1 hpp hidx hcap1 hc0 hctx1 hfiv hBO1 hAF1 hRU1 (fun h => absurd h (by simp))
      (fun h => absurd h (by simp)) (fun _ => hDA0.restart hcvK hks1 hidK)
      (fun _ => (hDF rfl).restart hcvK hk hσ1k hσ1c) h14') fun res h => ⟨σ1, hst1, h⟩


/-- **The decoded no-reset retype at `VmEptState`** (module docstring): from `VmEptState` at the decode (`Entered`),
the restart and FL4's `untyped::retype` (no reset) of any type from a CNode slot's untyped cap ⦃ the spec's restart,
then `fl4InvokeUntypedV`'s single outcome `ok`, `Ok ()`, and `VmEptState` after (the window's VCPUs added for the
VCPU type, the new EPT tables for 15..18) ⦄. -/
theorem VmEptState.retypeR {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z]
    (hni : Entered σ) {ct : U64} (hct : sched.cur_thread st s = ok ct) {pp : U64} {rs : Nat} {idx : List Bool}
    (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {p sb fi : U64} {dev : Bool}
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi dev))
    {nt us dest off win : U64} {t : Fl4Spec.ApiObjectType} {r : Nat} {fiv : U64} (hc0 : Z.c = 0#u64)
    (hctx : RetCtx (L := L) Z.th s σ (pp.bv, idx) sb fi dev nt us dest off win t r false fiv)
    (hBO : BufObjHyp Z.B σ) (hAF : ArchFitHyp H σ) (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hUZ : dev = false → UtZero (L.mem s) Z.G σ) (hUN : dev = false → UtNodesJ (L.mem s) Z.G (L.ksb s))
    (hDA : dev = true → DevApart (L := L) Z.th H Z.G Cs s) (hDF : dev = true → DevFreeT (L.mem s) Z.G σ)
    (h14 : nt.val = 14 → P0.ArchTotal arI ∧ VirtSanEq.CapAgree arI ar ∧ VirtInitWalk.VirtCodeAgree arI ar ∧
      ZvVirtAgree arI ∧ ∃ v, arI.virtualization ar = ok v ∧ v ≠ 0#u64) :
    (do
      let s2 ← sched.set_thread_state st s ct sched.TS_RESTART
      untyped.retype st arI s2 ar (cslotAddr (pp.bv, idx)) false
        ⟨Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)⟩ nt us dest off win dev) ⦃ res =>
      ∃ σ1, Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ σ', (Fl4Spec.fl4InvokeUntypedV (Z := Unit) (.retype (pp.bv, idx) false p.bv
          (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)) t us.val (windowSlots dest r off.val win.val)
          dev)).run σ1 = ({(.ok (), σ')}, False) ∧
        res.1 = .Ok () ∧ ∃ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64) (Lst' : U64 → List U64) (D' : Set U64),
          VmEptState (L := L) arI
            (if nt.val = 14 then VirtRetypeLoop.VsI V (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val)).toNat
              (windowSlots dest r off.val win.val).length else V)
            (RetTabs nt.val us.val (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
              (windowSlots dest r off.val win.val).length ∪ X)
            (RetLvl nt.val us.val (Fl4Spec.alignUp (p.bv + fiv.bv) (zOf nt.val us.val))
              (windowSlots dest r off.val win.val).length XL) AR Z' H' Cs' Ac' Lst' D' res.2.1 res.2.2 σ' ⦄ :=
  J.retypeRG hni hct hpp hidx hcap hc0 hctx (by rw [hctx.fidx]; rfl) hBO hAF hRU hUZ hUN hDA hDF h14

end

end

end Fl4Proofs.P3
