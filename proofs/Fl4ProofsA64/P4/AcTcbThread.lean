/-
P4 (DESIGN.md §9), S2c, AArch64: **TCB configuration** (row c3): the `threadControlCaps` arm of `fl4InvokeTcb`
(four `fl4InstallTcbCap`s and `fl4InstallTcbFrameCap`) keeps `Integrity ∧ PasRefined ∧ FinK` (`FinPost`).

The arm installs several slots of one TCB one after the other, and every delete needs `FinK` of the state the previous
insert left: the combinators `FPS` / `FPE` (state-monad / exception-monad) carry `FinPost` through binds.
Premises (named): `objAbs target = subject`; for each installed cap `(nc, src)`: `objAbs src.1 = subject`,
`∀ σ, CapPolicyOk aag σ target nc` (state-free: `CapPolicyOk.stateFree` from the entry state for a non-Reply cap) and
`FrameBound nc` (`InstOk`); `hmq` (`aag.mayEditReadyQueues`) for the final `rescheduleRequired` of the frame-cap install.
-/
import Fl4ProofsA64.P4.AcTcbInst
import Fl4ProofsA64.P4.AcFinInvSched
import Fl4ProofsA64.P4.AcTcbRegs

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type} {aag : PASA L}

/-- `FinPost` along every outcome of a state-monad computation. -/
def FPS (aag : PASA L) {α : Type} (m : SMonad Unit α) : Prop :=
  ∀ σ, PasRefined aag σ → FinK σ → ∀ y ∈ (m σ).1, FinPost aag FinK σ y.2

/-- `FinPost` along every outcome of an exception-monad computation. -/
def FPE (aag : PASA L) {α : Type} (m : PMonad Unit α) : Prop :=
  ∀ σ, PasRefined aag σ → FinK σ → ∀ y ∈ (m σ).1, FinPost aag FinK σ y.2

theorem FPS.pure {α : Type} (a : α) : FPS aag (Pure.pure a : SMonad Unit α) := fun σ hp hk y hy => by
  have : y = (a, σ) := hy
  subst this
  exact FinPost.refl hp hk

theorem FPS.gets {α : Type} (f : State Unit → α) : FPS aag (NonDet.gets f : SMonad Unit α) := fun σ hp hk y hy => by
  have : y = (f σ, σ) := hy
  subst this
  exact FinPost.refl hp hk

theorem FPS.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : FPS aag m) (h2 : ∀ a, FPS aag (f a)) :
    FPS aag (m >>= f) := fun σ hp hk y hy => by
  obtain ⟨z, hz, hy'⟩ := bind_mem hy
  have F := h1 σ hp hk z hz
  exact F.trans (h2 z.1 z.2 F.2.1 F.2.2 y hy')

theorem FPS.when (c : Prop) [Decidable c] {m : SMonad Unit Unit} (h : c → FPS aag m) :
    FPS aag (NonDet.when c m) := by
  unfold NonDet.when
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact FPS.pure _

/-- A computation that is `Integrity ∧ PasRefined`-preserving and keeps `FinK`. -/
theorem FPS.of {α : Type} {m : SMonad Unit α} (hv : PIV aag m) (hk : KP m) : FPS aag m := fun σ hp hK y hy =>
  ⟨(hv σ hp y hy).1, (hv σ hp y hy).2, hk σ hK y hy⟩

theorem FPE.returnOk {α : Type} (a : α) : FPE aag (NonDetE.returnOk a : PMonad Unit α) := fun σ hp hk y hy => by
  have := returnOkE_mem hy
  subst this
  exact FinPost.refl hp hk

theorem FPE.liftE {α : Type} {m : SMonad Unit α} (h : FPS aag m) : FPE aag (NonDetE.liftE m : PMonad Unit α) :=
  fun σ hp hk y hy => by
  obtain ⟨a, s', ha, rfl⟩ := liftE_mem hy
  exact h σ hp hk (a, s') ha

theorem FPE.bind {α β : Type} {m : PMonad Unit α} {f : α → PMonad Unit β} (h1 : FPE aag m) (h2 : ∀ a, FPE aag (f a)) :
    FPE aag (m >>= f) := fun σ hp hk y hy => by
  rcases bindE_mem hy with ⟨a, s', h1', h2'⟩ | ⟨e, s', h1', h2'⟩
  · have F := h1 σ hp hk _ h1'
    exact F.trans (h2 a s' F.2.1 F.2.2 y h2')
  · subst h2'
    exact h1 σ hp hk _ h1'

/-- The premises on one cap to install. -/
def InstOk (aag : PASA L) (target : ObjRef) (o : Option (Cap × CslotPtr)) : Prop :=
  ∀ nc src, o = some (nc, src) →
    aag.objAbs src.1 = aag.subject ∧ (∀ σ' : State Unit, CapPolicyOk aag σ' target nc) ∧ FrameBound nc

theorem fl4CapDelete_fpe (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK) {slot : CslotPtr}
    (hown : aag.objAbs slot.1 = aag.subject) : FPE aag (fl4CapDelete slot : PMonad Unit Unit) :=
  fun σ hp hk y hy => fl4CapDelete_fin hr ha (finStable_qcap aag) hp hk hown hy

theorem fl4InstallTcbCap_fpe (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK) {target : ObjRef} {slot : CslotPtr}
    {n : Nat} {o : Option (Cap × CslotPtr)} (hown : aag.objAbs target = aag.subject) (hI : InstOk aag target o) :
    FPE aag (fl4InstallTcbCap target slot n o : PMonad Unit Unit) := by
  cases o with
  | none => unfold fl4InstallTcbCap; exact FPE.returnOk _
  | some p =>
    obtain ⟨nc, src⟩ := p
    obtain ⟨hs, hpol, hfb⟩ := hI nc src rfl
    exact fun σ hp hk y hy => fl4InstallTcbCap_fin hr ha hp hk hown hs hpol hfb hy

theorem KP.threadSet_ipc (ptr : VSpaceRef) (t : ObjRef) :
    KP (Fl4SpecA64.threadSet (fun x => { x with tcbIpcBuffer := ptr }) t : SMonad Unit Unit) := fun σ hk y hy => by
  obtain ⟨x, hold, rfl⟩ := threadSet_memF hy
  exact hk.setTcb hold rfl (Or.inl rfl) (Or.inl rfl)

/-- The `fl4CheckTcbCapAt` chain of an install, from a state with `FinPost` data. -/
theorem chkInsert_fin {target : ObjRef} {slot src : CslotPtr} {idx : CnodeIndex} {newCap : Cap} {σ : State Unit}
    (hp : PasRefined aag σ) (hk : FinK σ) (hown : aag.objAbs target = aag.subject)
    (hsrc : aag.objAbs src.1 = aag.subject) (hpol : ∀ σ' : State Unit, CapPolicyOk aag σ' target newCap)
    (hfb : FrameBound newCap) {x : Unit × State Unit}
    (hx : x ∈ ((do
      let live ← getCap src
      NonDet.when (fl4TcbSameObject newCap live) (do
        let live' ← getCap slot
        NonDet.when (fl4TcbSameObject (.threadCap target) live') (capInsert newCap src (target, idx))) :
        SMonad Unit Unit) σ).1) : FinPost aag FinK σ x.2 := by
  obtain ⟨⟨live, t1⟩, hg1, g1⟩ := bind_mem hx
  obtain ⟨hl1, e1⟩ := getCap_memC hg1
  have av1 := getCap_avail hg1
  simp only at e1 g1 av1
  subst e1
  unfold NonDet.when at g1
  by_cases c1 : fl4TcbSameObject newCap live
  · rw [if_pos c1] at g1
    obtain ⟨⟨live', t2⟩, hg2, g2⟩ := bind_mem g1
    obtain ⟨-, e2⟩ := getCap_memC hg2
    simp only at e2 g2
    subst e2
    by_cases c2 : fl4TcbSameObject (.threadCap target) live'
    · rw [if_pos c2] at g2
      have I := capInsert_step_pol hp hsrc hown hpol g2
      have K := FinK.ofCapInsert hk (KeyIn.of_same av1 c1 hfb) g2
      exact ⟨I.1, I.2, K⟩
    · rw [if_neg c2] at g2
      have e' := (Prod.mk.inj (show x = _ from g2)).2
      show FinPost aag FinK _ x.2
      rw [e']
      exact FinPost.refl hp hk
  · rw [if_neg c1] at g1
    have e' := (Prod.mk.inj (show x = _ from g1)).2
    show FinPost aag FinK _ x.2
    rw [e']
    exact FinPost.refl hp hk

theorem fl4InstallTcbFrameCap_fpe (hmq : aag.mayEditReadyQueues) (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    {target : ObjRef} {slot : CslotPtr} {buffer : Option (VSpaceRef × Option (Cap × CslotPtr))}
    (hown : aag.objAbs target = aag.subject) (hI : ∀ ptr o, buffer = some (ptr, o) → InstOk aag target o) :
    FPE aag (fl4InstallTcbFrameCap target slot buffer : PMonad Unit Unit) := by
  cases buffer with
  | none => unfold fl4InstallTcbFrameCap; exact FPE.returnOk _
  | some p =>
    obtain ⟨ptr, o⟩ := p
    have hI' := hI ptr o rfl
    unfold fl4InstallTcbFrameCap
    refine FPE.bind (fl4CapDelete_fpe hr ha hown) fun _ => FPE.bind ?_ fun _ => FPE.bind ?_ fun _ =>
      FPE.bind (FPE.liftE (FPS.gets _)) fun cur => FPE.liftE ?_
    · exact FPE.liftE (FPS.of (PIV.threadSet hown fun x => TcbPolEq.ipcBuffer x ptr) (KP.threadSet_ipc ptr target))
    · cases o with
      | none => exact FPE.liftE (FPS.pure _)
      | some q =>
        obtain ⟨nc, src⟩ := q
        obtain ⟨hs, hpol, hfb⟩ := hI' nc src rfl
        exact FPE.liftE fun σ hp hk y hy => chkInsert_fin hp hk hown hs hpol hfb hy
    · refine FPS.when _ fun _ => FPS.of (rescheduleRequired_piv hmq) ?_
      intro σ hk y hy
      obtain ⟨o', a'⟩ := schedKeepK.resched σ y hy
      exact hk.keep o' fun c _ hav => (a' c).1 hav

/-- **`threadControlCaps` keeps `FinPost`**: the four slot installs (fault handler, timeout handler, croot, vroot) and the
IPC-buffer frame install.  Premises per optional cap: `InstOk` (named: the source slot is the subject's, the new cap's
policy check is state-free, its frame range does not wrap); `hown` is the target TCB's ownership; `hmq` is `S0`'s flag. -/
theorem fl4InvokeTcb_caps_fpe (hmq : aag.mayEditReadyQueues) (hr : FinRest aag FinK) (ha : ArchFinOk aag FinK)
    {target : ObjRef} {slot : CslotPtr} {fh th cr vr : Option (Cap × CslotPtr)}
    {buffer : Option (VSpaceRef × Option (Cap × CslotPtr))} (hown : aag.objAbs target = aag.subject)
    (hfh : InstOk aag target fh) (hth : InstOk aag target th) (hcr : InstOk aag target cr)
    (hvr : InstOk aag target vr) (hbuf : ∀ ptr o, buffer = some (ptr, o) → InstOk aag target o) :
    FPE aag (fl4InvokeTcb (.threadControlCaps target slot fh th cr vr buffer) : PMonad Unit (List Data)) := by
  simp only [fl4InvokeTcb]
  exact FPE.bind (fl4InstallTcbCap_fpe hr ha hown hfh) fun _ =>
    FPE.bind (fl4InstallTcbCap_fpe hr ha hown hth) fun _ =>
    FPE.bind (fl4InstallTcbCap_fpe hr ha hown hcr) fun _ =>
    FPE.bind (fl4InstallTcbCap_fpe hr ha hown hvr) fun _ =>
    FPE.bind (fl4InstallTcbFrameCap_fpe hmq hr ha hown hbuf) fun _ => FPE.returnOk _

end

end Fl4ProofsA64.P4
