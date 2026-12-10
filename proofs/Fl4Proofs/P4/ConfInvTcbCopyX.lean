/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 TCB, `copyRegisters`** (`invokeTcb`, l4v `copy_registers_reads_respects`), with the
source optionally suspended first (`suspend_rr`).

Both threads are readable, so each register read gives the same value in the two runs and the same TCB is written (`asUser_rr`). `XtcStep`
chains such steps while keeping `RschPre`, which the final reschedule needs; `xtc_suspend_rsch` carries `RschPre` through `suspend`.

Scope, all [S]: `resumeTarget = false` (`RschPre` is not carried through `restart`); `RschPre` at entry; with `suspendSource`, the
premises of `suspend_rr` (`CxPre`, `SuspPreX`) in both runs. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvTcbKeepX
import Fl4Proofs.P4.ConfInvTcbRegsX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `RschPre` survives a step that keeps each thread's context pointer and makes no new switch. -/
theorem xtc_rsch {aag : PASX L} {σ τ : State DetExt} (r : RschPre aag σ)
    (a : τ.schedulerAction = σ.schedulerAction ∨ τ.schedulerAction = .chooseNewThread)
    (k : ∀ q z, τ.kheap q = some (.tcb z) → ∃ z0, σ.kheap q = some (.tcb z0) ∧ z0.tcbSchedContext = z.tcbSchedContext) :
    RschPre aag τ := by
  have back : ∀ p, τ.schedulerAction = .switchThread p → σ.schedulerAction = .switchThread p := fun p e => by
    rcases a with a | a
    · exact a.symm.trans e
    · rw [a] at e; cases e
  refine ⟨fun p e => r.sw p (back p e), fun p y sc e hy hs => ?_⟩
  obtain ⟨y0, h0, e0⟩ := k p y hy
  exact r.sc p y0 sc (back p e) h0 (e0.trans hs)

/-- **`suspend` keeps `RschPre`.** -/
theorem xtc_suspend_rsch {aag : PASX L} {t : ObjRef} {s : State DetExt} (h : CxPre aag t s) (hy : SuspPreX t s) (r : RschPre aag s)
    {y : Unit × State DetExt} (hm : y ∈ ((suspend t : SMonad DetExt Unit) s).1) : RschPre aag y.2 := by
  rw [xsp_suspend_eq] at hm
  obtain ⟨c, hc, h1⟩ := bind_mem hm
  obtain ⟨x, hk, hyt⟩ := hy
  obtain ⟨⟨x', hk', ey⟩, sc⟩ := xsp_survive h hk hc
  have keep := xtrs_cancel_keep h hk hc
  have rc : RschPre aag c.2 := xtc_rsch r keep.act keep.tcb
  have ac : (xsp_a x').tcbSchedContext = x'.tcbSchedContext := by
    unfold xsp_a setReg; split_ifs <;> rfl
  have bs : ∀ (σ : State DetExt) (z : Tcb), (xbl_blockStep σ t z .inactive).schedulerAction = σ.schedulerAction ∨
      (xbl_blockStep σ t z .inactive).schedulerAction = .chooseNewThread := fun σ z => by
    unfold xbl_blockStep; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have fin : ∀ (σ : State DetExt) (z : Tcb), σ.schedulerAction = c.2.schedulerAction → z.tcbSchedContext = x'.tcbSchedContext →
      (∀ q w, q ≠ t → σ.kheap q = some (.tcb w) → c.2.kheap q = some (.tcb w)) →
      RschPre aag (xbl_blockStep σ t z .inactive) := fun σ z ea ez ko => by
    refine xtc_rsch rc ((bs σ z).imp (fun a => a.trans ea) id) fun q w hq => ?_
    rw [xbl_blockStep_kheap] at hq
    by_cases e : q = t
    · rw [e, Function.update_self] at hq
      refine ⟨x', e ▸ hk', ?_⟩
      rw [← KernelObject.tcb.inj (Option.some.inj hq)]
      exact ez.symm
    · rw [Function.update_of_ne e] at hq
      exact ⟨w, ko q w e hq, rfl⟩
  rcases hyt with hn | ⟨p, cc, n, hp, hq⟩
  · rw [xsp_rest_none hk' (ey.trans hn)] at h1
    rw [Set.mem_singleton_iff.mp h1]
    exact fin (xsp_mid c.2 t x') _ rfl ac fun q w e hw => by rwa [xsp_mid_kheap, Function.update_of_ne e] at hw
  · obtain ⟨c', n', hq'⟩ := sc p ⟨cc, n, hq⟩
    rw [xsp_rest_some hk' (ey.trans hp) hq'] at h1
    rw [Set.mem_singleton_iff.mp h1]
    refine fin (xsp_yld c.2 t p x' c' n') _ rfl ac fun q w e hw => ?_
    change Function.update (Function.update (xsp_mid c.2 t x').kheap p _) t _ q = _ at hw
    rw [Function.update_of_ne e] at hw
    by_cases ep : q = p
    · rw [ep, Function.update_self] at hw; cases hw
    · rwa [Function.update_of_ne ep, xsp_mid_kheap, Function.update_of_ne e] at hw

/-- A step that is related in two runs from any `RschPre` state, and keeps `RschPre`. -/
def XtcStep {α : Type} (aag : PASX L) (l : L) (m : SMonad DetExt α) : Prop :=
  ∀ s t, ReadsEquivX aag s t → AffectsEquivX aag l s t → RschPre aag s → ERun aag l m s t ∧ ∀ x ∈ (m s).1, RschPre aag x.2

theorem XtcStep.pure {α : Type} {aag : PASX L} {l : L} (a : α) : XtcStep aag l (Pure.pure a : SMonad DetExt α) :=
  fun s _ I A r => ⟨pureRR I A a, fun x hx => by rw [pure_mem hx]; exact r⟩

theorem XtcStep.bind {α β : Type} {aag : PASX L} {l : L} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : XtcStep aag l m)
    (hf : ∀ a, XtcStep aag l (f a)) : XtcStep aag l (m >>= f : SMonad DetExt β) := fun s t I A r => by
  obtain ⟨e, p⟩ := hm s t I A r
  refine ⟨rr_bind e (fun a s1 t1 h1 _ I1 A1 => (hf a s1 t1 I1 A1 (p _ h1)).1), fun x hx => ?_⟩
  obtain ⟨y, hy, h2⟩ := bind_mem hx
  exact (hf y.1 y.2 y.2 (ReadsEquivX.refl aag _) (fun _ => StatesEquivForLabelsX.refl _ _ _) (p y hy)).2 x h2

theorem XtcStep.when {aag : PASX L} {l : L} {P : Prop} [Decidable P] {m : SMonad DetExt Unit} (h : XtcStep aag l m) :
    XtcStep aag l (NonDet.when P m) := by
  unfold NonDet.when
  split_ifs
  · exact h
  · exact XtcStep.pure ()

theorem XtcStep.asUser {α : Type} {aag : PASX L} {l : L} {p : ObjRef} (hp : aag.canRead p) {f : UserMonad α} (hf : UDet f) :
    XtcStep aag l (Fl4Spec.asUser p f : SMonad DetExt α) :=
  fun _ _ I A r => ⟨asUser_rr I A hp hf, fun _ hx => r.archWr (asUser_wr hx)⟩

theorem XtcStep.mapMx {α β : Type} {aag : PASX L} {l : L} {f : α → SMonad DetExt β} (h : ∀ a, XtcStep aag l (f a)) :
    ∀ rs : List α, XtcStep aag l (NonDet.mapMx f rs : SMonad DetExt Unit)
  | [] => XtcStep.pure ()
  | a :: rest => XtcStep.bind (h a) fun _ => XtcStep.mapMx h rest

theorem XtcStep.copy {aag : PASX L} {l : L} {src dest : ObjRef} (hs : aag.canRead src) (hd : aag.canRead dest) (b : Bool)
    (rs : List Register) : XtcStep aag l (NonDet.mapMx (fun r => do
      let v ← Fl4Spec.asUser src <| getRegister r
      Fl4Spec.asUser dest <| setRegister r (sanitiseRegister b r v)) rs : SMonad DetExt Unit) :=
  XtcStep.mapMx (fun _ => XtcStep.bind (XtcStep.asUser hs (UDet.getRegister _)) fun _ =>
    XtcStep.asUser hd (UDet.setRegister _ _)) rs

/-- **`copyRegisters`** without resuming the target. -/
theorem copyRegisters_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {dest src : ObjRef} (hd : aag.canRead dest) (hs : aag.canRead src) (suspendSource frame integer : Bool)
    (a : ArchCopyRegisterSets) (hr : RschPre aag s)
    (hsu : suspendSource = true → CxPre aag src s ∧ CxPre aag src t ∧ SuspPreX src s ∧ SuspPreX src t) :
    ERun aag l (invokeTcb (.copyRegisters dest src suspendSource false frame integer a) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  have sus : ERun aag l (NonDet.when suspendSource (suspend src) : SMonad DetExt Unit) s t :=
    xtcr_when hI hA (fun c => by
      obtain ⟨c1, c2, y1, y2⟩ := hsu c
      exact suspend_rr hI hA hs c1 c2 y1 y2)
  refine rr_bind sus (fun _ s1 t1 h1 _ I1 A1 => ?_)
  have r1 : RschPre aag s1 := by
    unfold NonDet.when at h1
    split_ifs at h1 with c
    · obtain ⟨c1, -, y1, -⟩ := hsu c
      exact xtc_suspend_rsch c1 y1 hr h1
    · obtain rfl : s1 = s := (Prod.mk.inj (pure_mem h1)).2
      exact hr
  refine rr_bind (xtcr_when_false I1 A1 _) (fun _ s2 t2 h2 _ I2 A2 => ?_)
  obtain rfl : s2 = s1 := by
    unfold NonDet.when at h2
    rw [if_neg (by decide)] at h2
    exact (Prod.mk.inj (pure_mem h2)).2
  have post : ∀ cur, XtcStep aag l (archPostModifyRegisters cur dest : SMonad DetExt Unit) := fun _ =>
    XtcStep.when (XtcStep.asUser hd (UDet.setRegister _ _))
  intro x hx y hy
  have tail : ∀ (m : SMonad DetExt (List Data)) (σ τ : State DetExt), ReadsEquivX aag σ τ → AffectsEquivX aag l σ τ → RschPre aag σ →
      m = (do
        let cur ← NonDet.gets fun s : State DetExt => s.curThread
        archPostModifyRegisters cur dest
        NonDet.when (dest = cur) rescheduleRequired
        return []) → ERun aag l m σ τ := fun m σ τ I A r e => by
    subst e
    refine rr_bind (xtcr_gets I A I.curThread) (fun cur s3 t3 h3 _ I3 A3 => ?_)
    obtain rfl : s3 = σ := (Prod.mk.inj (show (cur, s3) = (σ.curThread, σ) from h3)).2
    obtain ⟨e4, p4⟩ := post cur _ _ I3 A3 r
    refine rr_bind e4 (fun _ s4 t4 h4 _ I4 A4 => ?_)
    refine rr_bind (xtcr_when I4 A4 (fun _ => resched_rr I4 A4 (p4 _ h4))) (fun _ _ _ _ _ I5 A5 => ?_)
    exact pureRR I5 A5 _
  have all : ERun aag l (do
      let sanitiseInfo ← archGetSanitiseRegisterInfo dest
      NonDet.when frame <| do
        NonDet.mapMx (fun r => do
            let v ← asUser src <| getRegister r
            asUser dest <| setRegister r (sanitiseRegister sanitiseInfo r v)) frame_registers
        let pc ← asUser dest getRestartPC
        asUser dest <| setNextPC pc
      NonDet.when integer <|
        NonDet.mapMx (fun r => do
            let v ← asUser src <| getRegister r
            asUser dest <| setRegister r (sanitiseRegister sanitiseInfo r v)) gpRegisters
      let cur ← NonDet.gets fun s : State DetExt => s.curThread
      archPostModifyRegisters cur dest
      NonDet.when (dest = cur) rescheduleRequired
      return [] : SMonad DetExt (List Data)) s2 t2 := by
    refine rr_bind (XtcStep.pure false s2 t2 I2 A2 r1).1 (fun b s3 t3 h3 _ I3 A3 => ?_)
    have r3 := (XtcStep.pure false s2 t2 I2 A2 r1).2 _ h3
    have f : XtcStep aag l (NonDet.when frame (do
        NonDet.mapMx (fun r => do
            let v ← asUser src <| getRegister r
            asUser dest <| setRegister r (sanitiseRegister b r v)) frame_registers
        let pc ← asUser dest getRestartPC
        asUser dest <| setNextPC pc) : SMonad DetExt Unit) :=
      XtcStep.when (XtcStep.bind (XtcStep.copy hs hd b _) fun _ =>
        XtcStep.bind (XtcStep.asUser hd (UDet.getRegister _)) fun _ => XtcStep.asUser hd (UDet.setRegister _ _))
    obtain ⟨e4, p4⟩ := f _ _ I3 A3 r3
    refine rr_bind e4 (fun _ s4 t4 h4 _ I4 A4 => ?_)
    obtain ⟨e5, p5⟩ := XtcStep.when (P := integer = true) (XtcStep.copy (l := l) hs hd b gpRegisters) _ _ I4 A4 (p4 _ h4)
    refine rr_bind e5 (fun _ s5 t5 h5 _ I5 A5 => ?_)
    exact tail _ _ _ I5 A5 (p5 _ h5) rfl
  exact all x hx y hy

end

end Fl4Proofs.P4
