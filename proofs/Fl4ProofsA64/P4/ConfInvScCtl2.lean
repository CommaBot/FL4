/-
P4 (DESIGN.md §9), confidentiality **C7-A1 S4b (part): `invokeSchedControlConfigureFlags`, the split of the call and the lemmas of its tail**.

`cfg_split`: the call is `getSchedContext`, the prefix and refill stages (`ConfInvScCtl`), then `cfgTail`. `cfgResume_rr` (`schedContextResume`, premises single-state: the bound thread and its context
readable, `RelSorted`, `SchedRead`) and `cfgWr_rr` (a context write). The two-run theorems of `cfgTail` and of the whole call are not here yet. No [J]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfInvScCtl
import Fl4ProofsA64.P4.ConfInvScYield
import Fl4ProofsA64.P4.AcScBase
import Fl4ProofsA64.P4.AcScInv
import Fl4ProofsA64.P4.ConfTime
import Fl4ProofsA64.P3.Stage3SendDonPlainA

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
variable {L : Type}

def cfgTail (p : ObjRef) (sc : SchedContext) (badge : Badge) (flag : Data) : SMonad DetExt Unit := do
  NonDet.when (sc.scTcb ≠ none) <| do
    schedContextResume p
    let tcbPtr ← NonDet.assertOpt sc.scTcb
    let st ← getThreadState tcbPtr
    let ct ← NonDet.gets fun s : State DetExt => s.curThread
    if tcbPtr = ct then rescheduleRequired
    else NonDet.when (runnable st) <| possibleSwitchTo tcbPtr
  setScObjRef scBadgeUpdate p badge
  setScObjRef scSporadicUpdate p (testBit flag scSporadicFlag)

theorem cfg_split (p : ObjRef) (b per : Ticks) (mr : Nat) (badge : Badge) (flag : Data) (σ : State DetExt) :
    invokeSchedControlConfigureFlags (Z := DetExt) (.invokeSchedControlConfigureFlags p b per mr badge flag) σ =
      (getSchedContext p >>= fun sc => (do cfgPre p sc; cfgRefill p sc b per mr : SMonad DetExt Unit) >>= fun _ => cfgTail p sc badge flag) σ := by
  have hba : ∀ {α β γ : Type} (m : SMonad DetExt α) (g : α → SMonad DetExt β) (f : β → SMonad DetExt γ), ((m >>= g) >>= f) = (m >>= fun x => g x >>= f) :=
    fun m g f => funext (Fl4ProofsA64.P3.Endp.nd_bind_assocA m g f)
  unfold invokeSchedControlConfigureFlags cfgPre cfgRefill cfgTail
  have hbi : ∀ {α β : Type} (c : Prop) [Decidable c] (x y : SMonad DetExt α) (f : α → SMonad DetExt β), ((if c then x else y) >>= f) = if c then x >>= f else y >>= f :=
    fun c _ x y f => by split_ifs <;> rfl
  simp only [hba, hbi]

/-- A write of the context `p` in two runs. -/
theorem cfgWr_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p : ObjRef} (hpr : aag.canRead p)
    (f : SchedContext → SchedContext) {x y : Unit × State DetExt} (hx : x ∈ ((updateSchedContext p f : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((updateSchedContext p f : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨c, n, hs, rfl⟩ := updateSchedContext_mem hx
  obtain ⟨c', n', ht, rfl⟩ := updateSchedContext_mem hy
  have e := kheap_eq_of_obs hI hA (Or.inl hpr : aag.canRead p ∨ aag.canAffect l p)
  simp only [hs, ht, Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact write2_equiv hI hA p (NonArch.schedContext (f c) n) (NonArch.schedContext (f c) n) fun _ => rfl


/-- **`schedContextResume`** of a context with a readable bound thread: the equivalence, with the heap and the scheduler action kept. -/
theorem cfgResume_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) {p tp : ObjRef} (hpr : aag.canRead p)
    (hb : ∀ c n, s.kheap p = some (.schedContext c n) → c.scTcb = some tp) (htr : aag.canRead tp) {xt : Tcb} (hk : s.kheap tp = some (.tcb xt))
    (hxr : ∀ q, xt.tcbSchedContext = some q → aag.canRead q) (hrs : RelSorted s ∧ SchedRead aag l s) (hrt : RelSorted t ∧ SchedRead aag l t)
    {x y : Unit × State DetExt} (hx : x ∈ ((schedContextResume p : SMonad DetExt Unit) s).1) (hy : y ∈ ((schedContextResume p : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 ∧ x.2.kheap = s.kheap ∧ x.2.schedulerAction = s.schedulerAction ∧
      y.2.kheap = t.kheap ∧ y.2.schedulerAction = t.schedulerAction := by
  have skip : ∀ {a b : Unit × State DetExt}, a = ((), s) → b = ((), t) → ReadsEquiv aag a.2 b.2 ∧ AffectsEquiv aag l a.2 b.2 ∧ a.2.kheap = s.kheap ∧
      a.2.schedulerAction = s.schedulerAction ∧ b.2.kheap = t.kheap ∧ b.2.schedulerAction = t.schedulerAction := fun e e' => by
    subst e e'; exact ⟨hI, hA, rfl, rfl, rfl, rfl⟩
  unfold schedContextResume at hx hy
  obtain ⟨a, ha, hx⟩ := bind_mem_inv hx
  obtain ⟨n, hs, ea⟩ := getSchedContext_mem ha
  have ht : t.kheap p = some (.schedContext a.1 n) := by rw [← kheap_eq_of_obs hI hA (Or.inl hpr)]; exact hs
  have hk' : t.kheap tp = some (.tcb xt) := by rw [← kheap_eq_of_obs hI hA (Or.inl htr)]; exact hk
  rw [ea] at hx
  rw [nd_bind_one (getSchedContext_eq' ht)] at hy
  rw [hb _ _ hs, nd_bind_one (show NonDet.assertOpt (some tp) s = ({(tp, s)}, False) from rfl), nd_gets_bind] at hx
  rw [hb _ _ hs, nd_bind_one (show NonDet.assertOpt (some tp) t = ({(tp, t)}, False) from rfl), nd_gets_bind,
    ← schedulable_agree hI hA htr hk hk' hxr] at hy
  unfold NonDet.when at hx hy
  by_cases hS : schedulable tp s = true
  swap
  · rw [if_neg hS] at hx hy; exact skip (Set.mem_singleton_iff.mp hx) (Set.mem_singleton_iff.mp hy)
  rw [if_pos hS, nd_bind_one (threadGet_eq _ hk)] at hx
  rw [if_pos hS, nd_bind_one (threadGet_eq _ hk')] at hy
  obtain ⟨r, hr, -⟩ := bind_mem_inv hx
  have hne : a.1.scRefills ≠ [] := fun h => by
    have := (getsThe_mem' (show r ∈ ((NonDet.getsThe (readScRefillReady p) : SMonad DetExt Bool) s).1 from hr)).1
    rw [readScRefillReady_eq hs, if_pos h] at this; cases this
  rw [nd_bind_one (getScRefillReady_eqD hs hne), nd_bind_one (getScRefillSufficient_eqD hs hne 0)] at hx
  rw [nd_bind_one (getScRefillReady_eqD ht hne), nd_bind_one (getScRefillSufficient_eqD ht hne 0), ← hI.curTime] at hy
  split at hx
  swap
  · rename_i h; rw [if_neg h] at hy; exact skip (Set.mem_singleton_iff.mp hx) (Set.mem_singleton_iff.mp hy)
  rename_i h
  rw [if_pos h] at hy
  have run : ∀ σ : State DetExt, σ.kheap tp = some (.tcb xt) → ∀ z : Unit × State DetExt, z ∈ ((do
      let d ← threadGet Tcb.tcbDomain tp
      let prio ← threadGet Tcb.tcbPriority tp
      let queue ← getTcbQueue d prio
      NonDet.assert (¬(tp ∈ queue))
      postpone p : SMonad DetExt Unit) σ).1 → z ∈ ((postpone p : SMonad DetExt Unit) σ).1 := fun σ hσ z hz => by
    rw [nd_bind_one (threadGet_eq _ hσ), nd_bind_one (threadGet_eq _ hσ), nd_bind_one (show getTcbQueue (Z := DetExt) xt.tcbDomain xt.tcbPriority σ =
      ({(σ.readyQueues xt.tcbDomain xt.tcbPriority, σ)}, False) by unfold getTcbQueue; rw [nd_gets_bind]; rfl)] at hz
    obtain ⟨q, hq, hz⟩ := bind_mem_inv hz
    have e : q = ((), σ) := hq.2
    rw [e] at hz; exact hz
  exact postpone_rr aag l hI hA hpr (fun sc m tq h1 h2 => by rw [hb sc m h1] at h2; cases h2; exact htr) hrs hrt (run s hk x hx) (run t hk' y hy)

end
end Fl4ProofsA64.P4
