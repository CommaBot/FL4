/-
P3 (AArch64, merge line; Architect 15:06Z F1–F6): **the boot witnesses of the idle-object facts** `SIdleA` (F3–F6) and
`SActA` (F1–F2) at A64-Boot's `w0` (`bootSA`) and `w1` (`w1SA`). At `w0` every cap is null, each idle SC at its idle
thread; at `w1` the root task's heap objects join: the root CNode and TCB hold no idle-thread cap and no idle-SC cap
(`capOf_noIdleA`, `rootTcbA_cap`), the root SC is bound to the root TCB (`idle_ne_rtA`), and the pending
`switchThread` target is the root TCB, which is neither the current nor the idle thread.
No new premise. New module.
-/
import Fl4ProofsA64.P3.Stage3A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

/-- A cap a spec slot holds is a cap of the object. -/
theorem specCapAtA_of_capOf {σ : Fl4SpecA64.State Unit} {sl : Fl4SpecA64.CslotPtr} {a : Fl4SpecA64.Cap}
    (h : specCapAtA σ sl = some a) : ∃ o, σ.kheap sl.1 = some o ∧ Fl4SpecA64.capOf o sl.2 = some a := by
  unfold specCapAtA at h
  split at h
  · rename_i sz cn hk
    split at h
    · exact ⟨_, hk, h⟩
    · cases h
  · rename_i t hk
    exact ⟨_, hk, h⟩
  · cases h

theorem NoIdleCapV.null {m : Fl4SpecA64.McState} {n : Nat} : NoIdleCapV m n .nullCap :=
  ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

section w0
variable {kb ib now mt : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc)
include hL hK

/-- **F3–F6 at `w0`**. -/
theorem boot_sidleA : SIdleA (bootSA kb ib nc now mt) (bootMA ib nc) nc where
  f3 := fun c hc => ⟨_, bootKA_tcb hL hc, rfl⟩
  f4 := fun y k hy => by
    have e := bootKA_sc0 (kb := kb) hL (now := now) (mt := mt)
    have hy' : bootKA kb ib nc now mt Fl4SpecA64.idleScPtr = some (.schedContext y k) := hy
    rw [e] at hy'
    injection hy' with h1
    injection h1 with h2
    subst h2
    rfl
  f5 := fun p y k hy he => by
    have hy' : bootKA kb ib nc now mt p = some (.schedContext y k) := hy
    have he' : y.scTcb = some (specPtr (idleTA ib 0)) := he
    by_contra hne
    have h1 := hy'
    unfold bootKA at h1
    by_cases b : ∃ c, c < nc ∧ p = specPtr (idleTA ib c)
    · rw [if_neg hne, if_pos b] at h1; cases h1
    by_cases d : ∃ c, 0 < c ∧ c < nc ∧ p = specPtr (idleSA ib c)
    · obtain ⟨c, h0, hc, rfl⟩ := d
      have e := bootKA_sc (kb := kb) (now := now) (mt := mt) hL h0 hc
      rw [e] at hy'
      injection hy' with h1
      injection h1 with h2 h3
      subst h2
      have : specPtr (idleTA ib c) = specPtr (idleTA ib 0) := Option.some.inj he'
      exact absurd (idleTA_inj hL hc hL.nc0 this) (by omega)
    · rw [if_neg hne, if_neg b, if_neg d] at h1
      split_ifs at h1 <;> cases h1
  f6 := fun sl => by
    have key : ∀ a, specCapAtA (bootSA kb ib nc now mt) sl = some a → a = .nullCap := fun a h => by
      obtain ⟨o, ho, hc⟩ := specCapAtA_of_capOf h
      exact bootKA_null hL hK ho hc
    exact ⟨fun c _ e => (by have := key _ e; cases this), fun b e => (by have := key _ e; cases this),
      fun a e => (by have := key _ e; subst this; exact fun _ _ _ e => by cases e)⟩
  f7 := fun y k hy => by
    have e := bootKA_sc0 (kb := kb) hL (now := now) (mt := mt)
    have hy' : bootKA kb ib nc now mt Fl4SpecA64.idleScPtr = some (.schedContext y k) := hy
    rw [e] at hy'
    injection hy' with h1
    injection h1 with h2
    subst h2
    exact ⟨rfl, BitVec.le_refl now.bv⟩
  idleSlot := fun c hc => by
    rw [vtCapA_tcbI (bootKA_tcb (kb := kb) (now := now) (mt := mt) hL hc)]; rfl
  idleBound := fun c hc => by
    rw [vcpuOfA_tcbI (bootKA_tcb (kb := kb) (now := now) (mt := mt) hL hc)]; rfl

/-- (record edit #8) No SC of `w0` has a reply. -/
theorem boot_actRepA : ActRepA (bootSA kb ib nc now mt) := fun p y k hy hr => by
  refine absurd ?_ hr
  change bootKA kb ib nc now mt p = _ at hy
  unfold bootKA at hy
  split_ifs at hy <;> cases hy <;> rfl

/-- **F1–F2 at `w0`**: the action is the initial one, the current thread is core 0's idle thread. -/
theorem boot_sactA : SActA (bootSA kb ib nc now mt) where
  f1 := fun u h => by simp [bootSA, Fl4SpecA64.initASt] at h
  f2 := ⟨_, bootKA_tcb hL hL.nc0, Or.inr (Or.inr (Or.inr rfl))⟩

end w0

section w1
variable {kb ib now mt sl : U64} {nc : Nat} (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)
include hL hK P

theorem w1_sc_ne_idleA : specPtr (bwv SCb) ≠ Fl4SpecA64.idleScPtr :=
  sp_ne_scA (by norm_num) (by norm_num)

/-- Every cap of the root CNode is no idle-thread cap and no idle-SC cap. -/
theorem capOf_noIdleA (i : Nat) : NoIdleCapV (w1MA ib nc) nc (absCapA (capOf nc i)) := by
  have hT : ∀ c < nc, specPtr (idleTA ib c) ≠ specPtr (bwv RTb) := fun c hc => idle_ne_rtA hL P hc
  have hS := w1_sc_ne_idleA hL hK P
  unfold capOf
  by_cases h1 : i < 16
  · rw [slotC_lo h1]
    interval_cases i <;> refine ⟨fun c hc e => ?_, fun b e => ?_, fun _ _ _ e => ?_⟩ <;>
      first
      | (cases e; done)
      | (injection e with e1; first | exact hT c hc e1.symm | exact hS e1)
  by_cases h2 : i < 16 + nc
  · rw [slotC_sch (by omega) h2]
    exact ⟨fun c hc e => (by cases e), fun b e => (by cases e), fun _ _ _ e => (by cases e)⟩
  rw [slotC_hi (by omega)]
  generalize i - (16 + nc) = k
  by_cases h3 : k < 37
  · interval_cases k <;> refine ⟨fun c hc e => ?_, fun b e => ?_, fun _ _ _ e => ?_⟩ <;> cases e <;>
      first
      | done
      | exact fun h => absurd h.1 (by decide)
      | exact fun h => absurd h.1 (by simp [bwv])
  · rw [tailC_big (by omega)]
    exact ⟨fun c hc e => (by cases e), fun b e => (by cases e), fun _ _ _ e => (by cases e)⟩

/-- **F3–F6 at `w1`**. -/
theorem w1_sidleA : SIdleA (w1SA kb ib nc now mt sl) (w1MA ib nc) nc where
  f3 := fun c hc => ⟨_, w1KA_idle hL P hc, rfl⟩
  f4 := fun y k hy => by
    have e := w1KA_sc0 (kb := kb) (now := now) (mt := mt) (sl := sl) hL
    have hy' : w1KA kb ib nc now mt sl Fl4SpecA64.idleScPtr = some (.schedContext y k) := hy
    rw [e] at hy'
    injection hy' with h1
    injection h1 with h2
    subst h2
    rfl
  f5 := fun p y k hy he => by
    change w1KA kb ib nc now mt sl p = _ at hy
    change y.scTcb = some (specPtr (idleTA ib 0)) at he
    rcases w1KA_cases hL hy with e | e | e | e | ⟨-, e⟩ | e | ⟨hb, e⟩
    · cases e
    · cases e
    · simp only [Fl4SpecA64.KernelObject.schedContext.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact absurd (Option.some.inj he).symm (idle_ne_rtA hL P hL.nc0)
    · cases e
    · cases e
    · cases e
    · exact (boot_sidleA hL hK (kb := kb) (now := now) (mt := mt)).f5 p y k hb he
  f6 := fun sl' => by
    have key : ∀ a, specCapAtA (w1SA kb ib nc now mt sl) sl' = some a → NoIdleCapV (w1MA ib nc) nc a := by
      intro a h
      obtain ⟨o, ho, hc⟩ := specCapAtA_of_capOf h
      change w1KA kb ib nc now mt sl sl'.1 = some o at ho
      rcases w1KA_cases hL ho with rfl | rfl | rfl | rfl | ⟨-, rfl⟩ | rfl | ⟨hb, -⟩
      · simp only [Fl4SpecA64.capOf, rootCsA] at hc
        split_ifs at hc
        have e := Option.some.inj hc
        rw [← e]
        exact capOf_noIdleA hL hK P _
      · rcases rootTcbA_cap hc with rfl | rfl | rfl | rfl
        · exact NoIdleCapV.null
        all_goals
          refine ⟨fun c hc e => ?_, fun b e => ?_, fun _ _ _ e => ?_⟩ <;>
          first
          | (cases e; done)
          | (simp [rtCapA, absCapA] at e; done)
      · simp [Fl4SpecA64.capOf] at hc
      · simp [Fl4SpecA64.capOf] at hc
      · simp [Fl4SpecA64.capOf] at hc
      · simp [Fl4SpecA64.capOf] at hc
      · have := bootKA_null hL hK hb hc
        rw [this]
        exact NoIdleCapV.null
    exact ⟨fun c hc e => (key _ e).1 c hc rfl, fun b e => (key _ e).2.1 b rfl, fun a e => (key _ e).2.2⟩
  f7 := fun y k hy => by
    have e := w1KA_sc0 (kb := kb) (now := now) (mt := mt) (sl := sl) hL
    have hy' : w1KA kb ib nc now mt sl Fl4SpecA64.idleScPtr = some (.schedContext y k) := hy
    rw [e] at hy'
    injection hy' with h1
    injection h1 with h2
    subst h2
    exact ⟨rfl, BitVec.le_refl now.bv⟩
  idleSlot := fun c hc => by
    have e : (w1SA kb ib nc now mt sl).kheap (specPtr (idleTA ib c)) = some (.tcb _) := w1KA_idle hL P hc
    rw [show (w1MA ib nc).idleThreadOf c = specPtr (idleTA ib c) from rfl, vtCapA_tcbI e]; rfl
  idleBound := fun c hc => by
    have e : (w1SA kb ib nc now mt sl).kheap (specPtr (idleTA ib c)) = some (.tcb _) := w1KA_idle hL P hc
    rw [show (w1MA ib nc).idleThreadOf c = specPtr (idleTA ib c) from rfl, vcpuOfA_tcbI e]; rfl

/-- (record edit #8) No SC of `w1` has a reply. -/
theorem w1_actRepA : ActRepA (w1SA kb ib nc now mt sl) := fun p y k hy hr => by
  refine absurd ?_ hr
  change w1KA kb ib nc now mt sl p = _ at hy
  rcases w1KA_cases hL hy with e | e | e | e | ⟨-, e⟩ | e | ⟨hb, e⟩
  · cases e
  · cases e
  · cases e; rfl
  · cases e
  · cases e
  · cases e
  · exact Classical.byContradiction fun h => h ((by
      unfold bootKA at hb
      split_ifs at hb <;> cases hb <;> rfl))

/-- **F1–F2 at `w1`**: the pending `switchThread` target is the root TCB, the current thread is core 0's idle thread. -/
theorem w1_sactA : SActA (w1SA kb ib nc now mt sl) where
  f1 := fun u h => by
    change Fl4SpecA64.SchedulerAction.switchThread (specPtr (bwv RTb)) = .switchThread u at h
    injection h with h
    subst h
    exact ⟨fun e => idle_ne_rtA hL P hL.nc0 e.symm, fun e => idle_ne_rtA hL P hL.nc0 e.symm⟩
  f2 := ⟨_, w1KA_idle hL P hL.nc0, Or.inr (Or.inr (Or.inr rfl))⟩

end w1

end

end Fl4ProofsA64.P3
