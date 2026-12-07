/-
P3 (aarch64, line `witguest`, module 1): **the guest-current world `w1g`: the state and its spec.**

`w1g` is the post-`schedule` rich world `richWS` / `richWSA` (`P3/A64WitRichStA`) with `tv` (`runningVM`, run link `vr`, no
bound VCPU) as the current thread: the root's SC moves to `tv` and the root becomes `inactive`. Five words change
(`GuestW`): core 0's `CUR_THREAD`, the root TCB's `STATE` and SC words, `tv`'s SC word and the SC's TCB word. No VCPU
word and no link word changes, so the step is a scheduler step (`SpecSchedA`, `SSzA`, `QKeepA`).

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitRichPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.G
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Wit.RP

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add
variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}
local notation "S2" => richWS c0 1 r now mt sl uw
local notation "σ2" => richWSA c0 KB IB 1 now mt sl uw
local notation "ZW" => richWZA KB IB 1

/-! ## The five words -/

/-- The words `w1g` changes. -/
def GuestW (b : U64) : Prop :=
  b.val = KBn + 223488 ∨ b.val = RTb + 3328 ∨ b.val = RTb + 3464 ∨ b.val = TVn + 3464 ∨ b.val = SCb + 24

def guestM (mem : U64 → U64) (b : U64) : U64 :=
  if b.val = KBn + 223488 then bwv TVn
  else if b.val = RTb + 3328 then 0#u64
  else if b.val = RTb + 3464 then 0#u64
  else if b.val = TVn + 3464 then bwv SCb
  else if b.val = SCb + 24 then bwv TVn
  else mem b

theorem guestM_keep {mem : U64 → U64} {b : U64} (h : ¬ GuestW b) : guestM mem b = mem b := by
  unfold GuestW at h
  unfold guestM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **The store of `w1g`.** -/
def guestS (c0 : WitMsg) (r now mt sl : U64) (uw : U64 → U64) : BS :=
  ⟨guestM (witM c0 (richFM 1 (w1M KB IB 1 r now mt sl uw))), KB, 0#u64⟩

local notation "S3" => guestS c0 r now mt sl uw

theorem mem3 {b : U64} (h : ¬ GuestW b) : bL.mem S3 b = bL.mem S2 b := guestM_keep h

theorem ksb3 : bL.ksb S3 = KB := rfl
theorem writes23 : WritesIn bst S2 S3 GuestW := ⟨rfl, rfl, fun _ _ h => mem3 h⟩
theorem nodeAt32 (c o : U64) : bL.nodeAt S3 c o = bL.nodeAt S2 c o := nodeAt_of_ksb (by rfl) c o

/-! ## The spec side -/

/-- The root TCB: `inactive`, no SC. -/
def rootTcbGA (c0 : WitMsg) : Fl4SpecA64.Tcb :=
  { witTcbRA c0 with tcbState := .inactive, tcbSchedContext := none }

/-- `tv` with the SC. -/
def tcbVmGA : Fl4SpecA64.Tcb := { tcbVmA with tcbSchedContext := some (specPtr (bwv SCb)) }

/-- The SC bound to `tv`. -/
def scGA (now sl : U64) : Fl4SpecA64.SchedContext := { rootScA now sl with scTcb := some (specPtr (bwv TVn)) }

/-- **The abstract state of `w1g`.** -/
def guestSA (c0 : WitMsg) (now mt sl : U64) (uw : U64 → U64) : Fl4SpecA64.State Unit :=
  { richWSA c0 KB IB 1 now mt sl uw with
    kheap := Function.update (Function.update (Function.update (richWSA c0 KB IB 1 now mt sl uw).kheap
        (specPtr (bwv RTb)) (some (.tcb (rootTcbGA c0)))) (specPtr (bwv TVn)) (some (.tcb tcbVmGA)))
        (specPtr (bwv SCb)) (some (.schedContext (scGA now sl) 0))
    curThread := specPtr (bwv TVn) }

local notation "σ3" => guestSA c0 now mt sl uw

/-- **The ghosts**: core 0 runs `tv`. -/
def guestZA : XSetsA :=
  { richWZA KB IB 1 with curOf := Function.update (richWZA KB IB 1).curOf 0 (specPtr (bwv TVn)) }

theorem sp_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : specPtr (bwv a) ≠ specPtr (bwv b) :=
  fun e => h (by
    have := congrArg UScalar.val (specPtr_inj e)
    rwa [bwv_val ha, bwv_val hb] at this)

theorem tv_ne_rt : specPtr (bwv TVn) ≠ specPtr (bwv RTb) := fun e => by
  have := congrArg UScalar.val (specPtr_inj e); rw [vTV, vRT] at this; omega
theorem sc_ne_rt3 : specPtr (bwv SCb) ≠ specPtr (bwv RTb) := fun e => by
  have := congrArg UScalar.val (specPtr_inj e); rw [vSC, vRT] at this; omega
theorem sc_ne_tv : specPtr (bwv SCb) ≠ specPtr (bwv TVn) := fun e => by
  have := congrArg UScalar.val (specPtr_inj e); rw [vSC, vTV] at this; omega

theorem kh3_sc : (σ3).kheap (specPtr (bwv SCb)) = some (.schedContext (scGA now sl) 0) := Function.update_self _ _ _

theorem kh3_tv : (σ3).kheap (specPtr (bwv TVn)) = some (.tcb tcbVmGA) :=
  (Function.update_of_ne sc_ne_tv.symm _ _).trans (Function.update_self _ _ _)

theorem kh3_rt : (σ3).kheap (specPtr (bwv RTb)) = some (.tcb (rootTcbGA c0)) :=
  (Function.update_of_ne sc_ne_rt3.symm _ _).trans
    ((Function.update_of_ne tv_ne_rt.symm _ _).trans (Function.update_self _ _ _))

theorem kh3_other {p : Fl4SpecA64.ObjRef} (h1 : p ≠ specPtr (bwv RTb)) (h2 : p ≠ specPtr (bwv TVn))
    (h3 : p ≠ specPtr (bwv SCb)) : (σ3).kheap p = (σ2).kheap p :=
  (Function.update_of_ne h3 _ _).trans ((Function.update_of_ne h2 _ _).trans (Function.update_of_ne h1 _ _))

theorem kh2_tv : (σ2).kheap (specPtr (bwv TVn)) = some (.tcb tcbVmA) :=
  (Function.update_of_ne tv_ne_rt _ _).trans richK_tv

theorem kh2_sc : (σ2).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA now sl) 0) :=
  (Function.update_of_ne sc_ne_rt3 _ _).trans (rich_sc_k layA layK lay1)

/-- The two heaps: equal, or one of the three changed objects. -/
theorem kh3_cases (p : Fl4SpecA64.ObjRef) :
    (σ3).kheap p = (σ2).kheap p ∨
    ((σ2).kheap p = some (.tcb (witTcbRA c0)) ∧ (σ3).kheap p = some (.tcb (rootTcbGA c0))) ∨
    ((σ2).kheap p = some (.tcb tcbVmA) ∧ (σ3).kheap p = some (.tcb tcbVmGA)) ∨
    (p = specPtr (bwv SCb) ∧ (σ2).kheap p = some (.schedContext (rootScA now sl) 0) ∧
      (σ3).kheap p = some (.schedContext (scGA now sl) 0)) := by
  by_cases h1 : p = specPtr (bwv RTb)
  · subst h1; exact Or.inr (Or.inl ⟨RP.kh_rt, kh3_rt⟩)
  by_cases h2 : p = specPtr (bwv TVn)
  · subst h2; exact Or.inr (Or.inr (Or.inl ⟨kh2_tv, kh3_tv⟩))
  by_cases h3 : p = specPtr (bwv SCb)
  · subst h3; exact Or.inr (Or.inr (Or.inr ⟨rfl, kh2_sc, kh3_sc⟩))
  exact Or.inl (kh3_other h1 h2 h3)

/-- A TCB of `σ3` comes from a TCB of `σ2`. -/
theorem kh3_back {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.Tcb} (h : (σ3).kheap p = some (.tcb y)) :
    ∃ x, (σ2).kheap p = some (.tcb x) ∧
      (y = x ∨ (x = witTcbRA c0 ∧ y = rootTcbGA c0) ∨ (x = tcbVmA ∧ y = tcbVmGA)) := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
    e | ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, -, b⟩
  · exact ⟨y, e ▸ h, Or.inl rfl⟩
  · rw [b] at h; cases h; exact ⟨_, a, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [b] at h; cases h; exact ⟨_, a, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [b] at h; cases h

/-- An object that is neither a TCB nor a scheduling context is unchanged. -/
theorem kh3_obj {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (ht : ∀ x, ko ≠ .tcb x)
    (hs : ∀ y k, ko ≠ .schedContext y k) : (σ3).kheap p = some ko ↔ (σ2).kheap p = some ko := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
    e | ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, a, b⟩
  · rw [e]
  all_goals
    rw [a, b]
    constructor <;> intro h <;> first
      | exact absurd (Option.some.inj h).symm (ht _)
      | exact absurd (Option.some.inj h).symm (hs _ _)

/-- The caps of every spec slot are kept. -/
theorem capAt3 (c : Fl4SpecA64.CslotPtr) : specCapAtA σ3 c = specCapAtA σ2 c := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) c.1 with
    e | ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, a, b⟩
  · unfold specCapAtA; rw [e]
  all_goals (unfold specCapAtA; rw [a, b]; try rfl)

theorem specSched3 : SpecSchedA σ2 σ3 where
  kh p := by
    rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
      e | ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, a, b⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨_, _, a, b, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, _, a, b, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, _, a, b, Or.inl ⟨_, _, _, _, rfl, rfl⟩⟩)
  irqS := rfl
  irqN := rfl
  asid := rfl
  vcur := rfl
  cdt := rfl
  orig := rfl

/-- An SC of `σ3` is `σ2`'s, or the moved one. -/
theorem kh3_sc_back {p : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.SchedContext} {k : Nat}
    (h : (σ3).kheap p = some (.schedContext y k)) :
    ∃ x, (σ2).kheap p = some (.schedContext x k) ∧ y.scRefills = x.scRefills ∧ y.scReplies = x.scReplies := by
  rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
    e | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, a, b⟩
  · exact ⟨y, e ▸ h, rfl, rfl⟩
  · rw [b] at h; cases h
  · rw [b] at h; cases h
  · rw [b] at h; cases h; exact ⟨_, a, rfl, rfl⟩

theorem ssz3 : SSzA σ2 σ3 := fun _ _ _ h => let ⟨x, hx, _⟩ := kh3_sc_back h; ⟨x, hx⟩

theorem qkeep3 : QKeepA σ2 σ3 where
  prio t y h := by
    obtain ⟨x, hx, c⟩ := kh3_back h
    refine ⟨x, hx, ?_⟩
    rcases c with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  ep p x h := ⟨x, (kh3_obj (fun _ e => by cases e) (fun _ _ e => by cases e)).1 h, List.Sublist.refl _⟩
  ntfn p x h := ⟨x, (kh3_obj (fun _ e => by cases e) (fun _ _ e => by cases e)).1 h, List.Sublist.refl _⟩
  sc p y k h := by
    obtain ⟨x, hx, e1, e2⟩ := kh3_sc_back h
    refine ⟨x, k, hx, fun hne => ⟨e2 ▸ hne, fun ha => ?_⟩⟩
    unfold Fl4SpecA64.scActive at ha ⊢
    rcases kh3_cases (c0 := c0) (now := now) (mt := mt) (sl := sl) (uw := uw) p with
      e | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, a, b⟩
    · rw [e, hx] at h; cases h; exact ha
    · rw [b] at h; cases h
    · rw [b] at h; cases h
    · rw [b] at h; cases h; rw [a] at hx; cases hx; exact ha
  rt p y h := ⟨y, (kh3_obj (fun _ e => by cases e) (fun _ _ e => by cases e)).1 h, id⟩
  dom := DomKeepA.ofKey rfl

end

end Fl4ProofsA64.P3.Wit.G
