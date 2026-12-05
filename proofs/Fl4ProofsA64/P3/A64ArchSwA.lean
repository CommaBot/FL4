/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 1): **the root log of the model arch and `execIdle`.**

`ArchSwFA` (`P3/ScArchSwA`) asks the arch for a per-core view of the hardware roots (`roots`), a relation `rootWrites`
saying that a step wrote an ordered list of root writes, and two refinement facts about FL4's own `set_kernel_vm_root` /
`set_vm_root`. This module gives `roots` / `rootWrites` for the model arch `witArA` (`P3/A64Wit2ArchA`), whose state
logs the raw arguments of `set_vspace`, `set_high_vspace` and `set_stage2_vspace`:

* decoders (`decAsid`, `decRoot`, `decHigh`, `decS2`): a raw `(pointer, asid)` pair is the spec's root
  `⟨specPtr pointer, asid⟩` (`asid = 0` is `none`); a zero pointer is no high window, a zero ASID no Stage-2 root;
* `witView a`: the Stage-1 / high-window / Stage-2 view of core 0; `witRoots a c` is that view for core 0 and a constant for
  every other core (the model has one core: `c ≠ 0` is only constrained by `rootFrame`'s frame clause);
* `witRootWrites`: `rootWrites` is defined as `rootFrame`'s conclusion, so `rootFrame` is immediate;
* `skvr_res`: what `set_kernel_vm_root` does to the model, exactly (high window cleared, Stage-1 root = the kernel root
  word, ASID 0);
* `witExecIdle`: `ArchSwFA.execIdle` at core 0, given [J] `hk`: the kernel root word names the spec's global VSpace
  (`specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace`; F4 puts this fact in the record, until then it is a
  parameter, not a premise of any top).

Named premises: [J] `hk` (F4). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64Wit2ArchA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

/-! ## The view -/

/-- A raw ASID word as the spec's: `0` is none. -/
def decAsid (i : U64) : Option Asid := if i = 0#u64 then none else some (asidOfA i)

/-- A raw `(root pointer, asid)` pair as the spec's hardware root. -/
def decRoot (r i : U64) : HwRootA := ⟨specPtr r, decAsid i⟩

/-- A raw high-window pair: a zero pointer or ASID is no window. -/
def decHigh (p i : U64) : Option (ObjRef × Asid) := if p = 0#u64 then none else (decAsid i).map fun x => (specPtr p, x)

/-- A raw Stage-2 pair: a zero ASID is no root. -/
def decS2 (r i : U64) : Option HwRootA := if i = 0#u64 then none else some (decRoot r i)

/-- The view of core 0. -/
def witView (a : WA) : RootViewA := ⟨decRoot a.s1.1 a.s1.2, decHigh a.hi.1 a.hi.2, decS2 a.s2.1 a.s2.2⟩

/-- The constant view of every other core. -/
def witView0 : RootViewA := ⟨⟨0, none⟩, none, none⟩

/-- `ArchSwFA.roots` of the model. -/
def witRoots (a : WA) (c : Nat) : RootViewA := if c = 0 then witView a else witView0

/-- `ArchSwFA.rootWrites` of the model: the frame conclusion of `rootFrame`. -/
def witRootWrites (a a' : WA) (c : Nat) (W : List RootWriteA) : Prop :=
  witRoots a' c = W.foldl RootViewA.write (witRoots a c) ∧ ∀ d, d ≠ c → witRoots a' d = witRoots a d

theorem witRootFrame : ∀ a a' c W, witRootWrites a a' c W →
    witRoots a' c = W.foldl RootViewA.write (witRoots a c) ∧ ∀ d, d ≠ c → witRoots a' d = witRoots a d :=
  fun _ _ _ _ h => h

/-- Writes that leave core 0's view alone keep every core's. -/
theorem witRoots_ne {a a' : WA} {d : Nat} (hd : d ≠ 0) : witRoots a' d = witRoots a d := by
  simp [witRoots, hd]

theorem witRoots_zero (a : WA) : witRoots a 0 = witView a := by simp [witRoots]

/-- A step that moves core 0's view as the writes say. -/
theorem witRootWrites_of {a a' : WA} {W : List RootWriteA} (h : witView a' = W.foldl RootViewA.write (witView a)) :
    witRootWrites a a' 0 W := ⟨by rw [witRoots_zero, witRoots_zero]; exact h, fun _ hd => by simp [witRoots, hd]⟩

/-! ## The model's operations on the log -/

theorem ar1_setHigh (a : WA) (r i : U64) : AR1.set_high_vspace a r i = ok { a with hi := (r, i) } := rfl

theorem ar1_setVspace (a : WA) (r i : U64) :
    AR1.set_vspace a r i = ok (if r = a.s1.1 ∧ i = a.s1.2 then a else { a with s1 := (r, i), hi := (0#u64, 0#u64) }) := rfl

theorem ar1_setStage2 (a : WA) (r i : U64) : AR1.set_stage2_vspace a r i = ok { a with s2 := (r, i) } := rfl

/-- `set_vspace` after a cleared high window. -/
theorem ar1_setVspace_hi0 (a : WA) (r i : U64) :
    AR1.set_vspace { a with hi := (0#u64, 0#u64) } r i = ok { a with hi := (0#u64, 0#u64), s1 := (r, i) } := by
  rw [ar1_setVspace]
  by_cases h : r = a.s1.1 ∧ i = a.s1.2
  · rw [if_pos h]
    obtain ⟨ms, dl, dlO, ⟨r0, i0⟩, hi, s2, fpu, vcpu⟩ := a
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [if_neg h]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **What `set_kernel_vm_root` does to the model** (module docstring). -/
theorem skvr_res (s : S) (a : WA) :
    vspace.set_kernel_vm_root st AR1 s a =
      ok (s, { a with hi := (0#u64, 0#u64), s1 := (L.mem s (krA (st := st) s), 0#u64) }) := by
  unfold vspace.set_kernel_vm_root vspace.kernel_root obj.ks_get
  simp only [L.ks_base_eq, L.read_eq, bind_ok, lift]
  rw [ar1_setHigh, bind_ok, ar1_setVspace_hi0]
  simp only [bind_ok]
  rfl

/-- **`ArchSwFA.execIdle` at core 0**, given the kernel-root tie `hk` (module docstring). -/
theorem witExecIdle {σ : State Unit} {s : S} {a : WA}
    (hk : specPtr (L.mem s (krA (st := st) s)) = σ.archState.armUsGlobalVspace) :
    vspace.set_kernel_vm_root st AR1 s a ⦃ r => r.1 = s ∧ witRootWrites a r.2 0 (kernelRootWritesA σ) ⦄ := by
  rw [skvr_res]
  refine (WP.spec_ok _).2 ⟨rfl, witRootWrites_of ?_⟩
  rw [kernelRoot_viewA]
  simp [witView, decRoot, decAsid, decHigh, decS2, globalRootA, hk]

end

end

end Fl4ProofsA64.P3.Wit2
