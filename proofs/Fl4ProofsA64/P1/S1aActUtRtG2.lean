import Fl4ProofsA64.P1.S1aActUtRtG2A
import Fl4ProofsA64.P1.S1aActUtRtG1

/-!
P1 (aarch64, Wave 36 slot 1): **the creation of a Thread (`new_type = 1`)** — the pieces `S1aActUtFam` dispatches to (second batch; the creation-end facts `UtEnd.tcbs_tcb` … `delS_tcb` are `S1aActUtRtG2A`).

For a creation record `S1aRtIn` of a RAM Retype that drops nothing (`H1 = H`) with `nt = 1` (TCB): the grown heap has `win` new TCBs in the window, inside the hole, each with seven new (Null) cap slots (`NewSl`); no SC, no reply, no VCPU, no table.
This file carries the slot typing, `SysPlace`, `VcTy` (the new TCBs' `BOUND_VCPU` and `RUN_VCPU` words are zero: a premise `hz`, the zero words of the window at the end of the decode), the chain over the grown heap and `RunVcpuInv`.

Premises: the zero words `hz` of the new TCBs' VCPU fields. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H H1 H' : Heap} {Cs OS OS1 U0 Ac : Set U64} {s s0 s1 s' q : S} {ia ie lo hi : Nat}
  {slot p sb fi aligned nt us dest off win : U64} {dev : Bool}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

section place
variable
  (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
  (hnt : nt.val = 1) (h1 : H1 = H)
include E hnt h1

/-- **A TCB creation that drops nothing keeps the kept slot set.** -/
theorem S1aRtIn.os1_tcb (hsp : SlotPlaced H OS) : OS1 = OS := by
  apply Set.Subset.antisymm
  · exact fun x h => E.creation.os x h
  · intro x hx
    obtain ⟨-, t, k, obj, low, high, -⟩ := hsp x hx
    have off := E.creation.hole t k (by rw [h1]; exact obj)
    refine E.creation.kin x hx ?_
    generalize (2 : Nat) ^ k.bits = K at off high
    omega

/-- An object of the grown heap is an old one, or a new TCB of the window. -/
theorem S1aRtIn.new_tcb {t : U64} {k : HKind} (h : H' t = some k) :
    H t = some k ∨ (k = .tcb ∧ dev = false ∧ ∃ j, j < win.val ∧ t = bjA aligned (zA nt.val us) j) := by
  rcases E.creation.ex t k h with old | ⟨hd, j, hj, rfl, new⟩
  · exact Or.inl (by rw [← h1]; exact old)
  rw [hnt] at new
  have : HKind.tcb = k := Option.some.inj (by simpa [newKind] using new)
  exact Or.inr ⟨this.symm, hd, j, hj, rfl⟩

theorem S1aRtIn.replies_tcb : H'.replies = H.replies := by
  ext t
  constructor
  · intro h
    rcases E.new_tcb hnt h1 h with old | ⟨e, -⟩
    · exact old
    · cases e
  · exact E.grow_en h1

theorem S1aRtIn.slotW_tcb {x : U64} (h : W7.SlotW H.tcbs H.omega H.frame x) :
    W7.SlotW H'.tcbs H'.omega H'.frame x := by
  refine ⟨h.1, fun o a b => ?_⟩
  rcases h.2 o a b with ⟨t, ht, K, hK, e⟩ | g
  · exact Or.inl ⟨t, E.creation.grow t .tcb (by rw [h1]; exact ht), K, hK, e⟩
  · exact Or.inr ⟨E.omega_en h1 g.1, fun f => g.2 (E.frame_en h1 g.1 f)⟩

end place


section sigs
variable {Vc Uq Ub Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **Every slot is typed over the grown heap at the end state** (a TCB creation; the new TCBs' seven slots are `Null`; as `slotTy_sc`). -/
theorem S1aRtIn.slotTy_tcb (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) :
    SlotTy st H'.tcbs H'.omega H'.frame H' H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q := by
  sorry

/-- **`SysPlace` over the grown heap after a TCB creation, when the source Untyped lies in the kernel window** (as `sysPlace_sc`; `win`: the new TCBs lie in the window, `slotw`/`ext`/`src` kept). -/
theorem S1aRtIn.sysPlace_tcb
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (h1 : H1 = H) (hd : dev = false) (hsp : SlotPlaced H OS)
    (B : SysL st H' Cs (s1aRtSlots OS1 dev nt us aligned win) ia ie q) (inWin : RtWin p sb) :
    SysPlace st H' Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 dev nt us aligned win) q extra slot := by
  sorry

/-- **`s1aRtPt`/`s1aRtTb`/`s1aRtLv` are the old sets (TCB creation)** (as `s1aRtPt_sc` …). -/
theorem s1aRtPt_tcb {Pt : Set U64} (hnt : nt.val = 1) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val) :
    s1aRtPt Pt lo hi aligned nt us win = Pt := by
  sorry

theorem s1aRtTb_tcb {Pt Tb : Set U64} (hnt : nt.val = 1) (hoff : ∀ p ∈ Pt, p.val + 4096 ≤ lo ∨ hi ≤ p.val)
    (htb : Tb ⊆ Pt) : s1aRtTb Tb Pt lo hi aligned nt us win = Tb := by
  sorry

theorem s1aRtLv_tcb {Lv : U64 → Nat} (hnt : nt.val = 1) : s1aRtLv Lv aligned nt us win = Lv := by
  sorry

/-- **`VcTy` after a TCB creation without a reset, from the kept words and the zero words of the new TCBs** (as `VcTy.grow_sc`;
`hz`: the new TCBs' `BOUND_VCPU` and `RUN_VCPU` words are zero at the end state). -/
theorem VcTy.grow_tcb {U0 Ac : Set U64} {fi : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) (hr1 : H1 = H) {Vc Ub : Set U64}
    (hvty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (hvc : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hub : ∀ b ∈ Ub, b ∈ H.omega)
    (hbnd : ∀ t ∈ H.tcbs, L.mem q (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hrun : ∀ t ∈ H.tcbs, L.mem q (runVcpuA t) = L.mem s (runVcpuA t))
    (hvcw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa v o) = L.mem s (wa v o))
    (hz : ∀ j, j < win.val → L.mem q (wa (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 ∧
      L.mem q (runVcpuA (bjA aligned (zA nt.val us) j)) = 0#u64) :
    VcTy st H'.tcbs Cs H'.omega H' H'.frame H'.scs H'.scBits Vc Ub q := by
  sorry

theorem S1aRtIn.frUb_tcb {U0 Ac : Set U64} {fi : U64}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) {Uq : Set U64} (h : FrUb st Uq OS s) :
    FrUb st Uq (s1aRtSlots OS1 dev nt us aligned win) q := by
  sorry

theorem S1aRtIn.vcCap_tcb {U0 Ac : Set U64} {fi : U64}
    (E : S1aRtIn st H Cs OS U0 Ac s ia ie slot p sb fi dev extra H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hnt : nt.val = 1) {Vc : Set U64} (h : VcCap st Vc OS s) :
    VcCap st Vc (s1aRtSlots OS1 dev nt us aligned win) q := by
  sorry

end sigs

end Fl4ProofsA64.P1.W7.R.ST
