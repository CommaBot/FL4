/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 3; Architect ruling 03:42Z): **`SlotTy` across a transfer**
(reused by stage 2's c4).

* **`objects.derive_cap.ty`**: `derive_cap` returns its argument, `Null`, `Domain` or a frame cap, at any state.
* **`capTy_triv`**: `Null`, `Domain`, frame and untyped caps are `CapTy` (no clause reads them).
* **`SlotOK.capTy`** / **`SlotOK.ofCap`**: `SlotOK`'s cap clause is `CapTy` of the slot's `capA`.
* **`SlotTy.ofXfer`**: `SlotTy` from a transfer's slot fact (MdbXferQ's `XferSlots`): a kept slot keeps its cap; the
  destination holds a derived copy (`derive_cap.ty`); the source is the same or an untyped with a moved index
  (`FullA`); the link words of every slot from the end state's MDB (`MdbS.lnk`).
* **`ipc.do_ipc_transfer.xjT`**: MdbXferQ's `do_ipc_transfer.xjS` with `SlotTy` at its end.

Named premises: [P] `P0.ArchTotal` (`xjT`). No new one.
-/
import Fl4ProofsA64.P1.S1aCSchedCtlD
import Fl4ProofsA64.P1.MdbSendQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

set_option hygiene false in
/-- An `Ok` result of `derive_cap`. -/
local macro "ty_ok" : tactic => `(tactic| (
  refine (WP.spec_ok _).2 fun nc h => ?_
  cases h
  simp [isFrA]))

set_option maxHeartbeats 1000000 in
/-- **`derive_cap` returns its argument, `Null`, `Domain` or a frame cap** (any state). -/
theorem objects.derive_cap.ty (s : S) (slot : U64) (c : capability.Cap) :
    objects.derive_cap st s slot c ⦃ r => ∀ nc, r = .Ok nc →
      nc = c ∨ nc = .Null ∨ nc = .Domain ∨ isFrA nc = true ⦄ := by
  have hS : P0.StoreTotal st := L.total
  cases c
  case Untyped p b i d =>
    simp only [objects.derive_cap]
    refine WP.spec_bind (P0.cdt.ensure_no_children.p0 st s slot hS) fun r _ => ?_
    rcases r with _ | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      ty_ok
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
      first
      | exact (WP.spec_ok _).2 fun nc h => (by cases h)
      | (simp only [WP.spec_ok]; intro nc h; cases h)
  case PageTable p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      ty_ok
  case PageDirectory p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      ty_ok
  case Pdpt p m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      ty_ok
  case Pml4 p m a =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      ty_ok
  case Ept p l m a v =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      ty_ok
  case HighVSpace p m a =>
    cases m
    · simp only [objects.derive_cap, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 fun nc h => (by cases h)
    · simp only [objects.derive_cap, ↓reduceIte]
      ty_ok
  all_goals (simp only [objects.derive_cap]; ty_ok)

/-- **`Null`, `Domain`, frame and untyped caps are `CapTy`.** -/
theorem capTy_triv {T Ω Sg Rp Nt : Set U64} {c : capability.Cap}
    (h : c = .Null ∨ c = .Domain ∨ isFrA c = true ∨ isUtA c = true) : CapTy T Ω Sg H Rp Nt OS c := by
  rcases h with rfl | rfl | h | h
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp_all
  · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp_all
  · cases c <;> simp [isFrA] at h
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp_all
  · cases c <;> simp [isUtA] at h
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp_all

section slot
variable {T Ω Sg Rp Nt : Set U64}

/-- `SlotOK`'s cap clause at the slot's `capA`. -/
theorem SlotOK.capTy {s : S} {x : U64} (h : SlotOK st T Ω Sg H Rp Nt OS s x) :
    CapTy T Ω Sg H Rp Nt OS (capA st s x) :=
  h.1 _ (CapRt.decode_eq _ _)

theorem SlotOK.ofCap {s : S} {x : U64} (hc : CapTy T Ω Sg H Rp Nt OS (capA st s x))
    (hl : LinkOK OS (L.mem s (wa x 16#u64))) (hn : NextOK OS (L.mem s (wa x 24#u64))) :
    SlotOK st T Ω Sg H Rp Nt OS s x :=
  ⟨fun c e => by
    have e' := okinj ((CapRt.decode_eq _ _).symm.trans e)
    subst e'
    exact hc, hl, hn⟩

/-- **`SlotTy` from a transfer's slot fact** (module docstring). -/
theorem SlotTy.ofXfer {s s' : S} (hO : OSOK T Ω Sg OS) (hT : SlotTy st T Ω Sg H Rp Nt OS s)
    (hm : MdbS st OS s') (X : XferSlots st OS s s') : SlotTy st T Ω Sg H Rp Nt OS s' := by
  have cap : ∀ z ∈ OS, CapTy T Ω Sg H Rp Nt OS (capA st s' z) := by
    intro z hz
    rcases X with same | ⟨src, hs, dest, hd, -, -, ⟨q, c, der, new⟩, turned, others⟩
    · rw [same z hz]; exact (hT z hz).capTy
    · by_cases e1 : z = dest
      · subst e1
        rw [new]
        have D := objects.derive_cap.ty (st := st) q src (capA st s src)
        rw [der] at D
        rcases (WP.spec_ok _).1 D c rfl with e | h
        · rw [e]; exact (hT src hs).capTy
        · exact capTy_triv (by rcases h with h | h | h <;> simp [h])
      · by_cases e2 : z = src
        · subst e2
          rcases turned with e | ⟨p, b, i, e, i1, -, hd', -⟩
          · rw [e]; exact (hT z hz).capTy
          · rw [hd']; exact capTy_triv (Or.inr (Or.inr (Or.inr rfl)))
        · rw [others z hz e2 e1]; exact (hT z hz).capTy
  intro z hz
  obtain ⟨l1, l2⟩ := hm.lnk hO hz
  refine SlotOK.ofCap (cap z hz) ?_ fun n e => ?_
  · by_cases e : L.mem s' (wa z 16#u64) = 0#u64
    · exact Or.inl e
    · exact Or.inr (l1 e)
  · have e' : sxF (L.mem s' (wa z 24#u64)) = n := okinj ((sext48_eq _).symm.trans e)
    subst e'
    by_cases e0 : NxA st s' z = 0#u64
    · exact Or.inl e0
    · exact Or.inr (l2 e0)

end slot

set_option maxHeartbeats 4000000 in
/-- **`do_ipc_transfer` with the carry, the slot fact and `SlotTy` at its end** (module docstring). -/
theorem ipc.do_ipc_transfer.xjT (hA : P0.ArchTotal ar) {Xq Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hks : HeapKsOff H (L.ksb s))
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XJX st H Cs OS ia ie Ac Xq s s' ∧ XC st OS Vc s s' ∧ XV st H OS Vc s s' ∧ XferSlots st OS s s' ∧
        SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s' ⦄ :=
  WP.spec_mono (ipc.do_ipc_transfer.xjS (Vc := Vc) hA a P hSA hTS hks hvr B Y hbk hs hr) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, SlotTy.ofXfer P.os P.ty h.1.sys.sys.stz.1.1.mdbS h.2.2.2⟩

end Fl4ProofsA64.P1.W7.R.ST
