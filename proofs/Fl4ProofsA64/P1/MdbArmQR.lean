/-
P1 (aarch64, gen 138): **`ArmQI` on the arms that write nothing** (§141 route table, "rejected caps: state
unchanged"; crates/fl4-core/src/syscall.rs `decode_invocation`).

* **`ArmQI.refl`**: at the decode's own state every `ArmQI` conjunct is the decode state's (`SysL`, `SymL`, the entry
  record's `BlkOK`, and `VcCap` / `PoolOff` / `PoolNamed` / `PoolIdx` as implications at the same state).
* **`syscall.decode_invocation.rej_eq`**: a `Null`, `Zombie`, or send-less `Endpoint` / `Notification` cap returns
  the state unchanged (MdbLiveX's `rej_sysL` traversal, its post the state itself); top
  **`syscall.decode_invocation.rej_armQI`** (and `rej_armQ`).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.refl`** post MdbPoolA's `ArmQIAt` (the same
facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved, and that name is now its
`ArmQIAt.toQI` projection (statement unchanged).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbCnArmQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-- (gen 147, ruling (a)) **`ArmQI.refl` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here, `ArmQI.refl`
its projection). -/
theorem ArmQIAt.refl {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) :
    ArmQIAt st H Cs OS Vc ia ie s s :=
  ⟨B, Y, ⟨Ac, hb⟩, id, id, id, fun _ h => h, fun _ _ h => h, ArmVs.refl s⟩

/-- **`ArmQI` at the decode's own state** (module docstring). -/
theorem ArmQI.refl {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) :
    ArmQI st H Cs OS Vc ia ie s s :=
  (ArmQIAt.refl B Y hb).toQI

/-- **The rejected caps return the state unchanged** (module docstring). -/
theorem syscall.decode_invocation.rej_eq {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hc : cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
      ∃ p b r, cap = .Notification p b false r)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ => s' = s ⦄ := by
  rcases hc with rfl | ⟨p, t, n, rfl⟩ | ⟨p, b, r, g, gr, rfl⟩ | ⟨p, b, r, rfl⟩ <;>
  · unfold syscall.decode_invocation
    step with sched.cur_thread.spec as ⟨ct, _⟩
    try simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | exact (show s = s from rfl)
      | (refine (WP.spec_ok _).mpr ?_; exact (show s = s from rfl))

/-- **The rejected caps to `ArmQI`** (module docstring). -/
theorem syscall.decode_invocation.rej_armQI {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hc : cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
      ∃ p b r, cap = .Notification p b false r)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.rej_eq hc a lbl len blk call don fp buf) fun ⟨_, s', _⟩ e => by
    subst e; exact ArmQI.refl B Y D.bxi.blk

/-- `rej_armQI`'s projection to `ArmQ`. -/
theorem syscall.decode_invocation.rej_armQ {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (hc : cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
      ∃ p b r, cap = .Notification p b false r)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ArmQ st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.rej_armQI D hc B Y a lbl len blk call don fp buf) fun _ h => h.q

end ST
end R
end W7

end

end Fl4ProofsA64.P1
