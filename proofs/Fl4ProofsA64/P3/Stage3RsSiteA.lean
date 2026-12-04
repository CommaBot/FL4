/-
P3 (aarch64, A64-P3 Stage-3 T3 item G3, part 5): **the `RsSiteA` producer** (the restart-site bundle every
cap-invoking arm takes), from the record at a decode site.

`RsSiteA.vs` (and `JEntA.restartA`'s `hvs`) are stated over the installed pools and reachable tables `utVsPtA`
(approved merged-statement narrowing, Architect 01:08Z: over P1's whole table set `Pp ∪ Tb` they were not derivable,
`Tb` being placed only on `Z.S1`); here they follow from the record's `vsOk` (`.al`, `.om`: an `Ω` word is off every
TCB).

* `JStage3A.rsVsA` (`vs`), `JStage3A.rsVcA` (`vc`: the VCPU words are `Ω` words, off the current TCB);
* **`JStage3A.rsSiteA`**: `RsSiteA` from the record, the decode site's lookup results (`ext`, `src`, `SlotCov` of the
  invoked slot) and the syscall-entry facts of G4 (`L.actionW s = 0`, `running`, `cur`).

Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3DecExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section rows
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- An `Ω` word is not the current thread's `STATE` word. -/
theorem JStage3A.omega_ne_stA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {b : U64} (hb : b ∈ H.omega) : b ≠ stA (L.curW s) := by
  have q := J.sq
  intro e
  exact out_ne_field (q.omega _ hb) q.curT (q.tcbs _ q.curT) (K := 3328#u64) (by simp) (by rw [e, stA_eq] <;> rfl)

/-- **`RsSiteA.vs`** from `vsOk`. -/
theorem JStage3A.rsVsA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s) :=
  fun b hb => ⟨J.vsOk.al b hb, J.omega_ne_stA (J.vsOk.om b hb)⟩

/-- **`RsSiteA.vc`**: a VCPU's `TCB` / `RUN_CALLER` word is not the current thread's `STATE` word. -/
theorem JStage3A.rsVcA {R : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m) :
    ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64 := by
  obtain ⟨_, _, _, _, arm, -⟩ := J.j7
  intro v hv
  have W := vcWords_ofHA J.sys.ent.heap (arm.vh v hv)
  have w0 := (W 0#u64 (by simp) (by simp)).2.1
  rw [wa_zeroVcA] at w0
  exact ⟨fun e => J.omega_ne_stA w0 e.symm,
    fun e => J.omega_ne_stA (W 24#u64 (by simp) (by simp)).2.1 e.symm⟩

/-- **`RsSiteA` at a decode site** (module docstring). -/
theorem JStage3A.rsSiteA {R : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hsrc : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hact : L.actionW s = 0#u64) (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64) :
    RsSiteA (L := L) Z H OS Ac Pp Tb Lv s where
  pl := ⟨H.replies, H.ntfns, extra, slot, J.sysPlace hext hsrc hcov⟩
  sym := J.symL
  run := hrun
  cur := ⟨hcur.1, hcur.2, J.curSc_act hact hcur.2⟩
  vs := J.rsVsA
  vc := J.rsVcA
  sub := J.j5.2.1

end rows

end

end Fl4ProofsA64.P3
