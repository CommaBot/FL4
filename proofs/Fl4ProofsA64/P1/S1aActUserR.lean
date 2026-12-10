import Fl4ProofsA64.P1.S1aActExit
import Fl4ProofsA64.P1.S1aEntrySysUnkA
import Fl4ProofsA64.P1.S1aActUnkX

/-!
P1 (aarch64, Wave 31 slot 5): **writes to the current thread's saved registers keep the entry state** (leaf).

`S1aExitState.user` (`S1aActExit`) is a user step on frame memory only. Real user execution followed by a trap also changes the register words saved in the
current thread's TCB (`tcb::REGS`, indices `reg::*` below `reg::COUNT = 37`). **`UserRegs st s s'`**: `s'` is reached from `s` by finitely many `set_reg` of the
current thread at indices `r < 37`, with any values. **`S1aEntryState.userRegs`**: an entry state stays an entry state (same `extra`, `slot`), the current
thread is unchanged, and only those register words changed. The chain, `DelIn` and `SysPlace` are kept by `curreg_set.chainD`, `CurRun`, `idle ≠ cur` and [J]
`RunVcpuInv` by `curreg_set.keep`, `UserOK` by the kept kernel-state base.

**The world model [W]** (an assumption about runs, used as the `UserRegs` argument of `S1aRunK.next`): "user execution plus the register save at the trap" is
a write to live frame words (`hW` of `S1aExitState.user`) followed by finitely many arbitrary writes to the current thread's saved words `r < 37`. The save
is the hand-written `user_entry` assembly of `fl4-kernel-aarch64/src/entry.S` (indices 0..33, 35, 36) and `fl4_entry`'s `FAULT_IP` write (34); neither is
extracted or goes through the `Arch` trait. The assumption is inhabited at every state (`UserRegs.refl`), so adding it to `S1aRunK.next` empties no run.

**Not covered**: a trap from `TS_RUNNING_VM`, which saves into the *guest* TCB, not the current thread's; writes to the lazily switched FPU area; the
satisfiability of an entry's per-run premise at arbitrary register values. `UserRegs` is a state equality of `set_reg` sequences; the converse of its
`WritesIn` consequence is not proved (`WritesIn` does not determine the state). No `[S]`; no new premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq U Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

/-- **Finitely many writes to the current thread's saved registers** ([W], module docstring). -/
inductive UserRegs {S : Type _} (st : machine.Store S) [L : LawfulStore st] : S → S → Prop
  | refl (s : S) : UserRegs st s s
  | step {s s1 s2 : S} {r v : U64} (u : UserRegs st s s1) (hr : r.val < 37)
      (e : obj.Tcb.set_reg st (L.curW s1) s1 r v = ok s2) : UserRegs st s s2

/-- **Register writes keep the entry state** (module docstring). -/
theorem S1aEntryState.userRegs {s s' : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (u : UserRegs st s s') :
    S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s' ∧
      L.curW s' = L.curW s ∧
      WritesIn st s s' (fun b => ∃ r : U64, r.val < 37 ∧ b = regA (L.curW s) r) := by
  induction u with
  | refl => exact ⟨E, rfl, WritesIn.refl _ _⟩
  | @step s1 s2 r v _ hr e ih =>
    obtain ⟨⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩, hc, w⟩ := ih
    have q := D.ch.blk.1.choose_spec.choose_spec
    have ht : TcbAddr (L.curW s1) := q.tcbs _ q.curT
    have hr' : r.val < 384 := by omega
    have h := spec_of_eq (WP.spec_and (WP.spec_and (curreg_set.chainD r v hr' D Pz)
      (curreg_set.keep r v hr' D.ch.blk)) (obj.Tcb.set_reg.wrK s1 _ r v ht hr')) e
    obtain ⟨⟨⟨Ub', -, D', Pz'⟩, k, hrv⟩, K', hK, e2⟩ := h
    have hk : L.ksb s2 = L.ksb s1 := by rw [e2]; exact L.ksb_wr _ _ _
    refine ⟨⟨⟨Ac, Ub', D'⟩, Pz', hU.ksb hk, hC.of_keep k, by rw [k.1, k.2.1]; exact ni, hrv hRV⟩,
      by rw [k.1, hc], ?_⟩
    obtain ⟨K0, hK0, eK⟩ := regA_eq ht hr'
    have eK' : K0 = K' := UScalar.eq_of_val_eq (by rw [hK0, hK])
    have w1 : WritesIn st s1 s2 (· = regA (L.curW s1) r) := by
      rw [e2, eK, eK']; exact writesIn_wr (field_aligned ht (by omega) (by omega))
    refine (w.trans w1).mono fun b hb => hb.elim id fun eb => ⟨r, hr, ?_⟩
    rw [eb, hc]

end Fl4ProofsA64.P1.W7.R.ST
