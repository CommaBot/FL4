-- GENERATED from Fl4Proofs/P2/AccessIoMv.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.move` for the accepted I/O port path (line p2io)

`io_move`: an accepted run of `syscall.handle_ioport_local` passes `StepOK` at
every write (the run on `mguard st (StepOK …)` ends as the real one). The
IoPort chain (`AccessIoDec` … `AccessIoEnt`) is stated for any store answering
as `st` on given words (`GRd` / `GWr`, `P2/GSt.lean`) with the two `STATE`
writes of the current thread (`RESTART`, `RUNNING`) a hypothesis of their own
(`IoSW`). Here it runs on p2sl's checked store `gd st IoRS (PW …)`
(`P2/MoveSl.lean`):

* `safe_notDecW` / `wall_safe`: a word no owner depends on (`SafeW`) decides
  nothing (`¬ DecW`), so `PW` lets every state write it with any value;
* `IoPre.mvWr`: the words an accepted run writes besides `STATE` (the node's,
  the current thread's registers, the current SC's ring and `CONSUMED`) are
  such words (`IoWr` for `WAll PW`);
* `IoPre.mvSW`: the current thread is `Safe0` (homed here, `RUNNING` or
  `RESTART`, so not queued), and `RESTART` / `RUNNING` are not queued states:
  `PW` allows both `STATE` writes in every state (`IoSW`);
* `io_acc_gd`: the accepted run on `gd` ends as the real run (`guard_ent`);
* `io_move`: by `run_gd_mguard`; `io_pathObl_mv`: `io_pathObl` with `hmv`
  discharged.

Premises: `RegionOK` [J], `UserOK` [J], `IoLayA` [J] of the layout; `IoPre`'s;
`hp` [P] (`IsProgOn`: the body is the tree `p` on the stores narrowing `st` from the entry
states and their alternatives); `hmA` [J]: `ko`'s memory `m0`
agrees with the entry state on every TCB's `AFFINITY` (gate-owned, as p2sl's
`move_of_gd`).

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoStep  -- a64: x86_64 P2.AccessIoObl
import Fl4ProofsA64.P2.MoveSl
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK fld oAFFINITY oSTATE GateField TimerField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A} {number : I64} {p : SProg (Bool)}

/-- **A word no owner depends on decides nothing** (`DecW` is `Dec` and the threads'
`STATE` words). -/
theorem safe_notDecW (hK : RegionOK K) (hA : IoLayA K) {b : U64} (h : SafeW K b) : ¬ OwnMap.DecW K b := by
  rintro (⟨t, off, ht, ho, rfl⟩ | hs | hn | ⟨q, x, hx, e⟩)
  · rcases ho with e | e | e | e | e
    · exact h.notDec hK hA (Or.inr (Or.inl ⟨t, off, ht, Or.inl e, rfl⟩))
    · subst e; exact h.notSt hK hA ht (fld_state t)
    · exact h.notDec hK hA (Or.inr (Or.inl ⟨t, off, ht, Or.inr (Or.inl e), rfl⟩))
    · exact h.notDec hK hA (Or.inr (Or.inl ⟨t, off, ht, Or.inr (Or.inr (Or.inr (Or.inl e))), rfl⟩))
    · exact h.notDec hK hA (Or.inr (Or.inl ⟨t, off, ht, Or.inr (Or.inr (Or.inr (Or.inr e))), rfl⟩))
  · exact h.notDec hK hA (Or.inl hs)
  · exact h.notDec hK hA (Or.inr (Or.inr (Or.inl hn)))
  · exact h.notDec hK hA (Or.inr (Or.inr (Or.inr ⟨q, x, hx, e⟩)))

/-- An aligned word no owner depends on: `PW` lets every state write it. -/
theorem wall_safe (hK : RegionOK K) (hA : IoLayA K) {c : U64} {lk : U64 → Prop} {m : U64 → U64} {b : U64}
    (ha : Aligned b) (h : SafeW K b) : WAll (OwnMap.PW (L := L) K c lk m) b :=
  OwnMap.wall_nondec ha (safe_notDecW hK hA h)

section
variable {s : S} (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
include P

/-- **The accepted run's writes besides `STATE`** are `PW`-writes in every state. -/
theorem IoPre.mvWr (hK : RegionOK K) (hA : IoLayA K) {c : U64} {lk : U64 → Prop} {m : U64 → U64} :
    IoWr st (WAll (OwnMap.PW (L := L) K c lk m)) Z s where
  nd o h1 h2 :=
    wall_safe hK hA (nodeAt_aligned P.np h1 h2) (Or.inl ⟨L.cpu s, P.lay.node _ _ (P.inNode o h1)⟩)
  reg r hr := by
    obtain ⟨k, hk, e⟩ := regA_eq P.tA hr
    have hk4 : k.val < 4096 := by omega
    rw [e]
    exact wall_safe hK hA (field_aligned P.tA hk4 (by omega))
      (Or.inr (Or.inl ⟨L.curW s, k.val, P.hT _ P.cT, P.lay.tcbw _ (P.hT _ P.cT) k (by omega) hk4, hk4,
        tcb_wadd_val P.tA hk4, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  ring b ha hb :=
    wall_safe hK hA ha (Or.inr (Or.inr ⟨L.cscW s, P.lay.scw _ _ (P.hSc _ P.cscS) b hb.inSC,
      by have := hb.1; omega⟩))
  cons := by
    obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc _ P.cscS
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    exact wall_safe hK hA (by unfold Aligned; rw [hv, hcv]; omega)
      (Or.inr (Or.inr ⟨L.cscW s, P.lay.scw _ _ (P.hSc _ P.cscS) _ ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩,
        by rw [hv, hcv]; omega⟩))

/-- **The two `STATE` writes** of the current thread are `PW`-writes in every state:
it is `Safe0` (homed here; `RUNNING` / `RESTART` at the entry, not queued), and
neither value is a queued state. -/
theorem IoPre.mvSW {R : U64 → Prop} {lk : U64 → Prop} :
    IoSW (gd st R (OwnMap.PW (L := L) K (L.cpu s) lk (L.mem s))) st (L.curW s) := by
  have nq : ∀ v, Calm v → ¬ OwnMap.QueuedState v := fun v h => by
    have := h.val; unfold OwnMap.QueuedState; omega
  have hS : OwnMap.Safe0 (L.cpu s) lk (L.mem s) (L.curW s) :=
    ⟨P.curAff, fun hq => absurd hq (by rw [← OwnMap.stA_fld]; exact nq _ P.run)⟩
  exact ⟨fun _ => OwnMap.gd_write_state (P.hT _ P.cT) hS (fun hq => absurd hq (nq _ (Or.inl rfl))),
    fun _ => OwnMap.gd_write_state (P.hT _ P.cT) hS (fun hq => absurd hq (nq _ (Or.inr rfl)))⟩

end

-- a64: not ported io_acc_gd

-- a64: not ported io_move

-- a64: not ported io_pathObl_mv

end

end Fl4ProofsA64.P2.PathObl
