import Fl4ProofsA64.P3.S1aActUtPreFi
import Fl4ProofsA64.P3.UtRetDecVcpuA

/-!
P3 (aarch64, Wave 36 slot 5 for slot 1): **the creation facts of a Retype of one TCB out of a source with a CDT child** (`untyped.retype.factsNR`).

Same hypotheses as `untyped.retype.nfiNR` (`S1aActUtPreFi`: `DecPre`, `SysPlace`, `SysL`, the cap, the restart `e`, `UtArgs` with `reset = false`, the retype run `run`), plus `nt = 1` and `win = 1` (one TCB). For the retype's end state `q`:
* `WinT st q aligned 12 1` (the new TCB's window words: zero or `TcbInitK` words; `Post3.win`);
* `TcbInit0 st q aligned` (its VCPU word, RUN_VCPU word and cap-slot words are 0; `Post3.zero`; from `utRetype_vcpu0_crtA`);
* `WritesIn st s2 q (RFw' st H s2 (WKA 1) slot (nxA st s2 slot) aligned 12 (djA dest off) 1)` (the word-level write frame; `W3`'s last item);
* the new free index `nfi` (`nfiNR`'s conclusion).
All four are `untyped.retype.liveRF` (S3, `MdbLiveU`) at the creation-start record `CrtP.of0`, and `utRetype_vcpu0_crtA` (`UtRetDecVcpuA`); the 4096-alignment is read off the decode's `align_up` as in `utDecode_vcpuA`. Premises: those of `nfiNR` and `nt = 1`, `win = 1`. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P3

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {H : Heap}
  {OS Cs Rp Nt : Set U64} {ia ie : Nat}

/-- **The creation facts of a one-TCB Retype out of a source with a CDT child** (module docstring). -/
theorem untyped.retype.factsNR (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb fi false false aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a'))
    (hnt : nt.val = 1) (hwin : win.val = 1) :
    WinT st q aligned 12#u64 1 ∧ TcbInit0 st q aligned ∧
    WritesIn st s2 q (RFw' st H s2 (WKA nt) slot (nxA st s2 slot) aligned 12#u64 (djA dest off) 1) ∧
    ∃ nfi : U64, nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val ∧
      capA st q slot = .Untyped p sb nfi false := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  have C := CrtP.of0 R e args
  have pos : 0 < aligned.val :=
    lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R args).pa
  have hz : zA nt.val us = 12#u64 := UScalar.eq_of_val_eq (by rw [hnt]; exact zA_1 us)
  have hal4 : aligned.val % 4096 = 0 := by
    obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, eal, -⟩ := args
    obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
    have e12 : val.val = 12 := by rw [hval, hnt]; exact zA_1 us
    rw [align_up_eqA _ val hv64] at eal
    have := congrArg UScalar.val (okinj eal)
    rw [← this, e12]
    exact ut_alignUp12A _
  have h := untyped.retype.liveRF hA C pos a
  have v := utRetype_vcpu0_crtA hA C hnt hal4 pos a
  rw [run, WP.spec_ok] at h v
  obtain ⟨-, -, hW, -, hF, hN⟩ := h
  have b0 : bjA aligned (zA nt.val us) 0 = aligned :=
    UScalar.eq_of_val_eq ((bjA_val (by simp; exact aligned.hBounds)).trans (by simp))
  have hv0 := v.2 0 (by omega)
  rw [b0] at hv0
  rw [hz, hwin] at hW
  rw [hz, hwin] at hF
  exact ⟨hW hnt, hv0, hF, hN⟩

end

end Fl4ProofsA64.P1.W7.R.ST
