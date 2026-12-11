import Fl4ProofsA64.P3.S1aActUtPreFactsNR
import Fl4ProofsA64.P3.S1aActUtTcbDom

/-!
P3 (aarch64, Wave 36 slot 1): **the `DOMAIN` word of the new TCB and the `CUR_DOMAIN` word after a Retype of one TCB out of a source with a CDT child** (`untyped.retype.domNR`).

Hypotheses of `untyped.retype.factsNR`, plus the kernel block off the heap objects (`HeapKsOff`) and the `CUR_DOMAIN` word (`ksb + 8`) zero at the creation's start `s2`. At the retype's end `q`:
* the new TCB's `DOMAIN` word (`aligned + 3432`) is `0` (`utRetype_tcbDomain`; `Post3.dom`);
* the `CUR_DOMAIN` word is still `0` (the write frame `RFw'` avoids it);
* the source slot's old CDT successor, if nonzero, is a slot of `OS` (`Post3.nxOS`).
Premises: hypotheses only. No [S]/[J]/[W]. Not covered: other types, a larger window, a reset. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P3

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A} {H : Heap}
  {OS Cs Rp Nt : Set U64} {ia ie : Nat}

/-- **The domain words after a one-TCB Retype out of a source with a CDT child** (module docstring). -/
theorem untyped.retype.domNR (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s s2 q : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {a : A} {a' : A}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi false) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi false))
    (e : sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
    {aligned nt us dest off win : U64}
    (args : UtArgs st s extra slot p sb fi false false aligned nt us dest off win)
    (run : untyped.retype st ar s2 a slot false aligned nt us dest off win false = ok (core.result.Result.Ok (), q, a'))
    (hnt : nt.val = 1) (hwin : win.val = 1)
    (hks : HeapKsOff H (L.ksb s))
    (hks0 : L.mem s2 (wa (L.ksb s2) 8#u64) = 0#u64) :
    L.mem q (wa aligned 3432#u64) = 0#u64 ∧ L.mem q (wa (L.ksb s2) 8#u64) = 0#u64 ∧
    (nxA st s2 slot ≠ 0#u64 → nxA st s2 slot ∈ OS) := by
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
  have ek : L.ksb s2 = L.ksb s := by
    obtain ⟨Ac2, hb⟩ := R.blk
    obtain ⟨Q, Rq, qq⟩ := hb.1
    obtain ⟨-, w⟩ := restart_frame (OS := OS) R.os qq e
    exact w.1
  obtain ⟨-, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨hS1, -, -, -, -⟩ := hSA
  obtain ⟨G1, par1, hM1, -, -, -, -, hTr1, hUi1⟩ := id hS1
  have hT : TreeA st OS G1 par1 s2 := ⟨hM1, hTr1, hUi1⟩
  -- the kernel block
  have hbase : L.nodeBase s2 0#u64 = (L.ksb s2).val + 223488 := by
    unfold LawfulStore.nodeBase
    simp
  have kb8 : (L.ksb s2).val % 8 = 0 := by have := C.n0.align; omega
  have kbf : (L.ksb s2).val + 223488 + 4288 ≤ 2 ^ 64 := by have := C.n0.fits; omega
  have v8 : (wa (L.ksb s2) 8#u64).val = (L.ksb s2).val + 8 := by
    rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
  have kut : (L.ksb s2).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s2).val :=
    (hK1 slot C.src p sb fi C.cap).2
  have kT : ∀ t, H t = some .tcb → t.val + 4096 ≤ (L.ksb s2).val ∨ (L.ksb s2).val + 788736 ≤ t.val := fun t ht => by
    have h := hks.1 t .tcb ht (fun z h => by cases h)
    rw [ek]
    simpa [HKind.bits] using h
  have kso : ¬ InOS OS (wa (L.ksb s2) 8#u64) := by
    rintro ⟨y, hy, h⟩
    rw [ek] at h
    exact B.ly.kslo 8#u64 (by simp) y hy h
  have nxm : nxA st s2 slot ≠ 0#u64 → nxA st s2 slot ∈ OS := fun h0 => (hS1.mdbS.lnk C.os C.src).2 h0
  -- the new TCB's word
  have dom := utRetype_tcbDomain (ar := ar) hA C hT hnt hal4 pos hwin hks0 kb8 (by omega)
    (by rcases kut with g | g <;> omega) kso (fun y hy => by rcases kT y hy with g | g <;> omega) a
  rw [run, WP.spec_ok] at dom
  -- the `CUR_DOMAIN` word
  have h := untyped.retype.liveRF hA C pos a
  rw [run, WP.spec_ok] at h
  obtain ⟨-, -, -, -, hF, -⟩ := h
  have off : ∀ y ∈ OS, ∀ k : U64, k.val < 32 → wa (L.ksb s2) 8#u64 ≠ wa y k := fun y hy k hk e' => by
    have hf := C.os.fit y hy
    have vy : (wa y k).val = y.val + k.val := by
      rw [core.num.U64.wrapping_add_val_eq]; simp [U64.size_def, U64.numBits]; omega
    exact kso ⟨y, hy, by rw [e', vy]; omega, by rw [e', vy]; omega⟩
  have off0 : ∀ y ∈ OS, wa (L.ksb s2) 8#u64 ≠ y := fun y hy e' =>
    kso ⟨y, hy, by rw [e'], by rw [e']; omega⟩
  have al : Aligned (wa (L.ksb s2) 8#u64) := by unfold Aligned; rw [v8]; omega
  have keep : L.mem q (wa (L.ksb s2) 8#u64) = L.mem s2 (wa (L.ksb s2) 8#u64) := by
    refine hF.mem_eq al (fun hr => ?_)
    rcases hr with h | h | h | ⟨h0, h⟩ | ⟨j, hj, h⟩ | ⟨-, h1, h2⟩ | h | ⟨t, ht, h⟩
    · exact off0 slot C.src h
    · exact off slot C.src 8#u64 (by simp) h
    · exact off slot C.src 24#u64 (by simp) h
    · exact off _ (nxm h0) 16#u64 (by simp) h
    · have hd := C.dO j hj
      rcases h with h | h | h | h
      · exact off0 _ hd h
      · exact off _ hd 8#u64 (by simp) h
      · exact off _ hd 16#u64 (by simp) h
      · exact off _ hd 24#u64 (by simp) h
    · rw [v8] at h1 h2
      rcases kut with g | g <;> omega
    · have hn : (nwA st s2).val = (L.ksb s2).val + 223488 + layout.node.DEBUG_TCBS.val := by
        rw [nwA, nodeAt_val C.n0 (by rw [debug_val]; omega)]
        simp [LawfulStore.nodeBase]
      rw [← h, v8] at hn
      omega
    · have hf := C.heap.fits t _ ht
      simp only [HKind.bits] at hf
      have := congrArg UScalar.val h
      rw [v8, dpA_val' (by omega)] at this
      rcases kT t ht with g | g <;> omega
  exact ⟨dom.trans hks0, keep.trans hks0, nxm⟩

end

end Fl4ProofsA64.P1.W7.R.ST
