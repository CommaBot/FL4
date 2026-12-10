/-
P1 (aarch64, A64-P1 Wave-20 slot 4, root-current witness, part 4): **`handle_invocation` at `S2` posts `SysPlace` and keeps the `RUN_VCPU` words**
(prefix `s2runp_`), which discharges the interface `hP` of `S1aEntryW20S2Run.s2_snRun`.

* **`syscall.decode_invocation.cnode_rvKeep`** (generic, `S1aCnV`'s `k4` exported): the CNode `Copy` / `Mint` arm of `decode_invocation` keeps every TCB's `RUN_VCPU` word
  and `BlkOK` (`cnode.decode.cnode_q`'s `CnPQ`: its footprint misses the TCB fields `3664`, `3672`).
* **`sched.set_thread_state.running.rvKeep`** (generic): a restarted thread set running keeps every TCB's `RUN_VCPU` word (`sts_all`'s `KeepT`).
* **`s2_hP`**: the run of `handle_invocation` at `S2` (the lookups are P3's `wit_*`, the decode is `wit_decodeOk`'s, the tail is `set_thread_state running` on a
  `TS_RESTART` caller) posts `SysPlace` and the kept `RUN_VCPU` words.
* **`s2_snRun'`**: `SnRun` at `(S2, a)` with `Cs := bootCs 1`, `OS := w1OS`, `Ac := scs`, `extra := witExtra`, `slot := SL2`.

Named premises (nothing else): [W] `WitUw uw` (as `wit_decodeOk`). Interface parameters (not residual premises: `S1aEntryW20S2RunQ.s2_snRun_final` discharges both by
Wave 20 slot 3's generic lemmas, so no `[S]` survives at the final theorem): `hSPd`: `SysPlace` at the decode's end state, and `hSPt`: `set_thread_state running` keeps `SysPlace`
(the two generic decode-level lemmas, in the shape of their instances at `S2`, `witExtra`, `SL2`; no `∀ σ` hook beyond `hSPt`'s state argument, which is the
hypothesis of that generic lemma). New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Run
import Fl4ProofsA64.P1.S1aEntryW20S2Dec
import Fl4ProofsA64.P1.S1aCnV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A}

/-- **The CNode `Copy` / `Mint` arm of `decode_invocation` keeps the `RUN_VCPU` words and `BlkOK`** (module docstring). -/
theorem syscall.decode_invocation.cnode_rvKeep {U : Set U64} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hcap : obj.Slot.cap st slot s = ok cap) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      (∀ t ∈ H.tcbs, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)) ∧
        BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ⦄ := by
  have hl5 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have hc : RootOK OS cap := RootOK.of_slot P.ty P.src hcap
  have cq : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      CnPQ st H Cs Ac OS s s' ⦄ := syscall.decode_invocation.cnodeG (P := CnPQ st H Cs Ac OS s)
    ⟨⟨NamesKept.refl s, WritesIn.refl s _⟩, ApMap.refl s, D.bxi.blk⟩ a len slot cap blk call don fp buf extra hf
    (cnode.decode.cnode_q P.os P.win q P.ty B.sys.stz.1.1 D.bxi.blk D.run P.ext a hl5 cap hc)
  refine WP.spec_mono cq ?_
  rintro ⟨_, s', _⟩ ⟨⟨-, hWr⟩, -, hBk⟩
  refine ⟨fun t ht => ?_, hBk⟩
  exact WritesIn.mem_eq hWr (field_aligned (q.tcbs t ht) (K := 3672#u64) (by simp) (by simp))
    (cnW_ne_lnk P.os q ht (K' := 3672#u64) (Or.inr (by simp)))

/-- **A restarted thread set running keeps every TCB's `RUN_VCPU` word** (module docstring). -/
theorem sched.set_thread_state.running.rvKeep {s : S} {t : U64} {Ac : Set U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (ht : t ∈ H.tcbs)
    (hr : L.mem s (stA t) = sched.TS_RESTART) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' =>
      ∀ y ∈ H.tcbs, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hnoref : ∀ r ∈ H.replies, L.mem s (rTcbA r) ≠ t :=
    hX.noref (h0.tcbs t ht) (by rw [hr]; exact restart_ne.1) (by rw [hr]; exact restart_ne.2)
  refine WP.spec_mono (sts_all s t _ Q R h0 hB hX hS hSg ht not_blocked_running running_ne
    (Or.inr (by rw [hr]; exact not_blocked_restart)) hnoref
    ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩) ?_
  rintro s' ⟨-, -, -, -, -, -, k⟩ y hy
  unfold runVcpuA
  exact k.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64
local notation "SL2" => (bwv (RRb + 64))

/-- **`handle_invocation` at `S2` posts `SysPlace` and keeps the `RUN_VCPU` words** (module docstring). -/
theorem s2_hP (U : WitUw uw) (a : WA)
    (hSPd : syscall.decode_invocation bst AR1 S2 a 24#u64 5#u64 SL2 RC false false false false (bwv IPb) witExtra ⦃ _ s' _ =>
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s' witExtra SL2 ⦄)
    (hSPt : ∀ s', BlkOK bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits
      (H1).scs s' → SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s' witExtra SL2 →
      sched.set_thread_state bst s' RT sched.TS_RUNNING ⦃ s3 =>
        SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s3 witExtra SL2 ⦄) :
    syscall.handle_invocation bst AR1 S2 a false false false false 2#u64 ⦃ _ s1 _ =>
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s1 witExtra SL2 ∧
        ∀ t ∈ (H1).tcbs, bL.mem s1 (runVcpuA t) = bL.mem S2 (runVcpuA t) ⦄ := by
  have ct : sched.cur_thread bst S2 = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have c : obj.Slot.cap bst SL2 S2 = ok RC := by rw [capA_eq, wit_cap2]
  obtain ⟨s', d⟩ := wit_decodeOk (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) U AR1 a false false false
  have hrv := syscall.decode_invocation.cnode_rvKeep (ar := AR1) (Ac := (H1).scs) s2_decPre s2_sysPlace s2_sys.1 c a
    (lbl := 24#u64) (Or.inl (by simp [fl4_abi.label.CNodeCopy])) rfl 5#u64 false false false false (bwv IPb)
  have post := WP.spec_and hSPd hrv
  rw [d] at post
  obtain ⟨hsp, hrvk, hbk⟩ := (WP.spec_ok _).1 post
  unfold syscall.handle_invocation
  rw [ct, bind_ok, wit_msgInfo, bind_ok, wit_slot2, bind_ok]
  try simp only
  rw [c, bind_ok, wit_ipcBuffer, bind_ok, wit_extraCaps U, bind_ok]
  try simp only
  rw [n, if_pos (by scalar_tac), if_neg ne, bind_ok, d, bind_ok]
  try simp only
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hr : i = sched.TS_RESTART
  · rw [if_pos hr]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hsr : bL.mem s' (stA RT) = sched.TS_RESTART := by rw [← ei]; exact hr
    refine WP.spec_bind (WP.spec_and (hSPt s' hbk hsp)
      (sched.set_thread_state.running.rvKeep (Ac := (H1).scs) hbk w1_rtT hsr)) fun s3 h3 => ?_
    refine (WP.spec_ok _).2 ⟨h3.1, fun t ht => ?_⟩
    rw [h3.2 t ht, hrvk t ht]
  · rw [if_neg hr]
    exact (WP.spec_ok _).2 ⟨hsp, hrvk⟩

/-- **`SnRun` at `(S2, a)` for the CNode Copy message, with the instances' placement facts** (module docstring). -/
theorem s2_snRun' (U : WitUw uw) (a : WA)
    (hSPd : syscall.decode_invocation bst AR1 S2 a 24#u64 5#u64 SL2 RC false false false false (bwv IPb) witExtra ⦃ _ s' _ =>
      SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s' witExtra SL2 ⦄)
    (hSPt : ∀ s', BlkOK bst (H1).tcbs (bootCs 1) (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits
      (H1).scs s' → SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s' witExtra SL2 →
      sched.set_thread_state bst s' RT sched.TS_RUNNING ⦃ s3 =>
        SysPlace bst H1 (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) s3 witExtra SL2 ⦄) :
    SnRun bst AR1 H1 (bootCs 1) (w1OS KB IB 1) (H1).scs witExtra SL2 false S2 a 2#u64 :=
  s2_snRun U a (s2_hP U a hSPd hSPt)

end

end Fl4ProofsA64.P3.Wit
