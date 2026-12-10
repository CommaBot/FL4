import Fl4ProofsA64.P1.S1aActReplyRv
import Fl4ProofsA64.P1.S1aActTlcTail
import Fl4ProofsA64.P1.S1aCReplyVT

/-!
P1 (aarch64, Wave 32 slot 1): **`do_reply_transfer` keeps `BXI`, `SchedAct` and `RunVcpuInv` with no scheduling-tail premise** (closing `TlcHook`).

`ipc.do_reply_transfer.bxiPCC` (QueueReplyX) carries a second chain predicate `Cd` from the message transfer (or the fault reply) down to the
scheduling tail. Here `Cc := CcN` (S1aActReplyCc's `CcR` plus the naming of the replied-to thread `t0`) and `Cd := CdN` (the Reply walk's
`RpWI` from the chain start `s0` plus the same naming). The hooks:

* **`ipc.reply_remove.pcrn`**, **`sporadic.unblock_check.pcrn`**: S1aActReplyRv's `pcrc` lemmas with `CcN`.
* **`ipc.do_ipc_transfer.pcrn`**: `pcrc`, and `RpWI` after the transfer (`do_ipc_transfer.xjV`, as `do_reply_transfer.rpwv`'s message arm).
* **`faults.handle_fault_reply.pcrn`**, **`wr_fault.pcrn`**, **`sched.set_thread_state.pcrn`**: `pcrc` and `RpWI.dmd` (the fault reply and the
  fault-word clear are `DMD 0` steps, `set_thread_state` of the replied-to thread is a `DMD t0` step, as `do_reply_transfer.rpwv`).
* **`ipc.do_reply_transfer.pcrCC`**: `pcrC` with `hTLC` replaced by `replyTailProg.tlc` (S1aActTlcTail) at the `CdN` state. The state word of the
  replied-to thread is not `TS_RUNNING_VM` by `bxiPCC`'s own `set_thread_state` fact.

The naming of `t0` (`NmT`): `set_thread_state t0` makes `t0` live, so `RpWI.dmd` needs `t0` named by an `OS` slot. At the start `t0` is blocked on
the reply (`SysL.ln`); the `OSKeep` words keep the naming, a transfer keeps it by `names_xfer`. It is guarded by `g` (the start facts of the main
path of `do_reply_transfer`), which `bxiPCC` hands to `hST`.

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`. No new [S] / [W]; W30's `TlcHook` is gone. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **`t0` is named by an `OS` slot** (if it is not in the interval `[ia, ie)`), under the guard `g`. -/
def NmT (g : Prop) (H : Heap) (OS : Set U64) (ia ie : Nat) (t0 : U64) (s : S) : Prop :=
  g → ¬ (ia ≤ t0.val ∧ t0.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) t0 .tcb

variable (st) in
/-- **The chain predicate up to the message transfer**: `CcR` and the naming. -/
def CcN (g : Prop) (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (t0 : U64) (s0 s : S) : Prop :=
  CcR st H Cs OS Vc ia ie Ac s0 s ∧ NmT st g H OS ia ie t0 s

variable (st) in
/-- **The chain predicate after the message transfer**: `RpWI` and the naming. -/
def CdN (g : Prop) (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (t0 : U64) (s0 s : S) : Prop :=
  RpWI st H Cs OS Vc ia ie Ac s0 s ∧ NmT st g H OS ia ie t0 s

/-- The naming is kept across `OSKeep` steps from the chain start. -/
theorem NmT.keep {g : Prop} {t0 : U64} {s0 s s' : S} (k : OSKeep st OS s0 s) (k' : OSKeep st OS s0 s')
    (n : NmT st g H OS ia ie t0 s) : NmT st g H OS ia ie t0 s' := fun hg hia => by
  obtain ⟨x, hx, hn⟩ := n hg hia
  refine ⟨x, hx, ?_⟩
  rw [k'.capA hx]
  rw [k.capA hx] at hn
  exact hn

/-- The naming is kept across a step keeping the `OS` words. -/
theorem NmT.keep1 {g : Prop} {t0 : U64} {s s' : S} (k : OSKeep st OS s s') (n : NmT st g H OS ia ie t0 s) :
    NmT st g H OS ia ie t0 s' := fun hg hia => by
  obtain ⟨x, hx, hn⟩ := n hg hia
  exact ⟨x, hx, by rw [k.capA hx]; exact hn⟩

/-- **`reply_remove` keeps `PC`, `RunVcpuInv` and `CcN`** (the hook `hRR`). -/
theorem ipc.reply_remove.pcrn (hA : P0.ArchTotal ar) {g : Prop} (t0 : U64) {s0 s : S}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (a : A) (r i : U64)
    (hr : r ∈ H.replies) (hiT : i ∈ H.tcbs) (hri : L.mem s (rTcbA r) = i) (hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) (hC : CcN st g H Cs OS Vc ia ie Ac t0 s0 s) :
    Pres (fun s' => (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ∧ CcN st g H Cs OS Vc ia ie Ac t0 s0 s') Prod.fst
      (ipc.reply_remove st ar s a r i) := by
  intro Q hq
  refine WP.spec_mono (ipc.reply_remove.pcrc hA t0 I hc0 hks a r i hr hiT hri hbor hP hC.1 Q hq) ?_
  rintro r' ⟨hq', hp, hc⟩
  exact ⟨hq', hp, hc, NmT.keep hC.1.2 hc.2 hC.2⟩

/-- **`unblock_check` keeps `PC`, `RunVcpuInv` and `CcN`** (the hook `hUB`). -/
theorem sporadic.unblock_check.pcrn {g : Prop} (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (t i : U64) (ht : t ∈ H.tcbs) (hi : i = L.mem s (scA t))
    (hi0 : i ≠ 0#u64) (hiA : i ∈ Ac) (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s)
    (hC : CcN st g H Cs OS Vc ia ie Ac t0 s0 s) :
    Pres (fun s' => (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ∧ CcN st g H Cs OS Vc ia ie Ac t0 s0 s') id
      (sporadic.unblock_check st s i) := by
  intro Q hq
  refine WP.spec_mono (sporadic.unblock_check.pcrc t0 I hc0 hks t i ht hi hi0 hiA hP hC.1 Q hq) ?_
  rintro r' ⟨hq', hp, hc⟩
  exact ⟨hq', hp, hc, NmT.keep hC.1.2 hc.2 hC.2⟩

/-- **`RpWI` after a message transfer from a `CcR` state** (`do_reply_transfer.rpwv`'s message arm). -/
theorem ipc.do_ipc_transfer.rpwi (hA : P0.ArchTotal ar) {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s0 s : S} (a : A) (P0 : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (W : CcR st H Cs OS Vc ia ie Ac s0 s) {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      RpWI st H Cs OS Vc ia ie Ac s0 s' ∧ XferSlots st OS s s' ⦄ := by
  have R := W.1.1.1
  have hks' : HeapKsOff H (L.ksb s) := by rw [R.ksb]; exact hks
  have hvr' : VrOK H.omega H.frame H.scs H.scBits OS Vc Uq (L.ksb s) Pt := by rw [R.ksb]; exact I.del.vr
  have I' := DelIn.ofRpWV I W.1.1 W.1.2
  refine WP.spec_mono (ipc.do_ipc_transfer.xjV (Vc := Vc) (Xq := ∅) hA a (P0.keepO W.2 R.ksb) hSA hTS hks' hvr'
    R.sys R.sym R.blk hs hr I' W.1.2) ?_
  rintro s' ⟨X5, xc5, xv5, xs5, sd5⟩
  have R5 : RpW st H Cs OS Vc ia ie Ac s0 s' :=
    { sys := X5.sys, sym := X5.sym, blk := X5.blk, xc := R.xc.trans xc5, xv := R.xv.trans xv5,
      xs := XferSlots.before (fun z hz => W.2.capA hz) xs5 }
  exact ⟨⟨⟨R5, W.1.1.2.trans sd5.1⟩, sd5.2.2 W.1.2⟩, xs5⟩

/-- **`do_ipc_transfer` at a `CcN` state: `XferPost`, `PC`, `RunVcpuInv` and `CdN`** (the hook `hXFC`). -/
theorem ipc.do_ipc_transfer.pcrn (hA : P0.ArchTotal ar) {g : Prop} (t0 : U64) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A)
    (P0 : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hks : HeapKsOff H (L.ksb s0))
    (W : CcN st g H Cs OS Vc ia ie Ac t0 s0 s) {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (hq : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      (XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s' ∧
        (PC st t0 s' ∧ RunVcpuInv st H.tcbs s')) ∧ CdN st g H Cs OS Vc ia ie Ac t0 s0 s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (ipc.do_ipc_transfer.pcrc hA t0 a P0 hSA hTS W.1 hs hr hq hP)
    (ipc.do_ipc_transfer.rpwi hA a P0 hSA hTS I hks W.1 hs hr)) ?_
  rintro s' ⟨hx, hw, xs⟩
  exact ⟨hx, hw, fun hg hia => names_xfer xs (W.2 hg hia)⟩

/-- The `DMD 0` step of a write to a TCB field keeps `RpWI` and the `OS` words. -/
theorem RpWI.dmd0 {s0 s s' : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (W : RpWI st H Cs OS Vc ia ie Ac s0 s) (d : DMD st H Cs 0#u64 s s')
    (b : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    RpWI st H Cs OS Vc ia ie Ac s0 s' ∧ OSKeep st OS s s' :=
  RpWI.dmd I hc0 hks W (fun k hk => by rw [W.1.1.sys.ly.h0] at hk; cases hk) d b

/-- **The fault reply keeps `PC`, `RunVcpuInv` and gives `CdN`** (the hook `hHF`). -/
theorem faults.handle_fault_reply.pcrn {g : Prop} (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (a : A) (rcv snd : U64) (hr : rcv ∈ H.tcbs)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) (W : CcN st g H Cs OS Vc ia ie Ac t0 s0 s) :
    Pres (fun s' => (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ∧ CdN st g H Cs OS Vc ia ie Ac t0 s0 s') (fun r => r.2.1)
      (faults.handle_fault_reply st ar s a rcv snd) := by
  intro Q hq
  have R := W.1.1.1.1
  have hT := R.blk.1.choose_spec.choose_spec.tcbs
  refine WP.spec_mono (WP.spec_and (WP.spec_and (faults.handle_fault_reply.pcrc t0 s a rcv snd
    R.blk.1.choose_spec.choose_spec hr hP Q hq) (faults.handle_fault_reply.rf (s := s) (a := a) (snd := snd) hT hr))
    (faults.handle_fault_reply.rg (s := s) (a := a) (snd := snd) hT hr)) ?_
  rintro ⟨rs, s5, a3⟩ ⟨⟨⟨hq', hp⟩, w5⟩, g5⟩
  obtain ⟨⟨Q', R', q4⟩, hB4, hX4, hS4, hSg4⟩ := id R.blk
  obtain ⟨q5, hB5, hX5, hS5, hSg5, ea5, -, ei5, -, f5, -⟩ :=
    xfer_all (U := ∅) q4 hB4 hX4 hS4 hSg4 (fun b hb => absurd hb (by simp)) w5
  have b5 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s5 :=
    ⟨⟨Q', R', q5⟩, hB5, hX5, hS5, hSg5⟩
  obtain ⟨W5, k5⟩ := RpWI.dmd0 I hc0 hks W.1.1 (DMD.ofFld 0#u64 R.blk R.sys.ly.h0 R.sym R.sys.vr
    (g5.mono fun _ hb => XferRegW.fld hb)) b5
  exact ⟨hq', hp, W5, NmT.keep1 k5 W.2⟩

/-- **Clearing the fault word keeps `PC`, `RunVcpuInv` and `CdN`** (the hook `hCF`). -/
theorem wr_fault.pcrn {g : Prop} (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (i : U64)
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hiT : i ∈ H.tcbs)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) (W : CdN st g H Cs OS Vc ia ie Ac t0 s0 s) :
    (PC st t0 (L.wr s (faultA i) fl4_abi.consts.fault.NullFault) ∧
      RunVcpuInv st H.tcbs (L.wr s (faultA i) fl4_abi.consts.fault.NullFault)) ∧
    CdN st g H Cs OS Vc ia ie Ac t0 s0 (L.wr s (faultA i) fl4_abi.consts.fault.NullFault) := by
  have hT := hb.1.choose_spec.choose_spec.tcbs
  have R := W.1.1.1
  have al6 : Aligned (faultA i) := field_aligned (K := 3376#u64) (hT i hiT) (by simp) (by simp)
  have h6 := bxi_field (K := 3376#u64) (v := fl4_abi.consts.fault.NullFault) hb hiT (by simp) (by simp)
    (by simp) (by simp)
  have d6 : DMD st H Cs 0#u64 s (L.wr s (faultA i) fl4_abi.consts.fault.NullFault) :=
    DMD.ofFld 0#u64 R.blk R.sys.ly.h0 R.sym R.sys.vr ((writesIn_wr al6).mono fun b hb =>
      ⟨i, hiT, 3376#u64, by simp, by simp, by simp, by unfold LvO; simp, by simp, by simp, by simp, hb⟩)  -- audit:anon-ok existential chain (Prop), as in do_reply_transfer.rpwv
  obtain ⟨W6, k6⟩ := RpWI.dmd0 I hc0 hks W.1 d6 h6.blk
  exact ⟨wr_fault.pcrc t0 s i hb hiT hP, W6, NmT.keep1 k6 W.2⟩

/-- The three new states of the replied-to thread are not blocked. -/
theorem vok {v : U64} (hv : v = sched.TS_RUNNING ∨ v = sched.TS_RESTART ∨ v = sched.TS_INACTIVE) :
    ¬ Blocked v ∧ (v ≠ sched.TS_BLOCKED_ON_REPLY ∧ v ≠ sched.TS_BLOCKED_ON_RECV) := by
  rcases hv with rfl | rfl | rfl
  · exact ⟨not_blocked_running, running_ne⟩
  · exact ⟨not_blocked_restart, restart_ne⟩
  · exact ⟨not_blocked_inactive, inactive_ne⟩

/-- **`set_thread_state` of the replied-to thread keeps `PC`, `RunVcpuInv` and `CdN`** (the hook `hST`). -/
theorem sched.set_thread_state.pcrn {g : Prop} (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (i v : U64)
    (hb : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (R : RPre st H.tcbs Ac s i)
    (hv : v = sched.TS_RUNNING ∨ v = sched.TS_RESTART ∨ v = sched.TS_INACTIVE) (hit : i = t0) (hg : g)
    (hP : PC st t0 s ∧ RunVcpuInv st H.tcbs s) (W : CdN st g H Cs OS Vc ia ie Ac t0 s0 s) :
    Pres (fun s' => (PC st t0 s' ∧ RunVcpuInv st H.tcbs s') ∧ CdN st g H Cs OS Vc ia ie Ac t0 s0 s') id
      (sched.set_thread_state st s i v) := by
  intro Q hq
  obtain ⟨hv1, hvr⟩ := vok hv
  have R0 := W.1.1.1
  have nm : ∀ k, H i = some k → ¬ (ia ≤ i.val ∧ i.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) i k :=
    fun k hk hia => by
      have e : H i = some .tcb := R.mem
      rw [e] at hk; cases hk
      rw [hit] at hia ⊢; exact W.2 hg hia
  refine WP.spec_mono (sched.set_thread_state.pcrc t0 s i v hb R.mem R.st0 hP
    (fun s' => Q s' ∧ (BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ RTail st H.tcbs Ac s' i) ∧
      DMD st H Cs i s s')
    (WP.spec_and hq (WP.spec_and (R.set hb hv1 hvr)
      (sched.set_thread_state.dmdT i v R0.blk R0.sys.ly.h0 R0.sym R0.sys.vr R.mem
        (by rw [R.st0]; exact inactive_ne.1))))) ?_
  rintro s' ⟨⟨hq', ⟨h', -⟩, d'⟩, hp⟩
  obtain ⟨W', k'⟩ := RpWI.dmd I hc0 hks W.1 nm d' h'.blk
  exact ⟨hq', hp, W', NmT.keep1 k' W.2⟩

set_option maxHeartbeats 16000000 in
/-- **`do_reply_transfer` keeps `BXI`, `SchedAct` and `RunVcpuInv`, from the chain's per-call facts alone** (`pcrC` without the premise
`hTLC`: the scheduling tail is `replyTailProg.tlc` at the `CdN` state; module docstring). -/
theorem ipc.do_reply_transfer.pcrCC {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S}
    (hA : P0.ArchTotal ar) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (P0 : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (W : CcR st H Cs OS Vc ia ie Ac s0 s)
    (a : A) (ct r : U64) (grant : Bool)
    (h : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hr : r ∈ H.replies)
    (hct : ct ∈ H.tcbs) (hRV : RunVcpuInv st H.tcbs s) (hs : SchedAct st s) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ =>
      BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ SchedAct st s' ∧
        RunVcpuInv st H.tcbs s' ⦄ := by
  have hT := h.1.choose_spec.choose_spec.tcbs
  have hcT := h.1.choose_spec.choose_spec.curT
  have hcur0 : CurNeW st (L.mem s (rTcbA r)) s := by
    by_cases h0 : L.mem s (rTcbA r) = 0#u64
    · intro _ _ e
      exact (hT _ hcT).ne0 (by show (L.curW s).val = 0; rw [e.trans h0]; rfl)
    · obtain ⟨-, -, -, hst2⟩ := h.2.2.1.2.1.back r hr h0
      intro h0a _
      rcases hst2 with e | e
      · exact SchedAct.curNeR hs h.2.1 (by rw [e]; exact Or.inr rfl) (by rw [e]; exact not_runnable_reply) h0a
      · exact SchedAct.curNeR hs h.2.1 (by rw [e]; exact Or.inl (Or.inr (Or.inl rfl)))
          (by rw [e]; exact not_runnable_of_blocked (Or.inr (Or.inl rfl))) h0a
  -- the naming of the replied-to thread at the start
  set t0 := L.mem s (rTcbA r) with ht0
  have hnm : NmT st (t0 ≠ 0#u64 ∧ L.mem s (stA t0) = sched.TS_BLOCKED_ON_REPLY) H OS ia ie t0 s := by
    rintro ⟨hn0, hst⟩ hia
    obtain ⟨-, hiT, -, -⟩ := h.2.2.1.2.1.back r hr hn0
    exact W.1.1.1.sys.ln t0 .tcb hiT (LiveQ.tcb hiT (Or.inl (by rw [hst]; simp [sched.TS_BLOCKED_ON_REPLY, sched.TS_INACTIVE]))) hia
  refine WP.spec_mono (ipc.do_reply_transfer.bxiPCC hA (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) t0 (fun s1 => PC st t0 s1 ∧ RunVcpuInv st H.tcbs s1)
    (CcN st (t0 ≠ 0#u64 ∧ L.mem s (stA t0) = sched.TS_BLOCKED_ON_REPLY) H Cs OS Vc ia ie Ac t0 s0)
    (CdN st (t0 ≠ 0#u64 ∧ L.mem s (stA t0) = sched.TS_BLOCKED_ON_REPLY) H Cs OS Vc ia ie Ac t0 s0)
    (t0 ≠ 0#u64 ∧ L.mem s (stA t0) = sched.TS_BLOCKED_ON_REPLY)
    (fun s1 a1 r1 i1 hb hr1 hi1 hrt hst hrv hp hc => ipc.reply_remove.pcrn hA _ I hc0 hks a1 r1 i1 hr1 hi1 hrt hst hp hc)
    (fun s1 t i Q R q hB hX hS hSg ht hi hi0 hiA hp hc => sporadic.unblock_check.pcrn _ I hc0 hks t i ht hi hi0 hiA hp hc)
    (fun s1 a1 snd ep badge grant1 rcv Q R hsnd hrcv q hB hX hS hSg hG1 hp hc =>
      WP.spec_mono (ipc.do_ipc_transfer.pcrn hA _ a1 P0 hSA hTS I hks hc hsnd hrcv q hp)
        fun _ ⟨⟨xp, pc⟩, cd⟩ => ⟨⟨⟨xp, trivial⟩, pc⟩, cd⟩)
    (fun s1 a1 rcv snd hb hr' hsnd hp hc => faults.handle_fault_reply.pcrn _ I hc0 hks a1 rcv snd hr' hp hc)
    (fun s1 i v hb R hv hit hg hp hd => sched.set_thread_state.pcrn _ I hc0 hks i v hb R hv hit hg hp hd)
    (fun s1 i hb hi hp hd => wr_fault.pcrn _ I hc0 hks i hb hi hp hd)
    (fun s1 a1 i ft hb rt _ hit hp hd hvm => by
      rw [hit] at rt hvm ⊢
      exact WP.spec_mono (replyTailProg.tlc hA a1 t0 ft P0 hd.1 I hks hb rt hp.1 hp.2 hvm)
        fun _ ⟨b', pc, rv⟩ => ⟨b', pc, rv⟩)
    s a ct r grant h hr hct hRV trivial rfl ⟨⟨hs, hcur0⟩, hRV⟩ ⟨W, hnm⟩ (fun hh => hh)) fun _ hh => ⟨hh.1, hh.2.1.1, hh.2.2⟩

end Fl4ProofsA64.P1.W7.R.ST
