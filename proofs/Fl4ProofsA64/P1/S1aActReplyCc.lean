import Fl4ProofsA64.P1.S1aCReplyVT
import Fl4ProofsA64.P1.S1aActXferX
import Fl4ProofsA64.P1.S1aActReplyRm
import Fl4ProofsA64.P1.QueueReplyX

/-!
P1 (aarch64, W30 slot 2): **the chain-carrying hooks of `do_reply_transfer`'s `reply_remove`, `unblock_check` and message transfer.**

`CcR s0 s` (`RpWI` walk from the chain start `s0` plus `OSKeep`) is the second predicate of `ipc.do_reply_transfer.bxiPC`: it is carried
through `reply_remove` and `unblock_check` only and consumed by the transfer hook at the state `s4`, where `xferCallX` needs
`SysPlace` / `SysL` / `SymL` / `BlkOKX`.

* **`ipc.reply_remove.cc`**, **`sporadic.unblock_check.cc`**: the two steps keep `CcR` (`reply_remove.rp` / the refill writes as a
  `DMD 0` step, then `RpWI.dmd`; the same arguments as `ipc.do_reply_transfer.rpwv`).
* **`ipc.reply_remove.pcc`**, **`sporadic.unblock_check.pcc`**: the hooks `hRR`, `hUB` of `bxiPC` for `P := PC st t0` (the `PC` part is
  `ipc.reply_remove.pc` / `PC.unblock_check`).
* **`ipc.do_ipc_transfer.ccx`**: `XferPost` at a `CcR` state (`xferCallX`); **`ipc.do_ipc_transfer.pcc`**: the hook `hXFC`'s `PC` part.
* **`ipc.do_reply_transfer.pcC`**: `do_reply_transfer` keeps `SchedAct` (and `BXI`) from `ipc.do_reply_transfer.bxiPC` (QueueReplyX) with
  `P := PC`, `Cc := CcR s0`; no `XferHyps` / `XferOKA`. Of `bxiP`'s dependencies on `XferOKA` (the `hXF` transfer, `hRR`'s `RunVcpuInv`
  via `rvAt`, `reply_tail`) the first two are discharged here (`xferCallX` at the chain state; `RunVcpuInv` a start-state premise);
  the transfer's guard `G` (`XG` for `bxiP`) and the scheduling tail remain; `G` is an abstract parameter with footprint closure, so a
  chain-level caller takes `G := fun _ => True` and the transfer premise `hXGt` is trivial.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (as `reply_remove.rp`); the chain constants `DelIn` at `s0`, `HeapKsOff`, `0 ∈ Cs`,
`ScApart`, `TcbSlotsOS`; of `pcC` one **[S]**: **`hTLC`** (the timeout-fault tail of `reply_tail` keeps `BXI` and `PC`: it runs `send_fault_ipc`'s own transfer,
per call), and the guard transfer `hXGt` (the transfer keeps `G`; with `XG` for `G` its `Cur0W` footprint needs the buffer / extra-cap /
receive-slot / `cdt.insert` facts of `XferHyps`, absent from `XJX`; with `G := fun _ => True` it is trivial). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Pt U Ac : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

variable (st) in
/-- **The chain predicate carried to the transfer** (module docstring). -/
def CcR (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s0 s : S) : Prop :=
  RpWI st H Cs OS Vc ia ie Ac s0 s ∧ OSKeep st OS s0 s

theorem CcR.start {s : S} (W : RpWI st H Cs OS Vc ia ie Ac s s) : CcR st H Cs OS Vc ia ie Ac s s :=
  ⟨W, OSKeep.rfl' s⟩

set_option maxHeartbeats 4000000 in
/-- **`reply_remove` keeps `CcR`** (module docstring). -/
theorem ipc.reply_remove.cc (hA : P0.ArchTotal ar) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (W : CcR st H Cs OS Vc ia ie Ac s0 s) (a : A) (r i : U64)
    (hr : r ∈ H.replies) (hiT : i ∈ H.tcbs) (hri : L.mem s (rTcbA r) = i)
    (hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY) (hRV : RunVcpuInv st H.tcbs s) :
    ipc.reply_remove st ar s a r i ⦃ s' _ => CcR st H Cs OS Vc ia ie Ac s0 s' ∧
      L.mem s' (stA i) = sched.TS_INACTIVE ∧ (BK s') ∧ DMD st H Cs 0#u64 s s' ⦄ := by
  have R := W.1.1.1
  have h0 := R.sys.ly.h0
  have hp0 : ∀ {s1 : S} k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  refine WP.spec_mono (ipc.reply_remove.rp hA a r i R.blk h0 R.sym R.sys.vr hRV hr hiT hri hbor) ?_
  rintro ⟨s3, a2⟩ ⟨b3, d3, st3, -, -⟩
  try simp only [WP.uncurry'_pair]
  obtain ⟨W3, k3⟩ := RpWI.dmd I hc0 hks W.1 hp0 d3 b3
  exact ⟨⟨W3, W.2.trans' k3⟩, st3, b3, d3⟩

set_option maxHeartbeats 4000000 in
/-- **`unblock_check` of the replied-to thread's SC keeps `CcR`** (module docstring). -/
theorem sporadic.unblock_check.cc {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (W : CcR st H Cs OS Vc ia ie Ac s0 s) (t i : U64) (ht : t ∈ H.tcbs)
    (hi : i = L.mem s (scA t)) (hi0 : i ≠ 0#u64) (hiA : i ∈ Ac) :
    sporadic.unblock_check st s i ⦃ s' => CcR st H Cs OS Vc ia ie Ac s0 s' ∧ (BK s') ⦄ := by
  have R3 := W.1.1.1
  have h0 := R3.sys.ly.h0
  have hp0 : ∀ {s1 : S} k, H 0#u64 = some k → ¬ (ia ≤ (0#u64).val ∧ (0#u64).val < ie) →
      ∃ x ∈ OS, NamesA (capA st s1 x) 0#u64 k := fun k hk => by rw [h0] at hk; cases hk
  have b3 := R3.blk
  obtain ⟨⟨Q, R, q⟩, hB3, hX3, hS3, hSg3⟩ := id b3
  have hsc0 : L.mem s (scA t) ≠ 0#u64 := by rw [← hi]; exact hi0
  obtain ⟨hcS, -, -⟩ := hX3.2.2.bound t ht hsc0
  have hsc : i ∈ H.scs := by rw [hi]; exact hcS
  have hW : RefillsWF st s i (H.scBits i) := hS3.wf hsc hiA
  have hSCin : SCin st s H.omega i (H.scBits i) := ⟨hW, hX3.1.scW i hsc⟩
  have hN' := q.nodes _ q.cur
  have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
  have aR : Aligned (L.nodeA s layout.node.REPROGRAM) := nodeAt_aligned hN' (by rw [rp]; omega) (by rw [rp])
  have oR : Outside (L.nodeA s layout.node.REPROGRAM) i (H.scBits i) :=
    hSCin.node_out q.omega q.cur hN' (by rw [rp]; omega) (by rw [rp])
  refine WP.spec_mono (WP.spec_and (sporadic.unblock_check.all s t i q hB3 hX3 hS3 hSg3 ht hi hi0 hiA)
    (sporadic.unblock_check.fr hW ⟨aR, oR⟩)) fun s4 hh => ?_
  obtain ⟨⟨q4, hB4, hX4, hS4, hSg4, ea4, -, ei4, f4, -⟩, w4⟩ := hh
  have b4 : BK s4 := ⟨⟨Q, R, q4⟩, hB4, hX4, hS4, hSg4⟩
  have dd : DMD st H Cs 0#u64 s s4 := DMD.ofNone b3 h0 R3.sym R3.sys.vr
    (WritesIn.mono w4 fun b hb => by
      rcases hb with hb | rfl
      · exact Or.inl (K8.kw_sc hsc hb.inSC)
      · exact Or.inl (K8.kw_node q.cur (by rw [rp]; omega) (by rw [rp]; omega)))
    (LvF.of_wi (LvC.of_blk b3) w4 fun b hb => by
      rcases hb with hb | rfl
      · exact Or.inr ⟨i, hsc, hb⟩
      · exact Or.inl ⟨layout.node.REPROGRAM, by rw [rp]; omega, by rw [rp]; omega, by rw [rp]; omega, rfl⟩)
  obtain ⟨W4, k4⟩ := RpWI.dmd I hc0 hks W.1 hp0 dd b4
  exact ⟨⟨W4, W.2.trans' k4⟩, b4⟩

/-- **`reply_remove` keeps `PC` and `CcR`** (the hook `hRR` of `bxiPC`, `P := PC st t0`). -/
theorem ipc.reply_remove.pcc (hA : P0.ArchTotal ar) (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0)
    (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0)) (a : A) (r i : U64) (hr : r ∈ H.replies) (hiT : i ∈ H.tcbs)
    (hri : L.mem s (rTcbA r) = i) (hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY) (hRV : RunVcpuInv st H.tcbs s)
    (hP : PC st t0 s) (hC : CcR st H Cs OS Vc ia ie Ac s0 s) :
    Pres (fun s' => PC st t0 s' ∧ CcR st H Cs OS Vc ia ie Ac s0 s') Prod.fst (ipc.reply_remove st ar s a r i) :=
  fun Q hq => WP.spec_mono (WP.spec_and (ipc.reply_remove.pc hA t0 s a r i hC.1.1.1.blk hr hiT hri hbor hRV hP Q hq)
    (ipc.reply_remove.cc hA I hc0 hks hC a r i hr hiT hri hbor hRV)) fun _ ⟨⟨hq', hp⟩, hc⟩ => ⟨hq', hp, hc.1⟩

/-- **`unblock_check` keeps `PC` and `CcR`** (the hook `hUB` of `bxiPC`, `P := PC st t0`). -/
theorem sporadic.unblock_check.pcc (t0 : U64) {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs)
    (hks : HeapKsOff H (L.ksb s0)) (t i : U64) (ht : t ∈ H.tcbs) (hi : i = L.mem s (scA t)) (hi0 : i ≠ 0#u64)
    (hiA : i ∈ Ac) (hP : PC st t0 s) (hC : CcR st H Cs OS Vc ia ie Ac s0 s) :
    Pres (fun s' => PC st t0 s' ∧ CcR st H Cs OS Vc ia ie Ac s0 s') id (sporadic.unblock_check st s i) := by
  intro Q hq
  have b3 := hC.1.1.1.blk
  obtain ⟨⟨Qs, R, q⟩, hB3, hX3, hS3, hSg3⟩ := id b3
  refine WP.spec_mono (WP.spec_and (PC.unblock_check (Cs := Cs) (Ac := Ac) s t i q hB3 hX3 hS3 hSg3 ht hi hi0 hiA hP Q hq)
    (sporadic.unblock_check.cc I hc0 hks hC t i ht hi hi0 hiA)) fun _ ⟨⟨hq', hp⟩, hc⟩ => ⟨hq', hp, hc.1⟩

/-- **`do_ipc_transfer` at a `CcR` state: `XferPost`** (`xferCallX`; the placement is kept since `s0` by the `OS` words). -/
theorem ipc.do_ipc_transfer.ccx (hA : P0.ArchTotal ar) {Rp Nt Xq : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s0 s : S} (a : A) (P0 : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (W : CcR st H Cs OS Vc ia ie Ac s0 s)
    (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (hq : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s' ⦄ :=
  ipc.do_ipc_transfer.xferCallX hA a (P0.keepO W.2 W.1.1.1.ksb) hSA hTS W.1.1.1.sys W.1.1.1.sym hbk hs hr hq

/-- **`XferPost` keeps `PC`** (the scheduler words and the `STATE` / `IN_QUEUES` words of the current thread are kept). -/
theorem PC.xferPost {t0 : U64} {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S}
    (hP : PC st t0 s) (hcT : L.curW s ∈ H.tcbs)
    (h : XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s') : PC st t0 s' := by
  obtain ⟨-, -, -, -, -, ea, ec, ei, f, -⟩ := h
  refine hP.of_frames (Or.inl ea) ec ei ?_ ?_
  · rw [stA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)
  · rw [inqA_eq]; exact f _ hcT _ (by simp) (by simp) (by simp) (by simp)

/-- **`do_ipc_transfer` keeps `PC`, from a `CcR` state** (the hook `hXF` of `bxiPC`; its post also gives `XferPost`). -/
theorem ipc.do_ipc_transfer.pcc (hA : P0.ArchTotal ar) (t0 : U64) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S} (a : A)
    (P0 : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (W : CcR st H Cs OS Vc ia ie Ac s0 s) {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs)
    {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} (hq : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R)
    (hP : PC st t0 s) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' =>
      XferPost st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X Q R s s' ∧ PC st t0 s' ⦄ :=
  WP.spec_mono (ipc.do_ipc_transfer.ccx (Xq := ∅) hA a P0 hSA hTS W W.1.1.1.blk hs hr hq) fun _ h =>
    ⟨h, PC.xferPost hP hq.curT h⟩

/-- **`do_reply_transfer` keeps `SchedAct` and `BXI`, from the chain's per-call facts** (module docstring): `bxiPC` with `P := PC`,
`Cc := CcR s0`.  No `XferHyps` / `XferOKA`: the transfer's `XferPost` is `ipc.do_ipc_transfer.pcc` at the chain state, and the
`RunVcpuInv` at the start is a premise.  `hXGt`: the transfer keeps the guard `G` (trivial for `G := fun _ => True`; for `G := XG` its writes fall in `Cur0W`: the
message words, the cap slots, the sender's fault registers, which `XferHyps.buf/extra/slot/ins` give today).  **[S] `hTLC`**: the scheduling tail
(`reply_tail`, its timeout fault runs `send_fault_ipc`'s own transfer) keeps `BXI` and `PC` (`replyTailProg.pc` with `XferHyps`). -/
theorem ipc.do_reply_transfer.pcC {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s0 s : S}
    (hA : P0.ArchTotal ar) (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (hc0 : 0#u64 ∈ Cs) (hks : HeapKsOff H (L.ksb s0))
    (P0 : SysPlace st H Cs H.frame H.replies H.ntfns OS s0 extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (W : CcR st H Cs OS Vc ia ie Ac s0 s)
    (userOK : ∀ (Ac : Set U64) (s : S), BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s →
      UserOK st H.tcbs Cs H.omega H U s)
    (a : A) (ct r : U64) (grant : Bool)
    (G : S → Prop) (hGF : ∀ s s', G s → Foot st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' → G s')
    (hGD : ∀ s s', G s → FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' → G s')
    (hGW : ∀ s s', G s → WritesIn st s s' (Cur0W st H.tcbs Cs H.omega H H.frame H.scs H.scBits s) → G s')
    (hXGt : ∀ (s1 : S) (a1 : A) (snd ep badge : U64) (grant : Bool) (rcv : U64), CcR st H Cs OS Vc ia ie Ac s0 s1 →
      G s1 →
      ipc.do_ipc_transfer st ar s1 a1 snd ep badge grant rcv ⦃ s' => G s' ⦄)
    (hTLC : ∀ (s1 : S) (a1 : A) (i ft : U64), BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s1 →
      RTail st H.tcbs Ac s1 i → UserOK st H.tcbs Cs H.omega H U s1 →
      G s1 → i = L.mem s (rTcbA r) → PC st (L.mem s (rTcbA r)) s1 →
      replyTailProg ar st s1 a1 i ft ⦃ s' _ => BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        PC st (L.mem s (rTcbA r)) s' ⦄)
    (h : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hr : r ∈ H.replies)
    (hct : ct ∈ H.tcbs) (hRV : RunVcpuInv st H.tcbs s) (hG : G s)
    (hs : SchedAct st s) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ =>
      BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧ SchedAct st s' ⦄ := by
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
  refine WP.spec_mono (ipc.do_reply_transfer.bxiPC hA userOK G hGF hGD hGW (L.mem s (rTcbA r)) (PC st (L.mem s (rTcbA r)))
    (CcR st H Cs OS Vc ia ie Ac s0)
    (fun s1 a1 r1 i1 hb hr1 hi1 hrt hst hrv hp hc => ipc.reply_remove.pcc hA _ I hc0 hks a1 r1 i1 hr1 hi1 hrt hst hrv hp hc)
    (fun s1 t i Q R q hB hX hS hSg ht hi hi0 hiA hp hc => sporadic.unblock_check.pcc _ I hc0 hks t i ht hi hi0 hiA hp hc)
    (fun s1 a1 snd ep badge grant1 rcv Q R hsnd hrcv q hB hX hS hSg hU hG1 hp hc =>
      WP.spec_mono (WP.spec_and (ipc.do_ipc_transfer.pcc hA _ a1 P0 hSA hTS hc hsnd hrcv q hp)
        (hXGt s1 a1 snd ep badge grant1 rcv hc hG1)) fun _ ⟨⟨xp, pc⟩, xg⟩ => ⟨⟨xp, xg⟩, pc⟩)
    (fun s1 a1 rcv snd hb hr' hsnd hp => PC.handle_fault_reply s1 a1 rcv snd hb.1.choose_spec.choose_spec hr' hp)
    (fun s1 i v hb hi _ _ hp => PC.set_thread_state s1 i v hb.1.choose_spec.choose_spec hi hp)
    (fun s1 i hb hi hp => PC.clear_fault s1 i hb.1.choose_spec.choose_spec hi hp)
    hTLC s a ct r grant h hr hct hRV hG rfl ⟨hs, hcur0⟩ W) fun _ hh => ⟨hh.1, hh.2.1⟩

end Fl4ProofsA64.P1.W7.R.ST
