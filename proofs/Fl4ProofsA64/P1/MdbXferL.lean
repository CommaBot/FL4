/-
P1 (aarch64, gen 119): **IPC part 2 — the message transfer `do_ipc_transfer` keeps `SysL ∧ SymL`** (Architect's IPC
plan, gen-119 ruling item 1).

* **The message words over any invariant** (`I : S → Prop` with a receiver-register step and a buffer-word step):
  `msg.set_mr.gx`, `msg.copy_mrs.gx` (both loops), `faults.copy_mrs_fault.gx`, `faults.set_mrs_lookup_failure.gx`,
  `faults.trap_extra_mrs.gx` (with the sender's `FAULT_W1` step), `faults.set_mrs_fault.gx` (with the Timeout arm's
  `update_consumed` step at the start state), `ipc.do_fault_transfer.gx` — the shapes of QueueXfer's `.xs` lemmas
  over an abstract invariant (QueueXfer itself untouched: its cone is 227 modules). Reusable by the reply path.
* **`XJ … s0 s`** (record): `SysL ∧ SymL ∧ BlkOK` at `s` and no liveness word written since `s0` (`LvF none`).
  **`SysL.dfN`**: a `DFB` step writing no liveness word keeps `SysL ∧ SymL` (MdbLiveX's `SysL.dfT` with `IpcAl` by
  `IbK`); **`DFB.osk`** (a `DFB` step off the `OS` slots keeps every `OS` word). Steps: **`XJ.reg`** (a register of
  any thread: MdbRegL's `set_reg.dfX`, MdbLiveF's `regW_lv`, QueueDecTcb's `blk_rf`), **`XJ.buf`** (a word of a
  `BufIn` buffer: MdbRegRL's `BufIn.word`), **`XJ.fw1`** (a TCB's `FAULT_W1` word: MdbPacL's `tcb_wr_df` frame,
  QueueReplyX's `bxi_field`), **`XJ.cons`** (`update_consumed` of the sender's SC: a `DM 0` step, MdbDfM's
  `DM.ofLv` / `SysL.dfM`, needs the start state's `SysPlace` and `ScApart`), **`XJ.ins`** (`cdt.insert` of
  `derive_cap`'s result into a null covered CNode slot: MdbInsL's `sysLVU`, the derive facts by **`derive_insCU`**,
  `ensure_no_children` by MdbTreeK's `derive_cap.noDescU`).
* **`ipc.get_receive_slot.cov`**: the receive slot is `0` or a null `SlotCov` slot of `OS` (MdbIrqH's
  `cspace.lookup_slot.cov`, MdbCovL's `lookup_tgt_cov`); **`XD`** (the loop's destination facts: null, covered,
  off `BufS` / `EptS`, transported by `OSKeep`).
* **`ipc.transfer_caps.xj`** (at most one insert: the destination is reset to `0` after it; badge unwraps are buffer
  words), **`ipc.do_normal_transfer.xj`** (the sender's extra slots by MdbIrqH's `ipc.lookup_extra_caps.cov`: the
  ruled `hSC` holds at `lookup_extra_caps`' own output, so it is derived here, not assumed).
* Top **`ipc.do_ipc_transfer.xj`**: from `SysL ∧ SymL ∧ BlkOK` and the `SysPlace` of the start state,
  `do_ipc_transfer` ends in `XJ` (so `SysL ∧ SymL ∧ BlkOK`, every liveness word kept).

(gen 120, Architect ruling item 2, first part) **`XJX … Xq`**: `XJ` over QueueIpc's `BlkOKX … Xq` (the queue
invariant with the threads `Xq` excluded: `send_ipc` transfers after `ep_dequeue`, whose receiver is still blocked
but no longer queued). Every gen-119 step and top is proved over `Xq` (`XJX.reg` … `ipc.do_ipc_transfer.xjX`; the
proofs moved, `XJ`'s statements byte-identical, their proofs `XJ.toX` / `XJX.toJ` corollaries). The queue exclusion is
read by no step: the lower lemmas are generalised the same way, proofs moved and the old statements corollaries —
MdbLiveF `LvC.of_blkX`, MdbLiveT `ep_keptX`, MdbLiveM `ep_kept_kwdX`, MdbLiveW `LiveAg.ofCwNX`, MdbLiveK
`SymL.lv0X` / `SVL.cwX`, MdbIpcAl `ib_not_blkX` / `IbK.of_footDX`, MdbLiveX `SysL.dfTX`, MdbDfM `SysL.dfMDX` /
`DM.ofLvX`, MdbInsL `cdt.insert_with_cap.sysLVUX`, QueueSlots7 `blk_of_capwX`, QueueFoot8 `consumedW_allX` /
`K8.schedcontext.update_consumed.blkX` — plus `blk_rfX` (QueueIpc's `xfer_all`) and `blk_fw1X` (the `FAULT_W1`
write) here.

(gen 124, Architect ruling of 21:42Z on the gen-123 finding) **`XJX.fr` / `XJX.act`**: the transfer keeps every TCB
field from offset 3328 but `FAULT_W1` (3392) and the action word, since `s0` — what `send_ipc`'s tail reads at the
post-transfer state (the sender's `inqA` / `STATE` words, the receiver's `runVcpuA`, `actionW`). Proved at each step:
the registers by **`blk_rfXF`** (QueueIpc `xfer_all`'s frame, `blk_rfX` with it), the buffer words and the insert by
QueueSlots7 `blk_of_capwX`'s frame, `FAULT_W1` by `field_ne` / `ani_field`, `update_consumed` by
**`schedcontext.update_consumed.tfX`** (one SC word, outside the TCBs). `XJX.dfb` takes the step's frame;
`XJ.toX` now restarts at `s` (`XJX … ∅ s s`), the `XJ` steps rejoin by **`XJ.cat`**.

(W29) **`XJX.csc` / `XJX.q`**: the current SC word kept since `s0`, and every queue invariant (any excluded set `X`, any `Q R`)
at `s0` holds at `s` (per step: `xfer_all` for registers, `inv_of_capw` for buffer words and the insert, `inv_wr_field` for
`FAULT_W1`, `ring_bx` via **`schedcontext.update_consumed.cqX`** for the SC word). `XJX.dfb` takes the step's `csc` and `q`.

Named premises: none. **Case facts:** MdbDomQ's ruled `hTS` (`TcbSlotsOS H.tcbs OS`: the sender's and receiver's
CSpace-root and buffer slots are `OS` slots); `ScApart H.scs H.scBits OS` (state-free placement, as MdbDfM's tops).
No new case fact; `hSC` is derived.
-/
import Fl4ProofsA64.P1.MdbIrqH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The message words over any invariant -/

section gx
variable {I : S → Prop}

theorem msg.set_mr.gx {s : S} {y buf i v : U64} (h : I s)
    (hR : ∀ s r v, I s → r.val < 384 → obj.Tcb.set_reg st y s r v ⦃ I ⦄)
    (hB : buf ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s buf j v ⦃ I ⦄) (hi : i.val < 127) :
    msg.set_mr st s y buf i v ⦃ r => I r.2 ∧ r.1.val ≤ i.val + 4 ⦄ := by
  unfold msg.set_mr
  split
  · refine WP.spec_bind (msg.msg_register.lt i) fun r hr => ?_
    refine WP.spec_bind (hR s r v h hr) fun s1 h1 => ?_
    simp only [lift, bind_ok]
    refine (WP.spec_ok _).2 ⟨h1, ?_⟩
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  split
  · rename_i hne
    simp only [lift, bind_ok]
    refine WP.spec_bind (hB (by simpa using hne) s _ v h (by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega)) fun s1 h1 => ?_
    refine (WP.spec_ok _).2 ⟨h1, ?_⟩
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  · exact (WP.spec_ok _).2 ⟨h, by simp [msg.N_MSG_REGISTERS]⟩

theorem msg.copy_mrs.gx {s : S} {snd sb rcv rb n : U64} (h : I s)
    (hR : ∀ s r v, I s → r.val < 384 → obj.Tcb.set_reg st rcv s r v ⦃ I ⦄)
    (hB : rb ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s rb j v ⦃ I ⦄) :
    msg.copy_mrs st s snd sb rcv rb n ⦃ r => I r.2 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold msg.copy_mrs
  refine WP.spec_bind (Pₘ := fun y : S × U64 => I y.1) ?_ ?_
  · unfold msg.copy_mrs_loop0
    apply loop.spec_decr_nat (measure := fun y => 4 - y.2.val) (inv := fun y => I y.1)
    · rintro ⟨s1, j⟩ h1
      unfold msg.copy_mrs_loop0.body
      refine spec_ite (fun _ => spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 h1) fun _ => (WP.spec_ok _).2 h1
      have hj' : j.val < 4 := by simpa [msg.N_MSG_REGISTERS] using hj
      refine WP.spec_bind (msg.msg_register.lt j) fun rg hrg => ?_
      refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s1 rg hS) fun v _ => ?_
      refine WP.spec_bind (hR s1 rg v h1 hrg) fun s2 h2 => ?_
      step as ⟨j2, hj2⟩
      exact ⟨h2, by first | omega | (dsimp only; omega)⟩
    · exact h
  rintro ⟨s1, i⟩ h1
  try simp only [WP.uncurry'_pair]
  refine spec_ite (fun _ => (WP.spec_ok _).2 h1) fun h0 => spec_ite (fun _ => (WP.spec_ok _).2 h1) fun _ => ?_
  unfold msg.copy_mrs_loop1
  apply loop.spec_decr_nat (measure := fun y => 120 - y.2.val) (inv := fun y => I y.1)
  · rintro ⟨s2, j⟩ h2
    unfold msg.copy_mrs_loop1.body
    refine spec_ite (fun _ => spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 h2) fun _ => (WP.spec_ok _).2 h2
    have hj' : j.val < 120 := by simpa [msg.MSG_MAX_LENGTH] using hj
    step
    refine WP.spec_bind (P0.msg.buf_get.p0 st s2 sb i1 hS) fun v _ => ?_
    refine WP.spec_bind (hB h0 s2 i1 v h2 (by omega)) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 ⟨h3, by first | omega | (dsimp only; omega)⟩
  · exact h1

theorem usize_cast64 (j : Usize) : (UScalar.cast .U64 j).val = j.val := by
  have : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have := j.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by simp [Usize.size] at *; omega)

theorem faults.copy_mrs_fault.gx {s : S} {snd rcv buf : U64} {regs : Slice U64} (h : I s)
    (hR : ∀ s r v, I s → r.val < 384 → obj.Tcb.set_reg st rcv s r v ⦃ I ⦄)
    (hB : buf ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s buf j v ⦃ I ⦄)
    (hl : (Slice.len regs).val < 127) :
    faults.copy_mrs_fault st s snd rcv regs buf ⦃ I ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.copy_mrs_fault
  refine WP.spec_bind (Pₘ := fun y : S × Usize => I y.1) ?_ ?_
  · unfold faults.copy_mrs_fault_loop0
    apply loop.spec_decr_nat (measure := fun y => (Slice.len regs).val - y.2.val)
      (inv := fun y => I y.1 ∧ y.2.val ≤ (Slice.len regs).val)
    · rintro ⟨s1, j⟩ ⟨h1, hj1⟩
      unfold faults.copy_mrs_fault_loop0.body
      dsimp only
      refine spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 h1
      have hj' : j.val < (Slice.len regs).val := by simpa using hj
      simp only [lift, bind_ok]
      split
      · step with Aeneas.Std.Slice.index_usize_spec as ⟨r0, _⟩
        refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s1 r0 hS) fun v _ => ?_
        refine WP.spec_bind (msg.msg_register.lt _) fun rg hrg => ?_
        refine WP.spec_bind (hR s1 rg v h1 hrg) fun s2 h2 => ?_
        step as ⟨j2, hj2⟩
        exact ⟨h2, by omega, by omega⟩
      · exact (WP.spec_ok _).2 h1
    · exact ⟨h, by simp⟩
  rintro ⟨s1, i⟩ h1
  try simp only [WP.uncurry'_pair]
  refine spec_ite (fun hne => ?_) fun _ => (WP.spec_ok _).2 h1
  unfold faults.copy_mrs_fault_loop1
  apply loop.spec_decr_nat (measure := fun y => (Slice.len regs).val - y.2.val) (inv := fun y => I y.1)
  · rintro ⟨s2, j⟩ h2
    unfold faults.copy_mrs_fault_loop1.body
    dsimp only
    refine spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 h2
    have hj' : j.val < (Slice.len regs).val := by simpa using hj
    step with Aeneas.Std.Slice.index_usize_spec as ⟨r0, _⟩
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s2 r0 hS) fun v _ => ?_
    simp only [lift, bind_ok]
    refine WP.spec_bind (hB (by simpa using hne) s2 _ v h2 (by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, usize_cast64]; omega)) fun s3 h3 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨h3, by omega⟩
  · exact h1

theorem faults.set_mrs_lookup_failure.gx {s : S} {rcv buf off : U64} {lf : error.LookupFault} (h : I s)
    (hR : ∀ s r v, I s → r.val < 384 → obj.Tcb.set_reg st rcv s r v ⦃ I ⦄)
    (hB : buf ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s buf j v ⦃ I ⦄) (ho : off.val < 124) :
    faults.set_mrs_lookup_failure st s rcv buf lf off ⦃ r => I r.2 ⦄ := by
  unfold faults.set_mrs_lookup_failure
  have hk : ∀ k : U64, k.val < 4 → (core.num.U64.wrapping_add off k).val < 127 := fun k hk => by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have M : ∀ s k v, I s → k.val < 4 → msg.set_mr st s rcv buf (core.num.U64.wrapping_add off k) v ⦃ r => I r.2 ⦄ :=
    fun s k v h hk' => WP.spec_mono (msg.set_mr.gx h hR hB (hk k hk')) fun _ h' => h'.1
  refine WP.spec_bind (P0.error.LookupFault.type_code.p0 lf) fun i _ => ?_
  refine WP.spec_bind (msg.set_mr.gx (v := i) h hR hB (by omega)) ?_
  rintro ⟨i1, s1⟩ ⟨h1, -⟩
  try simp only [WP.uncurry'_pair]
  split
  · exact (WP.spec_ok _).2 h1
  all_goals try simp only [lift, bind_ok]
  · exact M s1 _ _ h1 (by simp)
  · refine WP.spec_bind (M s1 1#u64 _ h1 (by simp)) ?_
    rintro ⟨_, s2⟩ h2
    try simp only [WP.uncurry'_pair, lift, bind_ok]
    exact M s2 _ _ h2 (by simp)
  · refine WP.spec_bind (M s1 1#u64 _ h1 (by simp)) ?_
    rintro ⟨_, s2⟩ h2
    try simp only [WP.uncurry'_pair, lift, bind_ok]
    refine WP.spec_bind (M s2 2#u64 _ h2 (by simp)) ?_
    rintro ⟨_, s3⟩ h3
    try simp only [WP.uncurry'_pair, lift, bind_ok]
    exact M s3 _ _ h3 (by simp)

/-- `trap_extra_mrs`: the sender's `FAULT_W1` (`hF`), then the copy of X8..X31 into buffer words 14..37. -/
theorem faults.trap_extra_mrs.gx {s : S} {sx buf n : U64} (h : I s)
    (hF : ∀ s v, I s → I (L.wr s (wa sx 3392#u64) v))
    (hB : buf ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s buf j v ⦃ I ⦄) :
    faults.trap_extra_mrs st s sx buf n ⦃ r => I r.2 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.trap_extra_mrs
  refine spec_ite (fun _ => (WP.spec_ok _).2 h) fun h0 => ?_
  refine spec_ite (fun _ => (WP.spec_ok _).2 h) fun _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.flags.p0 st sx s hS) fun fl _ => ?_
  simp only [lift, bind_ok]
  refine spec_ite (fun _ => (WP.spec_ok _).2 h) fun _ => ?_
  refine WP.spec_bind (obj.Tcb.set_fault_w1.wr s sx 1#u64) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (Pₘ := I) ?_ fun s2 h2 =>
    WP.spec_bind P0.faults.TRAP_FULL_LENGTH.p0 fun _ _ => (WP.spec_ok _).2 h2
  unfold faults.trap_extra_mrs_loop
  apply loop.spec_decr_nat (measure := fun y => 24 - y.2.val) (inv := fun y => I y.1)
  · rintro ⟨s2, j⟩ h2
    unfold faults.trap_extra_mrs_loop.body
    have hl24 : (Slice.len (Array.to_slice faults.TRAP_EXTRA_MESSAGE)).val = 24 := by simp
    simp only [lift, bind_ok]
    refine spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 h2
    have hj' : j.val < 24 := by rw [← hl24]; simpa using hj
    have hl : j.val < faults.TRAP_EXTRA_MESSAGE.val.length := by
      rw [faults.TRAP_EXTRA_MESSAGE.property]; simpa using hj'
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ j hl) fun r0 _ => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st sx s2 r0 hS) fun v _ => ?_
    try simp only [lift, bind_ok]
    refine WP.spec_bind (hB h0 s2 _ v h2 (by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, usize_cast64, faults.TRAP_EXTRA_FIRST]
      omega)) fun s3 h3 => ?_
    step as ⟨j2, hj2⟩
    exact ⟨h3, by omega⟩
  · exact hF s _ h

set_option hygiene false in
/-- One `set_mr` of the receiver from the state of `hcur`. -/
local macro "gmr" : tactic => `(tactic| (
  refine WP.spec_bind (msg.set_mr.gx hcur hR hB (by simp)) ?_
  rintro ⟨_, s'⟩ ⟨hcur, -⟩
  try simp only [WP.uncurry'_pair]))

set_option hygiene false in
/-- The last `set_mr` of an arm. -/
local macro "gml" : tactic => `(tactic|
  exact WP.spec_mono (msg.set_mr.gx hcur hR hB (by simp)) fun _ h' => h'.1)

set_option maxHeartbeats 2000000 in
/-- **`set_mrs_fault` over any invariant** (QueueXfer's `set_mrs_fault.xs` shape): the receiver's registers and
buffer words, the sender's `FAULT_W1` (`hF`), and the Timeout arm's `update_consumed` of the sender's SC at the start
state (`hC`). -/
theorem faults.set_mrs_fault.gx {A : Type _} {ar : machine.Arch A} {s : S} {a : A} {snd rcv buf : U64} (h : I s)
    (hR : ∀ s r v, I s → r.val < 384 → obj.Tcb.set_reg st rcv s r v ⦃ I ⦄)
    (hB : buf ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s buf j v ⦃ I ⦄)
    (hF : ∀ s v, I s → I (L.wr s (wa snd 3392#u64) v))
    (hC : L.mem s (scA snd) ≠ 0#u64 → schedcontext.update_consumed st ar s a (L.mem s (scA snd)) ⦃ r => I r.2 ⦄) :
    faults.set_mrs_fault st ar s a snd rcv buf ⦃ r => I r.2 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold faults.set_mrs_fault
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s hS) fun ty _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_w0.p0 st snd s hS) fun w0 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_w1.p0 st snd s hS) fun w1 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_w2.p0 st snd s hS) fun w2 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.reg.p0 st snd s _ hS) fun pc _ => ?_
  have hcur := h
  split
  · gmr; gmr; gmr
    refine WP.spec_bind (P0.faults.lookup_failure.p0 st s' snd hS) fun lf _ => ?_
    exact faults.set_mrs_lookup_failure.gx hcur hR hB (by simp)
  split
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (faults.copy_mrs_fault.gx (snd := snd) h hR hB (by simp [faults.SYSCALL_MESSAGE]))
      fun s2 hcur => ?_
    gmr
    exact faults.trap_extra_mrs.gx hcur hF hB
  split
  · try simp only [lift, bind_ok]
    refine WP.spec_bind (faults.copy_mrs_fault.gx (snd := snd) h hR hB (by simp [faults.EXCEPTION_MESSAGE]))
      fun s2 hcur => ?_
    gmr; gml
  split
  · step with obj.Tcb.sc.spec as ⟨c, hc⟩
    simp only [obj.Sc.is_null, bind_ok]
    split
    · gml
    rename_i hne
    have hc0 : L.mem s (scA snd) ≠ 0#u64 := by rw [← hc]; simpa using hne
    refine WP.spec_bind (hc ▸ hC hc0) ?_
    rintro ⟨cons, s1⟩ h1
    try simp only [WP.uncurry'_pair]
    refine WP.spec_bind (msg.set_mr.gx h1 hR hB (by simp)) ?_
    rintro ⟨len, s2⟩ ⟨h2, hl2⟩
    try simp only [WP.uncurry'_pair]
    exact WP.spec_mono (msg.set_mr.gx h2 hR hB (by simp at hl2; omega)) fun _ h' => h'.1
  split
  · gmr; gmr
    split
    · split
      · gmr; gml
      · exact (WP.spec_ok _).2 hcur
    · exact (WP.spec_ok _).2 hcur
  split
  · gmr; gmr; gmr; gml
  split
  · gml
  split
  · split
    · gml
    · gml
  split
  · gml
  · exact (WP.spec_ok _).2 h

/-- **`do_fault_transfer` over any invariant**: `set_mrs_fault`, then the message info and the badge registers. -/
theorem ipc.do_fault_transfer.gx {A : Type _} {ar : machine.Arch A} {s : S} {a : A} {badge snd rcv rb : U64}
    (h : I s) (hR : ∀ s r v, I s → r.val < 384 → obj.Tcb.set_reg st rcv s r v ⦃ I ⦄)
    (hB : rb ≠ 0#u64 → ∀ s j v, I s → j.val < 128 → msg.buf_set st s rb j v ⦃ I ⦄)
    (hF : ∀ s v, I s → I (L.wr s (wa snd 3392#u64) v))
    (hC : L.mem s (scA snd) ≠ 0#u64 → schedcontext.update_consumed st ar s a (L.mem s (scA snd)) ⦃ r => I r.2 ⦄) :
    ipc.do_fault_transfer st ar s a badge snd rcv rb ⦃ I ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ipc.do_fault_transfer
  refine WP.spec_bind (faults.set_mrs_fault.gx h hR hB hF hC) ?_
  rintro ⟨sent, s1⟩ h1
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s1 hS) fun ft _ => ?_
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (Pₘ := I) ?_ fun s3 h3 => hR s3 _ _ h3 (by simp [layout.reg.BADGE, layout.reg.X0])
  unfold msg.set_msg_info
  exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
    hR s1 _ w h1 (by simp [layout.reg.MSG_INFO, layout.reg.X1])

end gx

/-! ## The receive slot and the insert -/

/-- **The receive slot is `0` or a null `SlotCov` slot of `OS`** (module docstring). -/
theorem ipc.get_receive_slot.cov {T Ω Sg Rp Nt : Set U64} {s : S} (hT : SlotTy st T Ω Sg H Rp Nt OS s) {t : U64}
    (ht : t ∈ OS) (buf : U64) :
    ipc.get_receive_slot st s t buf ⦃ d => d ≠ 0#u64 → d ∈ OS ∧ SlotCov st OS s d ∧ capA st s d = .Null ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ipc.get_receive_slot
  refine spec_ite (fun _ => (WP.spec_ok _).2 fun h => absurd rfl h) fun _ => ?_
  refine WP.spec_bind P0.msg.BUF_RECV_CNODE.p0 fun i _ => ?_
  refine WP.spec_bind (P0.msg.buf_get.p0 st s buf i hS) fun rc _ => ?_
  refine WP.spec_bind P0.msg.BUF_RECV_INDEX.p0 fun i1 _ => ?_
  refine WP.spec_bind (P0.msg.buf_get.p0 st s buf i1 hS) fun idx _ => ?_
  refine WP.spec_bind P0.msg.BUF_RECV_DEPTH.p0 fun i2 _ => ?_
  refine WP.spec_bind (P0.msg.buf_get.p0 st s buf i2 hS) fun dp _ => ?_
  refine WP.spec_bind (Pₘ := fun r => ∀ c, r = .Ok c → RootOK OS c ∧ Held st OS s c) ?_ fun r hr => ?_
  · unfold cspace.lookup_cap
    refine WP.spec_bind (cspace.lookup_slot.cov hT ht rc) fun r hr => ?_
    rcases r with r1 | lf
    · obtain ⟨hin, -⟩ := hr r1 rfl
      simp only
      rw [capA_eq, bind_ok]
      exact (WP.spec_ok _).2 fun c e => by
        cases e; exact ⟨RootOK.of_slot hT hin (capA_eq s _), r1.slot, hin, rfl⟩
    · exact (WP.spec_ok _).2 fun c e => by cases e
  rcases r with c | _
  · obtain ⟨hc, hh⟩ := hr c rfl
    simp only
    refine WP.spec_bind (lookup_tgt_cov hT c hc hh idx dp) fun r1 h1 => ?_
    rcases r1 with d | _
    · obtain ⟨hd, hcv⟩ := h1 d rfl
      simp only
      rw [capA_eq, bind_ok]
      by_cases hn : capA st s d = .Null
      · rw [hn, is_null_t, bind_ok]
        simp only [↓reduceIte]
        exact (WP.spec_ok _).2 fun _ => ⟨hd, hcv, hn⟩
      · rw [is_null_f hn, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).2 fun h => absurd rfl h
    · exact (WP.spec_ok _).2 fun h => absurd rfl h
  · exact (WP.spec_ok _).2 fun h => absurd rfl h

/-- **The loop's destination facts**: `0`, or a null `OS` slot, covered, off `BufS` / `EptS`. -/
def XD (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) (d : U64) : Prop :=
  d ≠ 0#u64 → d ∈ OS ∧ capA st s d = .Null ∧ (∃ z ∈ OS, CovZ (capA st s z) d) ∧ d ∉ BufS H.tcbs ∧ d ∉ EptS H.tcbs

theorem XD.keep {s s' : S} {d : U64} (h : XD st H OS s d) (k : OSKeep st OS s s') : XD st H OS s' d := fun hd => by
  obtain ⟨h1, h2, ⟨z, hz, hc⟩, h4, h5⟩ := h hd
  exact ⟨h1, by rw [k.capA h1]; exact h2, ⟨z, hz, by rw [k.capA hz]; exact hc⟩, h4, h5⟩

/-- **`derive_cap` gives the insert's facts** (`InsCU`, encoding, no descendants of an untyped source). -/
theorem derive_insCU {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS G par s) (hR : UtRev st OS s) {x : U64} (hx : x ∈ OS) :
    objects.derive_cap st s x (capA st s x) ⦃ r => ∀ nc, r = .Ok nc → nc ≠ .Null →
      InsCU nc (capA st s x) ∧ CapRt.EncWf nc ∧ (isUtA (capA st s x) = true → ∀ z, ¬ Mdb.Desc par z x) ⦄ := by
  have hwf : CapRt.EncWf (capA st s x) := CapRt.decodeF_encWf _ _
  have hU : objects.derive_cap st s x (capA st s x) ⦃ r => ∀ nc, r = .Ok nc →
      isUtA (capA st s x) = true → ∀ z, ¬ Mdb.Desc par z x ⦄ := by
    by_cases hu : isUtA (capA st s x) = true
    · obtain ⟨p, b, i, d, e⟩ := ut_cases hu
      rw [e]
      exact WP.spec_mono (objects.derive_cap.noDescU hO hT hR hx e) fun r h nc enc _ => h nc enc
    · exact WP.spec_mono (P0.objects.derive_cap.p0 st s x _ L.total) fun _ _ _ _ h => absurd h hu
  refine WP.spec_mono (spec_andA (spec_andA (spec_andA (objects.derive_cap.ue s x _) (objects.derive_cap.al s x _))
    (spec_andA (objects.derive_cap.nz s x _) (objects.derive_cap.fe s x _)))
    (spec_andA (spec_andA (objects.derive_cap.ua s x _) (objects.derive_cap.wf s x _ hwf)) hU)) ?_
  rintro r ⟨⟨⟨hu, ha⟩, hz, hf⟩, ⟨hua, hw⟩, hd⟩ nc e hn
  have hal := (ha nc e).ne hn
  have hc0 : capA st s x ≠ .Null := by rcases ha nc e with e' | ⟨-, h'⟩; exact absurd e' hn; exact h'
  exact ⟨⟨(hu nc e).ub, hal, hz nc e, hf nc e, (hua nc e).ne hn, hc0⟩, hw nc e, hd nc e⟩

section xq
variable {Xq : Set U64}

/-- (gen 120) QueueDecTcb's `blk_rf` over `BlkOKX` (QueueIpc's `xfer_all` reads no queue exclusion). -/
theorem blk_rfX {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {s s' : S}
    (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s) (w : WritesIn st s s' (XferFoot T ∅)) :
    BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s' := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := h
  obtain ⟨q', hB', hX', hS', hSg', -⟩ := xfer_all (U := ∅) q hB hX hS hSg (fun b hb => absurd hb (by simp)) w
  exact ⟨⟨Q, R, q'⟩, hB', hX', hS', hSg'⟩

/-- (gen 124) `blk_rfX` with QueueIpc `xfer_all`'s frame: the action word and the TCB fields from 3328 kept. -/
theorem blk_rfXF {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {s s' : S}
    (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s) (w : WritesIn st s s' (XferFoot T ∅)) :
    BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s' ∧ L.actionW s' = L.actionW s ∧
      ∀ y ∈ T, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa y K) = L.mem s (wa y K) := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := h
  obtain ⟨q', hB', hX', hS', hSg', ha, -, -, -, hf, -⟩ :=
    xfer_all (U := ∅) q hB hX hS hSg (fun b hb => absurd hb (by simp)) w
  exact ⟨⟨⟨Q, R, q'⟩, hB', hX', hS', hSg'⟩, ha, hf⟩

/-- (gen 124) `update_consumed` writes one SC word: every TCB field kept. -/
theorem schedcontext.update_consumed.tfX {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    {c : U64} (h : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s) (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem r.2 (wa y K) = L.mem s (wa y K) ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, -, hX, -, -⟩ := h
  have hO := hX.1
  obtain ⟨hP, hz⟩ := hO.sc c hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  have hal : Aligned (wa c layout.sc.CONSUMED) := by unfold Aligned; rw [hv, hcv]; omega
  have hin : InSC c (H.scBits c) (wa c layout.sc.CONSUMED) := ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  have ho := h0.omega _ (hO.scW c hc _ hal hin)
  have e : ∀ v, ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      L.mem (L.wr s (wa c layout.sc.CONSUMED) v) (wa y K) = L.mem s (wa y K) := fun _ y hy K hK h8' =>
    L.mem_wr_ne hal (field_aligned (h0.tcbs y hy) hK h8') (fun e => out_ne_field ho hy (h0.tcbs y hy) hK e.symm)
  unfold schedcontext.update_consumed
  step with obj.Sc.consumed.spec as ⟨x, _hx⟩
  split
  · step as ⟨y, hy⟩
    refine WP.spec_bind (obj.Sc.set_consumed.spec' s c y) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (hA.ticks_to_us a _) fun i _ => ?_
    exact (WP.spec_ok _).2 (e _)
  · refine WP.spec_bind (obj.Sc.set_consumed.spec' s c 0#u64) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (hA.ticks_to_us a _) fun i _ => ?_
    exact (WP.spec_ok _).2 (e _)

/-- (gen 120) A TCB's `FAULT_W1` word (offset 3392) keeps `BlkOKX` (QueueReplyX's `bxi_field` at that offset). -/
theorem blk_fw1X {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {s : S} {y v : U64}
    (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s) (hy : y ∈ T) :
    BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq (L.wr s (wa y 3392#u64) v) := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  obtain ⟨b1, b2⟩ := bx_field (K := 3392#u64) (v := v) h0 hB hX hSg.sub hy (by simp) (by simp) (by simp) (by simp)
  exact ⟨⟨Q, R, inv_wr_field h0 hy (by simp) (by simp) (by simp)⟩, b1, b2, SCsOK.field h0 hS hX hy (by simp) (by simp)
    (by simp), ⟨hSg.sub, fun b hb => by rw [L.ksb_wr]; exact hSg.ks b hb, fun o h1 h2 => by rw [L.ksb_wr]; exact hSg.ksΩ o h1 h2⟩⟩

/-! ## (gen 120) The invariant over `SchedQueuesInvX Xq` and its steps

The gen-119 proofs, moved: `BlkOKX … Xq` for `BlkOK` (the queue exclusion `Xq` is read by no step), so the
transfer runs after `send_ipc`'s `ep_dequeue`. -/

/-- **The transfer's invariant** (module docstring). -/
structure XJX (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac : Set U64) (Xq : Set U64)
    (s0 s : S) : Prop where
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  blk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s
  lv : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s0 s
  /-- (gen 124) Every TCB field from 3328 but the sender's `FAULT_W1` (3392) kept since `s0`. -/
  fr : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3392 →
    L.mem s (wa y K) = L.mem s0 (wa y K)
  /-- (gen 124) The action word kept since `s0`. -/
  act : L.actionW s = L.actionW s0
  /-- (W28) The current thread kept since `s0`. -/
  cur : L.curW s = L.curW s0
  /-- (W29) The current SC word kept since `s0`. -/
  csc : L.cscW s = L.cscW s0
  /-- (W29) Any queue invariant (any excluded set `X`, any `Q R`) at `s0` holds at `s`. -/
  q : ∀ (X : Set U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
    SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q R → SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R

theorem XJX.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (b : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s) : XJX st H Cs OS ia ie Ac Xq s s :=
  { sys := B, sym := Y, blk := b, lv := LvF.refl _ _, fr := (fun _ _ _ _ _ _ _ => rfl), act := rfl, cur := rfl, csc := rfl,
    q := (fun _ _ _ i => i) }

/-- **A `DFB` step writing no liveness word keeps `SysL ∧ SymL`** (`SysL.dfT`; `IpcAl` by `IbK`). -/
theorem SysL.dfNX {Bw : U64 → Prop} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hb : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hBw : ∀ b, Bw b → b ∈ H.omega ∧ b ∉ H.frame) (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (d : DFB st H Cs (L.curW s) ∅ Bw s s')
    (l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' := by
  obtain ⟨Q, R, q⟩ := hb.1
  have hSg := hb.2.2.2.2
  exact SysL.dfTX hH hO hb (Or.inr l) (fun _ h => absurd h (Set.notMem_empty _)) (fun b h => Or.inl (hBw b h)) hBo
    B Y d (B.ipc.keep (IbK.of_w q.tcbs d.w fun y hy hb' => by
      rcases hb' with (hk | ⟨o, ho, -, -, -⟩) | hw
      · exact ib_not_kw8 q (fun c hc => absurd hc (Set.notMem_empty c)) hSg.sub
          (fun e he => absurd he (Set.notMem_empty e)) hy (Or.inl hk)
      · exact absurd ho (Set.notMem_empty _)
      · exact ib_out q hy (q.omega _ (hBw _ hw).1) rfl))

/-- **A `DFB` step off the `OS` slots keeps every `OS` word.** -/
theorem DFB.oskX {c : U64} {Bw : U64 → Prop} {s s' : S} (hO : OSOK H.tcbs H.omega H.frame OS)
    (hb : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b) (d : DFB st H Cs c ∅ Bw s s') :
    OSKeep st OS s s' := by
  obtain ⟨Q, R, q⟩ := hb.1
  exact OSKeep.of_in hO d.w fun x hx b hb' h1 h2 hF => by
    rcases hF with (hk | ⟨o, ho, -, -, -⟩) | hw
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hb.2.2.2.2.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb' h1 h2
        (K8.KW.to7 hk)
    · exact absurd ho (Set.notMem_empty _)
    · exact hBo x hx b h1 h2 hw

section steps
variable {s0 : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
include hH hO

/-- The common end of a `DFB` step: `XJ` after it and every `OS` word kept. -/
theorem XJX.dfb {Bw : U64 → Prop} {s s' : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s)
    (hBw : ∀ b, Bw b → b ∈ H.omega ∧ b ∉ H.frame) (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (d : DFB st H Cs (L.curW s) ∅ Bw s s') (l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (b : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s')
    (fr : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3392 →
      L.mem s' (wa y K) = L.mem s (wa y K)) (ac : L.actionW s' = L.actionW s) (cu : L.curW s' = L.curW s)
    (cs : L.cscW s' = L.cscW s)
    (qs : ∀ (X : Set U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
      SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R → SchedQueuesInvX st H.tcbs Cs H.omega H X s' Q R) :
    XJX st H Cs OS ia ie Ac Xq s0 s' ∧ OSKeep st OS s s' :=
  have e := SysL.dfNX hH hO h.blk hBw hBo h.sys h.sym d l
  ⟨{ sys := e.1, sym := e.2, blk := b, lv := h.lv.trans0 l,
      fr := (fun y hy K k1 k2 k3 k4 => (fr y hy K k1 k2 k3 k4).trans (h.fr y hy K k1 k2 k3 k4)),
      act := ac.trans h.act, cur := cu.trans h.cur, csc := cs.trans h.csc,
      q := fun X Q R i => qs X Q R (h.q X Q R i) }, DFB.oskX hO h.blk hBo d⟩

/-- **A register of any thread** (module docstring). -/
theorem XJX.reg {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s) {t r v : U64} (ht : t ∈ H.tcbs) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ∧ OSKeep st OS s s' ⦄ :=
  by
  refine WP.spec_mono (WP.spec_and (obj.Tcb.set_reg.dfX (c := L.curW s) (Ko := ∅) (v := v) (LvC.of_blkX h.blk) ht hr)
    (regW_lv (LvC.of_blkX h.blk) (v := v) ht hr)) ?_
  rintro _ ⟨⟨d, w⟩, l⟩
  have e := blk_rfXF h.blk w
  obtain ⟨⟨Q0, R0, q0⟩, hB, hX, hS, hSg⟩ := h.blk
  have xa := fun (X : Set U64) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (i : SchedQueuesInvX st H.tcbs Cs H.omega H X _ Q R) =>
    xfer_all (U := ∅) i hB hX hS hSg (fun b hb => absurd hb (by simp)) w
  exact XJX.dfb hH hO (Bw := fun _ => False) h (fun _ h => h.elim) (fun _ _ _ _ _ h => h) (DFB.ofDF d) l
    e.1 (fun y hy K k1 k2 k3 _ => e.2.2 y hy K k1 k2 k3) e.2.1 (xa _ _ _ q0).2.2.2.2.2.2.1
    (xa _ _ _ q0).2.2.2.2.2.2.2.2.1 (fun X Q R i => (xa X Q R i).1)

/-- **A word of a `BufIn` buffer** (module docstring). -/
theorem XJX.buf {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s) {buf : U64} (hb : BufIn H OS buf) (h0 : buf ≠ 0#u64)
    {j v : U64} (hj : j.val < 128) :
    msg.buf_set st s buf j v ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ∧ OSKeep st OS s s' ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s _ v) fun s2 e => ?_
  subst e
  obtain ⟨hal, ptr, z, hp, h1, h2, -⟩ := id hb
  have hf := hH.fits ptr _ hp
  simp only [HKind.bits] at hf
  have hv : (wa buf (core.num.U64.wrapping_mul j 8#u64)).val = buf.val + 8 * j.val := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hW : RRBw buf (wa buf (core.num.U64.wrapping_mul j 8#u64)) :=
    ⟨h0, by unfold Aligned; rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega⟩
  have hBw : ∀ b, RRBw buf b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb' => (BufIn.word hH hb hb').1
  have w : WritesIn st s (L.wr s (wa buf (core.num.U64.wrapping_mul j 8#u64)) v) (RRBw buf) :=
    (writesIn_wr (st := st) (s := s) (v := v) hW.2.1).mono fun b e => by subst e; exact hW
  have C := LvC.of_blkX h.blk
  obtain ⟨b1, -, c1, d1, a1, f1, -⟩ := blk_of_capwX h.blk w fun b hb' => Or.inr (hBw b hb')
  exact XJX.dfb hH hO h hBw (fun x hx b h1 h2 hb' => (BufIn.word hH hb hb').2 x hx ⟨h1, h2⟩) (DFB.ofBw C w hBw)
    (LvF.ofCwN C w fun b _ hb' => Or.inl (Or.inr (hBw b hb'))) b1 (fun y hy K k1 k2 k3 _ => f1 y hy K (by omega) k2 k3)
    a1 c1 d1 (fun X Q R i => inv_of_capw i w fun b hb' => Or.inl (Or.inl (hBw b hb').1))

/-- **A TCB's `FAULT_W1` word** (module docstring). -/
theorem XJX.fw1 {s : S} (h : XJX st H Cs OS ia ie Ac Xq s0 s) {t v : U64} (ht : t ∈ H.tcbs) :
    XJX st H Cs OS ia ie Ac Xq s0 (L.wr s (wa t 3392#u64) v) := by
  have C := LvC.of_blkX h.blk
  have d : DF st H Cs (L.curW s) ∅ s (L.wr s (wa t 3392#u64) v) :=
    tcb_wr_df C ht (by simp) (by simp) (by simp) (by simp) (by unfold LvO; simp)
  have l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s (L.wr s (wa t 3392#u64) v) :=
    (LvF.wrT C (v := v) ht (K0 := 3392#u64) (by simp) (by simp) rfl).junk
      (fun _ _ h hO => by
        obtain ⟨-, e⟩ := h
        have hL : ¬ LvO (3392#u64).val := by unfold LvO; simp
        rw [e] at hO; exact hL hO)
      (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)
  obtain ⟨Q, R, q⟩ := h.blk.1
  have ha : Aligned (wa t 3392#u64) := field_aligned (q.tcbs t ht) (by simp) (by simp)
  exact (XJX.dfb hH hO (Bw := fun _ => False) h (fun _ h => h.elim) (fun _ _ _ _ _ h => h) (DFB.ofDF d) l
    (blk_fw1X h.blk ht) (fun y hy K _ k2 k3 k4 => L.mem_wr_ne ha (field_aligned (q.tcbs y hy) k2 k3)
      (fun e => field_ne (q.tcbs t ht) (q.tcbs y hy) (by simp) k2 (fun _ e' => k4 (by simp at e'; omega))
        (UScalar.eq_of_val_eq e)))
    (ani_field q.tcbs (q.nodes _ q.cur) ht (by simp) (by simp)).1
    (ani_field q.tcbs (q.nodes _ q.cur) ht (by simp) (by simp)).2.2
    (cscW_wr_field q.tcbs (q.nodes _ q.cur) ht (by simp) (by simp))
    (fun X Q R i => inv_wr_field (K := 3392#u64) i ht (by simp) (by simp) (by simp))).1

end steps

/-- (W29) `update_consumed` writes one SC word: the current SC word and every queue invariant kept (`ring_bx`). -/
theorem schedcontext.update_consumed.cqX {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    {c : U64} (h : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s) (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => L.cscW r.2 = L.cscW s ∧
      ∀ (X : Set U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
        SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R → SchedQueuesInvX st H.tcbs Cs H.omega H X r.2 Q R ⦄ := by
  obtain ⟨⟨Q0, R0, h0⟩, hB, hX, -, hSg⟩ := h
  have hO := hX.1
  obtain ⟨hP, hz⟩ := hO.sc c hc
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  have hal : Aligned (wa c layout.sc.CONSUMED) := by unfold Aligned; rw [hv, hcv]; omega
  have hin : InSC c (H.scBits c) (wa c layout.sc.CONSUMED) := ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  have hm := hO.scW c hc _ hal hin
  have e : ∀ v, L.cscW (L.wr s (wa c layout.sc.CONSUMED) v) = L.cscW s ∧
      ∀ (X : Set U64) (Q : U64 → U64 → List U64) (R : U64 → List U64),
        SchedQueuesInvX st H.tcbs Cs H.omega H X s Q R →
          SchedQueuesInvX st H.tcbs Cs H.omega H X (L.wr s (wa c layout.sc.CONSUMED) v) Q R := fun v =>
    ⟨cscW_wr_out h0 hm, fun X Q R i =>
      (ring_bx i hB hX hSg hc ((writesIn_wr (v := v) hal).mono fun b hb => Or.inr hb)).1⟩
  unfold schedcontext.update_consumed
  step with obj.Sc.consumed.spec as ⟨x, _hx⟩
  split
  · step as ⟨y, hy⟩
    refine WP.spec_bind (obj.Sc.set_consumed.spec' s c y) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (hA.ticks_to_us a _) fun i _ => ?_
    exact (WP.spec_ok _).2 (e _)
  · refine WP.spec_bind (obj.Sc.set_consumed.spec' s c 0#u64) fun s1 e1 => ?_
    subst e1
    refine WP.spec_bind (hA.ticks_to_us a _) fun i _ => ?_
    exact (WP.spec_ok _).2 (e _)

/-- **`update_consumed` of a heap SC at the start state** (module docstring): a `DM 0` step (no liveness word). -/
theorem XJX.cons {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {c : U64} (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => XJX st H Cs OS ia ie Ac Xq s r.2 ⦄ := by
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and (K8.schedcontext.update_consumed.blkX hA s a c h.blk hc)
    (schedcontext.update_consumed.lv hA s a c (LvC.of_blkX h.blk) hc))
    (schedcontext.update_consumed.tfX hA s a h.blk hc)) (schedcontext.update_consumed.cqX hA s a h.blk hc)) ?_
  rintro ⟨c1, s1⟩ ⟨⟨⟨⟨b1, f1, n1⟩, g1⟩, t1⟩, k1, k2⟩
  have hX := h.blk.2.2.1
  have d : DM st H Cs 0#u64 s s1 :=
    DM.ofLvX h.blk h.sys.ly.h0 h.sym (ValidReplies.lv h.sys.vr hX.2.1 g1 (fun _ _ hk => hk.elim)
      (fun _ _ hk => hk.elim) (BorK.of_lv g1 fun _ _ hk => hk.elim)) f1 g1 (fun _ _ hk => hk.elim)
      (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim) (fun _ _ hk => hk.elim)
  obtain ⟨B1, Y1⟩ := SysL.dfMDX P h.blk hSA (fun k hk => by rw [h.sys.ly.h0] at hk; cases hk) h.sys d.toDMD
  exact
    { sys := B1
      sym := Y1
      blk := b1
      lv := g1
      fr := (fun y hy K _ j2 j3 _ => t1 y hy K j2 j3)
      act := n1.1
      cur := n1.2.2
      csc := k1
      q := k2 }

set_option maxHeartbeats 2000000 in
/-- **`cdt.insert` of `derive_cap`'s result into the loop's destination** (module docstring). -/
theorem XJX.ins {s0 s : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (h : XJX st H Cs OS ia ie Ac Xq s0 s) {x d : U64} (hx : x ∈ OS) (hD : XD st H OS s d) (hd0 : d ≠ 0#u64)
    {G : List (List U64)} {par : U64 → Option U64} (hT : TreeA st OS G par s) {nc : capability.Cap}
    (C : InsCU nc (capA st s x)) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (hut : isUtA (capA st s x) = true → ∀ z, ¬ Mdb.Desc par z x) :
    cdt.insert st s nc x d ⦃ s' => XJX st H Cs OS ia ie Ac Xq s0 s' ⦄ := by
  obtain ⟨hdO, hdN, hcv, hdB, hdE⟩ := hD hd0
  have hxd : x ≠ d := fun e => C.nn (by rw [e]; exact hdN)
  have hS : MdbS st OS s := h.sys.sys.stz.1.1.mdbS
  obtain ⟨-, nn⟩ := hS.lnk hO hx
  have V : VcCap st Set.univ OS s := fun _ _ _ _ => Set.mem_univ _
  unfold cdt.insert
  rw [capA_eq, bind_ok]
  refine WP.spec_mono (spec_andA (cdt.insert_with_cap.sysLVUX (Vc := Set.univ) hH hO h.blk h.sys h.sym V hx hdO hxd
    (hO.canon hW hdO) rfl hdN (Or.inl hdB) (fun _ => hcv) hw hnc C (Or.inl hdE) hT hut)
    (cdt.insert_with_cap.lrF hO (LR.self s) hx hdO hxd (hO.canon hW hdO) rfl C.nn hw nn)) ?_
  rintro s' ⟨⟨B', Y', -⟩, w, -⟩
  obtain ⟨b1, -, c1, d1, a1, f1, -⟩ := blk_of_capwX h.blk w fun b hb => hb
  exact
    { sys := B'
      sym := Y'
      blk := b1
      lv := h.lv.trans0 (LvF.ofCwN (LvC.of_blkX h.blk) w fun _ _ hb => Or.inl hb)
      fr := (fun y hy K k1 k2 k3 k4 => (f1 y hy K (by omega) k2 k3).trans (h.fr y hy K k1 k2 k3 k4))
      act := a1.trans h.act
      cur := c1.trans h.cur
      csc := d1.trans h.csc
      q := fun X Q R i => inv_of_capw (h.q X Q R i) w fun b hb =>
        (hb : CapW H.tcbs H.omega H.frame b).elim Or.inr fun h' => Or.inl (Or.inl h'.1) }

/-! ## `transfer_caps` and the normal transfer (over `Xq`) -/

set_option maxHeartbeats 4000000 in
/-- **`transfer_caps`' loop keeps `XJ`** (module docstring): a badge unwrap is a buffer word, the one insert resets
the destination to `0`. -/
theorem ipc.transfer_caps_loop.xjX {s0 s : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hW : WinOK H.tcbs H.omega) {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rb : U64}
    {out : msginfo.MessageInfo} {dest i : U64} (h : XJX st H Cs OS ia ie Ac Xq s0 s) (hD : XD st H OS s dest)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hb : BufIn H OS rb) (h0 : rb ≠ 0#u64) :
    ipc.transfer_caps_loop st s extra ep rb out dest i ⦃ r => XJX st H Cs OS ia ie Ac Xq s0 r.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold ipc.transfer_caps_loop
  apply loop.spec_decr_nat (measure := fun y => 3 - y.2.2.2.val)
    (inv := fun y => XJX st H Cs OS ia ie Ac Xq s0 y.1 ∧ XD st H OS y.1 y.2.2.1)
  · rintro ⟨s1, o1, d1, j⟩ ⟨h1, hd1⟩
    unfold ipc.transfer_caps_loop.body
    refine spec_ite (fun hj => ?_) fun _ => (WP.spec_ok _).2 h1
    have hj' : j.val < 3 := by simpa using hj
    have hl : (UScalar.cast .Usize j).val < extra.val.length := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> simp [e]
      rw [extra.property, UScalar.cast_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
    simp only [lift, bind_ok]
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra _ hl) fun sl hsl => ?_
    simp only [obj.Slot.is_null, bind_ok]
    refine spec_ite (fun _ => (WP.spec_ok _).2 h1) fun hsl0 => ?_
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra _ hl) fun x hxs => ?_
    have hxO : x ∈ OS := hx x (hxs ▸ List.getElem_mem hl) (by rw [hxs, ← hsl]; simpa using hsl0)
    rw [capA_eq, bind_ok]
    refine WP.spec_bind (P0.ipc.unwrapped_badge.p0 (capA st s1 x) ep) fun o _ => ?_
    rcases o with _ | badge
    · simp only [obj.Slot.is_null, bind_ok]
      refine spec_ite (fun _ => (WP.spec_ok _).2 h1) fun hd0 => ?_
      have hd0' : d1 ≠ 0#u64 := by simpa using hd0
      obtain ⟨G, par, hT⟩ := h1.sys.sys.stz.1.1.tu
      refine WP.spec_bind (derive_insCU hO hT h1.sys.sys.stz.1.2.1 hxO) fun r hr => ?_
      rcases r with c | _
      · simp only
        by_cases hc0 : c = .Null
        · subst hc0
          rw [is_null_t, bind_ok]
          simp only [↓reduceIte]
          exact (WP.spec_ok _).2 h1
        rw [is_null_f hc0, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨C, hw, hut⟩ := hr c rfl hc0
        refine WP.spec_bind (XJX.ins hH hO hW h1 hxO hd1 hd0' hT C hw hc0 hut) fun s2 h2 => ?_
        step
        exact ⟨h2, fun h => absurd rfl h, by omega⟩
      · exact (WP.spec_ok _).2 h1
    · simp only [msg.BUF_CAPS, msg.BUF_USER_DATA, msg.MSG_MAX_LENGTH]
      step
      step
      try simp only [lift, bind_ok]
      have hix : (core.num.U64.wrapping_add i3 j).val < 128 := by
        simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
      refine WP.spec_bind (XJX.buf hH hO h1 hb h0 (v := badge) hix) fun s2 ⟨h2, k2⟩ => ?_
      step*
      exact ⟨h2, hd1.keep k2, by omega⟩
  · exact ⟨h, hD⟩

/-- **The normal transfer's state facts besides `XJ`**: every `OS` word kept since `s1` (no insert yet). -/
def XKoX (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac : Set U64) (Xq : Set U64)
    (s0 s1 s : S) : Prop :=
  XJX st H Cs OS ia ie Ac Xq s0 s ∧ OSKeep st OS s1 s

set_option maxHeartbeats 4000000 in
/-- **`do_normal_transfer` keeps `XJ`** (module docstring; `hTS` for the two threads' slots). -/
theorem ipc.do_normal_transfer.xjX {Rp Nt : Set U64} {s : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hW : WinOK H.tcbs H.omega) (hTy : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hTS : TcbSlotsOS H.tcbs OS)
    (h : XJX st H Cs OS ia ie Ac Xq s s) {snd sb ep badge rcv rb : U64} {grant : Bool} (hs : snd ∈ H.tcbs)
    (hr : rcv ∈ H.tcbs) (hb : rb ≠ 0#u64 → BufIn H OS rb) :
    ipc.do_normal_transfer st s snd sb ep badge grant rcv rb ⦃ s' => XJX st H Cs OS ia ie Ac Xq s s' ⦄ := by
  have hP : P0.StoreTotal st := L.total
  have hR : ∀ s1 s2 r v, XKoX st H Cs OS ia ie Ac Xq s s1 s2 → r.val < 384 →
      obj.Tcb.set_reg st rcv s2 r v ⦃ XKoX st H Cs OS ia ie Ac Xq s s1 ⦄ := fun _ _ _ _ h2 hr' =>
    WP.spec_mono (XJX.reg hH hO h2.1 hr hr') fun _ ⟨h3, k3⟩ => ⟨h3, OSKeep.trans' h2.2 k3⟩
  have hB : rb ≠ 0#u64 → ∀ s1 s2 j v, XKoX st H Cs OS ia ie Ac Xq s s1 s2 → j.val < 128 →
      msg.buf_set st s2 rb j v ⦃ XKoX st H Cs OS ia ie Ac Xq s s1 ⦄ := fun h0 _ _ _ _ h2 hj =>
    WP.spec_mono (XJX.buf hH hO h2.1 (hb h0) h0 hj) fun _ ⟨h3, k3⟩ => ⟨h3, OSKeep.trans' h2.2 k3⟩
  have hs0 : snd ∈ OS := by have := hTS snd hs 0#u64 (by simp); rwa [slotIdx0] at this
  have hr0 : rcv ∈ OS := by have := hTS rcv hr 0#u64 (by simp); rwa [slotIdx0] at this
  unfold ipc.do_normal_transfer
  refine WP.spec_bind (P0.msg.msg_info.p0 st s snd hP) fun tag _ => ?_
  refine WP.spec_bind (Pₘ := fun e : Aeneas.Std.Array obj.Slot 3#usize => ∀ x ∈ e.val, x ≠ 0#u64 → x ∈ OS)
    ?_ fun extra hx => ?_
  · split
    · refine WP.spec_bind (ipc.lookup_extra_caps.cov hTy hs0 sb tag) fun r hr' => ?_
      rcases r with e | _
      · exact (WP.spec_ok _).2 fun x hx h0 => (hr' e rfl x hx h0).1
      · exact (WP.spec_ok _).2 fun x hx h0 => absurd (by simpa [ipc.NO_EXTRA_CAPS] using hx) h0
    · exact (WP.spec_ok _).2 fun x hx h0 => absurd (by simpa [ipc.NO_EXTRA_CAPS] using hx) h0
  refine WP.spec_bind (msg.copy_mrs.gx (I := XKoX st H Cs OS ia ie Ac Xq s s) (snd := snd) (sb := sb) (n := tag.length)
    ⟨h, OSKeep.rfl' _⟩ (hR s) (fun h0 => hB h0 s)) ?_
  rintro ⟨n, s1⟩ ⟨h1, k1⟩
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (Pₘ := fun r : msginfo.MessageInfo × S => XJX st H Cs OS ia ie Ac Xq s r.2) ?_ ?_
  · unfold ipc.transfer_caps
    refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun out _ => ?_
    have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
    refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun x0 _ => ?_
    simp only [obj.Slot.is_null, bind_ok]
    refine spec_ite (fun _ => (WP.spec_ok _).2 h1) fun _ => spec_ite (fun _ => (WP.spec_ok _).2 h1) fun h0 => ?_
    have hTy1 := hTy.keep k1
    refine WP.spec_bind (ipc.get_receive_slot.cov hTy1 hr0 rb) fun d hd => ?_
    have hD : XD st H OS s1 d := fun hd0 => by
      obtain ⟨hdO, hcv, hdN⟩ := hd hd0
      have hof := SlotCov.offs hH h1.sys hcv
      exact ⟨hdO, hdN, SlotCov.covZ hO hTy1 h1.sys.sys.stz.1.1 hdO hcv, hof.2.2, hof.2.1⟩
    refine WP.spec_bind (ipc.transfer_caps_loop.xjX (out := out) (i := 0#u64) hH hO hW h1 hD hx (hb h0) h0) ?_
    rintro ⟨s2, o2, i⟩ h2
    exact (WP.spec_ok _).2 h2
  rintro ⟨out, s2⟩ h2
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (Pₘ := XJX st H Cs OS ia ie Ac Xq s) ?_ fun s3 h3 =>
    WP.spec_mono (XJX.reg hH hO h3 hr (by simp [layout.reg.BADGE, layout.reg.X0])) fun _ h' => h'.1
  unfold msg.set_msg_info
  exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
    WP.spec_mono (XJX.reg hH hO h2 hr (v := w) (by simp [layout.reg.MSG_INFO, layout.reg.X1])) fun _ h' => h'.1

/-! ## The top (over `Xq`) -/

set_option maxHeartbeats 4000000 in
/-- **`do_ipc_transfer` keeps `SysL ∧ SymL ∧ BlkOK`, writing no liveness word** (module docstring; `hTS`,
`ScApart`). -/
theorem ipc.do_ipc_transfer.xjX {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hbk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => XJX st H Cs OS ia ie Ac Xq s s' ⦄ := by
  have hP : P0.StoreTotal st := L.total
  have h := XJX.start B Y hbk
  have hH := P.heap
  have hO := P.os
  unfold ipc.do_ipc_transfer
  have hsb : sbA rcv ∈ OS := by rw [sbA_slotIdx]; exact hTS rcv hr 2#u64 (by simp)
  refine WP.spec_bind (lookup_bufIn B hH hsb (B.ipc rcv hr)) fun rb hb => ?_
  refine WP.spec_bind (P0.obj.Tcb.fault_type.p0 st snd s hP) fun ft _ => ?_
  split
  · refine WP.spec_bind (P0.msg.lookup_ipc_buffer.p0 st s false snd hP) fun sb _ => ?_
    exact ipc.do_normal_transfer.xjX hH hO P.win P.ty hTS h hs hr hb
  · exact ipc.do_fault_transfer.gx h (fun _ _ _ h' hr' => WP.spec_mono (XJX.reg hH hO h' hr hr') fun _ h'' => h''.1)
      (fun h0 _ _ _ h' hj => WP.spec_mono (XJX.buf hH hO h' (hb h0) h0 hj) fun _ h'' => h''.1)
      (fun _ _ h' => XJX.fw1 hH hO h' hs)
      (fun hc0 => XJX.cons hA a P hSA h ((hbk.2.2.1.2.2.bound snd hs hc0).1))

end xq

/-! ## The invariant and its steps (gen 119; the `Xq = ∅` instances) -/

/-- **The transfer's invariant** (module docstring). -/
structure XJ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s0 s : S) : Prop where
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
  lv : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s0 s

/-- (gen 120) `XJ` is `XJX` with no queue exclusion; (gen 124) restarted at `s` (`XJX.fr` / `.act` from `s`). -/
theorem XJ.toX {s0 s : S} (h : XJ st H Cs OS ia ie Ac s0 s) : XJX st H Cs OS ia ie Ac ∅ s s :=
  { sys := h.sys, sym := h.sym, blk := h.blk, lv := LvF.refl _ _, fr := (fun _ _ _ _ _ _ _ => rfl), act := rfl, cur := rfl,
    csc := rfl, q := fun _ _ _ i => i }

theorem XJX.toJ {s0 s : S} (h : XJX st H Cs OS ia ie Ac ∅ s0 s) : XJ st H Cs OS ia ie Ac s0 s :=
  ⟨h.sys, h.sym, h.blk, h.lv⟩

/-- (gen 124) An `XJ` run to `s`, then an `XJX` run from `s`. -/
theorem XJ.cat {s0 s s' : S} (h : XJ st H Cs OS ia ie Ac s0 s) (e : XJX st H Cs OS ia ie Ac ∅ s s') :
    XJ st H Cs OS ia ie Ac s0 s' :=
  ⟨e.sys, e.sym, e.blk, h.lv.trans0 e.lv⟩

theorem XJ.start {s : S} (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (b : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) : XJ st H Cs OS ia ie Ac s s :=
  ⟨B, Y, b, LvF.refl _ _⟩

/-- **A `DFB` step writing no liveness word keeps `SysL ∧ SymL`** (`SysL.dfT`; `IpcAl` by `IbK`). -/
theorem SysL.dfN {Bw : U64 → Prop} {s s' : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hBw : ∀ b, Bw b → b ∈ H.omega ∧ b ∉ H.frame) (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (d : DFB st H Cs (L.curW s) ∅ Bw s s')
    (l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') :
    SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' :=
  SysL.dfNX hH hO hb hBw hBo B Y d l

/-- **A `DFB` step off the `OS` slots keeps every `OS` word.** -/
theorem DFB.osk {c : U64} {Bw : U64 → Prop} {s s' : S} (hO : OSOK H.tcbs H.omega H.frame OS)
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b) (d : DFB st H Cs c ∅ Bw s s') :
    OSKeep st OS s s' :=
  DFB.oskX hO hb hBo d

section steps
variable {s0 : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
include hH hO

/-- The common end of a `DFB` step: `XJ` after it and every `OS` word kept. -/
theorem XJ.dfb {Bw : U64 → Prop} {s s' : S} (h : XJ st H Cs OS ia ie Ac s0 s)
    (hBw : ∀ b, Bw b → b ∈ H.omega ∧ b ∉ H.frame) (hBo : ∀ x ∈ OS, ∀ b, x.val ≤ b.val → b.val < x.val + 32 → ¬ Bw b)
    (d : DFB st H Cs (L.curW s) ∅ Bw s s') (l : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s')
    (b : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    XJ st H Cs OS ia ie Ac s0 s' ∧ OSKeep st OS s s' :=
  have e := SysL.dfN hH hO h.blk hBw hBo h.sys h.sym d l
  ⟨⟨e.1, e.2, b, h.lv.trans0 l⟩, DFB.osk hO h.blk hBo d⟩

/-- **A register of any thread** (module docstring). -/
theorem XJ.reg {s : S} (h : XJ st H Cs OS ia ie Ac s0 s) {t r v : U64} (ht : t ∈ H.tcbs) (hr : r.val < 384) :
    obj.Tcb.set_reg st t s r v ⦃ s' => XJ st H Cs OS ia ie Ac s0 s' ∧ OSKeep st OS s s' ⦄ :=
  WP.spec_mono (XJX.reg hH hO h.toX ht hr) fun _ e => ⟨h.cat e.1, e.2⟩

/-- **A word of a `BufIn` buffer** (module docstring). -/
theorem XJ.buf {s : S} (h : XJ st H Cs OS ia ie Ac s0 s) {buf : U64} (hb : BufIn H OS buf) (h0 : buf ≠ 0#u64)
    {j v : U64} (hj : j.val < 128) :
    msg.buf_set st s buf j v ⦃ s' => XJ st H Cs OS ia ie Ac s0 s' ∧ OSKeep st OS s s' ⦄ :=
  WP.spec_mono (XJX.buf hH hO h.toX hb h0 hj) fun _ e => ⟨h.cat e.1, e.2⟩

/-- **A TCB's `FAULT_W1` word** (module docstring). -/
theorem XJ.fw1 {s : S} (h : XJ st H Cs OS ia ie Ac s0 s) {t v : U64} (ht : t ∈ H.tcbs) :
    XJ st H Cs OS ia ie Ac s0 (L.wr s (wa t 3392#u64) v) :=
  h.cat (XJX.fw1 hH hO h.toX ht)

end steps

/-- **`update_consumed` of a heap SC at the start state** (module docstring): a `DM 0` step (no liveness word). -/
theorem XJ.cons {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (h : XJ st H Cs OS ia ie Ac s s) {c : U64} (hc : c ∈ H.scs) :
    schedcontext.update_consumed st ar s a c ⦃ r => XJ st H Cs OS ia ie Ac s r.2 ⦄ :=
  WP.spec_mono (XJX.cons hA a P hSA h.toX hc) fun _ e => e.toJ

set_option maxHeartbeats 2000000 in
/-- **`cdt.insert` of `derive_cap`'s result into the loop's destination** (module docstring). -/
theorem XJ.ins {s0 s : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (h : XJ st H Cs OS ia ie Ac s0 s) {x d : U64} (hx : x ∈ OS) (hD : XD st H OS s d) (hd0 : d ≠ 0#u64)
    {G : List (List U64)} {par : U64 → Option U64} (hT : TreeA st OS G par s) {nc : capability.Cap}
    (C : InsCU nc (capA st s x)) (hw : CapRt.EncWf nc) (hnc : nc ≠ .Null)
    (hut : isUtA (capA st s x) = true → ∀ z, ¬ Mdb.Desc par z x) :
    cdt.insert st s nc x d ⦃ s' => XJ st H Cs OS ia ie Ac s0 s' ⦄ :=
  WP.spec_mono (XJX.ins hH hO hW h.toX hx hD hd0 hT C hw hnc hut) fun _ e => h.cat e

/-! ## `transfer_caps` and the normal transfer -/

set_option maxHeartbeats 4000000 in
/-- **`transfer_caps`' loop keeps `XJ`** (module docstring): a badge unwrap is a buffer word, the one insert resets
the destination to `0`. -/
theorem ipc.transfer_caps_loop.xj {s0 s : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hW : WinOK H.tcbs H.omega) {extra : Aeneas.Std.Array obj.Slot 3#usize} {ep rb : U64}
    {out : msginfo.MessageInfo} {dest i : U64} (h : XJ st H Cs OS ia ie Ac s0 s) (hD : XD st H OS s dest)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hb : BufIn H OS rb) (h0 : rb ≠ 0#u64) :
    ipc.transfer_caps_loop st s extra ep rb out dest i ⦃ r => XJ st H Cs OS ia ie Ac s0 r.1 ⦄ :=
  WP.spec_mono (ipc.transfer_caps_loop.xjX hH hO hW h.toX hD hx hb h0) fun _ e => h.cat e

/-- **The normal transfer's state facts besides `XJ`**: every `OS` word kept since `s1` (no insert yet). -/
def XKo (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (Ac : Set U64)
    (s0 s1 s : S) : Prop :=
  XJ st H Cs OS ia ie Ac s0 s ∧ OSKeep st OS s1 s

set_option maxHeartbeats 4000000 in
/-- **`do_normal_transfer` keeps `XJ`** (module docstring; `hTS` for the two threads' slots). -/
theorem ipc.do_normal_transfer.xj {Rp Nt : Set U64} {s : S} (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS)
    (hW : WinOK H.tcbs H.omega) (hTy : SlotTy st H.tcbs H.omega H.frame H Rp Nt OS s) (hTS : TcbSlotsOS H.tcbs OS)
    (h : XJ st H Cs OS ia ie Ac s s) {snd sb ep badge rcv rb : U64} {grant : Bool} (hs : snd ∈ H.tcbs)
    (hr : rcv ∈ H.tcbs) (hb : rb ≠ 0#u64 → BufIn H OS rb) :
    ipc.do_normal_transfer st s snd sb ep badge grant rcv rb ⦃ s' => XJ st H Cs OS ia ie Ac s s' ⦄ :=
  WP.spec_mono (ipc.do_normal_transfer.xjX hH hO hW hTy hTS h.toX hs hr hb) fun _ e => e.toJ

/-! ## The top -/

set_option maxHeartbeats 4000000 in
/-- **`do_ipc_transfer` keeps `SysL ∧ SymL ∧ BlkOK`, writing no liveness word** (module docstring; `hTS`,
`ScApart`). -/
theorem ipc.do_ipc_transfer.xj {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hbk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    {snd ep badge rcv : U64} {grant : Bool} (hs : snd ∈ H.tcbs) (hr : rcv ∈ H.tcbs) :
    ipc.do_ipc_transfer st ar s a snd ep badge grant rcv ⦃ s' => XJ st H Cs OS ia ie Ac s s' ⦄ :=
  WP.spec_mono (ipc.do_ipc_transfer.xjX hA a P hSA hTS B Y hbk hs hr) fun _ e => e.toJ

end ST
end R
end W7

end

end Fl4ProofsA64.P1
