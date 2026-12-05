/-
P1 (aarch64, gen 109): **TCB ReadRegisters keeps `SysL ∧ SymL`** (Architect ruling of 2026-11-29 08:04Z, item 1),
and the arm table `DecArmL` / `armL` (moved here from MdbDfM, which this module imports).

* **GetBreakpoint is not a separate AArch64 arm (found, not coded):** on AArch64 `fl4_abi.label.TCBGetBreakpoint`,
  `TCBSetBreakpoint`, `TCBConfigureSingleStepping` and `TCBSetEPTRoot` are all `U64::MAX` (the methods are not in
  the AArch64 configuration), and `tcb.decode` tests `TCBSetEPTRoot` third, so a message with that label runs the
  SetEPTRoot arm (an `Ept` level-0 cap: `derive_cap`, `cdt.delete` of the target's EPT slot, `cdt.insert`) — a
  cap-slot-writing arm (ruling item 2), not the stall-and-error `decode_get_breakpoint`. It is covered with
  SetEPTRoot.
* **ReadRegisters** (tcb.rs:241–290, 507–522): the stall, the caller's restart (MdbDfM's `RsR`), the optional
  `suspend` of the target (a MdbDfM `DM t` step, `SysL.dfM`; case fact `hrv` for the target, as TCB Suspend's), then
  `lookup_ipc_buffer`, the copy loops (registers of the caller and words of its IPC buffer), the message info and the
  caller set running — one MdbLiveX **`DFB`** step from the state after the optional suspend (`SysL.dfB`), its extra
  words **`RRBw buf`**: the 128 words of the caller's IPC buffer.
* **`BufIn H OS b`**: `b` is 1024-aligned and `[b, b + 1024)` lies in a frame object of `H` (an `other` object)
  whose interval is off every `OS` slot. **`lookup_bufIn`**: on `SysL`, the caller's buffer slot an `OS` slot (`hTS`)
  and its `IPC_BUFFER` word 1024-aligned (`hIA`), `lookup_ipc_buffer` returns `0` or a `BufIn` buffer — a non-device
  read-write frame cap of the slot names a frame object of size `2 ^ bits ≥ 4096` (`SysL.sys.fr`), its interval off
  the `OS` slots (`SysL.fo`); the in-frame offset `w mod 2 ^ bits` is 1024-aligned below `2 ^ bits`. `BufHold` is not
  needed (every other cap gives `0`). **`BufIn.word`**: an aligned word of the buffer is a word of `Ω \ Sg` (MdbFpuL's
  `frame_word`, `HeapOK.disj`) off every `OS` slot.
* **`OthF`**, **`sched.suspend.othF`**: `suspend t` keeps every field of every other thread off the four queue
  links (QueueCancel's `KeepT` of `cancel_ipc` / `set_thread_state`, the `FAULT_IP` and `YIELD_TO` writes of `t`,
  QueueInv's `field_qfoot`, the yielded-to SC's word) — so the caller's `STATE`, `IPC_BUFFER` word and buffer slot
  survive the target's suspend.
* **`RRI`** (the write phase's invariant: a `DFB` step from the base and `BlkOK`), **`RRI.reg`** (MdbRegL's
  `set_reg.dfX`, QueueDecTcb's `blk_rf`), **`RRI.buf`** (one buffer word: `DFB.ofBw`, QueueSlots7's `blk_of_capw`),
  the loops by QueueDecTcbRR's `tcb.read_registers_loopK.gen`.
* Tops **`tcb.read_registers.sysL`**, **`tcb.decode_read_registers.sysL`**, **`tcb.decode.readRegsL`**,
  **`syscall.decode_invocation.readRegs_sysL`**.

Named premises: none. **Case facts (reported; owed at the entry layer, with `hTS`, `hrv` and `FrMiss`):**
* **`hIA`** (ruled): the caller's `IPC_BUFFER` word (TCB offset 3512) is `≡ 0 mod 1024` at the decode's state
  (`check_valid_ipc_buffer`, tcb.rs `install_buffer`; `0` satisfies it). Carried in **`IpcBufC`** with
* **`hTS`** (MdbDomQ's `TcbSlotsOS H.tcbs OS`, the revoke top's ruled case fact, used here for the caller's slot 2);
* **`hrv`** for the ReadRegisters target (its optional suspend, as TCB Suspend's).
-/
import Fl4ProofsA64.P1.MdbDfM
import Fl4ProofsA64.P1.MdbDomQ
import Fl4ProofsA64.P1.QueueFoot
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

/-! ## `suspend` keeps the other threads' fields -/

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-- **Every field of every thread but `t`** off the four queue links (3480, 3488, 3496, 3504) is kept. -/
def OthF (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (t : U64) (s s' : S) : Prop :=
  ∀ y ∈ T, y ≠ t → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3480 → K.val ≠ 3488 → K.val ≠ 3496 →
    K.val ≠ 3504 → L.mem s' (wa y K) = L.mem s (wa y K)

theorem OthF.trans {t : U64} {s1 s2 s3 : S} (h1 : OthF st T t s1 s2) (h2 : OthF st T t s2 s3) :
    OthF st T t s1 s3 := fun y hy hne K a b c d e f =>
  (h2 y hy hne K a b c d e f).trans (h1 y hy hne K a b c d e f)

theorem OthF.ofKeepT {t : U64} {s s' : S} (k : KeepT st T Cs Rp Scs Nt t s s') : OthF st T t s s' :=
  fun y hy hne K a b _ _ e f => k.fld y hy K a b e f fun h => absurd h hne

/-- A write of a field of `x` keeps every field of every other thread. -/
theorem OthF.wr {s : S} {x K v : U64} (hT : TcbPlaced T) (hx : x ∈ T) (hK : K.val < 4096) (hK8 : K.val % 8 = 0) :
    OthF st T x s (L.wr s (wa x K) v) := fun y hy hne K' a b _ _ _ _ =>
  L.mem_wr_ne (field_aligned (hT x hx) hK hK8) (field_aligned (hT y hy) a b)
    (fun e => field_ne (hT x hx) (hT y hy) hK a (fun h => absurd h.symm hne) (UScalar.eq_of_val_eq e))

set_option maxHeartbeats 2000000 in
/-- **`suspend t` keeps every other thread's fields off the queue links** (module docstring). -/
theorem sched.suspend.othF {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (t : obj.Tcb)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) (hrv : L.mem s (runVcpuA t) = 0#u64) :
    sched.suspend st ar s a t ⦃ s' _ => OthF st T t s s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hsub := hSg.sub
  have hT := h0.tcbs
  have hta := hT t ht
  obtain ⟨hO, hR, hE⟩ := hX
  unfold sched.suspend
  refine WP.spec_bind (vcpu.cancel_run.idle s a t hrv) ?_
  rintro ⟨s0, a0⟩ ⟨e0, e1⟩
  subst s0; subst a0
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (ipc.cancel_ipc.all s a t Q R h0 ht hB ⟨hO, hR, hE⟩ hsub) ?_
  rintro ⟨s1, a1⟩ ⟨h1, -, -, -, -, -, k1, -⟩
  try simp only [WP.uncurry'_pair]
  have Y1 : L.mem s1 (yieldA t) = L.mem s (yieldA t) :=
    k1.fld t ht 3472#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)
  step with obj.Tcb.state.spec as ⟨i, _⟩
  refine WP.spec_bind (Pₘ := fun s2 => SchedQueuesInv st T Cs Ω H s2 Q R ∧ OthF st T t s s2 ∧
      L.mem s2 (yieldA t) = L.mem s (yieldA t)) ?_ ?_
  · split
    · step with obj.Tcb.reg.spec as ⟨ip⟩
      refine WP.spec_mono (obj.Tcb.set_reg.fault_ip s1 t ip hta) fun s2 e => ?_
      subst e
      obtain ⟨h2, f2, -⟩ := field_wr_keep (K := 528#u64) (v := ip) h1 ht (by simp) (by simp) (by simp)
      exact ⟨h2, (OthF.ofKeepT k1).trans (OthF.wr hT ht (by simp) (by simp)),
        (f2 3472#u64 (by simp) (by simp) (by simp)).trans Y1⟩
    · exact (WP.spec_ok _).2 ⟨h1, OthF.ofKeepT k1, Y1⟩
  rintro s2 ⟨h2, F2, Y2⟩
  have hc2 := h2.aff t ht
  have hp2 := h2.prio t ht
  have hW2 : ∀ w ∈ Q (L.mem s2 (affA t)) (L.mem s2 (prioA t)), w ∈ T := fun w hw => h2.memT hc2 hp2 hw
  refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s2 t Q R h2 ht)
    (sched.dequeue.foot s2 t _ hT ht hp2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) ((h2.ready _ hc2).1.rel _ hp2)
      (h2.queued t ht).1)) ?_
  rintro s3 ⟨h3, hw3, -⟩
  have F3 : OthF st T t s s3 := F2.trans fun y hy hne K a b c d e f =>
    field_qfoot hT hW2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) ht hw3 hy (K := K) a b ⟨c, d, e, f⟩
      (fun h => absurd h hne)
  have Y3 : L.mem s3 (yieldA t) = L.mem s (yieldA t) :=
    (field_qfoot hT hW2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) ht hw3 ht (K := 3472#u64) (by simp) (by simp)
      ⟨by simp, by simp, by simp, by simp⟩ (fun _ => by simp)).trans Y2
  have hc3 := h3.aff t ht
  have hW3 : ∀ w ∈ R (L.mem s3 (affA t)), w ∈ T := fun w hw => h3.memTR hc3 hw
  refine WP.spec_bind (WP.spec_and (sched.release_remove.inv s3 t _ R h3 ht)
    (sched.release_remove.foot s3 t _ hT ht (h3.nodes _ hc3) (h3.nodes _ h3.cur) (h3.release _ hc3)
      (h3.released t ht).1)) ?_
  rintro s4 ⟨h4, hw4, -⟩
  have F4 : OthF st T t s s4 := F3.trans fun y hy hne K a b c d e f =>
    field_qfoot hT hW3 (h3.nodes _ hc3) (h3.nodes _ h3.cur) ht hw4 hy (K := K) a b ⟨c, d, e, f⟩
      (fun h => absurd h hne)
  have y4 : L.mem s4 (yieldA t) = L.mem s (yieldA t) :=
    (field_qfoot hT hW3 (h3.nodes _ hc3) (h3.nodes _ h3.cur) ht hw4 ht (K := 3472#u64) (by simp) (by simp)
      ⟨by simp, by simp, by simp, by simp⟩ (fun _ => by simp)).trans Y3
  refine WP.spec_bind (Pₘ := fun s5 => ∃ Q5 R5, SchedQueuesInv st T Cs Ω H s5 Q5 R5 ∧ OthF st T t s s5) ?_ ?_
  · unfold schedcontext.cancel_yield_to
    step with obj.Tcb.is_null.spec as ⟨b, _⟩
    split
    · exact (WP.spec_ok _).2 ⟨_, _, h4, F4⟩
    step with obj.Tcb.yield_to.spec as ⟨yt, yt_post⟩
    split
    · rename_i _ hy
      have hyS : yt ∈ Scs := by
        rw [yt_post, y4]; exact hE.yt.2.1 t ht (by rw [← y4, ← yt_post]; simpa using hy)
      step with obj.Sc.set_yield_from.spec as ⟨s5, s5_post⟩
      subst s5_post
      have hm := hsub _ (hO.syW yt hyS)
      obtain ⟨h5, -, f5⟩ := omega_wr (v := 0#u64) h4 hm
      refine WP.spec_mono (obj.Tcb.set_yield_to.spec _ t 0#u64) fun s6 e => ?_
      subst e
      obtain ⟨h6, -, -⟩ := field_wr_keep (K := 3472#u64) (v := 0#u64) h5 ht (by simp) (by simp) (by simp)
      exact ⟨_, _, h6, (F4.trans fun y hy _ K a b _ _ _ _ => f5 y hy K a b).trans
        (OthF.wr hT ht (K := 3472#u64) (by simp) (by simp))⟩
    · exact (WP.spec_ok _).2 ⟨_, _, h4, F4⟩
  rintro s5 ⟨Q5, R5, h5, F5⟩
  refine WP.spec_bind (sched.set_thread_state.state s5 t sched.TS_INACTIVE Q5 R5 h5 ht hO.ksb hsub) ?_
  rintro s6 ⟨-, k6⟩
  exact (WP.spec_ok _).2 (F5.trans (OthF.ofKeepT k6))

end

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-! ## The caller's IPC buffer -/

/-- **A buffer inside a frame object off the `OS` slots** (module docstring). -/
def BufIn (H : Heap) (OS : Set U64) (b : U64) : Prop :=
  b.val % 1024 = 0 ∧ ∃ ptr : U64, ∃ z : Nat, H ptr = some (.other z) ∧ ptr.val ≤ b.val ∧
    b.val + 1024 ≤ ptr.val + 2 ^ z ∧ ∀ y ∈ OS, y.val + 32 ≤ ptr.val ∨ ptr.val + 2 ^ z ≤ y.val

/-- **The words of the caller's buffer `buf`** (none at `buf = 0`). -/
def RRBw (buf w : U64) : Prop := buf ≠ 0#u64 ∧ Aligned w ∧ buf.val ≤ w.val ∧ w.val < buf.val + 1024

/-- **The ReadRegisters case facts** (module docstring): the caller's buffer slot an `OS` slot (`hTS`), its
`IPC_BUFFER` word 1024-aligned (`hIA`), at the decode's state. -/
structure IpcBufC (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (s : S) : Prop where
  /-- [case fact, ruled] MdbDomQ's `hTS`. -/
  ts : TcbSlotsOS H.tcbs OS
  /-- [case fact, ruled] `hIA`. -/
  ia : (L.mem s (ibA (L.curW s))).val % 1024 = 0

theorem sbA_slotIdx (t : U64) : sbA t = slotIdx t 2#u64 := by
  simp [sbA, slotIdx, layout.tcb.SLOT_BUFFER, layout.cte.SIZE]

/-- **An aligned word of a `BufIn` buffer** is a word of `Ω \ Sg` off every `OS` slot. -/
theorem BufIn.word (hH : HeapOK H) {b w : U64} (hb : BufIn H OS b) (hw : RRBw b w) :
    (w ∈ H.omega ∧ w ∉ H.frame) ∧ ∀ y ∈ OS, ¬ (y.val ≤ w.val ∧ w.val < y.val + 32) := by
  obtain ⟨-, ptr, z, hp, h1, h2, hO⟩ := hb
  obtain ⟨-, ha, h3, h4⟩ := hw
  refine ⟨frame_word hH hp ha ⟨by omega, by omega⟩, fun y hy hin => ?_⟩
  rcases hO y hy with g | g <;> omega

set_option maxHeartbeats 2000000 in
/-- **`lookup_ipc_buffer` of the caller on `SysL`** (module docstring): `0` or a `BufIn` buffer. -/
theorem lookup_bufIn {s : S} (B : SysL st H Cs OS ia ie s) (hH : HeapOK H) {ct : U64} (hx : sbA ct ∈ OS)
    (hia : (L.mem s (ibA ct)).val % 1024 = 0) :
    msg.lookup_ipc_buffer st s true ct ⦃ b => b ≠ 0#u64 → BufIn H OS b ⦄ := by
  unfold msg.lookup_ipc_buffer
  have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbA ct) := by simp [obj.Tcb.slot, lift, sbA]
  rw [ipc_buffer_ok, hs]
  simp only [bind_ok]
  rw [capA_eq]
  simp only [bind_ok]
  generalize hcp : capA st s (sbA ct) = cp
  cases cp
  all_goals first | exact (WP.spec_ok _).2 fun h => absurd rfl h | skip
  rename_i ptr sz r d m ep asid va
  show (if d = true then _ else _) ⦃ _ ⦄
  by_cases hd : d = true
  · rw [if_pos hd]; exact (WP.spec_ok _).2 fun h => absurd rfl h
  rw [if_neg hd]
  have hd' : d = false := by simpa using hd
  subst hd'
  show (if r = capability.VM_READ_WRITE then _ else _) ⦃ _ ⦄
  by_cases hrw : r = capability.VM_READ_WRITE
  swap
  · rw [if_neg hrw]
    simp only [↓reduceIte]
    exact (WP.spec_ok _).2 fun h => absurd rfl h
  rw [if_pos hrw]
  obtain ⟨bits, hb, hb64⟩ : ∃ bits : U64, sz.bits = ok bits ∧ bits.val < 64 := by
    cases sz <;> exact ⟨_, rfl, by simp⟩
  rw [hb]
  simp only [bind_ok, lift]
  refine WP.spec_bind (shl1_val hb64) fun size1 hs1 => ?_
  refine (WP.spec_ok _).2 fun _ => ?_
  have hp : FrAt H ptr bits := B.sys.fr _ hx ptr sz r m ep asid va hcp bits hb
  have hFo := (B.fo _ hx ptr sz r m ep asid va hcp bits hb).1
  have h12 : 12 ≤ bits.val := by
    cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> simp
  have hf := hp.fits hH
  have hal := hp.al hH
  have hP : 2 ^ bits.val = 1024 * 2 ^ (bits.val - 10) := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  have hP4 : 4 ≤ 2 ^ (bits.val - 10) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ bits.val - 10 by omega); simpa using this
  have hns1 : 1 ≤ size1.val := by rw [hs1]; exact Nat.one_le_two_pow
  have hm1 : (core.num.U64.wrapping_sub size1 1#u64).val = 2 ^ bits.val - 1 := by
    simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  have hm : (L.mem s (ibA ct) &&& core.num.U64.wrapping_sub size1 1#u64).val =
      (L.mem s (ibA ct)).val % 2 ^ bits.val := by
    rw [UScalar.val_and, hm1, Nat.and_two_pow_sub_one_eq_mod]
  generalize L.mem s (ibA ct) &&& core.num.U64.wrapping_sub size1 1#u64 = o at hm ⊢
  generalize hw : L.mem s (ibA ct) = w at hm hia
  have ho1 : o.val < 2 ^ bits.val := by rw [hm]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have ho2 : o.val % 1024 = 0 := by
    rw [hm, hP, Nat.mod_mul_right_mod]; exact hia
  generalize 2 ^ (bits.val - 10) = Q at hP hP4
  rw [hP] at ho1 hf hal hFo
  have hpa : ptr.val % 1024 = 0 := by
    have := Nat.mod_mul_right_mod ptr.val 1024 Q; rw [hal] at this; omega
  have hv : (wa ptr o).val = ptr.val + o.val := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  have hQ : o.val + 1024 ≤ 1024 * Q := by omega
  have hpx := hp.toObj_exact  -- E0.2: `BufIn`'s slot-disjointness is object-level (needs OS slots off `.other` objects)
  refine ⟨by rw [hv]; omega, ptr, bits.val, hpx, by rw [hv]; omega, by rw [hv, hP]; omega, fun y hy => ?_⟩
  rw [hP]; exact hFo y hy

/-! ## The write phase -/

/-- **The write phase's invariant** from the base `s3`: a `DFB c ∅ Bw` step and `BlkOK`. -/
def RRI (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac : Set U64) (c : U64) (Bw : U64 → Prop)
    (s3 s' : S) : Prop :=
  DFB st H Cs c ∅ Bw s3 s' ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s'

/-- A register write of the caller (MdbRegL's `set_reg.dfX`, QueueDecTcb's `blk_rf`). -/
theorem RRI.reg {c : U64} {Bw : U64 → Prop} {s3 s1 : S} (h : RRI st H Cs Ac c Bw s3 s1) (hc : c ∈ H.tcbs)
    {r v : U64} (hr : r.val < 384) : obj.Tcb.set_reg st c s1 r v ⦃ RRI st H Cs Ac c Bw s3 ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.dfX (c := c) (Ko := ∅) (v := v) (LvC.of_blk h.2) hc hr) fun _ ⟨d, w⟩ =>
    ⟨h.1.trans (DFB.ofDF d), (blk_rf h.2 w).1⟩

/-- One word of the caller's buffer (`DFB.ofBw`, QueueSlots7's `blk_of_capw`). -/
theorem RRI.buf {c buf : U64} {s3 s1 : S} (hH : HeapOK H) (hb : buf ≠ 0#u64 → BufIn H OS buf)
    (h0 : buf ≠ 0#u64) (h : RRI st H Cs Ac c (RRBw buf) s3 s1) {j v : U64} (hj : j.val < 128) :
    msg.buf_set st s1 buf j v ⦃ RRI st H Cs Ac c (RRBw buf) s3 ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s1 _ v) fun s2 e => ?_
  subst e
  obtain ⟨hal, ptr, z, hp, h1, h2, -⟩ := hb h0
  have hf := hH.fits ptr _ hp
  simp only [HKind.bits] at hf
  have hv : (wa buf (core.num.U64.wrapping_mul j 8#u64)).val = buf.val + 8 * j.val := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hW : RRBw buf (wa buf (core.num.U64.wrapping_mul j 8#u64)) :=
    ⟨h0, by unfold Aligned; rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega⟩
  have hBw : ∀ b, RRBw buf b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb' => (BufIn.word hH (hb h0) hb').1
  have w : WritesIn st s1 (L.wr s1 (wa buf (core.num.U64.wrapping_mul j 8#u64)) v) (RRBw buf) :=
    (writesIn_wr (st := st) (s := s1) (v := v) hW.2.1).mono fun b e => by subst e; exact hW
  exact ⟨h.1.trans (DFB.ofBw (LvC.of_blk h.2) w hBw), (blk_of_capw h.2 w fun b hb' => Or.inr (hBw b hb')).1⟩

section dec
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **The tail**: the message info, the caller set running, then `SysL.dfB` from the base. -/
theorem RRI.tail {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c buf : U64} {s3 s' : S}
    {a1 : A} (P3 : SysPlace st H Cs H.frame Rp Nt OS s3 extra slot) (hB3 : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s3)
    (hc3 : L.curW s3 = c) (hrun : Runnable (L.mem s3 (stA c))) (B3 : SysL st H Cs OS ia ie s3)
    (Y3 : SymL st H Cs s3) (hc : c ∈ H.tcbs) (hH : HeapOK H) (hb : buf ≠ 0#u64 → BufIn H OS buf)
    (h : RRI st H Cs Ac c (RRBw buf) s3 s') (x y : U64) :
    (do
      let i ← lift (wa x y)
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 i
      let s5 ← msg.set_msg_info st s' c mi
      let s6 ← sched.set_thread_state st s5 c sched.TS_RUNNING
      ok (s6, a1)) ⦃ r => SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ := by
  simp only [lift, bind_ok]
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (Pₘ := RRI st H Cs Ac c (RRBw buf) s3) ?_ fun s5 h5 => ?_
  · unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
      RRI.reg h hc (by simp [layout.reg.MSG_INFO, layout.reg.X1])
  refine WP.spec_bind (sched.set_thread_state.dfA s5 c _ h5.2 hc) fun s6 ⟨f6, l6⟩ => ?_
  refine (WP.spec_ok _).2 ?_
  have d : DFB st H Cs c ∅ (RRBw buf) s3 s6 := h5.1.trans (DFB.ofDF (DF.ofKL f6 l6 (tc_le _ _)))
  subst hc3
  exact SysL.dfB P3 hB3 hrun (fun _ h => absurd h (Set.notMem_empty _))
    (fun b hb' => (BufIn.word hH (hb hb'.1) hb').1)
    (fun x hx b h1 h2 hb' => (BufIn.word hH (hb hb'.1) hb').2 x hx ⟨h1, h2⟩) B3 Y3 d

set_option maxHeartbeats 4000000 in
/-- **`read_registers` after the caller's restart keeps `SysL ∧ SymL`** (module docstring). -/
theorem tcb.read_registers.sysL {s0 s2 : S} {a : A} {src n : U64} {sus call : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64}
    (R : RsR st H Cs OS ia ie Rp Nt Ac extra slot s0 s2) (hc2 : L.curW s2 = L.curW s0)
    (hst : L.mem s2 (stA (L.curW s0)) = sched.TS_RESTART) (hSA : ScApart H.scs H.scBits OS)
    (hsrc : src ∈ H.tcbs) (hne : src ≠ L.curW s0)
    (hnm : ∀ k, H src = some k → ∃ x ∈ OS, NamesA (capA st s2 x) src k)
    (hrv : sus = true → L.mem s2 (runVcpuA src) = 0#u64)
    (hL : msg.lookup_ipc_buffer st s2 true (L.curW s0) ⦃ b => b ≠ 0#u64 → BufIn H OS b ⦄) :
    tcb.read_registers st ar s2 a src sus n call ⦃ r => SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ⦄ := by
  have hct : L.curW s0 ∈ H.tcbs := by rw [← hc2]; exact R.blk.1.choose_spec.choose_spec.curT
  have hT := R.blk.1.choose_spec.choose_spec.tcbs
  have hH := R.pl.heap
  have hne' : L.curW s0 ≠ src := fun e => hne e.symm
  unfold tcb.read_registers
  refine WP.spec_bind (sched.cur_thread.spec s2) fun ct ect => ?_
  have e : ct = L.curW s0 := (show ct = L.curW s2 from ect).trans hc2
  subst e
  refine WP.spec_bind (Pₘ := fun r : S × A => SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ∧
      SysPlace st H Cs H.frame Rp Nt OS r.1 extra slot ∧ BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ∧ L.curW r.1 = L.curW s0 ∧
      L.mem r.1 (stA (L.curW s0)) = sched.TS_RESTART ∧
      msg.lookup_ipc_buffer st r.1 true (L.curW s0) = msg.lookup_ipc_buffer st s2 true (L.curW s0)) ?_ ?_
  · split
    · rename_i hsus
      have rv := hrv hsus
      obtain ⟨⟨Q, R', q⟩, hB, hX, hS, hSg⟩ := R.blk
      refine WP.spec_mono (WP.spec_and (WP.spec_and
        (sched.suspend.dm a src R.blk hsrc R.sys.ly.h0 R.sys.vr R.sym (R.na src hsrc) rv)
        (K8.sched.suspend.blk s2 a src R.blk hsrc (R.na src hsrc) rv))
        (WP.spec_and (sched.suspend.othF s2 a src R.blk hsrc rv)
          (sched.suspend.curR s2 a src (L.curW s0) Q R' q hsrc hB hX hSg hS (R.na src hsrc)
            (hX.2.2.yt.2.1 src hsrc) hct rv))) ?_
      rintro ⟨s3, a3⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨⟨d3, b3, -⟩, o3, cr3⟩ := hh
      have k : OSKeep st OS s2 s3 :=
        OSKeep.of_kw7 R.pl.os q hSg.sub hSA (fun _ he => he) (WritesIn.mono d3.w fun _ hb => K8.KW.to7 hb)
      obtain ⟨B3, Y3⟩ := SysL.dfM R.pl R.blk.bxi hSA hnm R.sys d3
      have ko : ∀ K : U64, (K.val = 3328 ∨ K.val = 3512 ∨ K.val = 64 ∨ K.val = 72) →
          L.mem s3 (wa (L.curW s0) K) = L.mem s2 (wa (L.curW s0) K) := fun K hK =>
        o3 _ hct hne' K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨B3, Y3, R.pl.keepO k d3.w.1, b3, cr3.1.trans hc2, ?_, ?_⟩
      · rw [stA_eq, ko 3328#u64 (by simp), ← stA_eq]; exact hst
      · exact lookup_buf_agree (ko 3512#u64 (by simp))
          (by rw [sbA_field (hT _ hct)]; exact ko 64#u64 (by simp))
          (by rw [sbA8_field (hT _ hct)]; exact ko 72#u64 (by simp))
    · exact (WP.spec_ok _).2 ⟨R.sys, R.sym, R.pl, R.blk, hc2, hst, rfl⟩
  rintro ⟨s3, a1⟩ ⟨B3, Y3, P3, b3, ec3, st3, lk3⟩
  try simp only [uncurry_apply_pair]
  have hrun3 : Runnable (L.mem s3 (stA (L.curW s0))) := by rw [st3]; exact Or.inr (Or.inl rfl)
  split
  swap
  · refine WP.spec_bind (sched.set_thread_state.dfA s3 (L.curW s0) _ b3 hct) fun s4 ⟨f4, l4⟩ => ?_
    refine (WP.spec_ok _).2 ?_
    have d : DF st H Cs (L.curW s3) ∅ s3 s4 := by rw [ec3]; exact DF.ofKL f4 l4 (tc_le _ _)
    exact SysL.df P3 b3.bxi (by rw [ec3]; exact hrun3) (fun _ h => absurd h (Set.notMem_empty _)) B3 Y3 d
  rw [lk3]
  refine WP.spec_bind hL fun buf hbuf => ?_
  have hRg : ∀ s1 r v, RRI st H Cs Ac (L.curW s0) (RRBw buf) s3 s1 → r.val < 384 →
      obj.Tcb.set_reg st (L.curW s0) s1 r v ⦃ RRI st H Cs Ac (L.curW s0) (RRBw buf) s3 ⦄ :=
    fun _ _ _ h hr => RRI.reg h hct hr
  have hBg : buf ≠ 0#u64 → ∀ s1 j v, RRI st H Cs Ac (L.curW s0) (RRBw buf) s3 s1 → j.val < 128 →
      msg.buf_set st s1 buf j v ⦃ RRI st H Cs Ac (L.curW s0) (RRBw buf) s3 ⦄ :=
    fun h0 _ _ _ h hj => RRI.buf hH hbuf h0 h hj
  have I0 : RRI st H Cs Ac (L.curW s0) (RRBw buf) s3 s3 := ⟨DFB.ofDF (DF.refl _), b3⟩
  refine WP.spec_bind (hRg s3 _ 0#u64 I0 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s4 h4 => ?_
  refine WP.spec_bind (tcb.read_registers_loop0.gen h4 hRg) ?_
  rintro ⟨s5, i⟩ h5
  try simp only [uncurry_apply_pair]
  repeat' (first
    | exact RRI.tail P3 b3.bxi ec3 hrun3 B3 Y3 hct hH hbuf ‹_› _ _
    | (refine WP.spec_bind (tcb.read_registers_loop1.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop3.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop5.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop7.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop9.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop2.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop4.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop6.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop8.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | split
    | (step as ⟨_, _⟩))

set_option maxHeartbeats 4000000 in
/-- **`decode_read_registers` after the stall keeps `SysL ∧ SymL`** (module docstring; case facts `IpcBufC`,
`hrv`). -/
theorem tcb.decode_read_registers.sysL {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : obj.Slot}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hIB : IpcBufC st H OS s) (hrv : L.mem s (runVcpuA t) = 0#u64)
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1) (d1 : DF st H Cs (L.curW s) ∅ s s1) :
    tcb.decode_read_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have E1 : SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1 :=
    SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1
  have est : L.mem s1 (stA (L.curW s1)) = L.mem s (stA (L.curW s)) := by
    rw [h1.cur, stA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have hr := runnable_ok D.run
  unfold tcb.decode_read_registers
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · simp only [error.truncated, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun n _ => ?_
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · step as ⟨i, _⟩
    simp only [error.range, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  step as ⟨i, _⟩
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · simp only [error.range, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · simp only [error.illegal, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  rename_i hne
  have hne' : t ≠ L.curW s := by
    intro e; apply hne; rw [e, show ct = L.curW s from ect.trans h1.cur]; simp
  refine WP.spec_bind (WP.spec_and (tcb.restart_caller.restartR D P B Y h1 d1) (WP.spec_and (Stalled.restart D h1)
    (tcb.restart_caller.blk (Es := ∅) s1 h1.bxi.blk (est ▸ hr.1) (est ▸ hr.2)))) ?_
  rintro s2 ⟨R, ⟨-, -, ec2, -⟩, ⟨-, -, est2, k2⟩⟩
  rw [h1.cur] at est2
  have rv2 : L.mem s2 (runVcpuA t) = 0#u64 := by
    unfold runVcpuA
    rw [k2.fld t ht _ (by simp) (by simp) (by simp) (by simp) (fun e => absurd (e.trans h1.cur) hne'),
      h1.fld t ht _ (by simp) (by simp)]
    exact hrv
  have kb : ∀ K : U64, (K.val = 3512 ∨ K.val = 64 ∨ K.val = 72) →
      L.mem s2 (wa (L.curW s) K) = L.mem s (wa (L.curW s) K) := fun K hK =>
    (k2.fld _ hct K (by omega) (by omega) (by omega) (by omega) (fun _ => ⟨by omega, by omega⟩)).trans
      (h1.fld _ hct K (by omega) (by omega))
  have hlk : msg.lookup_ipc_buffer st s2 true (L.curW s) = msg.lookup_ipc_buffer st s true (L.curW s) :=
    lookup_buf_agree (kb 3512#u64 (by simp)) (by rw [sbA_field (hT _ hct)]; exact kb 64#u64 (by simp))
      (by rw [sbA8_field (hT _ hct)]; exact kb 72#u64 (by simp))
  have hx : sbA (L.curW s) ∈ OS := by rw [sbA_slotIdx]; exact hIB.ts _ hct 2#u64 (by simp)
  have hL : msg.lookup_ipc_buffer st s2 true (L.curW s) ⦃ b => b ≠ 0#u64 → BufIn H OS b ⦄ := by
    rw [hlk]; exact lookup_bufIn B P.heap hx hIB.ia
  simp only [lift, bind_ok]
  refine WP.spec_bind (tcb.read_registers.sysL (ar := ar) R ec2 est2 hSA ht hne' (R.namedT hcap ht) (fun _ => rv2) hL) ?_
  rintro ⟨s3, a3⟩ h3
  exact (WP.spec_ok _).2 h3

local macro "lbl_ne" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **TCB ReadRegisters keeps `SysL ∧ SymL`** (module docstring; case facts `IpcBufC`, `hrv`). -/
theorem tcb.decode.readRegsL (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : obj.Slot} {extra : Aeneas.Std.Array obj.Slot 3#usize} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hIB : IpcBufC st H OS s) (hrv : L.mem s (runVcpuA t) = 0#u64) (hl : lbl = fl4_abi.label.TCBReadRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      SysL st H Cs OS ia ie r.2.1 ∧ SymL st H Cs r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.stS hA a t D.bxi) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  iterate 3
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_ne
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_read_registers.sysL D P B Y hSA hcap hIB hrv h1 d1

/-- **The Thread arm of `decode_invocation` at ReadRegisters keeps `SysL ∧ SymL`** (case facts `IpcBufC`, `hrv`). -/
theorem syscall.decode_invocation.readRegs_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {t : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hIB : IpcBufC st H OS s) (hrv : L.mem s (runVcpuA t) = 0#u64)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadRegisters) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  split
  · exact (WP.spec_ok _).mpr (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)
  · exact WP.spec_mono (tcb.decode.readRegsL hA D P B Y hSA hcap hIB hrv hl) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact d

/-! ## Every covered arm (moved from MdbDfM, gen 109) -/

/-- **The `decode_invocation` arms on `SysL ∧ SymL` so far** (MdbLiveX's module docstring; gen 105: TCB Suspend and
UnbindNotification): CNode Copy / Mint / Move / Mutate / Rotate, Untyped, Domain, IRQ Ack, TCB SetTLSBase / Suspend /
UnbindNotification, SchedContext UnbindObject / Unbind, and the rejected caps; (gen 106) SetPACKeys, (gen 107)
SetFlags, (gen 108) SchedContext Consumed, VCPU ReadReg and TCB ReadFPU, (gen 109, moved to MdbRegRL) TCB
ReadRegisters. -/
def DecArmL (cap : capability.Cap) (lbl : U64) : Prop :=
  (capFam cap = .cnode ∧ (lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨
    lbl = fl4_abi.label.CNodeMove ∨ lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate)) ∨
  (∃ p sb fi dev, cap = .Untyped p sb fi dev) ∨ cap = .Domain ∨
  (∃ irq, cap = .IrqHandler irq ∧ lbl = fl4_abi.label.IRQAckIRQ) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetTLSBase) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetPACKeys) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSetFlags) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBReadFPU) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBReadRegisters) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBSuspend) ∨
  (∃ t, cap = .Thread t ∧ lbl = fl4_abi.label.TCBUnbindNotification) ∨
  (∃ p b, cap = .SchedContext p b ∧
    (lbl = fl4_abi.label.SchedContextUnbindObject ∨ lbl = fl4_abi.label.SchedContextUnbind)) ∨
  (∃ p b, cap = .SchedContext p b ∧ lbl = fl4_abi.label.SchedContextConsumed) ∨
  (∃ v, cap = .Vcpu v ∧ lbl = fl4_abi.label.ARMVCPUReadReg) ∨
  cap = .Null ∨ (∃ p t n, cap = .Zombie p t n) ∨ (∃ p b r g gr, cap = .Endpoint p b false r g gr) ∨
  ∃ p b r, cap = .Notification p b false r

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every covered arm** (`DecArmL`): MdbLiveD's `cnode_symL`, MdbLiveS's
`untyped_symL` (the heap and slot set may grow), MdbLiveX's `domain_sysL`, `irqAck_sysL`, `tls_sysL`, `rej_sysL`,
(gen 106) MdbPacL's `pac_sysL`, (gen 107) MdbRegL's `flags_sysL`, (gen 108) `scConsumed_sysL` (under `ScApart`),
MdbVcRdL's `vcRead_sysL`, MdbFpuL's `readFpu_sysL`,
(gen 105) `suspend_sysL` / `unbindN_sysL` (under `ScApart`; case fact `hrv` at Suspend); (gen 109) MdbRegRL's
`readRegs_sysL` (under `ScApart`; case facts `hrv` for the target and `IpcBufC` — `hTS`, `hIA` — at
ReadRegisters); [P] `A64FrameMasks` (the untyped arm) at the decode's state. -/
theorem syscall.decode_invocation.armL (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s) (hSA : ScApart H.scs H.scBits OS)
    (a : A) {lbl : U64} (hc : DecArmL cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  have toEx : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ → syscall.decode_invocation st ar s a lbl len slot cap blk call
        don fp buf extra ⦃ r s' _ => ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ :=
    fun h => WP.spec_mono h fun r hr => by
      obtain ⟨_, s', _⟩ := r
      exact ⟨H, OS, hr⟩
  rcases hc with ⟨hf, hl⟩ | ⟨p, sb, fi, dev, rfl⟩ | rfl | ⟨irq, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ |
    ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨t, rfl, hl⟩ | ⟨p, b, rfl, hl⟩ |
    ⟨p, b, rfl, hl⟩ | ⟨v, rfl, hl⟩ | hr
  · exact toEx (syscall.decode_invocation.cnode_symL D P B Y a len blk call don fp buf hl hf hcap)
  · exact syscall.decode_invocation.untyped_symL hA D P B Y hcap hfm a lbl len blk call don fp buf
  · exact toEx (syscall.decode_invocation.domain_sysL hA D P B Y a lbl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.irqAck_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.tls_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.pac_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.flags_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.readFpu_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.readRegs_sysL hA D P B Y hSA hcap (hIB t rfl hl) (hrv t rfl (Or.inr hl)) a hl
      len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.suspend_sysL hA D P B Y hSA hcap (hrv t rfl (Or.inl hl)) a hl len blk call
      don fp buf)
  · exact toEx (syscall.decode_invocation.unbindN_sysL hA D P B Y hSA hcap a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.scUnbind_sysL hA D P B Y hSA hcap a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.scConsumed_sysL hA D P B Y hSA hcap a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.vcRead_sysL hA D P B Y a hl len blk call don fp buf)
  · exact toEx (syscall.decode_invocation.rej_sysL hr B Y a lbl len blk call don fp buf)

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
