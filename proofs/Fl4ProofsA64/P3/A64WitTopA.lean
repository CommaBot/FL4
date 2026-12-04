/-
P3 (aarch64, A64-P3 non-vacuity witness, part 6): **the end-to-end witness of a CNode Copy `Send`**.

* `witAr`: a concrete `machine.Arch` (every method returns a default; `max_spi` 0, `s2_ipa_bits` 40), at `w1Ar witAr`
  with the platform premises of the dispatch bodies: `ArchTotal`, `MaxSpi`, `ArchPlat` (`witAr_total`, `witAr_spi`,
  `witAr_plat`); `A64FrameMasks bst` (`wit_frameMasks`).
* `wit_nonvacuity`: `JSyscallA` at `witS` over that arch, together with the FL4 run of the current thread's CNode Copy
  `Send`: the four prefix lookups succeed, the selector `hSel` of Plan B's `cnodeCopyBodyA` holds, and
  `decode_invocation` returns `Ok`.
* `wit_noDecodeErr` / `wit_notPreempted`: the antecedents of the body's `hErr` and `hPre` premises are false at the
  witness.

Hypotheses: the platform's node count is 128 (`hnc` / `hnn`; `fl4A64Platform` is opaque), and the parameters of the
state (`sl ≥ MIN_BUDGET`, the IPC-buffer words `WitUw`), which exist (`witParams_ex`).
Not covered: `hFault` (a refinement obligation for `handle_fault` at every fault, with no failing lookup in its
hypotheses). New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitCopyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

/-! ## A concrete arch -/

/-- **An arch whose methods all return a default** (module docstring). -/
def witAr : machine.Arch Unit where
  private_device_frame := fun _ _ => ok false
  dma_ram := fun _ _ _ => ok false
  dma_frame := fun _ _ _ _ => ok ()
  virtualization := fun _ => ok 0#u64
  vcpu_capability := fun _ _ => ok 0#u64
  vcpu_barrier := fun _ => ok ()
  vcpu_sync := fun _ _ _ => ok ()
  vcpu_release := fun _ _ => ok ()
  invalidate_ept := fun _ _ _ => ok ()
  tdx_active := fun _ => ok false
  tdx_report := fun _ _ _ _ _ _ _ _ _ _ => ok (0#u64, ())
  tdx_extend_rtmr := fun _ _ _ _ _ _ _ _ => ok (0#u64, ())
  tdx_get_quote := fun _ _ _ => ok (0#u64, ())
  now := fun _ => ok (0#u64, ())
  set_deadline := fun _ _ => ok ()
  us_to_ticks := fun _ _ => ok 0#u64
  ticks_to_us := fun _ _ => ok 0#u64
  max_us := fun _ => ok 0#u64
  kernel_wcet_ticks := fun _ => ok 0#u64
  irq_pending := fun _ => ok (false, ())
  take_pending_irq := fun _ => ok (0#u64, ())
  mask_irq := fun _ _ _ => ok ()
  ack_irq := fun _ _ => ok ()
  irq_free := fun _ _ => ok ()
  set_vspace := fun _ _ _ => ok ()
  invalidate_page := fun _ _ _ => ok ()
  invalidate_asid := fun _ _ => ok ()
  invalidate_page_structures := fun _ _ => ok ()
  ioapic_map := fun _ _ _ _ _ _ => ok (false, ())
  ioapic_map_remapped := fun _ _ _ _ _ _ _ => ok (false, ())
  num_ioapics := fun _ => ok 0#u64
  ioapic_pins := fun _ _ => ok 0#u64
  port_in := fun _ _ _ => ok (0#u64, ())
  port_out := fun _ _ _ _ => ok ()
  fpu_flush := fun _ _ => ok ()
  fpu_sanitise := fun _ _ => ok ()
  fpu_reload := fun _ _ => ok ()
  fpu_release := fun _ _ => ok ()
  remote_stall := fun _ _ => ok ()
  send_reschedule := fun _ _ => ok ()
  cache_op := fun _ _ _ _ _ _ _ => ok ()
  hw_access_flag := fun _ => ok false
  max_spi := fun _ => ok 0#u64
  configure_irq := fun _ _ _ _ => ok ()
  msi_map := fun _ _ _ _ _ => ok (0#u64, ())
  s2_ipa_bits := fun _ => ok 40#u64
  set_stage2_vspace := fun _ _ _ => ok ()
  invalidate_stage2_page := fun _ _ _ => ok ()
  invalidate_stage2_vmid := fun _ _ => ok ()
  vcpu_flush := fun _ _ => ok ()
  vcpu_flush_state := fun _ _ _ => ok ()
  vcpu_vgic_vtr := fun _ => ok 0#u64
  vcpu_gic_version := fun _ => ok 0#u64
  vcpu_midr := fun _ => ok 0#u64
  has_pauth := fun _ => ok false
  next_pac_epoch := fun _ => ok (0#u64, ())
  kernel_ttbr1_entry := fun _ _ _ => ok 0#u64
  set_high_vspace := fun _ _ _ => ok ()
  invalidate_high_page := fun _ _ => ok ()
  invalidate_high_vspace := fun _ _ => ok ()
  putc := fun _ _ => ok ()
  get_char := fun _ => ok (0#u64, ())
  halt := fun _ => ok ()

theorem witAr_total : Fl4ProofsA64.P0.ArchTotal (w1Ar witAr) := by
  constructor <;> intros <;> first
    | exact (WP.spec_ok _).2 trivial
    | (simp only [w1Ar]; split <;> exact (WP.spec_ok _).2 trivial)

theorem witAr_spi : MaxSpi (w1Ar witAr) := fun _ => (WP.spec_ok _).2 (by simp)

theorem witAr_plat : ArchPlat (w1Ar witAr) := ⟨⟨40#u64, fun _ => rfl⟩⟩

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64
local notation "SL2" => (bwv (RRb + 64))
local notation "AR1" => w1Ar witAr

/-- The message info the witness reads. -/
def witInfo : msginfo.MessageInfo :=
  { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }

theorem wit_frameMasks : A64FrameMasks bst S2 := rfl

theorem wit_capWord : bL.mem S2 (regWA RT layout.reg.CAP) = 2#u64 := by
  have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
  have h := regW2 (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) 0#u64 (by simp)
  rw [tcb_reg_eqA] at h
  rw [e]
  exact (ok_inj_ff h).trans (by simp [witRtW])

theorem wit_slot2 : cspace.lookup_slot bst S2 RT 2#u64 = ok (.Ok { slot := SL2, bits_left := 0#u64 }) :=
  wit_lookupSlot (cptr := 2#u64) (by simp) (slot := SL2) (by rw [bwv_val (by omega)]; simp)

theorem wit_msgLen : msgLenA witInfo (bwv IPb) = 5#u64 := by
  show msgLenA { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } _ = _
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  unfold msgLenA
  rw [n, if_pos (by scalar_tac), if_neg ne]

/-- The run's prefix, from any successful lookups: they are the witness's. -/
theorem wit_prefix (U : WitUw uw) {info : msginfo.MessageInfo} {buf : U64} {r1 : cspace.Resolved}
    {e : Aeneas.Std.Array obj.Slot 3#usize}
    (h1 : msg.msg_info bst S2 (bL.curW S2) = ok info)
    (h2 : msg.lookup_ipc_buffer bst S2 false (bL.curW S2) = ok buf)
    (h3 : cspace.lookup_slot bst S2 (bL.curW S2) (bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst S2 (bL.curW S2) buf info = ok (.Ok e)) :
    info = witInfo ∧ buf = bwv IPb ∧ r1 = { slot := SL2, bits_left := 0#u64 } ∧ e = witExtra := by
  rw [curW2] at h1 h2 h3 h4
  rw [wit_msgInfo] at h1
  rw [wit_ipcBuffer] at h2
  rw [wit_capWord, wit_slot2] at h3
  have e1 := ok_inj_ff h1
  have e2 := ok_inj_ff h2
  have e3 := ok_inj_ff h3
  injection e3 with e3
  subst e1 e2
  rw [wit_extraCaps U] at h4
  have e4 := ok_inj_ff h4
  injection e4 with e4
  exact ⟨rfl, rfl, e3.symm, e4.symm⟩

theorem wit_cap2 : capA bst S2 SL2 = RC := by
  rw [capS2_rs (i := 2) (by omega) (bwv_val (by omega))]
  unfold capOf
  rw [slotC_lo (by omega)]
  rfl

/-- **`hErr`'s antecedent is false at the witness**: the decode does not return an error. -/
theorem wit_noDecodeErr (U : WitUw uw) {blk call don : Bool} {info : msginfo.MessageInfo} {buf : U64}
    {r1 : cspace.Resolved} {e : Aeneas.Std.Array obj.Slot 3#usize} {x : error.Exc} {s' : BS} {a' : Unit}
    (h1 : msg.msg_info bst S2 (bL.curW S2) = ok info)
    (h2 : msg.lookup_ipc_buffer bst S2 false (bL.curW S2) = ok buf)
    (h3 : cspace.lookup_slot bst S2 (bL.curW S2) (bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP)) = ok (.Ok r1))
    (h4 : ipc.lookup_extra_caps bst S2 (bL.curW S2) buf info = ok (.Ok e))
    (h : syscall.decode_invocation bst AR1 S2 () info.label (msgLenA info buf) r1.slot (capA bst S2 r1.slot) blk
      call don false buf e = ok (.Err x, s', a')) : False := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := wit_prefix U h1 h2 h3 h4
  obtain ⟨s3, d⟩ := wit_decodeOk (r := r) (now := now) (mt := mt) (sl := sl) U AR1 () blk call don
  rw [wit_msgLen, wit_cap2] at h
  have := ok_inj_ff (d.symm.trans h)
  cases this

/-- **`hPre`'s antecedent is false at the witness**: `handle_invocation` does not return `Preempted`. -/
theorem wit_notPreempted (U : WitUw uw) {call blk don : Bool} {x : error.Exc} {s' : BS} {a' : Unit}
    (h : syscall.handle_invocation bst AR1 S2 () call blk don false (bL.mem S2 (regWA (bL.curW S2) layout.reg.CAP)) =
      ok (.Err x, s', a')) : False := by
  obtain ⟨s3, d⟩ := wit_decodeOk (r := r) (now := now) (mt := mt) (sl := sl) U AR1 () blk call don
  have ct : sched.cur_thread bst S2 = ok RT := by rw [cur_thread_ok, curW2]
  have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
  have ne : (bwv IPb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vIP] at this
    simp at this
  have c : obj.Slot.cap bst SL2 S2 = ok RC := by rw [capA_eq, wit_cap2]
  rw [curW2, wit_capWord] at h
  unfold syscall.handle_invocation at h
  rw [ct, bind_ok, wit_msgInfo, bind_ok, wit_slot2, bind_ok] at h
  try simp only at h
  rw [c, bind_ok, wit_ipcBuffer, bind_ok, wit_extraCaps U, bind_ok] at h
  try simp only at h
  rw [n, if_pos (by scalar_tac), if_neg ne, bind_ok, d, bind_ok] at h
  try simp only at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨s2, -, h⟩ := bind_eq_ok h
    obtain ⟨s4, -, h⟩ := bind_eq_ok h
    have := ok_inj_ff h
    cases this
  · have := ok_inj_ff h
    cases this

/-- Parameters of the witness state exist. -/
theorem witParams_ex : ∃ (sl : U64) (uw : U64 → U64), Fl4SpecA64.MIN_BUDGET ≤ sl.bv ∧ WitUw uw := by
  obtain ⟨uw, U⟩ := witUw_ex
  exact ⟨⟨Fl4SpecA64.MIN_BUDGET⟩, uw, BitVec.le_refl _, U⟩

/-- **The end-to-end non-vacuity witness of a CNode Copy `Send`** (module docstring). -/
theorem wit_nonvacuity (r now mt sl : U64) (uw : U64 → U64) (U : WitUw uw) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hnc : 128 ≤ Fl4SpecA64.fl4A64Platform.numNodes) (hnn : Fl4SpecA64.fl4A64Platform.numNodes ≤ 128) :
    JSyscallA bst (fun _ _ => True) witZA (KtH (w1H KB IB 128) {bwv KTb}) (w1OS KB IB 128) w1U (w1H KB IB 128).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 128 r now mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 128 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 128 (J5A bst) (J7A bst (J7R2A bst AR1 witAr_plat.ipa))
      (witS r now mt sl uw) () (witSA now mt sl uw) (w1MA IB 128) ∧
    A64FrameMasks bst (witS r now mt sl uw) ∧
    ∃ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize),
      msg.msg_info bst (witS r now mt sl uw) (bL.curW (witS r now mt sl uw)) = ok info ∧
      msg.lookup_ipc_buffer bst (witS r now mt sl uw) false (bL.curW (witS r now mt sl uw)) = ok buf ∧
      cspace.lookup_slot bst (witS r now mt sl uw) (bL.curW (witS r now mt sl uw)) (bL.mem (witS r now mt sl uw) (regWA (bL.curW (witS r now mt sl uw)) layout.reg.CAP)) = ok (.Ok r1) ∧
      ipc.lookup_extra_caps bst (witS r now mt sl uw) (bL.curW (witS r now mt sl uw)) buf info = ok (.Ok e) ∧
      (24 ≤ info.label.val ∧ info.label.val ≤ 28) ∧ (∃ p rx gs g, capA bst (witS r now mt sl uw) r1.slot = .CNode p rx gs g) ∧
      ∀ blk call don : Bool, ∃ s' : BS, syscall.decode_invocation bst AR1 (witS r now mt sl uw) () info.label (msgLenA info buf) r1.slot
        (capA bst (witS r now mt sl uw) r1.slot) blk call don false buf e = ok (.Ok (), s', ()) := by
  refine ⟨wit_syscallA _ _ r now mt sl uw _ trivial hnc hnn hsl, wit_frameMasks, witInfo, bwv IPb,
    { slot := SL2, bits_left := 0#u64 }, witExtra, ?_, ?_, ?_, ?_, by simp [witInfo], ⟨_, _, _, _, wit_cap2⟩,
    fun blk call don => ?_⟩
  · rw [curW2]; exact wit_msgInfo
  · rw [curW2]; exact wit_ipcBuffer
  · rw [curW2, wit_capWord]; exact wit_slot2
  · rw [curW2]; exact wit_extraCaps U
  · obtain ⟨s3, d⟩ := wit_decodeOk (r := r) (now := now) (mt := mt) (sl := sl) U AR1 () blk call don
    exact ⟨s3, by rw [wit_msgLen, wit_cap2]; exact d⟩

end

end Fl4ProofsA64.P3.Wit
