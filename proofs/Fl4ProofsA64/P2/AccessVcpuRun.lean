/-
# P2 (AArch64): `complete_run`'s frame copy, and the user-word read / write sets

AArch64's own text (`vcpu::complete_run` / `read_state_to_frame`, arch/aarch64/vcpu.rs, has no x86_64
counterpart), generic over any `GRd gS st R` / `GWr gS st W` (as `P2/AccessSched.lean`).

**The frame loops.** `read_state_to_frame` copies the VCPU's state into the run frame (user memory, a
`VM_READ_WRITE` frame at `ptr + offset`, at least `vcpu_state_mask::SIZE` = 1024 bytes). Its hypotheses are
state-independent address sets, so each loop body is guarded = real at **every** state and the loops need no
invariant:

* `VcRegs R vc`: the VCPU's 64 register words (`vc + REGS + 8 idx`, `idx < 64`);
* `FrameW W frame`: the frame's aligned words below 1024 (`frame + i`);
* `vcpu.reg_get.guard`, `mul8_ok`, `vcpu.copy_reg_range_to_frame_loop.body.guard`,
  `vcpu.copy_reg_range_to_frame.guard` (a range ending below 64), `vcpu.read_state_to_frame_loop0.body.guard` /
  `loop0.guard` (the `AP1R` words), `loop1.body.guard` / `loop1.guard` (the list registers; `loop3` is the same
  body, `loop3_body_eq`), `loop2.body.guard` / `loop2.guard` (the guest TCB's registers into the GPR block at
  `frame + 512`, `GprW`; `loop4` / `loop5` are the same body, `loop4_body_eq` / `loop5_body_eq`).

**The whole copy and `complete_run`.** `vcpu.read_state_to_frame.guard`: the frame words lie in a set `U`
(`FrU U frame`, P1's `vcpu.read_state_to_frame.fw` shape, `frU_frameW` / `frU_gprW`) written by `W`; the GPR copy
reads the guest TCB pointer `vc + TCB` after the frame writes, and `vc + TCB ∉ U` makes that read the entry
state's (P1's `.fw` lemmas give `WritesIn … (· ∈ U)` at each stage), so the guest registers are named at the
entry state. `vcpu.complete_run.guard` (run VCPU `vc ≠ 0`, the case `vcpu::check` enters): `RUN_VCPU`,
`RUN_OFFSET`, `RUN_OUT_MASK`, the buffer slot's cap, the frame copy (`RunBuf`, P1's shape, as a hypothesis),
`RUN_CALLER`, `RUN_VCPU`, `ct`'s registers; the tail `crunTail` (`set_thread_state`, `cur_thread`,
`set_vm_root`) is a hypothesis `hT` at every state reached by writes in `CrW` (`bind_guard_congr_spec`).

**The user-word sets** (the shape x86_64's `SlRS` / `SlWS` and `VexitRS` / `VexitWS` use, for A64's `own`):
`URS` / `UWS K Locks s x := Aligned x ∧ (x ∈ K.user ∨ RPerm / WPerm (own K) …)`, for the paths that write IPC
buffers or run frames (`copy_mrs_fault`'s buffer words, `complete_run`'s frame). They fit `PathObl` / `PathSide`
unchanged: `urs_read_own` / `uws_write_own` (`read_own` / `write_own` exempt user words), `uws_aligned`, and
`urs_wr_user` / `uws_wr_user` (`PathSide.user_free`'s set equations: a user write moves no owner, `E2E.ownDep`).
`VmWS` (the VM-fault path, which writes no user word) is unchanged.

No premises.
-/
import Fl4ProofsA64.P2.AccessFault
import Fl4ProofsA64.P2.E2E
import Fl4ProofsA64.P2.AccessRefill
import Fl4ProofsA64.P1.VcpuCheckInv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

variable (R) in
/-- The VCPU `vc`'s 64 register words are in `R`. -/
def VcRegs (vc : U64) : Prop :=
  ∀ idx : U64, idx.val < 64 →
    R (core.num.U64.wrapping_add (core.num.U64.wrapping_add vc vcpu.REGS) (core.num.U64.wrapping_mul idx 8#u64))

variable (W) in
/-- The run frame's aligned words below 1024 are in `W`. -/
def FrameW (frame : U64) : Prop :=
  ∀ i : U64, i.val < 1024 → i.val % 8 = 0 → W (core.num.U64.wrapping_add frame i)

variable (W) in
/-- The GPR block's aligned words (`COUNT` = 37 registers) at `gb` are in `W`. -/
def GprW (gb : U64) : Prop :=
  ∀ i : U64, i.val < 296 → i.val % 8 = 0 → W (core.num.U64.wrapping_add gb i)

theorem vcpu.reg_get.guard (s : S) (vc idx : U64)
    (h : R (core.num.U64.wrapping_add (core.num.U64.wrapping_add vc vcpu.REGS) (core.num.U64.wrapping_mul idx 8#u64))) :
    vcpu.reg_get gS s vc idx = vcpu.reg_get st s vc idx := by
  unfold vcpu.reg_get vcpu.reg_addr
  simp only [lift, bind_ok]
  exact gst_read h

theorem mul8_ok {r i : U64} (hr : r.val < 128) (h : r * 8#u64 = ok i) : i.val = r.val * 8 := by
  obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.mul_spec (x := r) (y := 8#u64) (by scalar_tac))
  rw [hz] at h
  have e := ok_inj_ff h
  subst e
  scalar_tac

theorem vcpu.copy_reg_range_to_frame_loop.body.guard (vc frame e : U64) (s : S) (r : U64) (he : e.val < 64)
    (hv : VcRegs R vc) (hf : FrameW W frame) :
    vcpu.copy_reg_range_to_frame_loop.body gS vc frame e s r =
      vcpu.copy_reg_range_to_frame_loop.body st vc frame e s r := by
  unfold vcpu.copy_reg_range_to_frame_loop.body
  by_cases hr : r ≤ e
  · have hr' : r.val < 64 := by scalar_tac
    rw [if_pos hr, if_pos hr]
    refine bind_guard_congr rfl fun i hi => ?_
    have hi' := mul8_ok (by omega) hi
    simp only [lift, bind_ok]
    rw [vcpu.reg_get.guard (gS := gS) s vc r (hv r hr')]
    refine bind_guard_congr rfl fun v _ => ?_
    rw [gst_write (hf i (by omega) (by omega))]
  · rw [if_neg hr, if_neg hr]

theorem vcpu.copy_reg_range_to_frame.guard (s : S) (vc frame b e : U64) (he : e.val < 64)
    (hv : VcRegs R vc) (hf : FrameW W frame) :
    vcpu.copy_reg_range_to_frame gS s vc frame b e = vcpu.copy_reg_range_to_frame st s vc frame b e := by
  have hb : ∀ s r, vcpu.copy_reg_range_to_frame_loop.body gS vc frame e s r =
      vcpu.copy_reg_range_to_frame_loop.body st vc frame e s r := fun s r =>
    vcpu.copy_reg_range_to_frame_loop.body.guard vc frame e s r he hv hf
  unfold vcpu.copy_reg_range_to_frame vcpu.copy_reg_range_to_frame_loop
  simp only [hb]

theorem vcpu.read_state_to_frame_loop0.body.guard (vc frame : U64) (g : Bool) (s : S) (r : U64)
    (hv : VcRegs R vc) (hf : FrameW W frame) :
    vcpu.read_state_to_frame_loop0.body gS vc frame g s r = vcpu.read_state_to_frame_loop0.body st vc frame g s r := by
  unfold vcpu.read_state_to_frame_loop0.body
  have e47 : fl4_abi.consts.vcpu_reg.VGIC_AP1R3 = 47#u64 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3; rfl
  by_cases hr : r ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3
  · have hr' : r.val < 64 := by rw [e47] at hr; scalar_tac
    rw [if_pos hr, if_pos hr, vcpu.reg_get.guard (gS := gS) s vc r (hv r hr')]
    refine bind_guard_congr rfl fun v _ => ?_
    refine bind_guard_congr rfl fun i hi => ?_
    have hi' := mul8_ok (by omega) hi
    simp only [lift, bind_ok]
    rw [gst_write (hf i (by omega) (by omega))]
  · rw [if_neg hr, if_neg hr]

theorem vcpu.read_state_to_frame_loop0.guard (s : S) (vc frame : U64) (g : Bool) (r : U64)
    (hv : VcRegs R vc) (hf : FrameW W frame) :
    vcpu.read_state_to_frame_loop0 gS s vc frame g r = vcpu.read_state_to_frame_loop0 st s vc frame g r := by
  have hb : ∀ s r, vcpu.read_state_to_frame_loop0.body gS vc frame g s r =
      vcpu.read_state_to_frame_loop0.body st vc frame g s r := fun s r =>
    vcpu.read_state_to_frame_loop0.body.guard vc frame g s r hv hf
  unfold vcpu.read_state_to_frame_loop0
  simp only [hb]

theorem vcpu.read_state_to_frame_loop1.body.guard (vc frame lrs : U64) (s : S) (i : U64)
    (hv : VcRegs R vc) (hf : FrameW W frame) :
    vcpu.read_state_to_frame_loop1.body gS vc frame lrs s i = vcpu.read_state_to_frame_loop1.body st vc frame lrs s i := by
  unfold vcpu.read_state_to_frame_loop1.body
  by_cases hi : i < 16#u64
  · have hi16 : i.val < 16 := by scalar_tac
    have e48 : fl4_abi.consts.vcpu_reg.VGIC_LR0 = 48#u64 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
    have hr : (core.num.U64.wrapping_add fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = 48 + i.val := by
      rw [e48]; simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    rw [if_pos hi, if_pos hi]
    simp only [lift, bind_ok]
    rw [vcpu.reg_get.guard (gS := gS) s vc _ (hv _ (by omega))]
    refine bind_guard_congr rfl fun v _ => ?_
    refine bind_guard_congr rfl fun j hj => ?_
    have hj' := mul8_ok (by omega) hj
    try simp only [lift, bind_ok]
    rw [gst_write (hf j (by omega) (by omega))]
  · rw [if_neg hi, if_neg hi]

theorem vcpu.read_state_to_frame_loop1.guard (s : S) (vc frame lrs i : U64)
    (hv : VcRegs R vc) (hf : FrameW W frame) :
    vcpu.read_state_to_frame_loop1 gS s vc frame lrs i = vcpu.read_state_to_frame_loop1 st s vc frame lrs i := by
  have hb : ∀ s i, vcpu.read_state_to_frame_loop1.body gS vc frame lrs s i =
      vcpu.read_state_to_frame_loop1.body st vc frame lrs s i := fun s i =>
    vcpu.read_state_to_frame_loop1.body.guard vc frame lrs s i hv hf
  unfold vcpu.read_state_to_frame_loop1
  simp only [hb]

/-- `loop3` (the `VGIC_LR`-only branch) has `loop1`'s body. -/
theorem loop3_body_eq (g : machine.Store S) (vc frame lrs : U64) (s : S) (i : U64) :
    vcpu.read_state_to_frame_loop3.body g vc frame lrs s i = vcpu.read_state_to_frame_loop1.body g vc frame lrs s i :=
  rfl

theorem vcpu.read_state_to_frame_loop2.body.guard (gb tp : U64) (s : S) (i : U64)
    (ht : (tp != 0#u64) = true → ∀ j : U64, j.val < 37 → R (regA tp j)) (hg : GprW W gb) :
    vcpu.read_state_to_frame_loop2.body gS gb tp s i = vcpu.read_state_to_frame_loop2.body st gb tp s i := by
  unfold vcpu.read_state_to_frame_loop2.body
  have e37 : layout.reg.COUNT = 37#u64 := by unfold layout.reg.COUNT; rfl
  by_cases hi : i < layout.reg.COUNT
  · have hi37 : i.val < 37 := by rw [e37] at hi; scalar_tac
    rw [if_pos hi, if_pos hi]
    have ev : (if (tp != 0#u64) = true then obj.Tcb.reg gS tp s i else ok 0#u64) =
        (if (tp != 0#u64) = true then obj.Tcb.reg st tp s i else ok 0#u64) := by
      by_cases htp : (tp != 0#u64) = true
      · rw [if_pos htp, if_pos htp, obj.Tcb.reg.guard (gS := gS) tp s i (ht htp i hi37)]
      · rw [if_neg htp, if_neg htp]
    rw [ev]
    refine bind_guard_congr rfl fun v _ => ?_
    refine bind_guard_congr rfl fun j hj => ?_
    have hj' := mul8_ok (by omega) hj
    simp only [lift, bind_ok]
    rw [gst_write (hg j (by omega) (by omega))]
  · rw [if_neg hi, if_neg hi]

theorem vcpu.read_state_to_frame_loop2.guard (s : S) (gb tp i : U64)
    (ht : (tp != 0#u64) = true → ∀ j : U64, j.val < 37 → R (regA tp j)) (hg : GprW W gb) :
    vcpu.read_state_to_frame_loop2 gS s gb tp i = vcpu.read_state_to_frame_loop2 st s gb tp i := by
  have hb : ∀ s i, vcpu.read_state_to_frame_loop2.body gS gb tp s i =
      vcpu.read_state_to_frame_loop2.body st gb tp s i := fun s i =>
    vcpu.read_state_to_frame_loop2.body.guard gb tp s i ht hg
  unfold vcpu.read_state_to_frame_loop2
  simp only [hb]

/-- `loop4` / `loop5` (the other two GPR copies) have `loop2`'s body. -/
theorem loop4_body_eq (g : machine.Store S) (gb tp : U64) (s : S) (i : U64) :
    vcpu.read_state_to_frame_loop4.body g gb tp s i = vcpu.read_state_to_frame_loop2.body g gb tp s i := rfl

theorem loop5_body_eq (g : machine.Store S) (gb tp : U64) (s : S) (i : U64) :
    vcpu.read_state_to_frame_loop5.body g gb tp s i = vcpu.read_state_to_frame_loop2.body g gb tp s i := rfl

end

/-! ## `read_state_to_frame`: the whole copy

The GPR copy reads the guest TCB pointer `vc + TCB` **after** the frame writes; the frame words lie in a set
`U` (`FrU U frame`, P1's `vcpu.read_state_to_frame.fw` shape) that misses `vc + TCB`, so the pointer read is
the entry state's, and its registers are named by a hypothesis at the entry state. -/

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable [L : LawfulStore st] {U : Set U64}

theorem frU_frameW {f : U64} (h : FrU U f) (hW : ∀ b ∈ U, W b) : FrameW W f := by
  intro i hi h8
  refine hW _ (h.at (r := ⟨BitVec.ofNat 64 (i.val / 8)⟩) ?_ ?_)
  · show i.val = (BitVec.ofNat 64 (i.val / 8)).toNat * 8
    simp; omega
  · show (BitVec.ofNat 64 (i.val / 8)).toNat < 128
    simp; omega

theorem frU_gprW {f c : U64} (h : FrU U f) (hc : c.val = 512) (hW : ∀ b ∈ U, W b) :
    GprW W (core.num.U64.wrapping_add f c) := by
  intro i hi h8
  refine hW _ (h.at2 (i := ⟨BitVec.ofNat 64 (i.val / 8)⟩) rfl hc ?_ ?_)
  · show i.val = (BitVec.ofNat 64 (i.val / 8)).toNat * 8
    simp; omega
  · show (BitVec.ofNat 64 (i.val / 8)).toNat < 64
    simp; omega

/-- `loop3` / `loop4` / `loop5` are `loop1` / `loop2` over any store. -/
theorem rstf_loop3_eq (g : machine.Store S) (s : S) (vc f lrs r : U64) :
    vcpu.read_state_to_frame_loop3 g s vc f lrs r = vcpu.read_state_to_frame_loop1 g s vc f lrs r := by
  unfold vcpu.read_state_to_frame_loop3 vcpu.read_state_to_frame_loop1; rfl

theorem rstf_loop4_eq (g : machine.Store S) (s : S) (gb tp r : U64) :
    vcpu.read_state_to_frame_loop4 g s gb tp r = vcpu.read_state_to_frame_loop2 g s gb tp r := by
  unfold vcpu.read_state_to_frame_loop4 vcpu.read_state_to_frame_loop2; rfl

theorem rstf_loop5_eq (g : machine.Store S) (s : S) (gb tp r : U64) :
    vcpu.read_state_to_frame_loop5 g s gb tp r = vcpu.read_state_to_frame_loop2 g s gb tp r := by
  unfold vcpu.read_state_to_frame_loop5 vcpu.read_state_to_frame_loop2; rfl

theorem add_64_37 {i : U64} (h : (64#u64 + 37#u64 : Result U64) = ok i) : i.val = 101 := by
  obtain ⟨z, hz, hv⟩ := spec_ex_fd (U64.add_spec (x := 64#u64) (y := 37#u64) (by scalar_tac))
  rw [hz] at h
  cases ok_inj_ff h
  scalar_tac

set_option maxHeartbeats 2000000 in
/-- **`read_state_to_frame vc frame mask`** on `guard st R W`: `R` holds the VCPU's registers, its
`VPPI_MASKED` and `TCB` words and (when that pointer is not null) the guest TCB's 37 registers at the entry
state; `W` holds the frame words `U`, which miss `vc + TCB`. -/
theorem vcpu.read_state_to_frame.guard {A : Type} (ar : machine.Arch A) (s : S) (a : A) (vc frame mask : U64)
    (hv : VcRegs R vc) (hfr : FrU U frame) (hal : ∀ b ∈ U, Aligned b) (hUW : ∀ b ∈ U, W b)
    (hpp : R (core.num.U64.wrapping_add vc vcpu.VPPI_MASKED))
    (htr : R (core.num.U64.wrapping_add vc vcpu.TCB)) (hta : Aligned (core.num.U64.wrapping_add vc vcpu.TCB))
    (htU : core.num.U64.wrapping_add vc vcpu.TCB ∉ U)
    (ht : (L.mem s (core.num.U64.wrapping_add vc vcpu.TCB) != 0#u64) = true → ∀ j : U64, j.val < 37 →
      R (regA (L.mem s (core.num.U64.wrapping_add vc vcpu.TCB)) j)) :
    vcpu.read_state_to_frame gS ar s a vc frame mask = vcpu.read_state_to_frame st ar s a vc frame mask := by
  have hf : ∀ m r : U64, m.val = r.val * 8 → r.val < 128 → core.num.U64.wrapping_add frame m ∈ U :=
    fun m r hm hr => hfr.at hm hr
  have hFW := frU_frameW (W := W) hfr hUW
  have W0 : WritesIn st s s (· ∈ U) := WritesIn.refl _ _
  have CPg : ∀ (s1 : S) (lo hi : U64), hi.val < 64 →
      vcpu.copy_reg_range_to_frame gS s1 vc frame lo hi = vcpu.copy_reg_range_to_frame st s1 vc frame lo hi :=
    fun s1 lo hi hh => vcpu.copy_reg_range_to_frame.guard s1 vc frame lo hi hh hv hFW
  have CP : ∀ (s1 : S) (lo hi : U64), hi.val < 128 → WritesIn st s s1 (· ∈ U) →
      vcpu.copy_reg_range_to_frame st s1 vc frame lo hi ⦃ s' => WritesIn st s s' (· ∈ U) ⦄ :=
    fun s1 lo hi hh w => vcpu.copy_reg_range_to_frame_loop.fw s vc frame hi hf hal hh s1 lo w
  have WR : ∀ {s1 s2 : S} {b v : U64}, b ∈ U → WritesIn st s s1 (· ∈ U) → st.write s1 b v = ok s2 →
      WritesIn st s s2 (· ∈ U) := fun hb w e => by
    rw [L.write_eq] at e; cases ok_inj_ff e; exact wrU hal w hb
  have GPg : ∀ (s1 : S) (c : U64), c.val = 512 → WritesIn st s s1 (· ∈ U) →
      (do let t_ptr ← gS.read s1 (core.num.U64.wrapping_add vc vcpu.TCB)
          vcpu.read_state_to_frame_loop2 gS s1 (core.num.U64.wrapping_add frame c) t_ptr 0#u64) =
      (do let t_ptr ← st.read s1 (core.num.U64.wrapping_add vc vcpu.TCB)
          vcpu.read_state_to_frame_loop2 st s1 (core.num.U64.wrapping_add frame c) t_ptr 0#u64) := by
    intro s1 c hc w
    rw [gst_read htr]
    refine bind_guard_congr rfl fun tp htp => ?_
    rw [L.read_eq] at htp
    cases ok_inj_ff htp
    rw [w.mem_eq hta htU]
    exact vcpu.read_state_to_frame_loop2.guard (gS := gS) (st := st) s1 _ _ _ ht (frU_gprW hfr hc hUW)
  have m512 : ∀ {i : U64}, (64#u64 * 8#u64 : Result U64) = ok i → i.val = 512 := fun h => by
    have := mul8_ok (r := 64#u64) (by simp) h; simpa using this
  unfold vcpu.read_state_to_frame
  rw [eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.HYP.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.TIMER.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.GPRS.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC_LR.spec]
  simp only [lift, bind_ok, rstf_loop3_eq, rstf_loop4_eq, rstf_loop5_eq,
    fl4_abi.consts.vcpu_reg.CSSELR_EL1, fl4_abi.consts.vcpu_reg.ACTLR_EL1, fl4_abi.consts.vcpu_reg.MDCCINT_EL1,
    fl4_abi.consts.vcpu_reg.VMPIDR_EL2, fl4_abi.consts.vcpu_reg.VDISR_EL2, fl4_abi.consts.vcpu_reg.VPIDR_EL2,
    fl4_abi.consts.vcpu_reg.VSESR_EL2, fl4_abi.consts.vcpu_reg.FAR_EL2, fl4_abi.consts.vcpu_reg.ESR_EL2,
    fl4_abi.consts.vcpu_reg.CNTV_CTL, fl4_abi.consts.vcpu_reg.CNTKCTL_EL1, fl4_abi.consts.vcpu_reg.VGIC_VTR,
    fl4_abi.consts.vcpu_reg.VGIC_HCR, fl4_abi.consts.vcpu_reg.VGIC_AP0R3, fl4_abi.consts.vcpu_reg.VGIC_AP1R0,
    fl4_abi.consts.vcpu_reg.VGIC_ELRSR]
  by_cases h0 : mask = 0#u64
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  -- EL1 system registers
  refine bind_guard_congr ?_ fun s1 e1 => ?_
  · refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    rw [CPg s _ _ (by simp)]
    exact bind_guard_congr rfl fun s2 _ => CPg s2 _ _ (by simp)
  have w1 : WritesIn st s s1 (· ∈ U) := by
    refine post_of_ok (P := fun x => WritesIn st s x (· ∈ U)) ?_ e1
    split
    · exact WP.spec_bind (CP s _ _ (by simp) W0) fun s2 w2 => CP s2 _ _ (by simp) w2
    · exact (WP.spec_ok _).2 W0
  -- hypervisor registers
  refine bind_guard_congr ?_ fun s2 e2 => ?_
  · refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    refine bind_guard_congr rfl fun i4 hi4 => ?_
    rw [vcpu.reg_get.guard s1 vc 15#u64 (hv 15#u64 (by simp))]
    refine bind_guard_congr rfl fun i6 _ => ?_
    rw [gst_write (hUW _ (hf _ 15#u64 (mul8_ok (by simp) hi4) (by simp)))]
    refine bind_guard_congr rfl fun s3 _ => ?_
    refine bind_guard_congr rfl fun i7 hi7 => ?_
    rw [vcpu.reg_get.guard s3 vc 20#u64 (hv 20#u64 (by simp))]
    refine bind_guard_congr rfl fun i9 _ => ?_
    rw [gst_write (hUW _ (hf _ 20#u64 (mul8_ok (by simp) hi7) (by simp)))]
    refine bind_guard_congr rfl fun s4 _ => ?_
    rw [CPg s4 _ _ (by simp)]
    exact bind_guard_congr rfl fun s5 _ => CPg s5 _ _ (by simp)
  have w2 : WritesIn st s s2 (· ∈ U) := by
    refine post_of_ok (P := fun x => WritesIn st s x (· ∈ U)) ?_ e2
    simp only [L.write_eq, bind_ok]
    split
    · step as ⟨i4, hi4⟩
      refine WP.spec_bind (P0.vcpu.reg_get.p0 st s1 vc _ L.total) fun i6 _ => ?_
      try simp only [bind_ok]
      step as ⟨i7, hi7⟩
      refine WP.spec_bind (P0.vcpu.reg_get.p0 st _ vc _ L.total) fun i9 _ => ?_
      try simp only [bind_ok]
      have w3 := wrU (v := i9) hal (wrU (v := i6) hal w1 (hf i4 15#u64 (by simp [hi4]) (by simp)))
        (hf i7 20#u64 (by simp [hi7]) (by simp))
      exact WP.spec_bind (CP _ _ _ (by simp) w3) fun s5 w5 => CP s5 _ _ (by simp) w5
    · exact (WP.spec_ok _).2 w1
  -- timer
  refine bind_guard_congr ?_ fun s3 e3 => ?_
  · refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    rw [CPg s2 _ _ (by simp)]
    refine bind_guard_congr rfl fun s4 _ => ?_
    refine bind_guard_congr rfl fun i6 hi6 => ?_
    refine bind_guard_congr rfl fun i7 hi7 => ?_
    rw [gst_read hpp]
    refine bind_guard_congr rfl fun i9 _ => ?_
    have h6 := add_64_37 hi6
    exact gst_write (hUW _ (hf _ i6 (mul8_ok (by omega) hi7) (by omega)))
  have w3 : WritesIn st s s3 (· ∈ U) := by
    refine post_of_ok (P := fun x => WritesIn st s x (· ∈ U)) ?_ e3
    simp only [L.write_eq, L.read_eq, bind_ok]
    split
    · refine WP.spec_bind (CP s2 _ _ (by simp) w2) fun s4 w4 => ?_
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      exact wrU hal w4 (hf _ _ hi7 (by scalar_tac))
    · exact (WP.spec_ok _).2 w2
  -- VGIC
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · refine bind_guard_congr rfl fun lrs _ => ?_
    refine bind_guard_congr rfl fun i8 _ => ?_
    refine bind_guard_congr rfl fun i9 hi9 => ?_
    refine bind_guard_congr rfl fun i11 _ => ?_
    refine bind_guard_congr rfl fun i12 _ => ?_
    have m9 := hf _ 34#u64 (mul8_ok (by simp) hi9) (by simp)
    rw [gst_write (hUW _ m9)]
    refine bind_guard_congr rfl fun s4 e4 => ?_
    have w4 := WR m9 w3 e4
    rw [CPg s4 _ _ (by simp)]
    refine bind_guard_congr rfl fun s5 e5 => ?_
    have w5 := post_of_ok (CP s4 _ _ (by simp) w4) e5
    rw [vcpu.read_state_to_frame_loop0.guard s5 vc frame _ _ hv hFW]
    refine bind_guard_congr rfl fun s6 e6 => ?_
    have w6 := post_of_ok (vcpu.read_state_to_frame_loop0.fw s vc frame _ hf hal s5 _ w5) e6
    rw [vcpu.read_state_to_frame_loop1.guard s6 vc frame lrs _ hv hFW]
    refine bind_guard_congr rfl fun s7 e7 => ?_
    have w7 := post_of_ok (vcpu.read_state_to_frame_loop1.fw s vc frame lrs hf hal s6 _ w6) e7
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    refine bind_guard_congr rfl fun i15 hi15 => ?_
    exact GPg s7 i15 (m512 hi15) w7
  · refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
    · refine bind_guard_congr rfl fun lrs _ => ?_
      refine bind_guard_congr rfl fun i10 hi10 => ?_
      rw [vcpu.reg_get.guard s3 vc 35#u64 (hv 35#u64 (by simp))]
      refine bind_guard_congr rfl fun i12 _ => ?_
      have m10 := hf _ 35#u64 (mul8_ok (by simp) hi10) (by simp)
      rw [gst_write (hUW _ m10)]
      refine bind_guard_congr rfl fun s4 e4 => ?_
      have w4 := WR m10 w3 e4
      refine bind_guard_congr rfl fun i13 hi13 => ?_
      rw [vcpu.reg_get.guard s4 vc 39#u64 (hv 39#u64 (by simp))]
      refine bind_guard_congr rfl fun i15 _ => ?_
      have m13 := hf _ 39#u64 (mul8_ok (by simp) hi13) (by simp)
      rw [gst_write (hUW _ m13)]
      refine bind_guard_congr rfl fun s5 e5 => ?_
      have w5 := WR m13 w4 e5
      rw [vcpu.read_state_to_frame_loop1.guard s5 vc frame lrs _ hv hFW]
      refine bind_guard_congr rfl fun s6 e6 => ?_
      have w6 := post_of_ok (vcpu.read_state_to_frame_loop1.fw s vc frame lrs hf hal s5 _ w5) e6
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      refine bind_guard_congr rfl fun i18 hi18 => ?_
      exact GPg s6 i18 (m512 hi18) w6
    · refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      refine bind_guard_congr rfl fun i12 hi12 => ?_
      exact GPg s3 i12 (m512 hi12) w3

end

/-! ## `complete_run` -/

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable [L : LawfulStore st] {U : Set U64} {A : Type} (ar : machine.Arch A)

/-- `complete_run`'s tail after the `FAULT_IP` write: `set_thread_state ct RUNNING`, then `set_vm_root ct`
when `ct` is still current (the extracted body's last four lines). -/
def crunTail (g : machine.Store S) (X : S) (a : A) (ct : U64) : Result (S × A) := do
  let s11 ← sched.set_thread_state g X ct sched.TS_RUNNING
  let t ← sched.cur_thread g s11
  let b ← obj.Tcb.Insts.CoreCmpPartialEqTcb.eq ct t
  if b then vspace.set_vm_root g ar s11 a ct else ok (s11, a)

/-- The words `complete_run ct` writes before its tail: the run frame `U`, the VCPU's `RUN_CALLER`, `ct`'s
`RUN_VCPU` and registers. -/
def CrW (U : Set U64) (vc ct b : U64) : Prop :=
  b ∈ U ∨ b = core.num.U64.wrapping_add vc vcpu.RUN_CALLER ∨ b = runVcpuA ct ∨ RegW ct b

theorem bind_guard_congr_spec {α β : Type} {m m' : Result α} {k k' : α → Result β} {P : α → Prop}
    (h : m' = m ∧ m ⦃ P ⦄) (hk : ∀ x, P x → k' x = k x) : Std.bind m' k' = Std.bind m k :=
  bind_guard_congr h.1 fun x e => hk x (post_of_ok h.2 e)

set_option maxHeartbeats 2000000 in
/-- **`complete_run ct`** of a thread with a run VCPU `vc` (`RUN_VCPU ≠ 0`, the case `vcpu::check` enters it
in), on `guard st R W`: `R` holds `RUN_VCPU`, the VCPU's `RUN_OFFSET` / `RUN_OUT_MASK`, the buffer slot's two
words, `NEXT_IP`, and the frame copy's reads (`read_state_to_frame.guard`); `W` holds the frame words `U`
(`RunBuf`, P1's shape), `RUN_CALLER`, `RUN_VCPU` and `ct`'s registers; the tail (`crunTail`) is guarded at
every state reached by writes in `CrW` (`hT`). -/
theorem vcpu.complete_run.guard (hA : P0.ArchTotal ar) (s : S) (a : A) (ct vc stop w1 w2 w3 : U64)
    (hta : TcbAddr ct) (hvc : L.mem s (runVcpuA ct) = vc) (h0 : vc ≠ 0#u64)
    (hrv : R (runVcpuA ct)) (hro : R (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET))
    (hrm : R (core.num.U64.wrapping_add vc vcpu.RUN_OUT_MASK))
    (hsl : R (sbWordA ct)) (hsl8 : R (core.num.U64.wrapping_add (sbWordA ct) 8#u64))
    (hbuf : RunBuf st U s ct) (hal : ∀ b ∈ U, Aligned b) (hUW : ∀ b ∈ U, W b)
    (hv : VcRegs R vc) (hpp : R (core.num.U64.wrapping_add vc vcpu.VPPI_MASKED))
    (htr : R (core.num.U64.wrapping_add vc vcpu.TCB)) (htA : Aligned (core.num.U64.wrapping_add vc vcpu.TCB))
    (htU : core.num.U64.wrapping_add vc vcpu.TCB ∉ U)
    (ht : (L.mem s (core.num.U64.wrapping_add vc vcpu.TCB) != 0#u64) = true → ∀ j : U64, j.val < 37 →
      R (regA (L.mem s (core.num.U64.wrapping_add vc vcpu.TCB)) j))
    (hcw : W (core.num.U64.wrapping_add vc vcpu.RUN_CALLER))
    (hcA : Aligned (core.num.U64.wrapping_add vc vcpu.RUN_CALLER)) (hrw : W (runVcpuA ct))
    (hRW : ∀ r : U64, r.val < 384 → W (regA ct r)) (hip : R (regA ct layout.reg.NEXT_IP))
    (hT : ∀ X a', WritesIn st s X (CrW U vc ct) → crunTail ar gS X a' ct = crunTail ar st X a' ct) :
    vcpu.complete_run gS ar s a ct stop w1 w2 w3 = vcpu.complete_run st ar s a ct stop w1 w2 w3 := by
  have hrv' : R (core.num.U64.wrapping_add ct 3672#u64) := hrv
  have hvc' : L.mem s (core.num.U64.wrapping_add ct 3672#u64) = vc := hvc
  have hrw' : W (core.num.U64.wrapping_add ct 3672#u64) := hrw
  have aR : Aligned (core.num.U64.wrapping_add ct 3672#u64) := field_aligned hta (by simp) (by simp)
  have SR : ∀ {s0 x y : S} {r v : U64}, r.val < 384 → WritesIn st s0 x (RegW ct) →
      obj.Tcb.set_reg st ct x r v = ok y → WritesIn st s0 y (RegW ct) := fun hr w e =>
    post_of_ok (obj.Tcb.set_reg.regW _ hta hr w) e
  unfold vcpu.complete_run
  rw [eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift]
  rw [gst_read hrv', L.read_eq]
  simp only [bind_ok]
  rw [hvc', if_neg h0, if_neg h0, gst_read hro, L.read_eq, gst_read hrm, L.read_eq]
  simp only [bind_ok]
  refine bind_guard_congr rfl fun a1 _ => ?_
  -- the frame copy
  refine bind_guard_congr_spec (P := fun x => WritesIn st s x (· ∈ U)) ?_ fun s1 wc => ?_
  · by_cases hm : (L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OUT_MASK) != 0#u64) = true
    swap
    · rw [if_neg hm, if_neg hm]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hm, if_pos hm]
    have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
      simp [obj.Tcb.slot, lift, sbWordA]
    rw [hs, bind_ok, bind_ok, obj.Slot.cap.guard _ s hsl hsl8]
    obtain ⟨c, hc, -⟩ := spec_ex_fd (P0.obj.Slot.cap.p0 st (sbWordA ct) s L.total)
    simp only [hc, bind_ok]
    cases c
    all_goals try exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rename_i ptr size rights dev c1 c2 c3 c4
    obtain ⟨bits, hbits, -⟩ := spec_ex_fd (P0.capability.FrameSize.bits.p0 size)
    have h63 : (bits &&& 63#u64).val < 64 := by
      rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp)
    obtain ⟨sz, hsz, -⟩ := spec_ex_fd (P0.one_shift_positive _ h63)
    simp only [hbits, hsz, bind_ok]
    by_cases hd : dev = true
    · rw [if_pos hd, if_pos hd]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_neg hd, if_neg hd]
    by_cases hrt : rights = capability.VM_READ_WRITE
    swap
    · rw [if_neg hrt, if_neg hrt]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hrt, if_pos hrt]
    by_cases ho : (L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) &&& 63#u64) = 0#u64
    swap
    · rw [if_neg ho, if_neg ho]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos ho, if_pos ho]
    by_cases hlt : L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) < sz
    swap
    · rw [if_neg hlt, if_neg hlt]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hlt, if_pos hlt]
    have hlt' : (L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET)).val < sz.val := hlt
    obtain ⟨i7, hi7, hv7⟩ := spec_ex_fd (U64.sub_spec (x := sz)
      (y := L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET)) (by scalar_tac))
    simp only [hi7, bind_ok]
    by_cases hge : i7 >= fl4_abi.consts.vcpu_state_mask.SIZE
    swap
    · rw [if_neg hge, if_neg hge]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hge, if_pos hge]
    have hge' : 1024 ≤ i7.val := by scalar_tac
    have hF := hbuf ptr size rights dev c1 c2 c3 c4 bits sz hc (by simpa using hd) hrt hbits hsz
      (by rw [hvc]; exact ho) (by rw [hvc]; exact hlt') (by rw [hvc]; unfold runOffA; omega)
    rw [hvc] at hF
    exact ⟨vcpu.read_state_to_frame.guard ar s a1 vc _ _ hv hF hal hUW hpp htr htA htU ht,
      vcpu.read_state_to_frame.fw hA s a1 _ _ _ hF hal⟩
  -- `RUN_CALLER`, `RUN_VCPU`
  rw [gst_write hcw, L.write_eq]
  simp only [bind_ok]
  rw [gst_write hrw', L.write_eq]
  simp only [bind_ok]
  have wP : WritesIn st s (L.wr (L.wr s1 (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) 0#u64)
      (core.num.U64.wrapping_add ct 3672#u64) 0#u64)
      (fun b => b ∈ U ∨ b = core.num.U64.wrapping_add vc vcpu.RUN_CALLER ∨ b = runVcpuA ct) :=
    ((wc.trans (writesIn_wr hcA)).trans (writesIn_wr aR)).mono fun b hb => by
      rcases hb with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  generalize L.wr (L.wr s1 (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) 0#u64)
    (core.num.U64.wrapping_add ct 3672#u64) 0#u64 = s3 at wP ⊢
  have W0 : WritesIn st s3 s3 (RegW ct) := WritesIn.refl _ _
  -- the registers
  have hB : layout.reg.BADGE.val < 384 := by simp [layout.reg.BADGE, layout.reg.X0]
  rw [obj.Tcb.set_reg.guard ct s3 _ _ (hRW _ hB)]
  refine bind_guard_congr rfl fun s4 e4 => ?_
  have w4 := SR hB W0 e4
  refine bind_guard_congr rfl fun i6 h6 => ?_
  have r6 := post_of_ok (msg_register_lt _) h6
  rw [obj.Tcb.set_reg.guard ct s4 _ _ (hRW _ r6)]
  refine bind_guard_congr rfl fun s5 e5 => ?_
  have w5 := SR r6 w4 e5
  refine bind_guard_congr rfl fun i7 h7 => ?_
  have r7 := post_of_ok (msg_register_lt _) h7
  rw [obj.Tcb.set_reg.guard ct s5 _ _ (hRW _ r7)]
  refine bind_guard_congr rfl fun s6 e6 => ?_
  have w6 := SR r7 w5 e6
  refine bind_guard_congr rfl fun i8 h8 => ?_
  have r8 := post_of_ok (msg_register_lt _) h8
  rw [obj.Tcb.set_reg.guard ct s6 _ _ (hRW _ r8)]
  refine bind_guard_congr rfl fun s7 e7 => ?_
  have w7 := SR r8 w6 e7
  refine bind_guard_congr rfl fun i9 h9 => ?_
  have r9 := post_of_ok (msg_register_lt _) h9
  rw [obj.Tcb.set_reg.guard ct s7 _ _ (hRW _ r9)]
  refine bind_guard_congr rfl fun s8 e8 => ?_
  have w8 := SR r9 w7 e8
  refine bind_guard_congr rfl fun mi _ => ?_
  have hM : layout.reg.MSG_INFO.val < 384 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  rw [msg.set_msg_info.guard s8 ct mi (hRW _ hM)]
  refine bind_guard_congr rfl fun s9 e9 => ?_
  have sp9 : msg.set_msg_info st s8 ct mi ⦃ x => WritesIn st s3 x (RegW ct) ⦄ := by
    unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 mi) fun i _ => obj.Tcb.set_reg.regW s8 hta hM w8
  have w9 : WritesIn st s3 s9 (RegW ct) := post_of_ok sp9 e9
  rw [obj.Tcb.reg.guard ct s9 _ hip]
  refine bind_guard_congr rfl fun ip _ => ?_
  have hF : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
  rw [obj.Tcb.set_reg.guard ct s9 _ _ (hRW _ hF)]
  refine bind_guard_congr rfl fun s10 e10 => ?_
  have w10 := SR hF w9 e10
  exact hT s10 a1 ((wP.trans w10).mono fun b hb => by
    rcases hb with h | h
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))

end

/-! ## The user-word read / write sets -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK)

/-- What an accepted run that touches user memory may read: aligned user words and the words it may read by
`own`. -/
def URS (K : KLayout) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ (x ∈ K.user ∨ RPerm (own K) (L.cpu s) (Locks s) (L.mem s) x)

/-- What an accepted run that writes user memory (IPC buffer, run frame) may write. -/
def UWS (K : KLayout) (Locks : S → U64 → Prop) (s : S) (x : U64) : Prop :=
  Aligned x ∧ (x ∈ K.user ∨ WPerm (own K) (L.cpu s) (Locks s) (L.mem s) x)

variable {K : KLayout} {Locks : S → U64 → Prop}

theorem urs_read_own {s : S} {x : U64} (h : URS (st := st) K Locks s x) (hu : x ∉ K.user) :
    RPerm (own K) (L.cpu s) (Locks s) (L.mem s) x :=
  h.2.resolve_left hu

theorem uws_write_own {s : S} {x : U64} (h : UWS (st := st) K Locks s x) (hu : x ∉ K.user) :
    WPerm (own K) (L.cpu s) (Locks s) (L.mem s) x :=
  h.2.resolve_left hu

theorem uws_aligned {s : S} {x : U64} (h : UWS (st := st) K Locks s x) : Aligned x := h.1

/-- A user write moves no owner. -/
theorem own_wr_user (hK : RegionOK K) (hU : E2E.UserOK K) {s : S} {b v : U64} (hb : b ∈ K.user)
    (hba : Aligned b) : own K (L.mem (L.wr s b v)) = own K (L.mem s) :=
  E2E.ownDep hK hU _ _ fun x hx hxu => mem_wr_ne' hba hx (fun e => hxu (by subst e; exact hb))

theorem urs_wr_user (hK : RegionOK K) (hU : E2E.UserOK K) {s : S} {b v : U64} (hb : b ∈ K.user)
    (hba : Aligned b) (hlk : Locks (L.wr s b v) = Locks s) :
    URS (st := st) K Locks (L.wr s b v) = URS (st := st) K Locks s := by
  funext x
  simp only [URS, RPerm, GateOnly, own_wr_user hK hU hb hba, hlk, L.cpu_wr]

theorem uws_wr_user (hK : RegionOK K) (hU : E2E.UserOK K) {s : S} {b v : U64} (hb : b ∈ K.user)
    (hba : Aligned b) (hlk : Locks (L.wr s b v) = Locks s) :
    UWS (st := st) K Locks (L.wr s b v) = UWS (st := st) K Locks s := by
  funext x
  simp only [UWS, WPerm, own_wr_user hK hU hb hba, hlk, L.cpu_wr]

end

end Fl4ProofsA64.P2.PathObl
