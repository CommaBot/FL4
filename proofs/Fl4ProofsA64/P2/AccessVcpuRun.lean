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
