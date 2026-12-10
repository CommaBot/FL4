/-
P1 (aarch64, gen 154): **the write sets of `decode_run`'s steps** (Architect ruling of 12:44Z, item 1: the
`decode_run` walk on the explicit `SysL` / `VcTy.obj` / `FrameOK` / `FrOff` facts, no `VcPl`).

* **`WsfH vc P`** and **`vcpu.write_state_from_frame.gen`**: QueueDecVcpuStA's `write_state_from_frame.vcj` walk for
  any invariant `P` kept by a VCPU word write at a nonzero offset (`wr`), by a register write of a TCB (`reg`) and
  naming a TCB or `0` in the VCPU's `TCB` word (`tcb`); the loops (`copyFrom`, `lrLoop0`, `sync`, `gprLoop`) over
  `WsfH`. **`vcpu.write_state_from_frame.vcjw`**: `VcJ` with the exact frame **`WsfW T vc`** (a word of the VCPU at
  a nonzero offset, or a register word of a TCB).
* **`RnV T Cs Vc U ct kb`** (the run's words other than the notification state): a word of `U` (the run frame), a
  VCPU word, a register or `RUN_VCPU` word of a thread, `ct`'s `STATE` word, a node word other than `DEBUG_TCBS`;
  `rnv_vw` (a QueueVsWs `VW` word with `Cw = (· = ct)`), the single-write helpers.
* **`smp.remote_tcb_stall.rnv`** (QueueVsWs's `stall.vw` text: node words only) and **`vcpu.complete_run.rnv`**
  (QueueVsWs's `complete_run.vw` text with `VcTy` replaced by the explicit facts it reads: the run VCPU in `Vc`, the
  `Vc` VCPUs' `VcWords`, `UsrW` of `U` and the thread's `RunBuf U`).
* (gen 164, main #139 re-extraction after #130) `write_state_from_frame` takes the pre-read VGIC words `vgic`
  (implicit argument of `.gen` / `.vcjw`); loop 0 copies the sanitised `[u64; 16]` (`WsfH.lrLoop0` takes the array,
  measure `16 - i`, no `lrs` bound); VMPIDR_EL2 only without EL1_SYSREGS — as #139's QueueDecVcpuStA.

Named premises: none. Case facts: none.
-/
import Fl4ProofsA64.P1.MdbRunF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64} {U : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## `write_state_from_frame` over any invariant -/

/-- **What `write_state_from_frame`'s walk reads of an invariant** (module docstring). -/
structure WsfH (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (vc : U64) (P : S → Prop) : Prop where
  wr : ∀ (x : S) (o v : U64), P x → 0 < o.val → o.val < 4096 → o.val % 8 = 0 → P (L.wr x (wa vc o) v)
  tcb : ∀ x : S, P x → L.mem x (wa vc vcpu.TCB) ≠ 0#u64 → L.mem x (wa vc vcpu.TCB) ∈ T
  reg : ∀ t ∈ T, ∀ (x : S) (r v : U64), P x → r.val < 384 → obj.Tcb.set_reg st t x r v ⦃ P ⦄

section gen
variable {vc : U64} {P : S → Prop}

/-- (gen 155) **A VCPU register write keeps any invariant kept by the write of a VCPU word at an offset from 64**
(the shared form of `WsfH.regSet` and MdbVcArmQ's `VQ.regSet`). -/
theorem vcpu.reg_set.of_wr {x : S} {idx v : U64} (hi : idx.val < 64)
    (h : ∀ o : U64, 64 ≤ o.val → o.val < 4096 → o.val % 8 = 0 → P (L.wr x (wa vc o) v)) :
    vcpu.reg_set st x vc idx v ⦃ P ⦄ := by
  obtain ⟨o, h64, ho, h8, e⟩ := vcpu.reg_addr.offB vc idx hi
  unfold vcpu.reg_set
  rw [e, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec x _ v) fun s' e' => ?_
  subst e'
  exact h o h64 ho h8

theorem WsfH.regSet (G : WsfH st T vc P) {x : S} {idx v : U64} (h : P x) (hi : idx.val < 64) :
    vcpu.reg_set st x vc idx v ⦃ P ⦄ :=
  vcpu.reg_set.of_wr hi fun o h64 ho h8 => G.wr _ _ _ h (by omega) ho h8

set_option maxHeartbeats 2000000 in
theorem WsfH.sync (G : WsfH st T vc P) {s : S} {lrs : U64} {g : Bool} (h : P s) (hl : lrs.val ≤ 64) :
    vcpu.sync_vgic_status st s vc lrs g ⦃ P ⦄ := by
  have hS : P0.StoreTotal st := L.total
  unfold vcpu.sync_vgic_status
  refine WP.spec_bind (Pₘ := fun _ => True)
    (WP.spec_mono (P0.vcpu.sync_vgic_status_loop.p0 st s vc lrs g 0#u64 0#u64 0#u64 false 0#u64 hS hl
      (by simp)) fun _ _ => trivial) ?_
  rintro ⟨elrsr, eisr, vl, hp⟩ -
  try simp only [uncurry_apply_pair]
  refine WP.spec_bind (P0.vcpu.reg_get.p0 st s vc _ hS) fun hcr _ => ?_
  refine WP.spec_bind (P0.vcpu.reg_get.p0 st s vc _ hS) fun vmcr _ => ?_
  simp only [lift, bind_ok]
  repeat' (first
    | exact WsfH.regSet G (h := by assumption) (by
        simp [fl4_abi.consts.vcpu_reg.VGIC_MISR])
    | (refine WP.spec_bind (WsfH.regSet G (h := by assumption) (by
        simp [fl4_abi.consts.vcpu_reg.VGIC_ELRSR, fl4_abi.consts.vcpu_reg.VGIC_EISR])) fun _ _ => ?_)
    | (refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_))

theorem WsfH.copyFrom (G : WsfH st T vc P) {f lo e : U64} (he : e.val < 64) {s : S} (h : P s) :
    vcpu.copy_reg_range_from_frame st s vc f lo e ⦃ P ⦄ := by
  unfold vcpu.copy_reg_range_from_frame vcpu.copy_reg_range_from_frame_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 => e.val + 1 - x.2.val)
    (inv := fun x : S × U64 => P x.1)
  · rintro ⟨s1, r1⟩ w1
    dsimp only at w1 ⊢
    unfold vcpu.copy_reg_range_from_frame_loop.body
    simp only [lift, bind_ok, L.read_eq]
    by_cases hr : r1 ≤ e
    · rw [if_pos hr]
      have hr' : r1.val ≤ e.val := hr
      step as ⟨i, hi⟩
      refine WP.spec_bind (G.regSet w1 (by omega)) fun s2 h2 => ?_
      step as ⟨r2, hr2⟩
      try rw [WP.spec_ok]
      exact ⟨h2, by first | omega | (dsimp only; omega)⟩
    · rw [if_neg hr, WP.spec_ok]; exact w1
  · exact h

theorem WsfH.lrLoop0 (G : WsfH st T vc P) {lrs : U64} (arr : Aeneas.Std.Array U64 16#usize) (s : S) (r : U64)
    (h : P s) : vcpu.write_state_from_frame_loop0 st s vc arr lrs r ⦃ P ⦄ := by
  unfold vcpu.write_state_from_frame_loop0
  apply loop.spec_decr_nat (measure := fun x : S × U64 => 16 - x.2.val)
    (inv := fun x : S × U64 => P x.1)
  · rintro ⟨s1, r1⟩ w1
    dsimp only at w1 ⊢
    unfold vcpu.write_state_from_frame_loop0.body
    simp only [lift, bind_ok, L.read_eq, fl4_abi.consts.vcpu_reg.VGIC_LR0]
    by_cases hr : r1 < lrs
    · rw [if_pos hr]
      by_cases h16 : r1 < 16#u64
      · rw [if_pos h16]
        have hr' : r1.val < 16 := h16
        have hx : (core.num.U64.wrapping_add 48#u64 r1).val = 48 + r1.val := by
          simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
        have hl : (UScalar.cast .Usize r1 : Usize).val < arr.val.length := by
          rw [arr.property, cast_usize_small (by omega)]; simp; omega
        refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec _ _ hl) fun i3 _ => ?_
        refine WP.spec_bind (G.regSet w1 (by rw [hx]; omega)) fun s2 h2 => ?_
        step as ⟨r2, hr2⟩
        try rw [WP.spec_ok]
        exact ⟨h2, by first | omega | (dsimp only; omega)⟩
      · rw [if_neg h16, WP.spec_ok]; exact w1
    · rw [if_neg hr, WP.spec_ok]; exact w1
  · exact h

theorem WsfH.gprLoop (G : WsfH st T vc P) {g t : U64} (ht : t ∈ T) (s : S) (r : U64) (h : P s) :
    vcpu.write_state_from_frame_loop1 st s g t r ⦃ P ⦄ := by
  unfold vcpu.write_state_from_frame_loop1
  apply loop.spec_decr_nat (measure := fun x : S × U64 => 37 - x.2.val)
    (inv := fun x : S × U64 => P x.1)
  · rintro ⟨s1, r1⟩ w1
    dsimp only at w1 ⊢
    unfold vcpu.write_state_from_frame_loop1.body
    simp only [lift, bind_ok, L.read_eq, layout.reg.COUNT]
    by_cases hr : r1 < 37#u64
    · rw [if_pos hr]
      have hr' : r1.val < 37 := hr
      step as ⟨i, hi⟩
      refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun v1 _ => ?_
      refine WP.spec_bind (G.reg t ht s1 _ _ w1 (by omega)) fun s2 h2 => ?_
      step as ⟨r2, hr2⟩
      try rw [WP.spec_ok]
      exact ⟨h2, by first | omega | (dsimp only; omega)⟩
    · rw [if_neg hr, WP.spec_ok]; exact w1
  · exact h

set_option hygiene false in
/-- `write_state_from_frame`'s GPR tail from a `P` state `hh`. -/
local macro "gprG" hh:term : tactic => `(tactic| (
  split
  · step as ⟨ig, _⟩
    refine spec_ite (fun hne => ?_) (fun _ => (WP.spec_ok _).2 $hh)
    have htp := G.tcb _ $hh (by simpa using hne)
    refine WP.spec_bind (G.gprLoop htp _ _ $hh) fun s10 h10 => ?_
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ s10 _ L.total) fun pc _ => ?_
    exact G.reg _ htp _ _ _ h10 (by simp [layout.reg.FAULT_IP])
  · exact (WP.spec_ok _).2 $hh))

set_option maxHeartbeats 4000000 in
/-- **`write_state_from_frame` keeps any `WsfH` invariant** (QueueDecVcpuStA's `vcj` walk). -/
theorem vcpu.write_state_from_frame.gen (hA : P0.ArchTotal ar) (G : WsfH st T vc P) (s : S) (a : A)
    (f mask : U64) {vgic : U64 × Aeneas.Std.Array U64 16#usize} (h : P s) :
    vcpu.write_state_from_frame st ar s a vc f mask vgic ⦃ s' => P s' ⦄ := by
  obtain ⟨hcr, arr⟩ := vgic
  unfold vcpu.write_state_from_frame
  rw [eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.HYP.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.TIMER.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.GPRS.spec,
    eq_of_spec_fd P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC_LR.spec]
  simp only [lift, bind_ok, L.read_eq, L.write_eq, wloop2_eq, wloop3_eq, wloop4_eq,
    fl4_abi.consts.vcpu_reg.CSSELR_EL1, fl4_abi.consts.vcpu_reg.ACTLR_EL1, fl4_abi.consts.vcpu_reg.MDCCINT_EL1,
    fl4_abi.consts.vcpu_reg.VMPIDR_EL2, fl4_abi.consts.vcpu_reg.VDISR_EL2, fl4_abi.consts.vcpu_reg.VPIDR_EL2,
    fl4_abi.consts.vcpu_reg.HCR_EL2, fl4_abi.consts.vcpu_reg.VSESR_EL2,
    fl4_abi.consts.vcpu_reg.CNTV_CTL, fl4_abi.consts.vcpu_reg.CNTKCTL_EL1,
    fl4_abi.consts.vcpu_reg.VGIC_HCR, fl4_abi.consts.vcpu_reg.VGIC_VMCR, fl4_abi.consts.vcpu_reg.VGIC_AP0R0,
    fl4_abi.consts.vcpu_reg.VGIC_AP0R3, fl4_abi.consts.vcpu_reg.VGIC_AP1R0, fl4_abi.consts.vcpu_reg.VGIC_AP1R3]
  by_cases h0 : mask = 0#u64
  · rw [if_pos h0]; exact (WP.spec_ok _).2 h
  rw [if_neg h0]
  refine WP.spec_bind (Pₘ := fun x => P x) ?_ fun s1 h1 => ?_
  · split
    · exact WP.spec_bind (G.copyFrom (by simp) h) fun s2 h2 => G.copyFrom (by simp) h2
    · exact (WP.spec_ok _).2 h
  refine WP.spec_bind (Pₘ := fun x => P x) ?_ fun s2 h2 => ?_
  · split
    · -- #130: VMPIDR_EL2 only when EL1_SYSREGS is not also written
      refine WP.spec_bind (Pₘ := fun x => P x) ?_ fun s3 h3 => ?_
      · split
        · step as ⟨i4, _⟩
          exact G.regSet h1 (by simp)
        · exact (WP.spec_ok _).2 h1
      step as ⟨i7, _⟩
      refine WP.spec_bind (G.regSet h3 (by simp)) fun s4 h4 => ?_
      step as ⟨i10, _⟩
      refine WP.spec_bind (G.regSet h4 (by simp)) fun s5 h5 => ?_
      step as ⟨i13, _⟩
      refine WP.spec_bind (P0.vcpu.sanitize_hcr.p0 _) fun i16 _ => ?_
      refine WP.spec_bind (G.regSet h5 (by simp)) fun s6 h6 => ?_
      step as ⟨i17, _⟩
      exact G.regSet h6 (by simp)
    · exact (WP.spec_ok _).2 h1
  refine WP.spec_bind (Pₘ := fun x => P x) ?_ fun s3 h3 => ?_
  · split
    · refine WP.spec_bind (G.copyFrom (by simp) h2) fun s4 h4 => ?_
      step as ⟨i6, _⟩
      step as ⟨i7, _⟩
      have hv := G.wr s4 vcpu.VPPI_MASKED (L.mem s4 (core.num.U64.wrapping_add f i7) &&& 1#u64) h4
        (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED]) (by simp [vcpu.VPPI_MASKED])
      first | exact hv | exact (WP.spec_ok _).2 hv
    · exact (WP.spec_ok _).2 h2
  split
  · refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
    refine WP.spec_bind (hA.vcpu_gic_version a) fun i8 _ => ?_
    try simp only [uncurry_apply_pair]
    refine WP.spec_bind (G.regSet h3 (by simp)) fun s4 h4 => ?_
    step as ⟨i13, _⟩
    refine WP.spec_bind (G.regSet h4 (by simp)) fun s5 h5 => ?_
    refine WP.spec_bind (G.copyFrom (by simp) h5) fun s6 h6 => ?_
    refine WP.spec_bind (Pₘ := fun x => P x) ?_ fun s7 h7 => ?_
    · split
      · exact G.copyFrom (by simp) h6
      · exact (WP.spec_ok _).2 h6
    refine WP.spec_bind (G.lrLoop0 _ _ _ h7) fun s8 h8 => ?_
    refine WP.spec_bind (G.sync h8 (by omega)) fun s9 h9 => ?_
    gprG h9
  · split
    · refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
      refine WP.spec_bind (hA.vcpu_gic_version a) fun i10 _ => ?_
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (G.regSet h3 (by simp)) fun s4 h4 => ?_
      refine WP.spec_bind (G.lrLoop0 _ _ _ h4) fun s5 h5 => ?_
      refine WP.spec_bind (G.sync h5 (by omega)) fun s6 h6 => ?_
      gprG h6
    · gprG h3

end gen

/-- **`write_state_from_frame`'s words** (module docstring): a VCPU word at a nonzero offset, a TCB register word. -/
def WsfW (T : Set U64) (vc : U64) (b : U64) : Prop :=
  (∃ o : U64, 0 < o.val ∧ o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa vc o) ∨ ∃ t ∈ T, RegW t b

set_option maxHeartbeats 1000000 in
/-- **`write_state_from_frame` keeps `VcJ` within `WsfW`** (module docstring). -/
theorem vcpu.write_state_from_frame.vcjw (hA : P0.ArchTotal ar) {s0 : S} (hU0 : UserOK st T Cs Ω H U s0)
    {vc : U64} (hw : VcWords Ω Sg vc) (s : S) (a : A) (f mask : U64)
    {vgic : U64 × Aeneas.Std.Array U64 16#usize} (h : VcJ st T Cs Ω H Sg Rp Scs Nt Z Ac s0 vc s) :
    vcpu.write_state_from_frame st ar s a vc f mask vgic ⦃ s' => VcJ st T Cs Ω H Sg Rp Scs Nt Z Ac s0 vc s' ∧
      WritesIn st s s' (WsfW T vc) ⦄ := by
  refine vcpu.write_state_from_frame.gen (P := fun x => VcJ st T Cs Ω H Sg Rp Scs Nt Z Ac s0 vc x ∧
    WritesIn st s x (WsfW T vc)) hA ⟨fun x o v hx h0 ho h8 => ⟨hx.1.wr hw ho h8 (by omega),
    (hx.2.trans (writesIn_wr (hw o ho h8).1)).mono fun b hb => hb.elim id fun e => Or.inl ⟨o, h0, ho, h8, e⟩⟩,
    fun x hx hne => VcJ.tcbT hx.1 hne, fun t ht x r v hx hr => ?_⟩ s a f mask ⟨h, WritesIn.refl _ _⟩
  obtain ⟨-, Ac', hb, -⟩ := hx.1.1
  have hta : TcbAddr t := hb.1.choose_spec.choose_spec.tcbs t ht
  refine WP.spec_mono (WP.spec_and (VcJ.setReg hw hU0 hx.1 ht hr)
    (obj.Tcb.set_reg.regW x hta hr (WritesIn.refl x _))) fun x' ⟨h1, w1⟩ => ⟨h1, ?_⟩
  exact (hx.2.trans w1).mono fun b hb => hb.elim id fun hr' => Or.inr ⟨t, ht, hr'⟩

/-! ## The run's words -/

/-- **The run's words other than the notification state** (module docstring). -/
def RnV (st : machine.Store S) [L : LawfulStore st] (T Cs Vc U : Set U64) (ct kb : U64) (b : U64) : Prop :=
  b ∈ U ∨ VcW Vc b ∨ (∃ y ∈ T, RegW y b ∨ b = wa y 3672#u64) ∨ b = stA ct ∨
    ∃ c ∈ Cs, ∃ o : U64, o.val < 4288 ∧ o.val ≠ 88 ∧ ∃ s1 : S, L.ksb s1 = kb ∧ b = L.nodeAt s1 c o

section rnv
variable {Vc : Set U64} {ct kb : U64}

theorem RnV.ksb {kb' b : U64} (e : kb = kb') (h : RnV st T Cs Vc U ct kb b) : RnV st T Cs Vc U ct kb' b := e ▸ h

/-- An `RnV` word is a QueueVsWs `VW` word with `Cw = (· = ct)`. -/
theorem rnv_vw {b : U64} (hct : ct ∈ T) (h : RnV st T Cs Vc U ct kb b) :
    VW st T Cs Vc U kb (· = ct) b := by
  rcases h with h | h | ⟨y, hy, h | h⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inr (Or.inr (Or.inl h))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ct, hct, Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem rnv_wr_vc {s : S} {v0 o val : U64} (hv : v0 ∈ Vc) (ho : o.val < 4096) (h8 : o.val % 8 = 0)
    (hal : Aligned (wa v0 o)) : WritesIn st s (L.wr s (wa v0 o) val) (RnV st T Cs Vc U ct kb) :=
  (writesIn_wr hal).mono fun b e => by rw [e]; exact Or.inr (Or.inl (vcw_of hv ho h8))

theorem rnv_wr_rv {s : S} {y v : U64} (hT : TcbPlaced T) (hy : y ∈ T) :
    WritesIn st s (L.wr s (wa y 3672#u64) v) (RnV st T Cs Vc U ct kb) :=
  (writesIn_wr (field_aligned (hT y hy) (by simp) (by simp))).mono fun b e => by
    rw [e]; exact Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inr rfl⟩))

theorem rnv_regs {s s' : S} {y : U64} (hy : y ∈ T) (w : WritesIn st s s' (RegW y)) :
    WritesIn st s s' (RnV st T Cs Vc U ct kb) :=
  w.mono fun _ hb => Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hb⟩))

theorem rnv_node {c o : U64} {s1 : S} (hc : c ∈ Cs) (ho : o.val < 4288) (h88 : o.val ≠ 88) (hk : L.ksb s1 = kb) :
    RnV st T Cs Vc U ct kb (L.nodeAt s1 c o) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, o, ho, h88, s1, hk, rfl⟩)))

/-- `set_thread_state ct`'s words (QueueSlotTyDec's `sts_fine`) are `RnV` words. -/
theorem rnv_sts {s s' : S} {c : U64} (hc : c ∈ Cs) (hk : L.ksb s = kb)
    (w : WritesIn st s s' (fun b => b = stA ct ∨ b = L.nodeAt s c layout.node.SCHED_ACTION)) :
    WritesIn st s s' (RnV st T Cs Vc U ct kb) :=
  w.mono fun b hb => hb.elim (fun e => Or.inr (Or.inr (Or.inr (Or.inl e)))) fun e => by
    rw [e]; exact rnv_node hc (by rw [act_val]; omega) (by rw [act_val]; omega) hk

/-- **`write_state_from_frame`'s words are `RnV` words** (`vc ∈ Vc`). -/
theorem rnv_wsf {s s' : S} {vc : U64} (hv : vc ∈ Vc) (w : WritesIn st s s' (WsfW T vc)) :
    WritesIn st s s' (RnV st T Cs Vc U ct kb) :=
  w.mono fun b hb => by
    rcases hb with ⟨o, -, ho, h8, rfl⟩ | ⟨y, hy, hr⟩
    · exact Or.inr (Or.inl (vcw_of hv ho h8))
    · exact Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hr⟩))

end rnv

/-! ## The stall and `complete_run` -/

/-- **The stall's words are node words** (QueueVsWs's `smp.remote_tcb_stall.vw` text over `RnV`). -/
theorem smp.remote_tcb_stall.rnv (hA : P0.ArchTotal ar) {Vc : Set U64} {ct : U64} {s0 s : S}
    (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (a : A) (y : U64) :
    smp.remote_tcb_stall st ar s a y ⦃ s' _ => WritesIn st s s' (RnV st T Cs Vc U ct (L.ksb s)) ∧
      ∀ b ∈ Ω, L.mem s' b = L.mem s b ⦄ := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  have hb := hb1.blk
  obtain ⟨⟨Q0, R0, hq0⟩, hb0, hx0, hs0, hg0⟩ := hb1.blk
  refine WP.spec_mono (WP.spec_and (smp.remote_tcb_stall.blk hA s a y hb)
    (smp.remote_tcb_stall.all hA s a y hq0 hb0 hx0 hs0 hg0)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨-, f1, -⟩, _, _, _, _, _, _, _, _, _, keep, kΩ⟩
  refine And.intro ⟨f1.1, f1.2.1, fun b hal hn => ?_⟩ kΩ
  by_cases hΩ : b ∈ Ω
  · exact kΩ b hΩ
  by_cases hk : KW st T Cs Sg Scs Z ∅ s b
  · rcases hk with ⟨z, hz, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, h88, rfl⟩ | hS | ⟨c, hc, hin⟩ | ⟨e, he, -⟩
    · have hza := hq0.tcbs z hz
      have hv := field_val hza hK
      have := hza.align
      unfold Aligned at hal
      exact keep z hz K hK (by omega)
    · exact absurd (rnv_node hc ho h88 rfl) hn
    · exact absurd (hg0.sub b hS) hΩ
    · exact absurd (hx0.1.scW c hc b hal hin) hΩ
    · exact absurd he (Set.notMem_empty e)
  · exact f1.2.2 b hal hk

set_option maxHeartbeats 4000000 in
/-- `vcpu.complete_run.rnv` with the state before `set_thread_state` exported: up to there only user words, VCPU
words, registers and `RUN_VCPU` words are written. -/
theorem vcpu.complete_run.pre (hA : P0.ArchTotal ar) {Vc Ub : Set U64}
    {s0 s : S} (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hW : ∀ v ∈ Vc, VcWords Ω Sg v)
    (hU : ∀ b ∈ Ub, UsrW st T Cs H Sg Scs Z s b) (a : A) (y stop m1 m2 m3 : U64) (hy : y ∈ T)
    (hvc : L.mem s (runVcpuA y) ≠ 0#u64 → L.mem s (runVcpuA y) ∈ Vc)
    (hbuf : L.mem s (runVcpuA y) ≠ 0#u64 → RunBuf st Ub s y) :
    vcpu.complete_run st ar s a y stop m1 m2 m3 ⦃ s' _ => WritesIn st s s' (RnV st T Cs Vc Ub y (L.ksb s)) ∧
      (s' = s ∨ ∃ s10 : S, Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s10 ∧
        WritesIn st s s10 (fun b => b ∈ Ub ∨ VcW Vc b ∨ ∃ z ∈ T, RegW z b ∨ b = wa z 3672#u64) ∧
        sched.set_thread_state st s10 y sched.TS_RUNNING = ok s') ⦄ := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  have q := hb1.1.choose_spec.choose_spec
  have hT := q.tcbs
  have hta := hT y hy
  have hal : ∀ b ∈ Ub, Aligned b := fun b hb => (hU b hb).out.1
  unfold vcpu.complete_run
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq, L.write_eq]
  by_cases hv0 : L.mem s (core.num.U64.wrapping_add y 3672#u64) = 0#u64
  · rw [if_pos hv0]; exact (WP.spec_ok _).2 ⟨WritesIn.refl _ _, Or.inl rfl⟩
  rw [if_neg hv0]
  have hvc' : L.mem s (wa y 3672#u64) ∈ Vc := hvc hv0
  have hbuf' : RunBuf st Ub s y := hbuf hv0
  refine WP.spec_bind (hA.vcpu_flush_state _ _ _) fun a1 _ => ?_
  refine WP.spec_bind (Pₘ := fun s2 => WritesIn st s s2 (· ∈ Ub)) ?_ fun s2 w2 => ?_
  · split
    · have hs : obj.Tcb.slot y layout.tcb.SLOT_BUFFER = ok (sbWordA y) := by
        simp [obj.Tcb.slot, lift, sbWordA]
      rw [hs, bind_ok]
      refine WP.spec_bind (spec_eq' (P0.obj.Slot.cap.p0 st (sbWordA y) s L.total)) fun c hc0 => ?_
      obtain ⟨hc, -⟩ := hc0
      cases c
      all_goals try exact (WP.spec_ok _).2 (WritesIn.refl _ _)
      rename_i ptr size rights dev c1 c2 c3 c4
      refine WP.spec_bind (spec_eq' (P0.capability.FrameSize.bits.p0 size)) fun bits ⟨hbits, _⟩ => ?_
      have h63 : (bits &&& 63#u64).val < 64 := by
        rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp)
      refine WP.spec_bind (spec_eq' (P0.one_shift_positive _ h63)) fun sz ⟨hsz, _⟩ => ?_
      by_cases hd : dev = true
      · rw [if_pos hd]; exact (WP.spec_ok _).2 (WritesIn.refl _ _)
      rw [if_neg hd]
      split
      · rename_i hrw
        split
        · rename_i ho
          split
          · rename_i hlt
            have hlt' : (L.mem s (core.num.U64.wrapping_add (L.mem s (core.num.U64.wrapping_add y 3672#u64))
                vcpu.RUN_OFFSET)).val < sz.val := hlt
            step as ⟨i7, hi7⟩
            split
            · rename_i hge
              have hge' : 1024 ≤ i7.val := by scalar_tac
              have hF := hbuf' ptr size rights dev c1 c2 c3 c4 bits sz hc (by simpa using hd) hrw hbits hsz
                ho hlt' (by unfold runOffA runVcpuA; omega)
              exact vcpu.read_state_to_frame.fw hA s a1 _ _ _ hF hal
            · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
          · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
        · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
      · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
    · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  have K2 : WritesIn st s s2 (RnV st T Cs Vc Ub y (L.ksb s)) := w2.mono fun b hb => Or.inl hb
  obtain ⟨F2, B2, S2⟩ := UbF.usr h hU w2
  have hw : VcWords Ω Sg (L.mem s (core.num.U64.wrapping_add y 3672#u64)) := hW _ hvc'
  have hx := hw vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])
  have K3 := rnv_wr_vc (st := st) (T := T) (Cs := Cs) (U := Ub) (kb := L.ksb s) (ct := y) (s := s2) (val := 0#u64)
    hvc' (o := vcpu.RUN_CALLER) (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]) hx.1
  obtain ⟨F3, B3, S3⟩ := UbF.omega (v := 0#u64) F2.cur hx.1 hx.2.1 hx.2.2
  have K4 := rnv_wr_rv (st := st) (Cs := Cs) (Vc := Vc) (U := Ub) (kb := L.ksb s) (ct := y)
    (s := L.wr s2 (wa (L.mem s (wa y 3672#u64)) vcpu.RUN_CALLER) 0#u64) (v := 0#u64) hT hy
  obtain ⟨F4, B4, S4, rv4⟩ := UbF.rv0w F3.cur hy
  refine vck_regs _ y stop m1 m2 m3 hta fun s10 w10 => ?_
  have K10 := rnv_regs (Cs := Cs) (Vc := Vc) (U := Ub) (kb := L.ksb s) (ct := y) hy w10
  have k10 : L.ksb s10 = L.ksb s := (K2.trans1 (K3.trans1 (K4.trans1 K10))).1
  obtain ⟨F10, B10, S10⟩ := UbF.regs F4.cur hy w10
  have F := ((F2.trans F3).trans F4).trans F10
  obtain ⟨_, _, _, q10⟩ := Cur0.q F.cur
  have N : WritesIn st s s10 (fun b => b ∈ Ub ∨ VcW Vc b ∨ ∃ z ∈ T, RegW z b ∨ b = wa z 3672#u64) := by
    have N2 : WritesIn st s s2 (fun b => b ∈ Ub ∨ VcW Vc b ∨ ∃ z ∈ T, RegW z b ∨ b = wa z 3672#u64) :=
      w2.mono fun _ hb => Or.inl hb
    refine N2.trans1 (WritesIn.trans1 ((writesIn_wr hx.1).mono fun b e => ?_)
      (WritesIn.trans1 ((writesIn_wr (field_aligned hta (by simp) (by simp))).mono fun b e => ?_)
        (w10.mono fun _ hb => Or.inr (Or.inr ⟨y, hy, Or.inl hb⟩))))
    · rw [e]; exact Or.inr (Or.inl (vcw_of hvc' (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])))
    · rw [e]; exact Or.inr (Or.inr ⟨y, hy, Or.inr rfl⟩)
  refine WP.spec_bind (spec_eq' (sts_fine s10 y sched.TS_RUNNING (q10.nodes _ q10.cur) (q10.tcbs y hy)))
    fun s11 ⟨e11, w11⟩ => ?_
  have K11 := rnv_sts (T := T) (Vc := Vc) (U := Ub) q10.cur k10 w11
  exact vck_vm_tail hA s11 a1 y (P := fun x => WritesIn st s x (RnV st T Cs Vc Ub y (L.ksb s)) ∧
      (x = s ∨ ∃ s10 : S, Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s10 ∧
        WritesIn st s s10 (fun b => b ∈ Ub ∨ VcW Vc b ∨ ∃ z ∈ T, RegW z b ∨ b = wa z 3672#u64) ∧
        sched.set_thread_state st s10 y sched.TS_RUNNING = ok x))
    ⟨K2.trans1 (K3.trans1 (K4.trans1 (K10.trans1 K11))), Or.inr ⟨s10, F.cur, N, e11⟩⟩

/-- **`complete_run`'s words** (module docstring; QueueVsWs's `complete_run.vw` text over `RnV`, `VcTy` replaced by
the facts it reads). -/
theorem vcpu.complete_run.rnv (hA : P0.ArchTotal ar) {Vc Ub : Set U64}
    {s0 s : S} (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hW : ∀ v ∈ Vc, VcWords Ω Sg v)
    (hU : ∀ b ∈ Ub, UsrW st T Cs H Sg Scs Z s b) (a : A) (y stop m1 m2 m3 : U64) (hy : y ∈ T)
    (hvc : L.mem s (runVcpuA y) ≠ 0#u64 → L.mem s (runVcpuA y) ∈ Vc)
    (hbuf : L.mem s (runVcpuA y) ≠ 0#u64 → RunBuf st Ub s y) :
    vcpu.complete_run st ar s a y stop m1 m2 m3 ⦃ s' _ => WritesIn st s s' (RnV st T Cs Vc Ub y (L.ksb s)) ⦄ :=
  WP.spec_mono (vcpu.complete_run.pre hA h hW hU a y stop m1 m2 m3 hy hvc hbuf) fun _ hr => hr.1

end ST
end R
end W7

end

end Fl4ProofsA64.P1
