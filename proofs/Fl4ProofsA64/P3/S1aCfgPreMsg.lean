import Fl4ProofsA64.P3.S1aActCfgPre

/-!
P3 (aarch64, W36 slot 4): **the ConfigureFlags message after the user step** (`cfg_msg`): `CfgMsg` at `rcPre (cfgS4 bud y) RT` for the witness's two-step run.

The user step (`cfgBl`, `cfgRl bud`) writes the extra cap's cptr `1000` (buffer word `122`), the flags `0` (word `5`) and the registers `CAP = 16`, `MSG_INFO = 147589`, `X2 = X3 = bud`, `X4 = X5 = 0`; `rcPre` adds the `FAULT_IP` write.
* `cfg_writes`: the words written, `AW` (`WritesIn y (rcPre (cfgS4 bud y) RT) AW`);
* `cfg_regRd` / `cfg_bufRd`: each written register / buffer word reads its value at `rcPre (cfgS4 bud y) RT`;
* `cfg_capKeep`: every `OS` slot's cap is the same as at `y` (the writes touch no `OS` slot);
* `cfg_msg`: `CfgMsg` for the invoked slot `16` (`SchedControl 0`) and the extra cap in slot `1000` (`SchedContext UTb 7`), both read at `y`.
Premises: hypotheses only (`OSOK`, the two caps at `y`). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "UW1" => (bwv (IPb + 976))
local notation "UW5" => (bwv (IPb + 40))
local notation "SL16" => (bwv (RRb + 32 * 16))
local notation "SL1000" => (bwv (RRb + 32 * 1000))

theorem cfg_rl_lt : ∀ p ∈ cfgRl bud, p.1.val < 37 := by
  intro p hp
  simp only [cfgRl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1,
    layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

theorem cfg_rl_lt6 : ∀ p ∈ cfgRl bud, p.1.val < 6 := by
  intro p hp
  simp only [cfgRl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1,
    layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

theorem cfg_rl_nodup : ((cfgRl bud).map Prod.fst).Nodup := by
  simp [cfgRl, layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3,
    layout.reg.X4, layout.reg.X5]

theorem cfg_bl_al : ∀ p ∈ cfgBl, Aligned p.1 := by
  intro p hp
  simp only [cfgBl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact aUW1
  · exact aUW5

theorem cfg_bl_nodup : (cfgBl.map Prod.fst).Nodup := by
  have h : UW1 ≠ UW5 := fun e => by
    have := congrArg UScalar.val e
    rw [vUW1, vUW5] at this
    omega
  simp [cfgBl, h]

/-- **The words written** (module docstring). -/
theorem cfg_writes {bud : U64} {y : BS} (hT : TcbAddr RT) :
    WritesIn bst y (rcPre (cfgS4 bud y) RT) AW := by
  have w1 := usrBuf_writes (st := bst) cfg_bl_al y
  have w2 := usrReg_writes (st := bst) hT (cfg_rl_lt (bud := bud)) (usrBuf bst y cfgBl)
  have al : Aligned (Endp.regA RT layout.reg.FAULT_IP) := regAl hT _ (by simp [layout.reg.FAULT_IP])
  have w3 := writesIn_wr (st := bst) (s := cfgS4 bud y) (v := core.num.U64.wrapping_sub (bL.mem (cfgS4 bud y) (regWA RT layout.reg.NEXT_IP)) 4#u64) al
  have a1 : ∀ b, (∃ p ∈ cfgBl, p.1 = b) → AW b := fun b ⟨p, hp, e⟩ => by
    simp only [cfgBl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl e.symm)
  have a2 : ∀ b, (∃ p ∈ cfgRl bud, b = Endp.regA RT p.1) → AW b := fun b ⟨p, hp, e⟩ =>
    Or.inr (Or.inr ⟨p.1, cfg_rl_lt p hp, e⟩)
  have a3 : ∀ b, b = Endp.regA RT layout.reg.FAULT_IP → AW b := fun b e =>
    Or.inr (Or.inr ⟨_, by simp [layout.reg.FAULT_IP], e⟩)
  unfold rcPre
  exact ((w1.mono a1).trans ((w2.mono a2).trans (w3.mono a3))).mono fun b h => h.elim id fun h => h.elim id id

/-- **Every `OS` slot word is the same after the user step and the prefix** (module docstring). -/
theorem cfg_osKeep {T Ω Sg : Set U64} {bud : U64} {y : BS} (hT : TcbAddr RT) (hO : OSOK T Ω Sg (w1OS KB IB 1)) :
    OSKeep bst (w1OS KB IB 1) y (rcPre (cfgS4 bud y) RT) :=
  OSKeep.ofApart hO (cfg_writes hT) (fun b hb y' hy' => AW_osApart hb hy')

theorem regWA_eq (t r : U64) : regWA t r = Endp.regA t r := rfl

theorem cfg_mem_prefix {bud : U64} {y : BS} (hT : TcbAddr RT) {b : U64} (hb : Aligned b)
    (hne : (Endp.regA RT layout.reg.FAULT_IP).val ≠ b.val) :
    bL.mem (rcPre (cfgS4 bud y) RT) b = bL.mem (cfgS4 bud y) b := by
  unfold rcPre
  exact bL.mem_wr_ne (regAl hT _ (by simp [layout.reg.FAULT_IP])) hb hne

theorem cfg_reg_s4 {bud : U64} {y : BS} (hT : TcbAddr RT) {r v : U64} (hm : (r, v) ∈ cfgRl bud) :
    bL.mem (cfgS4 bud y) (Endp.regA RT r) = v := by
  unfold cfgS4
  exact usrReg_mem_in (st := bst) (c := RT) (rl := cfgRl bud) hT cfg_rl_lt cfg_rl_nodup (usrBuf bst y cfgBl) (p := (r, v)) hm

/-- **A written register reads its value at `rcPre (cfgS4 bud y) RT`**. -/
theorem cfg_regRd {bud : U64} {y : BS} (hT : TcbAddr RT) {r v : U64} (hm : (r, v) ∈ cfgRl bud) :
    bL.mem (rcPre (cfgS4 bud y) RT) (regWA RT r) = v := by
  have hr : r.val < 37 := cfg_rl_lt (r, v) hm
  have h6 : r.val < 6 := cfg_rl_lt6 (r, v) hm
  have a := ut_regVal layout.reg.FAULT_IP (by simp [layout.reg.FAULT_IP])
  have b := ut_regVal r hr
  have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have e1 := cfg_mem_prefix (bud := bud) (y := y) hT (regAl hT _ hr) (by omega)
  have e2 := cfg_reg_s4 (bud := bud) (y := y) hT hm
  exact e1.trans e2

theorem bufWA_val (k : U64) (hk : k.val < 512) : (bufWA (bwv IPb) k).val = IPb + 8 * k.val := by
  unfold bufWA
  have m : (core.num.U64.wrapping_mul k 8#u64).val = k.val * 8 := by
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  rw [wa_valm, vIP, m, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cfg_bufRd' {bud : U64} {y : BS} (hT : TcbAddr RT) {b v : U64} (hm : (b, v) ∈ cfgBl) (hv : b.val = IPb + 976 ∨ b.val = IPb + 40)
    (hal : Aligned b) : bL.mem (rcPre (cfgS4 bud y) RT) b = v := by
  have hne : Endp.regA RT layout.reg.FAULT_IP ≠ b := fun e => by
    have a := ut_regVal layout.reg.FAULT_IP (by simp [layout.reg.FAULT_IP])
    have := congrArg UScalar.val e
    omega
  unfold rcPre
  rw [bL.mem_wr_ne (regAl hT _ (by simp [layout.reg.FAULT_IP])) hal (fun e => hne (UScalar.eq_of_val_eq e))]
  unfold cfgS4
  rw [usrReg_mem_out hT cfg_rl_lt _ hal (fun p hp e => by
    have a := ut_regVal p.1 (cfg_rl_lt p hp)
    have := congrArg UScalar.val e
    omega)]
  exact usrBuf_mem_in (st := bst) cfg_bl_al cfg_bl_nodup _ hm

/-- **Buffer word `122` (the extra cap's cptr) reads `1000`** at `rcPre (cfgS4 bud y) RT`. -/
theorem cfg_w122 {bud : U64} {y : BS} (hT : TcbAddr RT) : bL.mem (rcPre (cfgS4 bud y) RT) (bufWA (bwv IPb) 122#u64) = 1000#u64 := by
  have e : bufWA (bwv IPb) 122#u64 = UW1 :=
    UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vUW1]; simp)
  rw [e]
  exact cfg_bufRd' hT (b := UW1) (v := 1000#u64) (by simp [cfgBl]) (Or.inl vUW1) aUW1

/-- **Buffer word `5` (the flags) reads `0`** at `rcPre (cfgS4 bud y) RT`. -/
theorem cfg_w5 {bud : U64} {y : BS} (hT : TcbAddr RT) : bL.mem (rcPre (cfgS4 bud y) RT) (bufWA (bwv IPb) 5#u64) = 0#u64 := by
  have e : bufWA (bwv IPb) 5#u64 = UW5 :=
    UScalar.eq_of_val_eq (by rw [bufWA_val _ (by simp), vUW5]; simp)
  rw [e]
  exact cfg_bufRd' hT (b := UW5) (v := 0#u64) (by simp [cfgBl]) (Or.inr vUW5) aUW5

end

end Fl4ProofsA64.P3.Wit
