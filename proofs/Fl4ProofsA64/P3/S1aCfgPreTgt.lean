import Fl4ProofsA64.P3.S1aCfgPreMsg

/-!
P3 (aarch64, W36 slot 4): **the target facts of the ConfigureFlags after the user step** (`cfg_tgt`): `CfgTgt` at `rcPre (cfgS4 bud y) RT` for the new Scheduling Context `UTb` (size `2^7`) and the root SC `SCb`.

`CfgY y` bundles what the Retype exit state `y` gives (`ut_postSc`): `RunCtx`, the kernel base and core, the zero window of the new SC, the root SC's words (`rscW`), `CONSUMED = 0`.
* `keep4`: a word that is not written (`¬ AW`) is the same at `y` and at `rcPre (cfgS4 bud y) RT`;
* `cfg_runCtx`: `RunCtx` holds at `rcPre (cfgS4 bud y) RT` (the buffer words are no footprint word, registers never are, the prefix writes a register);
* `cfg_tgt`: `CfgTgt`.
Premises: hypotheses only (`CfgY`). No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "wa" => core.num.U64.wrapping_add

/-- **What the Retype exit state `y` gives the second entry** (module docstring). -/
structure CfgY (y : BS) (wNow sl : U64) : Prop where
  R : RunCtx bst (HK).tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y
  tcbs : TcbPlaced (HK).tcbs
  ky : bL.ksb y = KB
  cy : bL.cpu y = 0#u64
  win : ∀ b : U64, Aligned b → UTb ≤ b.val → b.val < UTb + 128 → bL.mem y b = 0#u64
  rsc : ∀ K : U64, K.val < 128 → K.val % 8 = 0 → bL.mem y (wa (bwv SCb) K) = rscW wNow sl K.val
  cons : bL.mem y (bL.nodeAt y (bL.cpu y) layout.node.CONSUMED) = 0#u64

theorem vUT : (bwv UTb).val = UTb := bwv_val (by norm_num)

/-- A word off the saved registers of the root thread and off the IPC-buffer page is not written. -/
theorem notAW {b : U64} (h1 : b.val < IPb ∨ IPb + 4096 ≤ b.val) (h2 : b.val < RTb + 256 ∨ RTb + 256 + 8 * 37 ≤ b.val) : ¬ AW b := by
  rintro (rfl | rfl | ⟨x, hx, rfl⟩)
  · rw [vUW1] at h1; omega
  · rw [vUW5] at h1; omega
  · rw [ut_regVal x hx] at h2; omega

theorem keep4 {bud : U64} {y : BS} (hT : TcbAddr RT) {b : U64} (hb : Aligned b) (h : ¬ AW b) :
    bL.mem (rcPre (cfgS4 bud y) RT) b = bL.mem y b :=
  (cfg_writes hT).mem_eq hb h

theorem cfg_runCtx4 {bud wNow sl : U64} {y : BS} (Y : CfgY y wNow sl) :
    RunCtx bst (HK).tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (cfgS4 bud y) := by
  have hTP : TcbPlaced (HK).tcbs := Y.tcbs
  have R1 := Y.R.usrBuf (bl := cfgBl) cfg_bl_al (fun p hp hF => by
    simp only [cfgBl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (AW_far Y.R Y.ky Y.cy hTP (Or.inl rfl)).2.2 hF
    · exact (AW_far Y.R Y.ky Y.cy hTP (Or.inr (Or.inl rfl))).2.2 hF)
  unfold cfgS4
  exact R1.usrReg hTP cfg_rl_lt

theorem cfg_runCtx {bud wNow sl : U64} {y : BS} (Y : CfgY y wNow sl) :
    RunCtx bst (HK).tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (rcPre (cfgS4 bud y) RT) :=
  (cfg_runCtx4 Y).wrFip _

theorem tcbWordVal (hT : TcbAddr RT) (K : U64) (hK : K.val < 4096) : (wa RT K).val = RTb + K.val := by
  rw [tw_val hT.fits hK, vRT]

/-- **`CfgTgt` at `rcPre (cfgS4 bud y) RT`** for the new SC `UTb` (module docstring). -/
theorem cfg_tgt {bud wNow sl : U64} {y : BS} (Y : CfgY y wNow sl) :
    CfgTgt (HK).tcbs (rcPre (cfgS4 bud y) RT) RT (bwv SCb) (bwv UTb) 7 := by
  have hT : TcbAddr RT := Y.R.taddr
  have R4 := cfg_runCtx (bud := bud) Y
  have np := R4.placed
  have hk : bL.ksb (rcPre (cfgS4 bud y) RT) = bL.ksb y := (cfg_writes hT).1
  have hc : bL.cpu (rcPre (cfgS4 bud y) RT) = bL.cpu y := (cfg_writes hT).2.1
  have nodeEq : ∀ o, bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) o = bL.nodeAt y (bL.cpu y) o :=
    fun o => by rw [hc, nodeAt_of_ksb hk]
  have nodeV : ∀ o : U64, o.val < 4288 →
      (bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) o).val = KBn + 223488 + o.val := fun o ho => by
    rw [nodeAt_val np ho]
    simp [LawfulStore.nodeBase, hk, hc, Y.ky, Y.cy]
  have vSt : (stA RT).val = RTb + 3328 := by rw [stA_eq, tcbWordVal hT _ (by simp)]; simp
  have vSc : (scA RT).val = RTb + 3464 := by unfold scA; rw [tcbWordVal hT _ (by simp)]; simp
  have vIq : (inqA RT).val = RTb + 3592 := by unfold inqA; rw [tcbWordVal hT _ (by simp)]; simp
  have vYl : (yieldA RT).val = RTb + 3472 := by unfold yieldA; rw [tcbWordVal hT _ (by simp)]; simp
  have vMx : (maxA (bwv SCb)).val = SCb + 72 := by
    unfold maxA; rw [wadd_val (by simp [layout.sc.REFILL_MAX, vSC])]; simp [vSC, layout.sc.REFILL_MAX]
  have vTc : (scTcbA (bwv UTb)).val = UTb + 24 := by
    unfold scTcbA; rw [wadd_val (by simp [layout.sc.TCB, vUT])]; simp [vUT, layout.sc.TCB]
  have vU := vUT
  have out : ∀ a : U64, (a.val < UTb ∨ UTb + 128 ≤ a.val) → Outside a (bwv UTb) 7 := fun a h => by
    unfold Outside; rw [vU]; norm_num; omega
  refine
    { sc0 := ?_
      rmax := ?_
      maxne := ?_
      maxal := ?_
      null := ?_
      tcbne := ?_
      tcbal := ?_
      placed := ?_
      room := ?_
      clock := ?_
      stOut := ?_
      maxOut := ?_
      scOut := ?_
      inqOut := ?_
      nodeOut := ?_
      yieldOut := ?_
      footOut := ?_
      cons := ?_ }
  · intro e; have := congrArg UScalar.val e; rw [vSC] at this; simp at this
  · unfold LawfulStore.rmax
    have al : Aligned (maxA (bwv SCb)) := by unfold Aligned; omega
    rw [keep4 hT al (notAW (by omega) (by omega))]
    have h := Y.rsc layout.sc.REFILL_MAX (by simp [layout.sc.REFILL_MAX]) (by simp [layout.sc.REFILL_MAX])
    unfold maxA
    rw [h]
    simp [rscW, layout.sc.REFILL_MAX]
  · intro e; have := congrArg UScalar.val e; omega
  · unfold Aligned; omega
  · have al : Aligned (scTcbA (bwv UTb)) := by unfold Aligned; omega
    rw [keep4 hT al (notAW (by omega) (by omega))]
    exact Y.win _ al (by omega) (by omega)
  · intro e; have := congrArg UScalar.val e; omega
  · unfold Aligned; omega
  · refine ⟨by norm_num, ?_, ?_⟩ <;> rw [vU] <;> norm_num
  · simp [absMax]
  · refine ⟨nodeAt_aligned np (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]), ?_⟩
    show Outside (bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) layout.node.CUR_TIME) _ _
    exact out _ (Or.inl (by rw [nodeV _ (by simp [layout.node.CUR_TIME])]; simp [layout.node.CUR_TIME] <;> omega))
  · exact out _ (Or.inl (by omega))
  · exact out _ (Or.inl (by omega))
  · exact out _ (Or.inl (by omega))
  · exact out _ (Or.inl (by omega))
  · intro o ho
    exact out _ (Or.inl (by rw [nodeV o ho]; omega))
  · exact out _ (Or.inl (by omega))
  · intro b hF
    rcases rcFoot_nodeCases R4 hF with ⟨K, h1, h2⟩ | ⟨o, ho, e⟩
    · rw [vRT] at h1; exact out _ (Or.inl (by omega))
    · have hlt : o.val < 4288 := by omega
      exact out _ (Or.inl (by rw [e, nodeV o hlt]; omega))
  · show bL.mem (rcPre (cfgS4 bud y) RT) (bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) layout.node.CONSUMED) = 0#u64
    have ho : (layout.node.CONSUMED).val < 4288 := by simp [layout.node.CONSUMED]
    have al := nodeAt_aligned np ho (by simp [layout.node.CONSUMED])
    rw [keep4 hT al (notAW (by rw [nodeV _ ho]; omega) (by rw [nodeV _ ho]; omega)), nodeEq]
    exact Y.cons

/-- **A node word of the core is the same after the user step and the prefix as at `y`.** -/
theorem cfg_nodeRd {bud wNow sl : U64} {y : BS} (Y : CfgY y wNow sl) (o : U64) (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    bL.mem (rcPre (cfgS4 bud y) RT) (bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) o) =
      bL.mem y (bL.nodeAt y (bL.cpu y) o) := by
  have hT : TcbAddr RT := Y.R.taddr
  have R4 := cfg_runCtx (bud := bud) Y
  have np := R4.placed
  have hk : bL.ksb (rcPre (cfgS4 bud y) RT) = bL.ksb y := (cfg_writes hT).1
  have hc : bL.cpu (rcPre (cfgS4 bud y) RT) = bL.cpu y := (cfg_writes hT).2.1
  have nodeEq : bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) o = bL.nodeAt y (bL.cpu y) o := by
    rw [hc, nodeAt_of_ksb hk]
  have nv : (bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) o).val = KBn + 223488 + o.val := by
    rw [nodeAt_val np ho]
    simp [LawfulStore.nodeBase, hk, hc, Y.ky, Y.cy]
  have al := nodeAt_aligned np ho h8
  rw [keep4 hT al (notAW (by rw [nv]; omega) (by rw [nv]; omega)), nodeEq]

/-- **A node word of the core, after the user step and the prefix, lies at `KB + 223488 + o`.** -/
theorem cfg_nodeV {bud wNow sl : U64} {y : BS} (Y : CfgY y wNow sl) (o : U64) (ho : o.val < 4288) :
    (bL.nodeAt (rcPre (cfgS4 bud y) RT) (bL.cpu (rcPre (cfgS4 bud y) RT)) o).val = KBn + 223488 + o.val := by
  have hT : TcbAddr RT := Y.R.taddr
  have np := (cfg_runCtx (bud := bud) Y).placed
  have hk : bL.ksb (rcPre (cfgS4 bud y) RT) = bL.ksb y := (cfg_writes hT).1
  have hc : bL.cpu (rcPre (cfgS4 bud y) RT) = bL.cpu y := (cfg_writes hT).2.1
  rw [nodeAt_val np ho]
  simp [LawfulStore.nodeBase, hk, hc, Y.ky, Y.cy]

end

end Fl4ProofsA64.P3.Wit
