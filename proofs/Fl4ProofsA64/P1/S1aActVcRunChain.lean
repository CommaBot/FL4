/-
P1 (aarch64, A64-P1 Wave-31 slot 4): **`ARMVCPURun` (`vcpu::decode_run`) maps a chain state with `DelIn` to one**.

* **`S1aChain.ofKeepAc`**: `S1aChain.ofKeep` with the exit's SC set free.
* **`DelIn.ofCarryT`**: `DelIn.ofCarry` with `VcTy` at the exit given directly. `ofCarry` takes `VKeep`, which is **false** for
  `ARMVCPURun`: it writes words of the VCPU object and `RUN_VCPU(ct)`.
* **`vcpu.decode_run.chainD`**: an instance of `vcpu.decode_run.pcr` (`MdbRunQ`). The chain is built at the state after
  `set_thread_state ct TS_RUNNING_VM` (the walk's carry `RQ` closed as in `runS`; `VcTy` from the footprints), and
  `vcpu.check.swCKD` takes it over `vcpu.check`.

* (Wave 32) **`vcpu.decode_run.chainDA`**: `chainD`'s proof with the active-SC set `Ac` fixed (`BlkOK.retarget`, `S1aAcRet`: the walk's writes keep
  every `REFILL_MAX` word) and `OSKeep` at the exit (`vcpu.check.swCKDA`); `chainD` is its corollary, statement unchanged.

**Premises**: [P] `P0.ArchTotal`; the chain with `DelIn`, `DecPre`, `SysPlace`, the invoked cap. No new predicate, no `[S]`.
No concrete witness: `S2` has no VCPU object, so `DecPre` at a `Vcpu` cap is [V?]. New file only.
-/
import Fl4ProofsA64.P1.MdbRunQ
import Fl4ProofsA64.P1.S1aAcRet
import Fl4ProofsA64.P1.S1aEntryStagesA
import Fl4ProofsA64.P1.S1aEntryRpWVC
import Fl4ProofsA64.P1.S1aEntryRpWVE

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "C0" s0:max s:max => Cur0 st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s0 s

/-- **`S1aChain.ofKeep` with the exit's SC set free** (its proof). -/
theorem S1aChain.ofKeepAc {s q : S} {Ac' : Set U64}
    (C : S1aChain st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac s)
    (d : ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q)
    (blk : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChain st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' q := by
  obtain ⟨arm, tab, mem, slots⟩ := d
  have vs : VsKeep st (L.ksb s) Pt s q := mem.2 Uq Pt C.del.vr C.fu
  have R' : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n q :=
    C.r2.ofImage mem.1 vs (.ofSame C.r2.capRefs.refs fun _ hy => Or.inl (slots.capA hy))
  obtain ⟨Ub', hsub, hC, hK⟩ := (S1aColU.of arm.1 (S1aArmCol.ofTZ tab C.col))
  exact ⟨Ub', hsub, C.ofKeepParts (by rw [mem.1]; exact C.del) (C.fu.keepO slots) (arm.2.2.2.1 C.vcc) arm.1 arm.2.1 blk
    (by rw [mem.1]; exact C.hks) hC hK (arm.devFr C.df) R' (C.sep.keep slots)
    (C.hik.keep ⟨EdgeKeepOn.ofVsKeep C.r2 vs, arm.hiRoots C.r2.highHeaders⟩)⟩

/-- **`DelIn.ofCarry` with `VcTy` at the exit** (module docstring). -/
theorem DelIn.ofCarryT {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (xc : XC st OS Vc s0 s)
    (xv : XV st H OS Vc s0 s) (hk : L.ksb s = L.ksb s0)
    (vty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s) (hirq : IrqN st (L.ksb s) s) :
    DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have vs : VsKeep st (L.ksb s0) Pt s0 s := xv.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := vty
      ty := I.tyk s0 s I.ty vs
      irq := hirq
      vcc := xc.2.1.1 I.vcc
      fu := xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk

set_option maxHeartbeats 16000000 in
/-- **`vcpu::decode_run` maps a chain state with `DelIn` to one, the kernel base kept, the active set `Ac` fixed** (Wave 32: `chainD`'s
proof with `BlkOK.retarget`; `chainD` is its corollary). -/
theorem vcpu.decode_run.chainDA (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (DP : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) (len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_run st ar s a vc len call buf ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ L.ksb s' = L.ksb s ∧
        OSKeep st OS s s' ⦄ := by
  obtain ⟨Dc, I⟩ := id D
  have B := Dc.sys
  have Y := Dc.sym
  have hks := Dc.hks
  refine vcpu.decode_run.pcr hA I DP P hcap a len call buf (Φ := fun _ s' => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ∧ L.ksb s' = L.ksb s ∧
      OSKeep st OS s s')
    (fun _ => ⟨Ub, subset_rfl, D, rfl, OSKeep.rfl' s⟩) fun x0 x a0 a1 a' h0 w0 hrc c d => ?_
  have hb0 := DP.bxi.blk
  have hT : TcbPlaced H.tcbs := hb0.1.choose_spec.choose_spec.tcbs
  have hct : L.curW s ∈ H.tcbs := DP.bxi.1.choose_spec.choose_spec.curT
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have hW' : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  let U0 : Set U64 := {b | b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b}
  have hUs : ∀ b ∈ U0, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => I.vty.usr b hb.1
  have hUF : ∀ b ∈ U0, FrBw H OS b ∧ FrCw st OS s b := fun b hb => hb.2
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  -- the stall (or nothing): every TCB field and every `Ω` word kept
  have X0 : (∀ y ∈ H.tcbs, ∀ F : U64, F.val < 4096 → F.val % 8 = 0 → L.mem x0 (wa y F) = L.mem s (wa y F)) ∧
      (∀ b ∈ H.omega, L.mem x0 b = L.mem s b) := by
    rcases h0 with e | e
    · rw [e]; exact ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    have h1 := smp.remote_tcb_stall.bxi hA s a0 (L.mem s (wa vc vcpu.TCB)) DP.bxi
    rw [e, WP.spec_ok] at h1
    simp only [WP.uncurry'_pair] at h1
    obtain ⟨-, -, -, -, -, f, o, -⟩ := h1
    exact ⟨f, o⟩
  -- `RUN_VCPU(ct) := vc`, the Stage-2 root, `TS_RUNNING_VM`
  unfold runTailProg
  obtain ⟨Acx, hbx⟩ := c.bxi
  obtain ⟨⟨Qx, Rx, qx⟩, -, -, -, -⟩ := hbx.blk
  obtain ⟨c8, i8, e8, -⟩ := Cur0.vfC (K := 3672#u64) (v := vc) c hct (Or.inr (by simp))
  refine WP.spec_bind (set_stage2_root_same hA _ a' _) ?_
  rintro ⟨s9, a3⟩ e9
  try simp only [uncurry_apply_pair, WP.uncurry'_pair] at e9 ⊢
  subst e9
  obtain ⟨_, _, _, q8⟩ := Cur0.q c8
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.vm_cur0I c8 (Cur0.curEq c8))
    (sts_fine _ (L.curW s) sched.TS_RUNNING_VM (q8.nodes _ q8.cur) (hT _ hct))) fun s10 hs10 => ?_
  obtain ⟨⟨c10, i10, k10⟩, w10⟩ := hs10
  obtain ⟨Ac8, hb8⟩ := c8.bxi
  have d8 := d.trans (RQ.ofV hbx.blk hct (fun b hb' => (hUs b hb').ksb d.w.1) hWv (rnv_wr_rv hT hct) i8)
  have d10 := d8.trans (RQ.ofV hb8.blk hct (fun b hb' => (hUs b hb').ksb d8.w.1) hWv (rnv_sts q8.cur rfl w10) i10)
  -- the walk's close at `s10` (`runS`'s `fin`)
  have f : WritesIn st s s10 (RunW st H Cs Vc OS s s) := d10.w.mono fun b hb => rnn_runW hUF hct hb
  have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s s10 :=
    DMU.ofTc hb0 B.ly.h0 Y B.vr f d10.lv d10.ep (runnable_ne_reply DP.run)
  have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s s10 :=
    { w := dm.w
      lv := fun z hp _ hl => by
        by_cases hz : z = L.curW s
        · subst hz; exact Or.inl ⟨hct, Or.inl (runnable_ne_inactive DP.run)⟩
        · exact dm.lv z hz hp hl
      idle := dm.idle
      isc := dm.isc
      vr := dm.vr
      sym := dm.sym }
  have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
    rw [B.ly.h0] at hk; cases hk
  have hS' := SysL.dfMDU I.del.heap I.del.os I.del.vc (fun b hb => (I.vty.w hb).2.1) hb0 I.del.sca hp0 hp0 B d0
  obtain ⟨Ac10, hb10⟩ := c10.bxi
  have A' := ArmQIAt.ofRunW0 I B hks P.core0 hb0 f hS' hb10.blk
  have osk := RunW.osk I hb0 f
  have kb : L.ksb s10 = L.ksb s := d10.w.1
  have hbA10 : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s10 :=
    BlkOK.retarget hb0 hb10.blk (rnn_rmax_kept hb0 hct (fun b hb => (hUs b hb).sg)
      (by rintro b ⟨v, hv, o, ho, h8, rfl⟩; exact (hW' v hv o ho h8).2.2) d10.w)
  obtain ⟨Ub1, hs1, C10⟩ := S1aChain.ofKeepAc Dc ⟨A'.1, A'.2.1.toDel, A'.2.2, osk⟩ hbA10
  -- the words at `s10`
  -- a VCPU word is no TCB field
  have vt : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ∀ y ∈ H.tcbs, ∀ F : U64, F.val < 4096 →
      wa v o ≠ wa y F := fun v hv o ho h8 y hy F hF e =>
    out_ne_field (qx.omega _ (hW' v hv o ho h8).2.1) hy (qx.tcbs y hy) (K := F) (by omega) (congrArg UScalar.val e.symm)
  have s7w : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s10 (wa v o) = L.mem x (wa v o) := by
    intro v hv o ho h8
    have al := (hW' v hv o ho h8).1
    have e1 : L.mem s10 (wa v o) = L.mem (L.wr x (wa (L.curW s) 3672#u64) vc) (wa v o) := by
      refine w10.mem_eq al ?_
      rintro (e | e)
      · rw [stA_eq] at e
        exact vt v hv o ho h8 _ hct 3328#u64 (by simp) e
      · rw [nodeAt_of_ksb (L.ksb_wr _ _ _), L.cpu_wr] at e
        exact out_ne_node (qx.omega _ (hW' v hv o ho h8).2.1) qx.cur (qx.nodes _ qx.cur) (o := layout.node.SCHED_ACTION)
          (by rw [act_val]; omega) (congrArg UScalar.val e.symm)
    rw [e1]
    exact L.mem_wr_ne (field_aligned (K := 3672#u64) (hT _ hct) (by simp) (by simp)) al
      (fun e => vt v hv o ho h8 _ hct 3672#u64 (by simp) (UScalar.eq_of_val_eq e).symm)
  have xw : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (v ≠ vc ∨ o.val = 0) →
      L.mem s10 (wa v o) = L.mem s (wa v o) := by
    intro v hv o ho h8 hne
    have al := (hW' v hv o ho h8).1
    have e1 : L.mem x (wa v o) = L.mem x0 (wa v o) := by
      refine w0.mem_eq al ?_
      rintro (⟨o', h0', ho', h8', e⟩ | ⟨z, hz, ⟨K', k1, k2, k3, e⟩⟩)
      · refine vcw_ne I.del.vc hv hvc ho ho' (fun hvv => ?_) (congrArg UScalar.val e)
        rcases hne with hne | hne
        · exact absurd hvv hne
        · omega
      · exact vt v hv o ho h8 z hz K' (by omega) e
    rw [s7w v hv o ho h8, e1, X0.2 _ (hW' v hv o ho h8).2.1]
  have xt : ∀ t ∈ H.tcbs, ∀ F : U64, (F.val = 3664 ∨ F.val = 3672) → L.mem x (wa t F) = L.mem s (wa t F) := by
    intro t ht F hF
    have al : Aligned (wa t F) := field_aligned (hT t ht) (by omega) (by omega)
    have e1 : L.mem x (wa t F) = L.mem x0 (wa t F) := by
      refine w0.mem_eq al ?_
      rintro (⟨o, -, ho, h8, e⟩ | ⟨z, hz, ⟨K', k1, k2, k3, e⟩⟩)
      · exact vt vc hvc o ho h8 t ht F (by omega) e.symm
      · exact field_ne (hT t ht) (hT z hz) (K1 := F) (K2 := K') (by omega) (by omega) (fun _ => by omega) e
    rw [e1, X0.1 t ht F (by omega) (by omega)]
  have t3664 : ∀ t ∈ H.tcbs, L.mem s10 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := by
    intro t ht
    have al : Aligned (wa t 3664#u64) := field_aligned (hT t ht) (by simp) (by simp)
    have e1 : L.mem s10 (wa t 3664#u64) = L.mem (L.wr x (wa (L.curW s) 3672#u64) vc) (wa t 3664#u64) := by
      refine w10.mem_eq al ?_
      rintro (e | e)
      · rw [stA_eq] at e
        exact field_ne (hT t ht) (hT _ hct) (K1 := 3664#u64) (K2 := 3328#u64) (by simp) (by simp)
          (fun _ => by simp) e
      · exact node_ne_field (K := 3664#u64) (q8.nodes _ q8.cur) (o := layout.node.SCHED_ACTION)
          (by rw [act_val]; omega) ht (hT t ht) (by simp) (UScalar.eq_of_val_eq (congrArg UScalar.val e).symm)
    rw [e1, L.mem_wr_ne (field_aligned (K := 3672#u64) (hT _ hct) (by simp) (by simp)) al
      (fun e => field_ne (hT _ hct) (hT t ht) (K1 := 3672#u64) (K2 := 3664#u64) (by simp) (by simp)
        (fun _ => by simp) (UScalar.eq_of_val_eq e))]
    exact xt t ht 3664#u64 (Or.inl (by simp))
  have trv : ∀ t ∈ H.tcbs, L.mem s10 (runVcpuA t) = if t = L.curW s then vc else L.mem s (runVcpuA t) := by
    intro t ht
    rw [k10 t ht]
    by_cases e : t = L.curW s
    · rw [if_pos e, e]; exact e8
    · rw [if_neg e]
      have al : Aligned (wa t 3672#u64) := field_aligned (hT t ht) (by simp) (by simp)
      show L.mem (L.wr x (wa (L.curW s) 3672#u64) vc) (wa t 3672#u64) = L.mem s (wa t 3672#u64)
      rw [L.mem_wr_ne (field_aligned (K := 3672#u64) (hT _ hct) (by simp) (by simp)) al
        (fun h => field_ne (hT _ hct) (hT t ht) (K1 := 3672#u64) (K2 := 3672#u64) (by simp) (by simp)
          (fun h' => absurd h'.symm e) (UScalar.eq_of_val_eq h))]
      exact xt t ht 3672#u64 (Or.inr (by simp))
  have vty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Uq s10 := by
    refine
      { obj := fun v hv => ?_
        bnd := fun t ht => ?_
        run := fun t ht => ?_
        usr := fun b hb => (I.vty.usr b hb).ksb kb
        buf := fun t ht _ => ?_
        ks := fun b hb o ho => by rw [kb]; exact I.vty.ks b hb o ho }
    · have o := I.vty.obj v hv
      unfold VcObj at o ⊢
      refine ⟨o.1, ?_, ?_⟩
      · rw [xw v hv vcpu.TCB (by simp [vcpu.TCB]) (by simp [vcpu.TCB]) (Or.inr (by simp [vcpu.TCB]))]
        exact o.2.1
      · by_cases hv' : v = vc
        · rw [hv', s7w vc hvc vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]), hrc]
          exact Or.inr hct
        · rw [xw v hv vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER]) (Or.inl hv')]
          exact o.2.2
    · rw [t3664 t ht]; exact I.vty.bnd t ht
    · rw [trv t ht]
      by_cases e : t = L.curW s
      · rw [if_pos e]; exact Or.inr hvc
      · rw [if_neg e]; exact I.vty.run t ht
    · intro p sz rt dv x1 x2 x3 x4 bi z h1 h2 h3 h4 h5 h6 h7 h8 i hi
      exact (runBuf_of I B (I.del.vc.bcov _ ht) (osk.capA (I.del.vc.bcov _ ht))
        p sz rt dv x1 x2 x3 x4 bi z h1 h2 h3 h4 h5 h6 h7 h8 i hi).1
  have I10 : DelIn st ar H Cs OS Vc Uq Pt K Ty s10 :=
    DelIn.ofCarryT I ⟨ApMap.keep osk, ⟨fun v => v.keepO osk, CapSrc.ofOSK osk⟩, A'.2.1.toDel⟩
      (XV.keep A'.2.2 osk) kb vty (IrqN.ofK I (a := s) (b := s10) rfl kb I.irq osk)
  have D10 : S1aChainD st ar H Cs OS Vc Uq Ub1 Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s10 := ⟨C10, I10⟩
  -- `vcpu.check` on the chain
  have ec10 : L.curW s10 = L.curW s := c10.curEq
  obtain ⟨hcsc, -, -, -, ecs10, esc10, hna10, -, -⟩ := c10
  have hcsc10 : L.mem s10 (scA (L.curW s10)) ≠ 0#u64 → L.cscW s10 = L.mem s10 (scA (L.curW s10)) := by
    rw [ec10, ecs10]
    rcases esc10 with e | e
    · rw [e]; exact hcsc
    · exact fun h => absurd e h
  rw [← ec10]
  refine WP.spec_bind (vcpu.check.swCKDA hA a3 D10 (SW.start A'.1.1 A'.1.2.1 hbA10) hcsc10 hna10) ?_
  rintro ⟨s11, a4⟩ h
  simp only [WP.uncurry'_pair] at h
  obtain ⟨Ub', hs, c, k, ok'⟩ := h
  exact (WP.spec_ok _).2 ⟨Ub', fun x hx => hs1 (hs hx), c, k.trans kb, osk.trans' ok'⟩

/-- **`vcpu::decode_run` maps a chain state with `DelIn` to one, the kernel base kept** (module docstring; the corollary of
`vcpu.decode_run.chainDA`). -/
theorem vcpu.decode_run.chainD (hA : P0.ArchTotal ar) {s : S} {vc : U64} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (DP : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) (len : U64) (call : Bool) (buf : U64) :
    vcpu.decode_run st ar s a vc len call buf ⦃ _ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ∧ L.ksb s' = L.ksb s ⦄ :=
  WP.spec_mono (vcpu.decode_run.chainDA hA D DP P hcap a len call buf) fun r h => by
    obtain ⟨x, s', a'⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨Ub', hs, c, k, -⟩ := h
    exact ⟨Ac, Ub', hs, c, k⟩

end Fl4ProofsA64.P1.W7.R.ST
