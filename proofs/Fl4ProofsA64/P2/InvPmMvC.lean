-- GENERATED from Fl4Proofs/P2/InvPmMvC.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 15): `mv` discharged — the PageMap slot with `PmObl6` (no `blk`, no `mv`)

* `stepOKV_ofOwnPm` (invj's `stepOKV_of_own`, InvDelPteMoveP, verbatim but renamed): with no VCPU, `StepOK` for
  `own` is `StepOK` for `ownV`;
* **`pm_mvG`**: gen 11's [W] `PmMoveW` at `PmPreG` under `RegionOKP K`, `UserOKP K` (invj's `invMovePP` route): the
  accepted run on `gd st (PmRSU s) (PWs …)` by `inv_acc_gen2` with the block from `pmAccG2` (`STATE` per value by
  `OwnMap.gds_write_state`, the slot's `CAP0` by `OwnMap.gds_write_cap0`, `CAP1` / PTE / user words as `PW`
  non-decision words) and `pmFinG`, then the program tree (`pm_isProgOn`, `inv_hp`), `OwnMap.run_gds_mguard` (the
  start memory's `AFFINITY` agreement is `IoQ`'s, inside `PmPreG` — no ∀-Pre premise) and `interp_mguard_mono`
  (`stepOKP_of_stepOKV ∘ stepOKV_ofOwnPm`, `K.vcpus = ∅` from `GateEp`);
* `PmObl6` = [W] `roA`, [P] `cs`, [P] `lk`; `pmPathsJ`, `StartPmJ`, `pm_hSFQJ`, **`serializable_fl4_localW11PRIPmJ`**.

Premises of `serializable_fl4_localW11PRIPmJ` beyond `serializable_fl4_localW11PR`'s (`B : PmObl6`): [W] `roA`,
[P] `cs`, [P] `lk`. (Not named `…Pm3`: [W] `roA` remains.)

No new named premise. New module; no existing statement changes.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): the decode is AArch64's (`dpm_congrAF`, `P2/InvPmCongrF.lean`;
`dpm_runA`, `install_page.guardA`; the decode-state facts `pm_s2A`, `pm_decWalkA`); rule 8: the block reads `IoRSR (ptU K)`;
the walk's words off the PTE set are read by `hRv` (x86_64: cut by `G`, `hGv`); the buffer words are the [J] premise
`hbuf : InvBufJ8` (x86_64: P3 `invBufJ8_of`); `move`'s check lifts by `stepOKV_of_stepOK hK.base` (x86_64
`stepOKV_ofOwnPm`, `K.vcpus = ∅`). A line `-- a64: not ported` marks a declaration left out; other deltas are marked `-- a64:`.
Gen 12 (Architect 05:53Z, in place): no `K.vcpus = ∅` (`GateEp` drops it, `PmPreG` carries the [J] `VcKsA` / `VcTabA`);
`pmAccG2C`'s `hRv` asks only `VsW` words in no VCPU (`pm_decWalkV`), `pmRSU_ioRSR` / `pm_isProgOn` take [J] `hK`
and the `VcKsA` of `PmPreG`.
-/
import Fl4ProofsA64.P2.InvPmMvB
import Fl4ProofsA64.P2.E2EVMono  -- a64: `interp_mguard_mono`
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.E2EV
open Fl4ProofsA64.P2.E2E (Once ReadOnce StartAt SP)
open Fl4Proofs.P2.Serial (Cfg Init ArmInv NoLoc RunAll)
open Fl4ProofsA64.P2.OwnMap (KLayout own region TcbSlot NullOrFrame fld)

noncomputable section

section mv
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported stepOKV_ofOwnPm

variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP}
variable {A : Type} {ar : machine.Arch A}

/-- **`move` at `PmPreG`** (gen 11's [W] `PmMoveW`, proved; module docstring). -/
theorem pm_mvG (hA : P0.ArchTotal ar) (hKP : RegionOKP K) (hUP : UserOKP K) {number : I64} {m : U64 → U64}
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K m s → InvBufJ8 st K.toKLayout s) :  -- a64: [J]
    PmMoveW st ar number p K Locks m (PmPreG st Cs Ω Sg Ac Locks p K m) := by
  intro s a s1 a1 hE h
  have hJ := hE.1.1
  have hq := hE.1.2.1
  have hG := hE.1.2.2
  have hks : VcKsA K.toKLayoutV := hE.2.2.2.2.1  -- a64 (gen 12): [J] `VcKsA`
  have Pb := hq.1.1.1
  have P := Pb.ptU hG
  have hK := hJ.regionOK
  have hU := hJ.userOK
  have hLA := hJ.ioLayA
  -- the plan's slot
  obtain ⟨fp, rt, asid0, va0, mp, hcs, hsl, -, hlkS, -⟩ := pm_core hq
  have hsl0 : Locks s p.slot := hlkS (fun e => hJ.slots0 (e ▸ hsl))
  have hO : OutsideObjs st K.heap.tcbs Cs s p.slot := by
    obtain ⟨x, hx, hxs⟩ := hq.2
    obtain ⟨Cw, hroot, hcl, hC⟩ := Pb.walk
    obtain ⟨q0, r0, m0, y0, hq0, hm0, hs0⟩ := lookup_slot_cn hroot hcl hx
    rw [← hxs, hs0]; exact (hC q0 r0 m0 y0 hq0 hm0).2.1
  have hnT : ¬ TcbSlot K.toKLayout p.slot := notTcbSlot_of hO
  have hnf := nof_of_frame_slot hcs
  -- the checked store's write facts
  have hW := mvWrS Pb hK hLA (c := L.cpu s) (lk := Locks s) (m := L.mem s)
  have hS0 : OwnMap.Safe0 (L.cpu s) (Locks s) (L.mem s) (L.curW s) := by
    refine ⟨?_, fun hq => absurd hq ?_⟩
    · rw [← OwnMap.affA_fld]; exact Pb.curAff
    · rw [← OwnMap.stA_fld]; exact nq_run Pb.run
  have hsw : ∀ v, v = sched.TS_RESTART ∨ v = sched.TS_RUNNING →
      SWr (gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (L.curW s) v :=
    fun v hv X => OwnMap.gds_write_state (Pb.hT _ Pb.cT) hS0 (fun hq => absurd hq (nq_run hv))
  have hc0 : ∀ x v, NullOrFrame v →
      (gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))).write x p.slot v
        = st.write x p.slot v :=
    fun x v hv => OwnMap.gds_write_cap0 hsl hnT hsl0 hnf hv
  have hW8 : WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))
      (core.num.U64.wrapping_add p.slot 8#u64) := by
    have q8 := Pb.lay.slot8 p.slot hsl
    have qf := Pb.lay.slotf p.slot hsl  -- a64: `VmLayA` splits x86_64 `slot8`
    have hv := Fl4ProofsA64.P1.slot_word_val qf (o := 8#u64) (by simp)
    have hr := Pb.lay.slotw p.slot hsl _ (slot_inW qf (o := 8#u64) (by simp))
    have hne : core.num.U64.wrapping_add p.slot 8#u64 ≠ p.slot := fun e => by
      have := congrArg UScalar.val e; rw [hv] at this; simp at this
    have ha : Aligned (core.num.U64.wrapping_add p.slot 8#u64) := by
      unfold Aligned; rw [hv]; simp; omega
    exact fun _ _ => Or.inl (Or.inl ⟨ha, OwnMap.nondec_slotw hK hr hne⟩)
  have hWu : ∀ b, UserW K.toKLayout b → WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)) b :=
    fun b hb _ _ => Or.inl (Or.inl ⟨hb.1, fun hd => (OwnMap.decW_ok hU hd).2 hb.2⟩)
  have hWe : ∀ b, b ∈ K.ptes → WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)) b :=
    fun b hb _ _ => Or.inl (Or.inl ⟨(hUP.kern b hb).1, pte_nondec hKP hb⟩)
  -- the block on the checked store
  have hblk : ∀ info nx s1' s2 a1' buf length cap, msg.msg_info st s (L.curW s) = ok info →
      InvChk st ar s a (L.curW s) p nx s1' s2 a1' →
      (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length)
        else ok info.length) = ok length →
      obj.Slot.cap st p.slot s2 = ok cap →
      ∀ y, syscall.decode_invocation st ar s2 a1' info.label length p.slot cap true true true false buf p.extra =
        ok y →
        syscall.decode_invocation (gd st (PmRSU st K Locks s)
            (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) ar s2 a1' info.label length p.slot cap
            true true true false buf p.extra = ok y ∧
        ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
          invRep (gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
            (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧ z.2.2 = core.result.Result.Ok () ∧
          FinOK (L := L) (gd st (PmRSU st K Locks s)
              (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
            (IoRSR st K.ptU Locks s) (WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
            ar s z.1 z.2.1 := by
    intro info nx s1' s2 a1' buf length cap emi C _ hcap y hy
    obtain ⟨hdec, hrep⟩ := pmAccG2 (R := PmRSU st K Locks s)
      (W := WAll (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
      (gS := gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s)))
      hA hE (fun _ h => pmRSU_ioRSR hKP hks hG h) (fun b hb => ⟨hb.1, Or.inl hb.2⟩) (fun b hb => ⟨hb.1, Or.inr hb⟩) hW hsw
      hc0 hW8 hWu hWe (hbuf s hE) emi C hcap hy
    refine ⟨hdec, fun z hz => ⟨hrep z hz, ?_⟩⟩
    haveI : GRd (gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (IoRSR st K.ptU Locks s) := gdr_sub (fun _ hy => pmRSU_ioRSR hKP hks hG hy)
    exact pmFinG hA hE hW (hsw _ (Or.inr rfl)) (hbuf s hE) emi C hcap hy hz
  have r0 : IoRSR st K.ptU Locks s p.slot := by
    have := P.lockSlotR (p := p.slot) hsl hsl0 (o := 0#u64) (by simp) (by simp)  -- a64: tagged
    rwa [wadd_zero (Pb.lay.slotf _ hsl)] at this
  have r8 := P.lockSlotR (p := p.slot) hsl hsl0 (o := 8#u64) (by simp) (by simp)  -- a64: tagged
  have hg : syscall.handle_invocation_local
      (gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) ar s a number p =
      ok (true, s1, a1) := by
    haveI : GRd (gd st (PmRSU st K Locks s) (OwnMap.PWs (L := L) K.toKLayout (L.cpu s) (Locks s) (L.mem s))) st
        (IoRSR st K.ptU Locks s) := gdr_sub (fun _ hy => pmRSU_ioRSR hKP hks hG hy)
    exact inv_acc_genR hA P hW (pm_seenR hJ hq P) ⟨r0, r8⟩ hblk h  -- a64: `IoRSR`
  have hp := pm_isProgOn (st := st) (Cs := Cs) (Ω := Ω) (Sg := Sg) (Ac := Ac) (Locks := Locks) (p := p) (K := K)
    (μ := m) hA hKP number
  rw [inv_hp hp (Narrow.gd _ _ _) (AltOf.pre hE.1) a] at hg
  rw [inv_hp hp (Narrow.mguard _ _) (AltOf.pre hE.1) a]
  exact interp_mguard_mono (fun x y hs => stepOKP_of_stepOKV (stepOKV_of_stepOK hKP.base hs)) _ s a _
    (OwnMap.run_gds_mguard hK hU hq.1.1.2 _ hg)

end mv

-- a64: not ported section slot / top (`PmObl6`, chain state)

end
end Fl4ProofsA64.P2.E2EP
