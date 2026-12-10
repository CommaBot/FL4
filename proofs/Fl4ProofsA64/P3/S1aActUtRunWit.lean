import Fl4ProofsA64.P3.S1aActUtRetypeClosed
import Fl4ProofsA64.P1.S1aActCloseK

/-!
P3 (aarch64, Wave 34 slot 3): **a run of `S1aRunG` that creates an Endpoint** (`utRetype_run`).

One step from the Retype witness `witSu` (the root task's `Untyped_Retype` of the RAM Untyped in root slot `53`, `Send` or `NBSend`):
`S1aRunG.first` over `S1aStepG.utRetype`. The conclusion has the run, the syscall's `ok` result, the heap before (no object at `UTb`) and after
(the new Endpoint at `UTb`), `nt = 2`, the decode's run that returned `Ok` with end state `q` (at some arch state `a1`), the quantities after the step as a record update of those before (`Pp` apart, which the chain at `witSu`
chooses), and the exit state of the new quantities (`S1aRunG.exit`). It is closed: no hypothesis is left on the state or the run.

Success path: the exit chain and `utRetype.entD`; the decode equation is stated, `OS1` is not described beyond `UtRetHook`.
Away from `UTb` the heap is unchanged (`ut_rtEnd_heap`). No second entry follows: no step here uses the new Endpoint.

Premises (those of `utRetype_closed`): [P] `Wit2.OpaqueWA`; [W] `OpaqueUtWA`; [W] `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock`.
No [S], no [V?]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

variable {r mt sl : U64} {uw : U64 → U64}

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "SU" => witSu r wNow mt sl uw
local notation "SLU" => (bwv (RRb + 32 * 53))

/-- The quantities of the chain at the Retype state (`ut_chainKU`; `Pp` is the one it chooses). -/
abbrev utG (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (Pp : Set U64) : S1aG BS :=
  { H := HK, Cs := bootCs 1, OS := w1OS KB IB 1, Vc := ∅, Uq := w1Ub, Pt := w1Pt ∪ {bwv KTb}, Pp := Pp,
    Tb := insert (bwv KTb) w1Tb, Hr := ∅, Te := ∅, U := w1U, Lv := Function.update w1Lv (bwv KTb) 1, bits := bits,
    Ty := utTyK r mt sl uw Re bits }

set_option maxHeartbeats 16000000 in
/-- **Closed** (success path): a run whose one step retypes an Untyped into an Endpoint (module docstring). -/
theorem utRetype_run (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc WitMsg.retype wNow mt sl uw).machineState) (number : Std.I64)
    (hn : number = fl4_abi.syscall.SysNBSend ∨ number = fl4_abi.syscall.SysSend) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : _) (s' : BS) (a' a1 a2 : WA),
      nt.val = 2 ∧ (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧ g'.H (bwv UTb) = some .ep ∧
      g'.H ≠ (utG r mt sl uw Re bits Pp).H ∧
      (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a2) ∧
      syscall.syscall bst AR1 SU a number false = ok (res, s', a') ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g' s' ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' := by
  obtain ⟨a1, hpre⟩ := ut_hpre O hsl hr a ha
  obtain ⟨Pp, D0⟩ := ut_chainKU (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits n
  have hC : CurRun bst SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.1
  have ni : bL.idleW SU ≠ bL.curW SU := (ut_entryState (r := r) (mt := mt) (sl := sl) (uw := uw) Re bits (fun _ => 1) n).2.2.2.2.1
  have nvm : bL.mem SU (stA (bL.curW SU)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, s2c_rt_running (c0 := WitMsg.retype) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)]
    simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hRV : RunVcpuInv bst (HK).tcbs SU := fun t ht h => absurd ((D0.I.vty.run t ht).resolve_right id) h
  have hal : ∀ b ∈ w1Ub, Aligned b := fun b hb => hb.1
  have absent : HK (bwv UTb) = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, h, -, -⟩ :=
      ut_rtEndU O OU U hsl hr (r := r) (mt := mt) (sl := sl) (fun _ => 0) (fun _ => 0) 0#u64 a1
    exact h
  have E : S1aEntryState bst AR1 HK (bootCs 1) (w1OS KB IB 1) ∅ w1Ub (w1Pt ∪ {bwv KTb}) Pp (insert (bwv KTb) w1Tb) ∅ ∅ {bwv KTb}
      w1U (Function.update w1Lv (bwv KTb) 1) Re bits (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utTyK r mt sl uw Re bits) witExtra SLU SU :=
    ⟨⟨_, _, D0⟩, ut_sysPlaceK, ut_decPreK.user, hC, ni, hRV⟩
  obtain ⟨blk, hnum⟩ : ∃ blk : Bool, (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨
      (number = fl4_abi.syscall.SysNBSend ∧ blk = false) :=
    hn.elim (fun h => ⟨false, Or.inr ⟨h, rfl⟩⟩) (fun h => ⟨true, Or.inl ⟨h, rfl⟩⟩)
  obtain ⟨H', OS1, q, aligned, nt, us, win, ep, two, hRet⟩ := ut_hRet O OU U hsl hr a1 blk
  have hspec := syscall.syscall.utRetype.entD Wit2.ar1_total (w1Ar_ktab Wit2.witArA) a hnum D0 ut_sysPlaceK
    ut_decPreK.user hC ni nvm hRV hpre hal hRet
  obtain ⟨⟨res, s', a'⟩, e, -⟩ := spec_exists_u (P := fun _ => True) (WP.spec_mono hspec fun _ _ => trivial)
  have run : S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
      (utG r mt sl uw Re bits Pp) SU
      { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } s' :=
    S1aRunG.first ut_sysPlaceK
      (S1aStepG.utRetype (g := utG r mt sl uw Re bits Pp) (w1Ar_ktab Wit2.witArA) hnum nvm hpre hRet e)
  have ne : H' ≠ HK := fun h => by
    rw [h, absent] at ep
    cases ep
  -- the heap away from the new Endpoint, read off the creation record that the hook gives at the prefix's result
  obtain ⟨a2, hrun, frame⟩ : ∃ a2 : WA,
      untyped.decode bst AR1 SU a1 1#u64 6#u64 SLU (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra =
        ok (.Ok (), q, a2) ∧ ∀ x, x ≠ bwv UTb → H' x = HK x := by
    obtain ⟨r1, p, sb, fi, info, buf, length, _, _, a2', _, _, _, _, _, slotEq, -, hcap, hinfo, hbuf, -, hlen, -, -, -,
      hdec, E', two'⟩ := hRet (s2 := SU) (a2 := a1) (cptr := 53#u64) ⟨rfl, rfl⟩ rfl
    have source : obj.Slot.cap bst SLU SU = ok (.Untyped (bwv UTb) 20#u64 0#u64 false) :=
      (capA_eq _ _).trans (congrArg ok wit_capU)
    have einfo : msg.msg_info bst SU (bL.curW SU) = ok witInfoU := by rw [curW2]; exact wit_msgInfoU
    have ebuf : msg.lookup_ipc_buffer bst SU false (bL.curW SU) = ok (bwv IPb) := by
      rw [curW2]; exact wit_ipcBuffer (c0 := WitMsg.retype)
    obtain rfl : info = witInfoU := ok_inj_ff (hinfo.symm.trans einfo)
    obtain rfl : buf = bwv IPb := ok_inj_ff (hbuf.symm.trans ebuf)
    have elen : (if witInfoU.length > msg.N_MSG_REGISTERS then
        if bwv IPb = 0#u64 then ok msg.N_MSG_REGISTERS else ok witInfoU.length
        else ok witInfoU.length) = ok 6#u64 := by
      have nz : bwv IPb ≠ 0#u64 := fun h => by
        have := congrArg UScalar.val h
        rw [bwv_val (n := IPb) (by norm_num)] at this
        revert this
        norm_num
      have long : witInfoU.length > msg.N_MSG_REGISTERS := by
        show (6#u64 : U64) > msg.N_MSG_REGISTERS
        simp [msg.N_MSG_REGISTERS]
      rw [ite_eq_left long, ite_eq_right nz]
      rfl
    obtain rfl : length = 6#u64 := ok_inj_ff (hlen.symm.trans elen)
    rw [slotEq] at hcap hdec E'
    obtain ⟨rfl, rfl, rfl, -⟩ := capability.Cap.Untyped.inj (ok_inj_ff (hcap.symm.trans source))
    rw [syscall.decode_invocation.untyped_eq] at hdec
    exact ⟨a2', hdec, ut_rtEnd_heap O OU U hsl hr a1 hdec E' two'⟩
  exact ⟨Pp, H', OS1, q, aligned, nt, us, win, _, res, s', a', a1, a2, two, absent, ep, ne, frame, rfl, hrun, e, run,
    S1aRunG.exit Wit2.ar1_total E run⟩

end

end Fl4ProofsA64.P3.Wit
