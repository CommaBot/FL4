/-
P1 (aarch64, A64-P1 Wave-20 slot 1, part 2): **`SnDecC` at the root-current state `S2` for the CNode Copy message** (prefix `s2dec_`).

`S2 = witS r now mt sl uw` (`P3/A64WitStA`): `w1` with the root TCB current and `WitMsg.copy` in its registers, so `x0` = 2 (the root CNode cap's CPtr). At `S2`:
* **`s2_snDecC`**: `SnDecC bst (w1H …) (bootCs 1) (w1OS …) w1U (w1H …).scs S2 2#u64`. The five lookups of `SnDecC` are inverted with P3's
  `wit_lookupSlot` / `sl2_cap` / `wit_msgInfo` / `wit_ipcBuffer` / `wit_extraCaps` (`A64WitReadA`, `A64WitCopyA`): the slot is root CNode slot 2 (`SL2`), the cap the
  root CNode cap `RC`, the message `CNodeCopy` with one extra cap (`witExtra`, slot 2). Then `SnArmC` (the CNode arm), `DecPre` (`s2_decPre`), `SysPlace`
  (`s2_sysPlace`) and `hNI` (`w20_hNI`, `S1aEntryW20S2Ni`).
* **`s2_decPre`**, **`s2_sysPlace`** (`w1_sysPlace` with `ty` moved to `S2` by `s2_slotTy`), **`s2_slotTy`**.
* `DecPre.bxi` is `s2_bxi` (W19); `rv` / `user` come from `w1`'s facts (`m1_run`, `w1_userOK`) over the nine changed words.

`SnDecC` is stated for `cptr = 2#u64`, the value of `x0` (the `CAP` register) at `S2`: the integration reads it from the register.

Named premises: [W] `WitUw uw` (the IPC-buffer words 122 and 5 of the message, `P3/A64WitCopyA`; `witUw_ex` inhabits it). `now` is arbitrary. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryW20S2Ni
import Fl4ProofsA64.P1.S1aEntryW19S2Fp
import Fl4ProofsA64.P1.S1aEntryWitSlotTyA
import Fl4ProofsA64.P1.S1aCnVC
import Fl4ProofsA64.P3.A64WitCopyA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r now mt sl uw
local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "H1" => w1H KB IB 1
local notation "RT" => (bwv RTb)
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64
local notation "SL2" => (bwv (RRb + 64))
variable {c0 : WitMsg}

local notation "S2c" => witSc c0 r now mt sl uw

/-- **The root CNode cap is typed** (no endpoint / notification / reply / thread / SC). -/
theorem capOK_rc {s : BS} : CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s RC :=
  by
  unfold CapOK CapTyped
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> contradiction

/-- A cap-slot word is not one of the nine (any message `c0`; Rule R sibling of `s2_capW_keep`). -/
theorem s2c_capW_keep {b : U64} (h : W7.CapW (H1).tcbs (H1).omega (H1).frame b) : bL.mem S2c b = bL.mem S1 b := by
  rcases h with ⟨t, ht, K, hK, rfl⟩ | ⟨hΩ, -⟩
  · exact fld_keep ht (by omega) (fun _ => Or.inl (by omega))
  · exact mem2 (s2_omega_keep hΩ)

/-- A cap-slot word is not one of the nine. -/
theorem s2_capW_keep {b : U64} (h : W7.CapW (H1).tcbs (H1).omega (H1).frame b) : bL.mem S2 b = bL.mem S1 b :=
  s2c_capW_keep (c0 := WitMsg.copy) h

/-- **`SlotTy` at `S2c`** (any message `c0`; Rule R sibling of `s2_slotTy`). -/
theorem s2c_slotTy : SlotTy bst (H1).tcbs (H1).omega (H1).frame (H1) (H1).replies (H1).ntfns (w1OS KB IB 1) S2c := by
  have hO := w1_osOK (kb := KB) (ib := IB) (nc := 1) lay1
  intro y hy
  have h := w1_slotTy (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 y hy
  exact h.of_eq (s2c_capW_keep (hO.cw0 hy)) (s2c_capW_keep (hO.cw hy (k := 8#u64) (by simp) (by simp)))
    (s2c_capW_keep (hO.cw hy (k := 16#u64) (by simp) (by simp))) (s2c_capW_keep (hO.cw hy (k := 24#u64) (by simp) (by simp)))

/-- **`SlotTy` at `S2`**: the nine words are not slot words. -/
theorem s2_slotTy : SlotTy bst (H1).tcbs (H1).omega (H1).frame (H1) (H1).replies (H1).ntfns (w1OS KB IB 1) S2 :=
  s2c_slotTy (c0 := WitMsg.copy)

theorem sl2_mem : SL2 ∈ w1OS KB IB 1 := Or.inr ⟨2, by norm_num, sl2v⟩

/-- **`SysPlace` at `S2c`** for any extra-cap array in the `OS` set and any invoked `OS` cap slot (Rule R sibling of `s2_sysPlace`). -/
theorem s2c_sysPlace {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ w1OS KB IB 1) (hs : slot ∈ w1OS KB IB 1)
    (hsw : CapSlotW (H1).tcbs (H1).omega (H1).frame slot) :
    SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) S2c extra slot := by
  have B := w1_sysPlace (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 canon1.1 canon1.2.1 canon1.2.2 hext hs hsw
  exact { heap := B.heap, os := B.os, win := B.win, ty := s2c_slotTy, core0 := B.core0, ext := B.ext, src := B.src,
          slotw := B.slotw, wu := B.wu }

/-- **`SysPlace` at `S2`** for the Copy message's extra cap array and invoked slot. -/
theorem s2_sysPlace :
    SysPlace bst (H1) (bootCs 1) (H1).frame (H1).replies (H1).ntfns (w1OS KB IB 1) S2 witExtra SL2 := by
  have hext : ∀ x ∈ witExtra.val, x ≠ 0#u64 → x ∈ w1OS KB IB 1 := by
    intro x hx hne
    change x ∈ ([SL2, 0#u64, 0#u64] : List U64) at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · rw [h]; exact sl2_mem
    · exact absurd h hne
    · exact absurd h hne
  exact s2c_sysPlace (c0 := WitMsg.copy) hext sl2_mem (rr_capSlotW lay1 (i := 2) (by norm_num) sl2v)

/-- A root CNode slot word is not a current-core node word. -/
theorem rc_notNode {x : U64} (hx : RRb ≤ x.val ∧ x.val < RRb + 688256) : ¬ NodeW bst S2 x := by
  rintro ⟨o, ho, -, -, e⟩
  rw [cpu2, nodeAt21] at e
  have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := o) (by simp) ho
  rw [← e] at v
  simp at v
  omega

/-- **The extra cap's `CapOK`, also after writes of the current core's node words.** -/
theorem s2_extra : ∀ s', WritesIn bst S2 s' (NodeW bst S2) → ∀ x ∈ witExtra.val, x ≠ 0#u64 →
    obj.Slot.cap bst x s' ⦃ c => CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s' c ⦄ := by
  intro s' hw x hx hne
  change x ∈ ([SL2, 0#u64, 0#u64] : List U64) at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · subst h
    rw [capA_eq]
    refine (WP.spec_ok _).2 ?_
    have h8 : (wa SL2 8#u64).val = RRb + 64 + 8 := by rw [wa_valm, bwv_val (by omega)]; simp
    have v : (bwv (RRb + 64)).val = RRb + 64 := bwv_val (by omega)
    have e0 : bL.mem s' SL2 = bL.mem S2 SL2 :=
      hw.2.2 _ (by unfold Aligned; omega) (rc_notNode ⟨by omega, by omega⟩)
    have e8 : bL.mem s' (wa SL2 8#u64) = bL.mem S2 (wa SL2 8#u64) :=
      hw.2.2 _ (by unfold Aligned; omega) (rc_notNode ⟨by omega, by omega⟩)
    have c : capA bst s' SL2 = RC := by
      rw [← sl2_cap (c0 := WitMsg.copy) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw)]
      unfold capA
      rw [e0, e8]
    rw [c]
    exact capOK_rc
  · exact absurd h hne
  · exact absurd h hne

theorem s2_cur : bL.curW S2 = RT := curW2

/-- **`DecPre` at `S2c`** for any invoked cap and extra-cap array whose `CapOK` facts hold (Rule R sibling of `s2_decPre`; any message `c0`). -/
theorem s2c_decPre {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hcap : CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) S2c cap)
    (hextra : ∀ s', WritesIn bst S2c s' (NodeW bst S2c) → ∀ x ∈ extra.val, x ≠ 0#u64 →
      obj.Slot.cap bst x s' ⦃ c => CapOK bst (H1).tcbs (H1).replies (H1).scs (H1).ntfns (H1) s' c ⦄) :
    DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
    (H1).scBits w1U (H1).scs S2c cap extra := by
  have rtsc : bL.mem S2c (scA RT) = bwv SCb := (scA2 rtMem1).trans rt_scA1
  have rtst : bL.mem S2c (stA RT) = 1#u64 := (stA2 rtMem1).trans rt_stA1
  exact
    { bxi := s2_bxi
      csc := by rw [cscW2]; exact w1_rsc
      cap := hcap
      extra := hextra
      run := by
        rw [curW2, rtst]
        exact Or.inl (by simp [sched.TS_RUNNING])
      act := actW2
      hcsc := by
        rw [curW2, rtsc, cscW2]
        intro _; rfl
      cb := by
        rw [curW2]
        refine { mem := rtMem1, nb := ?_, nrp := ?_, nq := ?_, nr := ?_, na := ?_, ni := ?_, ac := ?_ }
        · rw [rtst]; simp [Blocked, sched.TS_BLOCKED_ON_SEND, sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN]
        · rw [rtst]; simp [sched.TS_BLOCKED_ON_REPLY]
        · rw [inqA2 rtMem1, m1_inq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 rtMem1]; simp
        · rw [inqA2 rtMem1, m1_inq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 rtMem1]; simp
        · rw [actW2]; intro e
          have := congrArg UScalar.val e
          rw [vRT] at this
          simp at this
        · rw [idleW2]; intro e
          have := congrArg UScalar.val e
          rw [w1_idleV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1, vRT, ibv] at this
          omega
        · intro _; rw [rtsc]; exact w1_rsc
      user := (Fl4ProofsA64.P2.BootEpB.w1_userOK (kb := KB) (ib := IB) (nc := 1) (r := r) (now := now) (mt := mt)
        (sl := sl) (uw := uw) lay1).ksb rfl
      rv := fun t ht h => by
        have e : bL.mem S2c (runVcpuA t) = bL.mem S1 (runVcpuA t) := fld_hi ht (K := 3672#u64) (by simp) (by simp)
        rw [e, m1_run (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1 ht] at h
        exact absurd rfl h
      nvm := by
        rw [curW2, rtst]; simp [sched.TS_RUNNING_VM] }

/-- **`DecPre` at `S2` (Copy)** for the root CNode cap and the extra cap array `witExtra`. -/
theorem s2_decPre : DecPre bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
    (H1).scBits w1U (H1).scs S2 RC witExtra :=
  s2c_decPre (c0 := WitMsg.copy) capOK_rc s2_extra

/-- **`SnDecC` at the root-current state `S2` for the CNode Copy message** (module docstring). -/
theorem s2_snDecC (U : WitUw uw) :
    SnDecC bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (H1).scs S2 2#u64 := by
  intro r1 cap buf info e hl hc hm hb he
  rw [curW2] at hl hm hb he
  rw [wit_lookupSlot (cptr := 2#u64) (by simp) (slot := SL2) (by rw [sl2v]; simp)] at hl
  have e1 := ok_inj_ff hl
  injection e1 with e1
  subst e1
  change obj.Slot.cap bst SL2 S2 = ok cap at hc
  rw [capA_eq, sl2_cap] at hc
  have e2 := ok_inj_ff hc
  subst e2
  have eI := ok_inj_ff (hm.symm.trans wit_msgInfo)
  have eB := ok_inj_ff (hb.symm.trans wit_ipcBuffer)
  subst eI eB
  have eE := ok_inj_ff (he.symm.trans (wit_extraCaps U))
  injection eE with eE
  subst eE
  refine ⟨Or.inr ⟨_, _, _, _, rfl, Or.inl (by simp [fl4_abi.label.CNodeCopy])⟩, s2_decPre, s2_sysPlace, ?_⟩
  intro p r' g b _ i d
  exact w20_hNI S2 rfl (fun x k hk hx => capS2_rs hk hx) i d

end

end Fl4ProofsA64.P3.Wit
