/-
P1 (aarch64, A64-P1 Wave-19 slot 4, root-current witness, part 1): **the footprint of the nine words, and the chain step it gives** (prefix `s2fp_`).

A64-P3's `witS` / `S2` (`P3/A64WitStA`) is `w1` with nine words changed: core 0's `CUR_THREAD`, `SCHED_ACTION`, `CUR_SC` and the root TCB's
registers (offsets 256–551). This file proves, at P1's own heap `w1H` (not P3's `KtH`, so no `JStage3EntryA` record is needed), what a step that
writes only such words keeps:
* **`ArmTPost.ofDFB`** (generic, any state pair): a `DFB … ∅ (False)` step (`DfW` words only) from a chain state with `DelIn`, ending in a `BlkOK` /
  `SysL` / `SymL` state, posts `ArmTPost` (`ArmQIAt.ofDFBs`, `ArmVsK.ofDFBs`, `VKeep.ofDfW`, `ArmVPost.ofK`), hence keeps `S1aChainD`
  (`S1aChainD.ofArmT`). This is the "finite node / register words keep the chain" lemma; a later witness state re-uses it with its own `DFB`.
* **`s2_sqi` / `s2_blk` / `s2_sys`**: `SchedQueuesInv`, `BlkOK` and `SysL ∧ SymL` at `S2` over `w1H` (A64-P3's `sqi2` / `bxi2` / `sys2` re-run at
  `w1H` from `w1_bxi` / `w1_sysL` / `w1_symL`, with the `J` facts replaced by P1's `w1` facts).
* **`s2_dfb`**: `DFB bst (w1H …) (bootCs 1) (curW S1) ∅ (False) S1 S2`.

Named premises: none beyond `P0.ArchTotal` / `ArchPlat` of the generic users. New file only.
-/
import Fl4ProofsA64.P3.A64WitJA
import Fl4ProofsA64.P1.S1aCTcbSusV
import Fl4ProofsA64.P1.S1aCTcbRsV
import Fl4ProofsA64.P1.S1aCSched
import Fl4ProofsA64.P1.MdbRegRQ
import Fl4ProofsA64.P1.S1aEntryWit

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section generic
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A `DfW`-only step to a `BlkOK` / `SysL` state posts `ArmTPost`** (module docstring). -/
theorem ArmTPost.ofDFB {s s' : S} {c : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (d : DFB st H Cs c ∅ (fun _ => False) s s') (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    ArmTPost st H Cs OS Vc Uq ia ie Ac s s' := by
  have hB : ∀ b, (fun _ : U64 => False) b → FrBw H OS b ∧ FrCw st OS s b := fun _ h => h.elim
  have q := ArmQIAt.ofDFBs (Vc := Vc) P D.ch.sys D.ch.blk D.I.del.vr D.ch.hks d hB hS hb
  have avk := ArmVsK.ofDFBs (Vc := Vc) P D.ch.sys D.ch.blk D.I.del.vr D.ch.hks d hB
  have vk : VKeep st H.tcbs Vc s s' :=
    VKeep.ofDfW D.ch.blk D.I.del.os D.I.del.vc D.I.del.sca D.I.vty D.ch.sys.ly.kslo
      (d.w.mono fun _ h => h.resolve_right id)
  exact ArmTPost.ofV (ArmVPost.ofK D.I ⟨q.1, q.2.1, q.2.2, avk⟩ hb vk)

/-- **A `DfW`-only step keeps the chain with `DelIn`** (module docstring). -/
theorem S1aChainD.ofDFB {s s' : S} {c : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (d : DFB st H Cs c ∅ (fun _ => False) s s') (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' :=
  S1aChainD.ofArmT D (ArmTPost.ofDFB D P d hS hb)

end generic

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r now mt sl uw
local notation "S2" => witSc c0 r now mt sl uw
local notation "H1" => w1H KB IB 1

/-- `SchedQueuesInv` at `S2` over `w1H` (A64-P3's `sqi2` without the `J` record). -/
theorem s2_sqi {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv bst (H1).tcbs (bootCs 1) (H1).omega (H1) S1 Q R) :
    SchedQueuesInv bst (H1).tcbs (bootCs 1) (H1).omega (H1) S2 Q R := by
  have hTP := h.tcbs
  have act0 : bL.actionW S2 = 0#u64 := actW2
  have tf : ∀ {t K : U64}, t ∈ (H1).tcbs → 552 ≤ K.val → K.val < 4096 →
      bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fun ht h hK => fld_hi ht hK h
  refine inv_of_agree h (by rfl) (by rfl) (fun y hy => ⟨?_, ?_⟩) (fun c hc o ho _ h3 => ?_)
    (fun y hy => inqA2 hy) (fun y hy => affA2 hy) (fun y hy => Or.inl (prioA2 hy)) (Or.inl act0)
    (fun y hy => ⟨stA2 hy, by rw [blockA_eq]; exact tf hy (by simp) (by simp)⟩)
    (fun m => absurd act0 (fun e => (hTP _ m).ne0 (by rw [e]; rfl))) ?_ ?_ ?_
  · rw [nextA_eq']
    exact tf hy (by simp [nextOff]) (by simp [nextOff])
  · rw [prevA_eq']
    exact tf hy (by simp [prevOff]) (by simp [prevOff])
  · have hc' : c.val < 128 := by
      have : c.val < 1 := hc
      omega
    exact node_keep hc' ho fun _ => by omega
  · obtain ⟨E, EQ, w1, w2, w5, w3, w4, w6⟩ := h.eps
    have noE : ∀ e ∈ E, False := fun e he => by
      rcases (w6.2.2.1 e).1 he with k | k
      · exact (w1H_kinds k).1 rfl
      · exact (w1H_kinds k).2.1 rfl
    have hsb : ∀ y ∈ (H1).tcbs, bL.mem S2 (stA y) = bL.mem S1 (stA y) ∧ bL.mem S2 (blockA y) = bL.mem S1 (blockA y) :=
      fun y hy => ⟨stA2 hy, by rw [blockA_eq]; exact tf hy (by simp) (by simp)⟩
    refine ⟨E, EQ, fun e he => (noE e he).elim, w2, w5, fun e he => (noE e he).elim, fun y hy hyX hb => ?_,
      w6.agree (fun y hy => Or.inl hy) (fun y hy _ _ => hsb y hy) (fun _ _ _ hy => hy)
        (fun e he => (noE e he).elim) (fun e he => (noE e he).elim) (fun e he => (noE e he).elim)⟩
    rw [(hsb y hy).1] at hb
    rw [(hsb y hy).2]; exact w4 y hy hyX hb
  · rw [show bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.CUR_THREAD) = bwv RTb from curW2]
    exact rtMem1
  · rw [show bL.mem S2 (bL.nodeAt S2 (bL.cpu S2) layout.node.IDLE_THREAD) = bL.idleW S1 from idleW2]
    exact h.idleT

/-- A word of `Ω` is not one of the nine. -/
theorem s2_omega_keep {b : U64} (hb : b ∈ (H1).omega) : ¬ WitW b := by
  obtain ⟨⟨Q, R, q⟩, -⟩ := w1_bxi (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64) lay1
  have o := q.omega b hb
  intro w
  have c0 : (0#u64 : U64) ∈ bootCs 1 := q.cur
  have t := o.2.1 (bwv RTb) rtMem1
  have nd := o.2.2 0#u64 c0
  have e : bL.nodeBase (w1S KB IB 1 0#u64 0#u64 0#u64 0#u64 (fun _ => 0#u64)) 0#u64 = KBn + 223488 := by
    simp [LawfulStore.nodeBase, ksb1, kbv]
  rw [e] at nd
  rw [vRT] at t
  unfold WitW at w
  omega

theorem s2_tfld {t K : U64} (ht : t ∈ (H1).tcbs) (h : 552 ≤ K.val) (hK : K.val < 4096) :
    bL.mem S2 (wa t K) = bL.mem S1 (wa t K) := fld_hi ht hK h

theorem s2_bxi : BXI bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies (H1).scs (H1).ntfns
    (H1).scBits (H1).scs S2 := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hSg, hS⟩ : BXI bst (H1).tcbs (bootCs 1) (H1).omega (H1) (H1).frame (H1).replies
      (H1).scs (H1).ntfns (H1).scBits (H1).scs S1 := w1_bxi (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1
  have hTP := q.tcbs
  have rtT : bwv RTb ∈ (H1).tcbs := rtMem1
  have scT : bwv SCb ∈ (H1).scs := w1_rsc
  have scMem : ∀ t ∈ (H1).tcbs, bL.mem S1 (scA t) ≠ 0#u64 → bL.mem S1 (scA t) ∈ (H1).scs := fun t ht _ => sc1_mem lay1 ht
  have act0 : bL.actionW S2 = 0#u64 := actW2
  have rtsc : bL.mem S2 (scA (bwv RTb)) = bwv SCb := (scA2 rtMem1).trans rt_scA1
  have sc0 : (bwv SCb) ≠ 0#u64 := fun e => by
    have := congrArg UScalar.val e
    rw [vSC] at this
    simp at this
  have idT : bL.idleW S1 ∈ (H1).tcbs := q.idleT
  have B : BoundInv bst (H1).tcbs (H1).scs S2 := by
    refine
      { q := fun t ht h => ?_, r := fun t ht h => ?_, act := fun m => ?_, idle := ?_, resume := fun _ => ?_, idleNB := ?_,
        sact := fun t ht _ h0 => ?_ }
    · rw [inqA2 (ht)] at h; rw [scA2 (ht)]; exact hB.q t ht h
    · rw [inqA2 (ht)] at h; rw [scA2 (ht)]; exact hB.r t ht h
    · rw [act0] at m; exact absurd rfl (fun e : (0#u64 : U64) = 0#u64 => (hTP _ m).ne0 (by rfl))
    · rw [idleW2, scA2 (idT)]; exact hB.idle
    · rw [curW2, rtsc]; exact sc0
    · rw [idleW2, stA2 (idT)]; exact hB.idleNB
    · rw [scA2 (ht)] at h0 ⊢; exact scMem t ht h0
  have X : XInv bst (H1).tcbs (bootCs 1) (H1).omega (H1).frame (H1).replies (H1).scs (H1).ntfns
      (H1).scBits S2 := by
    refine hX.writes hTP writes12 (fun b w hp => ?_) (by rw [cscW2]; exact scT)
      (hX.tn (TmFr.of_writes hTP q.nodes hX.1 writes12 (fun b w tm => ?_))) idleW2
    · have om : b ∈ (H1).frame → False := fun h => s2_omega_keep (hSg.sub _ h) w
      rcases hp with ⟨r', hr, e⟩ | ⟨c, hc, e⟩ | ⟨t, ht, e⟩ | ⟨k, hk, rfl⟩
      · rcases e with rfl | rfl | rfl
        · exact om (hX.1.tcbW hr)
        · exact om (hX.1.prevW hr)
        · exact om (hX.1.nextW hr)
      · rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · exact om (hX.1.fixW c hc).1
        · exact om (hX.1.fixW c hc).2
        · exact om (hX.1.repW c hc)
        · exact om (hX.1.snW c hc)
        · exact om (hX.1.syW c hc)
        · exact om (hX.1.mxW c hc)
      · have ht' := ht
        have key : ∀ K : U64, 552 ≤ K.val → K.val < 4096 → b = wa t K → False := fun K h1 h2 e => by
          rw [e, WitW, fldV ht' h2] at w
          rcases tcbLoc ht' with l | l <;> omega
        rcases e with rfl | rfl | rfl | rfl | rfl | rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) (stA_eq t)
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
        · exact key _ (by simp) (by simp) rfl
      · exact om (hX.1.ntW k hk)
    · rcases tm with ⟨t, ht, K, h1, h2, -, e⟩ | ⟨c, hc, o, ho, e⟩ | ⟨k, hk, -⟩
      · have ht' := ht
        rw [e, WitW, fldV ht' (by omega)] at w
        rcases tcbLoc ht' with l | l <;> omega
      · have hc' : c.val < 128 := by
          have : c.val < 1 := hc
          omega
        have o' : o.val < 4288 := by omega
        have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := c) (o := o) (by omega) o'
        rw [e, WitW, v] at w
        omega
      · exact (w1H_kinds hk).2.1 rfl
  have SC : SCsOK bst (H1).tcbs (H1).omega (H1).frame (H1).scs (H1).scBits (H1).scs S2 := by
    have sg : ∀ b ∈ (H1).frame, bL.mem S2 b = bL.mem S1 b := fun b h => mem2 (s2_omega_keep (hSg.sub _ h))
    have hfix : ∀ c ∈ (H1).scs, bL.mem S2 (maxA c) = bL.mem S1 (maxA c) ∧ bL.mem S2 (headA c) = bL.mem S1 (headA c) ∧
        bL.mem S2 (tailA c) = bL.mem S1 (tailA c) := fun c hc => by
      have hc' : c ∈ (H1).scs := hc
      exact ⟨scW_keep hc' (by simp [layout.sc.REFILL_MAX]), scW_keep hc' (by simp [layout.sc.REFILL_HEAD]),
        scW_keep hc' (by simp [layout.sc.REFILL_TAIL])⟩
    have wf : ∀ c ∈ (H1).scs, RefillsWF bst S1 c ((H1).scBits c) → RefillsWF bst S2 c ((H1).scBits c) :=
      fun c hc hW => by
        obtain ⟨f3, f4, f5⟩ := hfix c hc
        exact hW.of_hdr f3 (by rw [show bL.rhead S2 c = bL.mem S2 (headA c) from rfl, f4]; exact hW.head_lt)
          (by rw [show bL.rtail S2 c = bL.mem S2 (tailA c) from rfl, f5]; exact hW.tail_lt)
    refine
      { sub := hS.sub, ks := hS.ks, ksΩ := hS.ksΩ, disj := fun y hy h0 hne b hb => ?_,
        all := fun c hc => (hS.all c hc).of_wf (hfix c hc).1 (wf c hc),
        act := fun c hc => by rw [show bL.rmax S2 c = bL.rmax S1 c from (hfix c hc).1]; exact hS.act c hc,
        spor := fun c hc h0 => hS.spor c hc (by
          have hc' : c ∈ (H1).scs := hc
          have e : bL.mem S2 (sporA c) = bL.mem S1 (sporA c) := scW_keep hc' (by simp [layout.sc.SPORADIC])
          rw [← e]; exact h0), spSg := hS.spSg,
        rep := fun c hc h0 => hS.rep c hc (by
          have hc' : c ∈ (H1).scs := hc
          have e : bL.mem S2 (scReplyA c) = bL.mem S1 (scReplyA c) := scW_keep hc' (by simp [layout.sc.REPLY])
          rwa [e] at h0), repSg := hS.repSg, scKs := hS.scKs }
    rw [scA2 (hy)] at h0 hne hb
    rw [cscW2] at hne ⊢
    have m := scMem y hy h0
    have z : (H1).scBits (bwv SCb) = 7 := by
      rcases scLoc w1_rsc with h | h
      · rw [vSC] at h; omega
      · exact h.2
    rcases scLoc m with h | h
    · have zy : (H1).scBits (bL.mem S1 (scA y)) = 8 := h.2.2
      unfold InSC at hb
      unfold Outside
      rw [zy] at hb
      rw [z, vSC]
      omega
    · exact absurd h.1 hne
  exact ⟨⟨Q, R, s2_sqi q⟩, B, X, ⟨hSg.sub, hSg.ks, hSg.ksΩ⟩, SC⟩

/-- The nine words are a `DFB … ∅ (False)` step of the idle thread, with `LvF` for no liveness change. -/
theorem s2_dfb_lv : DFB bst (H1) (bootCs 1) (bL.curW S1) ∅ (fun _ => False) S1 S2 ∧
    LvF bst (H1).tcbs (bootCs 1) (H1).replies (H1).scs (H1).ntfns LvX.none S1 S2 := by
  have bx := w1_bxi (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1
  obtain ⟨⟨Q, R, q⟩, -⟩ := bx
  have cs128 : ∀ c ∈ bootCs 1, c.val < 128 := fun c hc => by
    have : c.val < 1 := hc
    omega
  have l : LvF bst (H1).tcbs (bootCs 1) (H1).replies (H1).scs (H1).ntfns LvX.none S1 S2 := by
    refine
      { ksb := rfl, cpu := rfl, idle := idleW2, hd := fun c hc => ?_, t := fun y hy K hK _ => ?_,
        c := fun c hc o ho _ => ?_, n := fun k hk => ?_, r := fun p hp => ?_ }
    · rw [nodeAt21]
      exact node_keep (cs128 c hc) (by simp [layout.node.DEBUG_TCBS])
        fun _ => by simp [layout.node.DEBUG_TCBS]
    · refine s2_tfld hy ?_ hK.lt.1
      unfold LvO at hK; omega
    · have hc' : c ∈ (H1).scs := hc
      exact scW_keep hc' (by unfold LvSO at ho; omega)
    · exact ((w1H_kinds hk).2.1 rfl).elim
    · exact ((w1H_kinds hp).2.2 rfl).elim
  have w' : WritesIn bst S1 S2 (fun b => DfW bst (H1).tcbs (bootCs 1) (H1).frame (H1).scBits ∅ S1 b ∨ False) := by
    refine writes12.mono fun b w => Or.inl (Or.inl ?_)
    have node : ∀ o : U64, o.val < 4288 → o.val ≠ 88 → b.val = (bL.nodeAt S1 0#u64 o).val →
        K8.KW bst (H1).tcbs (bootCs 1) (H1).frame ∅ (H1).scBits ∅ S1 b := fun o h1 h2 e =>
      Or.inr (Or.inl ⟨0#u64, q.cur, o, h1, h2, UScalar.eq_of_val_eq e⟩)
    have v : ∀ o : U64, o.val < 4288 → (bL.nodeAt S1 0#u64 o).val = KBn + 223488 + o.val := fun o ho => by
      rw [nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (by simp) ho]; simp
    rcases w with w | w | w | ⟨w1, w2⟩
    · exact node 0#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · exact node 16#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · exact node 24#u64 (by simp) (by simp) (by rw [v _ (by simp), w]; simp)
    · have hk : (bwv (b.val - RTb)).val = b.val - RTb := bwv_val (by omega)
      refine Or.inl ⟨bwv RTb, rtMem1, bwv (b.val - RTb), by omega, by omega, by omega,
        ⟨by omega, by omega, by omega, by omega⟩, UScalar.eq_of_val_eq ?_⟩
      rw [fldV rtMem1 (by omega), vRT, hk]
      omega
  have d : DFB bst (H1) (bootCs 1) (bL.curW S1) ∅ (fun _ => False) S1 S2 :=
    ⟨w', l.mono ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩⟩
  exact ⟨d, l⟩

/-- `SysL` and `SymL` at `S2` over `w1H`. -/
theorem s2_sys : SysL bst (H1) (bootCs 1) (w1OS KB IB 1) (IB : U64).val ((IB : U64).val + 1 * 8192) S2 ∧
    SymL bst (H1) (bootCs 1) S2 :=
  SysL.dfN (w1H_ok lay1) (w1_osOK lay1) (w1_bxi (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1).blk
    (fun _ h => h.elim) (fun _ _ _ _ _ h => h)
    (w1_sysL (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (P := lay1))
    (w1_symL (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) lay1) s2_dfb_lv.1 s2_dfb_lv.2

end

end Fl4ProofsA64.P3.Wit
