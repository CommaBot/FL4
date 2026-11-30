-- GENERATED from Fl4Proofs/P2/AccessNbwAcc.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.acc` of the NBWait local path (line P2-NBW)

`nbw_acc`: an accepted run of `syscall.handle_nbwait_local` from an entry state with `NbwPre` ends, on
`guard st (IoRS K Locks s) (IoWS K Locks s)`, exactly as the real run (`AccessNbwPath`'s `guard_acc` with its
run-relative premises discharged here):

* `nbw_inv`: an accepted run's prefix and its `schedulable_here`;
* `nbw_hD`: the receive's placement facts (the caller's `SC`, `n`'s `SC` and the node's `CUR_SC` are aligned and
  differ from the two words the receive writes);
* `nbw_hmid`: `guard_acc`'s `hmid`, by `AccessIoMid.io_hmid'` (the walk, the scheduler words) and, for the found
  slot, `lookup_slot_back` (the prefix keeps every capability slot, `IoPre.slot_keep` / `cap_agree`) and the
  lookup's lock (`NbwPre.slk`, `IoPre.slot_lk`);
* `nbw_hfin`: `guard_acc`'s `hfin` (for any `W` holding the I/O port path's writes, `IoWr`, and any store writing
  the caller's `RUNNING` state as `st`, `SWr`): the receive writes the caller's `BADGE` (`IoTW`) and `n`'s `TAIL_STATE`, a word of
  the two-slot layout `ntfnK K n`, so the CNodeDelete route's `KeepS` / `KeepS.fin` / `SwOK.shrink` /
  `SwOK.frameE` (`InvBlkFin`) carry `finish`'s facts to the receive's end, then `FinOK.of_sw`;
* **`nbw_acc`**: `PathObl.acc`.

Premises: those of `NbwPre` (`AccessNbwOwn`), Arch totality.

AArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the prefix writes `NEXT_IP - 4`; other deltas are
marked `-- a64:`.
-/
import Fl4ProofsA64.P2.AccessNbwOwn
import Fl4ProofsA64.P2.ViewSafeIoAcc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW GateField TimerField)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {n : U64}

set_option maxHeartbeats 4000000 in
/-- **An accepted run's prefix and `schedulable_here`.** -/
theorem nbw_inv {A : Type} {ar : machine.Arch A} {s' : S} {a a' : A} {number : I64}
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    ∃ nx s1 s2 a1, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx ∧
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 ∧  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) ∧
      fastpath.schedulable_here st s2 (L.curW s) = ok true := by
  unfold syscall.handle_nbwait_local at h
  rw [cur_thread_ok] at h
  simp only [lift, bind_ok] at h
  rw [num_domains_ne_one_false] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases d1 : (number != fl4_abi.syscall.SysNBWait) = true
  · rw [if_pos d1] at h; simp at h
  rw [if_neg d1] at h
  obtain ⟨f0, -, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  by_cases d2 : (f0 &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS != 0#u64) = true
  · rw [if_pos d2] at h; simp at h
  rw [if_neg d2] at h
  obtain ⟨nx, enx, h⟩ := bind_eq_ok h
  try simp only [lift, bind_ok] at h
  obtain ⟨s1, es1, h⟩ := bind_eq_ok h
  obtain ⟨⟨s2, a1⟩, eu, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  refine ⟨nx, s1, s2, a1, enx, es1, eu, ?_⟩
  obtain ⟨c0, ed1, h⟩ := bind_eq_ok h
  obtain ⟨x2, ed2, h⟩ := bind_eq_ok h
  obtain ⟨x3, ed3, h⟩ := bind_eq_ok h
  obtain ⟨x4, ed4, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, mr⟩, ep, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  cases mr
  · simp at h
  obtain ⟨rfl, -⟩ := nbw_match_true ep
  simp only [↓reduceIte] at h
  obtain ⟨v4, -, h⟩ := bind_eq_ok h
  by_cases d4 : (v4 != 0#u64) = true
  · rw [if_pos d4] at h; simp at h
  rw [if_neg d4] at h
  obtain ⟨v5, -, h⟩ := bind_eq_ok h
  by_cases d5 : (v5 != c0) = true
  · rw [if_pos d5] at h; simp at h
  rw [if_neg d5] at h
  obtain ⟨v6, -, h⟩ := bind_eq_ok h
  by_cases d6 : (v6 != sched.ACTION_RESUME_CURRENT) = true
  · rw [if_pos d6] at h; simp at h
  rw [if_neg d6] at h
  obtain ⟨v7, -, h⟩ := bind_eq_ok h
  by_cases d7 : (v7 != 0#u64) = true
  · rw [if_pos d7] at h; simp at h
  rw [if_neg d7] at h
  obtain ⟨g0, ed5, h⟩ := bind_eq_ok h
  obtain ⟨g1, ed6, h⟩ := bind_eq_ok h
  cases g1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨g2, eg2, h⟩ := bind_eq_ok h
  cases g2
  · simp at h
  exact eg2

/-- **The receive's placement facts** at a state with the entry's kernel base and core. -/
theorem nbw_hD (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {x : S} (hk : L.ksb x = L.ksb s)
    (hc : L.cpu x = L.cpu s) :
    Aligned (regA (L.curW s) layout.reg.BADGE) ∧ Aligned (epTSA n) ∧
      ∀ w, (w = scA (L.curW s) ∨ w = ntfnScA n ∨ w = L.nodeAt x (L.cpu x) layout.node.CUR_SC) →
        Aligned w ∧ w ≠ regA (L.curW s) layout.reg.BADGE ∧ w ≠ epTSA n := by
  obtain ⟨n64, nf⟩ := P.nfit
  have tA := P.io.tA
  obtain ⟨KB, hKB, eKB⟩ := regA_eq tA (r := layout.reg.BADGE) (by simp [layout.reg.BADGE])
  have kB : KB.val < 4096 := by rw [hKB]; simp [layout.reg.BADGE]
  have hts : InW n 64 (epTSA n) := by rw [InW, epTSA_val nf]; omega
  have aTs : Aligned (epTSA n) := by unfold Aligned; rw [epTSA_val nf]; omega
  have hns : InW n 64 (ntfnScA n) := by rw [InW, ntfnScA_val nf]; omega
  have aNs : Aligned (ntfnScA n) := by unfold Aligned; rw [ntfnScA_val nf]; omega
  have oTs := P.nout _ hts aTs
  have oNs := P.nout _ hns aNs
  refine ⟨iotw_aligned tA (Or.inl ⟨_, by simp [layout.reg.BADGE], rfl⟩), aTs, ?_⟩
  rintro w (rfl | rfl | rfl)
  · refine ⟨field_aligned tA (by simp) (by simp), fun e => ?_, fun e => ?_⟩
    · rw [eKB] at e
      have e' := congrArg UScalar.val e
      unfold scA at e'
      rw [tcb_wadd_val tA (by simp), tcb_wadd_val tA kB, hKB] at e'
      simp [layout.reg.BADGE] at e'
    · exact out_ne_field oTs P.io.cT tA (K := 3464#u64) (by simp) (congrArg UScalar.val e)
  · refine ⟨aNs, fun e => ?_, fun e => ?_⟩
    · rw [eKB] at e
      exact out_ne_field oNs P.io.cT tA kB (congrArg UScalar.val e).symm
    · have e' := congrArg UScalar.val e
      rw [ntfnScA_val nf, epTSA_val nf] at e'; omega
  · rw [hc, nodeAt_of_ksb hk]
    refine ⟨nodeAt_aligned P.io.np (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]), fun e => ?_,
      fun e => ?_⟩
    · rw [eKB] at e
      exact node_ne_field P.io.np (by simp [layout.node.CUR_SC]) P.io.cT tA kB e
    · exact out_ne_node oTs P.io.bxi.1.choose_spec.choose_spec.cur P.io.np (by simp [layout.node.CUR_SC])
        (congrArg UScalar.val e)

/-- (P2-NBW gen 4) **The notification's words the accepted run touches, in `NN` (read) and `NW` (written)**
(`ViewSafeIoAcc.IoNar`'s companion for `n`): `BOUND_TCB` read, and once `n` is unbound or bound to the caller its
`SC`, `TAIL_STATE`, `BADGE` read and `TAIL_STATE` written. -/
structure NbwNar (NN NW : U64 → Prop) (n : U64) (s : S) : Prop where
  bt : NN (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB)
  nw : L.mem s (ntfnBtA n) = 0#u64 ∨ L.mem s (ntfnBtA n) = L.curW s →
    NN (ntfnScA n) ∧ NN (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧
      NW (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) ∧ NN (core.num.U64.wrapping_add n layout.ntfn.BADGE)

/-- (P2-NBW gen 4) `IoNar` at the trivial sets. -/
theorem ioNar_top : IoNar (L := L) K Z (fun _ => True) (fun _ => True) s :=
  ⟨fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩,
    fun _ _ _ => trivial, fun _ => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, trivial⟩, fun _ => trivial,
    fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩

/-- (P2-NBW gen 4) `NbwNar` at the trivial sets. -/
theorem nbwNar_top : NbwNar (L := L) (fun _ => True) (fun _ => True) n s :=
  ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩

/-- (P2-NBW gen 4) **`guard_acc`'s `hmid` on the narrowed sets** `IoRS ∧ NN` / `IoWS ∧ NW` (module docstring;
`nbw_hmid` is the instance at the trivial sets). -/
theorem nbw_hmidN {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar) {a : A}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {NN NW : U64 → Prop} (N : IoNar (L := L) K Z NN NW s)
    (NB : NbwNar (L := L) NN NW n s)
    (hsc0 : L.mem s (scA (L.curW s)) = L.cscW s) (hsc : L.mem s (scA (L.curW s)) ≠ 0#u64) :
    ∀ nx s1 s2 a1, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) →
      ∃ C sl, NbwMid (L := L) (fun b => IoRS (st := st) K Locks s b ∧ NN b)
        (fun b => IoWS (st := st) K Locks s b ∧ NW b) s s2 (L.curW s) n C sl := by
  have hW := P.io.ioWrN (Locks := Locks) N hsc
  obtain ⟨C, hroot, hcl, hC⟩ := P.io.walk
  obtain ⟨⟨Q, Rq, hq⟩, -, ⟨hO, -, hX⟩, -, hS⟩ := P.io.bxi
  have hhd : ∀ {c : U64}, c ∈ Scs → OutsideObjs st T Cs s (headA c) := fun {c} hc => by
    obtain ⟨hP, hz⟩ := hO.sc _ hc
    obtain ⟨z8, z128, -⟩ := sc_lo hP hz
    have hh := headA_val' hP hz
    exact hq.omega _ (hS.sub _ ((hS.all _ hc).2.2 _ (by unfold Aligned; omega) ⟨by omega, by omega⟩))
  have hm' := io_hmid' (a := a) ar hA hq.tcbs (hq.nodes _ hq.cur) hq.cur hq.curT
    (fun info emi => P.io.midN (Locks := Locks) N hroot hcl (fun p r m y hp hm => (hC p r m y hp hm).1) hsc0 hsc
      info emi)
    (fun p r m y hp hm => (hC p r m y hp hm).2) (fun x hx => (P.io.fin x hx).2) (hhd hX.cur)
    (fun h0 => ⟨(bxi_rh P.io.bxi h0).1, hhd (bxi_rh P.io.bxi h0).2.1⟩)
  intro nx s1 s2 a1 enx es1 eu
  obtain ⟨info, emi, -⟩ := spec_ex_fd (Fl4ProofsA64.P0.msg.msg_info.p0 st s (L.curW s) L.total)
  have M := hm' info nx s1 s2 a1 emi enx es1 eu
  have w := prefix_writes ar hA P.io.tp P.io.np P.io.cT es1 eu
  obtain ⟨n64, nf⟩ := P.nfit
  -- `n`'s `BOUND_TCB` word, the capability slots and the `CAP` register are kept by the prefix
  have hbt : InW n 64 (ntfnBtA n) := by
    unfold ntfnBtA; rw [InW, wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]; try omega
  have abt : Aligned (ntfnBtA n) := by
    unfold Aligned ntfnBtA; rw [wadd_val' (by simp [layout.ntfn.BOUND_TCB]; omega)]; simp [layout.ntfn.BOUND_TCB]
    try omega
  have ebt : L.mem s2 (ntfnBtA n) = L.mem s (ntfnBtA n) :=
    pre_out w P.io.np hq.cur P.io.cT P.io.tp (P.nout _ hbt abt)
  have hL : Slot8 K := fun q hq' => ⟨P.io.lay.slot8 q hq', P.io.lay.slotf q hq'⟩  -- a64: `VmLayA` splits x86_64 `slot8`
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq', hbq⟩ := hs; exact P.io.slot_keep w hq' hbq hb
  have esl : obj.Slot.cap st (L.curW s) s2 = obj.Slot.cap st (L.curW s) s :=
    cap_agree hL (P.io.lay.tslot _ (P.io.hT _ P.io.cT) _ _ (tcb_slot_ctable _)
      (by simp [layout.tcb.SLOT_CTABLE])).1 ag
  have eC : ∀ p r m y, C p r → cspace.mask r = ok m →
      obj.Slot.cap st (cnSlot p (y &&& m)) s2 = obj.Slot.cap st (cnSlot p (y &&& m)) s :=
    fun p r m y hp hm => cap_agree hL (hC p r m y hp hm).1 ag
  obtain ⟨KC, hKC, eKC⟩ := regA_eq P.io.tA (r := layout.reg.CAP) (by simp [layout.reg.CAP])
  have ecap : L.mem s2 (regA (L.curW s) layout.reg.CAP) = L.mem s (regA (L.curW s) layout.reg.CAP) := by
    rw [eKC]
    exact w.2.2 _ (field_aligned P.io.tA (by rw [hKC]; simp [layout.reg.CAP]) (by rw [hKC]; simp [layout.reg.CAP]))
      (preW_tcb P.io.tA P.io.np P.io.cT (by rw [hKC]; simp [layout.reg.CAP]) (by rw [hKC]; simp [layout.reg.CAP]))
  obtain ⟨aBg, aTs, hD⟩ := nbw_hD P M.k M.c
  obtain ⟨hi, -, -⟩ := M.iok
  refine ⟨C, L.curW s, ?_⟩
  exact
  { k := M.k, c := M.c, cur := M.cur, cap := M.cap, yld := M.yld, sc := hi.sc, inq := hi.inq, af := M.af
    dom := M.dom, wbr := hW.reg _ (by simp [layout.reg.BADGE]), hsl := M.hsl, hR0 := M.hR0, hR8 := M.hR8
    hRc := M.hRc, hcl := M.hcl, hroot := M.hroot
    hRf := fun y hy => by
      rw [ecap] at hy
      have hl := lookup_slot_back (tcb_slot_ctable _) esl eC hcl hroot hy
      have e := P.io.slot_lk (P.io.fin y hl).1 (P.slk y hl)
      have g := N.slot _ (P.io.fin y hl).1
      exact ⟨⟨e.1, g.1⟩, ⟨e.2, g.2⟩⟩
    rh := M.rh, td := M.td, rs := M.rs, dt := M.dt, cd := M.cd
    nbt := ⟨P.nbt, NB.bt⟩
    nw := fun hb => by
      have e := P.nw (by rw [← ebt]; exact hb)
      have g := NB.nw (by rw [← ebt]; exact hb)
      exact ⟨⟨e.1, g.1⟩, ⟨e.2.1, g.2.1⟩, ⟨e.2.2.1, g.2.2.1⟩, ⟨e.2.2.2, g.2.2.2⟩⟩
    aBg := aBg, aTs := aTs, hD := hD }

/-- **`guard_acc`'s `hmid`** (module docstring): `nbw_hmidN` at the trivial sets. -/
theorem nbw_hmid {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar) {a : A}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (hsc0 : L.mem s (scA (L.curW s)) = L.cscW s) (hsc : L.mem s (scA (L.curW s)) ≠ 0#u64) :
    ∀ nx s1 s2 a1, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) →
      ∃ C sl, NbwMid (L := L) (IoRS (st := st) K Locks s) (IoWS (st := st) K Locks s) s s2 (L.curW s) n C sl := by
  intro nx s1 s2 a1 e1 e2 e3
  have M := nbw_hmidN (a := a) ar hA P ioNar_top nbwNar_top hsc0 hsc nx s1 s2 a1 e1 e2 e3
  simpa only [and_true] using M

set_option maxHeartbeats 4000000 in
/-- **`guard_acc`'s `hfin`** (module docstring). -/
theorem nbw_hfin {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {a : A} {R W : U64 → Prop}
    {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) (E0 : IoEnt st T Cs Ω H Sg Rp Scs Nt Z Ac R W s)
    (hsw : SWr gS st (L.curW s) sched.TS_RUNNING) :
    ∀ nx s1 s2 a1 s3 a2, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) →
      sched.action st s2 = ok sched.ACTION_RESUME_CURRENT → obj.Tcb.yield_to st (L.curW s) s2 = ok 0#u64 →
      fastpath.schedulable_here st s2 (L.curW s) = ok true →
      L.mem s2 (scA (L.curW s)) = L.cscW s2 → L.mem s2 (ntfnScA n) = 0#u64 →
      notification.receive_signal st ar s2 a1 (L.curW s) n false = ok (s3, a2) →
      FinOK (L := L) gS R W ar s s3 a2 := by
  intro nx s1 s2 a1 s3 a2 _ es1 eu eac ey ehere hsc hn0 erc
  have HF := here_facts ehere
  have J := IoS2.of_ent hA E0 es1 eu HF.sc
  have ec : L.curW s2 = L.curW s := J.cur
  obtain ⟨n64, nf⟩ := P.nfit
  have eact : L.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    rw [eq_of_spec_fd (sched.action.spec (L := L) s2)] at eac; exact ok_inj_ff eac
  have eyl : L.mem s2 (yieldA (L.curW s)) = 0#u64 := by
    rw [eq_ok_of_spec (obj.Tcb.yield_to.spec (L := L) s2 (L.curW s))] at ey; exact ok_inj_ff ey
  have erun : L.mem s2 (stA (L.curW s)) = sched.TS_RESTART ∨ L.mem s2 (stA (L.curW s)) = sched.TS_RUNNING := by
    rw [J.st]; exact E0.run
  have sk : SchedOK (L := L) s2 (L.curW s) := by
    have q := SchedOK.of_sw J.F (by rw [ec]; exact HF.sc) (by rw [ec]; exact HF.nr)
    rw [ec] at q; exact q
  -- `n`'s words miss the node, the TCB fields and the SC words
  have nd2 : ∀ o : U64, o.val < 4288 → ¬ SlotW (ntfnK K n) (L.nodeAt s2 (L.cpu s2) o) := fun o ho => by
    rw [J.cp, nodeAt_of_ksb J.k]; exact P.nk_notNode ho
  have nmx : ¬ SlotW (ntfnK K n) (maxA (L.mem s2 (scA (L.curW s)))) := by
    rw [← ec, J.F.i]; exact P.nk_notSc (P.io.hSc _ P.io.cscS) J.F.q.2.2.2.1
  have so : SlotOK (L := L) (ntfnK K n) s2 (L.curW s) :=
    ⟨nd2, fun k h1 h2 => P.nk_notTcb (P.io.hT _ P.io.cT) h1 h2, nmx⟩
  -- the receive's two writes
  obtain ⟨aBg, aTs, hD⟩ := nbw_hD P J.k J.cp
  obtain ⟨rfl, wr⟩ := receive_signal_nb_wr ar aBg aTs hD hsc hn0 erc
  have tsK : SlotW (ntfnK K n) (epTSA n) := ntfnK_ts nf
  have bgT : IoTW (L.curW s) (regA (L.curW s) layout.reg.BADGE) := Or.inl ⟨_, by simp [layout.reg.BADGE], rfl⟩
  have hsa := sk.nd layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
  have kz : KeepS st (ntfnK K n) s2 (L.curW s) s3 := by
    refine ⟨wr.mono fun b hb => by
      rcases hb with e | e
      · exact Or.inl (e ▸ bgT)
      · exact Or.inr (e ▸ tsK), ?_, ?_⟩
    · unfold LawfulStore.actionW
      rw [wi_node wr, wr.2.2 _ hsa.1 (fun hb => hb.elim (fun e => hsa.2 (e ▸ bgT))
        (fun e => nd2 _ (by simp [layout.node.SCHED_ACTION]) (e ▸ tsK)))]
      exact eact
    · have tA := P.io.tA
      have ast : Aligned (stA (L.curW s)) := iotw_aligned tA (Or.inr rfl)
      rw [wr.2.2 _ ast (fun hb => hb.elim (fun e => ?_) (fun e => ?_))]
      · exact erun
      · obtain ⟨KB, hKB, eKB⟩ := regA_eq tA (r := layout.reg.BADGE) (by simp [layout.reg.BADGE])
        rw [eKB] at e
        have e' := congrArg UScalar.val e
        unfold stA at e'
        rw [tcb_wadd_val tA (by rw [st_val]; omega), tcb_wadd_val tA (by rw [hKB]; simp [layout.reg.BADGE]), st_val,
          hKB] at e'
        simp [layout.reg.BADGE] at e'
      · have hs : SlotW (ntfnK K n) (stA (L.curW s)) := by rw [e]; exact tsK
        exact so.tf layout.tcb.STATE (by rw [st_val]; omega) (by rw [st_val]; omega) hs
  -- `Ω` cut to the SC words, then the frame across the receive (the CNodeDelete route's tail)
  have hrS : L.mem s (rhA (L := L) s) ≠ 0#u64 → L.mem s (scA (L.mem s (rhA (L := L) s))) ∈ Scs ∧
      InSC (L.mem s (scA (L.mem s (rhA (L := L) s)))) (Z (L.mem s (scA (L.mem s (rhA (L := L) s)))))
        (headA (L.mem s (scA (L.mem s (rhA (L := L) s))))) := fun h0 => by
    obtain ⟨-, hcS, -⟩ := bxi_rh P.io.bxi h0
    obtain ⟨hP, hz⟩ := P.io.bxi.2.2.1.1.sc _ hcS
    obtain ⟨z8, z128, -⟩ := sc_lo hP hz
    have hh := headA_val' hP hz
    exact ⟨hcS, by omega, by omega⟩
  have G0 := J.F0.shrink P.io.cscS rfl hrS
  have G2 := G0.frame J.w
  have rS : RhSc st {b | b ∈ Ω ∧ ∃ c' ∈ Scs, InSC c' (Z c') b} s := fun h0 => by
    obtain ⟨-, hcS, hact⟩ := bxi_rh P.io.bxi h0
    obtain ⟨hWf, hΩ⟩ := bxi_scin P.io.bxi hcS hact
    exact ⟨_, hWf, fun b hb hin => ⟨hΩ b hb hin, _, hcS, hin⟩⟩
  have rS2 := rS.frame G0 J.w
  have qk := QOK.of_sw G2 rS2 J.tm
  rw [ec] at qk
  have noS : ∀ b ∈ {b | b ∈ Ω ∧ ∃ c' ∈ Scs, InSC c' (Z c') b}, ¬ SlotW (ntfnK K n) b := by
    rintro b ⟨-, c', hc', hin⟩
    exact P.nk_notSc (P.io.hSc _ hc') hin
  have ntm : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 → ¬ SlotW (ntfnK K n) (tdA (L.mem s2 (tmA (L := L) s2))) :=
    fun h0 => by unfold tdA; exact P.nk_notTcb (P.io.hT _ (J.tm h0)) (by simp) (by simp)
  have nrh : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → ¬ SlotW (ntfnK K n) (scA (L.mem s2 (rhA (L := L) s2))) ∧
      ¬ SlotW (ntfnK K n) (headA (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))) ∧
      ¬ SlotW (ntfnK K n) (rtA (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))
        (L.rhead s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2)))))) := fun h0 => by
    refine ⟨by unfold scA; exact P.nk_notTcb (P.io.hT _ (G2.rh h0).1) (by simp) (by simp), ?_⟩
    obtain ⟨zr, hWr, hΩr⟩ := rS2 h0
    obtain ⟨b8, bm, bf⟩ := hWr.bounds
    obtain ⟨i96, -, -, ihd, -, irt⟩ := hWr.inside
    obtain ⟨r1, r2, r3⟩ := irt _ hWr.head_lt
    exact ⟨noS _ (hΩr _ (by unfold Aligned; omega) ⟨by omega, by omega⟩),
      noS _ (hΩr _ (by unfold Aligned; omega) ⟨by omega, by omega⟩)⟩
  have fk := kz.fin sk so qk HF.nd J.F.td J.F.rs ntm nrh
  have c3 : L.curW s3 = L.curW s := kz.cur sk so
  have w3 : WritesIn st s2 s3 (fun b => IoPW st s2 b ∨ SlotW (ntfnK K n) b) :=
    kz.1.mono fun b hb => hb.imp_left fun h => Or.inr (by rw [ec]; exact h)
  have G3 := G2.frameE w3 nd2 (fun t ht k h1 h2 => P.nk_notTcb (P.io.hT _ ht) (by omega) h2) noS
  have A0 := E0.acc
  refine FinOK.of_sw hA (kz.1.1.trans J.k) (kz.1.2.1.trans J.cp) fk.1 kz.2.1 G3 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (by rw [c3]; exact hsw)
  · rw [c3]; exact (kz.tcbF sk so (k := 3472#u64) (by simp) (by simp) (by simp)).trans eyl
  · rw [c3]; exact kz.2.2
  · rw [c3]; exact A0.ryl
  · rw [c3]; exact A0.rst
  · rw [c3]; exact A0.rfi
  · rw [c3]; exact A0.wnx
  · rw [c3]; exact A0.rin

/-- (P2-NBW gen 4) **`nbw_acc` on the narrowed guard** `IoRS ∧ NN` / `IoWS ∧ NW` (as `ViewSafeIoAcc.io_accN`). -/
theorem nbw_accN {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64} {s' : S} {a a' : A}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s) {NN NW : U64 → Prop} (N : IoNar (L := L) K Z NN NW s)
    (NB : NbwNar (L := L) NN NW n s)
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    syscall.handle_nbwait_local (PathObl.guard st (fun b => IoRS (st := st) K Locks s b ∧ NN b)
      (fun b => IoWS (st := st) K Locks s b ∧ NW b)) ar s a number n = ok (true, s', a') := by
  obtain ⟨nx, s1, s2, a1, -, hs1, hu, hh⟩ := nbw_inv h
  have w := prefix_writes ar hA P.io.tp P.io.np P.io.cT hs1 hu
  have e1 : L.mem s2 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    w.2.2 _ (field_aligned P.io.tA (by simp) (by simp)) (preW_tcb P.io.tA P.io.np P.io.cT (K := 3464#u64) (by simp)
      (by simp))
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := by rw [← e1]; exact (here_facts hh).sc
  have hsc0 : L.mem s (scA (L.curW s)) = L.cscW s := (P.io.hcsc hsc).symm
  exact syscall.handle_nbwait_local.guard_acc ar
    (fun o h1 h2 => ⟨⟨(P.io.nd o h1 h2).1, (N.nd o h1 h2).1⟩, ⟨(P.io.nd o h1 h2).2, (N.nd o h1 h2).2⟩⟩)
    ⟨(P.io.home (off := 3456#u64) (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])).1,
      N.cur 3456#u64 (by simp) (by simp)⟩
    ⟨(P.io.reg (by simp [layout.reg.NEXT_IP])).1, (N.reg P.io.tA (by simp [layout.reg.NEXT_IP])).1⟩
    ⟨(P.io.reg (by simp [layout.reg.FAULT_IP])).2, (N.reg P.io.tA (by simp [layout.reg.FAULT_IP])).2⟩
    (nbw_hmidN ar hA P N NB hsc0 hsc) (nbw_hfin hA P (P.io.entN (Locks := Locks) N hsc)
      (SWr.of_W ⟨P.io.stw.2, N.curW layout.tcb.STATE (by rw [st_val]; omega) (by rw [st_val]; omega)
        (by rw [st_val]; omega)⟩)) h

/-- **`PathObl.acc`** for `handle_nbwait_local` (module docstring): `nbw_accN` at the trivial sets. -/
theorem nbw_acc {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64} {s' : S} {a a' : A}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (h : syscall.handle_nbwait_local st ar s a number n = ok (true, s', a')) :
    syscall.handle_nbwait_local (PathObl.guard st (IoRS (st := st) K Locks s) (IoWS (st := st) K Locks s)) ar s a
      number n = ok (true, s', a') := by
  have g := nbw_accN hA P ioNar_top nbwNar_top h
  simpa only [and_true] using g

end

end Fl4ProofsA64.P2.PathObl
