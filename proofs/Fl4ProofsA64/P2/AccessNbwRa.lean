-- GENERATED from Fl4Proofs/P2/AccessNbwRa.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathSide.read_aligned` for the NBWait path's declines (line P2-NBW)

A run of `syscall.handle_nbwait_local` that declines at the entry `s` reads only aligned words at every alternative
`s'`, as the I/O port path's `io_ra_dec` (`AccessIoRa`):

* `NbwMidD`: the words a declining run reads after the prefix (the I/O port path's checks: the `CAP` register,
  the CSpace walk and the found slot, `YIELD_TO`, the scheduler words; `n`'s `BOUND_TCB` and `SC`); `NbwMidD.ofD` /
  `NbwMidD.ofR` from `AccessIoRa`'s `IoMidD` / `IoOnceB`'s `IoMidR`;
* `syscall.handle_nbwait_local.guardD`: a declining run on any store answering as `st` on `R` / `W` (`GRd` /
  `GWr`) ends as the real run, given the prefix words and `NbwMidD` at the post-prefix state (every decline happens
  before `handle_recv`);
* **`nbw_ra_dec`**: `PathSide.read_aligned` from a declining entry, `IoMidD` at the alternative's post-prefix state
  by `io_alt_midD` (the prefix is the I/O port path's).

Premises: those of `NbwPre` (`AccessNbwOwn`), Arch totality.

AArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): the prefix writes `NEXT_IP - 4`; other deltas are
marked `-- a64:`.
-/
import Fl4ProofsA64.P2.AccessNbwDec
import Fl4ProofsA64.P2.AccessIoRa
import Fl4ProofsA64.P2.IoOnceB
import Fl4ProofsA64.P2.AccessIoRaU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InW GateField TimerField)

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- The words a declining NBWait run reads after the prefix, at the post-prefix state `s2` (current thread `t`,
notification `n`, `C` the CNodes the walk may enter, `sl` the CTABLE slot): `IoMidD`'s / `IoOnceB.IoMidR`'s, the
found slot of the `CAP` register's lookup only, and `n`'s `BOUND_TCB` and (once `n` is unbound or bound to `t`)
`SC`. -/
structure NbwMidD (R : U64 → Prop) (s2 : S) (t n : U64) (C : U64 → U64 → Prop) (sl : U64) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s2 (L.cpu s2) o)
  cur : L.curW s2 = t
  cap : R (regA t layout.reg.CAP)
  yld : R (core.num.U64.wrapping_add t 3472#u64)
  hsl : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl
  hR0 : R sl
  hR8 : R (core.num.U64.wrapping_add sl 8#u64)
  hRc : WalkRc (st := st) R s2 C
  hcl : WalkCl (st := st) s2 C
  hroot : ∀ p r gs g, obj.Slot.cap st sl s2 = ok (.CNode p r gs g) → C p r
  hRf : ∀ y, cspace.lookup_slot st s2 t (L.mem s2 (regA t layout.reg.CAP)) = ok (.Ok y) →
    R y.slot ∧ R (core.num.U64.wrapping_add y.slot 8#u64)
  /-- the scheduler words (`sporadic.sufficient`, `schedulable_here`; the refill head is read only once the action
  check passed, as `ViewSafeIoDec.IoMidDN.rh`) -/
  rh : L.actionW s2 = sched.ACTION_RESUME_CURRENT → RdHead (L := L) R s2 (L.cscW s2)
  af : R (affA t)
  dom : R (core.num.U64.wrapping_add t 3432#u64)
  sc : R (scA t)
  inq : R (inqA t)
  td : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem s2 (tmA (L := L) s2)) 3528#u64)
  rs : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → R (scA (L.mem s2 (rhA (L := L) s2))) ∧
    RdHead (L := L) R s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))
  dt : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.DOMAIN_TIME)
  cd : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.CUR_DOMAIN)
  /-- `n`'s words -/
  bt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB)
  ns : L.mem s2 (ntfnBtA n) = 0#u64 ∨ L.mem s2 (ntfnBtA n) = t → R (ntfnScA n)

/-- `NbwMidD` from `AccessIoRa`'s `IoMidD` (after the prefix from `s`). -/
theorem NbwMidD.ofD {s s2 : S} {t n sl : U64} {C : U64 → U64 → Prop}
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o))
    (M : IoMidD (L := L) R s s2 t C sl) (hbt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB))
    (hns : R (ntfnScA n)) : NbwMidD (L := L) R s2 t n C sl :=
  { nd := fun o h1 h2 => by rw [M.c, nodeAt_of_ksb M.k]; exact hNd o h1 h2
    cur := M.cur, cap := M.cap, yld := M.yld, hsl := M.hsl, hR0 := M.hR0, hR8 := M.hR8, hRc := M.hRc
    hcl := M.hcl, hroot := M.hroot, hRf := M.hRf _, rh := fun _ => M.rh, td := M.td, rs := M.rs, dt := M.dt, cd := M.cd
    af := M.af, dom := M.dom, sc := M.sc, inq := M.inq, bt := hbt, ns := fun _ => hns }

/-- `NbwMidD` from `IoOnceB`'s `IoMidR`, the found slot and `n`'s words given. -/
theorem NbwMidD.ofR {s2 : S} {t n sl : U64} {C : U64 → U64 → Prop} (M : IoMidR (L := L) R s2 t C sl)
    (hRf : ∀ y, cspace.lookup_slot st s2 t (L.mem s2 (regA t layout.reg.CAP)) = ok (.Ok y) →
      R y.slot ∧ R (core.num.U64.wrapping_add y.slot 8#u64))
    (hbt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB))
    (hns : L.mem s2 (ntfnBtA n) = 0#u64 ∨ L.mem s2 (ntfnBtA n) = t → R (ntfnScA n)) :
    NbwMidD (L := L) R s2 t n C sl :=
  { nd := M.nd, cur := M.cur, cap := M.cap, yld := M.yld, hsl := M.hsl, hR0 := M.hR0, hR8 := M.hR8
    hRc := M.hRc, hcl := M.hcl, hroot := M.hroot, hRf := hRf, rh := fun _ => M.rh, td := M.td, rs := M.rs, dt := M.dt
    cd := M.cd, af := M.af, dom := M.dom, sc := M.sc, inq := M.inq, bt := hbt, ns := hns }

set_option maxHeartbeats 4000000 in
/-- **A declining NBWait run on the guarded store** (module docstring). -/
theorem syscall.handle_nbwait_local.guardD {A : Type} (ar : machine.Arch A) {s : S} {a : A} {number : I64}
    {n : U64} {r : Bool × S × A}
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) ∧ W (L.nodeAt s (L.cpu s) o))
    (hfl : R (core.num.U64.wrapping_add (L.curW s) 3456#u64))
    (hnx : R (regA (L.curW s) layout.reg.NEXT_IP)) (hfi : W (regA (L.curW s) layout.reg.FAULT_IP))
    (hmid : ∀ nx s1 s2 a1, obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) → ∃ C sl, NbwMidD (L := L) R s2 (L.curW s) n C sl)
    (hr : r.1 ≠ true) (h : syscall.handle_nbwait_local st ar s a number n = ok r) :
    syscall.handle_nbwait_local gS ar s a number n = ok r := by
  have hct := (hNd layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])).1
  unfold syscall.handle_nbwait_local at h ⊢
  revert h
  rw [sched.cur_thread.guard (gS := gS) s hct, cur_thread_ok]
  simp only [bind_ok]
  rw [obj.Tcb.flags.guard (gS := gS) _ s hfl, obj.Tcb.reg.guard (gS := gS) _ s _ hnx]
  refine tr_ite (fun _ h => h) (fun _ => tr_ite (fun _ h => h) (fun _ => ?_))
  refine tr_bind_same (fun _ _ => tr_bind_same (fun _ _ => tr_ite (fun _ h => h) (fun _ => ?_)))
  refine tr_bind_same (fun nx enx => ?_)
  simp only [lift, bind_ok]
  rw [obj.Tcb.set_reg.guard (gS := gS) _ s _ _ hfi]
  refine tr_bind_same (fun s1 es1 => ?_)
  have e1 : s1 = L.wr s (regA (L.curW s) layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 4#u64) := by  -- a64: 2#u64->4#u64
    rw [set_reg_ok'] at es1; exact (ok_inj_ff es1).symm
  have k1 : L.ksb s1 = L.ksb s := by rw [e1, L.ksb_wr]
  have c1 : L.cpu s1 = L.cpu s := by rw [e1, LawfulStore.cpu_wr]
  have nd1 := LT.nd_at hNd k1 c1
  have rT := nd1 layout.node.CUR_TIME (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
  have rN := nd1 layout.node.CONSUMED (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])
  rw [sched.update_timestamp.guard (gS := gS) ar s1 a rT.1 rT.2 rN.1 rN.2]
  refine tr_bind_same (fun q eu => ?_)
  obtain ⟨s2, a1⟩ := q
  try simp only [uncurry_apply_pair]
  try dsimp only
  obtain ⟨C, sl, M⟩ := hmid nx s1 s2 a1 enx es1 eu
  have nd2 := M.nd
  rw [sched.cur_sc.guard (gS := gS) s2 (nd2 _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])),
    obj.Ntfn.bound_tcb.guard (gS := gS) n s2 M.bt, obj.Tcb.reg.guard (gS := gS) _ s2 _ M.cap]
  refine tr_bind_same (fun csc ecsc => tr_bind_same (fun bd ebd => tr_bind_same (fun cp ecp => ?_)))
  obtain rfl : cp = L.mem s2 (regA (L.curW s) layout.reg.CAP) := by
    rw [reg_ok] at ecp; exact (ok_inj_ff ecp).symm
  refine tr_bind (fun c hc _ => cspace.lookup_cap.guardM C M.hsl M.hR0 M.hR8 M.hRc M.hcl M.hroot
    M.hRf hc) (fun _ _ => ?_)
  refine tr_bind_same (fun p ep => ?_)
  obtain ⟨t1, mr⟩ := p
  try simp only [uncurry_apply_pair]
  try dsimp only
  refine tr_ite (fun hm => ?_) (fun _ h => h)
  subst hm
  obtain ⟨rfl, _, _, _, hbd⟩ := nbw_match_true ep
  rw [eq_of_spec_fd (obj.Ntfn.bound_tcb.val (L := L) s2 n)] at ebd
  obtain rfl := ok_inj_ff ebd
  rw [obj.Ntfn.sc.guard (gS := gS) n s2 (M.ns hbd)]
  refine tr_bind_same (fun _ _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [obj.Tcb.sc.guard (gS := gS) _ s2 M.sc]
  refine tr_bind_same (fun _ _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [sched.action.guard (gS := gS) s2 (nd2 _ (by simp [layout.node.SCHED_ACTION])
    (by simp [layout.node.SCHED_ACTION]))]
  refine tr_bind_same (fun v6 ev6 => tr_ite (fun _ h => h) (fun hv6 => ?_))
  have eact : L.actionW s2 = sched.ACTION_RESUME_CURRENT := by
    rw [eq_of_spec_fd (sched.action.spec (L := L) s2)] at ev6
    rw [ok_inj_ff ev6]; exact not_not.mp (fun h => hv6 (bne_iff_ne.mpr h))
  rw [obj.Tcb.yield_to.guard (gS := gS) _ s2 M.yld]
  refine tr_bind_same (fun _ _ => tr_ite (fun _ h => h) (fun _ => ?_))
  rw [sched.consumed.guard (gS := gS) s2 (nd2 _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))]
  refine tr_bind_same (fun i8 _ => ?_)
  obtain rfl : csc = L.cscW s2 := by
    rw [eq_of_spec_fd (sched.cur_sc.spec (L := L) s2)] at ecsc; exact (ok_inj_ff ecsc).symm
  rw [sporadic.sufficient.guard (gS := gS) ar s2 a1 _ i8 (M.rh eact)]
  refine tr_bind_same (fun _ _ => tr_ite (fun _ => ?_) (fun _ h => h))
  rw [fastpath.schedulable_here.guard (gS := gS) s2 (L.curW s)
    (nd2 _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (nd2 _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]))
    (nd2 _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD]))
    M.td M.rs M.dt M.cd M.af M.dom M.sc M.inq]
  refine tr_bind_same (fun _ _ => tr_ite (fun _ hk => ?_) (fun _ h => h))
  -- every check passed: the run is accepted
  exfalso
  obtain ⟨_, -, hk⟩ := bind_eq_ok hk
  obtain ⟨_, -, hk⟩ := bind_eq_ok hk
  exact hr (by rw [← ok_inj_ff hk])

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {s s' : S} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {n : U64}

/-- (P2-NBW gen 4) **A declining NBWait run at an alternative, on any guard** holding the prefix words at the entry and
`NbwMidD` at the alternative's post-prefix state (`nbw_ra_dec`, `nbw_ra_decU` and the view's `nbw_decN` are its
instances). -/
theorem nbw_dec_on {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {r0 r : Bool × S × A} (h0 : syscall.handle_nbwait_local st ar s a number n = ok r0)
    (hr0 : r0.1 ≠ true) (h : syscall.handle_nbwait_local st ar s' a number n = ok r) {R W : U64 → Prop}
    (hNd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) ∧ W (L.nodeAt s (L.cpu s) o))
    (hfl : R (core.num.U64.wrapping_add (L.curW s) 3456#u64)) (hnx : R (regA (L.curW s) layout.reg.NEXT_IP))
    (hfi : W (regA (L.curW s) layout.reg.FAULT_IP))
    (hmid : ∀ nx s1 s2 a1,
      obj.Tcb.set_reg st (L.curW s) s' layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →  -- a64: 2#u64->4#u64
      sched.update_timestamp st ar s1 a = ok (s2, a1) → ∃ C sl, NbwMidD (L := L) R s2 (L.curW s) n C sl) :
    syscall.handle_nbwait_local (guard st R W) ar s' a number n = ok r := by
  have hr : r.1 ≠ true := fun e => by
    obtain ⟨b1, z, c⟩ := r
    change b1 = true at e
    subst e
    exact nbw_alt_not_acc hA P Al h0 hr0 h
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have hcur : L.curW s' = L.curW s := by
    unfold LawfulStore.curW; rw [G.node]
    exact G.m _ (P.io.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])).1
  refine syscall.handle_nbwait_local.guardD (gS := guard st R W) ar (fun o h1 h2 => by rw [G.node]; exact hNd o h1 h2)
    (by rw [hcur]; exact hfl) (by rw [hcur]; exact hnx) (by rw [hcur]; exact hfi)
    (fun nx s1 s2 a1 _ e1 e2 => by rw [hcur] at e1 ⊢; exact hmid nx s1 s2 a1 e1 e2) hr h

/-- **`PathSide.read_aligned` from a declining entry**: a run that declines at `s` runs at every alternative `s'`
on the store guarded to aligned reads as on `st`. -/
theorem nbw_ra_dec {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {r0 r : Bool × S × A} (h0 : syscall.handle_nbwait_local st ar s a number n = ok r0)
    (hr0 : r0.1 ≠ true) (h : syscall.handle_nbwait_local st ar s' a number n = ok r) :
    syscall.handle_nbwait_local (guard st (fun b => Aligned b) (fun _ => True)) ar s' a number n = ok r := by
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  obtain ⟨n64, nf⟩ := P.nfit
  have hbt : Aligned (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB) := P.nbt.1
  have hns : Aligned (ntfnScA n) := by unfold Aligned; rw [ntfnScA_val nf]; omega
  refine nbw_dec_on hA P Al h0 hr0 h (fun o h1 h2 => ⟨nodeAt_aligned P.io.np h1 h2, trivial⟩)
    (field_aligned P.io.tA (K := 3456#u64) (by decide) (by decide))
    (P.io.reg (Locks := Locks) (by simp [layout.reg.NEXT_IP])).1.1 trivial (fun nx s1 s2 a1 e1 e2 => ?_)
  obtain ⟨C, sl, M⟩ := io_alt_midD hA P.io Al e1 e2
  exact ⟨C, sl, NbwMidD.ofD (fun o h1 h2 => by rw [G.node]; exact nodeAt_aligned P.io.np h1 h2) M hbt hns⟩

/-- (P2-NBW gen 4) **`nbw_ra_dec` with the reads off the user words** (`AccessIoRaU.io_ra_decU`'s guard). -/
theorem nbw_ra_decU {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64}
    (P : NbwPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks n s)
    (Al : Alt st (IoRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s')
    {a : A} {r0 r : Bool × S × A} (h0 : syscall.handle_nbwait_local st ar s a number n = ok r0)
    (hr0 : r0.1 ≠ true) (h : syscall.handle_nbwait_local st ar s' a number n = ok r) :
    syscall.handle_nbwait_local (guard st (fun b => Aligned b ∧ b ∉ K.user) (fun _ => True)) ar s' a number n =
      ok r := by
  have G : Ag st (IoRS (st := st) K Locks s) s s' := ⟨Al.ksb, Al.cpu, Al.read⟩
  have ra : ∀ {x : U64}, IoRS (st := st) K Locks s x → Aligned x ∧ x ∉ K.user := fun h => ⟨h.1, h.2.1⟩
  obtain ⟨n64, nf⟩ := P.nfit
  have hns : Aligned (ntfnScA n) ∧ ntfnScA n ∉ K.user := by
    have hw : InW n 64 (ntfnScA n) := by rw [InW, ntfnScA_val nf]; omega
    refine ⟨by unfold Aligned; rw [ntfnScA_val nf]; omega, fun hu => ?_⟩
    have e := (P.io.lay.user _ hu).1
    rw [P.nreg _ hw] at e; cases e
  refine nbw_dec_on hA P Al h0 hr0 h (fun o h1 h2 => ⟨ra (P.io.nd (Locks := Locks) o h1 h2).1, trivial⟩)
    (ra (P.io.home (Locks := Locks) (off := 3456#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField])).1)
    (ra (P.io.reg (Locks := Locks) (by simp [layout.reg.NEXT_IP])).1) trivial (fun nx s1 s2 a1 e1 e2 => ?_)
  obtain ⟨C, sl, M⟩ := io_alt_midDU hA P.io Al e1 e2
  exact ⟨C, sl, NbwMidD.ofD (fun o h1 h2 => by rw [G.node]; exact ra (P.io.nd (Locks := Locks) o h1 h2).1) M
    (ra P.nbt) hns⟩

end

end Fl4ProofsA64.P2.PathObl
