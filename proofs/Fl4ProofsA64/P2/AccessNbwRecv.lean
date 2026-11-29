-- GENERATED from Fl4Proofs/P2/AccessNbwRecv.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: guarded-store lemmas for the NBWait receive (line P2-NBW)

`syscall.handle_nbwait_local` runs `handle_recv false false` only after its own checks at the same state found
the capability register naming `Notification n _ _ true` (receive rights) with `n` unbound or bound to the
caller, `Ntfn.sc n = 0` and the caller's SC the current one. That run is narrow:

* `cspace.lookup_cap.guardM`: `lookup_cap` over the masked walk (`AccessIoWalk`'s `lookup_slot.guardM` and the
  found slot's two words);
* `handle_recv_nbw_eq`: on any store, `handle_recv … false false` is `receive_signal … t n false` when the current
  thread is `t`, its `CAP` lookup finds `Notification n _ _ true` and `n` is unbound or bound to `t`;
* `nbw_x2`: after the receive's two writes (the caller's `BADGE`, `n`'s `TAIL_STATE`) the caller's `SC`, `n`'s
  `SC` and the node's `CUR_SC` are kept;
* `notification.receive_signal.guard_nb`: the non-blocking receive on the guarded store is the real one, given
  `n`'s `TAIL_STATE` / `BADGE` / `SC`, the caller's `BADGE` and `SC`, the node's `CUR_SC`
  (`maybe_donate_sched_context` donates nothing: `n` has no SC; the sporadic unblock is skipped: the caller's SC
  is the current one);
* `receive_signal_nb_wr`: the real non-blocking receive writes only the caller's `BADGE` and `n`'s
  `TAIL_STATE`, and returns the Arch value unchanged;
* `syscall.handle_recv.guard_nbw`: `handle_recv … false false` on the guarded store is the real
  `receive_signal`.

Premises: none (the hypotheses are run-relative words, discharged at the path's entry).

AArch64 copy (P2-A64NB gen 2, `xtask/scripts/port_p2_a64.py`): x86_64 `FootTimerFireQ`'s notification
leaves are AArch64 `AccessVcpu`'s `obj.Ntfn.state.guard` and `AccessLeaf`'s `tail_state.guard`.
-/
import Fl4ProofsA64.P2.AccessIoPath  -- a64: x86_64 P2.AccessIoLP
import Fl4ProofsA64.P2.NbwDonate  -- a64: x86_64 P2.FootTimerFireW
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

/-- `Sc` inequality of a value with itself. -/
theorem sc_ne_self (c : U64) :
    core.cmp.PartialEq.ne.trait_default obj.Sc.Insts.CoreCmpPartialEqSc c c = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [obj.Sc.Insts.CoreCmpPartialEqSc.eq]

theorem epTSA_ntfn (n : U64) : epTSA n = core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE := by
  unfold epTSA; rw [ntfn_ts_eq]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`handle_recv … false false` on a notification the caller may receive on** is `receive_signal`, on any
store. -/
theorem handle_recv_nbw_eq {A : Type} (M : machine.Store S) (ar : machine.Arch A) (X : S) (a : A)
    {t n cptr bd x : U64} {g : Bool}
    (et : sched.cur_thread M X = ok t) (ecp : obj.Tcb.reg M t X layout.reg.CAP = ok cptr)
    (ecap : cspace.lookup_cap M X t cptr = ok (.Ok (.Notification n x g true)))
    (ebd : obj.Ntfn.bound_tcb M n X = ok bd) (hbd : bd = 0#u64 ∨ bd = t) :
    syscall.handle_recv M ar X a false false = notification.receive_signal M ar X a t n false := by
  unfold syscall.handle_recv
  rw [et]; simp only [bind_ok]
  rw [ecp]; simp only [bind_ok]
  rw [ecap]; simp only [bind_ok]
  rw [ebd]; simp only [bind_ok, ↓reduceIte]
  rcases hbd with h | h
  · rw [h]; simp
  · rw [h]
    by_cases h0 : t = 0#u64
    · rw [h0]; simp
    · simp [h0]

/-- The caller's `SC`, `n`'s `SC` and the node's `CUR_SC` after the receive's two writes. -/
theorem nbw_x2 {X : S} {t n b v : U64} (aBg : Aligned (regA t layout.reg.BADGE)) (aTs : Aligned (epTSA n))
    (hD : ∀ w, (w = scA t ∨ w = ntfnScA n ∨ w = L.nodeAt X (L.cpu X) layout.node.CUR_SC) →
      Aligned w ∧ w ≠ regA t layout.reg.BADGE ∧ w ≠ epTSA n)
    (hsc : L.mem X (scA t) = L.cscW X) (hn0 : L.mem X (ntfnScA n) = 0#u64) :
    L.nodeAt (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v)
        (L.cpu (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v)) layout.node.CUR_SC =
      L.nodeAt X (L.cpu X) layout.node.CUR_SC ∧
    L.mem (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v) (scA t) =
      L.cscW (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v) ∧
    L.mem (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v) (ntfnScA n) = 0#u64 := by
  have keep : ∀ w, (w = scA t ∨ w = ntfnScA n ∨ w = L.nodeAt X (L.cpu X) layout.node.CUR_SC) →
      L.mem (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v) w = L.mem X w := by
    intro w hw
    obtain ⟨h0, h1, h2⟩ := hD w hw
    rw [mem_wr_ne' aTs h0 (Ne.symm h2), mem_wr_ne' aBg h0 (Ne.symm h1)]
  have hn : L.nodeAt (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v)
      (L.cpu (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v)) layout.node.CUR_SC =
      L.nodeAt X (L.cpu X) layout.node.CUR_SC := by
    rw [LawfulStore.cpu_wr, LawfulStore.cpu_wr]
    exact nodeAt_of_ksb (by rw [L.ksb_wr, L.ksb_wr]) _ _
  refine ⟨hn, ?_, by rw [keep _ (Or.inr (Or.inl rfl))]; exact hn0⟩
  have hc : L.cscW (L.wr (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) v) = L.cscW X := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [hn]; exact keep _ (Or.inr (Or.inr rfl))
  rw [hc, keep _ (Or.inl rfl)]; exact hsc

/-- `maybe_donate_sched_context` with `n`'s SC null donates nothing. -/
theorem maybe_donate_nd_st {A : Type} (ar : machine.Arch A) (X : S) (a : A) (t n : U64)
    (hn : L.mem X (ntfnScA n) = 0#u64) :
    notification.maybe_donate_sched_context st ar X a t n = ok (X, a) := by
  unfold notification.maybe_donate_sched_context
  rw [tcb_sc_ok]
  simp only [bind_ok]
  by_cases h0 : L.mem X (scA t) = 0#u64
  · rw [if_pos h0, eq_of_spec_fd (obj.Ntfn.sc.val (L := L) X n), hn]
    simp only [bind_ok, eq_of_spec_fd (obj.Sc.is_null.spec 0#u64), decide_true, ↓reduceIte]
  · rw [if_neg h0]

/-- **The real non-blocking receive writes only the caller's `BADGE` and `n`'s `TAIL_STATE`.** -/
theorem receive_signal_nb_wr {A : Type} (ar : machine.Arch A) {X X' : S} {a a' : A} {t n : U64}
    (aBg : Aligned (regA t layout.reg.BADGE)) (aTs : Aligned (epTSA n))
    (hD : ∀ w, (w = scA t ∨ w = ntfnScA n ∨ w = L.nodeAt X (L.cpu X) layout.node.CUR_SC) →
      Aligned w ∧ w ≠ regA t layout.reg.BADGE ∧ w ≠ epTSA n)
    (hsc : L.mem X (scA t) = L.cscW X) (hn0 : L.mem X (ntfnScA n) = 0#u64)
    (h : notification.receive_signal st ar X a t n false = ok (X', a')) :
    a' = a ∧ WritesIn st X X' (fun b => b = regA t layout.reg.BADGE ∨ b = epTSA n) := by
  have w1 : ∀ v, WritesIn st X (L.wr X (regA t layout.reg.BADGE) v)
      (fun b => b = regA t layout.reg.BADGE ∨ b = epTSA n) :=
    fun v => (writesIn_wr aBg).mono fun b hb => Or.inl hb
  unfold notification.receive_signal at h
  obtain ⟨v, -, h⟩ := bind_eq_ok h
  by_cases h1 : v = obj.NTFN_IDLE
  · rw [if_pos h1] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [set_reg_ok'] at h; simp only [bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff h).symm
    exact ⟨rfl, w1 _⟩
  rw [if_neg h1] at h
  by_cases h2 : v = obj.NTFN_WAITING
  · rw [if_pos h2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [set_reg_ok'] at h; simp only [bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff h).symm
    exact ⟨rfl, w1 _⟩
  rw [if_neg h2] at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  rw [set_reg_ok'] at h; simp only [bind_ok] at h
  obtain ⟨X2, e2, h⟩ := bind_eq_ok h
  have e2' := post_of_ok (obj.Ntfn.set_state.val (L := L) (L.wr X (regA t layout.reg.BADGE) b) n obj.NTFN_IDLE) e2
  obtain ⟨-, hsc2, hn2⟩ := nbw_x2 (b := b) (v := (L.mem (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) &&& ~~~3#u64) |||
    (obj.NTFN_IDLE &&& 3#u64)) aBg aTs hD hsc hn0
  rw [← e2'] at hsc2 hn2
  rw [maybe_donate_nd_st ar X2 a t n hn2] at h
  simp only [bind_ok] at h
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  rw [tcb_sc_ok, eq_of_spec_fd (sched.cur_sc.spec (L := L) X2)] at h
  simp only [bind_ok] at h
  rw [hsc2, show L.mem X2 (L.nodeA X2 layout.node.CUR_SC) = L.cscW X2 from rfl, sc_ne_self] at h
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj_ff h).symm
  refine ⟨rfl, (w1 b).trans1 ?_⟩
  rw [e2']
  exact (writesIn_wr aTs).mono fun b' hb' => Or.inr hb'

variable {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]

/-- **`lookup_cap`** (masked walk): the CTable root slot, the walk, and the found slot's two words. -/
theorem cspace.lookup_cap.guardM {s : S} {t cptr sl : U64}
    {res : core.result.Result capability.Cap error.Exc} (C : U64 → U64 → Prop)
    (hsl : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl)
    (hR0 : R sl) (hR8 : R (core.num.U64.wrapping_add sl 8#u64))
    (hRc : WalkRc (st := st) R s C) (hcl : WalkCl (st := st) s C)
    (hroot : ∀ p r gs g, obj.Slot.cap st sl s = ok (.CNode p r gs g) → C p r)
    (hRf : ∀ x, cspace.lookup_slot st s t cptr = ok (.Ok x) → R x.slot ∧ R (core.num.U64.wrapping_add x.slot 8#u64))
    (h : cspace.lookup_cap st s t cptr = ok res) :
    cspace.lookup_cap gS s t cptr = ok res := by
  unfold cspace.lookup_cap at h ⊢
  obtain ⟨r, er, h⟩ := bind_eq_ok h
  rw [cspace.lookup_slot.guardM C hsl hR0 hR8 hRc hcl hroot (fun x hx => hRf x (hx ▸ er)) er]
  simp only [bind_ok]
  cases r with
  | Ok r1 =>
    obtain ⟨h0, h8⟩ := hRf r1 er
    dsimp only at h ⊢
    rw [obj.Slot.cap.guard _ s h0 h8]; exact h
  | Err lf => exact h

/-- **The non-blocking receive on the guarded store is the real one** (module docstring). -/
theorem notification.receive_signal.guard_nb {A : Type} (ar : machine.Arch A) (X : S) (a : A) (t n : U64)
    (rts : R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (wts : W (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (rbg : R (core.num.U64.wrapping_add n layout.ntfn.BADGE)) (wbr : W (regA t layout.reg.BADGE))
    (rsc : R (scA t)) (rns : R (ntfnScA n)) (rcs : R (L.nodeAt X (L.cpu X) layout.node.CUR_SC))
    (aBg : Aligned (regA t layout.reg.BADGE)) (aTs : Aligned (epTSA n))
    (hD : ∀ w, (w = scA t ∨ w = ntfnScA n ∨ w = L.nodeAt X (L.cpu X) layout.node.CUR_SC) →
      Aligned w ∧ w ≠ regA t layout.reg.BADGE ∧ w ≠ epTSA n)
    (hsc : L.mem X (scA t) = L.cscW X) (hn0 : L.mem X (ntfnScA n) = 0#u64) :
    notification.receive_signal gS ar X a t n false = notification.receive_signal st ar X a t n false := by
  unfold notification.receive_signal
  rw [obj.Ntfn.state.guard (gS := gS) n X rts]  -- a64: x86_64 `FootTimerFireQ` `state.guardQ`
  refine bind_guard_congr rfl fun v _ => ?_
  by_cases h1 : v = obj.NTFN_IDLE
  · rw [if_pos h1, if_pos h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [obj.Tcb.set_reg.guard t X _ _ wbr]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : v = obj.NTFN_WAITING
  · rw [if_pos h2, if_pos h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [obj.Tcb.set_reg.guard t X _ _ wbr]
  rw [if_neg h2, if_neg h2, obj.Ntfn.badge.guard n X rbg]
  refine bind_guard_congr rfl fun b _ => ?_
  rw [obj.Tcb.set_reg.guard t X _ _ wbr]
  refine bind_guard_congr rfl fun X1 e1 => ?_
  rw [set_reg_ok'] at e1
  obtain rfl := ok_inj_ff e1
  have hss : obj.Ntfn.set_state gS n (L.wr X (regA t layout.reg.BADGE) b) obj.NTFN_IDLE =
      obj.Ntfn.set_state st n (L.wr X (regA t layout.reg.BADGE) b) obj.NTFN_IDLE := by
    unfold obj.Ntfn.set_state obj.Ntfn.tail  -- a64: x86_64 `FootTimerFireQ` `Ntfn.tail.guard`
    rw [obj.Ntfn.tail_state.guard (gS := gS) n _ rts]
    refine bind_guard_congr rfl fun _ _ => ?_
    simp only [lift, bind_ok]
    rw [obj.Ntfn.set_tail_state.guard n _ _ wts]
  rw [hss]
  refine bind_guard_congr rfl fun X2 e2 => ?_
  have e2' := post_of_ok (obj.Ntfn.set_state.val (L := L) (L.wr X (regA t layout.reg.BADGE) b) n obj.NTFN_IDLE) e2
  obtain ⟨hcs, hsc2, hn2⟩ := nbw_x2 (b := b) (v := (L.mem (L.wr X (regA t layout.reg.BADGE) b) (epTSA n) &&& ~~~3#u64) |||
    (obj.NTFN_IDLE &&& 3#u64)) aBg aTs hD hsc hn0
  rw [← e2'] at hcs hsc2 hn2
  obtain ⟨hg, hs⟩ := Fl4ProofsA64.P2.notification.maybe_donate_sched_context.guard_ndN (gS := gS) ar X2 a t n rsc
    (fun _ => rns) (fun _ => hn2)
  rw [hg, hs]
  simp only [bind_ok]
  try simp only [uncurry_apply_pair]
  try dsimp only
  have rcs2 : R (L.nodeAt X2 (L.cpu X2) layout.node.CUR_SC) := by rw [hcs]; exact rcs
  rw [obj.Tcb.sc.guard t X2 rsc, sched.cur_sc.guard X2 rcs2, tcb_sc_ok,
    eq_of_spec_fd (sched.cur_sc.spec (L := L) X2)]
  simp only [bind_ok]
  rw [hsc2, show L.mem X2 (L.nodeA X2 layout.node.CUR_SC) = L.cscW X2 from rfl, sc_ne_self]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- **`handle_recv … false false` on the guarded store is the real `receive_signal`**: the current thread's
`CAP` register and lookup (as `lookup_cap.guardM`), `n`'s `BOUND_TCB`, and the receive's words. -/
theorem syscall.handle_recv.guard_nbw {A : Type} (ar : machine.Arch A) (X : S) (a : A) {t n x : U64} {g : Bool}
    {sl : U64} (C : U64 → U64 → Prop)
    (hct : R (L.nodeAt X (L.cpu X) layout.node.CUR_THREAD)) (et : L.curW X = t)
    (rcap : R (regA t layout.reg.CAP))
    (hsl : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl)
    (hR0 : R sl) (hR8 : R (core.num.U64.wrapping_add sl 8#u64))
    (hRc : WalkRc (st := st) R X C) (hcl : WalkCl (st := st) X C)
    (hroot : ∀ p r gs g, obj.Slot.cap st sl X = ok (.CNode p r gs g) → C p r)
    (hRf : ∀ y, cspace.lookup_slot st X t (L.mem X (regA t layout.reg.CAP)) = ok (.Ok y) →
      R y.slot ∧ R (core.num.U64.wrapping_add y.slot 8#u64))
    (ecap : cspace.lookup_cap st X t (L.mem X (regA t layout.reg.CAP)) = ok (.Ok (.Notification n x g true)))
    (rbt : R (core.num.U64.wrapping_add n layout.ntfn.BOUND_TCB))
    (hbd : L.mem X (ntfnBtA n) = 0#u64 ∨ L.mem X (ntfnBtA n) = t)
    (rts : R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (wts : W (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))
    (rbg : R (core.num.U64.wrapping_add n layout.ntfn.BADGE)) (wbr : W (regA t layout.reg.BADGE))
    (rsc : R (scA t)) (rns : R (ntfnScA n)) (rcs : R (L.nodeAt X (L.cpu X) layout.node.CUR_SC))
    (aBg : Aligned (regA t layout.reg.BADGE)) (aTs : Aligned (epTSA n))
    (hD : ∀ w, (w = scA t ∨ w = ntfnScA n ∨ w = L.nodeAt X (L.cpu X) layout.node.CUR_SC) →
      Aligned w ∧ w ≠ regA t layout.reg.BADGE ∧ w ≠ epTSA n)
    (hsc : L.mem X (scA t) = L.cscW X) (hn0 : L.mem X (ntfnScA n) = 0#u64) :
    syscall.handle_recv gS ar X a false false = notification.receive_signal st ar X a t n false := by
  have et' : sched.cur_thread gS X = ok t := by
    rw [sched.cur_thread.guard X hct, cur_thread_ok, et]
  have ecp : obj.Tcb.reg gS t X layout.reg.CAP = ok (L.mem X (regA t layout.reg.CAP)) := by
    rw [obj.Tcb.reg.guard t X _ rcap, reg_ok]
  have ebd : obj.Ntfn.bound_tcb gS n X = ok (L.mem X (ntfnBtA n)) := by
    rw [obj.Ntfn.bound_tcb.guard n X rbt, eq_of_spec_fd (obj.Ntfn.bound_tcb.val (L := L) X n)]
  rw [handle_recv_nbw_eq gS ar X a et' ecp (cspace.lookup_cap.guardM C hsl hR0 hR8 hRc hcl hroot hRf ecap) ebd hbd]
  exact notification.receive_signal.guard_nb ar X a t n rts wts rbg wbr rsc rns rcs aBg aTs hD hsc hn0

end

end Fl4ProofsA64.P2.PathObl
