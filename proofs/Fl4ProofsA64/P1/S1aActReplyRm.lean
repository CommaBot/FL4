import Fl4ProofsA64.P1.S1aActFault
import Fl4ProofsA64.P1.S1aActDon

/-!
P1 (aarch64, W30 slot 2): **`reply_remove` keeps `PC`, so `do_reply_transfer` keeps `SchedAct` with no `[S] hRR`.**

`ipc.reply_pop.blkP` / `ipc.reply_remove.blkP` (QueueReplyPop, Rule R) take three hooks over a predicate `P`; for
`P := PC st t0` (`SchedAct ∧ CurNeW`) they are:

* **`PC.wr`** (`PWr`): a write to a word of `Ω` (reply `PREV`/`NEXT`/`TCB` words, SC `REPLY` words) is outside every TCB
  and node, so the five key words of `SchedAct` and the action / current / idle words are kept (`SchedAct.wrOut`).
* **`PC.don`** (`PDon`): the donation to a thread other than idle, by `schedcontext.donate.schedActP` with the idle thread
  as the witness `c`.
* **`PC.unl`** (`PUnl`): `reply_unlink` = a write of `Ω` then `sched.set_thread_state` (`PC.wr`, then
  `sched.set_thread_state.schedAct` / `.keys`).

* **`ipc.reply_remove.pc`**: `Pres (PC st t0) Prod.fst (ipc.reply_remove …)`, exactly the hook `hRR` of
  `ipc.do_reply_transfer.bxiP`.
* **`ipc.do_reply_transfer.schedActR`**: `ipc.do_reply_transfer.schedAct'` (S1aActFault) with the `[S] hRR` premise discharged.

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` (as `reply_remove.blk`); the same `E`, `tmoAny`, `userOK`, `rvAt` as
`ipc.do_reply_transfer.schedAct'`. No `[S]`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {U : Set U64} {P3Ok : S → Prop}

/-- **A write to a word of `Ω` keeps `PC`** (hook `hW` of `reply_pop.blkP` / `reply_remove.blkP`). -/
theorem PC.wr (t0 : U64) : PWr st T Cs Ω H (PC st t0) := by
  intro s1 b v ⟨Q, R, h⟩ hb hP
  have ho := h.omega b hb
  have hN := h.nodes _ h.cur
  have hn : ∀ o : U64, o.val < 4288 → L.nodeAt s1 (L.cpu s1) o ≠ b := fun o ho' e => by
    have hv := nodeAt_val hN ho'
    rw [e] at hv
    rcases ho.2.2 _ h.cur with h' | h' <;> omega
  have nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem (L.wr s1 b v) (L.nodeAt s1 (L.cpu s1) o) = L.mem s1 (L.nodeAt s1 (L.cpu s1) o) := fun o ho' h8 =>
    L.mem_wr_ne ho.1 (nodeAt_aligned hN ho' h8) (fun e => hn o ho' (UScalar.eq_of_val_eq e.symm))
  have ea : L.actionW (L.wr s1 b v) = L.actionW s1 := by
    unfold LawfulStore.actionW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [act_val]; omega) (by rw [act_val])
  have ec : L.curW (L.wr s1 b v) = L.curW s1 := by
    unfold LawfulStore.curW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [curth0]; omega) (by rw [curth0])
  have ei : L.idleW (L.wr s1 b v) = L.idleW s1 := by
    unfold LawfulStore.idleW
    simp only [LawfulStore.cpu_wr, nodeAt_wr]
    exact nd _ (by rw [idle8]; omega) (by rw [idle8])
  exact ⟨SchedAct.wrOut (Cs := Cs) hP.1 h.tcbs h.curT hN h.cur ho, hP.2.of_frames (Or.inl ea) ec ei⟩

/-- **The donation to a non-idle thread keeps `PC`** (hook `hDon`; the witness `c` of `donate.schedActP` is the idle thread). -/
theorem PC.don {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (t0 : U64) :
    PDon st T Cs Ω H Sg Rp Scs Nt Z Ac ar (PC st t0) := by
  intro s1 a1 sc dst hb hsc hdst hrv hdi hP Q hq
  refine WP.spec_and hq (WP.spec_mono (schedcontext.donate.schedActP hA s1 a1 sc dst (L.idleW s1) hb hsc hdst
    hb.1.choose_spec.choose_spec.idleT hdi.symm hrv hP.1) ?_)
  rintro ⟨s', a'⟩ hh
  try simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨hs', ec, ei, ea⟩ := hh
  exact ⟨hs', hP.2.of_frames ea ec ei⟩

/-- **`reply_unlink` keeps `PC`** (hook `hUL`): a write of `Ω`, then `set_thread_state`. -/
theorem PC.unl (t0 r t : U64) : PUnl st T Cs Ω H Sg Rp Scs Nt Z Ac r t (PC st t0) := by
  intro s1 hb hr ht e1 e2 hP _ hq
  refine WP.spec_and hq ?_
  obtain ⟨⟨Qs, R, h0⟩, hB, hX, hS, hSg⟩ := hb
  unfold ipc.reply_unlink
  refine WP.spec_bind (obj.Reply.set_tcb.spec s1 r 0#u64) fun s2 e => ?_
  subst e
  have hrΩ := hSg.sub _ (hX.1.tcbW hr)
  obtain ⟨h2, -⟩ := wr_omega (v := 0#u64) h0 hrΩ
  have hP2 := PC.wr (st := st) (T := T) (Cs := Cs) (Ω := Ω) (H := H) t0 s1 (rTcbA r) 0#u64 ⟨Qs, R, h0⟩ hrΩ hP
  exact WP.spec_mono (WP.spec_and (sched.set_thread_state.schedAct _ t _ h2 ht hP2.1)
    (sched.set_thread_state.keys _ t _ h2 ht)) fun _ hh => ⟨hh.1, hP2.2.of_frames hh.2.1 hh.2.2.1 hh.2.2.2⟩

/-- **`reply_remove` keeps `PC`** (the hook `hRR` of `ipc.do_reply_transfer.bxiP`, no premise). -/
theorem ipc.reply_remove.pc {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (t0 : U64) (s : S) (a : A)
    (r t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hr : r ∈ Rp) (ht : t ∈ T) (hrt : L.mem s (rTcbA r) = t)
    (hst : L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY) (hRV : RunVcpuInv st T s) (hP : PC st t0 s) :
    Pres (PC st t0) Prod.fst (ipc.reply_remove st ar s a r t) := fun Q hq =>
  WP.spec_and hq (WP.spec_mono (ipc.reply_remove.blkP (Es := ∅) hA s a r t h hr ht hrt hst hRV (PC st t0) hP (PC.wr t0)
    (PC.don hA t0) (PC.unl t0 r t)) fun _ hh => hh.2)

/-- **`do_reply_transfer` keeps `SchedAct` and `BXI`, no `[S]` premise**: `ipc.do_reply_transfer.schedAct'` with `hRR`
discharged by `ipc.reply_remove.pc`. -/
theorem ipc.do_reply_transfer.schedActR {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (E : XferHyps st T Cs Ω H Sg Rp Scs Nt Z U P3Ok)
    (tmoAny : ∀ (Ac : Set U64) (s : S) (t : U64), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s → t ∈ T →
      obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER ⦃ sl => obj.Slot.cap st sl s ⦃ c => CapTyped H Rp Nt c ⦄ ⦄)
    (userOK : ∀ (Ac : Set U64) (s : S), BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s → UserOK st T Cs Ω H U s)
    (rvAt : ∀ (Ac : Set U64) (s : S), XG st T Cs Ω H Sg Scs Z P3Ok s → BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s →
      RunVcpuInv st T s)
    (s : S) (a : A) (ct r : U64) (grant : Bool) (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hr : r ∈ Rp)
    (hct : ct ∈ T) (hG : XG st T Cs Ω H Sg Scs Z P3Ok s) (hs : SchedAct st s) :
    ipc.do_reply_transfer st ar s a ct r grant ⦃ s' _ => BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ SchedAct st s' ⦄ :=
  ipc.do_reply_transfer.schedAct' hA E tmoAny userOK rvAt s a ct r grant h hr hct hG hs
    fun s1 a1 r1 i1 hb hr1 hi1 hrt hst hrv hp => ipc.reply_remove.pc hA _ s1 a1 r1 i1 hb hr1 hi1 hrt hst hrv hp

end

end Fl4ProofsA64.P1
