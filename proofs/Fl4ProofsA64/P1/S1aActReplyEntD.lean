import Fl4ProofsA64.P1.S1aActReplyEntA
import Fl4ProofsA64.P1.S1aKsbGen

/-!
P1 (aarch64, W30 slot 2): **the `.entD` form of the `ReplyRecv` entry on a Reply cap** (the chain with `DelIn` at the exit).

* **`syscall.syscall.replyRecv.entD`**: `replyRecv.entCA`'s `S1aStepEnt`, `SchedAct`, `CurRun`, [J] `RunVcpuInv` and
  `∃ Ac' Ub', Ub' ⊆ Ub ∧ S1aChainD …` at the exit (`syscall.syscall.gen.chainKD` over `replyRecv.chainDK`; W30 slot 1's S1aKsbGen).

Premises: those of `replyRecv.entCA`: [P] `P0.ArchTotal`; **[S] `TlcHook`**. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

set_option maxHeartbeats 16000000 in
/-- **The `ReplyRecv`-class entry with the chain at the exit, on a Reply cap** (module docstring). -/
theorem syscall.syscall.replyRecv.entD (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {rg : U64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysReplyRecv ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendRecv ∧ rg = layout.reg.NBSEND_RECV_DEST ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBSendWait ∧ rg = layout.reg.REPLY ∧ blk = true ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) (hTL : TlcHook st ar H Cs Ac)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            (RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ∧ RrQS st ar (Cs := Cs) H U rg s2 a2) ⦄ ⦄ ⦄ ⦄)
    (hKD : ∀ {Ub2 : Set U64} {s2 : S} {a2 : A} {cptr : U64}, CD Ub2 s2 →
      obj.Tcb.reg st (L.curW s2) s2 rg = ok cptr → KDc Ub2 s2 a2 cptr false false true true) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ∧ RunVcpuInv st H.tcbs s') ∧
        ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧
          S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX := by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysReplyRecv, fl4_abi.syscall.SysNBSendRecv, fl4_abi.syscall.SysNBSendWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]
  have hpre' : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            RrQ st ar H Cs OS U Ac extra slot rg blk rep s2 a2 ⦄ ⦄ ⦄ ⦄ :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        exact ⟨hr.1, hr.2.1⟩⟩
  refine WP.spec_mono (WP.spec_and (syscall.syscall.replyRecv.entCA hA a hnum D Pz hU hs hTL hpre hKD)
    (syscall.syscall.gen.chainKD hA a hmm D Pz hpre'
      (fun hQ D2 => syscall.dispatch_syscall.replyRecv.chainDK hA _ hnum D2 hQ))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', hs', c, -⟩ := h
    exact ⟨⟨h1, h2, h3, h4⟩, Ac', Ub', hs', c⟩

end Fl4ProofsA64.P1.W7.R.ST
