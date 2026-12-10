import Fl4ProofsA64.P1.S1aActRecvEnt
import Fl4ProofsA64.P1.S1aActRecvN

/-!
P1 (aarch64, A64-P1 Wave-28 slot 4, Phase 2): **`syscall.syscall.recv.entBN`**, the arm-restricted `Recv` entry with **no `[S]`**: `recv.entA`
with `RecvS` replaced by the per-run arm conditions `RecvN` (`handle_recv.schedActN`, `S1aActRecvN`): the looked-up cap is a receive
endpoint or notification cap, the reply cap (when used) is a Reply cap, a bound notification is bound to the caller, and the endpoint has
no waiting sender at the `RecvPre` states. It covers the blocking arm (`wait_for_sender`) and the notification arm (`receive_signal`), not
a waiting sender or a fault (`recv.entA` covers those with two `[S]`: `XferOK` is not on the S1a chain).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

variable (st H ar) in
/-- The per-run arm conditions of `handle_recv.schedActN` at the state `s`. -/
def RecvN (s : S) (a : A) : Prop :=
  (∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ c, r = .Ok c ∧ RecvArm c ⦄) ∧
  (∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ q g, r = .Ok (.Reply q g) ⦄) ∧
  (∀ p, obj.Ntfn.bound_tcb st p s ⦃ bd => bd = 0#u64 ∨ bd = L.curW s ⦄) ∧
  (∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ H.replies) → H e = some .ep →
    ∀ s2 : S, RecvPre st ar s a (L.curW s) rc s2 → L.epState s2 e = 0#u64 ∨ L.epState s2 e = 2#u64)

set_option maxHeartbeats 16000000 in
/-- **The arm-restricted `Recv` / `NBRecv` / `Wait` / `NBWait` entry, with no `[S]`** (module docstring). -/
theorem syscall.syscall.recv.entBN (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ∧
            RecvN st H ar s2 a2 ⦄ ⦄ ⦄ ⦄)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hs : SchedAct st s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ := by
  have hpre' : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄ :=
    WP.spec_mono hpre fun _ hn => WP.spec_mono hn fun _ h1 => WP.spec_mono h1 fun _ hf =>
      ⟨hf.1, WP.spec_mono hf.2 fun r hr => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair] at hr ⊢
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := hr
        exact ⟨b1, b2, b3, b4, b5, b6, b7⟩⟩
  have hP := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => (SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
      L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
      RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ∧ RecvN st H ar s2 a2) ∧
      SchedAct st s2)
    (fun _ _ _ Pz2 _ k hq => ⟨⟨Pz2, hq⟩, SchedAct.ofCurKeep hs k⟩)
    hpre
  refine WP.spec_mono (WP.spec_and (syscall.syscall.recv.entN hA a hnum D Pz hpre' hU)
    (syscall.syscall.gen.schedAct hA a (by
      rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait,
          fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX])
      D Pz hP (fun {Ub2 s2 a2} hQ hsa D2 => ?_) (fun D3 hRV3 hsa3 => syscall.finish.schedAct hA _ D3 hRV3 hsa3))) fun r h => by
    obtain ⟨x, y, z⟩ := r
    simp only [WP.uncurry'_pair] at h ⊢
    exact h
  obtain ⟨Pz2, hc, hrun, h3, hRV, hvm, hhi, hRS⟩ := hQ
  have hcO : L.curW s2 ∈ OS := by
    have := D2.I.ts _ hc.mem 0#u64 (by simp)
    rwa [slotIdx0] at this
  have hlk : ∀ cptr, cspace.lookup_cap st s2 (L.curW s2) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H H.replies H.ntfns c ⦄ :=
    fun cptr => WP.spec_mono (cspace.lookup_cap.os (s := s2) Pz2.ty hcO cptr) fun r hr c e => by
      obtain ⟨x, -, -, ht⟩ := hr c e
      exact ht
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  step with obj.Tcb.reg.spec as ⟨reply⟩
  have hSA : syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => SchedAct st s3 ⦄ :=
    syscall.handle_recv.schedActN hA (fun n hn => hn) s2 a2 blk rep D2.ch.blk hsa hc hlk h3 hRV hvm hRS.1 hRS.2.1 hRS.2.2.1 hRS.2.2.2
  have key : syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 a3 => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ∧
      SchedAct st s3 ⦄ :=
    WP.spec_mono (WP.spec_and (WP.spec_and (syscall.handle_recv.chainDK hA a2 blk rep D2 Pz2 hc hrun h3 hRV hvm) hhi) hSA)
      fun r h => by
        obtain ⟨s3, a3⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact ⟨h.1.1, h.1.2, h.2⟩
  rcases hnum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
      fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait]
    exact key

end Fl4ProofsA64.P1.W7.R.ST
