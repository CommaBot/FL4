import Fl4ProofsA64.P1.S1aActRecv
import Fl4ProofsA64.P1.S1aActYield
import Fl4ProofsA64.P1.S1aKsbRecv

/-!
P1 (aarch64, A64-P1 Wave-28 slot 4, Phase 2): **`SchedAct` through the whole `Recv` / `NBRecv` / `Wait` / `NBWait` entry**.

* **`RecvS`**: the two named premises **[S]** of `syscall.handle_recv.schedAct` (`S1aActRecv`) at a state: **[S] `hCF`**
  (`cap_fault_recv` keeps `SchedAct`; `handle_fault.schedAct` is not delivered) and **[S] `hRFS`** (`receive_from_sender` keeps
  `SchedAct` and `BlkOK` at the `RecvPre` states; Slot 3's `receive_from_sender.schedAct'` instantiates it).
* **`syscall.syscall.recv.entA`**: `recv.entN`'s premises plus `RecvS` at the decode state and `SchedAct s` give `S1aStepEnt`, `SchedAct` and
  `CurRun` at the exit (`gen.schedAct` with `handle_recv.schedAct` and `finish.schedAct`; the entry prefix keeps `SchedAct` through
  `CurKeep`), as `yield.entA`.

**Why the two `[S]` stay this wave**: discharging them needs `XferOK`/`XferOKA`, `RecvG`, `XG` and Slot 5's `hDonS` at the decode state, and the S1a chain
does not carry the transfer facts (as for Slot 1's `sendE`). `S1aActRecvS` shows the instantiation from Slot 3's and Slot 5's leaves; `recv.entBN`
(`S1aActRecvB`) is the `[S]`-free arm-restricted version.

**Premises**: [P] `P0.ArchTotal`; `recv.entN`'s per-run premise (with its [J] `RunVcpuInv` and the notification states) and `hU`;
`SchedAct s`; [S] `RecvS` (two). New file only.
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

variable (st ar H Cs Ac) in
/-- The two **[S]** premises of `handle_recv.schedAct` at the state `s` (`blk`, `rep` are `handle_recv`'s flags). -/
def RecvS (s : S) (a : A) : Prop :=
  (∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => SchedAct st s' ⦄) ∧
  (∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ H.replies) → H e = some .ep →
    ∀ (s2 : S) (a2 : A) (r : U64), BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s2 →
    CanBlock st H.tcbs Ac s2 (L.curW s) →
    (r ≠ 0#u64 → r ∈ H.replies ∧ (L.mem s2 (rTcbA r) = 0#u64 ∨ L.mem s2 (rTcbA r) = L.curW s)) →
    L.ksb s2 = L.ksb s → ¬ BlockedR (L.mem s2 (stA (L.idleW s2))) →
    L.epState s2 e ≠ 0#u64 → L.epState s2 e ≠ 2#u64 → RecvPre st ar s a (L.curW s) rc s2 → SchedAct st s2 →
    endpoint.receive_from_sender st ar s2 a2 (L.curW s) e r ⦃ s' _ => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs
      H.ntfns H.scBits Ac s' ∧ SchedAct st s' ⦄)

set_option maxHeartbeats 16000000 in
/-- **The `Recv` / `NBRecv` / `Wait` / `NBWait` entry keeps `SchedAct` and gives `CurRun` at the exit**, beside `S1aStepEnt`
(module docstring). -/
theorem syscall.syscall.recv.entA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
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
            RecvS st H Cs Ac ar s2 a2 ⦄ ⦄ ⦄ ⦄)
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
      syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ∧ RecvS st H Cs Ac ar s2 a2) ∧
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
    syscall.handle_recv.schedAct hA (fun n hn => hn) s2 a2 blk rep D2.ch.blk hsa hc hlk h3 hRV hvm hRS.1 hRS.2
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
