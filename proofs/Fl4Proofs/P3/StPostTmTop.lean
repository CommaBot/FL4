/-
P3 (line stpost, generation 6): **the accepted `TCB_SetTimer` entry beside the gate at stable
ghosts** (StPostIoTop's route for `localtimer.handle_set_timer_local`).

`handle_set_timer_local … n target` (fl4-sync's `local_set_timer`) is, where it returns `true`, the
general entry (P1 `set_timer_local_same`): `FAULT_IP`, `budget_ok`, `dispatch_syscall`'s invoking
arm for `SysCall` (`handle_invocation true true true false cptr`, `after_invocation`), `finish`. The
general invocation decodes any cap at any label; the local entry runs only where, at the dispatch
state, the `CAP` register names fl4-sync's `Thread target` slot and the message label is
`TCBSetTimer`. So:

* `P1.set_timer_local_acc`: an accepted run has number `SysCall`, and at the general entry's
  dispatch state (after its `FAULT_IP` write and passing `budget_ok`) the current thread is
  unchanged, the `CAP` lookup finds the slot of fl4-sync's contract (`hL`, carried from the entry
  state by `lookup_slot_keep` / `found_cap_keep`: the prefix misses the CSpace words), the message
  info's label is `TCBSetTimer` (the `MSG_INFO` register is not `FAULT_IP`: the message-info
  register survives the prefix, `reg_keepK`), and `remote_tcb_stall` of the target stalls nothing
  (the target's affinity word is this core's, `stall_none`).
* `handle_invocation_threadTmJSt`: `handle_invocation call true don false cptr` at `J` with the
  found `Thread p` cap and the label `TCBSetTimer`: `refinesMXPF` (StPostInv) at `X := JStabM Z H Cs`,
  `XP := False`; fault by `faultHypJZGSt`, tails by StPostIoLeaf's `flTailJSt` / `replyFailJSt`; the
  decode by `tcb_canon` / `XCapP.lbl_congr` to the canonical label, `xcapP_of_tcb` of StPostTmLeaf's
  `tcb_set_timerJSt` (the truncated error and the timer insert), `MR` by `XCapP.mrG` with
  `MKD.decode_thread_nonins` / `perfF_tcbN`. Never preempted (`thread_noPre_of`).
* `dispatch_threadTmJSt`, `kernel_entry_tmSt` (handle_syscall_old, StPostIoTop's `kernel_entry_ioSt`
  shape) given `htm` (the dispatch-state facts above).
* **`kernel_entry_tm_localSt17`**: from `JReachU17` and given `JAtZ Z H Cs` (with `VxE Z`), under
  U29T's syscall-clause inputs that this route reads (`hct`, `hn : NativeSys n c`, `hflag`,
  `hFin : KFinAtR13`, fl4-sync's contract `SetTimerFound`; not `hK` / `hDL`), an accepted
  `handle_set_timer_local … n target` ends at a `fl4KernelEntrySyscall true c` outcome that is
  `JReachU17` **and** `JStab Z H Cs`.

Files: `P1.set_timer_local_acc` in StPostTmAcc; `handle_invocation_threadTmJSt` /
`dispatch_threadTmJSt` in StPostTmInv; `kernel_entry_tmSt` / `kernel_entry_tm_localSt17` here.

Premises: U29T's (a subset of the platform facts); no new premise.
-/
import Fl4Proofs.P3.StPostTmAcc
import Fl4Proofs.P3.StPostTmInv
import Fl4Proofs.P3.XTopJointKEntryU29T
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.SInvR.G5
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3 Fl4Proofs.P3.SInvR.G4

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 16000000 in
/-- (stpost) **The `TCB_SetTimer` entry at stable ghosts, where the cap in `CAP` is a Thread cap and
the label `TCBSetTimer`** (module docstring; `kernel_entry_ioSt`'s shape). -/
theorem kernel_entry_tmSt [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap}
    {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64} (s : S) (a : A) (σ : Fl4Spec.State Unit)
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z] (hni : Entered σ)
    (hR : MR a σ.machineState) (hVI : ValidIrqMasks σ) (hNS0 : NativeScope σ)
    (n : I64) (call don : Bool) (hi : InvSys n call true don)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hB : ∀ x, σ.kheap σ.curThread = some (.tcb x) → KBudgetB arI a (faultIPSt σ σ.curThread x))
    (hS : SInvAll.SInvB σ) (hQ : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hFin : ∀ x ∈ (specFront (invSysOf call true) σ).1, ∀ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
      (Lst' : U64 → List U64) (D' : Set U64) (s' : S) (a' : A),
        KFrontF (L := L) arI n s a s' a' →
        JAtZR (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' x.2 →
        KFinAtR (L := L) arI AR Z' H' Cs' s' a' x.2)
    (htm : ∀ ct nx s2 a2, sched.cur_thread st s = ok ct → obj.Tcb.reg st ct s layout.reg.NEXT_IP = ok nx →
      syscall.budget_ok st arI (L.wr s (regA ct layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 2#u64)) a =
        ok (true, s2, a2) →
      sched.cur_thread st s2 = ok ct ∧ ∃ (found : cspace.Resolved) (p : U64),
        cspace.lookup_slot st s2 ct (L.mem s2 (regA ct layout.reg.CAP)) = ok (.Ok found) ∧
        obj.Slot.cap st found.slot s2 = ok (.Thread p) ∧
        (∀ info, msg.msg_info st s2 ct = ok info → info.label = fl4_abi.label.TCBSetTimer) ∧
        smp.remote_tcb_stall st arI s2 a2 p = ok (s2, a2))
    (hARI : ARIface arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR)
    (hKD : MRKeepD arI MR)
    (hmrt : ∀ a, sporadic.max_release_time arI a ⦃ mrt => mrt.bv = Fl4Spec.MAX_RELEASE_TIME ⦄)
    (hmb : ∀ a : A, sporadic.min_budget arI a ⦃ mb => mb.bv = Fl4Spec.MIN_BUDGET ⦄)
    (hT : TimeAgree arI)
    (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄) :
    syscall.handle_syscall_old st arI s a n ⦃ r =>
      ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true (invSysOf call true) σ).1 ∧
        RJ (L := L) arI AR r.1 r.2 σ' ∧ MR r.2 σ'.machineState ∧ JStab (L := L) arI AR Z H Cs r.1 r.2 σ' ⦄ := by
  exact kernel_entry_dispSt s a σ J hni hR hVI hNS0 n (invSysOf call true) (Or.inl ⟨call, true, don, hi, rfl⟩) hflag
    hB hS hQ hFin
    (by
      intro ct nx s2 a2 et hnx hb _ _ _ _ _ σb J' hnib hqb hvfh _ hMb _ _ _ _ _
      obtain ⟨hct2, found, p, hls, hcap, hlab, hstall⟩ := htm ct nx s2 a2 et hnx hb
      exact WP.spec_mono (dispatch_threadTmJSt s2 a2 σb J' hA hM hKD hnib hqb hvfh hMb ct hct2 n call don hi found
        hls hcap hlab hstall) fun r ⟨y, hy, h1, h2, h3, h4⟩ => ⟨y, hy, h1, h2, JStab.toR h3, h4⟩)
    hARI hA hnd hM hKD hmrt hmb hT hmax htu

set_option maxHeartbeats 8000000 in
/-- (stpost) **The accepted `TCB_SetTimer` entry beside the gate at given ghosts, stable** (module
docstring). -/
theorem kernel_entry_tm_localSt17 [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop}
    (hARI : ARIface arI AR) (hA : P0.ArchTotal arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hKD : MRKeepD arI MR)
    (hPA : PPPlatA arI AR) (hT : TimeAgree arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hRef : ArchRefines arI AR) (hDR : SetDlDetR (A := A) MR)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hJ : JReachU17 (L := L) arI AR MR s a σ)
    {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z]
    (n : I64) (c : Fl4Spec.Syscall) (target : U64) (hct : σ.curThread ≠ σ.idleThread) (hn : NativeSys n c)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hFin : ∀ x ∈ (specFront c σ).1, ∀ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
      (Lst' : U64 → List U64) (D' : Set U64) (s' : S) (a' : A),
        KFrontF (L := L) arI n s a s' a' →
        JAtZR (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' x.2 →
        KFinAtR13 (L := L) arI AR Z' H' Cs' s' a' x.2)
    (hTF : SetTimerFound (L := L) s target) :
    localtimer.handle_set_timer_local st arI s a n target ⦃ r => r.1 = true →
      ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧
        JReachU17 (L := L) arI AR MR r.2.1 r.2.2 σ' ∧ JStab (L := L) arI AR Z H Cs r.2.1 r.2.2 σ' ⦄ := by
  have htg : target ∈ P1.Heap.tcbs H := by
    have et := cur_thread_curW (L := L) (st := st) s
    obtain ⟨r, er, ecr⟩ := hTF _ et
    exact J.threadCapT et er ecr
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := P1.spec_ex_fd
    (P0.localtimer.handle_set_timer_local.p0 st arI s a n target L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := P1.set_timer_local_same arI hA J.bxi (fun _ et => J.cnOff et) hflag hTF htg e
  obtain ⟨hn2, htm⟩ := P1.set_timer_local_acc arI hA J.bxi (fun _ et => J.cnOff et) hTF htg e
  subst hn2
  have hi : InvSys fl4_abi.syscall.SysCall true true true := Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have hrr : fl4_abi.syscall.SysCall ≠ fl4_abi.syscall.SysReplyRecv := by
    (simp only [fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv, ne_eq] <;> decide)
  have hc := nativeSys_invC hn hi
  subst hc
  exact kernel_entry_disp_localSt17 hARI hA hnd hM hKD hPA hT hmax htu hRef hDR hJ J _ _ hct hn hflag hFin hrr
    (by
      intro ct nx s2 a2 et hnx hb _ _ _ _ _ σb J' hnib hqb hvfh _ hMb _ _ _ _ _
      obtain ⟨hct2, found, hls, hcap, hlab, hstall⟩ := htm ct nx s2 a2 et hnx hb
      exact WP.spec_mono (dispatch_threadTmJSt s2 a2 σb J' hA hM hKD hnib hqb hvfh hMb ct hct2 _ true true hi found
        hls hcap hlab hstall) fun r ⟨y, hy, h1, h2, h3, h4⟩ => ⟨y, hy, h1, h2, JStab.toR h3, h4⟩) hs

end

end

end Fl4Proofs.P3.SInvR.G5
