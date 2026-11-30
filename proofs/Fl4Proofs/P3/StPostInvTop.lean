/-
P3 (line stpost, generations 8–9): **the accepted frame-cap invocation beside the gate at stable ghosts**
(`syscall.handle_invocation_local`, U29V's entry; StPostTmTop's route).

`handle_invocation_local … n p` (fl4-sync's `local_invocation`, `p` the plan `localinv.plan s n` at the
entry state) is, where it returns `true`, the general entry (P1 `inv_local_same`): `FAULT_IP`,
`budget_ok`, `dispatch_syscall`'s `SysCall` arm (`handle_invocation true true true false cptr`,
`after_invocation`), `finish`. The general invocation decodes any cap at any label (U29V reaches it
through U29's syscall clause, whose `KDispHypsKVU29` / `JDecMRLK` inputs cover the ghost-growing arms);
the local entry runs only on the plan's cap: a CNode at `CNodeCopy` / `CNodeMint` / `CNodeDelete`, a
small RAM frame at `X86PageMap`. So:

* `P1.inv_local_acc` (StPostInvAcc): an accepted run has number `SysCall`, and at the general entry's
  dispatch state the current thread is unchanged, the `CAP` lookup finds the plan's slot,
  `InvLocCap` holds for the message label there (the label read at the entry state) and, at
  `CNodeDelete`, the plan's target (a small RAM frame) is still the decode's target (`InvDelDest`).
* `handle_invocation_frameCapJSt` / `dispatch_frameCapJSt` (StPostInvInv): the invocation at
  `X := JStabM Z H Cs`, `XP := False`, for the labels Copy / Mint / Map (StPostInvLeaf's
  `decode_cnodeCopyJSt`, `decode_frameMapJSt`) and Delete (StPostDelLeaf's `decode_cnodeDeleteJSt`).
* `kernel_entry_invSt`: the general path `handle_syscall_old` (`kernel_entry_tmSt`'s shape) given
  `hinv` (the dispatch-state facts above); `OffReady` at the dispatch state by
  `offReady_updateTimeStamp` (its `rd0` for the delete), `ValidMachineTime` by `BudgetAt.vmt`.
* **`kernel_entry_inv_localSt17`**: from `JReachU17` and given `JAtZ Z H Cs` (with `VxE Z`), under
  U29V's clause inputs that this route reads (`hct`, `hn : NativeSys n c`, `hflag`, `hFin` at
  `KFinAtR13`, fl4-sync's plan contract `hp`; not `hK` / `hDL`), an accepted
  `handle_invocation_local … n p` ends at a `fl4KernelEntrySyscall true c` outcome that is `JReachU17`
  **and** `JStab Z H Cs`, at every label the plan accepts.

History: gen 8 took `hnD` (the entry label not `CNodeDelete`) as a temporary run restriction, since
the general delete arm's preempted outcome (`JAtPreMV`) has no stable copy. Gen 9 removed it: the
plan's delete target holds a small frame cap, and deleting a frame cap reaches no preemption point
(StPostDelLeaf: `finalise_slot_immediate` returns at its first round), so the preempted outcome is
refuted instead of carried.

Premises: a subset of U29's platform facts (`hRef : ArchRefines` added to the TCB_SetTimer list; U29
has it). No new premise.
-/
import Fl4Proofs.P3.StPostInvInv
import Fl4Proofs.P3.StPostTmTop
import Fl4Proofs.P3.XTopJointKEntryInvL
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3.SInvR.G5
open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched
open Fl4Proofs.P3 Fl4Proofs.P3.SInvR.G4

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {MR : A → Fl4Spec.MachineState → Prop}

set_option maxHeartbeats 16000000 in
/-- (stpost) **The frame-cap invocation entry at stable ghosts, where `CAP` finds a slot whose cap and
label satisfy `InvLocCap` (and `InvDelDest` at `CNodeDelete`)** (module docstring; `kernel_entry_ioSt`'s
shape). -/
theorem kernel_entry_invSt [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap}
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
    (hinv : ∀ ct nx s2 a2, sched.cur_thread st s = ok ct → obj.Tcb.reg st ct s layout.reg.NEXT_IP = ok nx →
      syscall.budget_ok st arI (L.wr s (regA ct layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 2#u64)) a =
        ok (true, s2, a2) →
      sched.cur_thread st s2 = ok ct ∧ ∃ found : cspace.Resolved,
        cspace.lookup_slot st s2 ct (L.mem s2 (regA ct layout.reg.CAP)) = ok (.Ok found) ∧
        ∀ info, msg.msg_info st s2 ct = ok info →
          P1.InvLocCap st s2 info.label found.slot ∧
            (info.label = fl4_abi.label.CNodeDelete → P1.InvDelDest st s2 ct found.slot))
    (hRef : ArchRefines arI AR) (hPA : PPPlatA arI AR) (hARI : ARIface arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR)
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
      intro ct nx s2 a2 et hnx hb _ _ _ _ _ σb J' hnib hqb hvfh hsg hMb hBA hVIb hOb _ _
      obtain ⟨hct2, found, hls, hlc⟩ := hinv ct nx s2 a2 et hnx hb
      exact WP.spec_mono (dispatch_frameCapJSt s2 a2 σb J' hARI hA hM hKD hRef hnib hqb hvfh hsg hMb hnd hPA hmax
        htu (BudgetAt.vmt hnd hBA) hVIb hOb.rd0 ct hct2 n call don hi found hls hlc)
        fun r ⟨y, hy, h1, h2, h3, h4⟩ => ⟨y, hy, h1, h2, JStab.toR h3, h4⟩)
    hARI hA hnd hM hKD hmrt hmb hT hmax htu

set_option maxHeartbeats 8000000 in
/-- (stpost) **The accepted frame-cap invocation beside the gate, at given ghosts, stable** (module
docstring). -/
theorem kernel_entry_inv_localSt17 [Fl4Proofs.P1.PlainStore st] {AR : A → Fl4Spec.Cr3 → Prop}
    (hARI : ARIface arI AR) (hA : P0.ArchTotal arI)
    (hnd : Fl4Spec.numDomains = 1) (hM : MachPlat arI MR) (hKD : MRKeepD arI MR)
    (hPA : PPPlatA arI AR) (hT : TimeAgree arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (hRef : ArchRefines arI AR) (hDR : SetDlDetR (A := A) MR)
    {s : S} {a : A} {σ : Fl4Spec.State Unit} (hJ : JReachU17 (L := L) arI AR MR s a σ)
    {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) [VxE Z]
    (n : I64) (c : Fl4Spec.Syscall) (p : localinv.Plan) (hct : σ.curThread ≠ σ.idleThread) (hn : NativeSys n c)
    (hflag : ∀ ct v, sched.cur_thread st s = ok ct → obj.Tcb.flags st ct (L.wr s (regA ct layout.reg.FAULT_IP) v)
      ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ⦄)
    (hFin : ∀ x ∈ (specFront c σ).1, ∀ (Z' : XSets) (H' : P1.Heap) (Cs' Ac' : Set U64)
      (Lst' : U64 → List U64) (D' : Set U64) (s' : S) (a' : A),
        KFrontF (L := L) arI n s a s' a' →
        JAtZR (L := L) arI AR Z' H' Cs' Ac' Lst' D' s' a' x.2 →
        KFinAtR13 (L := L) arI AR Z' H' Cs' s' a' x.2)
    (hp : localinv.plan st s n = ok (some p)) :
    syscall.handle_invocation_local st arI s a n p ⦃ r => r.1 = true →
      ∃ σ', ((), σ') ∈ (Fl4Spec.fl4KernelEntrySyscall (Z := Unit) true c σ).1 ∧
        JReachU17 (L := L) arI AR MR r.2.1 r.2.2 σ' ∧ JStab (L := L) arI AR Z H Cs r.2.1 r.2.2 σ' ⦄ := by
  have hbuf : ∀ t, sched.cur_thread st s = ok t →
      msg.lookup_ipc_buffer st s false t ⦃ w => P1.BufOK {b | P1.OutsideObjs st (P1.Heap.tcbs H) Cs s b} w ⦄ := by
    intro t et
    have hc : t ∈ P1.Heap.tcbs H := by
      obtain ⟨⟨_, _, hSQ⟩, -, -, -, -⟩ := J.bxi
      rw [P1.cur_thread_ok] at et; rw [← P1.ok_inj_ff et]; exact hSQ.curT
    exact J.sbufOK hc
  obtain ⟨⟨b, s', a'⟩, e, -⟩ := P1.spec_ex_fd
    (P0.syscall.handle_invocation_local.p0 st arI s a n p L.total hA)
  rw [e, WP.spec_ok]
  intro hb
  simp only at hb
  subst hb
  have hs := P1.inv_local_same arI hA J.bxi (fun _ et => J.cnOff et) hbuf hflag hp e
  obtain ⟨hn2, hacc⟩ := P1.inv_local_acc arI hA J.bxi (fun _ et => J.cnOff et) hp e
  subst hn2
  have hi : InvSys fl4_abi.syscall.SysCall true true true := Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have hrr : fl4_abi.syscall.SysCall ≠ fl4_abi.syscall.SysReplyRecv := by
    (simp only [fl4_abi.syscall.SysCall, fl4_abi.syscall.SysReplyRecv, ne_eq] <;> decide)
  have hc := nativeSys_invC hn hi
  subst hc
  have hinv : ∀ ct nx s2 a2, sched.cur_thread st s = ok ct → obj.Tcb.reg st ct s layout.reg.NEXT_IP = ok nx →
      syscall.budget_ok st arI (L.wr s (regA ct layout.reg.FAULT_IP) (core.num.U64.wrapping_sub nx 2#u64)) a =
        ok (true, s2, a2) →
      sched.cur_thread st s2 = ok ct ∧ ∃ found : cspace.Resolved,
        cspace.lookup_slot st s2 ct (L.mem s2 (regA ct layout.reg.CAP)) = ok (.Ok found) ∧
        ∀ info, msg.msg_info st s2 ct = ok info →
          P1.InvLocCap st s2 info.label found.slot ∧
            (info.label = fl4_abi.label.CNodeDelete → P1.InvDelDest st s2 ct found.slot) := by
    intro ct nx s2 a2 h1 h2 h3
    obtain ⟨e1, f, info0, hl, hi0, hlc, -, hdel⟩ := hacc ct nx s2 a2 h1 h2 h3
    refine ⟨e1, f, hl, fun info hi => ?_⟩
    rw [hi0] at hi
    cases P1.ok_inj_ff hi
    exact ⟨hlc, hdel⟩
  exact kernel_entry_disp_localSt17 hARI hA hnd hM hKD hPA hT hmax htu hRef hDR hJ J _ _ hct hn hflag hFin hrr
    (by
      intro ct nx s2 a2 et hnx hb _ _ _ _ _ σb J' hnib hqb hvfh hsg hMb hBA hVIb hOb _ _
      obtain ⟨hct2, found, hls, hlc⟩ := hinv ct nx s2 a2 et hnx hb
      exact WP.spec_mono (dispatch_frameCapJSt s2 a2 σb J' hARI hA hM hKD hRef hnib hqb hvfh hsg hMb hnd hPA hmax
        htu (BudgetAt.vmt hnd hBA) hVIb hOb.rd0 ct hct2 _ true true hi found hls hlc)
        fun r ⟨y, hy, h1, h2, h3, h4⟩ => ⟨y, hy, h1, h2, JStab.toR h3, h4⟩) hs

end

end

end Fl4Proofs.P3.SInvR.G5
