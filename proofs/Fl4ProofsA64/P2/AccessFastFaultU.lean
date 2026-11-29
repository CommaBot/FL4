/-
# P2 (AArch64): the trap arm's fault fast path on the guarded store (`FltAcc`, `fastpath.fault.guard`)

AArch64's own text (x86_64's `P2/AccessFastFault.lean` runs over x86_64's P1 `FaultEntAt` / `FastFaultInv`,
which AArch64 does not have; here the run is split as the VM-fault path's, `P2/AccessVmTail.lean`):

* `FltAcc Z R W s t ptr dest r`: the words an accepted `fastpath.fault s a t n` reads and writes, as functions of
  the entry state `s` and the checks' endpoint `ptr`, handler `dest` and reply object `r` (x86_64's fields, with
  AArch64's: the tail's words as `VmTailAcc` (`set_vm_root`'s `VmRootR`), the handler's bound-VCPU word `dvc`,
  the sender's `FLAGS` `tfl`, its seven fault words written `tfw`);
* **`fastpath.fault.guard`**: an accepted `fastpath.fault s a t n` runs on any `gS` (`GRd R`, `GWr W`) as on `st`,
  when `R` / `W` hold `FltAcc` for the checks' objects: the checks leaf by leaf (both the `grant` and the
  `grant_reply` arm, AArch64's bound-VCPU decline), then `faultTailG.guard_pre`, `faultTail2G.guard_us` and
  `faultTail3.guardUs`.

Hypotheses of `fastpath.fault.guard`, at the entry state `s` (the path supplies them as the VM-fault line does
`vm_accG`'s): P1's `BXI` and `AsidOff`, the handler cap's endpoint in the heap (`hpH`), the handler yielding to no
SC (`hy0`, as x86_64's `sl_fault_foot.hy0` [J]) and running no VCPU (`hrv`, from P1's `RunVcpuInv` [J], as
`VmPre.rv`), and `hbo`: the handler's buffer words are outside the TCBs and nodes and no `Ω` word (the AArch64
counterpart of x86_64's [J] `SlAccJ.fbuf`: the buffer's words are user words, placed off every kernel object by
`UserOK`). No new premise.

**`fastpath.fault.guardH`**: the same from `VmFootHyps` (the VM-fault line's `VmPre.hyp` [J] bundle) at the fast
path's entry state, which gives `BXI`, `AsidOff`, `hpH` and `hbo` (`cap`, `buf`, `user`): the trap arm needs no
premise beyond the VM-fault line's (`hyp` [J], `hy0` [J], `rv` [J]).
-/
import Fl4ProofsA64.P2.AccessTrapTail
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

/-- **The words an accepted `fastpath.fault` reads and writes** (x86_64 `FltAcc`, AArch64's words), at the entry
state `s`, for the faulting thread `t` and the checks' endpoint `ptr`, handler `dest`, reply object `r`. -/
structure FltAcc (Z : U64 → Nat) (R W : U64 → Prop) (s : S) (t ptr dest r : U64) : Prop where
  /-- The tail's words (the node, `dest`'s scheduling words, the SCs, `set_vm_root`'s). -/
  tl : VmTailAcc (L := L) Z R W s dest
  cd : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN)
  /-- The release head's SC's head refill (`schedulable_here`). -/
  rhd : L.mem s (rhA (L := L) s) ≠ 0#u64 → RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s))))
  /-- The fault handler cap of `t`. -/
  fh : ∀ sl, obj.Tcb.slot t layout.tcb.SLOT_FAULT_HANDLER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)
  eph : R (epHeadA ptr) ∧ W (epHeadA ptr)
  ept : R (epTSA ptr) ∧ W (epTSA ptr)
  /-- `t`: its fault words (written, the first four read by the message), `FLAGS`, registers, reply word. -/
  tfw : FaultWr W t
  tf : ∀ K : U64, (K.val = 3376 ∨ K.val = 3384 ∨ K.val = 3392 ∨ K.val = 3400) → R (core.num.U64.wrapping_add t K)
  tfl : R (core.num.U64.wrapping_add t 3456#u64)
  treg : Regs R t
  trp : W (replyA t)
  /-- `dest`: the words read. -/
  drp : R (replyA dest)
  daf : R (affA dest)
  ddo : R (core.num.U64.wrapping_add dest 3432#u64)
  dpr : R (core.num.U64.wrapping_add dest 3448#u64)
  dvc : R (core.num.U64.wrapping_add dest 3664#u64)
  den : R (nextA .Ep dest)
  dib : R (core.num.U64.wrapping_add dest 3512#u64)
  dbs : ∀ sl, obj.Tcb.slot dest layout.tcb.SLOT_BUFFER = ok sl → R sl ∧ R (core.num.U64.wrapping_add sl 8#u64)
  /-- `dest`: the words written. -/
  dw : W (nextA .Ep dest) ∧ W (prevA .Ep dest)
  dreg : Regs W dest
  /-- The next queued thread's `EP_PREV`, when `dest` is not the tail. -/
  nxt : (L.epQ s ptr).end ≠ dest → W (prevA .Ep (L.mem s (nextA .Ep dest)))
  buf : ∀ rb, msg.lookup_ipc_buffer st s true dest = ok rb → BufW W rb
  rt : W (rTcbA r)

set_option maxHeartbeats 4000000 in
/-- **The accepted trap-arm fast path on `gS`** (`acc` for the trap arm, x86_64 `fastpath.fault.guard`): with `R` /
`W` holding `FltAcc` for the checks' objects, an accepted `fastpath.fault` on `gS` is the real run. Hypotheses
(module docstring): `BXI`, `AsidOff`, `hpH`, `hy0`, `hrv`, `hbo`, and the `STATE` writes `hSW`. -/
theorem fastpath.fault.guard {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {s : S} {a : A} {t : obj.Tcb} {n : U64}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hAs : AsidOff (L := L) Ω Sg s) (htT : t ∈ T)
    (hpH : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r → H ptr = some .ep)
    (hy0 : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r → L.mem s (yieldA dest) = 0#u64)
    (hrv : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r → L.mem s (runVcpuA dest) = 0#u64)
    (hbo : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r → ∀ rb,
      msg.lookup_ipc_buffer st s true dest = ok rb → BufW (fun b => OutsideObjs st T Cs s b ∧ b ∉ Ω) rb)
    (hRW : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r →
      FltAcc (L := L) Z R W s t ptr dest r)
    (hSW : ∀ {ptr badge dest r : U64}, FaultChecks st s t ptr badge dest r →
      SWr gS st t sched.TS_BLOCKED_ON_REPLY ∧
        ∀ v, (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING) → SWr gS st dest v)
    {sF : S} {aF : A} (h : fastpath.fault st ar s a t n = ok (true, sF, aF)) :
    fastpath.fault gS ar s a t n = fastpath.fault st ar s a t n := by
  rw [h]
  obtain ⟨ptr, badge, dest, r, hc, hfast⟩ := fault_acc st ar h
  have K := hRW hc
  have hpH' := hpH hc
  -- the endpoint and the handler at `s`
  have hst1 : L.epState s ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans hc.ep)
  have hhd : dest = L.mem s (epHeadA ptr) := ok_inj_ff (hc.head.symm.trans (ep_head_ok _ ptr))
  have Qf := vm_qf hI hpH' hst1 hhd
  obtain ⟨hdT, -, -⟩ := Qf dest (Or.inl rfl)
  have hEP := vm_epPl hI hpH'
  have hI' := hI
  obtain ⟨⟨Q, RQ, hSQ⟩, -, -, -, -⟩ := hI'
  have hT := hSQ.tcbs
  have htA := hT t htT
  have hdA := hT dest hdT
  have hh : (epHeadA ptr).val = ptr.val := epHeadA_val
  have htv : (epTSA ptr).val = ptr.val + 8 := epTSA_val hEP
  have ah : Aligned (epHeadA ptr) := by unfold Aligned; rw [hh]; exact hEP.align
  have aT : Aligned (epTSA ptr) := by unfold Aligned; rw [htv]; have := hEP.align; omega
  have nE : ∀ v : U64, (v.val = ptr.val ∨ v.val = ptr.val + 8) → ∀ y, (y = t ∨ y = dest) → ∀ K : U64,
      K.val < 4096 → v ≠ core.num.U64.wrapping_add y K := by
    intro v hv y hy K hK e
    have hyT : y ∈ T := by rcases hy with rfl | rfl; exacts [htT, hdT]
    have := congrArg UScalar.val e
    rw [field_val (hT y hyT) hK] at this
    rcases hEP.disj _ hyT with h | h <;> omega
  have hnx : (L.epQ s ptr).end ≠ dest → TcbAddr (L.mem s (nextA .Ep dest)) := fun hq =>
    hT _ (Qf _ (Or.inr ⟨hq, rfl⟩)).1
  obtain ⟨elk, hty, -⟩ := usDeq (n := n) htA hdA ah aT (nE _ (Or.inl hh)) (nE _ (Or.inr htv)) hnx
  -- `set_fault` keeps the queue and `dest`'s `EP_NEXT`
  have hsk : ∀ b, Aligned b → (∀ K : U64, (K.val = 3376 ∨ K.val = 3384 ∨ K.val = 3392 ∨ K.val = 3400) →
      b ≠ core.num.U64.wrapping_add t K) → L.mem (sfW (L := L) s t n) b = L.mem s b := fun b hb hne => by
    rw [sfW_eq_sfG]
    exact sfG_keep htA hb (hne 3376#u64 (by simp)) (hne 3384#u64 (by simp)) (hne 3392#u64 (by simp))
      (hne 3400#u64 (by simp))
  have eQ : L.epQ (sfW (L := L) s t n) ptr = L.epQ s ptr := by
    unfold LawfulStore.epQ
    rw [hsk _ ah fun K hK => nE _ (Or.inl hh) t (Or.inl rfl) K (by omega),
      hsk _ aT fun K hK => nE _ (Or.inr htv) t (Or.inl rfl) K (by omega)]
  have eNx : L.mem (sfW (L := L) s t n) (nextA .Ep dest) = L.mem s (nextA .Ep dest) :=
    hsk _ (nextEp_aligned hdA) fun K hK => field_ne hdA htA (K1 := 3496#u64) (by simp) (by omega)
      (fun _ => by rcases hK with h | h | h | h <;> simp [h])
  -- the real run, split
  unfold faultTail at hfast
  rw [faultTailG_eq st ar a t _ _ ptr badge dest r (set_fault_us (L := L) s t n)] at hfast
  have hf0 := hfast
  unfold faultTail2G at hfast
  obtain ⟨rb, hbuf, h1⟩ := bind_eq_ok hfast
  obtain ⟨⟨sent, S6⟩, hmrs, h2⟩ := bind_eq_ok h1
  try simp only [uncurry_apply_pair] at h2
  obtain ⟨mi, hmi, h3⟩ := bind_eq_ok h2
  obtain ⟨S7, hS7, h4⟩ := bind_eq_ok h3
  obtain ⟨S8, hS8, -⟩ := bind_eq_ok h4
  rw [faultTail2G_eq ar _ a t _ dest r badge hbuf hmrs hmi hS7 hS8] at hf0
  have hM : UsMid14 st ar s a t n ptr badge dest r
      (L.wr (fS13 (L := L) (fS10 (L := L) S8 dest r) t r) (stA dest) sched.TS_RUNNING) :=
    ⟨_, rb, sent, S6, S7, S8, mi, set_fault_us (L := L) s t n, hbuf, hmrs, hmi, hS7, hS8, rfl⟩
  have hbw : BufW W rb := K.buf rb (by rw [← elk]; exact hbuf)
  -- the write part on `gS`
  have tailEq : faultTailG gS ar s a t (error.Fault.UnknownSyscall n) fl4_abi.consts.fault.UnknownSyscall
      ptr badge dest r = ok (true, sF, aF) := by
    rw [faultTailG.guard_pre (gS := gS) ar s a t _ _ ptr badge dest r (set_fault_us (L := L) s t n) K.tfw
      K.ept.1 K.eph.2 K.ept.2 K.den (fun hl => by rw [eQ] at hl; rw [eNx]; exact K.nxt hl) K.dw.1 K.dw.2]
    rw [faultTail2G.guard_us (gS := gS) ar _ a t _ dest r badge hbuf hmrs hmi hS7 hS8 K.dib K.dbs hty
      (K.tf 3376#u64 (by simp)) (K.tf 3384#u64 (by simp)) (K.tf 3392#u64 (by simp)) (K.tf 3400#u64 (by simp))
      K.tfl K.tfw.2.2.1 K.treg K.dreg hbw (K.dreg _ (by simp [layout.reg.MSG_INFO]))
      (K.dreg _ (by simp [layout.reg.BADGE])) K.rt (hSW hc).2 (hSW hc).1 K.trp]
    exact faultTail3.guardUs (gS := gS) ar hA hI hAs hpH' htT hc (hy0 hc) (hrv hc) K.tl
      ((hSW hc).2 _ (Or.inr rfl)) (hbo hc) hM hf0
  -- the checks
  obtain ⟨sl, x, y, g, gr, hsl, hcap, hg⟩ := hc.cap
  obtain ⟨dm, p, hdm, hp, hhp⟩ := hc.prio
  have hBm : RdBitmap (L := L) R s :=
    ⟨(K.tl.nd l1Off (by simp [l1Off]) (by simp [l1Off])).1,
      fun inv hinv => (K.tl.nd _ (by simp only [w64_val]; omega) (by simp only [w64_val]; omega)).1⟩
  have hrs : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
      RdHead (L := L) R s (L.mem s (scA (L.mem s (rhA (L := L) s)))) := fun h0 => ⟨(K.tl.rh h0).1, K.rhd h0⟩
  show fastFaultG gS ar s a t (error.Fault.UnknownSyscall n) fl4_abi.consts.fault.UnknownSyscall = _
  unfold fastFaultG
  rw [sched.action.guard s (K.tl.nd _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])).1,
    hc.act]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hsl]; simp only [bind_ok]
  rw [obj.Slot.cap.guard sl s (K.fh sl hsl).1 (K.fh sl hsl).2, hcap]; simp only [bind_ok]
  cases g <;> cases gr
  all_goals try (simp at hg; done)
  all_goals simp only [↓reduceIte, Bool.false_eq_true]
  all_goals
    rw [obj.Ep.state.guard ptr s K.ept.1, hc.ep]
    simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [obj.Ep.head.guard ptr s K.eph.1, hc.head]; simp only [bind_ok]
    rw [obj.Tcb.reply_obj.guard dest s K.drp, hc.reply]; simp only [bind_ok]
    rw [ite_cond_eq_false _ _ (eq_false hc.r0)]
    rw [fastpath.schedulable_here.guard s dest
      (K.tl.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
      (K.tl.nd _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])).1
      (K.tl.nd _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])).1
      K.tl.tm hrs K.tl.dt K.cd K.daf K.ddo K.tl.dsc0 K.tl.diq, hc.here]
    simp only [bind_ok, ↓reduceIte]
    rw [vcpu.bound.guard s dest K.dvc, hc.vcpu]
    simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [sched.cur_domain.guard s K.cd, hdm]; simp only [bind_ok]
    rw [obj.Tcb.prio.guard dest s K.dpr, hp]; simp only [bind_ok]
    rw [sched.is_highest_prio.guard s dm p hBm, hhp]; simp only [bind_ok, ↓reduceIte]
    exact tailEq


/-- **`fastpath.fault.guard` from the fast path's P1 facts** (`VmFootHyps`, the VM-fault line's `VmPre.hyp` [J]
bundle: `bxi`, `cap`, `user`, `buf`, `asid`) at the state where the trap arm's fast path is entered: the handler cap's
endpoint is a heap endpoint (`cap`), and the handler's buffer words are user words (`buf`), placed off every kernel
object and `Ω` (`user`). -/
theorem fastpath.fault.guardH {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {s : S} {a : A} {n : U64}
    (hH : VmFootHyps st T Cs Ω U Sg Rp Scs Nt Ac H Z s) (htT : L.curW s ∈ T)
    (hy0 : ∀ {ptr badge dest r : U64}, FaultChecks st s (L.curW s) ptr badge dest r →
      L.mem s (yieldA dest) = 0#u64)
    (hrv : ∀ {ptr badge dest r : U64}, FaultChecks st s (L.curW s) ptr badge dest r →
      L.mem s (runVcpuA dest) = 0#u64)
    (hRW : ∀ {ptr badge dest r : U64}, FaultChecks st s (L.curW s) ptr badge dest r →
      FltAcc (L := L) Z R W s (L.curW s) ptr dest r)
    (hSW : ∀ {ptr badge dest r : U64}, FaultChecks st s (L.curW s) ptr badge dest r →
      SWr gS st (L.curW s) sched.TS_BLOCKED_ON_REPLY ∧
        ∀ v, (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING) → SWr gS st dest v)
    {sF : S} {aF : A} (h : fastpath.fault st ar s a (L.curW s) n = ok (true, sF, aF)) :
    fastpath.fault gS ar s a (L.curW s) n = fastpath.fault st ar s a (L.curW s) n := by
  have hpH : ∀ {ptr badge dest r : U64}, FaultChecks st s (L.curW s) ptr badge dest r → H ptr = some .ep := by
    intro ptr badge dest r C
    obtain ⟨sl, x, y, g, gr, hsl, hcap, -⟩ := C.cap
    have h1 := hH.cap
    rw [hsl, WP.spec_ok, hcap, WP.spec_ok] at h1
    exact h1.1 ptr badge x y g gr rfl
  refine fastpath.fault.guard ar hA hH.bxi hH.asid htT hpH hy0 hrv ?_ hRW hSW h
  intro ptr badge dest r C rb hrb
  have hst1 : L.epState s ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans C.ep)
  have hhd : dest = L.mem s (epHeadA ptr) := ok_inj_ff (C.head.symm.trans (ep_head_ok _ ptr))
  obtain ⟨hdT, -, -⟩ := vm_qf hH.bxi (hpH C) hst1 hhd dest (Or.inl rfl)
  have hb := hH.buf dest hdT
  rw [hrb, WP.spec_ok] at hb
  exact fun h0 i hi => hH.user _ (hb h0 i hi)

end

end Fl4ProofsA64.P2.PathObl
