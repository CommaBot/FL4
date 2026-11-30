/-
# P2 (AArch64): the VM-fault fast path's writes before its tail (toward `faultTail3.guardVm`)

AArch64's own text, the direct VMFault-only route (the Architect's 18:29Z simplification: no port of x86_64's
`FastFaultEnt*` / `FastFaultInv` / `FastTailFault`, whose IPC-buffer machinery an AArch64 VM fault never runs:
its `set_mrs_fault` writes only the handler's `X2..X5`).

`vm_acc_of_tail` (`P2/AccessVmAcc.lean`) leaves `htail`: `faultTail3` from the state `s14` of `VmMid14` agrees on
the guarded store. Its facts at `s14` and at the pre-switch state come from the entry state through the fast
path's writes, which this module bounds:

* `RegW t`: a register word of `t` (`set_reg`'s `t + 256 + 8 r`, `r < 384`);
* `setReg_wi`, `setMr_wi` (a message register `i < 4`), `setMrsVm_wi` (`set_mrs_fault` of a VM fault: the
  receiver's registers only), `setMsgInfo_wi`: `WritesIn` of each write;
* `MidW t ptr d nx rr`: the words the fast path writes from the post-`update_timestamp` state to `s14` (`set_fault`'s
  four fault words of `t`, the endpoint's two words, `d`'s endpoint links and its successor's `EP_PREV`, `d`'s
  registers, the reply object's `TCB`, `d`'s and `t`'s `STATE`, `t`'s `REPLY_OBJ`);
* **`vmMid14_wi`**: `WritesIn st X1 s14 (MidW …)` for every `VmMid14` run.

Gen 9 (the tail, `htail` discharged):

* `t3Pre_inv`, `midW_out` / `midW_tcb` / `midW_node` (what is no `MidW` word), `KeepOff`;
* `VmRdW`, `vmOff_of`, `vmRootR_of`, `VmRootR.keep` (`set_vm_root`'s read set for a handler that runs no VCPU);
* `faultTail3.guardW` (P2-A64S gen 3, moved here from `P2/AccessTrapTail.lean` by P2-A64X, statement unchanged):
  the tail with the fast path's writes up to `s14` given as a hypothesis (`MidW` and extra words `Ex`);
* `VmTailAcc` (x86_64's, AArch64: `VmRootR`) and **`faultTail3.guardVm`** (a corollary of `guardW` at `Ex := fun _ =>
  False`, `W14` from `vmMid14_wi`): the tail on any store answering
  `VmTailAcc`'s words as `st`, under `BXI` / `AsidOff` at the post-`update_timestamp` state (the keeps to the
  pre-switch state are `vmMid14_wi`, `unblock_check.fr` / `.wf` and the two link writes);
* `wadd_wadd`, `vtA_eq`, `hvA_eq`, `VmPre.tailAcc` (`VmTailAcc` for `VmRS` / `VmWS`) and **`vm_acc`**
  (`PathObl.acc` of the VM-fault local path, `vm_acc_of_tail`'s `htail` discharged).

Premises: none of its own; `vm_acc` takes `VmPre`'s (with gen 9's `tab` [J], `rv` [J]).
-/
import Fl4ProofsA64.P2.AccessVmAcc
import Fl4ProofsA64.P1.QueueXfer
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A register word of the TCB `t`. -/
def RegW (t b : U64) : Prop := ∃ K : U64, 256 ≤ K.val ∧ K.val < 3328 ∧ b = core.num.U64.wrapping_add t K

theorem setReg_wi {s s' : S} {t r v : U64} (ht : TcbAddr t) (hr : r.val < 384)
    (h : obj.Tcb.set_reg st t s r v = ok s') : WritesIn st s s' (RegW t) := by
  have hs := obj.Tcb.set_reg.wrS (L := L) s t r v ht hr
  rw [h, WP.spec_ok] at hs
  obtain ⟨K, hK, rfl⟩ := hs
  exact (writesIn_wr (field_aligned ht (by omega) (by omega))).mono fun b hb => ⟨K, by omega, by omega, hb⟩

/-- A message register `i < 4` is a register of `t`. -/
theorem setMr_wi {s s' : S} {t buf i v n : U64} (ht : TcbAddr t) (hi : i.val < 4)
    (h : msg.set_mr st s t buf i v = ok (n, s')) : WritesIn st s s' (RegW t) := by
  unfold msg.set_mr at h
  rw [if_pos (lt_n_msg_regs i hi)] at h
  obtain ⟨r, hr, h1⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
  obtain ⟨i2, -, h3⟩ := bind_eq_ok h2
  have e := (Prod.mk.inj (ok_inj_ff h3)).2
  subst e
  have hl := Fl4ProofsA64.P1.msg.msg_register.lt i
  rw [hr, WP.spec_ok] at hl
  exact setReg_wi ht hl hs1

/-- **`set_mrs_fault` of a VM fault** writes only the receiver's registers (`X2..X5`). -/
theorem setMrsVm_wi {A : Type} {ar : machine.Arch A} {s s' : S} {a : A} {snd rcv buf sent : U64}
    (hr : TcbAddr rcv) (hty : obj.Tcb.fault_type st snd s = ok fl4_abi.consts.fault.VMFault)
    (h : faults.set_mrs_fault st ar s a snd rcv buf = ok (sent, s')) : WritesIn st s s' (RegW rcv) := by
  have n1 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.CapFault := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.CapFault; decide
  have n2 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.UnknownSyscall := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.UnknownSyscall; decide
  have n3 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.UserException := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.UserException; decide
  have n4 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.Timeout := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.Timeout; decide
  have n5 : fl4_abi.consts.fault.VMFault ≠ fl4_abi.consts.fault.DebugException := by
    unfold fl4_abi.consts.fault.VMFault fl4_abi.consts.fault.DebugException; decide
  unfold faults.set_mrs_fault at h
  rw [hty] at h
  simp only [bind_ok, n1, n2, n3, n4, n5, ↓reduceIte, if_true] at h
  obtain ⟨w0, -, h⟩ := bind_eq_ok h
  obtain ⟨w1, -, h⟩ := bind_eq_ok h
  obtain ⟨w2, -, h⟩ := bind_eq_ok h
  obtain ⟨pc, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m1, s1⟩, e1, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨m2, s2⟩, e2, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  obtain ⟨⟨m3, s3⟩, e3, h⟩ := bind_eq_ok h
  try simp only [uncurry_apply_pair] at h
  exact (((setMr_wi hr (by simp) e1).trans1 (setMr_wi hr (by simp) e2)).trans1
    (setMr_wi hr (by simp) e3)).trans1 (setMr_wi hr (by simp) h)

theorem setMsgInfo_wi {s s' : S} {t : U64} {m : msginfo.MessageInfo} (ht : TcbAddr t)
    (h : msg.set_msg_info st s t m = ok s') : WritesIn st s s' (RegW t) := by
  unfold msg.set_msg_info at h
  obtain ⟨w, -, h⟩ := bind_eq_ok h
  exact setReg_wi ht (by simp [layout.reg.MSG_INFO]) h

/-- **The words the fast path writes before its tail** (module docstring). -/
def MidW (q : Prop) (t ptr d nx rr b : U64) : Prop :=
  b = faultA t ∨ b = core.num.U64.wrapping_add t 3384#u64 ∨ b = core.num.U64.wrapping_add t 3392#u64 ∨
    b = core.num.U64.wrapping_add t 3400#u64 ∨
  b = epHeadA ptr ∨ b = epTSA ptr ∨ b = nextA .Ep d ∨ b = prevA .Ep d ∨ (q ∧ b = prevA .Ep nx) ∨
  RegW d b ∨ b = rTcbA rr ∨ b = stA d ∨ b = stA t ∨ b = replyA t

theorem prevEp_aligned {y : U64} (hy : TcbAddr y) : Aligned (prevA .Ep y) := by
  unfold prevA prevOff; exact field_aligned hy (by simp) (by simp)

theorem nextEp_aligned {y : U64} (hy : TcbAddr y) : Aligned (nextA .Ep y) := by
  unfold nextA nextOff; exact field_aligned hy (by simp) (by simp)

variable {A : Type} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **`VmMid14` writes only `MidW`**: from the post-`update_timestamp` state `X1` to the state `s14` with the
handler `d` `Running`, every other aligned word, the kernel base and the core are kept. Hypotheses: `t`, `d` and
(when the queue goes on) `d`'s successor are TCB addresses; the endpoint's two words and the reply object's `TCB`
are aligned, and the endpoint's words are not `t`'s fault words. -/
theorem vmMid14_wi {X1 s14 : S} {a1 : A} {t addr code ptr badge d rr : U64} {ins : Bool}
    (ht : TcbAddr t) (hd : TcbAddr d) (ah : Aligned (epHeadA ptr)) (aT : Aligned (epTSA ptr))
    (ar0 : Aligned (rTcbA rr))
    (nh : ∀ K : U64, K.val < 4096 → epHeadA ptr ≠ core.num.U64.wrapping_add t K)
    (nt : ∀ K : U64, K.val < 4096 → epTSA ptr ≠ core.num.U64.wrapping_add t K)
    (hnx : (L.epQ X1 ptr).end ≠ d → TcbAddr (L.mem X1 (nextA .Ep d)))
    (hM : VmMid14 st ar X1 a1 t (error.Fault.VmFault addr code ins) ptr badge d rr s14) :
    WritesIn st X1 s14 (MidW ((L.epQ X1 ptr).end ≠ d) t ptr d (L.mem X1 (nextA .Ep d)) rr) := by
  obtain ⟨s2, rb, sent, S6, S7, S8, mi, h1, -, h3, -, h5, h6, rfl⟩ := hM
  rw [set_fault_vm] at h1
  have e2 := ok_inj_ff h1
  subst e2
  generalize hX2 : sfG (L := L) X1 t fl4_abi.consts.fault.VMFault addr code (if ins then 1#u64 else 0#u64) = X2
    at h3
  have hfA : Aligned (faultA t) := field_aligned (K := 3376#u64) ht (by simp) (by simp)
  -- `set_fault`
  have w1 : WritesIn st X1 X2 (fun b => b = faultA t ∨ b = core.num.U64.wrapping_add t 3384#u64 ∨
      b = core.num.U64.wrapping_add t 3392#u64 ∨ b = core.num.U64.wrapping_add t 3400#u64) := by
    rw [← hX2]; unfold sfG
    exact ((((writesIn_wr hfA).trans (writesIn_wr (field_aligned ht (by simp) (by simp)))).trans
      (writesIn_wr (field_aligned ht (by simp) (by simp)))).trans
      (writesIn_wr (field_aligned ht (by simp) (by simp)))).mono fun b hb => by
        rcases hb with ((h | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have k2 : ∀ b, Aligned b → (∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add t K) →
      L.mem X2 b = L.mem X1 b := fun b hb hne => w1.mem_eq hb (by
    rintro (e | e | e | e) <;> exact hne _ (by simp) e)
  have eQ : L.epQ X2 ptr = L.epQ X1 ptr := by
    unfold LawfulStore.epQ; rw [k2 _ ah (nh), k2 _ aT (nt)]
  have nT : ∀ y, TcbAddr y → ∀ K' : U64, K'.val < 4096 → 3400 < K'.val → ∀ K : U64, K.val < 4096 →
      (K.val = 3376 ∨ K.val = 3384 ∨ K.val = 3392 ∨ K.val = 3400) →
      core.num.U64.wrapping_add y K' ≠ core.num.U64.wrapping_add t K :=
    fun y hy K' h1 h3 K hK hk => field_ne hy ht h1 hK (fun _ => by omega)
  have eNx : L.mem X2 (nextA .Ep d) = L.mem X1 (nextA .Ep d) :=
    w1.mem_eq (nextEp_aligned hd) (by
      rintro (e | e | e | e)
      · exact nT d hd 3496#u64 (by simp) (by simp) 3376#u64 (by simp) (by simp) e
      · exact nT d hd 3496#u64 (by simp) (by simp) 3384#u64 (by simp) (by simp) e
      · exact nT d hd 3496#u64 (by simp) (by simp) 3392#u64 (by simp) (by simp) e
      · exact nT d hd 3496#u64 (by simp) (by simp) 3400#u64 (by simp) (by simp) e)
  have hnx2 : (L.epQ X2 ptr).end ≠ d → TcbAddr (L.mem X2 (nextA .Ep d)) := by
    rw [eQ, eNx]; exact hnx
  -- the dequeue
  have w2 : WritesIn st X2 (epFast (L := L) X2 ptr d) (fun b => b = epHeadA ptr ∨ b = epTSA ptr ∨
      b = nextA .Ep d ∨ b = prevA .Ep d ∨
      ((L.epQ X2 ptr).end ≠ d ∧ b = prevA .Ep (L.mem X2 (nextA .Ep d)))) := by
    refine ⟨?_, ?_, fun b hb hn => epFast_keep hb ah aT (nextEp_aligned hd) (prevEp_aligned hd)
      (fun h => prevEp_aligned (hnx2 h)) (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e)))
      (fun e => hn (Or.inr (Or.inr (Or.inl e)))) (fun e => hn (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      (fun hq e => hn (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, e⟩)))))⟩
    · unfold epFast epW; dsimp only; simp only [L.ksb_wr]; split <;> simp only [L.ksb_wr]
    · unfold epFast epW; dsimp only; simp only [L.cpu_wr]; split <;> simp only [L.cpu_wr]
  rw [eNx, eQ] at w2
  -- the fault type at the dequeue's state
  have hty : obj.Tcb.fault_type st t (epFast (L := L) X2 ptr d) = ok fl4_abi.consts.fault.VMFault := by
    rw [fault_type_ok, w2.mem_eq hfA ?_, ← hX2, sfG_fault ht]
    rintro (e | e | e | e | e)
    · exact nh 3376#u64 (by simp) e.symm
    · exact nt 3376#u64 (by simp) e.symm
    · exact field_ne ht hd (K1 := 3376#u64) (K2 := 3496#u64) (by simp) (by simp) (fun _ => by simp) e
    · exact field_ne ht hd (K1 := 3376#u64) (K2 := 3504#u64) (by simp) (by simp) (fun _ => by simp) e
    · exact field_ne ht (hnx e.1) (K1 := 3376#u64) (K2 := 3504#u64) (by simp) (by simp) (fun _ => by simp) e.2
  -- the handler's message, then the reply and state words
  have w3 := setMrsVm_wi hd hty h3
  have w4 := setMsgInfo_wi hd h5
  have w5 := setReg_wi hd (by simp [layout.reg.BADGE]) h6
  have aSd : Aligned (stA d) := by rw [stA_eq]; exact field_aligned hd (by simp) (by simp)
  have aSt : Aligned (stA t) := by rw [stA_eq]; exact field_aligned ht (by simp) (by simp)
  have aRt : Aligned (replyA t) := by unfold replyA; exact field_aligned ht (by simp) (by simp)
  have w6 : WritesIn st S8 (L.wr (fS13 (L := L) (fS10 (L := L) S8 d rr) t rr) (stA d) sched.TS_RUNNING)
      (fun b => b = rTcbA rr ∨ b = stA d ∨ b = stA t ∨ b = replyA t) := by
    unfold fS13 fS10
    exact ((((((writesIn_wr ar0).trans (writesIn_wr aSd)).trans (writesIn_wr ar0)).trans
      (writesIn_wr aSt)).trans (writesIn_wr aRt)).trans (writesIn_wr aSd)).mono fun b hb => by
        rcases hb with ((((h | h) | h) | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)),
          Or.inr (Or.inl h)]
  refine (((((w1.trans w2).trans w3).trans w4).trans w5).trans w6).mono fun b hb => ?_
  unfold MidW
  rcases hb with ((((h | h) | h) | h) | h) | h
  · rcases h with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]
  · rcases h with h | h | h | h | h
    exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · rcases h with h | h | h | h
    exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))))]

end


/-! ## The tail from the handler running (gen 9) -/

section tail
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The real `t3Pre`: the handler's SC is unblock-checked (or not) to `s15`, then its scheduler links cleared. -/
theorem t3Pre_inv {s14 Y : S} {d : U64} (h : t3Pre st s14 d = ok Y) :
    ∃ s15, (s15 = s14 ∨ sporadic.unblock_check st s14 (L.mem s14 (scA d)) = ok s15) ∧
      Y = L.wr (L.wr s15 (nextA .Sched d) 0#u64) (prevA .Sched d) 0#u64 := by
  unfold t3Pre at h
  rw [eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s14 d), bind_ok] at h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  obtain ⟨s15, h15, h⟩ := bind_eq_ok h
  rw [obj.Tcb.set_sched_next.ok, bind_ok, obj.Tcb.set_sched_prev.ok] at h
  refine ⟨s15, ?_, (ok_inj_ff h).symm⟩
  by_cases hb : b2 = true
  · rw [if_pos hb] at h15
    obtain ⟨c, -, h15⟩ := bind_eq_ok h15
    obtain ⟨b3, -, h15⟩ := bind_eq_ok h15
    by_cases h3 : b3 = true
    · rw [if_pos h3] at h15; exact Or.inr h15
    · rw [if_neg h3] at h15; exact Or.inl (ok_inj_ff h15).symm
  · rw [if_neg hb] at h15; exact Or.inl (ok_inj_ff h15).symm

/-- A word outside the TCBs of `T` and off the endpoint and the reply object's `TCB` word is no `MidW` word. -/
theorem midW_out {T Cs : Set U64} {X : S} {q : Prop} {t ptr d nx rr b : U64} (hTp : TcbPlaced T) (ht : t ∈ T)
    (hd : d ∈ T) (hnx : q → nx ∈ T) (hb : OutsideObjs st T Cs X b)
    (he : b.val + 8 ≤ ptr.val ∨ ptr.val + 16 ≤ b.val) (hEP : EpPlaced T ptr) (hr : b ≠ rTcbA rr) :
    ¬ MidW q t ptr d nx rr b := by
  have f : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → b ≠ core.num.U64.wrapping_add y K := fun y hy K hK e =>
    out_ne_field hb hy (hTp y hy) hK (congrArg UScalar.val e).symm
  have hh : (epHeadA ptr).val = ptr.val := epHeadA_val
  have htv : (epTSA ptr).val = ptr.val + 8 := epTSA_val hEP
  unfold MidW
  rintro (e | e | e | e | e | e | e | e | ⟨hq, e⟩ | ⟨K, -, k2, e⟩ | e | e | e | e)
  · exact f t ht 3376#u64 (by simp) e
  · exact f t ht 3384#u64 (by simp) e
  · exact f t ht 3392#u64 (by simp) e
  · exact f t ht 3400#u64 (by simp) e
  · rw [e, hh] at he; omega
  · rw [e, htv] at he; omega
  · exact f d hd 3496#u64 (by simp) e
  · exact f d hd 3504#u64 (by simp) e
  · exact f nx (hnx hq) 3504#u64 (by simp) e
  · exact f d hd K (by omega) e
  · exact hr e
  · exact f d hd 3328#u64 (by simp) (by rw [e, stA_eq])
  · exact f t ht 3328#u64 (by simp) (by rw [e, stA_eq])
  · exact f t ht 3360#u64 (by simp) e

/-- The TCB offsets the fast path and its tail leave alone (above the registers). -/
def KeepOff (n : Nat) : Prop :=
  3328 < n ∧ n ≠ 3360 ∧ n ≠ 3376 ∧ n ≠ 3384 ∧ n ≠ 3392 ∧ n ≠ 3400 ∧ n ≠ 3480 ∧ n ≠ 3488 ∧ n ≠ 3496 ∧ n ≠ 3504

/-- A TCB word at a `KeepOff` offset is no `MidW` word. -/
theorem midW_tcb {T : Set U64} {q : Prop} {t ptr d nx rr y K' : U64} (hTp : TcbPlaced T) (ht : t ∈ T)
    (hd : d ∈ T) (hnx : q → nx ∈ T) (hy : y ∈ T) (hEP : EpPlaced T ptr)
    (hro : rTcbA rr ≠ core.num.U64.wrapping_add y K') (hK : K'.val < 4096) (ho : KeepOff K'.val) :
    ¬ MidW q t ptr d nx rr (core.num.U64.wrapping_add y K') := by
  obtain ⟨h0, h2, h3, h4, h5, h6, -, -, h9, h10⟩ := ho
  have hyA := hTp y hy
  have f : ∀ x ∈ T, ∀ K : U64, K.val < 4096 → K'.val ≠ K.val →
      core.num.U64.wrapping_add y K' ≠ core.num.U64.wrapping_add x K := fun x hx K hk hne =>
    field_ne hyA (hTp x hx) hK hk (fun _ => hne)
  have ep : ∀ v : U64, (v.val = ptr.val ∨ v.val = ptr.val + 8) → core.num.U64.wrapping_add y K' ≠ v := by
    intro v hv e
    have := congrArg UScalar.val e
    rw [field_val hyA hK] at this
    rcases hEP.disj y hy with h | h <;> omega
  unfold MidW
  rintro (e | e | e | e | e | e | e | e | ⟨hq, e⟩ | ⟨K, -, k2, e⟩ | e | e | e | e)
  · exact f t ht 3376#u64 (by simp) (fun e' => h3 (e'.trans (by simp))) e
  · exact f t ht 3384#u64 (by simp) (fun e' => h4 (e'.trans (by simp))) e
  · exact f t ht 3392#u64 (by simp) (fun e' => h5 (e'.trans (by simp))) e
  · exact f t ht 3400#u64 (by simp) (fun e' => h6 (e'.trans (by simp))) e
  · exact ep _ (Or.inl epHeadA_val) e
  · exact ep _ (Or.inr (epTSA_val hEP)) e
  · exact f d hd 3496#u64 (by simp) (fun e' => h9 (e'.trans (by simp))) e
  · exact f d hd 3504#u64 (by simp) (fun e' => h10 (e'.trans (by simp))) e
  · exact f nx (hnx hq) 3504#u64 (by simp) (fun e' => h10 (e'.trans (by simp))) e
  · exact f d hd K (by omega) (by omega) e
  · exact hro e.symm
  · exact f d hd 3328#u64 (by simp) (by simp; omega) (by rw [e, stA_eq])
  · exact f t ht 3328#u64 (by simp) (by simp; omega) (by rw [e, stA_eq])
  · exact f t ht 3360#u64 (by simp) (fun e' => h2 (e'.trans (by simp))) e

/-- A word of this core's node is no `MidW` word. -/
theorem midW_node {T Cs : Set U64} {X : S} {q : Prop} {t ptr d nx rr o : U64} (hTp : TcbPlaced T) (ht : t ∈ T)
    (hd : d ∈ T) (hnx : q → nx ∈ T) (hN : NodePlaced st T X (L.cpu X)) (ho : o.val < 4288)
    (hEN : EpOutNodes st Cs X ptr) (hcC : L.cpu X ∈ Cs) (hEP : EpPlaced T ptr)
    (hro : rTcbA rr ≠ L.nodeAt X (L.cpu X) o) : ¬ MidW q t ptr d nx rr (L.nodeAt X (L.cpu X) o) := by
  have f : ∀ x ∈ T, ∀ K : U64, K.val < 4096 → L.nodeAt X (L.cpu X) o ≠ core.num.U64.wrapping_add x K :=
    fun x hx K hK => node_ne_field hN ho hx (hTp x hx) hK
  have ep : ∀ v : U64, (v.val = ptr.val ∨ v.val = ptr.val + 8) → L.nodeAt X (L.cpu X) o ≠ v := by
    intro v hv e
    have := congrArg UScalar.val e
    rw [nodeAt_val hN ho] at this
    rcases hEN.1 _ hcC with h | h <;> omega
  unfold MidW
  rintro (e | e | e | e | e | e | e | e | ⟨hq, e⟩ | ⟨K, -, k2, e⟩ | e | e | e | e)
  · exact f t ht 3376#u64 (by simp) e
  · exact f t ht 3384#u64 (by simp) e
  · exact f t ht 3392#u64 (by simp) e
  · exact f t ht 3400#u64 (by simp) e
  · exact ep _ (Or.inl epHeadA_val) e
  · exact ep _ (Or.inr (epTSA_val hEP)) e
  · exact f d hd 3496#u64 (by simp) e
  · exact f d hd 3504#u64 (by simp) e
  · exact f nx (hnx hq) 3504#u64 (by simp) e
  · exact f d hd K (by omega) e
  · exact hro e.symm
  · exact f d hd 3328#u64 (by simp) (by rw [e, stA_eq])
  · exact f t ht 3328#u64 (by simp) (by rw [e, stA_eq])
  · exact f t ht 3360#u64 (by simp) e

/-! ### `set_vm_root`'s read words for a handler that runs no VCPU -/

/-- The words AArch64's `set_vm_root d` reads at `X` when `d` runs no VCPU (P1's `VmOff` list without the guest
words). -/
def VmRdW (X : S) (d b : U64) : Prop :=
  b = vcA d ∨ b = vtA d ∨ b = core.num.U64.wrapping_add (vtA d) 8#u64 ∨ b = hvA d ∨
    b = core.num.U64.wrapping_add (hvA d) 8#u64 ∨ b = krA (L := L) X ∨ b = stA d ∨ b = runVcpuA d ∨
    ∃ hi : U64, hi.val < 128 ∧ (b = atAF (L.ksb X) hi ∨ ∃ lo : U64, lo.val < 512 ∧
      L.mem X (atAF (L.ksb X) hi) ≠ 0#u64 ∧ b = peAF (L.mem X (atAF (L.ksb X) hi)) lo)

theorem vmOff_of {X : S} {d q : U64} (hq : Aligned q) (hrv : L.mem X (runVcpuA d) = 0#u64)
    (hw : ∀ b, VmRdW (L := L) X d b → Aligned b ∧ q ≠ b) : VmOff (L := L) X d q where
  hA := hq
  vc := hw _ (Or.inl rfl)
  sl := ⟨hw _ (Or.inr (Or.inl rfl)), hw _ (Or.inr (Or.inr (Or.inl rfl)))⟩
  hv := ⟨hw _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  kr := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  tab := fun hi hhi =>
    ⟨hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hhi, Or.inl rfl⟩)))))))),
      fun lo hlo hne =>
        hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hhi, Or.inr ⟨lo, hlo, hne, rfl⟩⟩))))))))⟩
  st := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  rv := hw _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  gt := fun h => absurd hrv h
  gs := fun h => absurd hrv h

/-- **`VmRootR` for a handler that runs no VCPU**: its read words are aligned words of `R`, and some aligned word
`q0` is off them. -/
theorem vmRootR_of {R : U64 → Prop} {X : S} {d q0 : U64} (hrv : L.mem X (runVcpuA d) = 0#u64)
    (h0 : Aligned q0 ∧ ∀ b, VmRdW (L := L) X d b → q0 ≠ b)
    (hR : ∀ b, VmRdW (L := L) X d b → Aligned b ∧ R b) : VmRootR (L := L) R X d :=
  ⟨⟨q0, vmOff_of h0.1 hrv fun b hb => ⟨(hR b hb).1, h0.2 b hb⟩⟩,
    fun q hq hn => vmOff_of hq hrv fun b hb => ⟨(hR b hb).1, fun e => hn (by rw [e]; exact (hR b hb).2)⟩⟩

/-- `VmRootR` moves to a state with the same kernel base, the ASID table words kept and no run VCPU. -/
theorem VmRootR.keep {R : U64 → Prop} {X Y : S} {d : U64} (h : VmRootR (L := L) R X d) (hk : L.ksb Y = L.ksb X)
    (hrv : L.mem Y (runVcpuA d) = 0#u64)
    (htab : ∀ hi : U64, hi.val < 128 → L.mem Y (atAF (L.ksb X) hi) = L.mem X (atAF (L.ksb X) hi)) :
    VmRootR (L := L) R Y d := by
  have k : ∀ q, VmOff (L := L) X d q → VmOff (L := L) Y d q := fun q o =>
    { hA := o.hA, vc := o.vc, sl := o.sl, hv := o.hv
      kr := by unfold krA; rw [hk]; exact o.kr
      tab := fun hi hhi => by rw [hk, htab hi hhi]; exact o.tab hi hhi
      st := o.st, rv := o.rv, gt := fun h0 => absurd hrv h0, gs := fun h0 => absurd hrv h0 }
  obtain ⟨⟨q, o⟩, h2⟩ := h
  exact ⟨⟨q, k q o⟩, fun q hq hn => k q (h2 q hq hn)⟩

end tail

section tailG
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

/-- **The words the tail reads and writes** (x86_64 `VmTailAcc`; AArch64: `set_vm_root`'s read set `VmRootR`), at the
state `s` the fast path is entered, with `dest` the handler and `Z` the SC sizes. -/
structure VmTailAcc (Z : U64 → Nat) (R W : U64 → Prop) (s : S) (dest : U64) : Prop where
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeAt s (L.cpu s) o) ∧ W (L.nodeAt s (L.cpu s) o)
  dt : R (core.num.U64.wrapping_add (L.ksb s) layout.ks.DOMAIN_TIME)
  vr : VmRootR (L := L) R s dest
  dsc0 : R (scA dest)
  diq : R (inqA dest)
  dyt : R (yieldA dest)
  dst : R (stA dest)
  dfi : R (regA dest layout.reg.FAULT_IP)
  dni : W (regA dest layout.reg.NEXT_IP)
  dsw : W (core.num.U64.wrapping_add dest 3480#u64) ∧ W (core.num.U64.wrapping_add dest 3488#u64)
  spo : R (sporA (L.mem s (scA dest)))
  dsc : ScAcc R W (L.mem s (scA dest)) (Z (L.mem s (scA dest)))
  csc : ScAcc R W (L.cscW s) (Z (L.cscW s))
  tm : L.mem s (tmA (L := L) s) ≠ 0#u64 → R (core.num.U64.wrapping_add (L.mem s (tmA (L := L) s)) 3528#u64)
  rh : L.mem s (rhA (L := L) s) ≠ 0#u64 → R (scA (L.mem s (rhA (L := L) s))) ∧
    ∀ b, Aligned b → InSC (L.mem s (scA (L.mem s (rhA (L := L) s))))
      (Z (L.mem s (scA (L.mem s (rhA (L := L) s))))) b → R b

variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 4000000 in
/-- **The fault fast path's tail on `gS`, its writes up to `s14` given** (`faultTail3.guardVm` with `VmMid14`
replaced by `W14`: `MidW` and words `Ex` off `Ω`, the TCBs and this core's node). -/
theorem faultTail3.guardW {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {X s14 : S} {a : A} {t ptr badge d rr : U64}
    {r : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hAs : AsidOff (L := L) Ω Sg X) (hpH : H ptr = some .ep)
    (htT : t ∈ T) (hc : FaultChecks st X t ptr badge d rr)
    (hy0 : L.mem X (yieldA d) = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64)
    (K : VmTailAcc (L := L) Z R W X d) (hSW : SWr gS st d sched.TS_RUNNING)
    {Ex : U64 → Prop}
    (W14 : WritesIn st X s14 (fun b => MidW ((L.epQ X ptr).end ≠ d) t ptr d (L.mem X (nextA .Ep d)) rr b ∨ Ex b))
    (hEo : ∀ b ∈ Ω, ¬ Ex b)
    (hEt : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → ¬ Ex (core.num.U64.wrapping_add y K'))
    (hEn : ∀ o : U64, o.val < 4288 → ¬ Ex (L.nodeAt X (L.cpu X) o))
    (h : faultTail3 st ar s14 a d = ok r) :
    faultTail3 gS ar s14 a d = ok r := by
  -- the queue, the reply object and the endpoint at `X`
  have hst1 : L.epState X ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans hc.ep)
  have hhd : d = L.mem X (epHeadA ptr) := ok_inj_ff (hc.head.symm.trans (ep_head_ok _ ptr))
  have Qf := vm_qf hI hpH hst1 hhd
  obtain ⟨hdT, -, hds⟩ := Qf d (Or.inl rfl)
  have hrr : rr = L.mem X (replyA d) :=
    ok_inj_ff (hc.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ d)))
  have hEP := vm_epPl hI hpH
  obtain ⟨⟨Q, RQ, hSQ⟩, hB, ⟨hO, hRI, hXe⟩, hSg, hS⟩ := hI
  have hrR : rr ∈ Rp := by rw [hrr]; exact (hRI.recv d hdT hds (by rw [← hrr]; exact hc.r0)).1
  have hrP := hO.rp rr hrR
  have hT := hSQ.tcbs
  have hN := hSQ.nodes _ hSQ.cur
  have hcC := hSQ.cur
  have hΩ := hSQ.omega
  have htA := hT _ htT
  have hdA := hT d hdT
  obtain ⟨E, EQ, w1, -, w3, -, -, w6⟩ := hSQ.eps
  have hpE : ptr ∈ E := (w6.2.2.1 ptr).2 (Or.inl hpH)
  have hEN := (w1 ptr hpE).2.1
  have hEΩ := w3 ptr hpE
  have HF := here_facts (L := L) hc.here
  have hX0 := hXe.toScExtra0
  -- the SCs
  have scΩ : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → b ∈ Ω := fun c hc' b hb hin => hO.scW c hc' b hb hin
  have scSg : ∀ c ∈ Scs, ∀ b, Aligned b → InSC c (Z c) b → b ∈ Sg := fun c hc' b hb hin =>
    (hS.all c hc').2.2 b hb hin
  have hdsc : L.mem X (scA d) ∈ Scs := (hX0.bound d hdT HF.sc).1
  have hact : L.mem X (scA d) ∈ Ac :=
    hB.sact d hdT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hds)))))))) HF.sc
  have hWX : RefillsWF st X (L.mem X (scA d)) (Z (L.mem X (scA d))) :=
    (hS.all _ hdsc).1 ((hS.act _ hdsc).1 hact)
  -- the reply object's `TCB` word
  have hrv' : (rTcbA rr).val = rr.val := rTcbA_val hrP
  have ar0 : Aligned (rTcbA rr) := by unfold Aligned; rw [hrv']; omega
  have hrS : rTcbA rr ∈ Sg := hO.rpW rr hrR _ ar0 (by rw [hrv']) (by rw [hrv']; omega)
  have hrΩ : rTcbA rr ∈ Ω := hS.sub _ hrS
  have nrt : ∀ c ∈ Scs, ∀ b, InSC c (Z c) b → b ≠ rTcbA rr := fun c hc' b hin e => by
    have := hO.rpSc rr hrR c hc'
    rw [e] at hin; unfold InSC at hin; rw [hrv'] at hin; omega
  have hroT : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → rTcbA rr ≠ core.num.U64.wrapping_add y K' :=
    fun y hy K' hK e => out_ne_field (hΩ _ hrΩ) hy (hT y hy) hK (congrArg UScalar.val e).symm
  -- the fast path's writes up to `s14`
  have hnxT : (L.epQ X ptr).end ≠ d → L.mem X (nextA .Ep d) ∈ T := fun hq => (Qf _ (Or.inr ⟨hq, rfl⟩)).1
  have k14 : L.ksb s14 = L.ksb X := W14.1
  have c14 : L.cpu s14 = L.cpu X := W14.2.1
  have kΩ14 : ∀ b ∈ Ω, b ≠ rTcbA rr → L.mem s14 b = L.mem X b := fun b hb hr =>
    W14.mem_eq (hΩ b hb).1 fun hm => hm.elim (midW_out hT htT hdT hnxT (hΩ b hb) (hEΩ b hb) hEP hr) (hEo b hb)
  have kT14 : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → KeepOff K'.val →
      L.mem s14 (core.num.U64.wrapping_add y K') = L.mem X (core.num.U64.wrapping_add y K') :=
    fun y hy K' hK h8 ho => W14.mem_eq (field_aligned (hT y hy) hK h8)
      fun hm => hm.elim (midW_tcb hT htT hdT hnxT hy hEP (hroT y hy K' hK) hK ho) (hEt y hy K' hK)
  have esc14 : L.mem s14 (scA d) = L.mem X (scA d) := by
    rw [scA_eq]; exact kT14 d hdT 3464#u64 (by simp) (by simp) (by simp [KeepOff])
  have hW14 : RefillsWF st s14 (L.mem X (scA d)) (Z (L.mem X (scA d))) :=
    hWX.agree fun b hb hin => kΩ14 b (scΩ _ hdsc b hb hin) (nrt _ hdsc b hin)
  have nA14 : L.nodeA s14 layout.node.REPROGRAM = L.nodeAt X (L.cpu X) layout.node.REPROGRAM := by
    unfold LawfulStore.nodeA; rw [c14, nodeAt_of_ksb k14]
  have hrep14 : Aligned (L.nodeA s14 layout.node.REPROGRAM) ∧
      Outside (L.nodeA s14 layout.node.REPROGRAM) (L.mem X (scA d)) (Z (L.mem X (scA d))) := by
    rw [nA14]
    exact ⟨nodeAt_aligned hN (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM]),
      node_out_place (scΩ _ hdsc) hΩ hcC hN (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])⟩
  -- the real tail up to `switch_to`
  have h0 := h
  rw [faultTail3_pre] at h
  obtain ⟨Y, hY, hsw⟩ := bind_eq_ok h
  obtain ⟨s15, h15, eY⟩ := t3Pre_inv hY
  rw [esc14] at h15
  have W15 : WritesIn st s14 s15 (fun b => InRing (L.mem X (scA d)) (Z (L.mem X (scA d))) b ∨
      b = L.nodeA s14 layout.node.REPROGRAM) ∧ RefillsWF st s15 (L.mem X (scA d)) (Z (L.mem X (scA d))) := by
    rcases h15 with rfl | h15
    · exact ⟨WritesIn.refl _ _, hW14⟩
    · exact ⟨post_of_ok (sporadic.unblock_check.fr hW14 hrep14) h15,
        post_of_ok (sporadic.unblock_check.wf hW14 hrep14) h15⟩
  have nA : Aligned (nextA .Sched d) := by unfold nextA nextOff; exact field_aligned hdA (by simp) (by simp)
  have pA : Aligned (prevA .Sched d) := by unfold prevA prevOff; exact field_aligned hdA (by simp) (by simp)
  have WY : WritesIn st s15 Y (fun b => b = nextA .Sched d ∨ b = prevA .Sched d) := by
    rw [eY]; exact (writesIn_wr nA).trans (writesIn_wr pA)
  have WXY := (W14.trans W15.1).trans WY
  have kY : L.ksb Y = L.ksb X := WXY.1
  have cY : L.cpu Y = L.cpu X := WXY.2.1
  -- what `Y` keeps
  have kΩY : ∀ b ∈ Ω, b ≠ rTcbA rr → ¬ InRing (L.mem X (scA d)) (Z (L.mem X (scA d))) b →
      L.mem Y b = L.mem X b := fun b hb hr hR => WXY.mem_eq (hΩ b hb).1 (by
    rintro (((hm | hm) | hR' | e) | e | e)
    · exact midW_out hT htT hdT hnxT (hΩ b hb) (hEΩ b hb) hEP hr hm
    · exact hEo b hb hm
    · exact hR hR'
    · rw [nA14] at e
      exact out_ne_node (hΩ b hb) hcC hN (by simp [layout.node.REPROGRAM]) (congrArg UScalar.val e).symm
    · exact out_ne_field (hΩ b hb) hdT hdA (K := 3480#u64) (by simp) (congrArg UScalar.val e).symm
    · exact out_ne_field (hΩ b hb) hdT hdA (K := 3488#u64) (by simp) (congrArg UScalar.val e).symm)
  have kTY : ∀ y ∈ T, ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → KeepOff K'.val →
      L.mem Y (core.num.U64.wrapping_add y K') = L.mem X (core.num.U64.wrapping_add y K') := by
    intro y hy K' hK h8 ho
    have hyA := hT y hy
    refine WXY.mem_eq (field_aligned hyA hK h8) ?_
    rintro (((hm | hm) | hR | e) | e | e)
    · exact midW_tcb hT htT hdT hnxT hy hEP (hroT y hy K' hK) hK ho hm
    · exact hEt y hy K' hK hm
    · exact out_ne_field (hΩ _ (scΩ _ hdsc _ (field_aligned hyA hK h8) ⟨by have := hR.1; omega, hR.2⟩)) hy hyA hK rfl
    · rw [nA14] at e
      exact node_ne_field hN (by simp [layout.node.REPROGRAM]) hy hyA hK e.symm
    · exact field_ne hyA hdA hK (K2 := 3480#u64) (by simp) (fun _ => by simpa using ho.2.2.2.2.2.2.1) e
    · exact field_ne hyA hdA hK (K2 := 3488#u64) (by simp) (fun _ => by simpa using ho.2.2.2.2.2.2.2.1) e
  have kNY : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 56 →
      L.mem Y (L.nodeAt X (L.cpu X) o) = L.mem X (L.nodeAt X (L.cpu X) o) := by
    intro o ho h8 h56
    refine WXY.mem_eq (nodeAt_aligned hN ho h8) ?_
    rintro (((hm | hm) | hR | e) | e | e)
    · exact midW_node hT htT hdT hnxT hN ho hEN hcC hEP
        (fun e => out_ne_node (hΩ _ hrΩ) hcC hN ho (congrArg UScalar.val e.symm)) hm
    · exact hEn o ho hm
    · exact out_ne_node (hΩ _ (scΩ _ hdsc _ (nodeAt_aligned hN ho h8) ⟨by have := hR.1; omega, hR.2⟩)) hcC hN ho rfl
    · rw [nA14] at e
      have := congrArg UScalar.val e
      rw [nodeAt_val hN ho, nodeAt_val hN (by simp [layout.node.REPROGRAM])] at this
      simp [layout.node.REPROGRAM] at this; omega
    · exact node_ne_field hN ho hdT hdA (K := 3480#u64) (by simp) e
    · exact node_ne_field hN ho hdT hdA (K := 3488#u64) (by simp) e
  have eNY : ∀ o, L.nodeAt Y (L.cpu Y) o = L.nodeAt X (L.cpu X) o := fun o => by rw [cY, nodeAt_of_ksb kY]
  have ecY : L.cscW Y = L.cscW X := by
    unfold LawfulStore.cscW LawfulStore.nodeA
    rw [eNY]
    exact kNY _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])
  have escY : L.mem Y (scA d) = L.mem X (scA d) := by
    rw [scA_eq]; exact kTY d hdT 3464#u64 (by simp) (by simp) (by simp [KeepOff])
  have eyY : L.mem Y (yieldA d) = 0#u64 := by
    rw [show yieldA d = core.num.U64.wrapping_add d 3472#u64 from rfl,
      kTY d hdT 3472#u64 (by simp) (by simp) (by simp [KeepOff])]
    exact hy0
  have erY : L.mem Y (runVcpuA d) = 0#u64 := by
    rw [show runVcpuA d = core.num.U64.wrapping_add d 3672#u64 from rfl,
      kTY d hdT 3672#u64 (by simp) (by simp) (by simp [KeepOff])]
    exact hrv
  have hWY : RefillsWF st Y (L.mem X (scA d)) (Z (L.mem X (scA d))) :=
    W15.2.agree fun b hb hin => WY.mem_eq hb (by
      have hbo := hΩ _ (scΩ _ hdsc b hb hin)
      rintro (e | e)
      · exact out_ne_field hbo hdT hdA (K := 3480#u64) (by simp) (congrArg UScalar.val e).symm
      · exact out_ne_field hbo hdT hdA (K := 3488#u64) (by simp) (congrArg UScalar.val e).symm)
  have P : TailPld (L := L) T Cs Ω Y d := (⟨hT, hdT, hN, hcC, hΩ⟩ : TailPld (L := L) T Cs Ω X d).ksb kY cY
  -- the current SC
  have hcs : L.cscW X ∈ Scs := hX0.cur
  have hcq0 : SCq st X Ω (L.cscW X) (Z (L.cscW X)) := by
    obtain ⟨hP, hz⟩ := hO.sc _ hcs
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    obtain ⟨a1, a2, a3⟩ := maxA_facts hO hcs
    exact ⟨(hS.all _ hcs).1, scΩ _ hcs,
      ⟨⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩, by unfold Aligned; rw [hv, hcv]; omega⟩, ⟨a2, a3⟩, a1⟩
  have scY : ∀ q ∈ Scs, q ≠ L.mem X (scA d) → ∀ b, Aligned b → InSC q (Z q) b → L.mem Y b = L.mem X b := by
    intro q hq hne b hb hin
    refine kΩY b (scΩ _ hq b hb hin) (nrt _ hq b hin) fun hR => ?_
    have := hO.scDisj _ hq _ hdsc hne
    unfold InSC at hin; unfold InRing at hR; omega
  have hcY : SCq st Y Ω (L.cscW Y) (Z (L.cscW Y)) := by
    rw [ecY]
    refine ⟨fun hm => ?_, hcq0.2.1, hcq0.2.2⟩
    by_cases hcd : L.cscW X = L.mem X (scA d)
    · rw [hcd]; exact hWY
    · have agC := scY _ hcs hcd
      have em : L.rmax Y (L.cscW X) = L.rmax X (L.cscW X) := by
        obtain ⟨a1, a2, a3⟩ := maxA_facts hO hcs
        exact agC _ a1 ⟨a2, a3⟩
      exact (hcq0.1 (em ▸ hm)).agree agC
  have htY : L.mem Y (scA d) ≠ L.cscW Y → SCin st Y Ω (L.mem Y (scA d)) (Z (L.mem Y (scA d))) ∧
      ∀ b, InSC (L.mem Y (scA d)) (Z (L.mem Y (scA d))) b → Outside b (L.cscW Y) (Z (L.cscW Y)) := by
    rw [escY, ecY]
    intro hne
    refine ⟨⟨hWY, scΩ _ hdsc⟩, fun b hin => ?_⟩
    have := hO.scDisj _ hdsc _ hcs hne
    unfold InSC at hin; unfold Outside; omega
  have hactY : L.mem Y (scA d) = L.cscW Y → L.rmax Y (L.cscW Y) ≠ 0#u64 := by
    intro e
    rw [← e, escY]
    intro h0
    have hm := hWY.min_le
    rw [h0] at hm
    simp [sporadic.MIN_REFILLS] at hm
  -- the release head and the earliest timer
  have hrhY : L.mem Y (rhA (L := L) Y) = L.mem X (rhA (L := L) X) := by
    show L.mem Y (L.nodeAt Y (L.cpu Y) _) = _
    rw [eNY]
    exact kNY _ (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD])
  have htmY : L.mem Y (tmA (L := L) Y) = L.mem X (tmA (L := L) X) := by
    show L.mem Y (L.nodeAt Y (L.cpu Y) _) = _
    rw [eNY]
    exact kNY _ (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
  have rhF : L.mem X (rhA (L := L) X) ≠ 0#u64 → L.mem X (rhA (L := L) X) ∈ T ∧
      L.mem X (scA (L.mem X (rhA (L := L) X))) ∈ Scs ∧ L.mem X (scA (L.mem X (rhA (L := L) X))) ∈ Ac := by
    intro h0
    have hq := hSQ.release _ hcC
    have hhd : (L.relQ X (L.cpu X)).head = (RQ (L.cpu X)).headD 0#u64 := hq.head
    cases hl : RQ (L.cpu X) with
    | nil => rw [hl] at hhd; exact absurd hhd h0
    | cons y ys =>
      rw [hl] at hhd
      have e : L.mem X (rhA (L := L) X) = y := hhd
      have hyR : y ∈ RQ (L.cpu X) := by rw [hl]; simp
      have hyT := hq.mem y hyR
      have haf := hSQ.inR _ hcC y hyR
      have hfl : (L.mem X (inqA y) &&& sched.Q_RELEASE) ≠ 0#u64 :=
        (hSQ.released y hyT).2 (by rw [haf]; exact hyR)
      have hs0 := hB.r y hyT hfl
      rw [e]
      exact ⟨hyT, (hX0.bound y hyT hs0).1, hB.sact y hyT (Or.inr (Or.inl hfl)) hs0⟩
  have hrhG : L.mem Y (rhA (L := L) Y) ≠ 0#u64 → L.mem Y (rhA (L := L) Y) ∈ T ∧
      R (scA (L.mem Y (rhA (L := L) Y))) ∧
      ∃ zq, SCin st Y Ω (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq ∧
        (∀ b, Aligned b → InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq b → R b) ∧
        (L.mem Y (scA (L.mem Y (rhA (L := L) Y))) ≠ L.cscW Y →
          ∀ b, InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq b → Outside b (L.cscW Y) (Z (L.cscW Y))) ∧
        (L.mem Y (scA (L.mem Y (rhA (L := L) Y))) ≠ L.mem Y (scA d) → L.mem Y (scA d) ≠ L.cscW Y →
          ∀ b, InSC (L.mem Y (scA (L.mem Y (rhA (L := L) Y)))) zq b →
            Outside b (L.mem Y (scA d)) (Z (L.mem Y (scA d)))) := by
    rw [hrhY]
    intro h0
    obtain ⟨hyT, hqS, hqA⟩ := rhF h0
    obtain ⟨kr1, kr2⟩ := K.rh h0
    have esY : L.mem Y (scA (L.mem X (rhA (L := L) X))) = L.mem X (scA (L.mem X (rhA (L := L) X))) := by
      rw [scA_eq]; exact kTY _ hyT 3464#u64 (by simp) (by simp) (by simp [KeepOff])
    rw [esY, escY, ecY]
    generalize L.mem X (scA (L.mem X (rhA (L := L) X))) = q at hqS hqA kr2 ⊢
    refine ⟨hyT, kr1, Z q, ⟨?_, scΩ _ hqS⟩, kr2, ?_, ?_⟩
    · by_cases hqd : q = L.mem X (scA d)
      · rw [hqd]; exact hWY
      · exact ((hS.all _ hqS).1 ((hS.act _ hqS).1 hqA)).agree (scY q hqS hqd)
    · intro hne b hin
      have := hO.scDisj _ hqS _ hcs hne
      unfold InSC at hin; unfold Outside; omega
    · intro hne _ b hin
      have := hO.scDisj _ hqS _ hdsc hne
      unfold InSC at hin; unfold Outside; omega
  have htmG : L.mem Y (tmA (L := L) Y) ≠ 0#u64 → L.mem Y (tmA (L := L) Y) ∈ T ∧
      R (core.num.U64.wrapping_add (L.mem Y (tmA (L := L) Y)) 3528#u64) := by
    rw [htmY]
    intro h0
    exact ⟨(hX0.tm.min _ hcC).resolve_left h0, K.tm h0⟩
  -- `set_vm_root`'s words
  have hRV : VmRootR (L := L) R Y d := K.vr.keep kY erY fun hi hhi => by
    obtain ⟨hΩa, hSa, -⟩ := hAs hi hhi
    exact kΩY _ hΩa (fun e => hSa (e ▸ hrS))
      fun hR => hSa (scSg _ hdsc _ (hΩ _ hΩa).1 ⟨by have := hR.1; omega, hR.2⟩)
  have hNdY : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → R (L.nodeA Y o) ∧ W (L.nodeA Y o) := fun o ho h8 => by
    show R (L.nodeAt Y (L.cpu Y) o) ∧ W (L.nodeAt Y (L.cpu Y) o)
    rw [eNY]; exact K.nd o ho h8
  have hSw := fastpath.switch_to.guard (gS := gS) hA Y a P hcY htY hactY eyY hrhG htmG hRV hNdY
    (by rw [kY]; exact K.dt) (by rw [ecY]; exact K.csc) (fun _ => by rw [escY]; exact K.dsc)
    K.dsc0 K.dyt K.dst K.dfi K.dni hSW K.diq
  -- `t3Pre` on `gS`
  have hpre := t3Pre.guard (gS := gS) s14 d K.dsc0 (by rw [esc14]; exact K.spo)
    (by rw [c14, nodeAt_of_ksb k14]
        exact (K.nd _ (by simp [layout.node.CUR_SC]) (by simp [layout.node.CUR_SC])).1)
    (fun _ => by
      rw [esc14]
      refine sporadic.unblock_check.guardS K.dsc hW14 hrep14 ?_ ?_
      · show R (L.nodeAt s14 (L.cpu s14) _)
        rw [c14, nodeAt_of_ksb k14]
        exact (K.nd _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])).1
      · rw [nA14]
        exact (K.nd _ (by simp [layout.node.REPROGRAM]) (by simp [layout.node.REPROGRAM])).2)
    K.dsw.1 K.dsw.2
  refine (faultTail3.guard_eq (gS := gS) ar s14 a d hpre fun s17 h17 => ?_).trans h0
  obtain rfl : s17 = Y := ok_inj_ff (h17.symm.trans hY)
  exact hSw

set_option maxHeartbeats 4000000 in
/-- **The VM-fault fast path's tail on `gS`** (x86_64 `faultTail3.guardVm`, AArch64's own text): from the state
`s14` with the handler `d` `Running` (`VmMid14` from the post-`update_timestamp` state `X`), `faultTail3` on `gS` is
the real run, when `gS` answers `VmTailAcc`'s words as `st` and the handler's `STATE` write (`SWr`), under `BXI` and
`AsidOff` at `X`, the handler yielding to no SC and running no VCPU. -/
theorem faultTail3.guardVm {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {X s14 : S} {a : A} {addr code : U64} {ins : Bool} {ptr badge d rr : U64}
    {r : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hAs : AsidOff (L := L) Ω Sg X) (hpH : H ptr = some .ep)
    (hc : FaultChecks st X (L.curW X) ptr badge d rr)
    (hy0 : L.mem X (yieldA d) = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64)
    (K : VmTailAcc (L := L) Z R W X d) (hSW : SWr gS st d sched.TS_RUNNING)
    (hM : VmMid14 st ar X a (L.curW X) (error.Fault.VmFault addr code ins) ptr badge d rr s14)
    (h : faultTail3 st ar s14 a d = ok r) :
    faultTail3 gS ar s14 a d = ok r := by
  have hst1 : L.epState X ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans hc.ep)
  have hhd : d = L.mem X (epHeadA ptr) := ok_inj_ff (hc.head.symm.trans (ep_head_ok _ ptr))
  have Qf := vm_qf hI hpH hst1 hhd
  obtain ⟨hdT, -, hds⟩ := Qf d (Or.inl rfl)
  have hrr : rr = L.mem X (replyA d) :=
    ok_inj_ff (hc.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ d)))
  have hEP := vm_epPl hI hpH
  have hI' := hI
  obtain ⟨⟨Q, RQ, hSQ⟩, -, ⟨hO, hRI, -⟩, -, -⟩ := hI'
  have hrR : rr ∈ Rp := by rw [hrr]; exact (hRI.recv d hdT hds (by rw [← hrr]; exact hc.r0)).1
  have hrv' : (rTcbA rr).val = rr.val := rTcbA_val (hO.rp rr hrR)
  have ar0 : Aligned (rTcbA rr) := by unfold Aligned; rw [hrv']; have := hO.rp rr hrR; omega
  have hT := hSQ.tcbs
  have htT : L.curW X ∈ T := hSQ.curT
  have hnxT : (L.epQ X ptr).end ≠ d → L.mem X (nextA .Ep d) ∈ T := fun hq => (Qf _ (Or.inr ⟨hq, rfl⟩)).1
  have hh : (epHeadA ptr).val = ptr.val := epHeadA_val
  have htv : (epTSA ptr).val = ptr.val + 8 := epTSA_val hEP
  have ah : Aligned (epHeadA ptr) := by unfold Aligned; rw [hh]; exact hEP.align
  have aT : Aligned (epTSA ptr) := by unfold Aligned; rw [htv]; have := hEP.align; omega
  have nE : ∀ v : U64, (v.val = ptr.val ∨ v.val = ptr.val + 8) → ∀ K : U64, K.val < 4096 →
      v ≠ core.num.U64.wrapping_add (L.curW X) K := by
    intro v hv K hK e
    have := congrArg UScalar.val e
    rw [field_val (hT _ htT) hK] at this
    rcases hEP.disj _ htT with h | h <;> omega
  have W14 := vmMid14_wi (hT _ htT) (hT d hdT) ah aT ar0 (nE _ (Or.inl hh)) (nE _ (Or.inr htv))
    (fun hq => hT _ (hnxT hq)) hM
  exact faultTail3.guardW (gS := gS) ar hA hI hAs hpH htT hc hy0 hrv K hSW (Ex := fun _ => False)
    (W14.mono fun _ hb => Or.inl hb) (fun _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ h => h) h

end tailG

/-! ## `VmTailAcc` for the VM path's sets, and `vm_acc` -/

section acc
open Fl4ProofsA64.P2.OwnMap (KLayout GateField TimerField GField fld region)
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}
  {s : S}

theorem wadd_wadd {d a b c : U64} (hd : TcbAddr d) (ha : a.val < 4096) (hc : c.val < 4096)
    (h : a.val + b.val = c.val) :
    core.num.U64.wrapping_add (core.num.U64.wrapping_add d a) b = core.num.U64.wrapping_add d c := by
  apply UScalar.eq_of_val_eq
  rw [field_val hd hc]
  have := hd.fits
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, field_val hd ha]
  omega

theorem vtA_eq (d : U64) : vtA d = core.num.U64.wrapping_add d 32#u64 := by
  unfold vtA; congr 1
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_mul_val_eq, layout.tcb.SLOT_VTABLE, layout.cte.SIZE, U64.size_def, U64.numBits]

theorem hvA_eq (d : U64) : hvA d = core.num.U64.wrapping_add d 192#u64 := by
  unfold hvA; congr 1
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_mul_val_eq, layout.tcb.SLOT_HIGH_VSPACE, layout.cte.SIZE, U64.size_def, U64.numBits]

set_option maxHeartbeats 1000000 in
/-- **`VmTailAcc` for `VmRS K Locks s` / `VmWS K Locks s`** at the state `X` after the entry's `update_timestamp`
(x86_64 `VmMidF.tailAcc`), for a handler `d` of `T` homed here with an SC. -/
theorem VmPre.tailAcc (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {a a1 : A}
    {X : S} (eu : sched.update_timestamp st ar s a = ok (X, a1)) {d : U64} (hdT : d ∈ T)
    (haff : L.mem X (affA d) = L.cpu X) (hsc0 : L.mem X (scA d) ≠ 0#u64)
    (hrv : L.mem X (runVcpuA d) = 0#u64) {W : U64 → Prop} (hW : ∀ b, VmWd K b → VmWS (st := st) K Locks s b → W b) :
    VmTailAcc (L := L) Z (VmRS (st := st) K Locks s) W X d := by
  have HY := P.hyp a X a1 eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  obtain ⟨eX, -⟩ := Prod.mk.inj (ok_inj_ff eu)
  subst eX
  have hN := P.np
  have hdK := P.hT d hdT
  have hdA := P.lay.tcbA d hdK
  obtain ⟨⟨Q, Rq, hSQ⟩, -, ⟨hO, -, hXe⟩, hSg, -⟩ := P.bxi
  have hX0 := hXe.toScExtra0
  have uT : ∀ off : U64, 224 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
      L.mem (utW (L := L) s n) (fld d off) = L.mem s (fld d off) := fun off h1 h2 h8 => P.utTcb n hdK h1 h2 h8
  have haffs : L.mem s (affA d) = L.cpu s := by
    rw [← utW_cpu s n, ← haff]; exact (uT 3520#u64 (by simp) (by simp) (by simp)).symm
  have esc : L.mem (utW (L := L) s n) (scA d) = L.mem s (scA d) := uT 3464#u64 (by simp) (by simp) (by simp)
  have hne : L.mem s (scA d) ≠ 0#u64 := by rw [← esc]; exact hsc0
  have hdsc : L.mem s (scA d) ∈ Scs := (hX0.bound d hdT hne).1
  have hdacc := P.scacc hdsc ((P.affSc d hdT hne).trans haffs)
  have hH : ∀ off : U64, 224 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VmRS (st := st) K Locks s (fld d off) ∧ VmWS (st := st) K Locks s (fld d off) :=
    fun off h1 h2 h8 hg htm hG => ⟨P.rdHome hdK haffs h1 h2 h8 hg htm hG, P.wsHome hdK haffs h1 h2 h8 hg htm hG⟩
  have hreg : ∀ q : U64, q.val < 384 → VmRS (st := st) K Locks s (regA d q) ∧ W (regA d q) := by
    intro q hq
    obtain ⟨K', hK', e⟩ := regA_eq hdA hq
    rw [e]
    have := hH K' (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)
    exact ⟨this.1, hW _ (P.wdTcb hdK (off := K') (by omega) (by omega)
      ⟨by omega, by omega, by omega, by omega, by omega⟩) this.2⟩
  have scW : ∀ c ∈ Scs, ScAcc (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s) c (Z c) →
      ScAcc (VmRS (st := st) K Locks s) W c (Z c) := by
    intro c hc hacc
    have hr : ∀ b, InSC c (Z c) b → region K b = .sc c := fun b hb => P.lay.scw c (Z c) (P.hSc c hc) b hb
    obtain ⟨hP, hz⟩ := hO.sc c hc
    obtain ⟨-, h128, -⟩ := sc_lo hP hz
    have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
    have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    refine ⟨hacc.rd, fun b hb hin => hW _ (wdSc (hr b ⟨by have := hin.1; omega, hin.2⟩)
      (by have := hin.1; omega)) (hacc.wr b hb hin), hW _ (wdSc (hr _ ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩)
      (by rw [hv, hcv]; omega)) hacc.cons⟩
  have etm : L.mem (utW (L := L) s n) (tmA (L := L) (utW (L := L) s n)) = L.mem s (tmA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.TIMER_MIN) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.TIMER_MIN]) (by simp [layout.node.TIMER_MIN])
      (by simp [layout.node.TIMER_MIN, layout.node.CUR_TIME]) (by simp [layout.node.TIMER_MIN, layout.node.CONSUMED])
  have erh : L.mem (utW (L := L) s n) (rhA (L := L) (utW (L := L) s n)) = L.mem s (rhA (L := L) s) := by
    show L.mem (utW (L := L) s n) (L.nodeAt (utW (L := L) s n) (L.cpu (utW (L := L) s n)) layout.node.RELEASE_HEAD) = _
    rw [ut_nodeAt]
    exact P.utNode n (by simp [layout.node.RELEASE_HEAD]) (by simp [layout.node.RELEASE_HEAD])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CUR_TIME])
      (by simp [layout.node.RELEASE_HEAD, layout.node.CONSUMED])
  -- `set_vm_root`'s words
  have hΩ := hSQ.omega
  have hcC := hSQ.cur
  have hAs := HY.asid
  have eAt : ∀ hi : U64, hi.val < 128 →
      L.mem (utW (L := L) s n) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
    intro hi hhi
    have hΩa := (hAs hi hhi).1
    rw [utW_ksb] at hΩa
    refine utW_mem hN n (hΩ _ hΩa).1 (fun e => ?_) (fun e => ?_)
    · exact out_ne_node (hΩ _ hΩa) hcC hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME])
        (congrArg UScalar.val e).symm
    · exact out_ne_node (hΩ _ hΩa) hcC hN (o := layout.node.CONSUMED) (by simp [layout.node.CONSUMED])
        (congrArg UScalar.val e).symm
  have hkr : core.num.U64.wrapping_add (L.ksb s) layout.ks.KERNEL_ROOT ∈ Ω :=
    hSg.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])
  have hRd : ∀ b, VmRdW (L := L) (utW (L := L) s n) d b → Aligned b ∧ VmRS (st := st) K Locks s b ∧
      (∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b) := by
    have fT : ∀ off : U64, off.val < 4096 → VmRS (st := st) K Locks s (fld d off) →
        Aligned (fld d off) ∧ VmRS (st := st) K Locks s (fld d off) ∧
          ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ fld d off :=
      fun off h2 hr => ⟨hr.1, hr, fun o ho => node_ne_field hN ho hdT hdA h2⟩
    have fΩ : ∀ b ∈ Ω, VmRS (st := st) K Locks s b →
        Aligned b ∧ VmRS (st := st) K Locks s b ∧ ∀ o : U64, o.val < 4288 → L.nodeAt s (L.cpu s) o ≠ b :=
      fun b hb hr => ⟨hr.1, hr, fun o ho e => out_ne_node (hΩ b hb) hcC hN ho (congrArg UScalar.val e)⟩
    have hv8 : core.num.U64.wrapping_add (vtA d) 8#u64 = fld d 40#u64 := by
      rw [vtA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
    have hh8 : core.num.U64.wrapping_add (hvA d) 8#u64 = fld d 200#u64 := by
      rw [hvA_eq]; exact wadd_wadd hdA (by simp) (by simp) (by simp)
    have hvt := P.rdTslot hdK (slot_vt d) (by simp [layout.tcb.SLOT_VTABLE])
    -- gen 12: slot 6 (`SLOT_HIGH_VSPACE`, TCB offsets 192–223) is a capability slot, read as `VTABLE`'s
    have hhv := P.rdTslot hdK (slot_hv d) (by simp [layout.tcb.SLOT_HIGH_VSPACE])
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi, hhi, rfl | ⟨lo, hlo, hne0, rfl⟩⟩)
    · exact fT 3664#u64 (by simp)
        (P.rdGate hdK (off := 3664#u64) (by simp) (by simp) (by simp) (by simp [GateField]))
    · have h1 := hvt.1
      rw [vtA_eq] at h1 ⊢
      exact fT 32#u64 (by simp) h1
    · have h1 := hvt.2
      rw [hv8] at h1 ⊢
      exact fT 40#u64 (by simp) h1
    · have h1 := hhv.1
      rw [hvA_eq] at h1 ⊢
      exact fT 192#u64 (by simp) h1
    · have h1 := hhv.2
      rw [hh8] at h1 ⊢
      exact fT 200#u64 (by simp) h1
    · unfold krA; rw [utW_ksb]
      exact fΩ _ hkr (P.rdKs (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT]))
    · rw [stA_eq]
      exact fT 3328#u64 (by simp) (hH 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) (by simp [GField])).1
    · exact fT 3672#u64 (by simp) (hH 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField])
        (by simp [TimerField]) (by simp [GField])).1
    · have hΩa := (hAs hi hhi).1
      rw [utW_ksb] at hΩa ⊢
      exact fΩ _ hΩa (P.tab hi hhi).1
    · have hA2 := (hAs hi hhi).2.2
      rw [utW_ksb] at hA2 hne0 ⊢
      rw [eAt hi hhi] at hA2 hne0 ⊢
      exact fΩ _ (hA2 hne0 lo hlo).1 ((P.tab hi hhi).2 lo hlo hne0)
  have hct : (layout.node.CUR_TIME).val < 4288 := by simp [layout.node.CUR_TIME]
  obtain ⟨hPd, hzd⟩ := hO.sc _ hdsc
  have hspv := sc_word_val hPd hzd (o := layout.sc.SPORADIC) (by simp [layout.sc.SPORADIC])
  have hsp8 : layout.sc.SPORADIC.val = 64 := by simp [layout.sc.SPORADIC]
  obtain ⟨hd8, hd128, -⟩ := sc_lo hPd hzd
  exact
  { nd := fun o ho h8 => by rw [ut_nodeAt]; exact ⟨P.rdNode o ho h8, hW _ (P.wdNode o ho) (P.wsNode o ho h8)⟩
    dt := by rw [utW_ksb]; exact P.rdKs (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME])
    vr := vmRootR_of hrv ⟨nodeAt_aligned hN hct (by simp [layout.node.CUR_TIME]),
      fun b hb => (hRd b hb).2.2 _ hct⟩ fun b hb => ⟨(hRd b hb).1, (hRd b hb).2.1⟩
    dsc0 := P.rdGate hdK (off := 3464#u64) (by simp) (by simp) (by simp) (by simp [GateField])
    diq := (hH 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).1
    dyt := (hH 3472#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).1
    dst := by
      rw [stA_eq]
      exact (hH 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
        (by simp [GField])).1
    dfi := (hreg _ (by simp [layout.reg.FAULT_IP])).1
    dni := (hreg _ (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1])).2
    dsw := ⟨hW _ (P.wdTcb hdK (off := 3480#u64) (by simp) (by simp) (by simp))
      (hH 3480#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2, hW _ (P.wdTcb hdK (off := 3488#u64) (by simp) (by simp) (by simp))
      (hH 3488#u64 (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField])).2⟩
    spo := by
      rw [esc]
      exact hdacc.rd _ (by unfold sporA Aligned; rw [hspv, hsp8]; omega)
        ⟨by unfold sporA; rw [hspv]; omega, by unfold sporA; rw [hspv, hsp8]; omega⟩
    dsc := by rw [esc]; exact scW _ hdsc hdacc
    csc := by rw [P.utCsc n]; exact scW _ hX0.cur (P.scacc hX0.cur P.cscCore)
    tm := fun h0 => by rw [etm] at h0 ⊢; exact P.rdTd h0
    rh := fun h0 => by
      rw [erh] at h0 ⊢
      obtain ⟨hrT, hqS, -, hqC⟩ := P.rhSc h0
      have e1 : L.mem (utW (L := L) s n) (scA (L.mem s (rhA (L := L) s))) =
          L.mem s (scA (L.mem s (rhA (L := L) s))) :=
        P.utTcb n (P.hT _ hrT) (off := 3464#u64) (by simp) (by simp) (by simp)
      rw [e1]
      exact ⟨P.rdGate (P.hT _ hrT) (off := 3464#u64) (by simp) (by simp) (by simp) (by simp [GateField]),
        (P.scacc hqS hqC).rd⟩ }

/-- **The accepted VM-fault local path on any store `gS`** (x86_64 `vm_accG`) answering `VmRS K Locks s` words
as `st`, the `VmWd` words of `VmWS K Locks s` (`hW`) and the `STATE` writes (`VmSW`) as `st`: an accepted run on
`gS` ends exactly as the real run (`vm_acc` for `guard`, `vm_acc_gd` for the checked store `gd`). Premises:
`VmPre`'s (module docstring of `P2/VmPre.lean`, with gen 9's `tab` [J] and `rv` [J]). -/
theorem vm_accG (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    {gS : machine.Store S} {W : U64 → Prop} [GRd gS st (VmRS (st := st) K Locks s)] [GWr gS st W]
    (hW : ∀ b, VmWd K b → VmWS (st := st) K Locks s b → W b) (hSW : VmSW st gS T Locks s) {a : A}
    {addr code : U64} {r : Bool × S × A} (h : syscall.handle_vm_fault_local st ar s a addr code = ok r)
    (hr : r.1 = true) : syscall.handle_vm_fault_local gS ar s a addr code = ok r := by
  refine vm_acc_of_tailG hA P hW hSW ?_ h hr
  intro X1 a1 ptr badge d rr ins s14 eu C M h3
  have HY := P.hyp a X1 a1 eu
  have hy0 := P.hyt a X1 a1 ptr badge d rr eu C
  have hpH : H ptr = some .ep := by
    obtain ⟨sl, x, y, g, gr, hsl, hcap, -⟩ := C.cap
    have h1 := HY.cap
    rw [hsl, WP.spec_ok, hcap, WP.spec_ok] at h1
    exact h1.1 ptr badge x y g gr rfl
  have hst1 : L.epState X1 ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans C.ep)
  have hhd : d = L.mem X1 (epHeadA ptr) := ok_inj_ff (C.head.symm.trans (ep_head_ok _ ptr))
  obtain ⟨hdT, hdb, hds⟩ := vm_qf HY.bxi hpH hst1 hhd d (Or.inl rfl)
  have HF := here_facts (L := L) C.here
  have hdK := P.hT d hdT
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu' := eu
  rw [update_timestamp_ok ar P.np hn] at eu'
  obtain ⟨eX, -⟩ := Prod.mk.inj (ok_inj_ff eu')
  have uT : ∀ off : U64, 224 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
      L.mem X1 (fld d off) = L.mem s (fld d off) := fun off h1 h2 h8 => by
    rw [← eX]; exact P.utTcb n hdK h1 h2 h8
  have hy0X : L.mem X1 (yieldA d) = 0#u64 := by
    rw [show yieldA d = fld d 3472#u64 from rfl, uT 3472#u64 (by simp) (by simp) (by simp)]; exact hy0
  have eSt : L.mem X1 (stA d) = L.mem s (stA d) := by rw [stA_eq]; exact uT 3328#u64 (by simp) (by simp) (by simp)
  have hrvX : L.mem X1 (runVcpuA d) = 0#u64 := by
    have hb : L.mem s (stA d) ≠ sched.TS_RUNNING_VM := by
      rw [← eSt]; exact blocked_ne_vm (Or.inr (Or.inl hds))
    rw [show runVcpuA d = fld d 3672#u64 from rfl, uT 3672#u64 (by simp) (by simp) (by simp)]
    exact P.rv.zero hdT hb
  have haffs : L.mem s (affA d) = L.cpu s := by
    have e : L.mem X1 (affA d) = L.mem s (affA d) := uT 3520#u64 (by simp) (by simp) (by simp)
    rw [← e, HF.aff, ← eX, utW_cpu]
  have hlk := P.lk a X1 a1 ptr badge d rr eu C
  have hbl : L.mem s (blockA d) = ptr := by
    have e : L.mem X1 (blockA d) = L.mem s (blockA d) := by
      rw [blockA_eq]; exact uT 3336#u64 (by simp) (by simp) (by simp)
    rw [← e, hdb]
  exact faultTail3.guardVm (gS := gS) ar hA HY.bxi HY.asid hpH C hy0X hrvX (P.tailAcc hA eu hdT HF.aff HF.sc hrvX hW)
    (hSW d _ hdT haffs (fun _ => by rw [hbl]; exact hlk.1) (Or.inr (Or.inl rfl))) M h3

/-- **The accepted VM-fault local path on the guarded store** (`PathObl.acc` for `handle_vm_fault_local`,
x86_64 `vm_acc`): an accepted run on `guard st (VmRS K Locks s) (VmWS K Locks s)` ends exactly as the real run.
Premises: `VmPre`'s (module docstring of `P2/VmPre.lean`, with gen 9's `tab` [J] and `rv` [J]). -/
theorem vm_acc (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {a : A}
    {addr code : U64} {r : Bool × S × A} (h : syscall.handle_vm_fault_local st ar s a addr code = ok r)
    (hr : r.1 = true) :
    syscall.handle_vm_fault_local (guard st (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s)) ar s a
      addr code = ok r :=
  vm_accG hA P (fun _ _ hb => hb) (fun d v hd haff _ _ => SWr.of_W (by
    show VmWS (st := st) K Locks s (stA d)
    rw [stA_eq]
    exact P.wsHome (P.hT d hd) haff (off := 3328#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField]))) h hr

end acc

end Fl4ProofsA64.P2.PathObl
