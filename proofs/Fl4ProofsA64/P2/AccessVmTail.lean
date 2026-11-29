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

No premises: every statement takes its facts as hypotheses.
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

end Fl4ProofsA64.P2.PathObl
