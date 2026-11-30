/-
# P2 (AArch64): the trap arm's fault fast path, its tail from the handler running (UnknownSyscall)

AArch64's own text, the UnknownSyscall twin of `faultTail3.guardVm` (`P2/AccessVmTail.lean`):

* `faultTail3.guardW` (P2-A64S gen 3, moved by P2-A64X to `P2/AccessVmTail.lean`, statement unchanged, so that
  `faultTail3.guardVm` is its corollary): `faultTail3.guardVm` with the fast path's writes up to `s14` given as a
  hypothesis, `MidW` and some extra words `Ex` that are no `Ω` word, no TCB word of `T` and no word of this core's
  node (the VM fault: `Ex` empty; the trap arm: the handler's buffer words), for any faulting thread `t ∈ T`;
* **`faultTail3.guardUs`**: the tail of the trap arm's fast path (`UsMid14`, `usMid14_wi`), when the handler's
  buffer words (looked up at `X`) are outside the TCBs and nodes and no `Ω` word (`hbo`; at the path level the
  AArch64 counterpart of x86_64's `SlAccJ.fbuf` [J]: the buffer's words are user words, which `UserOK` places
  off every kernel object).

Premises: none of its own (`hbo` is a hypothesis of the lemma).
-/
import Fl4ProofsA64.P2.AccessTrapMid
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section tailG
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 2000000 in
/-- **The trap arm's tail on `gS`** (UnknownSyscall): from the state `s14` of `UsMid14` from `X`, `faultTail3` on
`gS` is the real run, under `faultTail3.guardVm`'s hypotheses and `hbo`: the handler's buffer words (its lookup at
`X`) are outside the TCBs of `T` and the nodes, and no `Ω` word. -/
theorem faultTail3.guardUs {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
    (hA : P0.ArchTotal ar) {X s14 : S} {a : A} {t n ptr badge d rr : U64} {r : Bool × S × A}
    (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac X) (hAs : AsidOff (L := L) Ω Sg X) (hpH : H ptr = some .ep)
    (htT : t ∈ T) (hc : FaultChecks st X t ptr badge d rr)
    (hy0 : L.mem X (yieldA d) = 0#u64) (hrv : L.mem X (runVcpuA d) = 0#u64)
    (K : VmTailAcc (L := L) Z R W X d) (hSW : SWr gS st d sched.TS_RUNNING)
    (hbo : ∀ rb, msg.lookup_ipc_buffer st X true d = ok rb →
      BufW (fun b => OutsideObjs st T Cs X b ∧ b ∉ Ω) rb)
    (hM : UsMid14 st ar X a t n ptr badge d rr s14)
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
  have hrP := hO.rp rr hrR
  have hrv' : (rTcbA rr).val = rr.val := rTcbA_val hrP
  have ar0 : Aligned (rTcbA rr) := by unfold Aligned; rw [hrv']; omega
  have hT := hSQ.tcbs
  have hN := hSQ.nodes _ hSQ.cur
  have hcC := hSQ.cur
  have hnxT : (L.epQ X ptr).end ≠ d → L.mem X (nextA .Ep d) ∈ T := fun hq => (Qf _ (Or.inr ⟨hq, rfl⟩)).1
  have hh : (epHeadA ptr).val = ptr.val := epHeadA_val
  have htv : (epTSA ptr).val = ptr.val + 8 := epTSA_val hEP
  have ah : Aligned (epHeadA ptr) := by unfold Aligned; rw [hh]; exact hEP.align
  have aT : Aligned (epTSA ptr) := by unfold Aligned; rw [htv]; have := hEP.align; omega
  have nE : ∀ v : U64, (v.val = ptr.val ∨ v.val = ptr.val + 8) → ∀ y, (y = t ∨ y = d) → ∀ K : U64,
      K.val < 4096 → v ≠ core.num.U64.wrapping_add y K := by
    intro v hv y hy K hK e
    have hyT : y ∈ T := by rcases hy with rfl | rfl; exacts [htT, hdT]
    have := congrArg UScalar.val e
    rw [field_val (hT y hyT) hK] at this
    rcases hEP.disj _ hyT with h | h <;> omega
  obtain ⟨rb, hlk, W14⟩ := usMid14_wi (hT t htT) (hT d hdT) ah aT ar0 (nE _ (Or.inl hh)) (nE _ (Or.inr htv))
    (fun hq => hT _ (hnxT hq)) (fun rb hrb h0 i hi => (hbo rb hrb h0 i hi).1.1) hM
  have hB := hbo rb hlk
  refine faultTail3.guardW (gS := gS) ar hA hI hAs hpH htT hc hy0 hrv K hSW (Ex := BufWd rb) W14 ?_ ?_ ?_ h
  · rintro b hb ⟨h0, i, hi, rfl⟩
    exact (hB h0 i hi).2 hb
  · rintro y hy K' hK ⟨h0, i, hi, e⟩
    exact out_ne_field (hB h0 i hi).1 hy (hT y hy) hK (congrArg UScalar.val e)
  · rintro o ho ⟨h0, i, hi, e⟩
    exact out_ne_node (hB h0 i hi).1 hcC hN ho (congrArg UScalar.val e)

end tailG

end Fl4ProofsA64.P2.PathObl
