/-
P3 (aarch64, A64-P3 line e5): **the front of `handle_recv` for a reply-object receive**: the two capability lookups, the
spec's `handleRecv` unfolding and the arms' common tail, factored out of the `recvBlockRA` family.

* **`RecvPreA.recvFrontA`**: from the receive core (`receive_ipc` on the looked-up endpoint cap with the reply cap, and the
  spec's `receiveIpc` on the abstracted caps) to `HRecvPostA` of `handle_recv blk true`.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvPollA
import Fl4ProofsA64.P3.Stage3RecvPreA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

variable (st) in
/-- **The receive core of a reply-object receive**: `receive_ipc` on the looked-up caps and the spec's `receiveIpc` on the
abstracted ones relate, with the arms' post (`Out`, `A64RelS3`, the current thread, `BodyOKA`). -/
def RecvCoreA (AR : A → HwRootA → Prop) (ar : machine.Arch A) (nA : U64) (n : Nat) (Cs : Set U64) (s : S) (a : A)
    (m : McState) (cap : capability.Cap) (blk : Bool) (rc : capability.Cap) (scap src : Cap) (σ : State Unit)
    (Out : State Unit → Prop) : Prop :=
  ∃ s2 σ', endpoint.receive_ipc st ar s a (L.curW s) cap blk rc = ok (s2, a) ∧
    ((), σ') ∈ (receiveIpc (Z := Unit) (specPtr (L.curW s)) scap blk src σ).1 ∧
    Out σ' ∧ A64RelS3 st AR ar nA n Cs s2 a σ' m ∧ L.curW s2 = L.curW s ∧ BodyOKA σ' m

set_option maxHeartbeats 4000000 in
theorem RecvPreA.recvFrontA
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p badge rr : U64} {send grant grantReply rg blk : Bool} {Out : State Unit → Prop}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) =
      ok (.Ok (.Reply rr rg)))
    (core : RecvCoreA st AR ar nA n Z.Cs s a m (.Endpoint p badge send true grant grantReply) blk (.Reply rr rg)
      (absCapA (.Endpoint p badge send true grant grantReply)) (.replyCap (specPtr rr) (replyRightsA rg)) σ Out) :
    HRecvPostA st AR ar nA n Z.Cs s a m blk true σ Out := by
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  set t := L.curW s with ht_def
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  obtain ⟨xt, hkt, r⟩ := J.ep.tcb t htZ
  have hthT : Z.th t = some .tcb := (J.sr.thT t).2 htZ
  obtain ⟨s2, σ', hipc, hrecv, hout, hrel, hcur, hbody⟩ := core
  refine ⟨s2, a, σ', ?_, ?_, hout, hrel, hcur, hbody⟩
  · unfold syscall.handle_recv
    rw [cur_thread_ok, bind_ok, tcb_reg_eqA, bind_ok]
    rw [show L.curW s = t from rfl, hcap]
    simp only [bind_ok, ↓reduceIte]
    rw [tcb_reg_eqA, bind_ok, hcapR]
    simp only [bind_ok]
    exact hipc
  · 
    have hSt := J.j.1.st
    have hV := J.j.1.cv
    have capReg : (L.mem s (regWA t layout.reg.CAP)).bv = xt.tcbArch.tcbContext.userRegs cap_register := by
      rw [← r.regs cap_register, regIdxA_capA]; rfl
    have hmem : ((), σ') ∈ (handleRecv (Z := Unit) blk true σ).1 := by
      have capRead : NonDet.liftM dataToCptr (asUser (Z := Unit) (specPtr t) (getRegister cap_register)) σ =
          ({(toBl (L.mem s (regWA t layout.reg.CAP)).bv, σ)}, False) := by
        unfold NonDet.liftM
        rw [nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← capReg]
        rfl
      have hc0 : (lookupCap (Z := Unit) (specPtr t)
          (toBl (L.mem s (regWA t layout.reg.CAP)).bv)).run σ =
          ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := by
        have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
          (L.mem s (regWA t layout.reg.CAP))) hcap
        obtain ⟨e, he, hrel⟩ := l
        cases e with
        | error _ => exact hrel.elim
        | ok ac =>
          obtain rfl : ac = absCapA (.Endpoint p badge send true grant grantReply) :=
            (show absCapA (.Endpoint p badge send true grant grantReply) = ac from hrel.2).symm
          exact he
      have replyReg : (L.mem s (regWA t layout.reg.REPLY)).bv = xt.tcbArch.tcbContext.userRegs replyRegister := by
        rw [← r.regs replyRegister, regIdxA_replyA]; rfl
      have replyRead : getCapReg (Z := Unit) replyRegister σ =
          ({(toBl (L.mem s (regWA t layout.reg.REPLY)).bv, σ)}, False) := by
        unfold getCapReg NonDet.liftM
        rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hkt _), ← replyReg]
        rfl
      have hcR : (lookupCap (Z := Unit) (specPtr t)
          (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)).run σ =
          ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := by
        have l := post_of_okA (lookup_cap_recv_refinesA (st := st) _ s σ hSt hV t hthT
          (L.mem s (regWA t layout.reg.REPLY))) hcapR
        obtain ⟨e, he, hrel⟩ := l
        cases e with
        | error _ => exact hrel.elim
        | ok ac =>
          obtain rfl : ac = .replyCap (specPtr rr) (replyRightsA rg) :=
            (show absCapA (.Reply rr rg) = ac from hrel.2).symm
          exact he
      have hlr : (lookupReply (Z := Unit)).run σ = ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := by
        have gt : (NonDet.gets fun s : State Unit => s.curThread) σ = ({(specPtr t, σ)}, False) := by
          change ({(σ.curThread, σ)}, False) = _
          rw [ct]
        have hc2 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.REPLY)).bv)) true
            (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.REPLY)).bv))).run σ =
            ({(.ok (.replyCap (specPtr rr) (replyRightsA rg)), σ)}, False) := run_handleE_okA hcR
        unfold lookupReply
        rw [run_bind_okA (run_liftEA replyRead), run_bind_okA (run_liftEA gt), run_bind_okA hc2]
        rw [if_pos (by rfl)]
        exact run_returnOkA _ _
      rw [handleRecv, nd_gets_bindSc, ct, nd_bind_oneSc capRead]
      apply mem_bindA.2
      refine ⟨(.ok (), σ'), ?_, rfl⟩
      have hc1 : (capFaultOnFailure (ofBl (toBl (L.mem s (regWA t layout.reg.CAP)).bv)) true
          (lookupCap (Z := Unit) (specPtr t) (toBl (L.mem s (regWA t layout.reg.CAP)).bv))).run σ =
          ({(.ok (absCapA (.Endpoint p badge send true grant grantReply)), σ)}, False) := run_handleE_okA hc0
      rw [run_bind_okA hc1]
      dsimp only [absCapA]
      rw [if_pos (by simp [AllowRecv, rightsOfA])]
      simp only [↓reduceIte]
      rw [run_bind_okA hlr]
      unfold NonDetE.liftE
      rw [ExceptT.run_lift]
      exact mem_bindA.2 ⟨((), σ'), hrecv, rfl⟩
    exact hmem

end

end

end Fl4ProofsA64.P3
