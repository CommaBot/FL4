/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4, F3: `handle_fault` with scheduling-context donation respects reads**
(`xc4ft_handleFault_rr`; the two-run theorem of l4v `handle_fault_reads_respects` for a faulting thread that has a context,
retiring `xfw_handleFault_rr`'s "no scheduling context" limit). [S] (`Xc4Head`): the fault is not a timeout fault, the handler is
waiting with a Reply object and the handler cap has Grant or GrantReply, `d` is not the current thread, `SwOkX`/`XsdSwSc`.
The faulting thread, the handler endpoint, the handler and the donated context are readable. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfC4FaultStepX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- **A fault delivered to a waiting handler, donating the faulting thread's context, respects reads.** -/
theorem xc4ft_handleFault_rr (aag : PASX L) (l : L) (t e d r sc : ObjRef) (b : Badge) (R : CapRights) (f : Fault)
    (hp : aag.canRead t) (he : aag.canRead e) (hd : aag.canRead d) (hscr : aag.canRead sc) :
    ReadsRespectsX aag l (Xc4Head aag t e d r b R f sc) (handleFault t f : SMonad DetExt Unit) := by
  intro s s' hI hA hs hs' z hz z' hz'
  obtain ⟨x, xd, pl, y, c, n, F, fdc, K, mem⟩ := xc4ft_out hs
  obtain ⟨x', xd', pl', y', c', n', F', gdc, K', mem'⟩ := xc4ft_out hs'
  obtain ⟨a, ha, rfl⟩ := mem z hz
  obtain ⟨a', ha', rfl⟩ := mem' z' hz'
  obtain rfl : x = x' := xix_tcb_eq hI hA (Or.inl hp) F.hx F'.hx
  obtain ⟨hx, hh, hsc, hst, hdsc, hnb, hback, f1, t2, d2, t3, d3, r3, te, de, rt, rd, re⟩ := F
  obtain ⟨hx', hh', hsc', hst', hdsc', hnb', hback', f1', t2', d2', t3', d3', r3', te', de', rt', rd', re'⟩ := F'
  have w1 : ReadsEquivX aag (xfwF s t f) (xfwF s' t f) ∧ AffectsEquivX aag l (xfwF s t f) (xfwF s' t f) := by
    unfold xfwF
    rw [xix_tcbD_eq hx, xix_tcbD_eq hx']
    exact xbl_write2 hI hA t (a := .tcb { x with tcbFault := some f }) (b := .tcb { x with tcbFault := some f })
      trivial trivial fun _ => rfl
  obtain ⟨q, hq⟩ := hs.ep
  obtain ⟨q', hq'⟩ := hs'.ep
  have w2 : ReadsEquivX aag (xspDeq (xfwF s t f) e d) (xspDeq (xfwF s' t f) e d) ∧
      AffectsEquivX aag l (xspDeq (xfwF s t f) e d) (xspDeq (xfwF s' t f) e d) := by
    have k : ∀ (σ : State DetExt) z, σ.kheap e = some (.endpoint z) → xbl_epAt (xfwF σ t f) e = z := fun σ z h => by
      have a : (xfwF σ t f).kheap e = some (.endpoint z) := by
        unfold xfwF; rw [updK_kheap, Function.update_of_ne te.symm]; exact h
      unfold xbl_epAt; rw [a]
    unfold xspDeq
    rw [k s _ hq, k s' _ hq']
    refine xbl_write2 w1.1 w1.2 e (a := .endpoint (epDeq (.recvEP (d :: q)) d)) (b := .endpoint (epDeq (.recvEP (d :: q')) d))
      trivial trivial fun _ => ?_
    have c := xix_kheap_eq hI hA (Or.inl he : aag.canRead e ∨ aag.canAffect l e)
    rw [hq, hq'] at c
    simp only [Option.some.injEq, KernelObject.endpoint.injEq, Endpoint.recvEP.injEq, List.cons.injEq, true_and] at c
    rw [c]
  have w3 := xfx_step_equiv w2.1 w2.2 hp (f := f) b (rcv := d) ⟨_, _, t2, d2, rfl, fun tb hf => absurd hf (hs.nt tb)⟩
    ⟨_, _, t2', d2', rfl, fun tb hf => absurd hf (hs'.nt tb)⟩
  change ReadsEquivX aag (xfwX s t e d f b) (xfwX s' t e d f b) ∧ AffectsEquivX aag l (xfwX s t e d f b) (xfwX s' t e d f b) at w3
  have wr := xbl_write2 w3.1 w3.2 r (a := .reply { y with replyTcb := none }) (b := .reply { y' with replyTcb := none })
    trivial trivial fun h => by
      have c := xix_kheap_eq w3.1 w3.2 h
      rw [r3, r3'] at c
      simp only [Option.some.injEq, KernelObject.reply.injEq] at c
      rw [c]
  have w4 : ReadsEquivX aag (xspUnlink (xfwX s t e d f b) d r) (xspUnlink (xfwX s' t e d f b) d r) ∧
      AffectsEquivX aag l (xspUnlink (xfwX s t e d f b) d r) (xspUnlink (xfwX s' t e d f b) d r) := by
    rw [xry_unlink_eq r3 d3, xry_unlink_eq r3' d3']
    exact xbl_blockStep_equiv wr.1 wr.2 .inactive (by rw [updK_kheap, Function.update_of_ne rd.symm]; exact d3)
      (by rw [updK_kheap, Function.update_of_ne rd.symm]; exact d3')
  have u := w4
  obtain ⟨-, s1, s2, s3, sfr, sst⟩ := xc4ft_pre_facts K
  obtain ⟨-, t1, t2x, t3x, tfr, tst⟩ := xc4ft_pre_facts K'
  have pr : t ≠ r := rt.symm
  have ec : c = c' ∧ n = n' := by
    have e1 := xix_kheap_eq u.1 u.2 (Or.inl hscr : aag.canRead sc ∨ aag.canAffect l sc)
    rw [K.ksc, K'.ksc] at e1
    simpa using e1
  obtain ⟨rfl, rfl⟩ := ec
  have W1 := xbl_write2 u.1 u.2 r (a := .reply { { y with replyTcb := none } with replyTcb := some t })
    (b := .reply { { y' with replyTcb := none } with replyTcb := some t }) trivial trivial fun h => by
      have e1 := xix_kheap_eq u.1 u.2 h
      rw [K.kr, K'.kr] at e1
      simp only [Option.some.injEq, KernelObject.reply.injEq] at e1
      rw [e1]
  have W2 := xbl_blockStep_equiv (p := t) (x := { x with tcbFault := some f }) (y := { x with tcbFault := some f }) W1.1 W1.2
    (.blockedOnReply r) (by rw [updK_kheap, Function.update_of_ne pr]; exact K.kp)
    (by rw [updK_kheap, Function.update_of_ne pr]; exact K'.kp)
  have W3 := xcd_clear_equiv W2.1 W2.2 sst tst
  have W4 := xbl_write2 W3.1 W3.2 sc (a := .schedContext { c with scReplies := r :: c.scReplies } n)
    (b := .schedContext { c with scReplies := r :: c.scReplies } n) trivial trivial fun _ => rfl
  have W5 := xbl_write2 W4.1 W4.2 r (a := .reply { { { y with replyTcb := none } with replyTcb := some t } with replySc := some sc })
    (b := .reply { { { y' with replyTcb := none } with replyTcb := some t } with replySc := some sc }) trivial trivial fun _ => rfl
  have dc : d ≠ (xcdPre (xspUnlink (xfwX s t e d f b) d r) t r sc c n { x with tcbFault := some f } { y with replyTcb := none }).curThread := by
    rw [sfr.cur]; exact fdc
  have dc' : d ≠ (xcdPre (xspUnlink (xfwX s' t e d f b) d r) t r sc c n { x with tcbFault := some f } { y' with replyTcb := none }).curThread := by
    rw [tfr.cur]; exact gdc
  exact xsd_after_rr aag l W5.1 W5.2 (sfr.swok K.swok) (sfr.swsc K.swsc) (tfr.swok K'.swok) (tfr.swsc K'.swsc) hp hd hscr
    s1 t1 K.owner K'.owner s2 t2x s3 t3x K.pd dc dc' ha ha'

end

end Fl4Proofs.P4

#print axioms Fl4Proofs.P4.xc4ft_handleFault_rr
