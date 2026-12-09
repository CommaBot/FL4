/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, final polish): **`handle_recv.chainD`**.

`handle_recv.chain` (S1aEntryStagesB) with its three terminal arms closed by `S1aChainD` instead of `S1aChain`: the endpoint arm by S1aEntryRpWVC's
`receive_ipc.chainD`, the notification arm by `receive_signal.sw` (`SW.toV`, `IrqN.ofK`, `S1aChainD.ofRpWV`), the cap fault by S1aEntryRpWVD's `handle_fault.chainD`.

Named premises: none new. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVC
import Fl4ProofsA64.P1.S1aEntryRpWVD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 16000000 in
/-- **`handle_recv` maps a chain state with `DelIn` to one** (`handle_recv.chain` over `receive_ipc.chainD`, `receive_signal.sw` via `SW.toI`, `handle_fault.chainD`). -/
theorem syscall.handle_recv.chainD (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (blk rep : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (h3 : ∀ n ∈ H.ntfns, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := by
  have Dc := D.ch
  have I := D.I
  have B := Dc.sys
  have Y := Dc.sym
  have h := Dc.blk
  have hc0 := Dc.hc0
  have hks := Dc.hks
  have hc0 := Pz.core0
  have W : SW st H Cs OS Vc ia ie Ac s s := SW.start B Y h
  have ht := hc.mem
  have hcO : L.curW s ∈ OS := by have := I.ts _ ht 0#u64 (by simp); rwa [slotIdx0] at this
  have CF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ =>
      ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ := fun cptr lf => by
    unfold syscall.cap_fault_recv
    step with sched.cur_thread.spec as ⟨t1, e1⟩
    have e1' : t1 = L.curW s := e1
    subst e1'
    exact WP.spec_mono (faults.handle_fault.chainD hA a _ _ D Pz hc hrun hRV) fun r P => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at P ⊢
      exact ⟨Ac, P⟩
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
    (WP.spec_ok _).2 ⟨Ac, S1aChainD.ofRpWV D (RpWV.start B Y h) I.irq⟩
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∃ x ∈ OS, NamesA (capA st s x) e .ep) →
      (∀ p g, rc = .Reply p g → p ∈ H.replies ∧ ∃ x ∈ OS, ∃ g', capA st s x = .Reply p g') →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
    fun c rc e hp hH hn hr => WP.spec_mono (endpoint.receive_ipc.chainD hA a _ c blk rc e D Pz hc hrun hp hH
      (fun k hk => by rw [hH] at hk; cases hk; exact hn) hr hRV hvm) fun r P => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at P ⊢
        exact ⟨Ac, P⟩
  have RS : ∀ p, p ∈ H.ntfns → H p = some .ntfn → (∃ x ∈ OS, NamesA (capA st s x) p .ntfn) →
      notification.receive_signal st ar s a (L.curW s) p blk ⦃ s' _ => ∃ Ac', ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac' K Ty s' ⦄ :=
    fun p hn hH hx => WP.spec_mono (receive_signal.sw hA a _ p blk I hc0 hks W hc hrun hn hH (h3 p hn)
      (hRV.zero ht hvm) (fun k hk _ => by rw [hH] at hk; cases hk; exact hx)) fun r hh =>
      ⟨Ac, S1aChainD.ofRpWV D (SW.toV hh) (IrqN.ofK I rfl hh.1.ksb I.irq hh.2.1)⟩
  have hlk := cspace.lookup_cap.os (s := s) Pz.ty hcO
  unfold syscall.handle_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  refine WP.spec_bind (hlk cptr) fun r hr => ?_
  split
  · rename_i c
    obtain ⟨xc, hxc, exc, hct⟩ := hr c rfl
    split
    all_goals first | exact CF _ _ | skip
    · -- an endpoint cap
      rename_i p b x rcv z w
      have hpH := hct.1 p b x rcv z w rfl
      have hn : ∃ y ∈ OS, NamesA (capA st s y) p .ep := ⟨xc, hxc, by rw [exc]; exact names_ep⟩
      split
      · split
        · step with obj.Tcb.reg.spec as ⟨rptr⟩
          refine WP.spec_bind (hlk rptr) fun r1 hr1 => ?_
          split
          · rename_i c1
            obtain ⟨x1, hx1, ex1, hct1⟩ := hr1 c1 rfl
            split
            all_goals first | exact CF _ _ | skip
            exact RI _ _ p rfl hpH hn (fun q g e => ⟨hct1.2.2 q g e, x1, hx1, g, by rw [ex1, e]⟩)
          · split
            all_goals first | exact ok0 | exact CF _ _
        · exact RI _ _ p rfl hpH hn (fun q g e => by cases e)
      · exact CF _ _
    · -- a notification cap
      rename_i p b x rcv
      obtain ⟨hpN, hpH⟩ := hct.2.1 p b x rcv rfl
      have hn : ∃ y ∈ OS, NamesA (capA st s y) p .ntfn := ⟨xc, hxc, by rw [exc]; exact names_ntfn⟩
      refine WP.spec_bind (obj.Ntfn.bound_tcb.val s p) fun bd _ => ?_
      split
      · split
        · split
          · exact CF _ _
          · exact RS p hpN hpH hn
        · exact RS p hpN hpH hn
      · exact CF _ _
  · split
    all_goals first | exact ok0 | exact CF _ _



end Fl4ProofsA64.P1.W7.R.ST
