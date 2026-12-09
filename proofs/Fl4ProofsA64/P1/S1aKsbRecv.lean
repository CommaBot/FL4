/-
P1 (aarch64, Wave 18 slot 1, stage 1b: `Recv`): **`handle_recv` with the kernel base kept, and the `Recv` / `NBRecv` / `Wait` / `NBWait` arms' `.entK`**.

* **`endpoint.receive_ipc.chainDK`**, **`syscall.handle_recv.chainDK`**: S1aEntryRpWVC's and S1aEntryRpWVF's `.chainD` with `S1aKD` (the SC set `Ac` stays fixed in every branch).
* **`syscall.syscall.recv.entK`**: the statement of `syscall.syscall.recv.ent` with `hksb` dropped, by `syscall.syscall.gen.entK`.
Named premises: [P] `P0.ArchTotal`; the per-run facts of `syscall.syscall.recv.ent`. No [S] `hksb`, no new [W]. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aEntryRpWVF

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

set_option maxHeartbeats 8000000 in
theorem endpoint.receive_ipc.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (t : U64) (cap : capability.Cap) (blocking : Bool) (rc : capability.Cap) (e : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hptr : capability.Cap.ptr cap = ok e) (hH : H e = some .ep)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hcap : ∀ p g, rc = .Reply p g → p ∈ H.replies ∧ ∃ x ∈ OS, ∃ g', capA st s x = .Reply p g')
    (hRV : RunVcpuInv st H.tcbs s) (hvm : L.mem s (stA t) ≠ sched.TS_RUNNING_VM) :
    endpoint.receive_ipc st ar s a t cap blocking rc ⦃ s' _ => KD Ub s s' ⦄ :=
  WP.spec_mono (receive_ipc.rpwv hA a t cap blocking rc e D.I D.ch.hc0 D.ch.hks D.I.irq Pz
    (SW.start D.ch.sys D.ch.sym D.ch.blk) hc hrun hptr hH hp hcap hRV hvm) fun r W => by
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at W ⊢
      exact D.ofRpWVK W.1 W.2

set_option maxHeartbeats 16000000 in
theorem syscall.handle_recv.chainDK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) (blk rep : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hc : CanBlock st H.tcbs Ac s (L.curW s)) (hrun : L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE)
    (h3 : ∀ n ∈ H.ntfns, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st H.tcbs s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => KD Ub s s' ⦄ := by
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
  have CF : ∀ cptr lf, syscall.cap_fault_recv st ar s a cptr lf ⦃ s' _ => KD Ub s s' ⦄ := fun cptr lf => by
    unfold syscall.cap_fault_recv
    step with sched.cur_thread.spec as ⟨t1, e1⟩
    have e1' : t1 = L.curW s := e1
    subst e1'
    exact faults.handle_fault.chainDK hA a _ _ D Pz hc hrun hRV
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => KD Ub s s' ⦄ :=
    (WP.spec_ok _).2 (S1aKD.refl D)
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∃ x ∈ OS, NamesA (capA st s x) e .ep) →
      (∀ p g, rc = .Reply p g → p ∈ H.replies ∧ ∃ x ∈ OS, ∃ g', capA st s x = .Reply p g') →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => KD Ub s s' ⦄ :=
    fun c rc e hp hH hn hr => endpoint.receive_ipc.chainDK hA a _ c blk rc e D Pz hc hrun hp hH
      (fun k hk => by rw [hH] at hk; cases hk; exact hn) hr hRV hvm
  have RS : ∀ p, p ∈ H.ntfns → H p = some .ntfn → (∃ x ∈ OS, NamesA (capA st s x) p .ntfn) →
      notification.receive_signal st ar s a (L.curW s) p blk ⦃ s' _ => KD Ub s s' ⦄ :=
    fun p hn hH hx => WP.spec_mono (receive_signal.sw hA a _ p blk I hc0 hks W hc hrun hn hH (h3 p hn)
      (hRV.zero ht hvm) (fun k hk _ => by rw [hH] at hk; cases hk; exact hx)) fun r hh =>
      D.ofRpWVK (SW.toV hh) (IrqN.ofK I rfl hh.1.ksb I.irq hh.2.1)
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

set_option maxHeartbeats 16000000 in
/-- **The `Recv` / `NBRecv` / `Wait` / `NBWait` arms: `S1aStepEnt` without `[S] hksb`.** -/
theorem syscall.syscall.recv.entK (hA : P0.ArchTotal ar) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    {s : S} (a : A) {number : Std.I64} {blk rep : Bool}
    (hnum : (number = fl4_abi.syscall.SysRecv ∧ blk = true ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysNBRecv ∧ blk = false ∧ rep = true) ∨
      (number = fl4_abi.syscall.SysWait ∧ blk = true ∧ rep = false) ∨
      (number = fl4_abi.syscall.SysNBWait ∧ blk = false ∧ rep = false))
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot ∧ CanBlock st H.tcbs Ac s2 (L.curW s2) ∧
            L.mem s2 (stA (L.curW s2)) ≠ sched.TS_INACTIVE ∧ (∀ n ∈ H.ntfns, L.epState s2 n ≠ 3#u64) ∧
            RunVcpuInv st H.tcbs s2 ∧ L.mem s2 (stA (L.curW s2)) ≠ sched.TS_RUNNING_VM ∧
            syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 _ => RunVcpuInv st H.tcbs s3 ⦄ ⦄ ⦄ ⦄ ⦄)
    {U : Set U64} (hU : UserOK st H.tcbs Cs H.omega H U s) :
    syscall.syscall st ar s a number false ⦃ _ s' _ => S1aStepEnt st H Cs OS U ia ie s' ⦄ :=
  syscall.syscall.gen.entK hA a (by
    rcases hnum with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [fl4_abi.syscall.SysRecv, fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait,
        fl4_abi.syscall.SYSCALL_MIN, fl4_abi.syscall.SYSCALL_MAX]) D Pz hpre
    (fun {Ub2 s2 a2} hQ D2 => by
      obtain ⟨Pz2, hc, hrun, h3, hRV, hvm, hhi⟩ := hQ
      unfold syscall.dispatch_syscall
      step with sched.cur_thread.spec as ⟨t2, e2⟩
      step with obj.Tcb.reg.spec as ⟨cptr⟩
      step with obj.Tcb.reg.spec as ⟨reply⟩
      have key : syscall.handle_recv st ar s2 a2 blk rep ⦃ s3 a3 => KD Ub2 s2 s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ :=
        WP.spec_and (syscall.handle_recv.chainDK hA a2 blk rep D2 Pz2 hc hrun h3 hRV hvm) hhi
      rcases hnum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall, fl4_abi.syscall.SysRecv,
          fl4_abi.syscall.SysNBRecv, fl4_abi.syscall.SysWait, fl4_abi.syscall.SysNBWait]
        exact key) hU

end Fl4ProofsA64.P1.W7.R.ST
