/-
P1 (aarch64, Wave 19 slot 2, layer A, part 2): **`handle_invocation` / the invocation body / the dispatch over a decode that ends in `S1aKX`**.

`S1aKsbHi`'s `handle_invocation.gen.chainDK`, `S1aKsbGen`'s `invBody.gen.chainDK` and `dispatch_syscall.{send,call}Gen.chainDK` take a decode whose
post is the chain at the *same* R2 witnesses and continue from it, so a decode that changes the witnesses (a deleting arm) cannot be fed to them.
The four theorems below are those proofs with `S1aKX` for `S1aKD` (the post state's witnesses are `obtain`ed; the stage lemmas of S1aKsbD /
S1aKsbFin run at them and are lifted by `S1aKX.ofKD`). They are the more general statements: each `…chainDK` follows from its `…chainX` through
`KDecX.ofKD`-style packing of its `hdec`; both exist only because those files are frozen, so merge them when thawed.
Named premises: [P] `P0.ArchTotal`; [J] `SnFlt` (as S1aKsbHi). No new [S]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aKXD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "KX" Ub:max s0:max s:max => S1aKX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDcX" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDecX st ar H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s a c call blk don fp

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` over any decode ending in `S1aKX`** (`syscall.handle_invocation.gen.chainDK` with `S1aKX`). -/
theorem syscall.handle_invocation.gen.chainX (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (call blk don fp : Bool) (D : CD Ub s) (hFlt : blk = true → SnFlt st H Cs OS Ac s)
    (hdec : ∀ r1 cap buf info e length, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      syscall.decode_invocation st ar s a info.label length r1.slot cap blk call don fp buf e ⦃ _ s1 _ => KX Ub s s1 ⦄) :
    syscall.handle_invocation st ar s a call blk don fp cptr ⦃ _ s' _ => KX Ub s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have D0 : KX Ub s s := S1aKX.ofKD (S1aKD.refl D)
  have F : ∀ f : error.Fault, blk = true → (do
        let (s1, a1) ← faults.handle_fault st ar s a (L.curW s) f
        ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ _ s' _ => KX Ub s s' ⦄ := by
    intro f hb
    obtain ⟨ex, sl, Pz, hc, hrun, hRV⟩ := hFlt hb
    refine WP.spec_bind (faults.handle_fault.chainDK hA a (L.curW s) f D Pz hc hrun hRV) ?_
    rintro ⟨s1, a1⟩ h
    simp only [WP.uncurry'_pair] at h
    exact (WP.spec_ok _).2 (S1aKX.ofKD h)
  unfold syscall.handle_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  refine WP.spec_bind (spec_eq' (P0.msg.msg_info.p0 st s (L.curW s) hS)) fun info hei => ?_
  obtain ⟨ei, -⟩ := hei
  refine WP.spec_bind (spec_eq' (P0.cspace.lookup_slot.p0 st s (L.curW s) cptr hS)) fun r her => ?_
  obtain ⟨er, -⟩ := her
  rcases r with r1 | lf
  · dsimp only
    refine WP.spec_bind (spec_eq' (P0.obj.Slot.cap.p0 st r1.slot s hS)) fun cap hec => ?_
    obtain ⟨ec, -⟩ := hec
    refine WP.spec_bind (spec_eq' (P0.msg.lookup_ipc_buffer.p0 st s false (L.curW s) hS)) fun buf heb => ?_
    obtain ⟨eb, -⟩ := heb
    refine WP.spec_bind (spec_eq' (P0.ipc.lookup_extra_caps.p0 st s (L.curW s) buf info hS)) fun r2 her2 => ?_
    obtain ⟨er2, -⟩ := her2
    rcases r2 with e | f
    · dsimp only
      refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun length _ => ?_
      · split <;> (try split) <;> exact (WP.spec_ok _).2 trivial
      refine WP.spec_bind (hdec r1 cap buf info e length er ec ei eb er2) ?_
      rintro ⟨r3, s1, a1⟩ hh
      try simp only at hh
      obtain ⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩ := hh
      rcases r3 with u | e1
      · try dsimp only
        step with obj.Tcb.state.spec as ⟨i6, ei6⟩
        by_cases hr : i6 = sched.TS_RESTART
        · rw [if_pos hr]
          have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei6]; exact hr
          cases call
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            refine WP.spec_bind (sched.set_thread_state.running.chainDK D1 hct0 hsr) fun s3 h3 => ?_
            exact (WP.spec_ok _).2 (S1aKX.tr hs1 k1 (S1aKX.ofKD h3))
          · simp only [↓reduceIte]
            refine WP.spec_bind (msg.reply_success_empty.rpwv (L.curW s) D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0
              hct0) ?_
            rintro s2 ⟨P2, e2⟩
            obtain ⟨Ub2, hs2, D2, k2⟩ := D1.ofRpPIK P2
            refine WP.spec_bind (sched.set_thread_state.running.chainDK D2 hct0 (e2.trans hsr)) fun s3 h3 => ?_
            exact (WP.spec_ok _).2 (S1aKX.tr (hs2.trans hs1) (k2.trans k1) (S1aKX.ofKD h3))
        · rw [if_neg hr]
          exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩
      · cases e1 with
        | Fault f1 => exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩
        | Lookup l1 => exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩
        | Preempted => exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩
        | Sys e2 =>
          cases call
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩
          · simp only [↓reduceIte]
            refine WP.spec_bind (syscall.reply_error.rpwv (L.curW s) e2 D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0
              D1.ch.hks hct0) ?_
            intro s2 P2
            exact (WP.spec_ok _).2 (S1aKX.tr hs1 k1 (S1aKX.ofKD (D1.ofRpPIK P2)))
    · try dsimp only
      by_cases hb : blk = true
      · rw [if_pos hb]; exact F _ hb
      · rw [if_neg hb]; exact (WP.spec_ok _).2 D0
  · try dsimp only
    by_cases hb : blk = true
    · rw [if_pos hb]; exact F _ hb
    · rw [if_neg hb]; exact (WP.spec_ok _).2 D0

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` then `after_invocation` over any decode ending in `S1aKX`** (`invBody.gen.chainDK` with `S1aKX`). -/
theorem syscall.invBody.gen.chainX (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (call blk don fp : Bool)
    (D : CD Ub s) (hFlt : blk = true → SnFlt st H Cs OS Ac s) (hdec : KDcX Ub s a cptr call blk don fp)
    (hpre : syscall.handle_invocation st ar s a call blk don fp cptr ⦃ r s1 a1 =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧
      (∀ e, r = core.result.Result.Err e → McsPre st ar H Ac s1 a1 ∧
        syscall.mcs_preemption_point st ar s1 a1 ⦃ s1' a1' => ar.take_pending_irq a1' ⦃ irq a2 =>
          (irq != syscall.NO_IRQ) = true →
            SysPlace st H Cs H.frame H.replies H.ntfns OS s1' extra slot ∧ RunVcpuInv st H.tcbs s1' ⦄ ⦄) ∧
      syscall.after_invocation st ar s1 a1 r ⦃ _ s2 _ => RunVcpuInv st H.tcbs s2 ⦄ ⦄) :
    (do
      let (r, s1, a1) ← syscall.handle_invocation st ar s a call blk don fp cptr
      let (_, s2, a2) ← syscall.after_invocation st ar s1 a1 r
      ok (s2, a2)) ⦃ s' _ => KX Ub s s' ∧ RunVcpuInv st H.tcbs s' ⦄ := by
  refine WP.spec_bind (WP.spec_and (syscall.handle_invocation.gen.chainX hA a cptr call blk don fp D hFlt hdec) hpre) ?_
  rintro ⟨r, s1, a1⟩ h
  obtain ⟨⟨_, _, _, _, _, _, _, Ub1, hs1, D1, k1⟩, Pz1, hmc, hq⟩ := h
  try dsimp only
  refine WP.spec_bind (WP.spec_and (syscall.after_invocation.chainDK hA a1 r D1 Pz1 hmc) hq) ?_
  rintro ⟨b, s2, a2⟩ ⟨h2, hr⟩
  exact (WP.spec_ok _).2 ⟨S1aKX.tr hs1 k1 (S1aKX.ofKD h2), hr⟩

set_option maxHeartbeats 2000000 in
/-- **The dispatch of the `Send` / `NBSend` arms over any decode ending in `S1aKX`** (`sendGen.chainDK` with `S1aKX`). -/
theorem syscall.dispatch_syscall.sendGen.chainX (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) {Dec : S → U64 → Prop}
    (hQ : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      Dec s cptr ∧ (blk = true → SnFlt st H Cs OS Ac s) ∧ SnRun st ar H Cs OS Ac extra slot blk s a cptr)
    (hdec : ∀ cptr, Dec s cptr → KDcX Ub s a cptr false blk false false) :
    syscall.dispatch_syscall st ar s a number ⦃ s3 _ => KX Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2, h3⟩ := hQ cptr ec
  rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true, if_true, ↓reduceIte]
    exact syscall.invBody.gen.chainX hA a cptr false true false false D h2 (hdec cptr h1) h3
  · simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend]
    exact syscall.invBody.gen.chainX hA a cptr false false false false D h2 (hdec cptr h1) h3

set_option maxHeartbeats 2000000 in
/-- **The dispatch of `SysCall` over any decode ending in `S1aKX`** (`callGen.chainDK` with `S1aKX`). -/
theorem syscall.dispatch_syscall.callGen.chainX (hA : P0.ArchTotal ar) {s : S} (a : A) (D : CD Ub s)
    {Dec : S → U64 → Prop}
    (hQ : ∀ cptr, obj.Tcb.reg st (L.curW s) s layout.reg.CAP = ok cptr →
      Dec s cptr ∧ SnFlt st H Cs OS Ac s ∧ CaRun st ar H Cs OS Ac extra slot s a cptr)
    (hdec : ∀ cptr, Dec s cptr → KDcX Ub s a cptr true true true false) :
    syscall.dispatch_syscall st ar s a fl4_abi.syscall.SysCall ⦃ s3 _ => KX Ub s s3 ∧ RunVcpuInv st H.tcbs s3 ⦄ := by
  unfold syscall.dispatch_syscall
  step with sched.cur_thread.spec as ⟨t2, e2⟩
  have e2' : t2 = L.curW s := e2
  subst e2'
  refine WP.spec_bind (WP.spec_and (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total)
    (spec_eq' (P0.obj.Tcb.reg.p0 st (L.curW s) s layout.reg.CAP L.total))) fun cptr hc => ?_
  obtain ⟨-, ec, -⟩ := hc
  refine WP.spec_bind (Pₘ := fun _ => True) (P0.obj.Tcb.reg.p0 st _ s layout.reg.REPLY L.total) fun reply _ => ?_
  obtain ⟨h1, h2, h3⟩ := hQ cptr ec
  simp [fl4_abi.syscall.SysSend, fl4_abi.syscall.SysNBSend, fl4_abi.syscall.SysCall]
  exact syscall.invBody.gen.chainX hA a cptr true true true false D (fun _ => h2) (hdec cptr h1) h3

end Fl4ProofsA64.P1.W7.R.ST
