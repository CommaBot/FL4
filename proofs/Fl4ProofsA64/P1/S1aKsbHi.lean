/-
P1 (aarch64, Wave 18 slot 1, stage 1a part 2): **one parameterised `handle_invocation`, with the kernel base kept**.

`handle_invocation.{send,sendE,sendC,sendT,call,callE,callT,reply}.chainD` repeat one proof: the lookups are pure, the arm is
`decode_invocation`, and the tail (a restarted caller set running, `reply_success_empty` / `reply_error` of a call, `handle_fault` of a
failed blocking lookup) only needs the chain at the decode's end state. **`syscall.handle_invocation.gen.chainW`** takes the decode
as a premise, a per-run triple at this very state `s` (no `∀ σ` hook), and answers `S1aKW W`: the chain at some R2 witnesses satisfying `W`.
`W` must hold of the entry's witnesses (the paths that do not change them). **`.chainDK`** is `W` = "the entry's witnesses" and answers `S1aKD`:
instances supply the decode by `decode_invocation.sendArm{,E,T,C}` plus `S1aChainD.ofArm*K`. `S1aKXInv`'s `.chainX` is `W` = `True`.
Named premises: [P] `P0.ArchTotal`; [J] `SnFlt` (S1aCSendVC). No new [S]/[W]. New file only.
-/
import Fl4ProofsA64.P1.S1aKsbD
import Fl4ProofsA64.P1.S1aCSendVC
import Fl4ProofsA64.P1.S1aEntrySysCallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "KD" Ub:max s0:max s:max =>
  S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

variable (st ar) in
/-- **`S1aKD` at some R2 witnesses satisfying `W`.** -/
def S1aKW (W : Set U64 → Set U64 → Set U64 → Set U64 → (U64 → Nat) → (U64 → Nat) → (U64 → Nat) → Prop)
    (H : Heap) (Cs OS Vc Uq Ub Pt Kt : Set U64) (KLv : U64 → Nat) (n : U64) (ia ie : Nat)
    (Ac : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (s0 s : S) : Prop :=
  ∃ (Pp Tb Hr Te : Set U64) (Lv Re bits : U64 → Nat), W Pp Tb Hr Te Lv Re bits ∧
    S1aKD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s0 s

local notation "KW" W:max Ub:max s0:max s:max => S1aKW st ar W H Cs OS Vc Uq Ub Pt Kt KLv n ia ie Ac K Ty s0 s

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` over any decode ending in `S1aKW W`** (module docstring). -/
theorem syscall.handle_invocation.gen.chainW (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (call blk don fp : Bool) {W : Set U64 → Set U64 → Set U64 → Set U64 → (U64 → Nat) → (U64 → Nat) → (U64 → Nat) → Prop}
    (hW : W Pp Tb Hr Te Lv Re bits) (D : CD Ub s) (hFlt : blk = true → SnFlt st H Cs OS Ac s)
    (hdec : ∀ r1 cap buf info e length, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      syscall.decode_invocation st ar s a info.label length r1.slot cap blk call don fp buf e ⦃ _ s1 _ => KW W Ub s s1 ⦄) :
    syscall.handle_invocation st ar s a call blk don fp cptr ⦃ _ s' _ => KW W Ub s s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have D0 : KW W Ub s s := ⟨_, _, _, _, _, _, _, hW, S1aKD.refl D⟩
  have F : ∀ f : error.Fault, blk = true → (do
        let (s1, a1) ← faults.handle_fault st ar s a (L.curW s) f
        ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ _ s' _ => KW W Ub s s' ⦄ := by
    intro f hb
    obtain ⟨ex, sl, Pz, hc, hrun, hRV⟩ := hFlt hb
    refine WP.spec_bind (faults.handle_fault.chainDK hA a (L.curW s) f D Pz hc hrun hRV) ?_
    rintro ⟨s1, a1⟩ h
    simp only [WP.uncurry'_pair] at h
    exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW, h⟩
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
      obtain ⟨_, _, _, _, _, _, _, hW1, Ub1, hs1, D1, k1⟩ := hh
      rcases r3 with u | e1
      · try dsimp only
        step with obj.Tcb.state.spec as ⟨i6, ei6⟩
        by_cases hr : i6 = sched.TS_RESTART
        · rw [if_pos hr]
          have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei6]; exact hr
          cases call
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            refine WP.spec_bind (sched.set_thread_state.running.chainDK D1 hct0 hsr) fun s3 h3 => ?_
            exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, S1aKD.tr hs1 k1 h3⟩
          · simp only [↓reduceIte]
            refine WP.spec_bind (msg.reply_success_empty.rpwv (L.curW s) D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0
              hct0) ?_
            rintro s2 ⟨P2, e2⟩
            obtain ⟨Ub2, hs2, D2, k2⟩ := D1.ofRpPIK P2
            refine WP.spec_bind (sched.set_thread_state.running.chainDK D2 hct0 (e2.trans hsr)) fun s3 h3 => ?_
            exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, S1aKD.tr (hs2.trans hs1) (k2.trans k1) h3⟩
        · rw [if_neg hr]
          exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, Ub1, hs1, D1, k1⟩
      · cases e1 with
        | Fault f1 => exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, Ub1, hs1, D1, k1⟩
        | Lookup l1 => exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, Ub1, hs1, D1, k1⟩
        | Preempted => exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, Ub1, hs1, D1, k1⟩
        | Sys e2 =>
          cases call
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, Ub1, hs1, D1, k1⟩
          · simp only [↓reduceIte]
            refine WP.spec_bind (syscall.reply_error.rpwv (L.curW s) e2 D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0
              D1.ch.hks hct0) ?_
            intro s2 P2
            exact (WP.spec_ok _).2 ⟨_, _, _, _, _, _, _, hW1, S1aKD.tr hs1 k1 (D1.ofRpPIK P2)⟩
    · try dsimp only
      by_cases hb : blk = true
      · rw [if_pos hb]; exact F _ hb
      · rw [if_neg hb]; exact (WP.spec_ok _).2 D0
  · try dsimp only
    by_cases hb : blk = true
    · rw [if_pos hb]; exact F _ hb
    · rw [if_neg hb]; exact (WP.spec_ok _).2 D0

/-- **`handle_invocation` over any decode maps a chain state with `DelIn` to one, the kernel base kept** (module docstring). -/
theorem syscall.handle_invocation.gen.chainDK (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (call blk don fp : Bool) (D : CD Ub s) (hFlt : blk = true → SnFlt st H Cs OS Ac s)
    (hdec : ∀ r1 cap buf info e length, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      syscall.decode_invocation st ar s a info.label length r1.slot cap blk call don fp buf e ⦃ _ s1 _ => KD Ub s s1 ⦄) :
    syscall.handle_invocation st ar s a call blk don fp cptr ⦃ _ s' _ => KD Ub s s' ⦄ := by
  refine WP.spec_mono (syscall.handle_invocation.gen.chainW hA a cptr call blk don fp
    (W := fun p t h e l r b => (p, t, h, e, l, r, b) = (Pp, Tb, Hr, Te, Lv, Re, bits)) rfl D hFlt
    fun r1 cap buf info e length er ec ei eb er2 =>
      WP.spec_mono (hdec r1 cap buf info e length er ec ei eb er2) fun r h => by
        obtain ⟨_, s1, _⟩ := r
        exact ⟨_, _, _, _, _, _, _, rfl, h⟩) fun r h => ?_
  obtain ⟨_, s', _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, hw, h⟩ := h
  cases hw
  exact h

end Fl4ProofsA64.P1.W7.R.ST
