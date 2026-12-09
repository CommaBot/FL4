/-
P1 (aarch64, A64-P1 Wave-16 slot 5, T5b): **`handle_invocation` of the `SysCall` shape with the real `Endpoint`-send arm** (prefix `cev_`).

* **`syscall.handle_invocation.callE.chainD`**: S1aEntrySysCallA's `call.chainD` over `SnDecE` (S1aCSendEV; `reply_error` / `reply_success_empty` as there).

Named premises: [P] `P0.ArchTotal`; [S] `SnDecE`; [J] `SnFlt`. New file only.
-/
import Fl4ProofsA64.P1.S1aCSendEV
import Fl4ProofsA64.P1.S1aEntrySysCallA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` of the `SysCall` shape maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.handle_invocation.callE.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDecE st H Cs OS U Ac s cptr) (hFlt : SnFlt st H Cs OS Ac s) :
    syscall.handle_invocation st ar s a true true true false cptr ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have F : ∀ f : error.Fault, (do
        let (s1, a1) ← faults.handle_fault st ar s a (L.curW s) f
        ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
    intro f
    obtain ⟨ex, sl, Pz, hc, hrun, hRV⟩ := hFlt
    refine WP.spec_bind (faults.handle_fault.chainD hA a (L.curW s) f D Pz hc hrun hRV) ?_
    rintro ⟨s1, a1⟩ h
    simp only [WP.uncurry'_pair] at h
    exact (WP.spec_ok _).2 h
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
      obtain ⟨hsn, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
      refine WP.spec_bind (Pₘ := fun r : core.result.Result Unit error.Exc × S × A => ArmVPost st H Cs OS Vc ia ie Ac s r.2.1)
        (WP.spec_mono (syscall.decode_invocation.sendArmE hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
          true true true false buf) fun r h => by obtain ⟨_, _, _⟩ := r; exact h) ?_
      rintro ⟨r3, s1, a1⟩ hh
      simp only at hh
      obtain ⟨Ub1, hs1, D1⟩ := D.ofArmV hh
      rcases r3 with u | e1
      · try dsimp only
        step with obj.Tcb.state.spec as ⟨i6, ei6⟩
        by_cases hr : i6 = sched.TS_RESTART
        · rw [if_pos hr]
          simp only [↓reduceIte]
          have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei6]; exact hr
          refine WP.spec_bind (msg.reply_success_empty.rpwv (L.curW s) D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0 hct0) ?_
          rintro s2 ⟨P2, e2⟩
          obtain ⟨Ub2, hs2, D2⟩ := D1.ofRpPI P2
          refine WP.spec_bind (sched.set_thread_state.running.chainD D2 hct0 (e2.trans hsr)) fun s3 h3 => ?_
          obtain ⟨Ub3, hs3, D3⟩ := h3
          exact (WP.spec_ok _).2 ⟨Ub3, fun x hx => hs1 (hs2 (hs3 hx)), D3⟩
        · rw [if_neg hr]
          exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
      · cases e1 with
        | Fault f1 => exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
        | Lookup l1 => exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
        | Preempted => exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
        | Sys e2 =>
          simp only [↓reduceIte]
          refine WP.spec_bind (syscall.reply_error.rpwv (L.curW s) e2 D1.I D1.ch.sys D1.ch.sym D1.ch.blk D1.ch.hc0 D1.ch.hks hct0) ?_
          intro s2 P2
          obtain ⟨Ub2, hs2, D2⟩ := D1.ofRpPI P2
          exact (WP.spec_ok _).2 ⟨Ub2, fun x hx => hs1 (hs2 hx), D2⟩
    · simp only [↓reduceIte]; exact F _
  · simp only [↓reduceIte]; exact F _

end Fl4ProofsA64.P1.W7.R.ST
