/-
P1 (aarch64, A64-P1 Wave-15 slot 5, T5): **`handle_invocation` of the `Send` / `NBSend` shape (`is_call = false`, `can_donate = false`,
`first_phase = false`), the non-Reply arms, part 2** (prefix `snvc_`).

* **`SnDec`**: the lookups' facts (the sibling of S1aEntrySysReplyRecvA's `RrDec`): the invoked cap is a covered arm (`SnArm`: a Notification cap, `DecNop`,
  `DecArmRej`), `DecPre`, `SysPlace`.
* **`SnFlt`**: the facts `handle_fault` needs at the start state (a blocking lookup failure sends a fault): `SysPlace`, `CanBlock`, not inactive,
  `RunVcpuInv`.
* **`syscall.handle_invocation.send.chainD`**: `handle_invocation st ar s a false blk false false cptr` maps a chain state with `DelIn` to one:
  the lookups are pure, the covered arms by `decode_invocation.sendArm`, a restarted caller set running by
  `sched.set_thread_state.running.chainD`, the lookup failures (blocking) by `faults.handle_fault.chainD`.

Named premises: [P] `P0.ArchTotal`; [S] `SnDec` (covers only Notification + rejected arms: the Endpoint-send arm and the real decode arms are
excluded by it, as `RrDec` excludes the non-Reply arms; producer: the entry layer's lookup facts); [J] `SnFlt` (per-run, a run antecedent, not a
quantifier over states). New file only.
-/
import Fl4ProofsA64.P1.S1aCSendV
import Fl4ProofsA64.P1.S1aEntryRpWVD

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **The lookups' facts of the invoked cap** (module docstring). -/
def SnDec (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArm cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

variable (st) in
/-- **The fault facts at the start state** (module docstring). -/
def SnFlt (H : Heap) (Cs OS Ac : Set U64) (s : S) : Prop :=
  ∃ (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64), SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot ∧
    CanBlock st H.tcbs Ac s (L.curW s) ∧ L.mem s (stA (L.curW s)) ≠ sched.TS_INACTIVE ∧ RunVcpuInv st H.tcbs s

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` of the `Send` / `NBSend` shape maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.handle_invocation.send.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk : Bool)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : SnDec st H Cs OS U Ac s cptr) (hFlt : blk = true → SnFlt st H Cs OS Ac s) :
    syscall.handle_invocation st ar s a false blk false false cptr ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have D0 : ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s := ⟨Ub, subset_rfl, D⟩
  have F : ∀ f : error.Fault, blk = true → (do
        let (s1, a1) ← faults.handle_fault st ar s a (L.curW s) f
        ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ _ s' _ => ∃ Ub', Ub' ⊆ Ub ∧
        S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
    intro f hb
    obtain ⟨ex, sl, Pz, hc, hrun, hRV⟩ := hFlt hb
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
      refine WP.spec_bind (Pₘ := fun r : core.result.Result Unit error.Exc × S × A => ArmNPost st H Cs OS Vc ia ie Ac s r.2.1)
        (WP.spec_mono (syscall.decode_invocation.sendArm hA D.I Dp Pp' D.ch.sys D.ch.sym ec D.ch.hks a hsn length
          blk false false false buf) fun r h => by obtain ⟨_, _, _⟩ := r; exact h) ?_
      rintro ⟨r3, s1, a1⟩ hh
      simp only at hh
      obtain ⟨Ub1, hs1, D1⟩ := D.ofArmN hh
      rcases r3 with u | e1
      · try dsimp only
        step with obj.Tcb.state.spec as ⟨i6, ei6⟩
        by_cases hr : i6 = sched.TS_RESTART
        · rw [if_pos hr]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei6]; exact hr
          refine WP.spec_bind (sched.set_thread_state.running.chainD D1 hct0 hsr) fun s3 h3 => ?_
          obtain ⟨Ub3, hs3, D3⟩ := h3
          exact (WP.spec_ok _).2 ⟨Ub3, hs3.trans hs1, D3⟩
        · rw [if_neg hr]
          exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
      · cases e1 <;> (try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]) <;>
          exact (WP.spec_ok _).2 ⟨Ub1, hs1, D1⟩
    · try dsimp only
      by_cases hb : blk = true
      · rw [if_pos hb]; exact F _ hb
      · rw [if_neg hb]; exact (WP.spec_ok _).2 D0
  · try dsimp only
    by_cases hb : blk = true
    · rw [if_pos hb]; exact F _ hb
    · rw [if_neg hb]; exact (WP.spec_ok _).2 D0

end Fl4ProofsA64.P1.W7.R.ST
