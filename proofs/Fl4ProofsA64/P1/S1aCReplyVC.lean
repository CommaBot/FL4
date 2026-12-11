/-
P1 (aarch64, A64-P1 Wave-14 slot 2, T2): **the Reply walk with `VKeep` and `IrqN`, part 3: the Reply-cap arm and `handle_invocation`**
(prefix `rpwvc2_`).

* **`ArmVPost`**: the Reply arm's post (S1aCReplyA's `ArmQIAt ∧ TabKeepOrZero ∧ ArmVsK ∧ XferSlots2`, `BlkOK`, the carry `XC` / `XV`,
  `VKeep` and `IrqN` at its end); **`S1aChainD.ofArmV`**: it keeps the chain with `DelIn` (`S1aChain.ofXfer2`, `DelIn.ofCarry`).
* **`syscall.decode_invocation.reply_armV`**: S1aCReplyA's `reply_armS` with the caller's restart's `VKeep` (the `K8.Foot` of
  `set_thread_state.dfA`) and `ipc.do_reply_transfer.rpwv` (S1aCReplyVT).
* **`sched.set_thread_state.running.chainD`**: a restarted thread set running keeps the chain (a `DMD t` step, `RpWI.dmd`).
* **`syscall.handle_invocation.reply.chainD`**: `handle_invocation` of a non-call, non-blocking, donating first phase (the `ReplyRecv`
  shape `is_call = false`, `blocking = false`, `can_donate = true`, `first_phase = true`) on a Reply cap maps a chain state with
  `DelIn` to one. The lookups are pure; the non-Reply arms are excluded by the premise `hDec` (a run antecedent on the lookup
  results, not a quantifier over states).

Named premises: [P] `P0.ArchTotal`; [J] `hDec` (the lookups' results: the invoked cap is a Reply cap, `DecPre`, `SysPlace`;
producer: the entry layer's lookup facts, as `DecPre` in `reply_armS`). New file only.
-/
import Fl4ProofsA64.P1.S1aCReplyVT
import Fl4ProofsA64.P1.S1aCReplyA
import Fl4ProofsA64.P1.S1aEntryChain

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **The Reply arm's post** (module docstring). -/
def ArmVPost (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s q : S) : Prop :=
  (ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ XferSlots2 st H OS Vc s q) ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q ∧ XC st OS Vc s q ∧ XV st H OS Vc s q ∧
    VKeep st H.tcbs Vc s q ∧ IrqN st (L.ksb q) q

/-- **The Reply arm's post keeps the chain with `DelIn`** (module docstring). -/
theorem S1aChainD.ofArmV {s q : S}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (P : ArmVPost st H Cs OS Vc ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty q :=
  let ⟨Ub', hs, c⟩ := D.ch.ofXfer2 P.1 P.2.1
  ⟨Ub', hs, ⟨c, DelIn.ofCarry D.I P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2⟩⟩

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **The Reply arm of `decode_invocation` with the VCPU frame and `IrqN`** (module docstring). -/
theorem syscall.decode_invocation.reply_armV (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p : U64} {g : Bool}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Reply p g) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Reply p g) blk call don fp buf extra
      ⦃ _ s' _ => ArmVPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have hpR : p ∈ H.replies := D.cap.1.2.2 p g rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  try dsimp only
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
    (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
      (runnable_ok D.run).2)) (sched.set_thread_state.dfA s (L.curW s) sched.TS_RESTART D.bxi.blk hct)) ?_
  rintro s1 ⟨⟨⟨R1, Q1, k1, a1⟩, h1, -, -, kt1⟩, f1, -⟩
  have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [kb1]; exact hks
  have A1 := ArmQIAt.ofDelR R1 Q1 a1.toVs
  have fd := K8.Foot.d (foot_noSc (Es := EH H) f1)
  have vk1 : VKeep st H.tcbs Vc s s1 :=
    VKeep.of_kwd8 I.del.os I.del.vc I.del.sca D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.1.1
      D.bxi.blk.2.2.2.2.sub (fun _ he => he) I.vty fd
  obtain ⟨k0, t0, v0⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os I.del.sca I.del.vr hks B.ly.ksw P.core0
    D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.2.2.sub (fun _ he => he) fd
  have xc1 : XC st OS Vc s s1 := XC.keep k0 t0
  have xv1 : XV st H OS Vc s s1 := XV.keep v0 k0
  have I1 := DelIn.ofCarry I xc1 xv1 vk1 (by rw [kb1]; exact R1.irq)
  refine WP.spec_bind (ipc.do_reply_transfer.rpwv hA a (L.curW s) p g (P.keepO k1 kb1) R1.sys R1.sym h1 I1 hks1
    hpR hct (D.rv.restart kt1 (D.rv.zero hct D.nvm))) fun r hh => ?_
  obtain ⟨s2, a2⟩ := r
  simp only [WP.uncurry'_pair] at hh
  obtain ⟨⟨S2, Y2, b2, xc, xv, q, x1, v1, x2, v2⟩, vk, irq⟩ := hh
  have A2 := ArmQIAt.ofXC (ia := ia) (ie := ie) ⟨S2, Y2⟩ ⟨Ac, b2⟩ xc xv.1.toVs
  have avk := ArmVsK.trans a1 k1 xv.1
  exact (WP.spec_ok _).2 ⟨⟨A1.1.transV A2.1 avk.toVs, A1.2.trans A2.2, avk, q,
    XferSlots.before (fun z hz => k1.capA hz) x1, (XV.keep a1 k1).trans v1, x2, v2⟩, b2, xc1.trans xc, xv1.trans xv,
    vk1.trans vk, irq⟩

set_option maxHeartbeats 4000000 in
/-- **A restarted thread set running keeps the chain** (module docstring). -/
theorem sched.set_thread_state.running.chainD {s : S} {t : U64}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (ht : t ∈ H.tcbs) (hr : L.mem s (stA t) = sched.TS_RESTART) :
    sched.set_thread_state st s t sched.TS_RUNNING ⦃ s' => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have W0 : RpWI st H Cs OS Vc ia ie Ac s s := ⟨RpWV.start D.ch.sys D.ch.sym D.ch.blk, D.I.irq⟩
  have hH : H t = some .tcb := ht
  have nm : ∀ k, H t = some k → ¬ (ia ≤ t.val ∧ t.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) t k :=
    fun k hk hia => by
      rw [hH] at hk; cases hk
      exact D.ch.sys.ln t .tcb hH (LiveQ.tcb hH (Or.inl (by rw [hr]; simp [sched.TS_RESTART, sched.TS_INACTIVE]))) hia
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.dmdT t sched.TS_RUNNING D.ch.blk D.ch.sys.ly.h0 D.ch.sym
    D.ch.sys.vr ht (by rw [hr]; exact restart_ne.1))
    (sched.set_thread_state.running_bxi (BlkOK.bxi D.ch.blk) ht hr)) fun s' ⟨d, h5⟩ => ?_
  obtain ⟨W, -⟩ := RpWI.dmd D.I D.ch.hc0 D.ch.hks W0 nm d h5.blk
  exact D.ofRpPI W.toPI

set_option maxHeartbeats 8000000 in
/-- **`handle_invocation` of a Reply cap (the `ReplyRecv` shape) maps a chain state with `DelIn` to one** (module docstring). -/
theorem syscall.handle_invocation.reply.chainD (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64)
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (hDec : ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      (∃ p g, cap = .Reply p g) ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot) :
    syscall.handle_invocation st ar s a false false true true cptr ⦃ r s' _ => ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s' ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct0 : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  have D0 : ∃ Ub', Ub' ⊆ Ub ∧
      S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s := ⟨Ub, subset_rfl, D⟩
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
      obtain ⟨⟨p, g, rfl⟩, Dp, Pp'⟩ := hDec r1 cap buf info e er ec ei eb er2
      refine WP.spec_bind (Pₘ := fun r : core.result.Result Unit error.Exc × S × A => ArmVPost st H Cs OS Vc ia ie Ac s r.2.1)
        (WP.spec_mono (syscall.decode_invocation.reply_armV hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks a info.label length
          false true true true buf) fun r h => by obtain ⟨_, _, _⟩ := r; exact h) ?_
      rintro ⟨r3, s1, a1⟩ hh
      simp only at hh
      obtain ⟨Ub1, hs1, D1⟩ := D.ofArmV hh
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
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 D0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).2 D0

end Fl4ProofsA64.P1.W7.R.ST
