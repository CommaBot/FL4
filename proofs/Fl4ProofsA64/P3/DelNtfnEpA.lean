/-
P3 (aarch64, delete hooks W3, contract §45 step 1, executor 18): **the endpoint relation across
`cancel_all_signals`**. `EpStateRel.frameN` is the sibling of `EpStateRel.frameX` (`P3/IpcCancelA`) for a step that
restarts notification waiters: FL4 changes the state word and the `Ep` links of a set `Q` of TCBs blocked on the
notification `n` (`SigWrA`), the spec keeps what `NtfnTcbKeepA` says, and the new state words are read off
`NtfnStateRel`. No waiter is on an endpoint queue (its block object is `n ∉ E`), so no endpoint reads a written word.
No named premise; new module.
-/
import Fl4ProofsA64.P3.IpcCancelA
import Fl4ProofsA64.P3.EpWriteA
import Fl4ProofsA64.P3.SigFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Fl4SpecA64

/-- A word of the TCB at `y` is none of the words the loop writes in another TCB. -/
private theorem otherTcbN {T E R : Set U64} {Bf : Set (U64 × Word)} (hP : EPlaced T E R Bf) {y q a : U64}
    (hy : y ∈ T) (hq : q ∈ T) (hne : y ≠ q) (h1 : y.val ≤ a.val) (h2 : a.val < y.val + 4096) :
    a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q := by
  have hqa := hP.tcb q hq
  have := tcb_disj hP hy hq hne.symm
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := val_st hqa; rw [← e] at this; omega
  · have := val_next hqa; rw [← e] at this; omega
  · have := val_prev hqa; rw [← e] at this; omega

/-- A word outside every TCB is none of the written TCB words. -/
private theorem offTcbN {T E R : Set U64} {Bf : Set (U64 × Word)} (hP : EPlaced T E R Bf) {q a : U64}
    (hq : q ∈ T) (h : a.val < q.val ∨ q.val + 4096 ≤ a.val) :
    a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q := by
  have hqa := hP.tcb q hq
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := val_st hqa; rw [← e] at this; omega
  · have := val_next hqa; rw [← e] at this; omega
  · have := val_prev hqa; rw [← e] at this; omega

/-- **`EpStateRel` across the restart of the waiters of a notification.** -/
theorem EpStateRel.frameN {N T E R : Set U64} {Bf : Set (U64 × Word)} {m m' : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) (hP : IPlacedA N T E R Bf) {n : U64} (hn : n ∈ N)
    {Q : Set U64} (hQ : ∀ q ∈ Q, q ∈ T ∧ m (tBlockA q) = n)
    (hm : ∀ a, Aligned a → EFoot T E R Bf a → ¬ SigWrA Q n a → m' a = m a)
    (hst : ∀ t ∈ T, ∀ z, σ'.kheap (specPtr t) = some (.tcb z) → (m' (stA t)).val = tsCode z.tcbState)
    (hk : NtfnTcbKeepA σ σ') : EpStateRel T E R Bf m' σ' := by
  have keep : ∀ a, Aligned a → EFoot T E R Bf a →
      (∀ q ∈ Q, a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q) → m' a = m a := by
    intro a ha hf h
    refine hm a ha hf ?_
    rintro (⟨h1, h2⟩ | ⟨q, hq, e | e | e⟩)
    · exact nw_not_efoot hP hn h1 h2 hf
    · exact (h q hq).1 e
    · exact (h q hq).2.1 e
    · exact (h q hq).2.2 e
  have hTF : ∀ y ∈ T, ∀ a, Aligned a → TF y a → a ≠ stA y → m' a = m a := by
    intro y hy a ha hf hne
    refine keep a ha (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hf⟩))) fun q hq => ?_
    by_cases e : y = q
    · subst e
      have hya := hP.e.tcb y hy
      exact ⟨hne, fun e => TL.not_tf (e ▸ (a_next hya).2) hf, fun e => TL.not_tf (e ▸ (a_prev hya).2) hf⟩
    · exact otherTcbN hP.e hy (hQ q hq).1 e hf.1 (by have := TF.range hf; omega)
  refine ⟨fun e he => ?_, fun r hr => ?_, fun t ht => ?_, fun bp hb k hk' => ?_⟩
  · obtain ⟨x, hkx, hx⟩ := hR.ep e he
    have hew : ∀ a : U64, (a.val = e.val ∨ a.val = e.val + 8) →
        ∀ q ∈ Q, a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q := by
      intro a ha q hq
      have := hP.e.et e he q (hQ q hq).1
      exact offTcbN hP.e (hQ q hq).1 (by omega)
    refine ⟨x, hk.ep _ _ hkx, hx.frame (keep _ (a_head hP.e he).1 (a_head hP.e he).2 (hew _ (Or.inl (val_head e))))
      (keep _ (a_ts hP.e he).1 (a_ts hP.e he).2 (hew _ (Or.inr (val_ts hP.e he)))) fun y hy hq => ?_⟩
    have hya := hP.e.tcb y hy
    have hb : m (tBlockA y) = e := (hx.blocked hq).2
    have hyQ : y ∉ Q := fun h => by
      have e1 : e = n := hb.symm.trans (hQ y h).2
      have := hP.ne n hn e he
      rw [e1] at this
      omega
    have hw : ∀ a : U64, y.val ≤ a.val → a.val < y.val + 4096 →
        ∀ q ∈ Q, a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q := fun a h1 h2 q hq =>
      otherTcbN hP.e hy (hQ q hq).1 (fun e => hyQ (e ▸ hq)) h1 h2
    have hl : ∀ a, Aligned a → TL y a → m' a = m a := fun a ha hl => by
      refine keep a ha (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inr hl⟩))) (hw a ?_ ?_) <;>
        (unfold TL at hl; omega)
    have hf : ∀ a, Aligned a → TF y a → m' a = m a := fun a ha hf =>
      keep a ha (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hf⟩))) (hw a hf.1 (by have := TF.range hf; omega))
    exact ⟨hf _ (a_st hya).1 (a_st hya).2, hf _ (a_blk hya).1 (a_blk hya).2,
      hl _ (a_prev hya).1 (a_prev hya).2, hl _ (a_next hya).1 (a_next hya).2⟩
  · obtain ⟨x, hkx, hx⟩ := hR.reply r hr
    refine ⟨x, hk.reply _ _ hkx, ?_⟩
    rw [hx, keep _ (a_rtcb hP.e hr).1 (a_rtcb hP.e hr).2 fun q hq => ?_]
    have := hP.e.rt r hr q (hQ q hq).1
    exact offTcbN hP.e (hQ q hq).1 (by rw [rTcbA_val]; omega)
  · obtain ⟨x, hkx, hx⟩ := hR.tcb t ht
    obtain ⟨z, hkz, ka, kf, kb, kp, -, -, ks⟩ := hk.tcb _ _ hkx
    have hta := hP.e.tcb t ht
    have w : ∀ a, Aligned a ∧ TF t a → a.val ≠ t.val + 3328 → m' a = m a := fun a h hne =>
      hTF t ht a h.1 h.2 (fun e => hne (by rw [e]; exact val_st hta))
    have e_blk : m' (tBlockA t) = m (tBlockA t) := w _ (a_blk hta) (by rw [val_blk hta]; omega)
    have e_badge : m' (tBadgeA t) = m (tBadgeA t) := w _ (a_badge hta) (by rw [val_badge hta]; omega)
    have e_flags : m' (tFlagsA t) = m (tFlagsA t) := w _ (a_flags hta) (by rw [val_flags hta]; omega)
    have e_reply : m' (tReplyA t) = m (tReplyA t) := w _ (a_reply hta) (by rw [val_reply hta]; omega)
    have e_bound : m' (tBoundA t) = m (tBoundA t) := w _ (a_bound hta) (by rw [val_bound hta]; omega)
    have e_fault : m' (tFaultA t) = m (tFaultA t) := w _ (a_fault hta) (by rw [val_fault hta]; omega)
    have e_prio : m' (prioA t) = m (prioA t) := w _ (a_prio hta) (by rw [val_prio hta]; omega)
    refine ⟨z, hkz, ⟨hst t ht z hkz, fun e hb => ?_, fun e d hs => ?_, fun e r d hs => ?_, fun r hs => ?_,
      fun r => ?_, by rw [e_prio, kp]; exact hx.prio, by rw [e_fault, kf]; exact hx.fault0,
      by rw [e_fault, kf]; exact hx.faultT, by rw [e_bound, kb]; exact hx.bound, ?_⟩⟩
    · rcases ks with h | ⟨-, h⟩
      · rw [e_blk]; exact hx.blk e (h ▸ hb)
      · rw [h] at hb; cases hb
    · rcases ks with h | ⟨-, h⟩
      · rw [e_badge, e_flags]; exact hx.send e d (h ▸ hs)
      · rw [h] at hs; cases hs
    · rcases ks with h | ⟨-, h⟩
      · rw [e_reply]; exact hx.recv e r d (h ▸ hs)
      · rw [h] at hs; cases hs
    · rcases ks with h | ⟨-, h⟩
      · rw [e_reply]; exact hx.reply r (h ▸ hs)
      · rw [h] at hs; cases hs
    · rw [w _ (a_reg hta r) (by rw [regA_val hta (regIdxA_lt r)]; have := regIdxA_lt r; omega), ka]; exact hx.regs r
    · rw [kf]
      exact hx.faultR.congr e_fault (w _ (a_fw0 hta) (by rw [val_fw0 hta]; omega))
        (w _ (a_fw1 hta) (by rw [val_fw1 hta]; omega)) (w _ (a_lf hta) (by rw [val_lf hta]; omega))
        (w _ (a_lf0 hta) (by rw [val_lf0 hta]; omega)) (w _ (a_lf1 hta) (by rw [val_lf1 hta]; omega))
        (w _ (a_fw2 hta) (by rw [val_fw2 hta]; omega))
  · have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk', rfl⟩
    rw [keep _ (a_buf hP.e hb hk').1 (a_buf hP.e hb hk').2 fun q hq => ?_, hk.um]
    · exact hR.buf bp hb k hk'
    · exact offTcbN hP.e (hQ q hq).1 (hP.e.bt _ hw q (hQ q hq).1)

end Fl4ProofsA64.P3.Endp
