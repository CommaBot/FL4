/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **the endpoint relation across a Notification send waking a waiter**.
`EpStateRel.frameW` is the sibling of `EpStateRel.frameN` (`P3/DelNtfnEpA`) for a step that wakes one waiter `d` of the
notification `n`: FL4 writes the notification's words, the state word and `Ep` links of the queued threads `Q ∋ d`
(`SigWrA`) and `d`'s badge register; the spec keeps what `WakeKeepA` says (every TCB's fault, bound notification,
priority, IPC frame and buffer fields; the arch of every TCB but `d`; `d` changes only its badge register and goes
`running`), and the state words and `d`'s badge register are read off `NtfnStateRel`. No waiter is on an endpoint
queue, so no endpoint reads a written word.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelNtfnEpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif
open Fl4SpecA64

/-- What a wake of `d` keeps (module docstring). -/
structure WakeKeepA (σ σ' : State Unit) (d : ObjRef) : Prop where
  ep : ∀ p x, σ.kheap p = some (.endpoint x) → σ'.kheap p = some (.endpoint x)
  reply : ∀ p x, σ.kheap p = some (.reply x) → σ'.kheap p = some (.reply x)
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbFault = x.tcbFault ∧
    y.tcbBoundNotification = x.tcbBoundNotification ∧ y.tcbPriority = x.tcbPriority ∧
    y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer ∧
    (p ≠ d → y.tcbArch = x.tcbArch ∧ y.tcbState = x.tcbState) ∧
    (p = d → (∀ r, r ≠ badge_register → y.tcbArch.tcbContext.userRegs r = x.tcbArch.tcbContext.userRegs r) ∧
      y.tcbState = .running)
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

private theorem otherTcbW {T E R : Set U64} {Bf : Set (U64 × Word)} (hP : EPlaced T E R Bf) {y q a : U64}
    (hy : y ∈ T) (hq : q ∈ T) (hne : y ≠ q) (h1 : y.val ≤ a.val) (h2 : a.val < y.val + 4096) :
    a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q := by
  have hqa := hP.tcb q hq
  have := tcb_disj hP hy hq hne.symm
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := val_st hqa; rw [← e] at this; omega
  · have := val_next hqa; rw [← e] at this; omega
  · have := val_prev hqa; rw [← e] at this; omega

private theorem offTcbW {T E R : Set U64} {Bf : Set (U64 × Word)} (hP : EPlaced T E R Bf) {q a : U64}
    (hq : q ∈ T) (h : a.val < q.val ∨ q.val + 4096 ≤ a.val) :
    a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q := by
  have hqa := hP.tcb q hq
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := val_st hqa; rw [← e] at this; omega
  · have := val_next hqa; rw [← e] at this; omega
  · have := val_prev hqa; rw [← e] at this; omega

set_option maxHeartbeats 1000000 in
/-- **`EpStateRel` across a wake of `d`** whose queue set `Q` holds no endpoint-queued thread. -/
theorem EpStateRel.frameWG {N T E R : Set U64} {Bf : Set (U64 × Word)} {m m' : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) (hP : IPlacedA N T E R Bf) {n d : U64}
    (hn : n ∈ N) {Q : Set U64} (hQ : ∀ q ∈ Q, q ∈ T) (hdQ : d ∈ Q)
    (hnq : ∀ e ∈ E, ∀ x, σ.kheap (specPtr e) = some (.endpoint x) → ∀ y ∈ T, specPtr y ∈ x.epQueue → y ∉ Q)
    (hm : ∀ a, Aligned a → EFoot T E R Bf a → ¬ SigWrA Q n a → a ≠ badgeRegA d → m' a = m a)
    (hst : ∀ t ∈ T, ∀ z, σ'.kheap (specPtr t) = some (.tcb z) → (m' (stA t)).val = tsCode z.tcbState)
    (hbd : ∀ z, σ'.kheap (specPtr d) = some (.tcb z) →
      (m' (badgeRegA d)).bv = z.tcbArch.tcbContext.userRegs badge_register)
    (hk : WakeKeepA σ σ' (specPtr d)) : EpStateRel T E R Bf m' σ' := by
  have hdT := hQ d hdQ
  have hda := hP.e.tcb d hdT
  have h0 : (regIdxA badge_register).val = 0 := rfl
  have bv : (badgeRegA d).val = d.val + 256 := by
    rw [badgeRegA_eq_regA, regA_val hda (regIdxA_lt _), h0]
  have keep : ∀ a, Aligned a → EFoot T E R Bf a →
      (∀ q ∈ Q, a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q) → a ≠ badgeRegA d → m' a = m a := by
    intro a ha hf h hb
    refine hm a ha hf ?_ hb
    rintro (⟨h1, h2⟩ | ⟨q, hq, e | e | e⟩)
    · exact nw_not_efoot hP hn h1 h2 hf
    · exact (h q hq).1 e
    · exact (h q hq).2.1 e
    · exact (h q hq).2.2 e
  have nbd : ∀ (t : U64) (a : U64), (t = d → a.val ≠ d.val + 256) → (t = d → a ≠ badgeRegA d) :=
    fun t a h e hh => h e (by rw [hh, bv])
  have hTF : ∀ y ∈ T, ∀ a, Aligned a → TF y a → a ≠ stA y → (y = d → a ≠ badgeRegA d) → m' a = m a := by
    intro y hy a ha hf hne hbd'
    refine keep a ha (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hf⟩))) (fun q hq => ?_) ?_
    · by_cases e : y = q
      · subst e
        have hya := hP.e.tcb y hy
        exact ⟨hne, fun e => TL.not_tf (e ▸ (a_next hya).2) hf, fun e => TL.not_tf (e ▸ (a_prev hya).2) hf⟩
      · exact otherTcbW hP.e hy (hQ q hq) e hf.1 (by have := TF.range hf; omega)
    · by_cases e : y = d
      · exact hbd' e
      · intro hab
        have := tcb_disj hP.e hdT hy e
        have := TF.range hf
        rw [hab, bv] at *
        omega
  refine ⟨fun e he => ?_, fun r hr => ?_, fun t ht => ?_, fun bp hb k hk' => ?_⟩
  · obtain ⟨x, hkx, hx⟩ := hR.ep e he
    have hew : ∀ a : U64, (a.val = e.val ∨ a.val = e.val + 8) →
        (∀ q ∈ Q, a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q) ∧ a ≠ badgeRegA d := by
      intro a ha
      refine ⟨fun q hq => ?_, fun h => ?_⟩
      · have := hP.e.et e he q (hQ q hq)
        exact offTcbW hP.e (hQ q hq) (by omega)
      · have := hP.e.et e he d hdT
        rw [h, bv] at ha
        omega
    refine ⟨x, hk.ep _ _ hkx, hx.frame
      (keep _ (a_head hP.e he).1 (a_head hP.e he).2 (hew _ (Or.inl (val_head e))).1 (hew _ (Or.inl (val_head e))).2)
      (keep _ (a_ts hP.e he).1 (a_ts hP.e he).2 (hew _ (Or.inr (val_ts hP.e he))).1
        (hew _ (Or.inr (val_ts hP.e he))).2) fun y hy hq => ?_⟩
    have hya := hP.e.tcb y hy
    have hb : m (tBlockA y) = e := (hx.blocked hq).2
    have hyQ : y ∉ Q := hnq e he x hkx y hy hq
    have hyd : y ≠ d := fun h => hyQ (h ▸ hdQ)
    have hw : ∀ a : U64, y.val ≤ a.val → a.val < y.val + 4096 →
        (∀ q ∈ Q, a ≠ stA q ∧ a ≠ nextA .Ep q ∧ a ≠ prevA .Ep q) ∧ a ≠ badgeRegA d := fun a h1 h2 =>
      ⟨fun q hq => otherTcbW hP.e hy (hQ q hq) (fun e => hyQ (e ▸ hq)) h1 h2, fun h => by
        have := tcb_disj hP.e hdT hy hyd
        rw [h, bv] at h1 h2
        omega⟩
    have hl : ∀ a, Aligned a → TL y a → m' a = m a := fun a ha hl => by
      have hh := hw a (by unfold TL at hl; omega) (by unfold TL at hl; omega)
      exact keep a ha (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inr hl⟩))) hh.1 hh.2
    have hf : ∀ a, Aligned a → TF y a → m' a = m a := fun a ha hf => by
      have hh := hw a hf.1 (by have := TF.range hf; omega)
      exact keep a ha (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hf⟩))) hh.1 hh.2
    exact ⟨hf _ (a_st hya).1 (a_st hya).2, hf _ (a_blk hya).1 (a_blk hya).2,
      hl _ (a_prev hya).1 (a_prev hya).2, hl _ (a_next hya).1 (a_next hya).2⟩
  · obtain ⟨x, hkx, hx⟩ := hR.reply r hr
    refine ⟨x, hk.reply _ _ hkx, ?_⟩
    have e1 : m' (rTcbA r) = m (rTcbA r) := keep _ (a_rtcb hP.e hr).1 (a_rtcb hP.e hr).2 (fun q hq => by
        have := hP.e.rt r hr q (hQ q hq)
        exact offTcbW hP.e (hQ q hq) (by rw [rTcbA_val]; omega)) (fun h => by
        have := hP.e.rt r hr d hdT
        have h2 := congrArg (fun w : U64 => w.val) h
        rw [rTcbA_val, bv] at h2
        omega)
    rw [hx, e1]
  · obtain ⟨x, hkx, hx⟩ := hR.tcb t ht
    obtain ⟨z, hkz, kf, kb, kp, ki, kbuf, kne, keq⟩ := hk.tcb _ _ hkx
    have hta := hP.e.tcb t ht
    have w : ∀ a, Aligned a ∧ TF t a → a.val ≠ t.val + 3328 → (t = d → a ≠ badgeRegA d) → m' a = m a :=
      fun a h hne hb => hTF t ht a h.1 h.2 (fun e => hne (by rw [e]; exact val_st hta)) hb
    have nb : ∀ a : U64, a.val ≠ t.val + 256 → (t = d → a ≠ badgeRegA d) :=
      fun a h e hh => h (by rw [hh, bv, e])
    have wf : ∀ a, Aligned a ∧ TF t a → a.val ≠ t.val + 256 → a.val ≠ t.val + 3328 → m' a = m a :=
      fun a h h1 h2 => w a h h2 (nb a h1)
    have hs : z.tcbState = x.tcbState ∨ (specPtr t = specPtr d ∧ z.tcbState = .running) := by
      by_cases e : specPtr t = specPtr d
      · exact Or.inr ⟨e, (keq e).2⟩
      · exact Or.inl (kne e).2
    have e_blk : m' (tBlockA t) = m (tBlockA t) :=
      wf _ (a_blk hta) (by rw [val_blk hta]; omega) (by rw [val_blk hta]; omega)
    have e_badge : m' (tBadgeA t) = m (tBadgeA t) :=
      wf _ (a_badge hta) (by rw [val_badge hta]; omega) (by rw [val_badge hta]; omega)
    have e_flags : m' (tFlagsA t) = m (tFlagsA t) :=
      wf _ (a_flags hta) (by rw [val_flags hta]; omega) (by rw [val_flags hta]; omega)
    have e_reply : m' (tReplyA t) = m (tReplyA t) :=
      wf _ (a_reply hta) (by rw [val_reply hta]; omega) (by rw [val_reply hta]; omega)
    have e_bound : m' (tBoundA t) = m (tBoundA t) :=
      wf _ (a_bound hta) (by rw [val_bound hta]; omega) (by rw [val_bound hta]; omega)
    have e_fault : m' (tFaultA t) = m (tFaultA t) :=
      wf _ (a_fault hta) (by rw [val_fault hta]; omega) (by rw [val_fault hta]; omega)
    have e_prio : m' (prioA t) = m (prioA t) :=
      wf _ (a_prio hta) (by rw [val_prio hta]; omega) (by rw [val_prio hta]; omega)
    refine ⟨z, hkz, ⟨hst t ht z hkz, fun e hb => ?_, fun e d' hs' => ?_, fun e r d' hs' => ?_, fun r hs' => ?_,
      fun r => ?_, by rw [e_prio, kp]; exact hx.prio, by rw [e_fault, kf]; exact hx.fault0,
      by rw [e_fault, kf]; exact hx.faultT, by rw [e_bound, kb]; exact hx.bound, ?_⟩⟩
    · rcases hs with h | ⟨-, h⟩
      · rw [e_blk]; exact hx.blk e (by rw [← h]; exact hb)
      · rw [h] at hb; simp [epBlocked] at hb
    · rcases hs with h | ⟨-, h⟩
      · rw [e_badge, e_flags]; exact hx.send e d' (h ▸ hs')
      · rw [h] at hs'; cases hs'
    · rcases hs with h | ⟨-, h⟩
      · rw [e_reply]; exact hx.recv e r d' (h ▸ hs')
      · rw [h] at hs'; cases hs'
    · rcases hs with h | ⟨-, h⟩
      · rw [e_reply]; exact hx.reply r (h ▸ hs')
      · rw [h] at hs'; cases hs'
    · by_cases e : t = d
      · by_cases hr : r = badge_register
        · subst hr
          have : regA t (regIdxA badge_register) = badgeRegA d := by rw [e, badgeRegA_eq_regA]
          rw [this]
          exact hbd z (by rw [← e]; exact hkz)
        · have hi : (regIdxA r).val ≠ 0 := fun h => hr (regIdxA_inj (h.trans h0.symm))
          have hv := regA_val hta (regIdxA_lt r)
          have hl := regIdxA_lt r
          rw [w _ (a_reg hta r) (by omega) (nb _ (by omega)), (keq (by rw [e])).1 r hr]
          exact hx.regs r
      · have hv := regA_val hta (regIdxA_lt r)
        have hl := regIdxA_lt r
        rw [w _ (a_reg hta r) (by omega) (fun h => absurd h e), (kne (fun h => e (specPtr_inj h))).1]
        exact hx.regs r
    · rw [kf]
      exact hx.faultR.congr e_fault
        (wf _ (a_fw0 hta) (by rw [val_fw0 hta]; omega) (by rw [val_fw0 hta]; omega))
        (wf _ (a_fw1 hta) (by rw [val_fw1 hta]; omega) (by rw [val_fw1 hta]; omega))
        (wf _ (a_lf hta) (by rw [val_lf hta]; omega) (by rw [val_lf hta]; omega))
        (wf _ (a_lf0 hta) (by rw [val_lf0 hta]; omega) (by rw [val_lf0 hta]; omega))
        (wf _ (a_lf1 hta) (by rw [val_lf1 hta]; omega) (by rw [val_lf1 hta]; omega))
        (wf _ (a_fw2 hta) (by rw [val_fw2 hta]; omega) (by rw [val_fw2 hta]; omega))
  · have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk', rfl⟩
    rw [keep _ (a_buf hP.e hb hk').1 (a_buf hP.e hb hk').2
      (fun q hq => offTcbW hP.e (hQ q hq) (hP.e.bt _ hw q (hQ q hq))) (fun h => by
        have := hP.e.bt _ hw d hdT
        rw [h, bv] at this
        omega), hk.um]
    exact hR.buf bp hb k hk'

set_option maxHeartbeats 1000000 in
/-- **`EpStateRel` across the wake of `d` by a notification** (module docstring). -/
theorem EpStateRel.frameW {N T E R : Set U64} {Bf : Set (U64 × Word)} {m m' : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) (hP : IPlacedA N T E R Bf) {n d : U64}
    (hn : n ∈ N) {Q : Set U64} (hQ : ∀ q ∈ Q, q ∈ T ∧ m (tBlockA q) = n) (hdQ : d ∈ Q)
    (hm : ∀ a, Aligned a → EFoot T E R Bf a → ¬ SigWrA Q n a → a ≠ badgeRegA d → m' a = m a)
    (hst : ∀ t ∈ T, ∀ z, σ'.kheap (specPtr t) = some (.tcb z) → (m' (stA t)).val = tsCode z.tcbState)
    (hbd : ∀ z, σ'.kheap (specPtr d) = some (.tcb z) →
      (m' (badgeRegA d)).bv = z.tcbArch.tcbContext.userRegs badge_register)
    (hk : WakeKeepA σ σ' (specPtr d)) : EpStateRel T E R Bf m' σ' := by
  refine EpStateRel.frameWG hR hP hn (fun q hq => (hQ q hq).1) hdQ (fun e he x hkx y hy hq h => ?_) hm hst hbd hk
  obtain ⟨x', hkx', hx⟩ := hR.ep e he
  rw [hkx] at hkx'
  cases hkx'
  have hb : m (tBlockA y) = e := (hx.blocked hq).2
  have e1 : e = n := hb.symm.trans (hQ y h).2
  have := hP.ne n hn e he
  rw [e1] at this
  omega

end Fl4ProofsA64.P3.Endp
