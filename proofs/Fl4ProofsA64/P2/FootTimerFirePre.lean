/-
# P2 (AArch64 local timer): the x86_64 P1 helpers the timer-interrupt fire-case modules use

The generated AArch64 copies of `P2/FootTimerFire*.lean` (`port_p2_a64.py`) name two lemmas of x86_64's
`P1/TimerRBSig.lean` and one definition of x86_64's `P1/FastTailNvm.lean` that no AArch64 module has:

* `notification.set_active.tm`: x86_64's statement and proof (`set_active`'s body is the same on AArch64);
* `notification.send_signal.tagree`: x86_64's statement plus **[J] `hRV`** (`RunVcpuInv`, `P1/RunVcpu.lean`,
  at the signal's state): AArch64's SC donation (`migrate_tcb`) needs the woken thread's `RUN_VCPU` to be 0, as
  in A64 P1's `send_signal.tinv` / `tinvF`. The proof is A64 P1's `send_signal.tinv` with the timer frame
  `TmFr` carried (x86_64's `send_signal.tm`): the `RunningVM` report branch is dead on AArch64
  (`vcpu.signal_completes.never`), and `kick_guest` is `remote_tcb_stall`, which writes at most two words of the
  current core's `IPI_PENDING` pair (`ipiW_tm`, `notification.kick_guest.tm`), no timer word;
* `FireFreeCd`: x86_64's `FreeCd` (the current core's free words: `Ω` and the low node words), renamed so that it
  does not clash with the copy A64-LR generates (`Fl4ProofsA64.P1.FreeCd`, `P1/FastTailNvm.lean`), with x86_64's
  `TailPld.tcb_nfree` / `TailPld.cur_nfree` over it as `TailPld.tcb_nfreeF` / `TailPld.cur_nfreeF`.

Not ported (no fire-case module uses them, or their x86_64 statements are false on AArch64): `TmFr.reg`,
`BlkOK.ntOut`, `set_reg.tm`, `set_mr.tm`, `vcpu.report.tm`, `remote_tcb_stall.tm` (AArch64's writes the
`IPI_PENDING` pair), `unblock_check.tm`, `signal_vm.tm`, `TInv.fireInv`, `timer.fire_loop.rb'`, `timer.fire.rb'`.

Named premise: [J] `hRV` (`RunVcpuInv` at the signal's state) of `send_signal.tm` / `send_signal.tagree`.
-/
import Fl4ProofsA64.P1.TimerRBRmv
import Fl4ProofsA64.P1.QueueFire
import Fl4ProofsA64.P1.RunVcpuKeep
import Fl4ProofsA64.P1.IbKeepHolds
import Fl4ProofsA64.P1.TailPld
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

/-- The current core's free words of `X` (`Ω` and the low node words), x86_64's `FreeCd`
(`P1/FastTailNvm.lean`). -/
def FireFreeCd (X : S) (Ω : Set U64) (b : U64) : Prop :=
  b ∈ Ω ∨ ∃ o : U64, LowFree o.val ∧ b = L.nodeAt X (L.cpu X) o

/-- A TCB word of `d` is neither an `Ω` word nor a node word (x86_64 `P1/FastTailNvm.lean`'s `TailPld.tcb_nfree`,
over `FireFreeCd`). -/
theorem TailPld.tcb_nfreeF {X : S} {d K : U64} (P : TailPld (L := L) T Cs Ω X d) (hK : K.val < 4096) :
    ¬ FireFreeCd (L := L) X Ω (core.num.U64.wrapping_add d K) := by
  rintro (hm | ⟨o, ho, e⟩)
  · exact out_ne_field (P.hΩ _ hm) P.hd (P.hT d P.hd) hK rfl
  · simp only [LowFree] at ho
    exact node_ne_field P.hN (by omega) P.hd (P.hT d P.hd) hK e.symm

/-- The `CUR_THREAD` word is not free (x86_64 `P1/FastTailNvm.lean`'s `TailPld.cur_nfree`, over `FireFreeCd`). -/
theorem TailPld.cur_nfreeF {X : S} {d : U64} (P : TailPld (L := L) T Cs Ω X d) :
    ¬ FireFreeCd (L := L) X Ω (L.nodeAt X (L.cpu X) layout.node.CUR_THREAD) := by
  rintro (hm | ⟨o, ho, e⟩)
  · exact out_ne_node (P.hΩ _ hm) P.hcC P.hN (by rw [curth_val]; omega) rfl
  · simp only [LowFree] at ho
    have := congrArg UScalar.val e
    rw [nodeAt_val P.hN (by rw [curth_val]; omega), nodeAt_val P.hN (by omega), curth_val] at this
    omega

/-- `set_active` with its timer frame (x86_64 `P1/TimerRBSig.lean`). -/
theorem notification.set_active.tm (s : S) (n badge : U64) (h : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hn : n ∈ Nt) (hH : H n = some .ntfn) (hst : L.epState s n ≠ 1#u64) :
    notification.set_active st s n badge ⦃ s' => TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ TmFr st T Cs Nt s s' ⦄ := by
  have hI := h
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  unfold notification.set_active
  refine WP.spec_bind (obj.Ntfn.set_state.val s n _) fun s1 e1 => ?_
  subst e1
  obtain ⟨h1, hB1, hX1, hS1, hSg1, -, -, -, -, -, tm1⟩ :=
    ntfn_state_all (w := obj.NTFN_ACTIVE) h0 hB hX hS hSg hH hst (Or.inr ntfn_active_and)
  refine WP.spec_mono (obj.Ntfn.set_badge.wr _ n badge) fun s2 e2 => ?_
  subst e2
  obtain ⟨b2, tm2⟩ := ntfn_badge_all (v := badge) (⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩ : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac _) hn
  exact ⟨hI.of_tmfr b2 (tm1.trans tm2), tm1.trans tm2⟩

/-- a64: a write of one word of the current core's `IPI_PENDING` pair (`IpiW`) keeps `BlkOK` and the timer
words. -/
theorem ipiW_tm {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (w : IpiW st s s') :
    BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ TmFr st T Cs Nt s s' := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  rcases w with rfl | ⟨o, v, ho, rfl⟩
  · exact ⟨⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩, TmFr.refl (L := L) _⟩
  · obtain ⟨a1, b1, c1, d1, e1, -⟩ := ipi_all (v := v) ho h0 hB hX hS hSg
    refine ⟨⟨⟨Q, R, a1⟩, b1, c1, d1, e1⟩, TmFr.wr h0.tcbs h0.nodes hX.1
      (nodeAt_aligned (h0.nodes _ h0.cur) (by omega) (by omega)) ?_⟩
    exact notTmW_node h0.tcbs h0.nodes (fun n hn => h0.omega _ (hSg.sub _ (hX.1.ntB n hn).2)) h0.cur (by omega)
      ⟨by omega, by omega, by omega⟩

/-- a64: `kick_guest` (AArch64: `remote_tcb_stall`, at most two words of the current core's `IPI_PENDING` pair)
keeps `TInv` and the timer words. x86_64's `kick_guest` writes nothing. -/
theorem notification.kick_guest.tm {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (t : obj.Tcb) (h : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    notification.kick_guest st ar s a t ⦃ s' _ => TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ TmFr st T Cs Nt s s' ⦄ := by
  unfold notification.kick_guest
  refine WP.spec_mono (smp.remote_tcb_stall.ipi hA s a t) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨s1, w1, w2⟩ := hr
  obtain ⟨b1, tm1⟩ := ipiW_tm h w1
  obtain ⟨b2, tm2⟩ := ipiW_tm b1 w2
  exact ⟨b2, tm1.trans tm2⟩

/-- **`send_signal` leaves the timer words alone** (`TmFr`), with `TInv` kept (x86_64 `P1/TimerRBSig.lean`'s
`send_signal.tm`; a64: [J] `hRV`, the woken thread runs no VCPU, for the SC donation). -/
theorem notification.send_signal.tm {U : Set U64} {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n badge : U64) (h : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hn : n ∈ Nt)
    (hH : H n = some .ntfn) (hU : ∀ b ∈ U, UsrW st T Cs H Sg Scs Z s b)
    (hbuf : ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hRV : RunVcpuInv st T s) :
    notification.send_signal st ar s a n badge ⦃ s' _ => TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      TmFr st T Cs Nt s s' ⦄ := by
  have hI := h
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have hNb := hX.2.2.ntb
  have hT := h0.tcbs
  unfold notification.send_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  refine sig_if _ _ _ _ (fun hidl => ?_) (fun hnidl => ?_)
  · -- an idle notification
    have hst0 : L.epState s n ≠ 1#u64 := by rw [← hv, hidl]; unfold obj.NTFN_IDLE; decide
    have sa := notification.set_active.tm s n badge hI hn hH hst0
    step with obj.Ntfn.bound_tcb.val as ⟨i, ei⟩
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    -- the notification made active, then a `TS_RUNNING_VM` thread kicked (a64: IPI words only)
    have OLD : (do
        let s1 ← notification.set_active st s n badge
        if b = true then ok (s1, a)
        else do
          let i2 ← obj.Tcb.state st i s1
          if i2 = sched.TS_RUNNING_VM then notification.kick_guest st ar s1 a i else ok (s1, a))
        ⦃ s' _ => TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ TmFr st T Cs Nt s s' ⦄ := by
      refine WP.spec_bind sa fun s1 h1 => ?_
      refine sig_if _ _ _ _ (fun _ => (WP.spec_ok _).2 h1) (fun _ => ?_)
      step with obj.Tcb.state.spec
      refine sig_if _ _ _ _ (fun _ => ?_) (fun _ => (WP.spec_ok _).2 h1)
      refine WP.spec_mono (notification.kick_guest.tm hA s1 a i h1.1) fun r hr => ?_
      obtain ⟨s', a'⟩ := r
      simp only [WP.uncurry'_pair] at hr ⊢
      exact ⟨hr.1, h1.2.trans hr.2⟩
    by_cases hb : b = true
    · rw [if_pos hb, if_pos hb]
      refine WP.spec_bind sa fun s1 h1 => ?_
      rw [if_pos hb]
      exact (WP.spec_ok _).2 h1
    rw [if_neg hb]
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    have hiT : i ∈ T := by
      rcases hNb n hn with e | e
      · rw [← ei] at e; exact absurd e hi0
      · rw [← ei] at e; exact e
    have hta := hT i hiT
    step with obj.Tcb.state.spec as ⟨i1, ei1⟩
    refine sig_if _ _ _ _ (fun hrecv => ?_) (fun hnrecv => ?_)
    · have hst : L.mem s (stA i) = sched.TS_BLOCKED_ON_RECV := by rw [← ei1, hrecv]
      have hbl : Blocked (L.mem s (stA i)) := by rw [hst]; exact Or.inr (Or.inl rfl)
      obtain ⟨dq, dr, da⟩ := blocked_out h0 hiT (not_runnable_of_blocked hbl)
      refine WP.spec_bind (ipc.cancel_ipc.all s a i Q R h0 hiT hB hX hSg.sub) ?_
      rintro ⟨s1, a1⟩ ⟨h1, hB1, hX1, nb1, nr1, -, k1, -⟩
      try simp only [WP.uncurry'_pair]
      have hS1 := hS.keepT hX k1
      have hSg1 : SgOK st Ω Sg s1 := ⟨hSg.sub, fun b hb => by rw [k1.ksb]; exact hSg.ks b hb,
        fun o h1' h2' => by rw [k1.ksb]; exact hSg.ksΩ o h1' h2'⟩
      have dq1 : (L.mem s1 (inqA i) &&& sched.Q_QUEUED) = 0#u64 := by rw [k1.inqf hiT]; exact dq
      have dr1 : (L.mem s1 (inqA i) &&& sched.Q_RELEASE) = 0#u64 := by rw [k1.inqf hiT]; exact dr
      have da1 : L.actionW s1 ≠ i := by
        rcases k1.act with e | e
        · rw [e]; exact da
        · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hiT)
      refine WP.spec_bind (sts_all s1 i _ Q R h1 hB1 hX1 hS1 hSg1 hiT not_blocked_running running_ne
        (Or.inr nb1) (hX1.noref hta nr1 (fun e => nb1 (by rw [e]; exact Or.inr (Or.inl rfl))))
        ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩) ?_
      rintro s2 ⟨h2, hB2, hX2, hS2, hSg2, st2, k2⟩
      have h2' : SchedQueuesInv st T Cs Ω H s2 Q R := h2.congrX empty_congr
      have dq2 : (L.mem s2 (inqA i) &&& sched.Q_QUEUED) = 0#u64 := by rw [k2.inqf hiT]; exact dq1
      have dr2 : (L.mem s2 (inqA i) &&& sched.Q_RELEASE) = 0#u64 := by rw [k2.inqf hiT]; exact dr1
      have da2 : L.actionW s2 ≠ i := by
        rcases k2.act with e | e
        · rw [e]; exact da1
        · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hiT)
      have rv2 : L.mem s2 (runVcpuA i) = 0#u64 :=
        ((k2.fld i hiT 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)).trans
          (k1.fld i hiT 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩))).trans
          (hRV.blocked hiT hbl)
      refine WP.spec_mono (signal_tail hA s2 a1 i n badge Q R h2' hB2 hX2 hS2 hSg2 hiT hn dq2 dr2 da2
        (fun e => hB.idleNB (by rw [← k1.idleW, ← k2.idleW, e]; exact Or.inl hbl))
        (by rw [st2]; rintro (hb | hb); exact not_blocked_running hb; exact running_ne.1 hb) rv2) ?_
      rintro ⟨s', a'⟩ ⟨hb', tm'⟩
      have tm := (TmFr.of_keepT k1).trans ((TmFr.of_keepT k2).trans tm')
      exact ⟨hI.of_tmfr hb' tm, tm⟩
    · -- not receiving: the `RunningVM` completion (dead on AArch64), else active (and kicked)
      rw [if_neg hb]
      refine sig_if _ _ _ _ (fun hvm => ?_) (fun _ => OLD)
      refine WP.spec_bind (vcpu.signal_completes.never_spec s i) fun b1 hb1 => ?_
      refine sig_if _ _ _ _ (fun hb1t => by simp [hb1] at hb1t) (fun _ => OLD)
  · split
    · -- a waiting notification
      rename_i hwait
      have hst1 : L.epState s n = 1#u64 := by rw [← hv, hwait]; unfold obj.NTFN_WAITING; rfl
      obtain ⟨hdT, hbe, hds⟩ := ntfn_head h0 hH hst1
      step with notification.get_queue.spec as ⟨q, eq⟩
      subst eq
      set hd := (L.epQ s n).head with hhd
      have hta := hT hd hdT
      have hbl : Blocked (L.mem s (stA hd)) := by rw [hds]; exact Or.inr (Or.inr rfl)
      obtain ⟨dq, dr, da⟩ := blocked_out h0 hdT (not_runnable_of_blocked hbl)
      have hdq := notification.ntfn_dequeue.inv s hd Q R h0 hdT (by simp) hbl
      rw [hbe] at hdq
      refine WP.spec_bind hdq ?_
      rintro s1 ⟨h1, f1, o1, n1, k1, c1, nc1⟩
      have tm1 : TmFr st T Cs Nt s s1 := TmFr.mk0 ⟨k1, fun y hy K a b c => f1 y hy K (by omega) c (by omega) (by omega),
        fun c hc o ho => nc1 c hc o (by omega) (by omega), fun n' hn' => o1 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩
      obtain ⟨hB1, hX1, hS1, hSg1, ea1, ec1, ei1⟩ := frame_bx h0 hB hX hS hSg f1 o1 n1 k1 tm1
      have st1 : L.mem s1 (stA hd) = sched.TS_BLOCKED_ON_NTFN := by
        rw [stA_eq, f1 hd hdT _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hds
      have iq1 : L.mem s1 (inqA hd) = L.mem s (inqA hd) := by
        rw [inqA_eq]; exact f1 hd hdT _ (by simp) (by simp) (by simp) (by simp)
      obtain ⟨-, -, r3, -, r6⟩ := ts_vals
      refine WP.spec_bind (sts_all s1 hd _ Q R h1 hB1 hX1 hS1 hSg1 hdT not_blocked_running running_ne
        (Or.inl (Or.inr rfl)) (hX1.noref hta (by rw [st1]; exact blocked_ne_reply (Or.inr (Or.inr rfl)))
          (by rw [st1, r3, r6]; decide))
        ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩) ?_
      rintro s2 ⟨h2, hB2, hX2, hS2, hSg2, st2, k2⟩
      have h2' : SchedQueuesInv st T Cs Ω H s2 Q R := h2.congrX empty_congr'
      have dq2 : (L.mem s2 (inqA hd) &&& sched.Q_QUEUED) = 0#u64 := by rw [k2.inqf hdT, iq1]; exact dq
      have dr2 : (L.mem s2 (inqA hd) &&& sched.Q_RELEASE) = 0#u64 := by rw [k2.inqf hdT, iq1]; exact dr
      have da2 : L.actionW s2 ≠ hd := by
        rcases k2.act with e | e
        · rw [e, ea1]; exact da
        · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hdT)
      have rv2 : L.mem s2 (runVcpuA hd) = 0#u64 :=
        ((k2.fld hd hdT 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)).trans
          (f1 hd hdT 3672#u64 (by simp) (by simp) (by simp) (by simp))).trans (hRV.blocked hdT hbl)
      refine WP.spec_mono (signal_tail hA s2 a hd n badge Q R h2' hB2 hX2 hS2 hSg2 hdT hn dq2 dr2 da2
        (fun e => hB.idleNB (by rw [← ei1, ← k2.idleW, e]; exact Or.inl hbl))
        (by rw [st2]; rintro (hb | hb); exact not_blocked_running hb; exact running_ne.1 hb) rv2) ?_
      rintro ⟨s', a'⟩ ⟨hb', tm'⟩
      have tm := tm1.trans ((TmFr.of_keepT k2).trans tm')
      exact ⟨hI.of_tmfr hb' tm, tm⟩
    · -- an active notification
      step with obj.Ntfn.badge.val as ⟨i, ei⟩
      simp only [lift, Aeneas.Std.bind_ok]
      refine WP.spec_bind (obj.Ntfn.set_badge.wr s n _) fun s1 e1 => ?_
      subst e1
      obtain ⟨b1, tm1⟩ := ntfn_badge_all (v := i ||| badge)
        (⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) hn
      exact (WP.spec_ok _).2 ⟨hI.of_tmfr b1 tm1, tm1⟩

/-- **`SigTimerFrame` from `TInv`** (x86_64 `P1/TimerRBSig.lean`): on a `TInv` state, signalling a notification of
`Nt` keeps `TInv`, the timer words (`TAgree`) and the key-space base. a64: [J] `hRV` (the woken thread runs no
VCPU). -/
theorem notification.send_signal.tagree {U : Set U64} {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (s : S) (a : A) (n badge : U64) (h : TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hn : n ∈ Nt)
    (hH : H n = some .ntfn) (hU : ∀ b ∈ U, UsrW st T Cs H Sg Scs Z s b)
    (hbuf : ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hRV : RunVcpuInv st T s) :
    notification.send_signal st ar s a n badge ⦃ s' _ => TInv st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧
      TAgree st T Cs s s' ∧ L.ksb s' = L.ksb s ⦄ :=
  WP.spec_mono (notification.send_signal.tm hA s a n badge h hn hH hU hbuf hRV) fun r hr => by
    obtain ⟨s', a'⟩ := r
    exact ⟨hr.1, TAgree.of_tmfr hr.2, hr.2.1⟩

end

end Fl4ProofsA64.P1
