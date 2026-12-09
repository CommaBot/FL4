/-
P1 (aarch64, A64-P1 entry composition, Wave-11 slot 2, Stage (ii-c)): **the send / fault walks with `VKeep` and `IrqN`** (prefix `rpwvd_`).

* **`send_ipc.recvV`**, **`send_block.sysV`**, **`send_ipc.blockV`**: MdbSendQ's `recvS`, `send_block.sysS`, `send_ipc.blockS` with `VKeep` and `IrqN` out
  (the transfer by S1aEntryRpWVA's `do_ipc_transfer.xjV`, the dequeue / tail `DMD` steps by `VKeep.dmdS` / `IrqN.ofK`).
* **`handle_fault.rpwv`**, **`handle_timeout.rpwv`**: S1aCFault's / S1aCReplyTo's walks over them, post `RpPI` (`RpPost`, `VKeep`, `IrqN`: two transfers
  in a row cannot be one `XferSlots`), and their `.chainD`.

Named premises: none new. New file only.
-/
import Fl4ProofsA64.P1.S1aEntryRpWVC
import Fl4ProofsA64.P1.S1aCFault
import Fl4ProofsA64.P1.S1aCReplyTo

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop} {S0 : S} {Xq : Set U64}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 4000000 in
/-- **`send_ipc` on a receiving endpoint with the carry, the slot fact, `VKeep` and `IrqN`** (`recvS` over `do_ipc_transfer.xjV`). -/
theorem endpoint.send_ipc.recvV (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst : L.epState s e = 2#u64) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hRV : RunVcpuInv st H.tcbs s)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hks : HeapKsOff H (L.ksb s)) (hirq : IrqN st (L.ksb s) s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧ XC st OS Vc s s' ∧
        XV st H OS Vc s s' ∧ XferSlots st OS s s' ∧ VKeep st H.tcbs Vc s s' ∧ IrqN st (L.ksb s') s' ⦄ := by
  have hvr := I.del.vr
  obtain ⟨⟨Q, R, q⟩, hB, -, -, hSg⟩ := id h
  have hT := q.tcbs
  have ht := hc.mem
  obtain ⟨hdT, -, -, hds⟩ := ep_head q hH (Or.inr rfl) hst
  have hds := hds rfl
  set hd := (L.epQ s e).head with hhd
  have hdt : hd ≠ t := fun e' => hc.nb (by rw [← e', hds]; exact Or.inr (Or.inl rfl))
  have hdi : L.idleW s ≠ hd := fun e' => hB.idleNB (by rw [e', hds]; exact Or.inl (Or.inr (Or.inl rfl)))
  have hdta := hT hd hdT
  have hd0 : hd ≠ 0#u64 := fun e0 => hdta.ne0 (by rw [e0]; rfl)
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  have hv2 : v = 2#u64 := hv.trans hst
  rw [hv2]
  simp only [ep_idle_val, ep_send_val', show ¬ ((2#u64) = 0#u64) from by decide,
    show ¬ ((2#u64) = 1#u64) from by decide, ↓reduceIte]
  step with endpoint.get_queue.spec as ⟨qq, eq⟩
  subst eq
  refine WP.spec_bind (endpoint.ep_dequeue.sysL P h hSA B Y hH hst hp) ?_
  rintro s1 ⟨B1, Y1, b1, P1, d1, f1, ea1, -, ei1⟩
  have g1 : XC st OS Vc s s1 ∧ XV st H OS Vc s s1 ∧ OSKeep st OS s s1 := by
    obtain ⟨k1, t1, v1⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA hvr hks B.ly.ksw P.core0 q hSg.sub (fun _ he => he)
      d1.w
    exact ⟨XC.keep k1 t1, XV.keep v1 k1, k1⟩
  obtain ⟨c1, x1, k1⟩ := g1
  have e1 : L.ksb s1 = L.ksb s := c1.2.2.1
  have vk1 : VKeep st H.tcbs Vc s s1 := VKeep.dmdS I (VKeep.refl s) h d1
  have ir1 : IrqN st (L.ksb s1) s1 := IrqN.ofK I rfl e1 hirq k1
  have I1 := DelIn.ofCarry I c1 x1 vk1 ir1
  have XT : ipc.do_ipc_transfer st ar s1 a t e badge can_grant hd ⦃ s2 => XJX st H Cs OS ia ie Ac
      {y | y ∈ (∅ : Set U64) ∨ y = hd} s1 s2 ∧ XC st OS Vc s1 s2 ∧ XV st H OS Vc s1 s2 ∧ XferSlots st OS s1 s2 ∧
        XSd st H OS Vc s1 s2 ⦄ :=
    ipc.do_ipc_transfer.xjV hA a P1 hSA hTS (by rw [e1]; exact hks) (by rw [e1]; exact hvr) B1 Y1 b1 ht hdT I1 ir1
  refine WP.spec_bind XT fun s2 ⟨J, c2⟩ => ?_
  -- the words of `s` at `s2`
  have F : ∀ y ∈ H.tcbs, ∀ K : U64, 3328 ≤ K.val → K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3392 → K.val ≠ 3496 →
      K.val ≠ 3504 → L.mem s2 (wa y K) = L.mem s (wa y K) :=
    fun y hy K h0 hK hK8 h1 h2 h3 => (J.fr y hy K h0 hK hK8 h1).trans (f1 y hy K hK hK8 h2 h3)
  have Fst : ∀ y ∈ H.tcbs, L.mem s2 (stA y) = L.mem s (stA y) := fun y hy => by
    rw [stA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have Fiq : ∀ y ∈ H.tcbs, L.mem s2 (inqA y) = L.mem s (inqA y) := fun y hy => by
    rw [inqA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have Fsc : ∀ y ∈ H.tcbs, L.mem s2 (scA y) = L.mem s (scA y) := fun y hy => by
    rw [scA_eq]; exact F y hy _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ea2 : L.actionW s2 = L.actionW s := J.act.trans ea1
  have ei2 : L.idleW s2 = L.idleW s := J.lv.idle.trans ei1
  have hds2 : L.mem s2 (stA hd) = sched.TS_BLOCKED_ON_RECV := (Fst hd hdT).trans hds
  have rv2 : L.mem s2 (runVcpuA hd) = 0#u64 :=
    (F hd hdT 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      (hRV.blocked hdT (by rw [hds]; exact Or.inr (Or.inl rfl)))
  have dA : L.mem s (scA hd) ≠ 0#u64 → L.mem s (scA hd) ∈ Ac := hB.sact hd hdT
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hds]; exact Or.inr (Or.inl rfl))))))))
  obtain ⟨⟨Q2, R2, q2⟩, -, hX2, -, hSg2⟩ := id J.blk
  have hz2 : DbgTz st H.tcbs Cs s2 := XInv.dbg hX2
  -- the objects the tail writes are live at `s2`
  set E : U64 → Prop := fun q => q = 0#u64 ∨ LiveQ st H Cs s2 q with hE
  have eT : E t := Or.inr (LiveQ.tcb ht (Or.inl (by rw [Fst t ht]; exact hrun)))
  have eD : E hd := Or.inr (LiveQ.tcb hdT (Or.inl (by rw [hds2]; exact Ne.symm inactive_ne.2)))
  have eS : E (L.mem s2 (scA t)) := by
    by_cases h0 : L.mem s2 (scA t) = 0#u64
    · exact Or.inl h0
    · obtain ⟨hn, hntc, -⟩ := hX2.2.2.bound t ht h0
      exact Or.inr (LiveQ.sc hn (Or.inl (by rw [hntc]; exact fun e0 => (hT t ht).ne0 (by rw [e0]; rfl))))
  have eB : ∀ q, DbgIT st H.tcbs Cs s2 q → E q := fun q hq => DbgIT.live hz2 hq
  step with obj.Tcb.reply_obj.spec as ⟨i, ei⟩
  -- the reply leaves the receiver
  refine WP.spec_bind (Pₘ := fun s3 => ∃ X3 : Set U64, RcvM st H Cs Ac E X3 t hd i s3 ∧
      SndT st H Cs E s2 s3 ∧ FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s2 s3 ∧
      L.mem s3 (scA t) = L.mem s (scA t)) ?_ ?_
  · split
    · rename_i hi
      have hi0 : i ≠ 0#u64 := by simpa using hi
      obtain ⟨hiR, hit⟩ := hX2.2.1.recv hd hdT hds2 (by rw [← ei]; exact hi0)
      rw [← ei] at hiR hit
      have eI : E i := Or.inr (LiveQ.reply hiR (by rw [hit]; exact hd0))
      refine WP.spec_mono (WP.spec_and (ipc.reply_unlink.snd J.blk J.sys.vr J.sym hiR hdT (Or.inr rfl) hit ei.symm
        hds2) (ipc.reply_unlink.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s2 i hd q2 hX2 hSg2.sub
          hiR hdT)) fun s3 hh => ?_
      obtain ⟨⟨T3, b3, e3, z3, k3⟩, fk3⟩ := hh
      have hX3 := b3.2.2.1
      have kf : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
          K.val ≠ 3328 → K.val ≠ 3376 → L.mem s3 (wa y K) = L.mem s2 (wa y K) :=
        fun y hy K hK hK8 h1 h2 h3 h4 => k3.fld y hy K hK hK8 h1 h2 fun _ => ⟨h3, h4⟩
      have sct : L.mem s3 (scA t) = L.mem s2 (scA t) := k3.scf ht
      refine ⟨{y | y ∈ {y | y ∈ (∅ : Set U64) ∨ y = hd} ∧ y ≠ hd},
        { blk := b3, vr := T3.vr, sym := T3.sym, ht := ht, hdT := hdT, hdt := hdt,
          xc := fun y hy => absurd (hy.1.elim (fun h => absurd h (Set.notMem_empty _)) id) hy.2,
          x := Or.inr (by rw [e3]; exact not_blocked_inactive), nrun := by rw [e3]; exact not_runnable_inactive,
          nbr := by rw [e3]; exact inactive_ne.1, z := fun hm => absurd rfl hm.2, inact := fun _ => e3,
          nd := hX3.noref hdta (by rw [e3]; exact inactive_ne.1) (by rw [e3]; exact inactive_ne.2),
          pu := fun _ => ⟨fun hm => hm.2 rfl, hiR, z3⟩,
          tnb := by rw [k3.stf ht (Ne.symm hdt), Fst t ht]; exact hc.nb,
          tnr := by rw [k3.stf ht (Ne.symm hdt), Fst t ht]; exact hc.nrp,
          tq := by rw [k3.inqf ht, Fiq t ht]; exact hc.nq, tr := by rw [k3.inqf ht, Fiq t ht]; exact hc.nr,
          ta := by
            rcases k3.act with e' | e'
            · rw [e', ea2]; exact hc.na
            · rw [e']; exact fun e2 => notT_small hT (by simp) (e2 ▸ ht),
          ti := by rw [k3.idleW, ei2]; exact hc.ni, di := by rw [k3.idleW, ei2]; exact hdi,
          tA := fun h0 => by rw [sct, Fsc t ht] at h0 ⊢; exact hc.ac h0,
          dA := fun h0 => by rw [k3.scf hdT, Fsc hd hdT] at h0 ⊢; exact dA h0,
          rv := (kf hd hdT 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans rv2,
          eT := eT, eD := eD, eI := fun _ => eI, eS := by rw [sct]; exact eS,
          eB := fun q hq => by
            rcases hq with ⟨y, hy, e' | e'⟩ | ⟨c, hc', e'⟩
            · exact eB q (Or.inl ⟨y, hy, Or.inl ((kf y hy 3576#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
                (by simp)).symm.trans e')⟩)
            · exact eB q (Or.inl ⟨y, hy, Or.inr ((kf y hy 3584#u64 (by simp) (by simp) (by simp) (by simp) (by simp)
                (by simp)).symm.trans e')⟩)
            · by_cases hq' : q = i ∨ q = hd
              · rcases hq' with e2 | e2
                · rw [e2]; exact eI
                · rw [e2]; exact eD
              · exact eB q (Or.inr ⟨c, hc', T3.k.hd c hc' q hq' e'⟩) },
        T3.mono fun q hq => hq.elim (fun e2 => by rw [e2]; exact eI) fun e2 => by rw [e2]; exact eD, fk3.d,
        sct.trans (Fsc t ht)⟩
    · rename_i hi
      have hi0 : i = 0#u64 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hi; exact hi
      refine (WP.spec_ok _).2 ⟨{y | y ∈ (∅ : Set U64) ∨ y = hd},
        { blk := J.blk, vr := J.sys.vr, sym := J.sym, ht := ht, hdT := hdT, hdt := hdt,
          xc := fun y hy => hy.elim (fun h => absurd h (Set.notMem_empty _)) id,
          x := Or.inl (Or.inr rfl), nrun := by rw [hds2]; exact blocked_not_runnable (Or.inr (Or.inl rfl)),
          nbr := by rw [hds2]; exact blocked_ne_reply (Or.inr (Or.inl rfl)), z := fun _ => by rw [← ei, hi0],
          inact := fun hm => absurd (Or.inr rfl) hm, nd := hX2.noref0 hdta (by rw [← ei, hi0]),
          pu := fun h => absurd hi0 (bne_iff_ne.1 h),
          tnb := by rw [Fst t ht]; exact hc.nb, tnr := by rw [Fst t ht]; exact hc.nrp,
          tq := by rw [Fiq t ht]; exact hc.nq, tr := by rw [Fiq t ht]; exact hc.nr,
          ta := by rw [ea2]; exact hc.na, ti := by rw [ei2]; exact hc.ni, di := by rw [ei2]; exact hdi,
          tA := fun h0 => by rw [Fsc t ht] at h0 ⊢; exact hc.ac h0,
          dA := fun h0 => by rw [Fsc hd hdT] at h0 ⊢; exact dA h0, rv := rv2,
          eT := eT, eD := eD, eI := fun h => absurd hi0 (bne_iff_ne.1 h), eS := eS, eB := eB },
        SndT.refl _ J.sys.vr J.sym, WritesIn.refl _ _, Fsc t ht⟩
  rintro s3 ⟨X3, M, T3, F3, sc3⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => RcvP st H Cs Ac E hd s3 r.1) ?_ ?_
  rotate_left
  · rintro ⟨s4, a1⟩ hP
    try simp only [WP.uncurry'_pair]
    refine WP.spec_mono (endpoint.send_tail.rcv a1 hP hdT eD) ?_
    rintro ⟨s7, a7⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨T7, b7, f7⟩ := hh
    have d : DMD st H Cs 0#u64 s2 s7 :=
      SndT.dmd J.blk J.sys.ly.h0 J.sym (T3.trans T7) (fun _ hq => Or.inr hq) (EpM.ofFootDX J.blk (F3.trans f7))
    obtain ⟨B7, Y7⟩ := SysL.dfMDO P.heap P.os J.blk hSA (fun k hk => by rw [J.sys.ly.h0] at hk; cases hk) J.sys d
    refine ⟨B7, Y7, b7, ?_⟩
    obtain ⟨c2', x2, S2, sd2⟩ := c2
    have hk2 : L.ksb s2 = L.ksb s := c2'.2.2.1.trans e1
    obtain ⟨k7, t7, v7⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA (by rw [hk2]; exact hvr) (by rw [hk2]; exact hks)
      J.sys.ly.ksw P.core0 q2 hSg2.sub (fun _ he => he) d.w
    have vk2 : VKeep st H.tcbs Vc s s2 := vk1.trans sd2.1
    exact ⟨c1.trans (c2'.trans (XC.keep k7 t7)), x1.trans (x2.trans (XV.keep v7 k7)),
      XferSlots.before (fun z hz => k1.capA hz) (S2.keep fun z hz => k7.capA hz),
      vk2.trans (VKeep.dmdS I vk2 J.blk d), IrqN.ofK I vk2.ksb d.w.1 (sd2.2.2 ir1) k7⟩
  split
  · repeat' split
    all_goals first
      | exact sched.set_thread_state.rcvI M a
      | exact ipc.reply_push.rcv hA a _ M (by assumption)
  · step with obj.Tcb.fault_type.any as ⟨i1, _⟩
    repeat' split
    all_goals first
      | exact sched.set_thread_state.rcvI M a
      | exact ipc.reply_push.rcv hA a _ M (by assumption)
      | exact schedcontext.donate.rcv hA M a (by rw [sc3]; exact hdon (by assumption))
      | exact rcv_ok M a


set_option maxHeartbeats 4000000 in
/-- **The blocking send with the carry, the slot fact, `VKeep` and `IrqN`** (`sysS` with the `DMD e` step's `VKeep.dmdS`). -/
theorem endpoint.send_block.sysV {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hks : HeapKsOff H (L.ksb s)) (hirq : IrqN st (L.ksb s) s) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let i ← if can_grant then ok endpoint.FLAG_GRANT else ok 0#u64
      let i1 ← if can_grant_reply then ok endpoint.FLAG_GRANT_REPLY else ok 0#u64
      let i2 ← lift (i ||| i1)
      let i3 ← if do_call then ok endpoint.FLAG_CALL else ok 0#u64
      let f ← lift (i2 ||| i3)
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧ XC st OS Vc s s' ∧
        XV st H OS Vc s s' ∧ OSKeep st OS s s' ∧ VKeep st H.tcbs Vc s s' ∧ IrqN st (L.ksb s') s' ⦄ := by
  have hvr := I.del.vr
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have C := LvC.of_blk h
  refine WP.spec_mono (WP.spec_and (send_block.sbw (Ac := Ac) s a t e badge can_grant can_grant_reply do_call q hc hH)
    (send_block s a t e badge can_grant can_grant_reply do_call Q R q hB hX hS hSg hc hH hst0)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨W, hW, w⟩, h1, hB1, hX1, hS1, hSg1⟩ := hh
  obtain ⟨g, kE⟩ := SBW.frame q C hc.mem hW hH w
  have f := SBW.kw8 q hc.mem hW hH w
  have VR' : ValidReplies st H s' := ValidReplies.lv B.vr hX.2.1 g (fun _ _ e => (e : False).elim) (fun _ _ e => e)
    (BorK.of_eq t hc.nrp fun z hz hzt => by
      rw [stA_eq]; exact g.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1)
  have T : SndT st H Cs (fun q => q = t) s s' := SndT.ofLv h Y g (fun _ _ hk => ⟨hk.2, hk.1⟩) (fun _ _ e => e)
    (fun _ _ e => e) (fun _ _ e => (e : False).elim) f VR'
  have d : DMD st H Cs e s s' := SndT.dmdE h B.ly.h0 Y T
    (fun q hq => Or.inr (Or.inr (by rw [hq]; exact LiveQ.tcb hc.mem (Or.inl hrun))))
    (fun e' he' hne hs => by unfold LawfulStore.epState at hs ⊢; rwa [kE e' (Or.inl he') hne] at hs)
    (fun n hn hne hs => by unfold LawfulStore.epState at hs ⊢; rwa [kE n (Or.inr hn) hne] at hs)
  obtain ⟨B1, Y1⟩ := SysL.dfMDX P h hSA hp B d
  refine ⟨B1, Y1, ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩, ?_⟩
  obtain ⟨k, tk, v⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA hvr hks B.ly.ksw P.core0 q hSg.sub (fun _ he => he)
    d.w
  exact ⟨XC.keep k tk, XV.keep v k, k, VKeep.dmdS I (VKeep.refl s) h d, IrqN.ofK I rfl d.w.1 hirq k⟩


/-- **The send on an idle or sending endpoint with the carry, the slot fact, `VKeep` and `IrqN`**. -/
theorem endpoint.send_ipc.blockV {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : blocking = true → CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s) (hks : HeapKsOff H (L.ksb s)) (hirq : IrqN st (L.ksb s) s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧ XC st OS Vc s s' ∧
        XV st H OS Vc s s' ∧ OSKeep st OS s s' ∧ VKeep st H.tcbs Vc s s' ∧ IrqN st (L.ksb s') s' ⦄ := by
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · split
    · exact endpoint.send_block.sysV a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp (hc ‹_›)
        hrun I hks hirq
    · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨B, Y, h, XC.refl s, XV.refl s, OSKeep.rfl' s, VKeep.refl s, hirq⟩
  · split
    · split
      · exact endpoint.send_block.sysV a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp
          (hc ‹_›) hrun I hks hirq
      · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨B, Y, h, XC.refl s, XV.refl s, OSKeep.rfl' s, VKeep.refl s, hirq⟩
    · exfalso
      rename_i h1 h2
      rw [ep_idle_val] at h1; rw [ep_send_val'] at h2
      rcases hst0 with e0 | e0 <;> rw [← hv] at e0 <;> contradiction

end Fl4ProofsA64.P1.W7.R.ST
