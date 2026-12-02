/-
P1 (aarch64, gen 150): **Endpoint send to `ArmQIAt ∧ TabKeepOrZero`** (Architect ruling for gen 150, item 3, part 2;
MdbXferQ's carry `XC`).

* **`endpoint.send_ipc.recvG`** (gen 151: the one body; MdbSendC's former `recvL` text): the dequeue's and the
  tail's `DMD` footprints keep every `OS` word and the table (MdbXferQ's `FootD.oskTab`), the transfer by MdbXferQ's
  `ipc.do_ipc_transfer.xjQ` (MdbXferL's `xjX` when the table hypotheses fail); posting `SysL ∧ SymL ∧ BlkOK ∧
  (HeapKsOff → VrOK → XC)` from the start state. **`endpoint.send_ipc.recvQ`** is its projection at `hks` / `hvr`,
  MdbSendE's `recvL` its projection dropping the carry.
* **`endpoint.send_block.sysG`** / **`endpoint.send_ipc.blockG`** (gen 151: the one bodies; MdbSendB's former
  `send_block.sysL` / `blockL` texts, the `DMD e` step's footprint by `FootD.oskTab`), with projections
  **`endpoint.send_block.sysQ`** / **`endpoint.send_ipc.blockQ`** (carry) and MdbSendE's `sysL` / `blockL` (no carry).
* Top **`syscall.decode_invocation.ep_armQIAt`** (MdbSendE's `epL` text): the caller's restart by MdbIrqCQ's
  `sched.set_thread_state.restartQ` (`ArmQIAt.ofDelR`), then `send_ipc` (`recvQ` / `blockQ`) closed by MdbXferQ's
  `ArmQIAt.ofXC`; without the send right the error leaf (`ArmQIAt.ofPR` at the decode's state).

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ep_armQIAt` also posts `ArmVsK` (last conjunct: the restart's and
the send's, `ArmVsK.trans`).

Named premises: none new (QueueSignal's [J] `RunVcpuInv`, taken as `DecPre.rv` as in `epL`). Case facts: none new —
`hks : HeapKsOff H (L.ksb s)` (S1aPlace, ruled gen 136); `TcbSlotsOS` (`epL`'s `hTS`), `ScApart` and `VrOK` are
`DelIn`'s (`ts`, `del.sca`, `del.vr`).
-/
import Fl4ProofsA64.P1.MdbXferQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

set_option maxHeartbeats 4000000 in
/-- **`send_ipc` on a receiving endpoint with the carry and the slot fact** (A64-S1A gen 41). -/
theorem endpoint.send_ipc.recvS (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst : L.epState s e = 2#u64) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hRV : RunVcpuInv st H.tcbs s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧
        (HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt → XC st OS Vc s s' ∧
          XV st H OS Vc s s' ∧ XferSlots st OS s s') ⦄ := by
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
  have g1 : HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt →
      XC st OS Vc s s1 ∧ XV st H OS Vc s s1 ∧ OSKeep st OS s s1 := fun hks hvr => by
    obtain ⟨k1, t1, v1⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA hvr hks B.ly.ksw P.core0 q hSg.sub (fun _ he => he)
      d1.w
    exact ⟨XC.keep k1 t1, XV.keep v1 k1, k1⟩
  have XT : ipc.do_ipc_transfer st ar s1 a t e badge can_grant hd ⦃ s2 => XJX st H Cs OS ia ie Ac
      {y | y ∈ (∅ : Set U64) ∨ y = hd} s1 s2 ∧ (HeapKsOff H (L.ksb s1) ∧ VrOK H.omega H.frame H.scs H.scBits OS Vc'
        Ub (L.ksb s1) Pt → XC st OS Vc s1 s2 ∧ XV st H OS Vc s1 s2 ∧ XferSlots st OS s1 s2) ⦄ := by
    by_cases hkv : HeapKsOff H (L.ksb s1) ∧ VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s1) Pt
    · exact WP.spec_mono (ipc.do_ipc_transfer.xjS (Vc := Vc) hA a P1 hSA hTS hkv.1 hkv.2 B1 Y1 b1 ht hdT)
        fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact WP.spec_mono (ipc.do_ipc_transfer.xjX hA a P1 hSA hTS B1 Y1 b1 ht hdT) fun _ h => ⟨h, fun h' => absurd h' hkv⟩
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
    refine ⟨B7, Y7, b7, fun hks hvr => ?_⟩
    obtain ⟨c1, x1, k1⟩ := g1 hks hvr
    have e1 : L.ksb s1 = L.ksb s := c1.2.2.1
    obtain ⟨c2', x2, S2⟩ := c2 ⟨by rw [e1]; exact hks, by rw [e1]; exact hvr⟩
    have hk2 : L.ksb s2 = L.ksb s := c2'.2.2.1.trans e1
    obtain ⟨k7, t7, v7⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA (by rw [hk2]; exact hvr) (by rw [hk2]; exact hks)
      J.sys.ly.ksw P.core0 q2 hSg2.sub (fun _ he => he) d.w
    exact ⟨c1.trans (c2'.trans (XC.keep k7 t7)), x1.trans (x2.trans (XV.keep v7 k7)),
      XferSlots.before (fun z hz => k1.capA hz) (S2.keep fun z hz => k7.capA hz)⟩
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
/-- **`send_ipc` on a receiving endpoint, the carry under the table hypotheses** (module docstring; the one body of
MdbSendE's `endpoint.send_ipc.recvL` and `recvQ`): the dequeue's and the tail's `DMD` footprints by `FootD.oskTab`,
the transfer by `do_ipc_transfer.xjQ` when `HeapKsOff` / `VrOK` hold, by MdbXferL's `xjX` otherwise. -/
theorem endpoint.send_ipc.recvG (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst : L.epState s e = 2#u64) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hRV : RunVcpuInv st H.tcbs s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧
        (HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt → XC st OS Vc s s' ∧
          XV st H OS Vc s s') ⦄ :=
  WP.spec_mono (endpoint.send_ipc.recvS (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) hA a blocking do_call badge
    can_grant can_grant_reply can_donate t e P h hSA hTS B Y hH hst hp hc hrun hdon hRV) fun r hh => by
      obtain ⟨_, _⟩ := r
      exact ⟨hh.1, hh.2.1, hh.2.2.1, fun hks hvr => ⟨(hh.2.2.2 hks hvr).1, (hh.2.2.2 hks hvr).2.1⟩⟩

/-- **`send_ipc` on a receiving endpoint with the carry** (module docstring): `recvG` at the table hypotheses. -/
theorem endpoint.send_ipc.recvQ (hA : P0.ArchTotal ar) {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst : L.epState s e = 2#u64) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hRV : RunVcpuInv st H.tcbs s)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧ XC st OS Vc s s' ∧
        XV st H OS Vc s s' ⦄ :=
  WP.spec_mono (endpoint.send_ipc.recvG (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) hA a blocking do_call badge
    can_grant can_grant_reply can_donate t e P h hSA hTS B Y hH hst hp hc hrun hdon hRV) fun r hh => by
      obtain ⟨_, _⟩ := r
      exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2 hks hvr⟩

set_option maxHeartbeats 4000000 in
/-- **The blocking send with the carry and the slot fact** (A64-S1A gen 41). -/
theorem endpoint.send_block.sysS {A : Type _} {Rp Nt Vc' Ub Pt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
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
      ok (s6, a)) ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧
        (HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt → XC st OS Vc s s' ∧
          XV st H OS Vc s s' ∧ OSKeep st OS s s') ⦄ := by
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
  refine ⟨B1, Y1, ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩, fun hks hvr => ?_⟩
  obtain ⟨k, tk, v⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os hSA hvr hks B.ly.ksw P.core0 q hSg.sub (fun _ he => he)
    d.w
  exact ⟨XC.keep k tk, XV.keep v k, k⟩

set_option maxHeartbeats 4000000 in
/-- **The blocking send, the carry under the table hypotheses** (the one body of MdbSendE's `endpoint.send_block.sysL`
and `sysQ`: its `DMD e` step's footprint by `FootD.oskTab`). -/
theorem endpoint.send_block.sysG {A : Type _} {Rp Nt Vc' Ub Pt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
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
      ok (s6, a)) ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧
        (HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt → XC st OS Vc s s' ∧
          XV st H OS Vc s s') ⦄ :=
  WP.spec_mono (endpoint.send_block.sysS (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) a t e badge can_grant
    can_grant_reply do_call P h hSA B Y hH hst0 hp hc hrun) fun r hh => by
      obtain ⟨_, _⟩ := r
      exact ⟨hh.1, hh.2.1, hh.2.2.1, fun hks hvr => ⟨(hh.2.2.2 hks hvr).1, (hh.2.2.2 hks hvr).2.1⟩⟩

/-- **The blocking send with the carry**: `send_block.sysG` at the table hypotheses. -/
theorem endpoint.send_block.sysQ {A : Type _} {Rp Nt Vc' Ub Pt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot : U64} {s : S} (a : A) (t e badge : U64) (can_grant can_grant_reply do_call : Bool)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) :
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
        XV st H OS Vc s s' ⦄ :=
  WP.spec_mono (endpoint.send_block.sysG (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) a t e badge can_grant
    can_grant_reply do_call P h hSA B Y hH hst0 hp hc hrun) fun r hh => by
      obtain ⟨_, _⟩ := r
      exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2 hks hvr⟩


/-- **The send on an idle or sending endpoint with the carry and the slot fact** (A64-S1A gen 41). -/
theorem endpoint.send_ipc.blockS {A : Type _} {ar : machine.Arch A} {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : blocking = true → CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧
        (HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt → XC st OS Vc s s' ∧
          XV st H OS Vc s s' ∧ OSKeep st OS s s') ⦄ := by
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨v, hv⟩
  split
  · split
    · exact endpoint.send_block.sysS a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp (hc ‹_›)
        hrun
    · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨B, Y, h, fun _ _ => ⟨XC.refl s, XV.refl s, OSKeep.rfl' s⟩⟩
  · split
    · split
      · exact endpoint.send_block.sysS a t e badge can_grant can_grant_reply do_call P h hSA B Y hH hst0 hp
          (hc ‹_›) hrun
      · simp only [WP.spec_ok, WP.uncurry'_pair]; exact ⟨B, Y, h, fun _ _ => ⟨XC.refl s, XV.refl s, OSKeep.rfl' s⟩⟩
    · exfalso
      rename_i h1 h2
      rw [ep_idle_val] at h1; rw [ep_send_val'] at h2
      rcases hst0 with e0 | e0 <;> rw [← hv] at e0 <;> contradiction

/-- **`send_ipc` on an idle or sending endpoint, the carry under the table hypotheses** (the one body of MdbSendE's
`endpoint.send_ipc.blockL` and `blockQ`). -/
theorem endpoint.send_ipc.blockG {A : Type _} {ar : machine.Arch A} {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : blocking = true → CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧
        (HeapKsOff H (L.ksb s) → VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt → XC st OS Vc s s' ∧
          XV st H OS Vc s s') ⦄ :=
  WP.spec_mono (endpoint.send_ipc.blockS (ar := ar) (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) a blocking do_call
    badge can_grant can_grant_reply can_donate t e P h hSA B Y hH hst0 hp hc hrun) fun r hh => by
      obtain ⟨_, _⟩ := r
      exact ⟨hh.1, hh.2.1, hh.2.2.1, fun hks hvr => ⟨(hh.2.2.2 hks hvr).1, (hh.2.2.2 hks hvr).2.1⟩⟩

/-- **`send_ipc` on an idle or sending endpoint with the carry**: `blockG` at the table hypotheses. -/
theorem endpoint.send_ipc.blockQ {A : Type _} {ar : machine.Arch A} {Rp Nt Vc' Ub Pt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst0 : L.epState s e = 0#u64 ∨ L.epState s e = 1#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : blocking = true → CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hks : HeapKsOff H (L.ksb s)) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s) Pt) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ∧ XC st OS Vc s s' ∧
        XV st H OS Vc s s' ⦄ :=
  WP.spec_mono (endpoint.send_ipc.blockG (ar := ar) (Vc := Vc) (Vc' := Vc') (Ub := Ub) (Pt := Pt) a blocking do_call
    badge can_grant can_grant_reply can_donate t e P h hSA B Y hH hst0 hp hc hrun) fun r hh => by
      obtain ⟨_, _⟩ := r
      exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2 hks hvr⟩


set_option maxHeartbeats 2000000 in
/-- **`ep_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.ep_armSAt (hA : P0.ArchTotal ar) {Ub Pt : Set U64} {K : capability.Cap → Prop}
    {Ty : S → Prop} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {e b : U64}
    {sd rv g gr : Bool} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ XferSlots st OS s s' ⦄ := by
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have hTS : TcbSlotsOS H.tcbs OS := I.ts
  have hH : H e = some .ep := D.cap.1.1 e b sd rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := D.bxi.2.1.resume D.act
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨R1, Q1, k1, a1⟩, h1, -, e1, kt1⟩
    have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
    have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
    have hc1 := D.cb.restart hT kt1 e1
    have hr1 : L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE := by
      rw [e1]; exact fun h => not_runnable_inactive (h ▸ runnable_restart)
    have A1 := ArmQIAt.ofDelR R1 Q1 a1.toVs
    have hvr1 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s1) Pt := by rw [kb1]; exact I.del.vr
    have hks1 : HeapKsOff H (L.ksb s1) := by rw [kb1]; exact hks
    have post : ∀ r : S × A, SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ∧ (BlkOK st H.tcbs Cs H.omega H H.frame
        H.replies H.scs H.ntfns H.scBits Ac r.1) ∧ XC st OS Vc s1 r.1 ∧ XV st H OS Vc s1 r.1 ∧
          XferSlots st OS s1 r.1 → (ok ((core.result.Result.Ok () :
          core.result.Result Unit error.Exc), r.1, r.2) : Result _) ⦃ r s' _ =>
            ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ XferSlots st OS s s' ⦄ :=
      fun r hh => (WP.spec_ok _).2 (by
        have A2 := ArmQIAt.ofXC (ia := ia) (ie := ie) ⟨hh.1, hh.2.1⟩ ⟨Ac, hh.2.2.1⟩ hh.2.2.2.1 hh.2.2.2.2.1.1.toVs
        have vk := ArmVsK.trans a1 k1 hh.2.2.2.2.1.1
        exact ⟨A1.1.transV A2.1 vk.toVs, A1.2.trans A2.2, vk,
          XferSlots.before (fun z hz => k1.capA hz) hh.2.2.2.2.2⟩)
    by_cases hst1 : L.epState s1 e = 2#u64
    · refine WP.spec_bind (endpoint.send_ipc.recvS (Vc := Vc) (Vc' := Vc) (Ub := Ub) (Pt := Pt) hA a blk call b g gr
        don (L.curW s) e (P.keepO k1 kb1) h1 hSA hTS R1.sys R1.sym hH hst1 hp hc1 hr1
        (fun _ => by rw [kt1.scf hct]; exact hsc) (D.rv.restart kt1 (D.rv.zero hct D.nvm))) fun r hh => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hh
      have carry := hh.2.2.2 hks1 hvr1
      exact post (s2, a2) ⟨hh.1, hh.2.1, hh.2.2.1, carry.1, carry.2.1, carry.2.2⟩
    · obtain ⟨⟨Q2, R2, q2⟩, -⟩ := id h1
      have hst0 : L.epState s1 e = 0#u64 ∨ L.epState s1 e = 1#u64 := by
        rcases ep_state3 q2 hH with e0 | e0 | e0
        · exact Or.inl e0
        · exact Or.inr e0
        · exact absurd e0 hst1
      refine WP.spec_bind (endpoint.send_ipc.blockS (Vc := Vc) (Vc' := Vc) (Ub := Ub) (Pt := Pt) a blk call b g gr don
        (L.curW s) e (P.keepO k1 kb1) h1 hSA R1.sys R1.sym hH hst0 hp (fun _ => hc1) hr1) fun r hh => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hh
      have carry := hh.2.2.2 hks1 hvr1
      exact post (s2, a2) ⟨hh.1, hh.2.1, hh.2.2.1, carry.1, carry.2.1, Or.inl fun z hz => carry.2.2.capA hz⟩
  · exact (WP.spec_ok _).2 (show ArmQIAt st H Cs OS Vc ia ie s s ∧ TabKeepOrZero st s s ∧ ArmVsK st H OS Vc s s ∧
      XferSlots st OS s s from (fun h => ⟨h.1, h.2, ArmVsK.refl s, XferSlots.refl s⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)))

set_option maxHeartbeats 2000000 in
/-- **The Endpoint arm of `decode_invocation` to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.ep_armQIAt (hA : P0.ArchTotal ar) {Ub Pt : Set U64} {K : capability.Cap → Prop}
    {Ty : S → Prop} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {e b : U64}
    {sd rv g gr : Bool} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ r s' _ => ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.ep_armSAt hA I D P B Y hks hcap a lbl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
