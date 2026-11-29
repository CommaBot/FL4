/-
P1 (aarch64, gen 125): **IPC part 5 — `send_ipc`'s receive branch keeps `SysL ∧ SymL`** (gen-125 ruling item 1,
on MdbSendL's `SndT`, MdbXferL's `XJX.fr` / `XJX.act`, MdbSendR / MdbSendD's tail steps).

The branch (handoff §125's three segments): the dequeue `ep_dequeue` as a `DMD e` step (MdbSendL's
`endpoint.ep_dequeue.sysL`), the transfer (MdbXferL's `ipc.do_ipc_transfer.xjX`), and the tail from the
post-transfer state `s2` accumulated in `SndT E s2` with **`E q := q = 0 ∨ LiveQ s2 q`** and closed by MdbSendL's
`SndT.dmd` with `p = 0` and MdbDfM's `SysL.dfMDO`. `XJX.fr` / `XJX.act` carry the TCB words the tail reads (the
sender's `STATE` / `IN_QUEUE` / `SC`, the receiver's `STATE` / `REPLY` / `SC` / `RUN_VCPU`) and the action word
from the dequeue to `s2`.

* **`EpM.ofFootDX`**: a QueueFoot `FootD … ∅` footprint from a `BlkOKX` state keeps the endpoint / notification
  state words (MdbLiveM's `ep_kept_kwdX` over QueueFoot's `KW`; MdbLiveT's `ep_keptX`). The tail writes no
  endpoint word, so its QueueFoot footprints with `Es = ∅` (QueueFoot's `reply_unlink.kw` / `set_thread_state.kw`,
  QueueIpcFoot's `reply_push.kw` / `donate.kwI` / `send_tail.foot`) are chained beside `SndT` and give `EpM s2 s7`.
* **`DbgIT.live`**: a debug-list member is null or a live TCB (MdbLiveP's `eD`).
* **`schedcontext.donate.snd`**: the non-call donation (`can_donate`, the receiver without SC: the sender's SC to
  the receiver) as a tail step over the receiver, the SC, the sender and the debug-list members, from a `BlkOKX`
  state (MdbLiveR's `schedcontext.donate.donX`, MdbSendD's `K8.schedcontext.donate.kwI8`, MdbSigL's
  `ValidReplies.donK`).
* **`RcvM`** (record): what the caller arm reads at the state `s3` after `reply_unlink` (QueueIpc's `send_ipc.ipc`
  intermediate, l.3735) plus `ValidReplies` / `SymL` and the liveness at `s2` (`E`) of the objects the arm writes.
  **`RcvP`**: what the arm leaves for `send_tail` (QueueIpc's second intermediate) with the `SndT` / `FootD ∅`
  accumulators from `s3`.
* Arms: **`ipc.reply_push.rcv`** (MdbSendD's `ipc.reply_push.snd` ∧ QueueIpcFoot's `reply_push.kw`),
  **`sched.set_thread_state.rcvI`** (the sender `INACTIVE`: MdbSendR's `set_thread_state.snd` ∧ QueueIpc's
  `sts_all`), **`schedcontext.donate.rcv`** (QueueIpc's `donate.ipc` ∧ `donate.snd` ∧ `donate.kwI`), **`rcv_ok`**;
  the tail **`endpoint.send_tail.rcv`** (MdbSendD's `send_tail.snd` ∧ `send_tail.foot`).
* Top: **`endpoint.send_ipc.recvL`** (the receiving endpoint: `send_ipc` keeps `SysL ∧ SymL ∧ BlkOK`).

Named premises: none new (QueueSignal's [J] `RunVcpuInv` as at the earlier tops). Case facts: none new
(`hTS`, `ScApart` as MdbXferL's `do_ipc_transfer.xjX`).
-/
import Fl4ProofsA64.P1.MdbSendB
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}
variable {A : Type _} {ar : machine.Arch A}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

/-! ## Endpoint words, debug-list members -/

/-- **A QueueFoot footprint with the debug words and no endpoint keeps the endpoint / notification states**
(module docstring). -/
theorem EpM.ofFootDX {Xq : Set U64} {s s' : S} (h : BX Xq, s)
    (f : FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s') : EpM st H s s' := by
  have hO := h.2.2.1.1
  refine EpM.ofK (ep_keptX h f fun b ha hb => ?_)
  rcases hb with (⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | hb | ⟨c, hc, hb⟩ | ⟨e, he, -⟩) |
    (⟨y, hy, rfl | rfl⟩ | ⟨c, hc, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, K, hK, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, o, ho, s, rfl, rfl⟩))
  · exact Or.inl (h.2.2.2.2.sub b hb)
  · exact Or.inl (hO.scW c hc b ha hb)
  · exact absurd he (Set.notMem_empty _)
  · exact Or.inr (Or.inl ⟨y, hy, 3576#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨y, hy, 3584#u64, by simp, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, layout.node.DEBUG_TCBS, by rw [debug_val]; omega, s, rfl, rfl⟩))

/-- **A debug-list member is null or a live TCB.** -/
theorem DbgIT.live {s : S} {q : U64} (hz : DbgTz st H.tcbs Cs s) (hq : DbgIT st H.tcbs Cs s q) :
    q = 0#u64 ∨ LiveQ st H Cs s q := by
  by_cases q0 : q = 0#u64
  · exact Or.inl q0
  · exact Or.inr (LiveQ.tcb (DbgIT.mem hz hq q0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))))

/-! ## The non-call donation -/

set_option maxHeartbeats 2000000 in
/-- **`donate (sc t) dst` of a bound sender's SC** is a tail step over `dst`, the SC, `t` and the debug-list members
(module docstring). -/
theorem schedcontext.donate.snd (hA : P0.ArchTotal ar) {Xq : Set U64} {s : S} (a : A) (t dst : U64)
    (h : BX Xq, s) (VR : ValidReplies st H s) (Y : SymL st H Cs s) (ht : t ∈ H.tcbs)
    (hsc : L.mem s (scA t) ≠ 0#u64) (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64)
    (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64) (hti : L.idleW s ≠ t) (hdst : dst ∈ H.tcbs)
    (hdi : L.idleW s ≠ dst) (hrv : L.mem s (runVcpuA dst) = 0#u64) :
    schedcontext.donate st ar s a (L.mem s (scA t)) dst ⦃ s' _ => SndT st H Cs (fun q => q = dst ∨
      q = L.mem s (scA t) ∨ q = t ∨ DbgIT st H.tcbs Cs s q) s s' ⦄ := by
  have C := LvC.of_blkX h
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := id h
  have hz : DbgTz st H.tcbs Cs s := XInv.dbg hX
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  obtain ⟨hn, hntc, hcore⟩ := hX.2.2.bound t ht hsc
  have P : DonPX st H.tcbs Cs H.omega H.frame H (L.mem s (scA t)) dst s :=
    ⟨⟨Xq, Q, R, q⟩, hSg, fun _ => by rw [hntc]; exact ht, hcore, hrv, Y.dbg, hz⟩
  refine WP.spec_mono (WP.spec_and (schedcontext.donate.donX C hA a _ dst P hn hdst)
    (K8.schedcontext.donate.kwI8 C (Es := EH H) hA a _ dst q hSg hz hcore hn hdst
      (fun _ => by rw [hntc]; exact ⟨ht, htq, htr⟩) hrv)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨dk, D', -, K'⟩, fd, sk⟩ := hh
  refine ⟨fd, K'.mono fun q' hq => ?_, VR.donK hX.2.1 dk, ⟨D', YieldS.yk Y.yld hX.2.2.yt dk.toYKeep⟩, dk.idle,
    sk _ hI (by rw [hntc]; exact hti) hdi⟩
  rcases hq with e | e | e | hq
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl (e.trans hntc)))
  · exact Or.inr (Or.inr (Or.inr hq))

/-! ## The caller arm -/

/-- **What the caller arm reads at `s3`** (module docstring): `X3` the queue exclusion (the receiver or nothing),
`i` the receiver's reply, `E` holding the objects the arm writes. -/
structure RcvM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac : Set U64) (E : U64 → Prop)
    (X3 : Set U64) (t hd i : U64) (s3 : S) : Prop where
  blk : BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X3 s3
  vr : ValidReplies st H s3
  sym : SymL st H Cs s3
  ht : t ∈ H.tcbs
  hdT : hd ∈ H.tcbs
  hdt : hd ≠ t
  xc : ExcT X3 hd
  x : hd ∈ X3 ∨ ¬ Blocked (L.mem s3 (stA hd))
  nrun : ¬ Runnable (L.mem s3 (stA hd))
  nbr : L.mem s3 (stA hd) ≠ sched.TS_BLOCKED_ON_REPLY
  z : hd ∈ X3 → L.mem s3 (replyA hd) = 0#u64
  inact : hd ∉ X3 → L.mem s3 (stA hd) = sched.TS_INACTIVE
  nd : ∀ r ∈ H.replies, L.mem s3 (rTcbA r) ≠ hd
  pu : (i != 0#u64) = true → hd ∉ X3 ∧ i ∈ H.replies ∧ L.mem s3 (rTcbA i) = 0#u64
  tnb : ¬ Blocked (L.mem s3 (stA t))
  tnr : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY
  tq : (L.mem s3 (inqA t) &&& sched.Q_QUEUED) = 0#u64
  tr : (L.mem s3 (inqA t) &&& sched.Q_RELEASE) = 0#u64
  ta : L.actionW s3 ≠ t
  ti : L.idleW s3 ≠ t
  di : L.idleW s3 ≠ hd
  tA : L.mem s3 (scA t) ≠ 0#u64 → L.mem s3 (scA t) ∈ Ac
  dA : L.mem s3 (scA hd) ≠ 0#u64 → L.mem s3 (scA hd) ∈ Ac
  rv : L.mem s3 (runVcpuA hd) = 0#u64
  eT : E t
  eD : E hd
  eI : (i != 0#u64) = true → E i
  eS : E (L.mem s3 (scA t))
  eB : ∀ q, DbgIT st H.tcbs Cs s3 q → E q

/-- **What the caller arm leaves for `send_tail`** (module docstring). -/
abbrev RcvP (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac : Set U64) (E : U64 → Prop) (hd : U64)
    (s3 s : S) : Prop :=
  ∃ X : Set U64, SndT st H Cs E s3 s ∧
    BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac X s ∧ ExcT X hd ∧
    (hd ∈ X ∨ ¬ Blocked (L.mem s (stA hd))) ∧ (∀ r ∈ H.replies, L.mem s (rTcbA r) ≠ hd) ∧
    L.mem s (stA hd) ≠ sched.TS_BLOCKED_ON_REPLY ∧ (L.mem s (scA hd) ≠ 0#u64 → L.mem s (scA hd) ∈ Ac) ∧
    FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s3 s

section arm
variable {E : U64 → Prop} {X3 : Set U64} {t hd i : U64} {s3 : S}

/-- The arm writing nothing. -/
theorem rcv_ok (M : RcvM st H Cs Ac E X3 t hd i s3) (a : A) :
    (ok (s3, a) : Result (S × A)) ⦃ r => RcvP st H Cs Ac E hd s3 r.1 ⦄ :=
  (WP.spec_ok _).2 ⟨X3, SndT.refl _ M.vr M.sym, M.blk, M.xc, M.x, M.nd, M.nbr, M.dA, WritesIn.refl _ _⟩

set_option maxHeartbeats 2000000 in
/-- **The reply push of a call or a fault** (module docstring). -/
theorem ipc.reply_push.rcv (hA : P0.ArchTotal ar) (a : A) (cd : Bool) (M : RcvM st H Cs Ac E X3 t hd i s3)
    (hi : (i != 0#u64) = true) :
    ipc.reply_push st ar s3 a t hd i cd ⦃ r => RcvP st H Cs Ac E hd s3 r.1 ⦄ := by
  obtain ⟨hdX, hiR, hiz⟩ := M.pu hi
  have hi0 : i ≠ 0#u64 := by simpa using hi
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id M.blk
  have hdta := q.tcbs hd M.hdT
  obtain ⟨dq, dr, da⟩ := blocked_out q M.hdT M.nrun
  have hxc : ExcT X3 t := fun y hy => absurd (M.xc y hy ▸ hy) hdX
  have hcold : L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY ∧ L.mem s3 (stA t) ≠ sched.TS_BLOCKED_ON_RECV :=
    ⟨M.tnr, fun e => M.tnb (Or.inr (Or.inl e))⟩
  refine WP.spec_mono (WP.spec_and (ipc.reply_push.snd hA a t hd i cd M.blk M.vr M.sym hxc (Or.inr M.tnb) M.ht
      M.tq M.tr M.ta M.ti hcold hiR hi0 hiz M.hdT M.hdt dq dr da M.di M.tA M.rv)
    (ipc.reply_push.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) hA s3 a t hd i cd q hxc
      (Or.inr M.tnb) hB hX hS hSg M.ht M.tq M.tr M.ta M.ti hcold hiR hi0 hiz M.hdT M.tA M.rv)) ?_
  rintro ⟨s4, a4⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨T4, b4, st4, sc4⟩, fk⟩ := hh
  have e4 : L.mem s4 (stA hd) = sched.TS_INACTIVE := (st4 hd M.hdT M.hdt).trans (M.inact hdX)
  have hX4 := b4.2.2.1
  refine ⟨∅, T4.mono fun q hq => ?_, b4, fun y hy => absurd hy (Set.notMem_empty _),
    Or.inr (by rw [e4]; exact not_blocked_inactive),
    hX4.noref hdta (by rw [e4]; exact inactive_ne.1) (by rw [e4]; exact inactive_ne.2),
    by rw [e4]; exact inactive_ne.1, fun h0 => ?_, fk⟩
  · rcases hq with e | e | e | e | hq
    · rw [e]; exact M.eI hi
    · rw [e]; exact M.eT
    · rw [e]; exact M.eD
    · rw [e]; exact M.eS
    · exact M.eB q hq
  · rcases sc4 with e | e
    · rw [e] at h0 ⊢; exact M.dA h0
    · rw [e] at h0 ⊢; exact M.tA h0

/-- **The sender inactive** (a call without reply object or grant; module docstring). -/
theorem sched.set_thread_state.rcvI (M : RcvM st H Cs Ac E X3 t hd i s3) (a : A) :
    (do
      let s5 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
      ok (s5, a)) ⦃ r => RcvP st H Cs Ac E hd s3 r.1 ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id M.blk
  have hdta := q.tcbs hd M.hdT
  have hnt : ∀ r ∈ H.replies, L.mem s3 (rTcbA r) ≠ t :=
    hX.noref (q.tcbs t M.ht) M.tnr (fun e => M.tnb (Or.inr (Or.inl e)))
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.snd t _ M.blk M.vr M.sym M.ht M.tnr)
    (sts_all s3 t _ Q R q hB hX hS hSg M.ht not_blocked_inactive inactive_ne (Or.inr M.tnb) hnt
      ⟨fun c hc' p hp hm => absurd hm (q.notQ M.ht M.tq hc' hp), fun c hc' hm => absurd hm (q.notR M.ht M.tr hc'),
        fun e' => absurd e' M.ta⟩))
    (sched.set_thread_state.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s3 t _ q M.ht))
    fun s4 hh => ?_
  obtain ⟨⟨⟨T4, -⟩, h4, hB4, hX4, hS4, hSg4, -, k4⟩, fk⟩ := hh
  refine (WP.spec_ok _).2 ⟨{y | y ∈ X3 ∧ y ≠ t}, T4.mono fun q e => by rw [e]; exact M.eT,
    ⟨⟨Q, R, h4⟩, hB4, hX4, hS4, hSg4⟩, fun y hy => M.xc y hy.1, ?_, fun r hr => ?_,
    by rw [k4.stf M.hdT M.hdt]; exact M.nbr, fun h0 => by rw [k4.scf M.hdT] at h0 ⊢; exact M.dA h0, fk.d⟩
  · rcases M.x with hm | hnb
    · exact Or.inl ⟨hm, M.hdt⟩
    · exact Or.inr (by rw [k4.stf M.hdT M.hdt]; exact hnb)
  · rcases k4.rtcb r hr with e' | ⟨-, e'⟩
    · rw [e']; exact M.nd r hr
    · rw [e']; exact fun e2 => hdta.ne0 (by rw [← e2]; rfl)

set_option maxHeartbeats 2000000 in
/-- **The non-call donation** (module docstring): when the receiver has no SC, the sender's. -/
theorem schedcontext.donate.rcv (hA : P0.ArchTotal ar) (M : RcvM st H Cs Ac E X3 t hd i s3) (a : A)
    (hcd : L.mem s3 (scA t) ≠ 0#u64) :
    (do
      let i2 ← obj.Tcb.sc st hd s3
      if i2 = 0#u64 then do
          let i3 ← obj.Tcb.sc st t s3
          schedcontext.donate st ar s3 a i3 hd
        else ok (s3, a)) ⦃ r => RcvP st H Cs Ac E hd s3 r.1 ⦄ := by
  step with obj.Tcb.sc.spec as ⟨i2, ei2⟩
  split
  · rename_i hi2
    step with obj.Tcb.sc.spec as ⟨i3, ei3⟩
    obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id M.blk
    have hdta := q.tcbs hd M.hdT
    obtain ⟨dq, dr, da⟩ := blocked_out q M.hdT M.nrun
    obtain ⟨hiS, hitc, -⟩ := hX.2.2.bound t M.ht hcd
    rw [ei3]
    refine WP.spec_mono (WP.spec_and (WP.spec_and (schedcontext.donate.ipc hA s3 a _ hd t Q R q hB hX hS hSg M.ht
        rfl hcd ⟨M.tq, M.tr, M.ta⟩ M.ti M.hdT (by rw [← ei2, hi2]) dq dr da M.hdt (M.tA hcd) M.di M.rv)
      (schedcontext.donate.snd hA a t hd M.blk M.vr M.sym M.ht hcd M.tq M.tr M.ti M.hdT M.di M.rv))
      (schedcontext.donate.kwI (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) hA s3 a _ hd q hX.1
        hSg.sub (XInv.dbg hX) (hX.2.2.core _ hiS) hiS M.hdT (fun _ => by rw [hitc]; exact ⟨M.ht, M.tq, M.tr⟩)
        M.rv)) ?_
    rintro ⟨s4, a4⟩ hh
    simp only [WP.uncurry'_pair] at hh ⊢
    obtain ⟨⟨⟨b4, st4, rp4, sd4⟩, T4⟩, fk⟩ := hh
    have hX4 := b4.2.2.1
    refine ⟨X3, T4.mono fun q hq => ?_, b4, M.xc, ?_, ?_, by rw [st4 hd M.hdT]; exact M.nbr,
      fun _ => by rw [sd4]; exact M.tA hcd, fk⟩
    · rcases hq with e | e | e | hq
      · rw [e]; exact M.eD
      · rw [e]; exact M.eS
      · rw [e]; exact M.eT
      · exact M.eB q hq
    · rcases M.x with hm | hnb
      · exact Or.inl hm
      · exact Or.inr (by rw [st4 hd M.hdT]; exact hnb)
    · by_cases hm : hd ∈ X3
      · exact hX4.noref0 hdta (by rw [rp4 hd M.hdT]; exact M.z hm)
      · have e' : L.mem s4 (stA hd) = sched.TS_INACTIVE := (st4 hd M.hdT).trans (M.inact hm)
        exact hX4.noref hdta (by rw [e']; exact inactive_ne.1) (by rw [e']; exact inactive_ne.2)
  · exact rcv_ok M a

/-- **The end of the branch** (MdbSendD's `send_tail.snd` with QueueIpcFoot's `send_tail.foot` at `Es = ∅`). -/
theorem endpoint.send_tail.rcv {s4 : S} (a1 : A) (hP : RcvP st H Cs Ac E hd s3 s4) (hdT : hd ∈ H.tcbs) (hE : E hd) :
    (do
      let s5 ← sched.set_thread_state st s4 hd sched.TS_RUNNING
      let s6 ← endpoint.unblock_sporadic st s5 hd
      let s7 ← sched.possible_switch_to st s6 hd
      ok (s7, a1)) ⦃ s' _ => SndT st H Cs E s3 s' ∧ (BK s') ∧ FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s3 s' ⦄ := by
  obtain ⟨X, T4, h4, hXc, hx, hnr, hbr, hdA, f4⟩ := hP
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h4
  refine WP.spec_mono (WP.spec_and (endpoint.send_tail.snd a1 hd h4 T4.vr T4.sym hdT hE hXc hx hnr hbr hdA)
    (send_tail.foot (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s4 a1 hd Q R q hB hX hS hSg hdT hXc hx
      hnr hdA)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨T', b'⟩, f'⟩ := hh
  exact ⟨T4.trans T', b', f4.trans f'.d⟩

end arm

/-! ## The top -/

set_option maxHeartbeats 4000000 in
/-- **`send_ipc` on a receiving endpoint keeps `SysL ∧ SymL`** (module docstring; QueueIpc's `send_ipc.ipc`,
receive branch): the dequeue, the transfer, the reply unlinked from the receiver, the caller arm, the tail; the
tail's `SndT` from the post-transfer state closed by `SndT.dmd` (`p = 0`) and `SysL.dfMDO`. -/
theorem endpoint.send_ipc.recvL (hA : P0.ArchTotal ar) {Rp Nt : Set U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S} (a : A) (blocking do_call : Bool) (badge : U64)
    (can_grant can_grant_reply can_donate : Bool) (t e : U64)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (hTS : TcbSlotsOS H.tcbs OS) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep)
    (hst : L.epState s e = 2#u64) (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k)
    (hc : CanBlock st H.tcbs Ac s t) (hrun : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hdon : can_donate = true → L.mem s (scA t) ≠ 0#u64) (hRV : RunVcpuInv st H.tcbs s) :
    endpoint.send_ipc st ar s a blocking do_call badge can_grant can_grant_reply can_donate t e
      ⦃ s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ∧ (BK s') ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, -, -, -⟩ := id h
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
  rintro s1 ⟨B1, Y1, b1, P1, -, f1, ea1, -, ei1⟩
  refine WP.spec_bind (ipc.do_ipc_transfer.xjX hA a P1 hSA hTS B1 Y1 b1 ht hdT) fun s2 J => ?_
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
    exact ⟨B7, Y7, b7⟩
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

end ST
end R
end W7

end

end Fl4ProofsA64.P1
