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
* Top: **`endpoint.send_ipc.recvL`** (the receiving endpoint: `send_ipc` keeps `SysL ∧ SymL ∧ BlkOK`); gen 151: moved
  to MdbSendE as a projection of MdbSendQ's `send_ipc.recvG` (statement unchanged; the body is `recvG`'s).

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

end ST
end R
end W7

end

end Fl4ProofsA64.P1
