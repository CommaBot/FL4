/-
P1 (aarch64, gen 121): **IPC part 3, first half — `send_ipc`'s receive branch up to `reply_unlink`** (gen-121 ruling
item 1, on gen 120's `XJX`).

The receive branch is `ep_dequeue` → `do_ipc_transfer` → `reply_unlink` → (call / fault: `reply_push` or the caller
`INACTIVE`; otherwise the optional donation) → the receiver `RUNNING` → `unblock_sporadic` → `possible_switch_to`.
Its `SysL ∧ SymL` proof is cut in three:

* **The dequeue as a `DMD e` step** (`e` the endpoint, named by the invoked slot): **`endpoint.ep_dequeue.sysL`** —
  QueueCancel's `ep_dequeue.inv` / `.foot` (the queue invariant with the receiver `hd` excluded), MdbLiveN's
  `LvF.of_dq` (no liveness word), the endpoint states monotone by MdbLiveN's **`epS_monoX`** (gen 121, `epS_mono`
  between `BlkOKX` states, proof moved there, `epS_mono` its corollary); then MdbDfM's `SysL.dfMD`. The post keeps
  `SysPlace` (so the transfer can start) and `BlkOKX {hd}`.
* **The transfer**: MdbXferL's `ipc.do_ipc_transfer.xjX` with `Xq = {hd}` (`SysL ∧ SymL ∧ BlkOKX {hd}`, no liveness
  word written).
* **The tail as one `DMD 0` step from the post-transfer state `s0`** (no endpoint word is written after the dequeue,
  so no object is exempt: `p = 0`, `H 0 = none`): the tail's steps are accumulated in **`SndT E s0 s`** (record: a
  `K8.FootD` footprint, the liveness words of the objects off `E` kept (`LvK`), `ValidReplies` and `SymL` at `s`, the
  idle thread and its `SC` word kept), closed by **`SndT.dmd`** (`E` holds only objects live at `s0` — the receiver,
  its reply, the caller, their SCs —, the endpoint states monotone) and MdbDfM's **`SysL.dfMDO`** (gen 121:
  `SysL.dfMDX` from `HeapOK` / `OSOK` alone, proof moved there, `SysL.dfMDX` its corollary — the post-transfer state
  carries no `SlotTy`). The liveness of the receiver and its reply drops at `reply_unlink` and returns at
  `reply_push` / `RUNNING`; measured from `s0` (where both are live) the tail is monotone.
  **`DMD.ofKX`**: MdbSigL's `DMD.ofK` from a `BlkOKX` start.
* Steps here: **`ipc.reply_unlink.snd`** (`reply_unlink i hd` of the receiver's reply: `ValidReplies` by `RKeep.same`
  — the reply was not on a stack, its thread being blocked on receive —, `SymL` by `DbgS.lv` / `YieldS.lv`, the
  footprint by QueueFoot8's `K8.ipc.reply_unlink.kw8`, `BlkOKX` by QueueCancel's `reply_unlink.inv` and the `keepT`
  lemmas as in QueueIpcFoot's `send_ipc.footP`), **`SndT.refl`** / **`SndT.trans`** / **`SndT.mono`**.

Named premises: none. Case facts: none new (the tops of the next half take `hTS` and `ScApart` as MdbXferL's).
-/
import Fl4ProofsA64.P1.MdbXferL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "BX" Xq "," s => BlkOKX st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac Xq s

/-! ## A `DMD` step from a `BlkOKX` start -/

/-- MdbSigL's `DMD.ofK` from a `BlkOKX` state (the queue exclusion is not read). -/
theorem DMD.ofKX {Xq : Set U64} {p : U64} {E : U64 → Prop} {s s' : S} (h : BX Xq, s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (Y' : SymL st H Cs s') (VR' : ValidReplies st H s')
    (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s')
    (K : LvK st H.tcbs Cs H.replies H.scs H.ntfns E s s')
    (hE : ∀ q, E q → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) (M : EpM st H s s')
    (hi : L.idleW s' = L.idleW s) (hc : L.mem s' (scA (L.idleW s)) = L.mem s (scA (L.idleW s))) :
    DMD st H Cs p s s' := by
  have hX := h.2.2.1
  refine ⟨f, LvM.ofNzXL (NzX.ofLvK (K.mono hE) (fun e he _ => M.1 e he) (fun n hn _ => M.2 n hn)) Y Y'
    ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩ h0, hi, by rw [hi]; exact hc, VR', Y'⟩

/-! ## The tail accumulator -/

/-- **`send_ipc`'s tail from `s0`** (module docstring). -/
structure SndT (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (E : U64 → Prop) (s0 s : S) :
    Prop where
  w : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s0 s
  k : LvK st H.tcbs Cs H.replies H.scs H.ntfns E s0 s
  vr : ValidReplies st H s
  sym : SymL st H Cs s
  idle : L.idleW s = L.idleW s0
  isc : L.mem s (scA (L.idleW s0)) = L.mem s0 (scA (L.idleW s0))

theorem SndT.refl (E : U64 → Prop) {s : S} (VR : ValidReplies st H s) (Y : SymL st H Cs s) : SndT st H Cs E s s :=
  ⟨WritesIn.refl _ _, LvK.refl _ _, VR, Y, rfl, rfl⟩

theorem SndT.mono {E E' : U64 → Prop} {s0 s : S} (h : SndT st H Cs E s0 s) (hE : ∀ q, E q → E' q) :
    SndT st H Cs E' s0 s :=
  ⟨h.w, h.k.mono hE, h.vr, h.sym, h.idle, h.isc⟩

/-- A tail from `s0` to `s1`, then a step from `s1` keeping the idle thread. -/
theorem SndT.trans {E : U64 → Prop} {s0 s1 s2 : S} (h1 : SndT st H Cs E s0 s1) (h2 : SndT st H Cs E s1 s2) :
    SndT st H Cs E s0 s2 :=
  ⟨K8.FootD.trans h1.w h2.w, h1.k.trans h2.k, h2.vr, h2.sym, h2.idle.trans h1.idle,
    by rw [← h1.idle]; exact h2.isc.trans (by rw [h1.idle]; exact h1.isc)⟩

/-- **Closing the tail**: a `DMD p` step from `s0` (module docstring). -/
theorem SndT.dmd {Xq : Set U64} {p : U64} {E : U64 → Prop} {s0 s : S} (h : BX Xq, s0) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s0) (T : SndT st H Cs E s0 s) (hE : ∀ q, E q → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s0 q)
    (M : EpM st H s0 s) : DMD st H Cs p s0 s :=
  DMD.ofKX h h0 Y T.sym T.vr T.w T.k hE M T.idle T.isc

/-! ## The dequeue -/

set_option maxHeartbeats 2000000 in
/-- **The dequeue of a receiving endpoint's head is a `DMD e` step keeping `SysL ∧ SymL`** (module docstring); the
receiver `hd` stays blocked on receive, with every TCB field off the endpoint-queue links kept. -/
theorem endpoint.ep_dequeue.sysL {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot e : U64}
    {s : S} (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (h : BK s) (hSA : ScApart H.scs H.scBits OS)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hH : H e = some .ep) (hst : L.epState s e = 2#u64)
    (hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s x) e k) :
    endpoint.ep_dequeue st s e (L.epQ s e).head ⦃ s1 =>
      SysL st H Cs OS ia ie s1 ∧ SymL st H Cs s1 ∧ (BX {y | y ∈ (∅ : Set U64) ∨ y = (L.epQ s e).head}, s1) ∧
      SysPlace st H Cs H.frame Rp Nt OS s1 extra slot ∧ DMD st H Cs e s s1 ∧
      (∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3496 → K.val ≠ 3504 →
        L.mem s1 (wa y K) = L.mem s (wa y K)) ∧
      L.actionW s1 = L.actionW s ∧ L.curW s1 = L.curW s ∧ L.idleW s1 = L.idleW s ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hT := q.tcbs
  obtain ⟨hdT, hbe, -, hds⟩ := ep_head q hH (Or.inr rfl) hst
  have hds := hds rfl
  set hd := (L.epQ s e).head with hhd
  have hbl : Blocked (L.mem s (stA hd)) := by rw [hds]; exact Or.inr (Or.inl rfl)
  obtain ⟨xs, hE, hq, -, -, -⟩ := eps_list q (Or.inl hH)
  have hmem : hd ∈ xs := by
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil fun e' => (hT hd hdT).ne0 (by
      have e0 := (hq.empty_iff hT).2 e'
      rw [← hhd] at e0
      rw [e0]; rfl)
    have hy : y = hd := by rw [hhd, hq.head]; rfl
    rw [← hy]; exact List.mem_cons_self
  have hdq := endpoint.ep_dequeue.inv s hd Q R q hdT (by simp) hbl
  rw [hbe] at hdq
  refine WP.spec_mono (WP.spec_and hdq (endpoint.ep_dequeue.foot s e hd xs hT hE hq hmem)) ?_
  rintro s1 ⟨⟨h1, f1, o1, n1, k1, c1, nc1⟩, w1⟩
  have tm1 : TmFr st H.tcbs Cs H.ntfns s s1 := TmFr.mk0 ⟨k1,
    fun y hy K a b c => f1 y hy K (by omega) c (by omega) (by omega),
    fun c hc o ho => nc1 c hc o (by omega) (by omega), fun n' hn' => o1 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩
  obtain ⟨hB1, hX1, hS1, hSg1, ea1, ec1, ei1⟩ := frame_bx q hB hX hS hSg f1 o1 n1 k1 tm1
  have b1 : BX {y | y ∈ (∅ : Set U64) ∨ y = hd}, s1 := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  have g1 := LvF.of_dq C k1 c1 n1 nc1 f1 o1
  have VR := B.vr
  have M : EpM st H s s1 := epS_monoX h b1 fun y hy hb => by
    have es : L.mem s1 (stA y) = L.mem s (stA y) := by
      rw [stA_eq, f1 y hy _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]
    exact ⟨es, by rw [blockA_eq, f1 y hy _ (by simp) (by simp) (by simp) (by simp)], Set.notMem_empty _⟩
  have f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s1 :=
    WritesIn.mono w1 fun b hb => Or.inl (hb.kw8 hq.mem (show e ∈ EH H from Or.inl hH))
  have d : DMD st H Cs e s s1 := DMD.ofNoneE h B.ly.h0 Y VR f g1 M
  have k : OSKeep st OS s s1 := OSKeep.of_kwd7 P.os q hSg.sub hSA (fun _ he => he) (K8.FootD.to7 d.w)
  obtain ⟨B1, Y1⟩ := SysL.dfMDX P h hSA hp B d
  exact ⟨B1, Y1, b1, P.keepO k k1, d, f1, ea1, ec1, ei1⟩

/-! ## `reply_unlink` of the receiver's reply -/

set_option maxHeartbeats 2000000 in
/-- **`reply_unlink i hd` of a receiver blocked on receive** (module docstring): a tail step over `{i, hd}`, the
queue invariant with `hd` out of the exclusion, `hd` inactive and `i` forgetting it. -/
theorem ipc.reply_unlink.snd {Xq : Set U64} {s : S} {i hd : U64} (h : BX Xq, s) (VR : ValidReplies st H s)
    (Y : SymL st H Cs s) (hi : i ∈ H.replies) (hdT : hd ∈ H.tcbs) (hdX : hd ∈ Xq)
    (hti : L.mem s (rTcbA i) = hd) (hri : L.mem s (replyA hd) = i)
    (hrecv : L.mem s (stA hd) = sched.TS_BLOCKED_ON_RECV) :
    ipc.reply_unlink st s i hd ⦃ s' => SndT st H Cs (fun q => q = i ∨ q = hd) s s' ∧
      (BX {y | y ∈ Xq ∧ y ≠ hd}, s') ∧ L.mem s' (stA hd) = sched.TS_INACTIVE ∧ L.mem s' (rTcbA i) = 0#u64 ∧
      KeepT st H.tcbs Cs H.replies H.scs H.ntfns hd s s' ⦄ := by
  have C := LvC.of_blkX h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hz : DbgTz st H.tcbs Cs s := XInv.dbg hX
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  have hnr : L.mem s (stA hd) ≠ sched.TS_BLOCKED_ON_REPLY := by
    rw [hrecv]; exact blocked_ne_reply (Or.inr (Or.inl rfl))
  refine WP.spec_mono (WP.spec_and (WP.spec_and (ipc.reply_unlink.lvv C i hd hi hdT)
    (ipc.reply_unlink.inv s i hd Q R q hdT hX.1 hSg.sub hi hti
      (by rw [hrecv]; exact blocked_not_runnable (Or.inr (Or.inl rfl))) (Or.inl hdX)))
    (K8.ipc.reply_unlink.kw8 (Es := ∅) s i hd q hX hSg.sub hi hdT)) ?_
  rintro s' ⟨⟨⟨g, -, -⟩, h', e', k', z'⟩, f⟩
  have hclr : ∀ r ∈ H.replies, L.mem s (rTcbA r) = hd → L.mem s' (rTcbA r) = 0#u64 := by
    intro r hr er
    obtain ⟨-, -, b2, -⟩ := hX.2.1.back r hr (by rw [er]; exact fun e0 => (q.tcbs hd hdT).ne0 (by rw [e0]; rfl))
    rw [er, hri] at b2; rw [← b2]; exact z'
  have bork : BorK st H.tcbs s s' := BorK.of_lvS g fun y k hk =>
    hk.elim (fun e => (e : False).elim) fun e => by rw [e.1]; exact hnr
  have vr : ValidReplies st H s' := VR.tr (RKeep.same hX.2.1.toReplyInv0
    (fun c hc => g.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY])
      fun hk => hk.elim (fun e => (e : False).elim) fun e => (e : False).elim)
    (fun r hr => g.r r hr _ (by unfold LvRO; simp [layout.reply.NEXT])
      fun hk => hk.elim (fun e => by have := e.2; simp [layout.reply.NEXT] at this) fun e => (e : False).elim)
    (fun r hr => g.r r hr _ (by unfold LvRO; simp [layout.reply.PREV])
      fun hk => hk.elim (fun e => by have := e.2; simp [layout.reply.PREV] at this) fun e => (e : False).elim)
    fun r hr _ hb => by
      by_cases hr' : r = i
      · subst hr'
        have := hb.blk
        rw [hti] at this
        exact absurd this hnr
      · exact hb.keep hX.2.1.toReplyInv0 hr (g.r r hr _ (by unfold LvRO; simp [layout.reply.TCB])
          fun hk => hk.elim (fun e => hr' e.1) fun e => (e : False).elim) bork)
  refine ⟨⟨footD_es (K8.Foot.d f),
    LvK.ofLv g (fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => Or.inr e.1)
      (fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => (e : False).elim)
      (fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => (e : False).elim)
      (fun _ hk => hk.elim (fun e => Or.inl e.1) fun e => (e : False).elim),
    vr, ⟨Y.dbg.lv hz g fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => by rw [e.2]; decide,
      Y.yld.lv hX.2.2.yt g (fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => by rw [e.2]; decide)
        (fun _ _ hk => hk.elim (fun e => (e : False).elim) fun e => (e : False).elim)⟩,
    g.idle, g.t _ hI 3464#u64 (by unfold LvO; simp)
      fun hk => hk.elim (fun e => (e : False).elim) fun e => by have := e.2; simp at this⟩,
    ⟨⟨Q, R, h'⟩, hB.keepT q k' (by rw [e']; exact not_blocked_inactive) (by rw [e']; exact inactive_ne.1),
      hX.keepT k' (by rw [e']; exact inactive_ne) hclr, hS.keepT hX k',
      ⟨hSg.sub, fun b hb => by rw [k'.ksb]; exact hSg.ks b hb, fun o h1' h2' => by rw [k'.ksb]; exact hSg.ksΩ o h1' h2'⟩⟩,
    e', z', k'⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
