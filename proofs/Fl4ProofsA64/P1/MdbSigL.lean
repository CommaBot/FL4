/-
P1 (aarch64, gen 116): **IPC part 1 — the Notification-cap send arm keeps `SysL ∧ SymL`** (coordinator ruling for
gen 116, item 1, within the Architect's IPC plan): the caller's restart, then `notification.send_signal`.

* **`DMD`** (MdbDfM, beside `DM`): MdbDfM's `DM` with the debug-list words in the footprint (`K8.FootD … (EH H)`):
  the SC donation's `migrate_tcb` moves the woken thread between debug lists. **`SysL.dfMD`** (MdbDfM): a `DMD p`
  step keeps `SysL ∧ SymL`; `SysL.dfM` is now its corollary (proof only). `DM.toDMD`, `DMD.trans`, `dbgw_hw`.
* Builders: **`DMD.ofK`** (a `K8.FootD` step, the liveness words of the objects off `E` kept, `E` the signalled
  notification, null or live, `EpM`); **`DMD.ofNone`** (a step writing no liveness word, no endpoint word).
* Steps: `LvF.wrE` (an endpoint / notification state word), **`K8.Foot.ofQ`** (QueueFoot's `Foot` with the TCB
  words off `K8.KW` kept is a `K8.Foot`; for `schedcontext.resume`, by RunVcpuKeep's `schedcontext.resume.fld`),
  **`sig.badge`** (the badge register), **`sig.donate`** (`maybe_donate_sched_context`: MdbLiveR's
  `schedcontext.donate.don` — `DonK`, `DbgS`, `LvK` —, QueueFoot8's `K8.schedcontext.donate.kw8`, then
  `schedcontext.resume` by `LvF.of_fr`), **`sig.switch`**, **`sig.unblock`**, the tail **`sig.tail`** (QueueSignal's
  `signal_tail` with `DMD`), the wakes **`sig.wakeR`** (a bound thread blocked on receive: MdbLiveT's
  `ipc.cancel_ipc.lv`, then `TS_RUNNING`) and **`sig.wakeN`** (the first waiter: `ntfn_dequeue`, then `TS_RUNNING`),
  **`sig.active`** (`set_active`, then `kick_guest` = MdbDfM's `remote_tcb_stall` frame), **`sig.badgeOr`**.
* **`notification.send_signal.dmd`**: `send_signal n` is a `DMD n` step (the AArch64 report branch is dead:
  QueueSignal's `vcpu.signal_completes.never`).
* Tops: **`syscall.decode_invocation.ntfn_sysL`** (the Notification arm with the send right; error leaf
  otherwise), **`DecArmLD6`** (`DecArmLD5` ∨ a Notification cap) / **`syscall.decode_invocation.armLD6`** (`armLD5`
  byte-identical).

Named premises: none new. The [J] **`RunVcpuInv`** of QueueSignal's `send_signal.tinv` (`hRV`: a blocked thread
runs no VCPU, so the donation's `migrate_tcb` moves no VCPU) is taken at the decode state (`ntfn_sysL`, `armLD6`).
Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbEptRL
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
variable {A : Type _} {ar : machine.Arch A}

/-! ## Building a `DMD` step -/

/-- **A `DMD p` step from the liveness words of the objects off `E` kept** (`E` holds `p`, null or live objects),
the endpoint / notification states monotone. -/
theorem DMD.ofK {p : U64} {E : U64 → Prop} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (Y' : SymL st H Cs s') (VR' : ValidReplies st H s')
    (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s')
    (K : LvK st H.tcbs Cs H.replies H.scs H.ntfns E s s')
    (hE : ∀ q, E q → q = p ∨ q = 0#u64 ∨ LiveQ st H Cs s q) (M : EpM st H s s')
    (hi : L.idleW s' = L.idleW s) (hc : L.mem s' (scA (L.idleW s)) = L.mem s (scA (L.idleW s))) :
    DMD st H Cs p s s' := by
  have hX := h.2.2.1
  refine ⟨f, LvM.ofNzXL (NzX.ofLvK (K.mono hE) (fun e he _ => M.1 e he) (fun n hn _ => M.2 n hn)) Y Y'
    ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩ h0, hi, by rw [hi]; exact hc, VR', Y'⟩

/-- **A step writing no liveness word is a `DMD p` step**, the endpoint / notification states monotone. -/
theorem DMD.ofNoneE {p : U64} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s')
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') (M : EpM st H s s') : DMD st H Cs p s s' := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  have Y' : SymL st H Cs s' := ⟨Y.dbg.lv hz g (fun _ _ e => (e : False).elim),
    Y.yld.lv hX.2.2.yt g (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)⟩
  exact DMD.ofK (E := fun _ => False) h h0 Y Y' (ValidReplies.lv VR hX.2.1 g (fun _ _ e => (e : False).elim)
      (fun _ _ e => e) (fun t ht e => by rw [stA_eq, g.t t ht 3328#u64 (by unfold LvO; simp) id, ← stA_eq]; exact e))
    f (LvK.ofLv g (fun _ _ e => e) (fun _ _ e => e) (fun _ _ e => e) (fun _ e => e)) (fun _ e => e.elim) M g.idle
    (g.t _ hI 3464#u64 (by unfold LvO; simp) id)

/-- A `K8.FootD` footprint with no endpoint inside the one with the heap's endpoints. -/
theorem footD_es {s s' : S} (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s') :
    K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s' :=
  WritesIn.mono f fun _ hb => hb.imp kw8_es id

/-- **A step writing no liveness word and no endpoint word is a `DMD p` step.** -/
theorem DMD.ofNone {p : U64} {s s' : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (f : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits ∅ s s')
    (g : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s s') : DMD st H Cs p s s' :=
  DMD.ofNoneE h h0 Y VR (footD_es f) g (EpM.ofK (ep_kept_kwd h f))

theorem DMD.refl (p : U64) {s : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) : DMD st H Cs p s s :=
  DMD.ofNone h h0 Y VR (WritesIn.refl _ _) (LvF.refl _ _)

/-! ## Single writes -/

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **An endpoint / notification state word written** writes no liveness word. -/
theorem LvF.wrE {s : S} {e v : U64} (h : BK s) (he : H e = some .ep ∨ H e = some .ntfn) :
    LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s (L.wr s (epTSA e) v) := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, hQ⟩, -⟩ := h
  have hT := hQ.tcbs
  obtain ⟨E, EQ, hE⟩ := hQ.eps
  have heE : e ∈ E := (hE.2.2.2.2.2.2.2.1 e).2 he
  obtain ⟨hP, hon, -⟩ := hE.1 e heE
  have hv := epTSA_val hP
  have ha : Aligned (epTSA e) := (ep_aligned hP).2
  refine LvF.of_dq C (L.ksb_wr _ _ _) (L.cpu_wr _ _ _) (fun o ho h8 => ?_) (fun c hc o ho h8 => ?_)
    (fun y hy K hK h8 _ _ => ?_) (fun b hm => ?_)
  · rw [L.cpu_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
    refine L.mem_wr_ne ha (nodeAt_aligned (C.nodes _ C.cur) ho h8) fun h1 => ?_
    rw [hv, nodeAt_val (C.nodes _ C.cur) ho] at h1
    rcases hon.1 _ C.cur with g | g <;> omega
  · refine L.mem_wr_ne ha (nodeAt_aligned (C.nodes c hc) ho h8) fun h1 => ?_
    rw [hv, nodeAt_val (C.nodes c hc) ho] at h1
    rcases hon.1 c hc with g | g <;> omega
  · refine L.mem_wr_ne ha (field_aligned (hT y hy) hK h8) fun h1 => ?_
    rw [hv, field_val (hT y hy) hK] at h1
    rcases hP.disj y hy with g | g <;> omega
  · refine L.mem_wr_ne ha (C.om b hm).1 fun h1 => ?_
    rw [hv] at h1
    rcases hE.2.2.1 e heE _ hm with g | g <;> omega

/-- **A notification's `BADGE` word written** is a `DMD p` step. -/
theorem ntfn_badge.dmd {p n v : U64} {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (hn : n ∈ H.ntfns) :
    DMD st H Cs p s (L.wr s (ntfnBdA n) v) ∧ BK (L.wr s (ntfnBdA n) v) := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hb : ntfnBdA n ∈ H.frame := (hX.1.ntB n hn).1
  have hm : ntfnBdA n ∈ H.omega := h.2.2.2.2.sub _ hb
  refine ⟨DMD.ofNone h h0 Y VR (K8.Foot.d (K8.foot_wr (C.om _ hm).1 (K8.kw_sg hb)))
    ((LvF.wrN C hn (o0 := layout.ntfn.BADGE) (by simp [layout.ntfn.BADGE]) hm (j := 16)
      (by simp [layout.ntfn.BADGE])).junk (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)
      (fun _ _ e => by rw [e.2]; unfold LvNO; decide) (fun _ _ e => (e : False).elim)), ?_⟩
  exact (ntfn_badge_all h hn).1

/-- **The `BADGE` register of a thread written** is a `DMD p` step. -/
theorem reg_badge.dmd {p t v : U64} {s : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) :
    DMD st H Cs p s (L.wr s (wa t 256#u64) v) := by
  have C := LvC.of_blk h
  exact DMD.ofNone h h0 Y VR (K8.Foot.d (K8.foot_field C.tcb ht (by simp) (by simp) (by simp) (by simp)))
    ((LvF.wrT C ht (K0 := 256#u64) (by simp) (by simp) (j := 256) (by simp)).junk
      (fun _ _ e => by rw [e.2]; unfold LvO; decide) (fun _ _ e => (e : False).elim)
      (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim))

/-- **`kick_guest t`** (`remote_tcb_stall`) is a `DMD p` step. -/
theorem notification.kick_guest.dmd (hA : P0.ArchTotal ar) (p : U64) {s : S} (a : A) (t : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) :
    notification.kick_guest st ar s a t ⦃ s' _ => DMD st H Cs p s s' ⦄ := by
  unfold notification.kick_guest
  refine WP.spec_mono (WP.spec_and (K8.smp.remote_tcb_stall.blk hA s a t h) (smp.remote_tcb_stall.lv hA s a t h)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨-, f, -⟩, -, g⟩ := hh
  exact DMD.ofNone h h0 Y VR (K8.Foot.d f) g

/-- **`set_active n`** (the state word `ACTIVE`, then the badge) on a notification that is not waiting is a
`DMD p` step. -/
theorem notification.set_active.dmd {p n badge : U64} {s : S} (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (hn : n ∈ H.ntfns) (hH : H n = some .ntfn)
    (hst : L.epState s n ≠ 1#u64) :
    notification.set_active st s n badge ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  unfold notification.set_active
  refine WP.spec_bind (obj.Ntfn.set_state.val s n _) fun s1 e1 => ?_
  subst e1
  obtain ⟨h1, hB1, hX1, hS1, hSg1, fl1, -⟩ :=
    ntfn_state_all (w := obj.NTFN_ACTIVE) q hB hX hS hSg hH hst (Or.inr ntfn_active_and)
  have b1 : BK _ := ⟨⟨Q, R, h1⟩, hB1, hX1, hS1, hSg1⟩
  obtain ⟨E, EQ, hEW⟩ := q.eps
  obtain ⟨hE, -, -⟩ := hEW.1 n ((hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hH))
  have M : EpM st H s _ := epS_mono h b1 fun y hy _ =>
    ⟨by rw [stA_eq, fl1 y hy _ (by simp) (by simp) (by simp) (by simp), ← stA_eq],
      by rw [blockA_eq, fl1 y hy _ (by simp) (by simp) (by simp) (by simp)]⟩
  have d1 : DMD st H Cs p s _ := DMD.ofNoneE h h0 Y VR
    (K8.Foot.d (K8.foot_wr (ep_aligned hE).2 (K8.kw_ep (show n ∈ EH H from Or.inr hH) (Or.inr rfl))))
    (LvF.wrE h (Or.inr hH)) M
  refine WP.spec_mono (obj.Ntfn.set_badge.wr _ n badge) fun s2 e2 => ?_
  subst e2
  obtain ⟨d2, b2⟩ := ntfn_badge.dmd (p := p) (v := badge) b1 h0 d1.sym d1.vr hn
  exact ⟨d1.trans d2, b2⟩

/-- **`possible_switch_to t`** is a `DMD p` step. -/
theorem sched.possible_switch_to.dmd (p : U64) {s : S} (t : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) (hrun : Runnable (L.mem s (stA t)))
    (hta : L.mem s (scA t) ≠ 0#u64 → L.mem s (scA t) ∈ Ac) :
    sched.possible_switch_to st s t ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (sched.possible_switch_to.sch s t Q R q hB hSg ht hrun hta)
    (K8.sched.possible_switch_to.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s t q ht)) ?_
  rintro s' ⟨⟨p', -, -⟩, f⟩
  exact ⟨DMD.ofNone h h0 Y VR (K8.Foot.d f) (LvF.of_fr C p'.fr),
    ⟨p'.inv, p'.bnd, hX.fr p'.fr, hS.fr p'.fr, hSg.fr p'.fr⟩⟩

/-- **`unblock_sporadic t`** is a `DMD p` step. -/
theorem notification.unblock_sporadic.dmd (p : U64) {s : S} (t : U64) (h : BK s) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) :
    notification.unblock_sporadic st s t ⦃ s' => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  refine WP.spec_mono (WP.spec_and (endpoint.unblock_sporadic.all s t q hB hX hS hSg ht)
    (WP.spec_and (notification.unblock_sporadic.lv s t C q hX hS ht)
      (K8.notification.unblock_sporadic.kw8 (Es := ∅) s t q hX hS ht))) ?_
  rintro s' ⟨⟨q', hB', hX', hS', hSg', -⟩, g, f⟩
  exact ⟨DMD.ofNone h h0 Y VR (K8.Foot.d f) g, ⟨⟨Q, R, q'⟩, hB', hX', hS', hSg'⟩⟩

/-- A family of posts of one program, at once. -/
theorem spec_all {α ι : Type _} {m : Result α} {P : ι → α → Prop} (h0 : m ⦃ fun _ => True ⦄)
    (h : ∀ i, m ⦃ P i ⦄) : m ⦃ fun r => ∀ i, P i r ⦄ := by
  revert h0 h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

/-- **QueueFoot's `Foot` with the TCB words off `K8.KW` kept is a `K8.Foot`.** -/
theorem K8.Foot.ofQ {T Sg Scs Es : Set U64} {Z : U64 → Nat} {s s' : S} (hT : TcbPlaced T)
    (f : Foot st T Cs Sg Scs Z Es s s')
    (hk : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672) → L.mem s' (wa y K) = L.mem s (wa y K)) :
    K8.Foot st T Cs Sg Scs Z Es s s' := by
  refine ⟨f.1, f.2.1, fun b hb hn => ?_⟩
  by_cases hq : KW st T Cs Sg Scs Z Es s b
  · rcases hq with ⟨y, hy, K, h1, h2, h3, h4, rfl⟩ | h | h | h | h
    · have e := field_val (hT y hy) h2
      have hal := (hT y hy).align
      have h8 : K.val % 8 = 0 := by unfold Aligned at hb; omega
      by_cases hK : K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672
      · exact hk y hy K h2 h8 hK
      · exact absurd (Or.inl ⟨y, hy, K, by omega, h2, h3, ⟨h4, by omega, by omega, by omega⟩, rfl⟩) hn
    · exact absurd (Or.inr (Or.inl h)) hn
    · exact absurd (Or.inr (Or.inr (Or.inl h))) hn
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) hn
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr h)))) hn
  · exact f.2.2 b hb hq

/-- **`resume sc`** is a `DMD p` step (QueueRestart's `schedcontext.resume.all`, the footprint by `K8.Foot.ofQ`). -/
theorem schedcontext.resume.dmd (hA : P0.ArchTotal ar) (p : U64) {s : S} (a : A) (sc : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s)
    (hsc : sc ≠ 0#u64 → L.mem s (scTcbA sc) ≠ 0#u64 →
      L.mem s (scTcbA sc) ∈ H.tcbs ∧ OutsideObjs st H.tcbs Cs s (scCoreA sc) ∧ L.mem s (scCoreA sc) ∈ Cs ∧
        L.actionW s ≠ L.mem s (scTcbA sc)) :
    schedcontext.resume st ar s a sc ⦃ s' _ => DMD st H Cs p s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have F := spec_all (P := fun (K : {K : U64 // K.val < 4096 ∧ K.val % 8 = 0 ∧
      (K.val < 224 ∨ K.val = 3512 ∨ K.val = 3664 ∨ K.val = 3672)}) (r : S × A) =>
      ∀ y ∈ H.tcbs, L.mem r.1 (wa y K.1) = L.mem s (wa y K.1))
    (WP.spec_mono (schedcontext.resume.all hA s a sc Q R q hB hX hSg hS hsc) fun _ _ => trivial)
    fun K => WP.spec_mono (schedcontext.resume.fld hA s a sc Q R q hsc K.2.1 K.2.2.1 (by omega) (by omega))
      fun r hr => by obtain ⟨_, _⟩ := r; exact hr
  refine WP.spec_mono (WP.spec_and (WP.spec_and (schedcontext.resume.all hA s a sc Q R q hB hX hSg hS hsc)
    (schedcontext.resume.kw (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) hA s a sc Q R q hsc)) F) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨⟨Q', R', q', hB', hX', hSg', f5⟩, f⟩, k⟩ := hh
  refine ⟨DMD.ofNone h h0 Y VR (K8.Foot.d (K8.Foot.ofQ C.tcb f fun y hy K h1 h2 h3 => k ⟨K, h1, h2, h3⟩ y hy))
    (LvF.of_fr C f5), ⟨⟨Q', R', q'⟩, hB', hX', hS.fr f5, hSg'⟩⟩

/-- `ValidReplies` across what a donation keeps (MdbLiveR's `DonK`). -/
theorem ValidReplies.donK {s s' : S} (VR : ValidReplies st H s) (hRI : ReplyInv st H.tcbs H.replies H.scs s)
    (k : DonK st H.tcbs H.replies H.scs s s') : ValidReplies st H s' :=
  VR.tr (RKeep.same hRI.toReplyInv0 k.rep (fun r hr => k.rp r hr _ (by unfold LvRO; simp [layout.reply.NEXT]))
    (fun r hr => k.rp r hr _ (by unfold LvRO; simp [layout.reply.PREV]))
    fun r hr _ hb => hb.keep hRI.toReplyInv0 hr (k.rp r hr _ (by unfold LvRO; simp [layout.reply.TCB]))
      fun y hy e => by rw [k.sts y hy]; exact e)

/-- The donation of an unbound SC keeps the idle thread's `SC` word (QueueIpc's `donate_tail.frame` /
`donW_keeps`, as RunVcpuKeep's `schedcontext.donate.rv0`). -/
theorem schedcontext.donate.isc (hA : P0.ArchTotal ar) {s : S} (a : A) (sc dst : U64) (h : BK s)
    (hsc : sc ∈ H.scs) (hdst : dst ∈ H.tcbs) (htc0 : L.mem s (scTcbA sc) = 0#u64)
    (hrv : L.mem s (runVcpuA dst) = 0#u64) (hdi : L.idleW s ≠ dst) :
    schedcontext.donate st ar s a sc dst ⦃ s' _ => L.mem s' (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) ⦄ := by
  obtain ⟨⟨Q, R, q⟩, -, hX, -, hSg⟩ := h
  have hm : scTcbA sc ∈ H.omega := hSg.sub _ (hX.1.fixW sc hsc).1
  have hI : L.idleW s ∈ H.tcbs := q.idleT
  unfold schedcontext.donate
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · try simp only [Aeneas.Std.bind_ok]
    refine WP.spec_mono (donate_tail.frame hA s a sc dst q (XInv.dbg hX) hX.1 hSg.sub hsc hdst (hX.2.2.core sc hsc)
      hrv) fun r hr => ?_
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at hr ⊢
    rw [scA_eq]
    exact (donW_keeps q.tcbs q.nodes q.cur (q.omega _ hm) hdst hr.1).2.2.2.2 _ hI _ (by simp) (by simp) (by simp)
      (by simp) fun e => absurd e hdi
  · rename_i hb; exfalso; exact hb (by rw [eb, ei, htc0]; rfl)

set_option maxHeartbeats 2000000 in
/-- **`maybe_donate_sched_context t n`** is a `DMD n` step: the donation of `n`'s SC (MdbLiveR's
`schedcontext.donate.don`; `t`, the SC — named back by `n` — and the debug-list members are live), then `resume`. -/
theorem notification.maybe_donate_sched_context.dmd (hA : P0.ArchTotal ar) {s : S} (a : A) (t n : U64) (h : BK s)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) (ht : t ∈ H.tcbs) (hn : n ∈ H.ntfns) (hH : H n = some .ntfn)
    (htq : (L.mem s (inqA t) &&& sched.Q_QUEUED) = 0#u64) (htr : (L.mem s (inqA t) &&& sched.Q_RELEASE) = 0#u64)
    (hta' : L.actionW s ≠ t) (hti : L.idleW s ≠ t) (hlv : L.mem s (stA t) ≠ sched.TS_INACTIVE)
    (hns : L.mem s (ntfnScA n) ≠ 0#u64 → L.mem s (scTcbA (L.mem s (ntfnScA n))) = 0#u64 →
      L.mem s (scA t) = 0#u64 → L.mem s (ntfnScA n) ∈ H.scs ∧ L.mem s (scCoreA (L.mem s (ntfnScA n))) ∈ Cs ∧
        (Sch st s t → L.mem s (ntfnScA n) ∈ Ac))
    (hrv : L.mem s (runVcpuA t) = 0#u64) :
    notification.maybe_donate_sched_context st ar s a t n ⦃ s' _ => DMD st H Cs n s s' ∧ BK s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hz : DbgTz st H.tcbs Cs s := XInv.dbg hX
  have ok0 : (ok (s, a) : Result (S × A)) ⦃ s' _ => DMD st H Cs n s s' ∧ BK s' ⦄ :=
    (WP.spec_ok _).2 ⟨DMD.refl n h h0 Y VR, h⟩
  unfold notification.maybe_donate_sched_context
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  split
  · rename_i hi
    step with obj.Ntfn.sc.val as ⟨i1, ei1⟩
    step with obj.Sc.is_null.spec as ⟨b, eb⟩
    split
    · exact ok0
    rename_i hb
    have hi10 : i1 ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    step with obj.Sc.tcb.spec as ⟨i2, ei2⟩
    split
    · rename_i hi2
      have htc0 : L.mem s (scTcbA i1) = 0#u64 := by rw [← ei2, hi2]
      obtain ⟨hS1, hcore1, hin1⟩ := hns (by rw [← ei1]; exact hi10) (by rw [← ei1]; exact htc0) (by rw [← ei, hi])
      rw [← ei1] at hS1 hin1 hcore1
      have hnb : L.mem s (scNtfnA i1) = n := by
        rw [ei1]; exact (hX.2.2.nsc n hn (by rw [← ei1]; exact hi10)).2
      have P : DonP st H.tcbs Cs H.omega H.frame H i1 t s :=
        ⟨⟨Q, R, q⟩, hSg, fun e => absurd htc0 e, hcore1, hrv, Y.dbg, hz⟩
      refine WP.spec_bind (WP.spec_and (WP.spec_and (schedcontext.donate.unbound hA s a i1 t Q R q hB hX hS hSg ht
        htq htr hS1 hi10 htc0 hcore1 hin1 (by rw [← ei, hi]) hti hrv)
        (schedcontext.donate.don C hA a i1 t P hS1 ht))
        (WP.spec_and (K8.schedcontext.donate.kw8 (Es := ∅) hA s a i1 t h hS1 ht hrv)
          (schedcontext.donate.isc hA a i1 t h hS1 ht htc0 hrv hti))) ?_
      rintro ⟨s4, a4⟩ hh
      simp only [WP.uncurry'_pair] at hh
      try simp only [WP.uncurry'_pair]
      obtain ⟨⟨⟨⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩, -, -, -, sc4, tc4, ea4⟩, dk, D4, -, K4⟩, f4, i4⟩ := hh
      have d4 : DMD st H Cs n s s4 := DMD.ofK h h0 Y ⟨D4, YieldS.yk Y.yld hX.2.2.yt dk.toYKeep⟩
        (VR.donK hX.2.1 dk) (footD_es f4) K4 (fun x hx => ?_) (EpM.ofK (ep_kept_kwd h f4)) dk.idle i4
      · refine WP.spec_mono (schedcontext.resume.dmd hA n a4 i1 ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ h0 d4.sym d4.vr
          fun _ _ => ?_) fun r hr => ?_
        · obtain ⟨-, -, hc4⟩ := hX4.2.2.bound t ht (by rw [sc4]; exact hi10)
          rw [sc4] at hc4
          rw [tc4]
          exact ⟨ht, h4.omega _ ((objs_omega hX4.1 hSg4.sub).2 i1 hS1).2.1, hc4, by rw [ea4]; exact hta'⟩
        · obtain ⟨s5, a5⟩ := r
          simp only [WP.uncurry'_pair] at hr ⊢
          exact ⟨d4.trans hr.1, hr.2⟩
      · rcases hx with e | e | e | hq
        · subst e; exact Or.inr (Or.inr (LiveQ.tcb ht (Or.inl hlv)))
        · subst e
          refine Or.inr (Or.inr (LiveQ.sc hS1 (Or.inr (Or.inr (Or.inl ?_)))))
          rw [hnb]; exact ne0_of_heap h0 hH
        · exact Or.inr (Or.inl (e.trans htc0))
        · by_cases q0 : x = 0#u64
          · exact Or.inr (Or.inl q0)
          · exact Or.inr (Or.inr (LiveW.q (Or.inl ⟨DbgIT.mem hz hq q0, Or.inr (Or.inr (Or.inr hq))⟩)))
    · exact ok0
  · exact ok0

set_option maxHeartbeats 2000000 in
/-- **The end of `send_signal` on a woken thread `dst`** (running, in no ready or release queue, not the switch-to
candidate) is a `DMD n` step (QueueSignal's `signal_tail` with the frame): the badge, the SC donation, the possible
switch and the sporadic unblock. -/
theorem sig.tail (hA : P0.ArchTotal ar) (s2 : S) (a1 : A) (dst n badge : U64) (h2 : BK s2) (h0 : H 0#u64 = none)
    (Y : SymL st H Cs s2) (VR : ValidReplies st H s2) (hd : dst ∈ H.tcbs) (hn : n ∈ H.ntfns) (hH : H n = some .ntfn)
    (dq : (L.mem s2 (inqA dst) &&& sched.Q_QUEUED) = 0#u64) (dr : (L.mem s2 (inqA dst) &&& sched.Q_RELEASE) = 0#u64)
    (da : L.actionW s2 ≠ dst) (di : L.idleW s2 ≠ dst) (hrun : L.mem s2 (stA dst) = sched.TS_RUNNING)
    (hrv : L.mem s2 (runVcpuA dst) = 0#u64) :
    (do
      let s3 ← obj.Tcb.set_reg st dst s2 layout.reg.BADGE badge
      let (s4, a2) ← notification.maybe_donate_sched_context st ar s3 a1 dst n
      let b1 ← sched.is_schedulable st s4 dst
      let s5 ← if b1 then sched.possible_switch_to st s4 dst else ok s4
      let s6 ← notification.unblock_sporadic st s5 dst
      ok (s6, a2)) ⦃ s' _ => DMD st H Cs n s2 s' ∧ BK s' ⦄ := by
  obtain ⟨⟨Q, R, q2⟩, hB2, hX2, hS2, hSg2⟩ := id h2
  have hT := q2.tcbs
  have hta := hT dst hd
  refine WP.spec_bind (obj.Tcb.set_reg.badge s2 dst badge hta) fun s3 e3 => ?_
  subst e3
  obtain ⟨h3, hB3, hX3, hS3, hSg3⟩ := badge_all (v := badge) q2 hB2 hX2 hS2 hSg2 hd
  have b3 : BK (L.wr s2 (wa dst 256#u64) badge) := ⟨⟨Q, R, h3⟩, hB3, hX3, hS3, hSg3⟩
  have d3 : DMD st H Cs n s2 _ := reg_badge.dmd (v := badge) h2 h0 Y VR hd
  -- the badge register is the only word written
  have kf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 256 →
      L.mem (L.wr s2 (wa dst 256#u64) badge) (wa dst K) = L.mem s2 (wa dst K) := fun K hK h8 hK' =>
    L.mem_wr_ne (field_aligned hta (by simp) (by simp)) (field_aligned hta hK h8)
      (fun e => field_ne (K1 := 256#u64) (K2 := K) hta hta (by simp) hK (fun _ e' => hK' (by rw [← e']; rfl))
        (UScalar.eq_of_val_eq e))
  have iq3 := kf 3592#u64 (by simp) (by simp) (by simp)
  have sc3 := kf 3464#u64 (by simp) (by simp) (by simp)
  have ea3 : L.actionW (L.wr s2 (wa dst 256#u64) badge) = L.actionW s2 :=
    act_wr_field (q2.nodes _ q2.cur) hd hta rfl (by simp) (by simp)
  have hsA3 : L.mem (L.wr s2 (wa dst 256#u64) badge) (scA dst) = 0#u64 →
      ¬ Sch st (L.wr s2 (wa dst 256#u64) badge) dst := fun e0 hS => by
    rw [scA_eq, sc3, ← scA_eq] at e0
    rcases Sch.wr_field q2 hd (by simp) (by simp) (by simp) hd hS with e | e | e | e | ⟨e1, e2⟩ | e
    · exact e dq
    · exact e dr
    · exact da e
    · exact di e
    · exact hB2.resume e1 (by rw [e2]; exact e0)
    · rw [hrun] at e; rcases e with hb | hb
      · exact not_blocked_running hb
      · exact running_ne.1 hb
  refine WP.spec_bind (notification.maybe_donate_sched_context.dmd hA a1 dst n b3 h0 d3.sym d3.vr hd hn hH
    (by rw [inqA_eq, iq3, ← inqA_eq]; exact dq) (by rw [inqA_eq, iq3, ← inqA_eq]; exact dr)
    (by rw [ea3]; exact da) (by rw [d3.idle]; exact di)
    (by rw [stA_eq, kf 3328#u64 (by simp) (by simp) (by simp), ← stA_eq, hrun]; exact runnable_ne_inactive runnable_running)
    (ntfn_sc_ok hX3 hn hsA3)
    (by rw [show runVcpuA dst = wa dst 3672#u64 from rfl, kf 3672#u64 (by simp) (by simp) (by simp)]; exact hrv)) ?_
  rintro ⟨s4, a2⟩ ⟨d4, b4⟩
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨Q4, R4, h4⟩, hB4, hX4, hS4, hSg4⟩ := id b4
  step with sched.is_schedulable.spec' as ⟨b1, hb1⟩
  refine WP.spec_bind (Pₘ := fun s5 => DMD st H Cs n s4 s5 ∧ BK s5) ?_ ?_
  · split
    · rename_i hb
      exact sched.possible_switch_to.dmd n dst b4 h0 d4.sym d4.vr hd (hb1 hb).1
        (fun _ => (hS4.act _ (hX4.2.2.bound dst hd (hb1 hb).2.1).1).2 (hb1 hb).2.2.2)
    · exact (WP.spec_ok _).2 ⟨DMD.refl n b4 h0 d4.sym d4.vr, b4⟩
  rintro s5 ⟨d5, b5⟩
  refine WP.spec_bind (notification.unblock_sporadic.dmd n dst b5 h0 d5.sym d5.vr hd) fun s6 ⟨d6, b6⟩ => ?_
  exact (WP.spec_ok _).2 ⟨d3.trans (d4.trans (d5.trans d6)), b6⟩

set_option maxHeartbeats 2000000 in
/-- **A woken thread set `TS_RUNNING`** after a step `s → s1` writing only `STATE` / SC `REPLY` / reply liveness
words of objects of `E`: `s → s2` is a `DMD n` step once the endpoint states are monotone, `t` live at `s`. -/
theorem sig.run {X : LvX} {E : U64 → Prop} {n t : U64} {X1 : Set U64} {Q : U64 → U64 → List U64}
    {R : U64 → List U64} {s s1 : S} (h : BK s) (h0 : H 0#u64 = none)
    (C1 : LvC st H.tcbs Cs H.omega H.frame H.replies H.scs H.ntfns H.scBits s1)
    (q1 : SchedQueuesInvX st H.tcbs Cs H.omega H X1 s1 Q R) (hRI1 : ReplyInv st H.tcbs H.replies H.scs s1)
    (Y : SymL st H Cs s) (V1 : ValidReplies st H s1) (ht : t ∈ H.tcbs)
    (g1 : LvF st H.tcbs Cs H.replies H.scs H.ntfns X s s1) (hXt : ∀ y k, X.t y k → k = 3328)
    (hXc : ∀ c k, X.c c k → k = 32) (K1 : LvK st H.tcbs Cs H.replies H.scs H.ntfns E s s1)
    (f1 : K8.FootD st H.tcbs Cs H.frame H.scs H.scBits (EH H) s s1)
    (hE : ∀ q, E q → q = n ∨ q = 0#u64 ∨ LiveQ st H Cs s q) (hlt : LiveQ st H Cs s t)
    (nr1 : L.mem s1 (stA t) ≠ sched.TS_BLOCKED_ON_REPLY) :
    sched.set_thread_state st s1 t sched.TS_RUNNING ⦃ s2 => (EpM st H s s2 → DMD st H Cs n s s2) ∧
      L.mem s2 (stA t) = sched.TS_RUNNING ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := XInv.dbg hX
  have hI : L.idleW s ∈ H.tcbs := h.1.choose_spec.choose_spec.idleT
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.lvv C1 t _ ht)
    (K8.sched.set_thread_state.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s1 t _ q1 ht))
    fun s2 ⟨⟨g2, e2⟩, f2⟩ => ⟨fun M => ?_, e2⟩
  have g12 := g1.trans g2
  have kt : ∀ y k, (X.u (LvX.tc t 3328)).t y k → k = 3328 := fun y k hk => hk.elim (hXt y k) And.right
  have kc : ∀ c k, (X.u (LvX.tc t 3328)).c c k → k = 32 := fun c k hk => hk.elim (hXc c k) False.elim
  have Y2 : SymL st H Cs s2 := ⟨Y.dbg.lv hz g12 fun y k hk => by rw [kt y k hk]; decide,
    Y.yld.lv hX.2.2.yt g12 (fun y k hk => by rw [kt y k hk]; decide) (fun c k hk => by rw [kc c k hk]; decide)⟩
  exact DMD.ofK (E := fun q => E q ∨ q = t) h h0 Y Y2
    (ValidReplies.lv V1 hRI1 g2 (fun _ _ e => (e : False).elim) (fun _ _ e => e)
      (BorK.of_eq t nr1 fun z hz hzt => by
        rw [stA_eq]; exact g2.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1))
    (K8.FootD.trans f1 (footD_es (K8.Foot.d f2)))
    ((K1.mono fun _ e => Or.inl e).trans (LvK.ofLv g2 (fun _ _ e => Or.inr e.1) (fun _ _ e => (e : False).elim)
      (fun _ _ e => (e : False).elim) (fun _ e => (e : False).elim)))
    (fun q hq => hq.elim (hE q) fun e => by subst e; exact Or.inr (Or.inr hlt)) M g12.idle
    (g12.t _ hI 3464#u64 (by unfold LvO; simp) fun hk => by have := kt _ _ hk; simp at this)

set_option maxHeartbeats 4000000 in
/-- **`send_signal n` is a `DMD n` step** (module docstring; the branches of QueueSignal's `send_signal.tinv`), a
blocked thread running no VCPU (`hRV`, the [J] `RunVcpuInv` at blocked threads). -/
theorem notification.send_signal.dmd (hA : P0.ArchTotal ar) {s : S} (a : A) (n badge : U64) (h : BK s)
    (hn : n ∈ H.ntfns) (hH : H n = some .ntfn) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s)
    (hRV : ∀ y ∈ H.tcbs, Blocked (L.mem s (stA y)) → L.mem s (runVcpuA y) = 0#u64) :
    notification.send_signal st ar s a n badge ⦃ s' _ => DMD st H Cs n s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, q⟩, hB, hX, hS, hSg⟩ := id h
  have hNb := hX.2.2.ntb
  have hT := q.tcbs
  unfold notification.send_signal
  step with obj.Ntfn.state.spec as ⟨v, hv⟩
  refine sig_if _ _ _ _ (fun hidl => ?_) (fun hnidl => ?_)
  · -- an idle notification
    have hst0 : L.epState s n ≠ 1#u64 := by rw [← hv, hidl]; unfold obj.NTFN_IDLE; decide
    have sa := notification.set_active.dmd (p := n) (badge := badge) h h0 Y VR hn hH hst0
    step with obj.Ntfn.bound_tcb.val as ⟨i, ei⟩
    step with obj.Tcb.is_null.spec as ⟨b, eb⟩
    have OLD : (do
        let s1 ← notification.set_active st s n badge
        if b = true then ok (s1, a)
        else do
          let i2 ← obj.Tcb.state st i s1
          if i2 = sched.TS_RUNNING_VM then notification.kick_guest st ar s1 a i else ok (s1, a))
        ⦃ s' _ => DMD st H Cs n s s' ⦄ := by
      refine WP.spec_bind sa fun s1 ⟨d1, b1⟩ => ?_
      refine sig_if _ _ _ _ (fun _ => (WP.spec_ok _).2 d1) (fun _ => ?_)
      step with obj.Tcb.state.spec
      refine sig_if _ _ _ _ (fun _ => ?_) (fun _ => (WP.spec_ok _).2 d1)
      exact WP.spec_mono (notification.kick_guest.dmd hA n a i b1 h0 d1.sym d1.vr) fun r hr => by
        obtain ⟨_, _⟩ := r; exact d1.trans hr
    by_cases hb : b = true
    · rw [if_pos hb, if_pos hb]
      refine WP.spec_bind sa fun s1 d1 => ?_
      rw [if_pos hb]
      exact (WP.spec_ok _).2 d1.1
    rw [if_neg hb]
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    have hiT : i ∈ H.tcbs := by
      rcases hNb n hn with e | e
      · rw [← ei] at e; exact absurd e hi0
      · rw [← ei] at e; exact e
    have hta := hT i hiT
    step with obj.Tcb.state.spec as ⟨i1, ei1⟩
    refine sig_if _ _ _ _ (fun hrecv => ?_) (fun hnrecv => ?_)
    · have hst : L.mem s (stA i) = sched.TS_BLOCKED_ON_RECV := by rw [← ei1, hrecv]
      have hbl : Blocked (L.mem s (stA i)) := by rw [hst]; exact Or.inr (Or.inl rfl)
      obtain ⟨dq, dr, da⟩ := blocked_out q hiT (not_runnable_of_blocked hbl)
      refine WP.spec_bind (WP.spec_and (WP.spec_and (ipc.cancel_ipc.all s a i Q R q hiT hB hX hSg.sub)
        (ipc.cancel_ipc.lv a i h hiT h0 VR)) (WP.spec_and (ipc.cancel_ipc.stbm s a i h hiT)
          (K8.ipc.cancel_ipc.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) s a i q hiT hX.1 hSg.sub
            (fun e => absurd e (by rw [hst]; exact blocked_ne_reply (Or.inr (Or.inl rfl))))
            (fun _ h0' => (hX.2.1.recv i hiT hst h0').1)))) ?_
      rintro ⟨s1, a1⟩ hh
      simp only [WP.uncurry'_pair] at hh
      try simp only [WP.uncurry'_pair]
      obtain ⟨⟨⟨h1, -, -, nb1, nr1, -, k1, -⟩, g1, V1, K1⟩, ⟨B1, m1⟩, f1⟩ := hh
      have hli : LiveQ st H Cs s i := LiveQ.tcb hiT (Or.inl (by rw [hst]; exact inactive_ne.2.symm))
      refine WP.spec_bind (WP.spec_and (sig.run (n := n) h h0 (LvC.of_blk B1) h1 B1.2.2.1.2.1 Y V1 hiT g1
        (fun _ _ e => e) (fun _ _ e => e) K1 (K8.Foot.d f1) (fun x hx => (canE_live h hiT h0 Y.yld (Or.inl hx)).elim
          (fun e => Or.inr (Or.inr (e ▸ hli))) Or.inr) hli nr1)
        (sts_all s1 i _ Q R h1 B1.2.1 B1.2.2.1 B1.2.2.2.1 B1.2.2.2.2 hiT not_blocked_running running_ne
          (Or.inr nb1) (B1.2.2.1.noref hta nr1 (fun e => nb1 (by rw [e]; exact Or.inr (Or.inl rfl))))
          ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩)) ?_
      rintro s2 ⟨⟨d2', e2⟩, h2, hB2, hX2, hS2, hSg2, -, k2⟩
      have b2 : BK s2 := ⟨⟨Q, R, h2.congrX empty_congr⟩, hB2, hX2, hS2, hSg2⟩
      have d2 := d2' (epS_mono h b2 fun y hy hb => by
        have hyt : y ≠ i := fun e => by subst e; rw [e2] at hb; exact not_blocked_running hb
        have es : L.mem s2 (stA y) = L.mem s1 (stA y) := k2.stf hy hyt
        have eb : L.mem s2 (blockA y) = L.mem s1 (blockA y) := by
          rw [blockA_eq]; exact k2.fld y hy _ (by simp) (by simp) (by simp) (by simp) (fun e => absurd e hyt)
        obtain ⟨m1s, m1b⟩ := m1.blk y hy (by rw [← es]; exact hb)
        exact ⟨es.trans m1s, eb.trans m1b⟩)
      have da2 : L.actionW s2 ≠ i := by
        rcases k2.act with e | e
        · rw [e]
          rcases k1.act with e' | e'
          · rw [e']; exact da
          · rw [e']; exact fun e' => notT_small hT (by simp) (e' ▸ hiT)
        · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hiT)
      refine WP.spec_mono (sig.tail hA s2 a1 i n badge b2 h0 d2.sym d2.vr hiT hn hH
        (by rw [k2.inqf hiT, k1.inqf hiT]; exact dq) (by rw [k2.inqf hiT, k1.inqf hiT]; exact dr) da2
        (fun e => hB.idleNB (by rw [← k1.idleW, ← k2.idleW, e]; exact Or.inl hbl)) e2
        (((k2.fld i hiT 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)).trans
          (k1.fld i hiT 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩))).trans
          (hRV i hiT hbl))) ?_
      rintro ⟨s', a'⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      exact d2.trans hh.1
    · -- not receiving: the report branch is dead on AArch64, else active (and kicked)
      rw [if_neg hb]
      refine sig_if _ _ _ _ (fun hvm => ?_) (fun _ => OLD)
      refine WP.spec_bind (vcpu.signal_completes.never_spec s i) fun b1 hb1 => ?_
      refine sig_if _ _ _ _ (fun hb1t => by simp [hb1] at hb1t) (fun _ => OLD)
  · split
    · -- a waiting notification: its first waiter
      rename_i hwait
      have hst1 : L.epState s n = 1#u64 := by rw [← hv, hwait]; unfold obj.NTFN_WAITING; rfl
      obtain ⟨hdT, hbe, hds⟩ := ntfn_head q hH hst1
      step with notification.get_queue.spec as ⟨qq, eq⟩
      subst eq
      set hd := (L.epQ s n).head with hhd
      have hta := hT hd hdT
      have hbl : Blocked (L.mem s (stA hd)) := by rw [hds]; exact Or.inr (Or.inr rfl)
      obtain ⟨dq, dr, da⟩ := blocked_out q hdT (not_runnable_of_blocked hbl)
      obtain ⟨xs, hE, hq, hm, -, -⟩ := eps_list q (Or.inr hH)
      have hmem : hd ∈ xs := by
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil fun e => (hT hd hdT).ne0 (by
          have e0 := (hq.empty_iff hT).2 e
          rw [← hhd] at e0
          rw [e0]; rfl)
        have hy : y = hd := by rw [hhd, hq.head]; rfl
        rw [← hy]; exact List.mem_cons_self
      have hdq := notification.ntfn_dequeue.inv s hd Q R q hdT (by simp) hbl
      rw [hbe] at hdq
      refine WP.spec_bind (WP.spec_and hdq (notification.ntfn_dequeue.foot s n hd xs hT hE hq hmem)) ?_
      rintro s1 ⟨⟨h1, f1, o1, n1, k1, c1, nc1⟩, w1⟩
      have tm1 : TmFr st H.tcbs Cs H.ntfns s s1 := TmFr.mk0 ⟨k1,
        fun y hy K a b c => f1 y hy K (by omega) c (by omega) (by omega),
        fun c hc o ho => nc1 c hc o (by omega) (by omega), fun n' hn' => o1 _ (hSg.sub _ (hX.1.ntB n' hn').2)⟩
      obtain ⟨hB1, hX1, hS1, hSg1, ea1, -, ei1⟩ := frame_bx q hB hX hS hSg f1 o1 n1 k1 tm1
      have g1 := LvF.of_dq C k1 c1 n1 nc1 f1 o1
      have st1 : L.mem s1 (stA hd) = sched.TS_BLOCKED_ON_NTFN := by
        rw [stA_eq, f1 hd hdT _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hds
      have iq1 : L.mem s1 (inqA hd) = L.mem s (inqA hd) := by
        rw [inqA_eq]; exact f1 hd hdT _ (by simp) (by simp) (by simp) (by simp)
      have V1 : ValidReplies st H s1 := ValidReplies.lv VR hX.2.1 g1 (fun _ _ e => (e : False).elim)
        (fun _ _ e => e) (fun t ht e => by rw [stA_eq, g1.t t ht 3328#u64 (by unfold LvO; simp) id, ← stA_eq]; exact e)
      obtain ⟨-, -, r3, -, r6⟩ := ts_vals
      refine WP.spec_bind (WP.spec_and (sig.run (n := n) (E := fun _ => False) h h0 (C.of_lv g1) h1 hX1.2.1 Y V1 hdT g1
        (fun _ _ e => (e : False).elim) (fun _ _ e => (e : False).elim)
        (LvK.ofLv g1 (fun _ _ e => e) (fun _ _ e => e) (fun _ _ e => e) (fun _ e => e))
        (WritesIn.mono w1 fun b hb => Or.inl (hb.kw8 hq.mem (show n ∈ EH H from Or.inr hH)))
        (fun _ e => e.elim) (LiveQ.tcb hdT (Or.inl (by rw [hds]; exact blocked_ne_inactive (Or.inr (Or.inr rfl)))))
        (by rw [st1]; exact blocked_ne_reply (Or.inr (Or.inr rfl))))
        (sts_all s1 hd _ Q R h1 hB1 hX1 hS1 hSg1 hdT not_blocked_running running_ne (Or.inl (Or.inr rfl))
          (hX1.noref hta (by rw [st1]; exact blocked_ne_reply (Or.inr (Or.inr rfl))) (by rw [st1, r3, r6]; decide))
          ⟨fun _ _ _ _ _ => runnable_running, fun _ _ _ => runnable_running, fun _ => runnable_running⟩)) ?_
      rintro s2 ⟨⟨d2', e2⟩, h2, hB2, hX2, hS2, hSg2, -, k2⟩
      have b2 : BK s2 := ⟨⟨Q, R, h2.congrX empty_congr'⟩, hB2, hX2, hS2, hSg2⟩
      have d2 := d2' (epS_mono h b2 fun y hy hb => by
        have hyt : y ≠ hd := fun e => by subst e; rw [e2] at hb; exact not_blocked_running hb
        refine ⟨(k2.stf hy hyt).trans ?_, ?_⟩
        · rw [stA_eq, f1 y hy _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]
        · rw [blockA_eq, k2.fld y hy _ (by simp) (by simp) (by simp) (by simp) (fun e => absurd e hyt),
            f1 y hy _ (by simp) (by simp) (by simp) (by simp)])
      have da2 : L.actionW s2 ≠ hd := by
        rcases k2.act with e | e
        · rw [e, ea1]; exact da
        · rw [e]; exact fun e' => notT_small hT (by simp) (e' ▸ hdT)
      refine WP.spec_mono (sig.tail hA s2 a hd n badge b2 h0 d2.sym d2.vr hdT hn hH
        (by rw [k2.inqf hdT, iq1]; exact dq) (by rw [k2.inqf hdT, iq1]; exact dr) da2
        (fun e => hB.idleNB (by rw [← ei1, ← k2.idleW, e]; exact Or.inl hbl)) e2
        (((k2.fld hd hdT 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun _ => ⟨by simp, by simp⟩)).trans
          (f1 hd hdT 3672#u64 (by simp) (by simp) (by simp) (by simp))).trans (hRV hd hdT hbl))) ?_
      rintro ⟨s', a'⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      exact d2.trans hh.1
    · -- an active notification: the badges accumulate
      step with obj.Ntfn.badge.val as ⟨i, ei⟩
      simp only [lift, Aeneas.Std.bind_ok]
      refine WP.spec_bind (obj.Ntfn.set_badge.wr s n _) fun s1 e1 => ?_
      subst e1
      exact (WP.spec_ok _).2 (ntfn_badge.dmd h h0 Y VR hn).1

/-- An `ntfn` cap names its notification. -/
theorem names_ntfn {n b : U64} {sd rv : Bool} : NamesA (.Notification n b sd rv) n .ntfn := by
  have hp : physA (.Notification n b sd rv) = true := by
    have h := physA_eq (.Notification n b sd rv); simp only [objects.cap_is_physical] at h; exact (okinj h).symm
  have ep : ptrA (.Notification n b sd rv) = n := by
    have h := ptrA_eq (.Notification n b sd rv); simp only [capability.Cap.ptr] at h; exact (okinj h).symm
  refine ⟨⟨hp, rfl, rfl⟩, by rw [ep], ?_, by simp [kindA], by simp [KMatchA, kindA]⟩
  rw [ep]; have := Nat.one_le_two_pow (n := HKind.ntfn.bits); omega

/-! ## The decode tops -/

set_option maxHeartbeats 2000000 in
/-- **The Notification arm of `decode_invocation` keeps `SysL ∧ SymL`** (module docstring): with the send right the
caller's restart (MdbIrqC's `sched.set_thread_state.restartS`) and `send_signal` (`send_signal.dmd`, `SysL.dfMD`
with the invoked slot naming the notification); otherwise the error leaf. [J] `hRV` (QueueSignal's
`RunVcpuInv`). -/
theorem syscall.decode_invocation.ntfn_sysL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {n b : U64} {sd rv : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Notification n b sd rv) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hcap : obj.Slot.cap st slot s = ok (.Notification n b sd rv))
    (hRV : RunVcpuInv st H.tcbs s) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Notification n b sd rv) blk call don fp buf extra ⦃ r s' _ =>
      SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  obtain ⟨hn, hH⟩ := D.cap.1.2.1 n b sd rv rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartS D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨h1, k1, kb1, B1, Y1⟩, -, -, e1, kt1⟩
    have hRV1 : ∀ y ∈ H.tcbs, Blocked (L.mem s1 (stA y)) → L.mem s1 (runVcpuA y) = 0#u64 := fun y hy hb => by
      have hyc : y ≠ L.curW s := fun e => by subst e; rw [e1] at hb; exact not_blocked_restart hb
      rw [kt1.stf hy hyc] at hb
      rw [show runVcpuA y = wa y 3672#u64 from rfl,
        kt1.fld y hy 3672#u64 (by simp) (by simp) (by simp) (by simp) (fun e => absurd e hyc)]
      exact hRV.blocked hy hb
    have hp : ∀ k, H n = some k → ∃ x ∈ OS, NamesA (capA st s1 x) n k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ntfn⟩
    refine WP.spec_bind (notification.send_signal.dmd hA a n b h1 hn hH B.ly.h0 Y1 B1.vr hRV1) ?_
    rintro ⟨s2, a2⟩ d
    simp only [WP.uncurry'_pair] at d
    exact (WP.spec_ok _).2 (SysL.dfMD (P.keepO k1 kb1) h1.bxi hSA hp B1 d)
  · exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)

/-- (gen 116) The arms of `armLD5` and the Notification arm. -/
def DecArmLD6 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD5 cap lbl ∨ ∃ n b sd rv, cap = .Notification n b sd rv

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD6` arm** (module docstring): MdbEptRL's `armLD5`
on the `DecArmLD5` arms (`armLD5` byte-identical), the Notification arm by `ntfn_sysL` ([J] `hRV`). -/
theorem syscall.decode_invocation.armLD6 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Vc Ub Pt : Set U64} {K : capability.Cap → Prop}
    {Ty : S → Prop}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD6 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq → lbl = fl4_abi.label.IRQClearIRQHandler → irq.val < 5376)
    (hXE : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∉ EptS H.tcbs) (hRV : RunVcpuInv st H.tcbs s)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨n, b, sd, rv, rfl⟩
  · exact syscall.decode_invocation.armLD5 hA hM D P B Y hcap hfm hSA I a hc hrv hIB hIq hXE len blk call don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.ntfn_sysL hA D P B Y hSA hcap hRV a lbl len blk call don fp buf)
      fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
