/-
P1 (aarch64, gen 84): **the TCB finaliser's IPC and scheduling steps on the exact-word frames** (Architect ruling of
2026-11-28 19:15Z, item (b)), over MdbLiveF's `LvF`, MdbLiveR's reply-stack values and MdbLive's `ValidReplies`.

* **`ipc.cancel_ipc.lv`** (`ipc.rs` `cancel_ipc`, every arm): the coarse written set `FinRpX` (`STATE` words, SC
  `REPLY` words, reply words) and `ValidReplies` again — waiting to send (`ep_dequeue`, `TS_INACTIVE`) or on a
  notification (`cancel_signal`: `ntfn_dequeue`, `TS_INACTIVE`) through `LvF.of_dq` and `ValidReplies.lv`; waiting to
  receive through MdbLiveR's `ipc.cancel_ipc.lvR` / MdbLiveE's `ValidReplies.rnd`; blocked on reply through
  MdbLiveR's `ipc.reply_remove_tcb.lv` / `ValidReplies.remT`; otherwise only the fault word (`faults.clear_fault.lv`).
* **`sched.suspend.lv`** (`sched.rs` `suspend`, `t` running no VCPU as in QueueFinal's `sched.suspend.blk`): the
  written set **`SusX t y`** (`FinRpX`, `t`'s `YIELD_TO`, the yielded-to SC `y`'s `YIELD_FROM`), `ValidReplies`, `t`
  inactive, its `YIELD_TO` null and `y`'s `YIELD_FROM` null — `cancel_ipc` (`.lv` beside QueueObjs'
  `ipc.cancel_ipc.all` for the queues), the fault-IP copy (a register word, `LvF.junk`), `dequeue` /
  `release_remove` (`qfoot_keep`: `Fr`), MdbLiveF's `schedcontext.cancel_yield_to.lv`, `set_thread_state`.

* **The rest of the TCB finaliser** (`objects.rs` `finalise_cap_object`, `Thread` arm): `YieldS.kp` / **`YieldS.cut`**
  (the yield links after cutting one link: `complete_yield_to`, `cancel_yield_to`),
  **`notification.unbind_notification.lv`** (exact: the notification's `BOUND_TCB` word, the thread's `BOUND_NTFN`
  field, null), **`timer.remove.lv`** (`TmX`: every TCB's deadline word — QueueTimer's footprint `TW` names every
  TCB's timer fields, so the other threads' deadlines are not shown kept; no post reads them —, `t`'s deadline null
  by TimerRBRmv's `timer.remove.rb`), **`vcpu.detach.idle`** (no bound VCPU, no run in flight: nothing written),
  MdbLiveF's `schedcontext.unbind_tcb.lvv` / `complete_yield_to.lv` (`ScTX`), `sched.suspend.lv`, MdbLiveD's
  `objects.debug_remove.sym` with QueueIpc's `.frame` (`DbgW` words only). Tops **`fin_tcb.lv`** (`SymL`,
  `ValidReplies`, base and idle thread kept, `¬ LiveT t`) and **`fin_tcb.live`**: a final TCB cap's finalisation keeps
  `SymL ∧ ValidReplies ∧ A64Layout` and leaves the thread dead (cap slots through QueueFoot8T's `K8.fin_thread.blk`
  footprint, `OSKeep.of_kwd7`).

Named premises: none. Case facts: `sched.suspend.lv` takes QueueFinal's precondition that `t` runs no VCPU;
`fin_tcb.lv` / `fin_tcb.live` take QueueFoot8T's `K8.fin_thread.blk` preconditions — `hna` / `hidle` (the thread is
neither the switch-to candidate nor the idle thread), **`hv0`** (no bound VCPU) and **`hrv0`** (no `ARMVCPURun` in
flight) — so `vcpu.detach`'s unbind arm (`complete_run` of the VCPU's `RUN_CALLER`, `tc c 3328`, the
`SLOT_BUFFER` frame write) is not yet covered (gen 85). No existing statement changed.

(gen 85) **`finThrRest.lv`**: `fin_tcb.lv`'s text from `unbind_notification` on, from any state with no run in
flight; `fin_tcb.lv` (statement unchanged) is the stall, `vcpu.detach.idle` and `finThrRest.lv`. MdbLiveV uses it for
the bound-VCPU case (`fin_tcb.liveV`).
(gen 90, Architect ruling of 2026-11-28 22:29Z, item 1: the TCB finaliser's liveness monotonicity) New:
**`CanE`** (what `cancel_ipc t` writes liveness words of: `t`, its reply when waiting to receive / blocked on reply,
that reply's head SC), **`EpM`** (endpoint states monotone; `refl` / `trans` / **`ofK`** / **`ofFoot`**), `ep_kept`
(moved from MdbLiveM), **`LiveW`** (live by own words; **`LiveW.q`**), **`LvK.ofLvM`**, **`cancel_yield_to.ft`** (its
`Foot … ∅`), `ipc.cancel_ipc.stbm` (moved from MdbLiveP), **`FinE`**, **`DbgIT.mem`**. Posts strengthened in place
(conjuncts added, nothing removed): **`ipc.cancel_ipc.lv`** (`∧ LvK (CanE)`), **`sched.suspend.lv`** (`∧ LvK (CanE ∪
the yielded-to SC) ∧ EpM`: `cancel_ipc` by MdbLiveN's `epS_mono`, the later steps a `Foot … ∅`), **`finThrRest.lv`**
(`∧ LvK (FinE) ∧ EpM`: the timer by TimerRBRmv's `timer.remove.rb` — its footprint holds only armed keys of one
core's tree, so only threads live by their deadline —, `debug_remove` by MdbLiveR's `DbgK.of_rm` / `LvK.of_mig`).
-/
import Fl4ProofsA64.P1.MdbLiveR
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-- **`clear_fault t`** writes `t`'s fault word only: no liveness word. -/
theorem faults.clear_fault.lv {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (t : U64) (ht : t ∈ T) :
    faults.clear_fault st s t ⦃ s1 => LvF st T Cs Rp Scs Nt LvX.none s s1 ⦄ := by
  unfold faults.clear_fault
  refine WP.spec_mono (obj.Tcb.set_fault_type.spec s t _) fun s1 e1 => ?_
  subst e1
  exact (LvF.wrT C ht (K0 := 3376#u64) (by simp) (by simp) (j := 3376) (by simp)).junk
    (fun _ _ h => by rw [h.2]; unfold LvO; decide) (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)
    (fun _ _ h => False.elim h)

/-! ## (gen 90) What the TCB finaliser's steps keep for liveness monotonicity -/

/-- (gen 90) **The objects whose liveness words `cancel_ipc t` writes**: `t`, its reply when it waits to receive or
is blocked on reply, and the SC heading that reply's stack when it is blocked on reply. -/
def CanE (st : machine.Store S) [L : LawfulStore st] (s : S) (t q : U64) : Prop :=
  q = t ∨ ((L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV ∨ L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY) ∧
      q = L.mem s (replyA t)) ∨
    (L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY ∧ headBit (L.mem s (rNextA (L.mem s (replyA t)))) = true ∧
      q = L.mem s (rNextA (L.mem s (replyA t))) &&& ~~~1#u64)

/-- (gen 90) **Endpoint / notification states monotone**: a non-idle endpoint and a waiting notification after
were so before (MdbLiveN's `epS_mono`'s conclusion). -/
def EpM (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s s' : S) : Prop :=
  (∀ e, H e = some .ep → L.epState s' e ≠ 0#u64 → L.epState s e ≠ 0#u64) ∧
    (∀ n, H n = some .ntfn → L.epState s' n = 1#u64 → L.epState s n = 1#u64)

theorem EpM.refl (s : S) : EpM st H s s := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem EpM.trans {s1 s2 s3 : S} (h1 : EpM st H s1 s2) (h2 : EpM st H s2 s3) : EpM st H s1 s3 :=
  ⟨fun e he h => h1.1 e he (h2.1 e he h), fun n hn h => h1.2 n hn (h2.2 n hn h)⟩

/-- Kept endpoint / notification state words. -/
theorem EpM.ofK {s s' : S}
    (k : ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e)) : EpM st H s s' :=
  ⟨fun e he hs => by unfold LawfulStore.epState at hs ⊢; rwa [k e (Or.inl he)] at hs,
    fun n hn hs => by unfold LawfulStore.epState at hs ⊢; rwa [k n (Or.inr hn)] at hs⟩

/-- A `Foot … ∅` step keeps the endpoint words (QueueFoot's `Foot.epQ`). -/
theorem EpM.ofFoot {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (f : Foot st T Cs Sg Scs Z ∅ s s') :
    EpM st H s s' :=
  EpM.ofK fun e he => (f.epQ h.1.choose_spec.choose_spec h.2.2.1.1 h.2.2.2.2.sub he).2

/-- (gen 120) `ep_kept` from a `BlkOKX` state (its proof, moved). -/
theorem ep_keptX {Xq : Set U64} {B : U64 → Prop} {s s' : S} (h : BlkOKX st T Cs Ω H Sg Rp Scs Nt Z Ac Xq s) (w : WritesIn st s s' B)
    (hB : ∀ b, Aligned b → B b → b ∈ Ω ∨ (∃ t ∈ T, ∃ K : U64, K.val < 4096 ∧ b = wa t K) ∨
      (∃ c ∈ Cs, ∃ o : U64, o.val < 4288 ∧ ∃ s1 : S, L.ksb s1 = L.ksb s ∧ b = L.nodeAt s1 c o) ∨
      ∀ e, (H e = some .ep ∨ H e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val) :
    ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) := by
  obtain ⟨⟨Q, R, hQ⟩, -⟩ := h
  have hT := hQ.tcbs
  obtain ⟨E, EQ, hE⟩ := hQ.eps
  intro e he
  have heE : e ∈ E := (hE.2.2.2.2.2.2.2.1 e).2 he
  obtain ⟨hP, hon, -⟩ := hE.1 e heE
  have hv := epTSA_val hP
  have hal := hP.align
  have ha : Aligned (epTSA e) := by unfold Aligned; rw [hv]; omega
  refine w.mem_eq ha fun hb => ?_
  rcases hB _ ha hb with hm | ⟨t, ht, K, hK, e'⟩ | ⟨c, hc, o, ho, s1, e1, e'⟩ | hap
  · rcases hE.2.2.1 e heE _ hm with g | g <;> omega
  · have h1 := congrArg UScalar.val e'
    rw [hv, field_val (hT t ht) hK] at h1
    rcases hP.disj t ht with g | g <;> omega
  · rw [nodeAt_of_ksb e1] at e'
    have h1 := congrArg UScalar.val e'
    rw [hv, nodeAt_val (hQ.nodes c hc) ho] at h1
    rcases hon.1 c hc with g | g <;> omega
  · rcases hap e he with g | g <;> omega

/-- **A step writing words of `Ω`, TCB words, node words and words apart from every endpoint / notification keeps
the endpoint / notification state words** (module docstring). -/
theorem ep_kept {B : U64 → Prop} {s s' : S} (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (w : WritesIn st s s' B)
    (hB : ∀ b, Aligned b → B b → b ∈ Ω ∨ (∃ t ∈ T, ∃ K : U64, K.val < 4096 ∧ b = wa t K) ∨
      (∃ c ∈ Cs, ∃ o : U64, o.val < 4288 ∧ ∃ s1 : S, L.ksb s1 = L.ksb s ∧ b = L.nodeAt s1 c o) ∨
      ∀ e, (H e = some .ep ∨ H e = some .ntfn) → b.val + 8 ≤ e.val ∨ e.val + 16 ≤ b.val) :
    ∀ e, (H e = some .ep ∨ H e = some .ntfn) → L.mem s' (epTSA e) = L.mem s (epTSA e) :=
  ep_keptX h w hB

/-- (gen 90) **Live by own words**: MdbLive's `LiveQ` read off the TCB / SC / reply words alone (no endpoint or
notification state, no notification, no incoming yield link). -/
def LiveW (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s : S) (q : U64) : Prop :=
  (q ∈ H.tcbs ∧ (L.mem s (stA q) ≠ sched.TS_INACTIVE ∨ L.mem s (yieldA q) ≠ 0#u64 ∨ L.mem s (tdA q) ≠ 0#u64 ∨
      DbgIn st H Cs s q)) ∨
    (q ∈ H.scs ∧ (L.mem s (scTcbA q) ≠ 0#u64 ∨ L.mem s (scReplyA q) ≠ 0#u64 ∨
      L.mem s (scYieldFromA q) ≠ 0#u64)) ∨
    (q ∈ H.replies ∧ L.mem s (rTcbA q) ≠ 0#u64)

theorem LiveW.q {s : S} {q : U64} (h : LiveW st H Cs s q) : LiveQ st H Cs s q := by
  rcases h with ⟨hq, a | a | a | a⟩ | ⟨hq, a | a | a⟩ | ⟨hq, a⟩
  · exact LiveQ.tcb hq (Or.inl a)
  · exact LiveQ.tcb hq (Or.inr (Or.inr (Or.inr (Or.inl a))))
  · exact LiveQ.tcb hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
  · exact LiveQ.tcb hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
  · exact LiveQ.sc hq (Or.inl a)
  · exact LiveQ.sc hq (Or.inr (Or.inl a))
  · exact LiveQ.sc hq (Or.inr (Or.inr (Or.inr (Or.inl a))))
  · exact LiveQ.reply hq a

/-- (gen 90) **`LvK.ofLv` with the written objects' kinds**: an `LvF` step whose written words belong to objects of
`E` (among the TCBs, SCs, notifications and replies) is an `LvK E` step. -/
theorem LvK.ofLvM {X : LvX} {E : U64 → Prop} {s s' : S} (f : LvF st T Cs Rp Scs Nt X s s')
    (hT : ∀ y ∈ T, ∀ k, X.t y k → E y) (hC : ∀ c ∈ Scs, ∀ k, X.c c k → E c) (hN : ∀ n ∈ Nt, ∀ k, X.n n k → E n)
    (hR : ∀ r ∈ Rp, X.r r 0 → E r) : LvK st T Cs Rp Scs Nt E s s' :=
  ⟨fun y hy he K hK => f.t y hy K hK fun h => he (hT y hy _ h),
    fun c hc he o ho => f.c c hc o ho fun h => he (hC c hc _ h),
    fun n hn he o ho => f.n n hn o ho fun h => he (hN n hn _ h),
    fun r hr he => f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun h => he (hR r hr (by
      simpa [layout.reply.TCB] using h)),
    fun c hc _ _ e => (f.hd c hc).symm.trans e⟩

/-- (gen 90) **`cancel_yield_to t`'s footprint** (`t`'s `YIELD_TO` field, the yielded-to SC's `YIELD_FROM` word, a
word of `Sg`): a `Foot … ∅` step, from the placements alone. -/
theorem schedcontext.cancel_yield_to.ft (s : S) (t : U64) (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (ht : t ∈ T)
    (hy : L.mem s (yieldA t) ≠ 0#u64 → L.mem s (yieldA t) ∈ Scs) :
    schedcontext.cancel_yield_to st s t ⦃ s' => Foot st T Cs Sg Scs Z ∅ s s' ⦄ := by
  unfold schedcontext.cancel_yield_to
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · exact (WP.spec_ok _).2 (Foot.refl _)
  step with obj.Tcb.yield_to.spec as ⟨yt, eyt⟩
  split
  · rename_i _ hy0
    have hyS : yt ∈ Scs := by rw [eyt]; exact hy (by rw [← eyt]; simpa using hy0)
    have hm : scYieldFromA yt ∈ Sg := C.obj.syW yt hyS
    step with obj.Sc.set_yield_from.spec as ⟨s5, e5⟩
    subst e5
    refine WP.spec_mono (obj.Tcb.set_yield_to.spec _ t 0#u64) fun s6 e6 => ?_
    subst e6
    refine (foot_sgw (v := 0#u64) (C.om _ (C.sub _ hm)).1 hm).trans ?_
    rw [show yieldA t = wa t 3472#u64 from rfl]
    exact foot_field C.tcb ht (by simp) (by simp) (by simp) (by simp)
  · exact (WP.spec_ok _).2 (Foot.refl _)

section can
variable {A : Type _} {ar : machine.Arch A} {s : S}

/-- (gen 89) **`cancel_ipc t` is monotone** (QueueObjs' `ipc.cancel_ipc.all`): `t` ends inactive or in its old
state and not blocked, every other thread keeps its `STATE` and `BLOCK_OBJ` words (`KeepT`), a reply's caller is
kept or was `t` and is cleared; `BlkOK` again (as QueueFoot8's `K8.fin_reply.blk`). (gen 90: moved here from
MdbLiveP, text unchanged.) -/
theorem ipc.cancel_ipc.stbm (s : S) (a : A) (t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) :
    ipc.cancel_ipc st ar s a t ⦃ r => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac r.1 ∧ StBM st T Rp s r.1 ⦄ := by
  have hX := h.2.2.1
  obtain ⟨⟨Q, R, h0⟩, hB, -, hS, hSg⟩ := h
  refine WP.spec_mono (ipc.cancel_ipc.all s a t Q R h0 ht hB hX hSg.sub) ?_
  rintro ⟨s1, a1⟩ ⟨h1, hB1, hX1, nb, -, hst, k1, -⟩
  refine ⟨⟨⟨Q, R, h1⟩, hB1, hX1, hS.keepT hX k1, ⟨hSg.sub, fun b hb => by rw [k1.ksb]; exact hSg.ks b hb,
    fun o h1' h2' => by rw [k1.ksb]; exact hSg.ksΩ o h1' h2'⟩⟩, fun y hy hs => ?_, fun y hy hb => ?_,
    fun r hr _ hs => ?_⟩
  · by_cases e : y = t
    · subst e
      rcases hst with e | ⟨e, -⟩
      · exact absurd e hs
      · rwa [e] at hs
    · rwa [k1.stf hy e] at hs
  · have hyt : y ≠ t := fun e => by subst e; exact nb hb
    exact ⟨k1.stf hy hyt, by
      rw [blockA_eq]; exact k1.fld y hy _ (by simp) (by simp) (by simp) (by simp) (fun e => absurd e hyt)⟩
  · rcases k1.rtcb r hr with e | ⟨e, -⟩
    · rwa [e] at hs
    · rw [e]; exact fun e0 => (h0.tcbs t ht).ne0 (by rw [e0]; rfl)

/-- **`cancel_ipc t`, every arm** (module docstring): the written set `FinRpX` and `ValidReplies` again; (gen 90) the
liveness words of the objects off `CanE` kept (`LvK`). -/
theorem ipc.cancel_ipc.lv (a : A) (t : U64) (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s)
    (ht : t ∈ H.tcbs) (h0 : H 0#u64 = none) (VR : ValidReplies st H s) :
    ipc.cancel_ipc st ar s a t ⦃ res => LvF st H.tcbs Cs H.replies H.scs Nt FinRpX s res.1 ∧
      ValidReplies st H res.1 ∧ LvK st H.tcbs Cs H.replies H.scs Nt (CanE st s t) s res.1 ⦄ := by
  have C := LvC.of_blk h
  have hRI := h.2.2.1.2.1
  obtain ⟨Q, R, hq⟩ := h.1
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  obtain ⟨-, -, eR, eS, eN⟩ := ts_vals
  have eB := ts_reply
  -- a thread not blocked on reply, its `STATE` word the only liveness word written
  have VT : ∀ s' : S, L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY →
      LvF st H.tcbs Cs H.replies H.scs Nt (LvX.tc t 3328) s s' →
      LvF st H.tcbs Cs H.replies H.scs Nt FinRpX s s' ∧ ValidReplies st H s' ∧
        LvK st H.tcbs Cs H.replies H.scs Nt (CanE st s t) s s' := fun s' hb f =>
    ⟨f.mono ⟨fun _ _ e => e.2, fun _ _ e => False.elim e, fun _ _ e => e, fun _ _ _ => trivial⟩,
      ValidReplies.lv VR hRI f (fun _ _ e => False.elim e) (fun _ _ e => e)
        (BorK.of_eq t hb fun z hz hzt => by
          rw [stA_eq]; exact f.t z hz 3328#u64 (by unfold LvO; simp) fun e => hzt e.1),
      LvK.ofLv f (fun _ _ e => Or.inl e.1) (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)
        (fun _ e => False.elim e)⟩
  by_cases hrecv : L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV
  · refine WP.spec_mono (ipc.cancel_ipc.lvR C a t hq ht hrecv (fun h0' => (hRI.recv t ht hrecv h0').1)) ?_
    rintro res ⟨f, -⟩
    exact ⟨f.mono ⟨fun _ _ e => e.2, fun _ _ e => False.elim e, fun _ _ e => e, fun _ _ _ => trivial⟩,
      VR.rnd hRI f ht (by rw [hrecv]; exact blocked_ne_reply (Or.inr (Or.inl rfl))),
      LvK.ofLv f (fun _ _ e => Or.inl e.1) (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)
        (fun _ e => Or.inr (Or.inl ⟨Or.inl e.1, e.2.1⟩))⟩
  unfold ipc.cancel_ipc
  refine WP.spec_bind (WP.spec_and (faults.clear_fault.inv s t Q R hq ht C.obj C.sub) (faults.clear_fault.lv C t ht)) ?_
  rintro s1 ⟨⟨h1, f1, -, -, -⟩, g1⟩
  have C1 := C.of_lv g1
  have st1 : L.mem s1 (stA t) = L.mem s (stA t) := by
    rw [stA_eq, g1.t t ht 3328#u64 (by unfold LvO; simp) False.elim, ← stA_eq]
  -- `t`'s `STATE` word written last, after steps writing no liveness word
  have fin : ∀ s2 : S, LvF st H.tcbs Cs H.replies H.scs Nt LvX.none s s2 →
      L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY →
      sched.set_thread_state st s2 t sched.TS_INACTIVE ⦃ s3 =>
        LvF st H.tcbs Cs H.replies H.scs Nt FinRpX s s3 ∧ ValidReplies st H s3 ∧
          LvK st H.tcbs Cs H.replies H.scs Nt (CanE st s t) s s3 ⦄ := fun s2 g2 hb =>
    WP.spec_mono (sched.set_thread_state.lvv (C.of_lv g2) t _ ht) fun s3 ⟨g3, _⟩ =>
      VT s3 hb ((g2.trans g3).mono (LvX.none_u (LvX.le_rfl _)))
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  have hv : v = L.mem s (stA t) := ev.trans st1
  split
  · -- waiting to send
    rename_i hs
    have hsS : L.mem s (stA t) = sched.TS_BLOCKED_ON_SEND := hv.symm.trans hs
    step with obj.Tcb.block_obj.spec as ⟨ep, eep⟩
    subst eep
    refine WP.spec_bind (endpoint.ep_dequeue.inv s1 t Q R h1 ht (by simp) (by rw [st1, hsS]; exact Or.inl rfl))
      fun s2 hh => ?_
    obtain ⟨-, f2, o2, n2, k2, c2, nc2⟩ := hh
    have g2 := LvF.of_dq C1 k2 c2 n2 nc2 f2 o2 (Rp := H.replies) (Nt := Nt)
    have hb : L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by rw [hsS]; exact blocked_ne_reply (Or.inl rfl)
    split
    · rename_i hs'; exact absurd (hs.symm.trans hs') (by rw [eR, eS]; decide)
    · simp only [Aeneas.Std.bind_ok]
      exact WP.spec_bind (fin s2 (LvF.trans0 g1 g2) hb) fun s4 hh => (WP.spec_ok _).2 hh
  split
  · rename_i _ hs; exact absurd (hv.symm.trans hs) hrecv
  split
  · -- waiting on a notification
    rename_i _ _ hs
    have hsN : L.mem s (stA t) = sched.TS_BLOCKED_ON_NTFN := hv.symm.trans hs
    step with obj.Tcb.block_obj.spec as ⟨i, ei⟩
    subst ei
    have hb : L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := by
      rw [hsN]; exact blocked_ne_reply (Or.inr (Or.inr rfl))
    refine WP.spec_bind (Pₘ := fun s3 => LvF st H.tcbs Cs H.replies H.scs Nt FinRpX s s3 ∧ ValidReplies st H s3 ∧
        LvK st H.tcbs Cs H.replies H.scs Nt (CanE st s t) s s3) ?_
      fun s3 hh => (WP.spec_ok _).2 hh
    unfold notification.cancel_signal
    refine WP.spec_bind (notification.ntfn_dequeue.inv s1 t Q R h1 ht (by simp)
      (by rw [st1, hsN]; exact Or.inr (Or.inr rfl))) fun s2 hh => ?_
    obtain ⟨-, f2, o2, n2, k2, c2, nc2⟩ := hh
    exact fin s2 (LvF.trans0 g1 (LvF.of_dq C1 k2 c2 n2 nc2 f2 o2)) hb
  split
  · -- blocked on reply
    rename_i _ _ _ hs
    have hsB : L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY := hv.symm.trans hs
    obtain ⟨hrR, hrt⟩ := hRI.reply t ht hsB
    have hrt1 : L.mem s1 (replyA t) = L.mem s (replyA t) := f1 t ht 3360#u64 (by simp) (by simp) fun _ => by simp
    generalize hr : L.mem s (replyA t) = r at hrR hrt hrt1
    have en : L.mem s1 (rNextA r) = L.mem s (rNextA r) := g1.r r hrR _ oN False.elim
    have ep : L.mem s1 (rPrevA r) = L.mem s (rPrevA r) := g1.r r hrR _ oP False.elim
    refine WP.spec_bind (ipc.reply_remove_tcb.lv C1 r t hrt1 hrR ht (by rw [en]; exact hRI.next r hrR)
      (by rw [ep]; exact hRI.prev r hrR)) fun s2 hh => ?_
    rw [en, ep] at hh
    obtain ⟨f2, V⟩ := hh
    have G := (g1.trans f2).mono (LvX.none_u (LvX.le_rfl _))
    refine (WP.spec_ok _).2 ⟨G.mono ⟨fun _ _ e => e.2, fun _ _ e => e.2.2, fun _ _ e => e, fun _ _ _ => trivial⟩,
      VR.remT hRI h0 hrR ht hrt (RemK.of_lv G) V, LvK.ofLv G (fun y k e => ?_) (fun c k e => ?_)
        (fun n k e => ?_) (fun r' e => ?_)⟩
    · exact Or.inl e.1
    · obtain ⟨e1, e2, -⟩ := e
      exact Or.inr (Or.inr ⟨hsB, by rw [hr]; exact e1, by rw [hr]; exact e2⟩)
    · exact (e : False).elim
    · rcases e with ⟨e1, -⟩ | ⟨-, e2⟩ | ⟨-, -, e2⟩
      · exact Or.inr (Or.inl ⟨Or.inr hsB, by rw [hr]; exact e1⟩)
      · exact absurd e2 (by decide)
      · exact absurd e2 (by decide)
  · -- running, restarting or inactive: the fault word only
    rename_i _ _ _ hs
    have hb : L.mem s (stA t) ≠ sched.TS_BLOCKED_ON_REPLY := fun e => hs (hv.trans e)
    exact (WP.spec_ok _).2 (VT s1 hb ((g1.mono (LvF.none_le _))))

/-- **`suspend`'s written set** (module docstring): every `STATE` word, every SC `REPLY` word, every reply word,
`t`'s `YIELD_TO` and the yielded-to SC `y`'s `YIELD_FROM`. -/
@[reducible] def SusX (t y : U64) : LvX :=
  ⟨fun a k => k = 3328 ∨ (a = t ∧ k = 3472), fun a k => k = 32 ∨ (a = y ∧ k = 56), fun _ _ => False,
    fun _ _ => True⟩

/-- **`suspend t`** (module docstring), `t` running no VCPU: the written set `SusX`, `ValidReplies`, `t` inactive,
its `YIELD_TO` null and the SC it yielded to with a null `YIELD_FROM`; (gen 90) the liveness words of the objects off
`CanE` and the yielded-to SC kept (`LvK`), the endpoint states monotone (`EpM`: `cancel_ipc` through MdbLiveN's
`epS_mono`, the later steps a `Foot … ∅`). -/
theorem sched.suspend.lv (a : A) (t : U64) (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s)
    (ht : t ∈ H.tcbs) (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (hrv : L.mem s (runVcpuA t) = 0#u64) :
    sched.suspend st ar s a t ⦃ s' _ => LvF st H.tcbs Cs H.replies H.scs Nt (SusX t (L.mem s (yieldA t))) s s' ∧
      ValidReplies st H s' ∧ L.mem s' (stA t) = sched.TS_INACTIVE ∧ L.mem s' (yieldA t) = 0#u64 ∧
      (L.mem s (yieldA t) ≠ 0#u64 → L.mem s' (scYieldFromA (L.mem s (yieldA t))) = 0#u64) ∧
      LvK st H.tcbs Cs H.replies H.scs Nt (fun q => CanE st s t q ∨ q = L.mem s (yieldA t)) s s' ∧
      EpM st H s s' ⦄ := by
  have C := LvC.of_blk h
  obtain ⟨⟨Q, R, hq⟩, hB, hX, -, hSg⟩ := id h
  have hT := hq.tcbs
  have hta := hT t ht
  have hy0 := hX.2.2.yt.2.1 t ht
  unfold sched.suspend
  refine WP.spec_bind (vcpu.cancel_run.idle s a t hrv) ?_
  rintro ⟨s0, a0⟩ ⟨e0, e1⟩
  subst s0; subst a0
  try simp only [WP.uncurry'_pair]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (ipc.cancel_ipc.all s a t Q R hq ht hB hX hSg.sub)
    (ipc.cancel_ipc.lv a t h ht h0 VR)) (ipc.cancel_ipc.stbm s a t h ht)) ?_
  rintro ⟨s1, a1⟩ hh1
  simp only [WP.uncurry'_pair] at hh1
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨⟨h1, -, hX1, -, nr1, -, k1, -⟩, g1, V1, K1⟩, B1, m1⟩ := hh1
  have M1 : EpM st H s s1 := epS_mono h B1 m1.blk
  have C1 := C.of_lv g1
  have hSg1 : SgOK st Ω Sg s1 := hSg.ksb' k1.ksb
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  -- the fault-IP copy: a register word
  refine WP.spec_bind (Pₘ := fun s2 => SchedQueuesInv st H.tcbs Cs Ω H s2 Q R ∧ SgOK st Ω Sg s2 ∧
      LvF st H.tcbs Cs H.replies H.scs Nt LvX.none s1 s2 ∧ Foot st H.tcbs Cs Sg H.scs Z ∅ s1 s2) ?_ ?_
  · split
    · step with obj.Tcb.reg.spec as ⟨ip⟩
      refine WP.spec_mono (obj.Tcb.set_reg.fault_ip s1 t ip hta) fun s2 e => ?_
      subst e
      obtain ⟨h2, -⟩ := field_wr_keep (K := 528#u64) (v := ip) h1 ht (by simp) (by simp) (by simp)
      exact ⟨h2, hSg1.ksb' (L.ksb_wr _ _ _),
        (LvF.wrT C1 ht (K0 := 528#u64) (by simp) (by simp) (j := 528) (by simp)).junk
          (fun _ _ e => by rw [e.2]; unfold LvO; decide) (fun _ _ e => False.elim e) (fun _ _ e => False.elim e)
          (fun _ _ e => False.elim e), foot_field (K := 528#u64) hT ht (by simp) (by simp) (by simp) (by simp)⟩
    · exact (WP.spec_ok _).2 ⟨h1, hSg1, LvF.refl _ _, Foot.refl _⟩
  rintro s2 ⟨h2, hSg2, g2, fw2⟩
  have C2 := C1.of_lv g2
  -- out of the ready queue and the release queue
  have hc2 := h2.aff t ht
  have hp2 := h2.prio t ht
  refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s2 t Q R h2 ht)
    (sched.dequeue.foot s2 t _ hT ht hp2 (h2.nodes _ hc2) (h2.nodes _ h2.cur) ((h2.ready _ hc2).1.rel _ hp2)
      (h2.queued t ht).1)) fun s3 hh3 => ?_
  obtain ⟨q3, hw3, -⟩ := hh3
  have hW2 : ∀ w ∈ Q (L.mem s2 (affA t)) (L.mem s2 (prioA t)), w ∈ H.tcbs := fun w hw => h2.memT hc2 hp2 hw
  obtain ⟨f3, -⟩ := qfoot_keep h2 hSg2 hW2 hc2 ht p128 hw3
  have fw3 : Foot st H.tcbs Cs Sg H.scs Z ∅ s2 s3 :=
    Foot.of hw3 fun b hb => hb.kw hW2 hc2 h2.cur ht (fun o ho => by omega)
  have g3 := LvF.of_fr C2 f3
  have C3 := C2.of_lv g3
  have hc3 := q3.aff t ht
  refine WP.spec_bind (WP.spec_and (sched.release_remove.inv s3 t _ R q3 ht)
    (sched.release_remove.foot s3 t _ q3.tcbs ht (q3.nodes _ hc3) (q3.nodes _ q3.cur) (q3.release _ hc3)
      (q3.released t ht).1)) fun s4 hh4 => ?_
  obtain ⟨-, hw4, -⟩ := hh4
  have hW3 : ∀ w ∈ R (L.mem s3 (affA t)), w ∈ H.tcbs := fun w hw => q3.memTR hc3 hw
  obtain ⟨f4, -⟩ := qfoot_keep q3 (hSg2.fr f3) hW3 hc3 ht prel hw4
  have fw4 : Foot st H.tcbs Cs Sg H.scs Z ∅ s3 s4 :=
    Foot.of hw4 fun b hb => hb.kw hW3 hc3 q3.cur ht (fun o ho => by unfold RelOffs at ho; omega)
  have g4 := LvF.of_fr C3 f4
  have C4 := C3.of_lv g4
  have G4 : LvF st H.tcbs Cs H.replies H.scs Nt FinRpX s s4 :=
    (g1.trans (LvF.trans0 (LvF.trans0 g2 g3) g4)).mono ⟨fun _ _ e => e.elim id False.elim,
      fun _ _ e => e.elim id False.elim, fun _ _ e => e.elim id False.elim, fun _ _ e => e.elim id False.elim⟩
  have ey : L.mem s4 (yieldA t) = L.mem s (yieldA t) :=
    G4.t t ht 3472#u64 (by unfold LvO; simp) fun e => absurd e (by simp)
  -- the yield link, then `TS_INACTIVE`
  refine WP.spec_bind (WP.spec_and (schedcontext.cancel_yield_to.lv s4 t C4 ht (by rw [ey]; exact hy0))
    (schedcontext.cancel_yield_to.ft s4 t C4 ht (by rw [ey]; exact hy0))) fun s5 hh5 => ?_
  rw [ey] at hh5
  obtain ⟨⟨g5, y5, f5⟩, fw5⟩ := hh5
  have C5 := C4.of_lv g5
  refine WP.spec_bind (WP.spec_and (sched.set_thread_state.lvv C5 t _ ht)
    (sched.set_thread_state.kwP (Sg := Sg) (Scs := H.scs) (Z := Z) (Es := ∅) s5 t _ hT (C5.nodes _ C5.cur) C5.cur ht))
    fun s6 ⟨⟨g6, e6⟩, fw6⟩ => ?_
  refine (WP.spec_ok _).2 ?_
  try simp only [WP.uncurry'_pair]
  have Y16 := ((LvF.trans0 (LvF.trans0 g2 g3) g4).trans g5).trans g6
  have F16 : Foot st H.tcbs Cs Sg H.scs Z ∅ s1 s6 := fw2.trans (fw3.trans (fw4.trans (fw5.trans fw6)))
  have K16 : LvK st H.tcbs Cs H.replies H.scs Nt (fun q => CanE st s t q ∨ q = L.mem s (yieldA t)) s1 s6 :=
    LvK.ofLv Y16 (fun y k hk => Or.inl (Or.inl (by simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk; tauto)))
      (fun c k hk => Or.inr (by simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk; tauto))
      (fun _ _ hk => by simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk)
      (fun _ hk => by simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk)
  refine ⟨((G4.trans g5).trans g6).mono ⟨fun a k hk => ?_, fun a k hk => ?_, fun a k hk => ?_, fun _ _ _ => trivial⟩,
    ValidReplies.lv V1 hX1.2.1 Y16 (fun c k hk => ?_) (fun r k hk => ?_) (BorK.of_eq t nr1 fun z hz hzt => ?_),
    e6, (g6.t t ht 3472#u64 (by unfold LvO; simp) fun e => absurd e.2 (by simp)).trans y5,
    fun hy => (g6.c _ (hy0 hy) _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) False.elim).trans (f5 hy),
    (K1.mono fun _ e => Or.inl e).trans K16,
    M1.trans (EpM.ofK fun e he => (F16.epQ h1 hX1.1 hSg.sub he).2)⟩
  · simp [LvX.u, LvX.tc, LvX.sc, LvX.none, FinRpX] at hk ⊢ <;> tauto
  · simp [LvX.u, LvX.tc, LvX.sc, LvX.none, FinRpX] at hk ⊢ <;> tauto
  · simp [LvX.u, LvX.tc, LvX.sc, LvX.none, FinRpX] at hk
  · simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk; rw [hk.2]; decide
  · simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk
  · rw [stA_eq]
    exact Y16.t z hz 3328#u64 (by unfold LvO; simp) fun e => by
      simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at e; exact hzt e

end can

/-! ## The yield links across a cut -/

/-- **`YieldS` over kept yield links** (the body of MdbLiveR's `YieldS.yk` without its record). -/
theorem YieldS.kp {s s' : S} (Y : YieldS st T Scs s) (hy : YT st T Scs s)
    (ky : ∀ y ∈ T, L.mem s' (yieldA y) = L.mem s (yieldA y))
    (kf : ∀ c ∈ Scs, L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c)) : YieldS st T Scs s' := by
  refine ⟨fun c hc h0 => ?_, fun t ht h0 => ?_⟩
  · rw [kf c hc] at h0 ⊢; rw [ky _ (hy.2.2 c hc h0)]; exact Y.fy c hc h0
  · rw [ky t ht] at h0 ⊢; rw [kf _ (hy.2.1 t ht h0)]; exact Y.yf t ht h0

/-- **`YieldS` after cutting one yield link** (`cancel_yield_to u` / `complete_yield_to u`): `u`'s `YIELD_TO`
null, the SC it named with a null `YIELD_FROM`, every other link kept. -/
theorem YieldS.cut {s s' : S} {u : U64} (Y : YieldS st T Scs s) (hy : YT st T Scs s) (hS0 : ∀ c ∈ Scs, c ≠ 0#u64)
    (hu : u ∈ T) (ky : ∀ y ∈ T, y ≠ u → L.mem s' (yieldA y) = L.mem s (yieldA y))
    (kf : ∀ c ∈ Scs, c ≠ L.mem s (yieldA u) → L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c))
    (yu : L.mem s' (yieldA u) = 0#u64)
    (fu : L.mem s (yieldA u) ≠ 0#u64 → L.mem s' (scYieldFromA (L.mem s (yieldA u))) = 0#u64) :
    YieldS st T Scs s' := by
  refine ⟨fun c hc h0 => ?_, fun t ht h0 => ?_⟩
  · by_cases ec : c = L.mem s (yieldA u)
    · rw [ec] at h0; exact absurd (fu (ec ▸ hS0 c hc)) h0
    rw [kf c hc ec] at h0 ⊢
    have hv := hy.2.2 c hc h0
    have hvu : L.mem s (scYieldFromA c) ≠ u := fun e => by
      have := Y.fy c hc h0; rw [e] at this; exact ec this.symm
    rw [ky _ hv hvu]; exact Y.fy c hc h0
  · have htu : t ≠ u := fun e => by rw [e, yu] at h0; exact h0 rfl
    rw [ky t ht htu] at h0 ⊢
    have hc := hy.2.1 t ht h0
    have hcu : L.mem s (yieldA t) ≠ L.mem s (yieldA u) := fun e => by
      have h1 := Y.yf t ht h0
      have h2 := Y.yf u hu (by rw [← e]; exact h0)
      rw [e] at h1; exact htu (h1.symm.trans h2)
    rw [kf _ hc hcu]; exact Y.yf t ht h0

/-! ## The TCB finaliser's remaining steps -/

section thr
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

/-- **`unbind_notification t`, exactly**: the bound notification's `BOUND_TCB` word and `t`'s `BOUND_NTFN` field,
the latter null. -/
theorem notification.unbind_notification.lv {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s) (t : U64) (ht : t ∈ T)
    (hb : L.mem s (boundA t) ≠ 0#u64 → L.mem s (boundA t) ∈ Nt) :
    notification.unbind_notification st s t ⦃ s' =>
      LvF st T Cs Rp Scs Nt ((LvX.nt (L.mem s (boundA t)) 24).u (LvX.tc t 3368)) s s' ∧
        L.mem s' (boundA t) = 0#u64 ⦄ := by
  unfold notification.unbind_notification
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val s t) fun i ei => ?_
  subst ei
  split
  · rename_i hi
    have hi0 : L.mem s (boundA t) ≠ 0#u64 := by simpa using hi
    have hin := hb hi0
    refine WP.spec_bind (obj.Ntfn.set_bound_tcb.wr s _ 0#u64) fun s1 e1 => ?_
    subst e1
    have g1 : LvF st T Cs Rp Scs Nt (LvX.nt (L.mem s (boundA t)) 24) s
        (L.wr s (ntfnBtA (L.mem s (boundA t))) 0#u64) :=
      LvF.wrN C hin (o0 := layout.ntfn.BOUND_TCB) (v := 0#u64) (by simp [layout.ntfn.BOUND_TCB])
        (C.ntO hin (by unfold LvNO; simp [layout.ntfn.BOUND_TCB])) (by simp [layout.ntfn.BOUND_TCB])
    refine WP.spec_mono (obj.Tcb.set_bound_ntfn.wr _ t 0#u64) fun s2 e2 => ?_
    subst e2
    exact ⟨g1.trans (LvF.wrT (C.wr _ _) ht (K0 := 3368#u64) (v := 0#u64) (by simp) (by simp) (j := 3368) (by simp)),
      L.mem_wr_same (C.al_t ht (K := 3368#u64) (by unfold LvO; simp))⟩
  · rename_i hi
    exact (WP.spec_ok _).2 ⟨(LvF.refl _ _).mono (LvF.none_le _), UScalar.eq_of_val_eq (by simpa using hi)⟩

/-- Every TCB's timer-deadline word (`timer.remove`'s liveness words: its footprint `TW` names every TCB's timer
fields, the deadline among them). -/
@[reducible] def TmX : LvX := ⟨fun _ k => k = 3528, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

/-- **`timer.remove t`**: `BlkOK`, the frame `TmX` (QueueTimerR's `TF`: the timer words `TW` and `TKeep`), `t`'s
deadline null (TimerRBRmv's `timer.remove.rb`). -/
theorem timer.remove.lv (s : S) (t : U64) (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (ht : t ∈ T) :
    timer.remove st s t ⦃ s' => BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s' ∧ LvF st T Cs Rp Scs Nt TmX s s' ∧
      ANI st s s' ∧ TKeep st T s s' ∧ L.mem s' (tdA t) = 0#u64 ⦄ := by
  have C := LvC.of_blk h
  refine WP.spec_mono (WP.spec_and (timer.remove.tf (s0 := s) s t (TF.start h) ht)
    (timer.remove.rb s t C.tcb ht (TInv.rb h) C.nodes)) ?_
  rintro s' ⟨⟨h', f, an, tk, w⟩, -, z, -, -⟩
  have kO : ∀ b ∈ Ω, L.mem s' b = L.mem s b := fun b hb => w.mem_eq (C.om b hb).1 (by
    rintro (⟨y, hy, K, -, hK, e⟩ | ⟨c, hc, o, ho, e⟩)
    · exact out_ne_field (C.om b hb) hy (C.tcb y hy) (by omega) (congrArg UScalar.val e).symm
    · exact out_ne_node (C.om b hb) hc (C.nodes c hc) (by omega) (congrArg UScalar.val e).symm)
  refine ⟨h', ⟨f.1, f.2.1, an.2.1, C.foot_hd f, fun y hy K hK hx => ?_, fun c hc o hO _ => kO _ (C.scO hc hO.lt.1 hO.lt.2),
    fun n hn o hO _ => kO _ (C.ntO hn hO), fun r hr o hO _ => kO _ (C.rpO hr hO.lt.1 hO.lt.2)⟩, an, tk, z⟩
  have hx' : K.val ≠ 3528 := hx
  exact tk y hy K hK.lt.1 hK.lt.2 (by unfold LvO at hK; omega)

/-- **`detach t` of a thread with no bound VCPU and no run in flight** writes nothing (`cancel_run` idle, the bound
VCPU word null: the case of QueueFoot8T's `K8.fin_thread.blk`). -/
theorem vcpu.detach.idle (s : S) (a : A) (p : U64) (hrv : L.mem s (runVcpuA p) = 0#u64)
    (hv0 : L.mem s (wa p 3664#u64) = 0#u64) : vcpu.detach st ar s a p ⦃ r => r = (s, a) ⦄ := by
  unfold vcpu.detach
  refine WP.spec_bind (vcpu.cancel_run.idle s a p hrv) ?_
  rintro ⟨s1, a1⟩ ⟨e1, e2⟩
  subst s1; subst a1
  try simp only [WP.uncurry'_pair]
  step with vcpu.bound.spec as ⟨v, ev⟩
  have hv : v = 0#u64 := by rw [ev]; exact hv0
  subst hv
  rw [if_neg (by simp)]
  exact (WP.spec_ok _).2 rfl

/-- The written set of the SC part of the TCB finaliser (`unbind_tcb`, `complete_yield_to`): `SC` / `YIELD_TO`
fields, SC `TCB` / `YIELD_FROM` words. -/
@[reducible] def ScTX : LvX := ⟨fun _ k => k = 3464 ∨ k = 3472, fun _ k => k = 24 ∨ k = 56, fun _ _ => False,
  fun _ _ => False⟩

/-- (gen 90) **The objects the TCB finaliser after `detach` may write liveness words of**: the thread, the null
address, its bound notification and the objects live by their own words (`LiveW`). -/
def FinE (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s : S) (p q : U64) : Prop :=
  q = p ∨ q = 0#u64 ∨ q = L.mem s (boundA p) ∨ LiveW st H Cs s q

/-- (gen 90) A debug-list member is null or a TCB. -/
theorem DbgIT.mem {s : S} {q : U64} (hz : DbgTz st T Cs s) (h : DbgIT st T Cs s q) (q0 : q ≠ 0#u64) : q ∈ T := by
  rcases h with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
  · have := hz.dn y hy; rw [e] at this; exact this.resolve_left q0
  · have := hz.dp y hy; rw [e] at this; exact this.resolve_left q0
  · have := hz.dh c hc; rw [e] at this; exact this.resolve_left q0

set_option maxHeartbeats 2000000 in
/-- (gen 85) **The TCB finaliser after `detach`, its liveness words** (`finThrRest`: `unbind_notification`,
`timer.remove`, `unbind_tcb` / `complete_yield_to`, `suspend`, `debug_remove`; gen 84's `fin_tcb.lv` text from
`unbind_notification` on, from a state with no run in flight): `SymL` and `ValidReplies` kept, base and idle thread
kept, the thread with no liveness word; (gen 90) the liveness words of the objects off `FinE` kept (`LvK`: the timer
through TimerRBRmv's `timer.remove.rb`, whose footprint has only armed tree keys; `debug_remove` through MdbLiveR's
`DbgK.of_rm`) and the endpoint states monotone (`EpM`). -/
theorem finThrRest.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64)
    (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (hp : p ∈ H.tcbs) (hna : L.actionW s ≠ p)
    (hidle : L.idleW s ≠ p) (rv0 : L.mem s (runVcpuA p) = 0#u64) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) :
    finThrRest st ar s a p ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.idleW r.2.1 = L.idleW s ∧
        ¬ LiveT st H Cs r.2.1 p ∧ LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s r.2.1 ∧
        EpM st H s r.2.1 ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hT := C.tcb
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have nzS : ∀ c ∈ H.scs, c ≠ 0#u64 := fun c ⟨z, hz⟩ => ne0_of_heap h0 hz
  have hp0 := ne0_of_heap h0 hp
  unfold finThrRest
  -- `unbind_notification`
  refine WP.spec_bind (WP.spec_and (WP.spec_and (notification.unbind_notification.blkF s p h hp)
    (notification.unbind_notification.rvst s p h hp))
    (notification.unbind_notification.lv C p hp (h.2.2.1.2.2.bnd p hp))) fun s3 hh3 => ?_
  obtain ⟨⟨⟨h3, f3, n3⟩, r3⟩, g3, b3⟩ := hh3
  have K3 : LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s s3 :=
    LvK.ofLv g3 (fun y k e => by rcases e with e | e; exact (e : False).elim; exact Or.inl e.1)
      (fun c k e => by rcases e with e | e <;> exact (e : False).elim)
      (fun n k e => by rcases e with e | e; exact Or.inr (Or.inr (Or.inl e.1)); exact (e : False).elim)
      (fun r e => by rcases e with e | e <;> exact (e : False).elim)
  -- `timer.remove`
  have C3 := LvC.of_blk h3
  refine WP.spec_bind (WP.spec_and (WP.spec_and (timer.remove.lv s3 p h3 hp)
    (timer.remove.tf (s0 := s3) s3 p (TF.start h3) hp)) (timer.remove.rb s3 p C3.tcb hp (TInv.rb h3) C3.nodes)) ?_
  rintro s4 ⟨⟨⟨h4, g4, n4, k4, d4⟩, tf4⟩, -, -, -, x4⟩
  have M4 : EpM st H s s4 := (EpM.ofFoot h f3).trans (EpM.ofFoot h3 tf4.2.1)
  -- the timer writes TCB words of the armed keys of one core's tree only
  have K4 : LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s s4 := by
    refine K3.trans ⟨fun y hy hE K hK => ?_, fun c hc _ o ho => g4.c c hc o ho False.elim,
      fun n hn _ o ho => g4.n n hn o ho False.elim,
      fun r hr _ => g4.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) False.elim,
      fun c hc _ _ e => (g4.hd c hc).symm.trans e⟩
    by_cases hk : K.val = 3528
    · rcases x4 with ⟨-, rfl⟩ | ⟨c, hc, W, hW, -, w⟩
      · rfl
      · have hyW : y ∉ W.keys := fun hyW => hE (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, Or.inr (Or.inr (Or.inl
          fun e0 => hW.armed y hyW ((K3.t y hy hE 3528#u64 (by unfold LvO; simp)).trans e0)))⟩))))
        exact (KeepOut.of_wi C3.tcb (C3.nodes c hc) w).fld y hy hyW K hK.lt.1 hK.lt.2
    · exact g4.t y hy K hK hk
  have rv4 : L.mem s4 (runVcpuA p) = 0#u64 :=
    (k4 p hp 3672#u64 (by simp) (by simp) (Or.inr (by simp))).trans ((r3 p hp).2.trans rv0)
  have ea4 : L.actionW s4 = L.actionW s := by rw [n4.1, n3.1]
  have G4 := g3.trans g4
  have ei4 : L.idleW s4 = L.idleW s := G4.idle
  have Y4 : YieldS st H.tcbs H.scs s4 := Y.yld.lv hX.2.2.yt G4
    (fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX] at hk)
    (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX] at hk)
  -- the SC: `unbind_tcb`, `complete_yield_to`
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  step with obj.Sc.is_null.spec as ⟨b, eb⟩
  refine WP.spec_bind (Pₘ := fun r : S × A => BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac r.1 ∧
      LvF st H.tcbs Cs H.replies H.scs Nt ScTX s4 r.1 ∧ L.actionW r.1 ≠ p ∧ L.mem r.1 (runVcpuA p) = 0#u64 ∧
      L.mem r.1 (scA p) = 0#u64 ∧ YieldS st H.tcbs H.scs r.1 ∧
      LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s r.1 ∧ EpM st H s r.1) ?_ ?_
  · split
    · rename_i hb
      exact (WP.spec_ok _).2 ⟨h4, (LvF.refl _ _).mono (LvF.none_le _), fun e => hna (ea4.symm.trans e), rv4,
        (by rw [← ei]; simpa [eb] using hb : L.mem s4 (scA p) = 0#u64), Y4, K4, M4⟩
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    obtain ⟨hiS, hit, -⟩ := h4.2.2.1.2.2.bound p hp (by rw [← ei]; exact hi0)
    rw [← ei] at hiS hit
    refine WP.spec_bind (WP.spec_and (schedcontext.unbind_tcb.blkR s4 i h4 hiS hi0
      (fun _ => by rw [hit, ea4]; exact hna) (fun _ => by rw [hit, ei4]; exact hidle))
      (schedcontext.unbind_tcb.lvv s4 i h4 hiS)) fun s5 hh5 => ?_
    obtain ⟨⟨h5, f5, ea5, -, -, -, r5⟩, g5, v5⟩ := hh5
    rw [hit] at g5 v5
    have hEi : FinE st H Cs s p i := Classical.byContradiction fun hn => hn (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hiS, Or.inl fun e0 => hp0 (hit.symm.trans
        ((K4.c i hiS hn _ (by unfold LvSO; simp [layout.sc.TCB])).trans e0))⟩)))))
    have K5 : LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s s5 := K4.trans (LvK.ofLv g5
      (fun y k e => by rcases e with e | e; exact Or.inl e.1; exact (e : False).elim)
      (fun c k e => by rcases e with e | e; exact (e : False).elim; rw [e.1]; exact hEi)
      (fun n k e => by rcases e with e | e <;> exact (e : False).elim)
      (fun r e => by rcases e with e | e <;> exact (e : False).elim))
    have M5 : EpM st H s s5 := M4.trans (EpM.ofFoot h4 f5)
    have sc5 := v5 hp0
    have rv5 : L.mem s5 (runVcpuA p) = 0#u64 := (r5 p hp).2.trans rv4
    have na5 : L.actionW s5 ≠ p := by
      rcases ea5 with e | e
      · rw [e, ea4]; exact hna
      · rw [e]; exact fun e' => notT_small h5.1.choose_spec.choose_spec.tcbs (by simp) (e' ▸ hp)
    have g5' : LvF st H.tcbs Cs H.replies H.scs Nt ScTX s4 s5 := g5.mono
      ⟨fun _ _ e => e.elim (fun e => Or.inl e.2) False.elim, fun _ _ e => e.elim False.elim (fun e => Or.inl e.2),
        fun _ _ e => e.elim id id, fun _ _ e => e.elim id id⟩
    have Y5 : YieldS st H.tcbs H.scs s5 := Y4.lv h4.2.2.1.2.2.yt g5
      (fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk)
      (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.sc, LvX.none] at hk)
    step with obj.Sc.yield_from.val as ⟨y, ey⟩
    step with obj.Tcb.is_null.spec as ⟨b1, eb1⟩
    split
    · exact (WP.spec_ok _).2 ⟨h5, g5', na5, rv5, sc5, Y5, K5, M5⟩
    · rename_i hb1
      have hyy : y ≠ 0#u64 → y ∈ H.tcbs := fun hy0 => by
        rw [ey]; exact h5.2.2.1.2.2.yt.2.2 i hiS (by rw [← ey]; exact hy0)
      have hy0 : y ≠ 0#u64 := fun e => hb1 (by rw [eb1, e]; rfl)
      have hyT := hyy hy0
      refine WP.spec_mono (WP.spec_and (WP.spec_and (schedcontext.complete_yield_to.blk hA s5 a y h5 hyy)
        (schedcontext.complete_yield_to.rvst hA s5 a y h5 hyy))
        (schedcontext.complete_yield_to.lv hA s5 a y h5 hyy)) ?_
      rintro ⟨s6, a6⟩ hh6
      simp only [WP.uncurry'_pair] at hh6
      obtain ⟨⟨⟨h6, fw6, n6⟩, r6⟩, g6, y6, f6⟩ := hh6
      have yi : L.mem s5 (yieldA y) = i := by rw [ey]; exact Y5.fy i hiS (by rw [← ey]; exact hy0)
      have hEy : FinE st H Cs s p y := Classical.byContradiction fun hn => hn (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hyT, Or.inr (Or.inl fun e0 => nzS i hiS (yi.symm.trans
          ((K5.t y hyT hn 3472#u64 (by unfold LvO; simp)).trans e0)))⟩))))
      have K6 : LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s s6 := K5.trans (LvK.ofLv g6
        (fun y' k e => by rcases e with e | e; exact (e : False).elim; rw [e.1]; exact hEy)
        (fun c k e => by rcases e with e | e; rw [e.1, yi]; exact hEi; exact (e : False).elim)
        (fun n k e => by rcases e with e | e <;> exact (e : False).elim)
        (fun r e => by rcases e with e | e <;> exact (e : False).elim))
      refine ⟨h6, (g5'.trans g6).mono ⟨fun _ _ e => ?_, fun _ _ e => ?_, fun _ _ e => ?_, fun _ _ e => ?_⟩,
        fun e => na5 (n6.1.symm.trans e), (r6 p hp).2.trans rv5,
        (g6.t p hp 3464#u64 (by unfold LvO; simp) fun e => by
          rcases e with e | e; exact (e : False).elim; exact absurd e.2 (by simp)).trans sc5,
        YieldS.cut Y5 h5.2.2.1.2.2.yt nzS hyT
          (fun z hz hzy => g6.t z hz 3472#u64 (by unfold LvO; simp) fun e => by
            rcases e with e | e; exact (e : False).elim; exact hzy e.1)
          (fun c hc hcy => g6.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => by
            rcases e with e | e; exact hcy e.1; exact (e : False).elim)
          (y6 hy0) (f6 hy0), K6, M5.trans (EpM.ofFoot h5 fw6)⟩
      · rcases e with e | e | e
        · exact e
        · exact (e : False).elim
        · exact Or.inr e.2
      · rcases e with e | e | e
        · exact e
        · exact Or.inr e.2
        · exact (e : False).elim
      · rcases e with e | e | e <;> exact e
      · rcases e with e | e | e <;> exact e
  -- `suspend`
  rintro ⟨s7, a3⟩ ⟨h7, g7, na7, rv7, sc7, Y7, K7, M7⟩
  try simp only [WP.uncurry'_pair]
  try dsimp only at h7 g7 na7 rv7 sc7 Y7 K7 M7
  have G7 := G4.trans g7
  have V7 : ValidReplies st H s7 := ValidReplies.lv VR hX.2.1 G7
    (fun c k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX, ScTX] at hk)
    (fun r k hk => by simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX, ScTX] at hk)
    (BorK.of_lv G7 fun y k hk => by rintro rfl; simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX, ScTX] at hk)
  refine WP.spec_bind (WP.spec_and (sched.suspend.blk s7 a3 p h7 hp na7 rv7) (sched.suspend.lv a3 p h7 hp h0 V7 rv7)) ?_
  rintro ⟨s8, a4⟩ hh8
  simp only [WP.uncurry'_pair] at hh8
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨h8, -⟩, g8, V8, st8, y8, f8, K8s, M8s⟩ := hh8
  have G8 := G7.trans g8
  -- the objects `suspend` writes liveness words of are live by own words at `s`
  have hRI7 := h7.2.2.1.2.1
  have hE8 : ∀ q, (CanE st s7 p q ∨ q = L.mem s7 (yieldA p)) → FinE st H Cs s p q := by
    intro q hq
    by_cases q0 : q = 0#u64
    · exact Or.inr (Or.inl q0)
    refine Classical.byContradiction fun hn => hn ?_
    rcases hq with (e | ⟨hs, e⟩ | ⟨hs, hb, e⟩) | e
    · exact Or.inl e
    · have hr : L.mem s7 (replyA p) ∈ H.replies ∧ L.mem s7 (rTcbA (L.mem s7 (replyA p))) = p := by
        rcases hs with hs | hs
        · exact hRI7.recv p hp hs (by rw [← e]; exact q0)
        · exact hRI7.reply p hp hs
      rw [← e] at hr
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr.1, fun e0 => hp0 (hr.2.symm.trans
        ((K7.r q hr.1 hn).trans e0))⟩))))
    · obtain ⟨hrR, -⟩ := hRI7.reply p hp hs
      have hn0 : L.mem s7 (rNextA (L.mem s7 (replyA p))) &&& ~~~1#u64 ≠ 0#u64 := by rw [← e]; exact q0
      have hqS := (hRI7.next _ hrR hn0).1 hb
      have hhd := hRI7.head _ hrR hb hn0
      rw [← e] at hqS hhd
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hqS, Or.inr (Or.inl fun e0 => ne0_of_heap h0 hrR
        (hhd.symm.trans ((K7.c q hqS hn _ (by unfold LvSO; simp [layout.sc.REPLY])).trans e0)))⟩))))
    · have hqS : q ∈ H.scs := by rw [e]; exact h7.2.2.1.2.2.yt.2.1 p hp (by rw [← e]; exact q0)
      have hf : L.mem s7 (scYieldFromA q) = p := by rw [e]; exact Y7.yf p hp (by rw [← e]; exact q0)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hqS, Or.inr (Or.inr fun e0 => hp0
        (hf.symm.trans ((K7.c q hqS hn _ (by unfold LvSO; simp [layout.sc.YIELD_FROM])).trans e0)))⟩))))
  have K8 := K7.trans (K8s.mono hE8)
  have C8 := C.of_lv G8
  have Y8 : YieldS st H.tcbs H.scs s8 := YieldS.cut Y7 h7.2.2.1.2.2.yt nzS hp
    (fun z hz hzp => g8.t z hz 3472#u64 (by unfold LvO; simp) fun e => by simp [SusX] at e; exact hzp e)
    (fun c hc hcy => g8.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM]) fun e => by
      simp [SusX, layout.sc.YIELD_FROM] at e; exact hcy e) y8 f8
  have D8 := Y.dbg.lv hz G8 fun y k hk => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX, ScTX, SusX] at hk
  have z8 := DbgTz.lv hz G8 fun y k hk => by
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX, ScTX, SusX] at hk
  have hc8 : L.mem s8 (affA p) ∈ Cs := h8.1.choose_spec.choose_spec.aff p hp
  -- `debug_remove`
  refine WP.spec_bind (WP.spec_and (WP.spec_and (objects.debug_remove.sym s8 p hT C8.nodes z8 D8 hc8 hp)
    (objects.debug_remove.frame s8 p hT C8.nodes z8 hc8 hp)) (objects.debug_remove.view s8 p hT C8.nodes z8 hc8 hp))
    fun s9 hh9 => ?_
  obtain ⟨⟨⟨D9, n9, p9, hd9, -⟩, w9, -⟩, Vd9⟩ := hh9
  have K9 : LvK st H.tcbs Cs H.replies H.scs Nt (FinE st H Cs s p) s s9 :=
    K8.trans ((LvK.of_mig C8 hp (w9.mono fun _ hb => Or.inr hb) (DbgK.of_rm hp Vd9)).mono fun q hq => by
      rcases hq with e | hq
      · exact Or.inl e
      have hq' := DbgIT.lv G8 (fun y k hk => by
        refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp [LvX.u, LvX.tc, LvX.nt, LvX.none, TmX, ScTX, SusX] at hk) hq
      by_cases q0 : q = 0#u64
      · exact Or.inr (Or.inl q0)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨DbgIT.mem hz hq' q0, Or.inr (Or.inr (Or.inr hq'))⟩))))
  have M9 : EpM st H s8 s9 := EpM.ofK (ep_kept h8 w9 fun b _ hb => by
    rcases hb with ⟨y, hy, rfl | rfl⟩ | ⟨c, hc, rfl⟩
    · exact Or.inr (Or.inl ⟨y, hy, 3576#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, hy, 3584#u64, by simp, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, layout.node.DEBUG_TCBS, by rw [debug_val]; omega, s8, rfl, rfl⟩)))
  refine WP.spec_bind (hA.fpu_release a4 p) fun a5 _ => ?_
  refine WP.spec_bind (P0.obj.Tcb.slot.p0 p _) fun s10 _ => ?_
  refine (WP.spec_ok _).2 ?_
  have kD : ∀ y ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3576 → K.val ≠ 3584 →
      L.mem s9 (wa y K) = L.mem s8 (wa y K) := fun y hy K hK hK8 e1 e2 =>
    w9.mem_eq (field_aligned (hT y hy) hK hK8) (notDbgW_field hT C8.nodes hy hK ⟨e1, e2⟩)
  have kO : ∀ b ∈ Ω, L.mem s9 b = L.mem s8 b := fun b hb =>
    w9.mem_eq (C8.om b hb).1 (notDbgW_out hT C8.nodes (C8.om b hb))
  have Y9 := YieldS.kp Y8 h8.2.2.1.2.2.yt (fun y hy => kD y hy 3472#u64 (by simp) (by simp) (by simp) (by simp))
    (fun c hc => kO _ (C8.scO hc (by simp [layout.sc.YIELD_FROM]) (by simp [layout.sc.YIELD_FROM])))
  have hRI8 := h8.2.2.1.2.1
  have V9 : ValidReplies st H s9 := V8.tr (RKeep.same hRI8.toReplyInv0
    (fun c hc => kO _ (C8.scO hc (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])))
    (fun r hr => kO _ (C8.rpO hr (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])))
    (fun r hr => kO _ (C8.rpO hr (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])))
    fun r hr _ hb => hb.keep hRI8.toReplyInv0 hr
      (kO _ (C8.rpO hr (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])))
      fun z hz e => by rw [stA_eq, kD z hz 3328#u64 (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact e)
  have i9 : L.idleW s9 = L.idleW s8 := by
    unfold LawfulStore.idleW
    rw [w9.2.1, nodeAt_of_ksb w9.1]
    exact w9.mem_eq (nodeAt_aligned (C8.nodes _ C8.cur) (by rw [idle8]; omega) (by rw [idle8]))
      (notDbgW_node hT C8.nodes C8.cur (by rw [idle8]; omega) (by rw [idle8]; omega))
  have kp : ∀ K : U64, LvO K.val → K.val ≠ 3576 → K.val ≠ 3584 → L.mem s9 (wa p K) = L.mem s8 (wa p K) :=
    fun K hK e1 e2 => kD p hp K hK.lt.1 hK.lt.2 e1 e2
  have y9 : L.mem s9 (yieldA p) = 0#u64 :=
    (kp 3472#u64 (by unfold LvO; simp) (by simp) (by simp)).trans y8
  refine ⟨⟨D9, Y9⟩, V9, w9.1.trans G8.ksb, i9.trans G8.idle, ?_, K9, (M7.trans M8s).trans M9⟩
  rintro (h' | h' | h' | h' | h' | h' | h')
  · exact h' (by rw [stA_eq, kp 3328#u64 (by unfold LvO; simp) (by simp) (by simp), ← stA_eq]; exact st8)
  · exact h' ((kp 3464#u64 (by unfold LvO; simp) (by simp) (by simp)).trans
      ((g8.t p hp 3464#u64 (by unfold LvO; simp) (by simp [SusX])).trans sc7))
  · exact h' ((kp 3368#u64 (by unfold LvO; simp) (by simp) (by simp)).trans
      ((g8.t p hp 3368#u64 (by unfold LvO; simp) (by simp [SusX])).trans
        ((g7.t p hp 3368#u64 (by unfold LvO; simp) (by simp [ScTX])).trans
          ((g4.t p hp 3368#u64 (by unfold LvO; simp) (by simp [TmX])).trans b3))))
  · exact h' y9
  · exact h' ((kp 3528#u64 (by unfold LvO; simp) (by simp) (by simp)).trans
      ((g8.t p hp 3528#u64 (by unfold LvO; simp) (by simp [SusX])).trans
        ((g7.t p hp 3528#u64 (by unfold LvO; simp) (by simp [ScTX])).trans d4)))
  · exact DbgS.notIn D9 h0 hp n9 p9 hd9 h'
  · exact YieldS.notInT Y9 h0 hp y9 h'

/-- **The final TCB cap's finalisation, its liveness words** (Architect ruling of 2026-11-28 19:15Z, item 3), the
thread with no bound VCPU and no run in flight (`hv0` / `hrv0`, as QueueFoot8T's `K8.fin_thread.blk`): the stall,
`detach` (nothing), `unbind_notification`, `timer.remove`, `unbind_tcb` / `complete_yield_to`, `suspend`,
`debug_remove` keep `SymL` and `ValidReplies` and leave the thread with no liveness word. -/
theorem fin_tcb.lv (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64)
    (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (hp : p ∈ H.tcbs) (hna : L.actionW s ≠ p)
    (hidle : L.idleW s ≠ p) (hv0 : L.mem s (wa p 3664#u64) = 0#u64) (hrv0 : L.mem s (runVcpuA p) = 0#u64)
    (h0 : H 0#u64 = none) (Y : SymL st H Cs s) (VR : ValidReplies st H s) :
    objects.finalise_cap_object st ar s a (.Thread p) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧ L.idleW r.2.1 = L.idleW s ∧
        ¬ LiveT st H Cs r.2.1 p ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  rw [fin_thread_split]
  obtain ⟨⟨Q0, R0, hq0⟩, hb0, hx0, hs0, hg0⟩ := id h
  -- the stall
  refine WP.spec_bind (WP.spec_and (Fl4ProofsA64.P1.smp.remote_tcb_stall.blk hA s a p h)
    (smp.remote_tcb_stall.all hA s a p hq0 hb0 hx0 hs0 hg0)) ?_
  rintro ⟨s1, a1⟩ hh1
  simp only [WP.uncurry'_pair] at hh1
  try simp only [WP.uncurry'_pair]
  obtain ⟨⟨h1, f1, ea1, -, ei1⟩, ⟨-, -, -, -, -, -, -, -, -, kT, kΩ⟩⟩ := hh1
  have g1 : LvF st H.tcbs Cs H.replies H.scs Nt LvX.none s s1 := LvF.of_all C f1.1 f1.2.1 ei1 (C.foot_hd f1) kT kΩ
  have rv1 : L.mem s1 (runVcpuA p) = 0#u64 := (kT p hp 3672#u64 (by simp) (by simp)).trans hrv0
  -- `detach`: nothing
  refine WP.spec_bind (vcpu.detach.idle s1 a1 p rv1 ((kT p hp 3664#u64 (by simp) (by simp)).trans hv0)) ?_
  rintro r2 e2
  subst e2
  try simp only [WP.uncurry'_pair]
  have Y1 : SymL st H Cs s1 := ⟨Y.dbg.lv hz g1 fun _ _ h => False.elim h,
    Y.yld.lv hX.2.2.yt g1 (fun _ _ h => False.elim h) fun _ _ h => False.elim h⟩
  have V1 : ValidReplies st H s1 := ValidReplies.lv VR hX.2.1 g1 (fun _ _ h => False.elim h)
    (fun _ _ h => False.elim h) (BorK.of_lv g1 fun _ _ h => False.elim h)
  refine WP.spec_mono (finThrRest.lv hA s1 a1 p h1 hp (by rw [ea1]; exact hna) (by rw [ei1]; exact hidle) rv1 h0
    Y1 V1) ?_
  rintro r ⟨sy, vr, k, i, d, -⟩
  exact ⟨sy, vr, k.trans g1.ksb, i.trans g1.idle, d⟩

/-- **A final TCB cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the thread dead**
(Architect ruling of 2026-11-28 19:15Z, item 3), the thread with no bound VCPU and no run in flight (`hv0` /
`hrv0`, with `hna` / `hidle` QueueFoot8T's `K8.fin_thread.blk` preconditions; the cap slots through its footprint,
`OSKeep.of_kwd7`). -/
theorem fin_tcb.live (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hp : p ∈ H.tcbs)
    (hna : L.actionW s ≠ p) (hidle : L.idleW s ≠ p) (hv0 : L.mem s (wa p 3664#u64) = 0#u64)
    (hrv0 : L.mem s (runVcpuA p) = 0#u64) (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Thread p) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ⦄ := by
  refine WP.spec_mono (WP.spec_and (WP.spec_and (fin_tcb.lv hA s a p h hp hna hidle hv0 hrv0 Ly.h0 Y VR)
    (K8.fin_thread.blk hA s a p true h hp hna hidle hv0 hrv0))
    (fin_thread.curR hA s a p (L.idleW s) true h hp hna hidle hv0 h.1.choose_spec.choose_spec.idleT hrv0)) ?_
  rintro r ⟨⟨⟨sy, vr, hk, hi, dead⟩, hb', fk⟩, -, -, si, -⟩
  have kO : OSKeep st OS s r.2.1 := OSKeep.of_kwd7 hOS h.1.choose_spec.choose_spec h.2.2.2.2.sub hSA
    (fun e he => he) (WritesIn.mono fk fun _ hb => hb.imp_left K8.KW.to7)
  refine ⟨sy, vr, Ly.of_ub hk hi (idleSc_of_or hi si hb'.2.1.idle) (UBm.keepO kO), ?_⟩
  rintro (⟨-, hl⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨⟨w, hk⟩, -⟩)
  · exact dead hl
  · rw [show H p = some .tcb from hp] at hk; cases hk
  · rw [show H p = some .tcb from hp] at hk; cases hk
  · rw [show H p = some .tcb from hp] at hk; cases hk
  · rw [show H p = some .tcb from hp] at hk; cases hk

end thr

end ST
end R
end W7

end

end Fl4ProofsA64.P1
