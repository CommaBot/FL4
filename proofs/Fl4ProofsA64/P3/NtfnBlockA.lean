/-
P3 (aarch64, A64-P3-IPC gen 3): **the remaining `receive_signal` cases and `complete_signal` refine
`Fl4SpecA64.receiveSignal` / `completeSignal`** (`Z = Unit`) over the scheduler interface `SchedHypsA` /
`SchedOpsA` (`P3/SchedOpsA`); x86 `P3/NtfnRecv`'s interface part and `P3/NtfnBlock`, ported (FL4's AArch64
`receive_signal`, `complete_signal`, `ntfn_append`, `maybe_return_sched_context` are the x86 text):

* `receive_signal_active`: on an active notification, the badge goes to the badge register (`X0`), the notification
  becomes idle, then the SC tail (`SchedOpsA.recvTail`);
* `complete_signal_active`: the same for `complete_signal` (`SchedOpsA.completeTail`);
* `receive_signal_block`: a blocking receive on an idle or waiting notification: the state becomes
  `BlockedOnNotification n` (`schedule_tcb` ↔ `set_thread_state_act`), the thread is inserted in priority order
  (FL4 `append_by_prio` ↔ l4v `tcb_append`, `specIns`; equal on priority-sorted queues, `hsort`), the
  notification becomes waiting, then `maybe_return_sched_context` ↔ `maybe_return_sc` (`SchedOpsA.returnSc`);
* the spec's ordered insertion: `specIns`, `tcbAppend_eq`, `tcbNtfnAppend_eq`, and (deferred from `P3/EpSpecA`)
  **`Endp.tcbEpAppend_eq`**.

Case / decode-site hypotheses as x86's: `hact` / `hna` (the case), `hnb` (the thread is not blocked on a
notification: it is the running thread), `hsort` (the queue is priority-sorted: A64 P1's `PrioSorted`, kept by
`append_by_prio`), `hAR` / `hNQ` / `hRB` / `hsane` / `hnidle` / `hRun` (the scheduler facts at the running
thread: l4v `valid_sched_action`, `not_queued`, `scheduler_act_sane`, not idle), `NPlaced`. No named premise.
(gen 12, Architect 01:39Z) The active receive / `complete_signal` take the thread on the current core (`hon`) and the
donation clause `DL s n` at entry, carried to `recvTail` / `completeTail` by `recv_prefix_local` (`coreKeep`,
`donLocalKeep`).

Kernel cost: the blocking receive is split in declarations (`block_append`, `block_spec_eq`, `block_step`,
`specIns_map`, `block_tail`, `receive_signal_block`), as `P3/NtfnWakeA`'s wake-up: as one proof its kernel
check ran away in memory.
-/
import Fl4ProofsA64.P3.SchedOpsA
import Fl4ProofsA64.P3.NtfnWakeA
import Fl4ProofsA64.P3.EpSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

/-! ## The spec's ordered insertion -/

section Spec
open Fl4SpecA64 Fl4Spec
variable {Z : Type}

theorem getsThe_threadRead {γ : Type} {σ : State Z} {p : ObjRef} {x : Tcb} (f : Tcb → γ)
    (hk : σ.kheap p = some (.tcb x)) : NonDet.getsThe (threadRead (Z := Z) f p) σ = ({(f x, σ)}, False) := by
  have h1 : getTcb (Z := Z) p σ = some x := by simp [getTcb, readObject, hk]
  have : threadRead (Z := Z) f p σ = some (f x) := by
    change Option.bind (getTcb (Z := Z) p σ) (fun a => Lookup.oreturn (f a) σ) = _
    rw [h1]; rfl
  simp [NonDet.getsThe, this, NonDet.assertOpt]; rfl

theorem mapM_one {α β : Type} {σ : State Z} (f : α → NonDet (State Z) β) (g : α → β) :
    ∀ ys : List α, (∀ y ∈ ys, f y σ = ({(g y, σ)}, False)) → NonDet.mapM f ys σ = ({(ys.map g, σ)}, False)
  | [], _ => rfl
  | y :: ys, h => by
    unfold NonDet.mapM
    rw [nd_bind_one' (h y List.mem_cons_self),
      nd_bind_one' (mapM_one f g ys fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rfl

theorem zip_takeWhile {α β : Type} (g : α → β) (p : α × β → Bool) :
    ∀ ts : List α, ((ts.zip (ts.map g)).takeWhile p).map Prod.fst = ts.takeWhile (fun y => p (y, g y))
  | [] => rfl
  | a :: rs => by
    simp only [List.map_cons, List.zip_cons_cons, List.takeWhile_cons]
    split <;> simp [zip_takeWhile g p rs]

theorem zip_dropWhile {α β : Type} (g : α → β) (p : α × β → Bool) :
    ∀ ts : List α, ((ts.zip (ts.map g)).dropWhile p).map Prod.fst = ts.dropWhile (fun y => p (y, g y))
  | [] => rfl
  | a :: rs => by
    simp only [List.map_cons, List.zip_cons_cons, List.dropWhile_cons]
    split
    · exact zip_dropWhile g p rs
    · rw [List.map_cons, List.map_fst_zip (by simp)]

/-- The spec's ordered insertion of `t` (priority `v`) into `qs`, by the
priorities `g`. -/
def specIns (qs : List ObjRef) (g : ObjRef → Priority) (v : Priority) (t : ObjRef) : List ObjRef :=
  qs.takeWhile (fun y => @decide (g y ≥ v) (Classical.propDecidable _)) ++
    t :: qs.dropWhile (fun y => @decide (g y ≥ v) (Classical.propDecidable _))

/-- `tcb_append` on TCBs: the ordered insertion by the spec's priorities. -/
theorem tcbAppend_eq {σ : State Z} {t : ObjRef} {xt : Tcb} (hkt : σ.kheap t = some (.tcb xt))
    (qs : List ObjRef) (g : ObjRef → Priority)
    (hq : ∀ y ∈ qs, ∃ x, σ.kheap y = some (.tcb x) ∧ x.tcbPriority = g y) :
    tcbAppend (Z := Z) t qs σ = ({(specIns qs g xt.tcbPriority t, σ)}, False) := by
  unfold tcbAppend orderedInsert
  rw [nd_bind_one (getsThe_threadRead _ hkt),
    nd_bind_one (mapM_one (fun t' => NonDet.getsThe (threadRead (Z := Z) Tcb.tcbPriority t')) g qs
      (fun y hy => by obtain ⟨x, hx, e⟩ := hq y hy; rw [getsThe_threadRead _ hx, e])),
    nd_pure_bind', nd_pure_bind']
  show ({(_, σ)}, False) = _
  congr
  simp only [List.map_append, List.map_cons, zip_takeWhile, zip_dropWhile, List.append_assoc,
    List.singleton_append, specIns]

theorem tcbNtfnAppend_eq {σ : State Z} {t p : ObjRef} {x : Notification} {xt : Tcb}
    (hk : σ.kheap p = some (.notification x)) (hkt : σ.kheap t = some (.tcb xt)) (g : ObjRef → Priority)
    (hq : ∀ y ∈ ntfnQueueOf x, ∃ x, σ.kheap y = some (.tcb x) ∧ x.tcbPriority = g y) :
    tcbNtfnAppend (Z := Z) t p σ = ({((), updK σ p (.notification
      { x with ntfnObj := .waitingNtfn (specIns (ntfnQueueOf x) g xt.tcbPriority t) }))}, False) := by
  unfold tcbNtfnAppend
  rw [nd_bind_one (getNotification_eq hk), nd_pure_bind', nd_bind_one (tcbAppend_eq hkt _ g hq)]
  exact setNotification_eq _ hk

end Spec

/-! ## Lists -/

theorem takeWhile_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.takeWhile_cons, h a List.mem_cons_self,
      takeWhile_congr' (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem dropWhile_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.dropWhile p = l.dropWhile q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.dropWhile_cons, h a List.mem_cons_self,
      dropWhile_congr' (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem mem_insPrio_sorted {pr : U64 → U64} {p t : U64} {xs : List U64} (h : PrioSorted pr xs) {y : U64}
    (hy : y ∈ insPrio pr p t xs) : y = t ∨ y ∈ xs := by
  rw [insPrio_eq_sorted pr p t xs h] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact Or.inr ((List.takeWhile_sublist _).subset hy)
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr ((List.dropWhile_suffix _).subset hy)

theorem insPrio_ne_nil {pr : U64 → U64} {p t : U64} {xs : List U64} (h : PrioSorted pr xs) :
    insPrio pr p t xs ≠ [] := by
  rw [insPrio_eq_sorted pr p t xs h]; simp

theorem prioSorted_congr {pr pr' : U64 → U64} {xs : List U64} (h : PrioSorted pr xs)
    (he : ∀ y ∈ xs, pr' y = pr y) : PrioSorted pr' xs :=
  h.imp_of_mem fun ha hb hab => by rw [he _ ha, he _ hb]; exact hab


/-- The priority of the TCB at `y` in the spec's heap (0 if none). -/
def prioOf (σ : Fl4SpecA64.State Unit) (y : Fl4SpecA64.ObjRef) : Fl4SpecA64.Priority :=
  match σ.kheap y with
  | some (.tcb z) => z.tcbPriority
  | _ => 0

/-- The queue of a related notification, whatever its state. -/
theorem NtfnObjRel.queue {m : U64 → U64} {T : Set U64} {n : U64} {o : Fl4SpecA64.Ntfn} (h : NtfnObjRel m T n o) :
    ∃ xs, QueueRel m T .Ep (qOf m n) xs ∧ o.ntfnQueue = xs.map specPtr ∧ ∀ y ∈ xs, BlockedOn m n y := by
  cases o with
  | idleNtfn => exact ⟨[], h.2, rfl, by simp⟩
  | activeNtfn b => exact ⟨[], h.2.1, rfl, by simp⟩
  | waitingNtfn q =>
    obtain ⟨-, xs, -, rfl, h2, h3⟩ := h
    exact ⟨xs, h2, rfl, h3⟩

/-! ## `receive_signal` -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

/-- Receiving from an active notification: the badge register and the
notification after the two writes, related to the spec's. -/
theorem recv_active_prefix (hP : NPlaced T N) {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : NtfnStateRel N T (L.mem s) σ) {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge}
    (hact : x.ntfnObj = .activeNtfn b0) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) :
    let s1 := L.wr s (badgeRegA t) (L.mem s (nBadgeA n))
    let s2 := L.wr s1 (epTSA n) ((L.mem s1 (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))
    let σ1 := updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))
    let σ2 := updK σ1 (specPtr n) (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))
    Fl4SpecA64.asUser (Z := Unit) (specPtr t) (Fl4SpecA64.setRegister Fl4SpecA64.badge_register b0) σ = ({((), σ1)}, False) ∧
    Fl4SpecA64.setNotification (Z := Unit) (specPtr n) (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x) σ1 =
      ({((), σ2)}, False) ∧
    NtfnStateRel N T (L.mem s2) σ2 ∧ WritesIn st s s2 (NWrite N T) ∧ NtfnStep σ σ2 := by
  intro s1 s2 σ1 σ2
  have hx := hR.at_ntfn hn hk
  have hb0 : (L.mem s (nBadgeA n)).bv = b0 := by
    have := hx.obj; rw [hact] at this; exact this.2.2
  obtain ⟨hR1, hW1, hS1⟩ := set_badge_reg_rel hP hR ht hkt (L.mem s (nBadgeA n))
  rw [hb0] at hR1 hS1
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  have hk1 : σ1.kheap (specPtr n) = some (.notification x) := by simp [σ1, hnt, hk]
  obtain ⟨hR2, hW2, hS2⟩ := set_idle_rel hP hR1 hn hk1 hact
  exact ⟨asUser_setRegister_eq _ _ hkt, setNotification_eq _ hk1, hR2,
    (hW1.trans hW2).mono (fun _ h => by rcases h with h | h <;> exact h), hS1.trans hS2⟩

/-- (gen 12, Architect 01:39Z) The local-core preconditions of `recvTail` / `completeTail` after the receive prefix:
the thread's core by `coreKeep`, the donation clause by `donLocalKeep` (the notification's SC pointer kept). -/
theorem recv_prefix_local (hO : SchedOpsA st ar N T SR DL) {s s2 : S} {σ : Fl4SpecA64.State Unit}
    {t n : U64} {x : Fl4SpecA64.Notification} {xt : Fl4SpecA64.Tcb} (hR : NtfnStateRel N T (L.mem s) σ)
    {b0 : Fl4SpecA64.Badge}
    (hR2 : NtfnStateRel N T (L.mem s2) (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0)))
      (specPtr n) (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))))
    (hSR : SR s σ)
    (hSR2 : SR s2 (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0)))
      (specPtr n) (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))))
    (ht : t ∈ T) (hn : n ∈ N) (hk : σ.kheap (specPtr n) = some (.notification x))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hnt : specPtr n ≠ specPtr t)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) :
    L.mem s2 (affA t) = L.cpu s2 ∧ DL s2 n := by
  have hK2 : NScK σ (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0)))
      (specPtr n) (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))) :=
    (NScK.upd (fun z h => by rw [hkt] at h; cases h) _).trans
      (NScK.updN (x := x) (by rw [updK_kheap, Function.update_of_ne hnt, hk]) _ rfl)
  exact ⟨(hO.coreKeep _ _ _ _ hSR hSR2).onCore ht hon,
    hO.donLocalKeep _ _ _ _ n hn hR hR2 hSR hSR2 (nsc_word hR hR2 hn hK2) hdl⟩

/-- **Receive on an active notification**: the badge goes to the badge
register, the notification becomes idle, then the scheduler tail. -/
theorem receive_signal_active (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (blk : Bool) (cb : Fl4SpecA64.Badge) (cr : Fl4SpecA64.CapRights) (hNQ : NotQueued σ (specPtr t))
    (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) :
    notification.receive_signal st ar s a t n blk ⦃ r =>
      ¬ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) blk σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) blk σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨xt, hkt, -⟩ := hR.tcb t ht
  obtain ⟨e1, e2, hR2, hW, hS⟩ := recv_active_prefix (st := st) hP hR ht hn hk hact hkt
  have hspec : Fl4SpecA64.receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr n) cb cr) blk σ =
      specRecvTail (specPtr t) (specPtr n) (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))) (specPtr n)
        (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))) := by
    rw [receiveSignal_cap hk]
    simp only [hact]
    rw [nd_bind_one e1, nd_bind_one e2]
  rw [hspec]
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  have hSR2 := hH.stable _ _ _ _ hSR hW hS (Endp.NoBlockE.recvPrefix hkt hnt _ _ _)
  have hloc := recv_prefix_local hO hR hR2 hSR hSR2 ht hn hk hkt hnt hon hdl
  have hNQ2 := hNQ
  have hRun2 : ∀ z, (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))) (specPtr n)
      (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))).kheap (specPtr t) = some (.tcb z) →
      Fl4SpecA64.runnable z.tcbState = true := by
    intro y hy
    simp only [updK_kheap, Function.update_apply, Ne.symm hnt, ↓reduceIte] at hy
    cases hy; exact hRun xt hkt
  have hsa : stOf (L.mem s) n = obj.NTFN_ACTIVE := stOf_active hx.obj hact
  unfold notification.receive_signal
  step
  have hi : ¬ L.epState s n = obj.NTFN_IDLE := by
    rw [epState_eq, hsa, ntfn_consts.1, ntfn_consts.2.2]; decide
  have hw' : ¬ L.epState s n = obj.NTFN_WAITING := by
    rw [epState_eq, hsa, ntfn_consts.2.1, ntfn_consts.2.2]; decide
  rw [st_post]
  simp only [hi, hw', ↓reduceIte]
  step
  step
  step
  subst_vars
  refine WP.spec_mono (hO.recvTail _ a _ t n hR2 hSR2 ht hn hNQ2 hRun2 hloc.1 hloc.2) ?_
  rintro r ⟨hnf, σ', hm, hf, hv, hS'⟩
  exact ⟨hnf, σ', hm, hR2.frame hP hf hv, hS'⟩

variable (st) in
/-- (gen 14) The state after the active receive's two writes (the badge register, the notification idle). -/
def rsPreA (s : S) (t n : U64) : S :=
  L.wr (L.wr s (badgeRegA t) (L.mem s (nBadgeA n))) (epTSA n)
    ((L.mem (L.wr s (badgeRegA t) (L.mem s (nBadgeA n))) (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))

/-- (gen 14) The spec's state after `complete_signal`'s badge register and notification writes. -/
def rsPreσA (σ : Fl4SpecA64.State Unit) (t n : Fl4SpecA64.ObjRef) (xt : Fl4SpecA64.Tcb)
    (x : Fl4SpecA64.Notification) (b0 : Fl4SpecA64.Badge) : Fl4SpecA64.State Unit :=
  updK (updK σ t (.tcb (setReg xt Fl4SpecA64.badge_register b0))) n
    (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))

/-- An extra caller relation carried through the scheduler tail of `complete_signal`. -/
abbrev CompleteTailFrameA (st : machine.Store S) (ar : machine.Arch A) [L : LawfulStore st]
    (N T : Set U64) (SR : S → Fl4SpecA64.State Unit → Prop) (DL : S → U64 → Prop)
    (Extra : S → Fl4SpecA64.State Unit → Prop) : Prop :=
  ∀ s a σ t n, NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T → n ∈ N →
    NotQueued σ (specPtr t) →
    (∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true) →
    L.mem s (affA t) = L.cpu s → DL s n → Extra s σ →
    TailRef st N T (fun s σ => SR s σ ∧ Extra s σ) Prod.fst s σ
      (rustCompleteTail st ar s a t n) (specCompleteTail (specPtr t) (specPtr n))

/-- The active notification completion with a caller relation established after the two prefix writes. -/
theorem complete_signal_of_frame {Extra : S → Fl4SpecA64.State Unit → Prop}
    (hO : SchedOpsA st ar N T SR DL) (tail : CompleteTailFrameA st ar N T SR DL Extra) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hNQ : NotQueued σ (specPtr t)) (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n)
    (hSR2 : SR (rsPreA st s t n) (rsPreσA σ (specPtr t) (specPtr n) xt x b0))
    (hExtra : Extra (rsPreA st s t n) (rsPreσA σ (specPtr t) (specPtr n) xt x b0)) :
    notification.complete_signal st ar s a n t ⦃ r =>
      ¬ (Fl4SpecA64.completeSignal (specPtr n) (specPtr t) σ).2 ∧ ∃ σ', ((), σ') ∈ (Fl4SpecA64.completeSignal (specPtr n) (specPtr t) σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ∧ Extra r.1 σ' ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨e1, e2, hR2, -, -⟩ := recv_active_prefix (st := st) hP hR ht hn hk hact hkt
  have hspec : Fl4SpecA64.completeSignal (Z := Unit) (specPtr n) (specPtr t) σ =
      specCompleteTail (specPtr t) (specPtr n) (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))) (specPtr n)
        (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))) := by
    unfold Fl4SpecA64.completeSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hact]
    rw [nd_bind_one e1, nd_bind_one e2]
    rfl
  rw [hspec]
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  have hloc := recv_prefix_local hO hR hR2 hSR hSR2 ht hn hk hkt hnt hon hdl
  have hNQ2 := hNQ
  have hRun2 : ∀ z, (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))) (specPtr n)
      (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))).kheap (specPtr t) = some (.tcb z) →
      Fl4SpecA64.runnable z.tcbState = true := by
    intro y hy
    simp only [updK_kheap, Function.update_apply, Ne.symm hnt, ↓reduceIte] at hy
    cases hy; exact hRun xt hkt
  have hsa : stOf (L.mem s) n = obj.NTFN_ACTIVE := stOf_active hx.obj hact
  have ht0 : t ≠ 0#u64 := fun e => (hP.tcb t ht).ne0 (by rw [e]; rfl)
  unfold notification.complete_signal
  step
  simp only [b_post, ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
  step
  rw [i_post, epState_eq, hsa]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step
  step
  step
  subst_vars
  refine WP.spec_mono (tail _ a _ t n hR2 hSR2 ht hn hNQ2 hRun2 hloc.1 hloc.2 hExtra) ?_
  rintro r ⟨hnf, σ', hm, hf, hv, hS', hE'⟩
  exact ⟨hnf, σ', hm, hR2.frame hP hf hv, hS', hE'⟩


/-- The active notification completion with the scheduler relation established after the prefix. -/
theorem complete_signal_of (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hNQ : NotQueued σ (specPtr t)) (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n)
    (hSR2 : SR (rsPreA st s t n) (rsPreσA σ (specPtr t) (specPtr n) xt x b0)) :
    notification.complete_signal st ar s a n t ⦃ r =>
      ¬ (Fl4SpecA64.completeSignal (specPtr n) (specPtr t) σ).2 ∧ ∃ σ', ((), σ') ∈ (Fl4SpecA64.completeSignal (specPtr n) (specPtr t) σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have tail : CompleteTailFrameA st ar N T SR DL (fun _ _ => True) := by
    intro s a σ t n hRN hSR ht hn hNQ hRun hon hdl _
    refine WP.spec_mono (hO.completeTail s a σ t n hRN hSR ht hn hNQ hRun hon hdl) ?_
    rintro r ⟨hf, σ', hm, hW, hK, hS'⟩
    exact ⟨hf, σ', hm, hW, hK, hS', trivial⟩
  refine WP.spec_mono
    (complete_signal_of_frame hO tail hP s a σ hR hSR ht hn hk hact hkt hNQ hRun hon hdl hSR2 trivial) ?_
  rintro r ⟨hf, σ', hm, hRN', hS', _⟩
  exact ⟨hf, σ', hm, hRN', hS'⟩

/-- **`complete_signal` on an active notification** (bound notification at
the end of a receive): as the active receive, with `complete_signal`'s
tail. -/
theorem complete_signal_active (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    (hNQ : NotQueued σ (specPtr t)) (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) :
    notification.complete_signal st ar s a n t ⦃ r =>
      ¬ (Fl4SpecA64.completeSignal (specPtr n) (specPtr t) σ).2 ∧ ∃ σ', ((), σ') ∈ (Fl4SpecA64.completeSignal (specPtr n) (specPtr t) σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  obtain ⟨xt, hkt, -⟩ := hR.tcb t ht
  obtain ⟨-, -, -, hW, hS⟩ := recv_active_prefix (st := st) hP hR ht hn hk hact hkt
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  exact complete_signal_of hO hP s a σ hR hSR ht hn hk hact hkt hNQ hRun hon hdl
    (hH.stable _ _ _ _ hSR hW hS (Endp.NoBlockE.recvPrefix hkt hnt _ _ _))

end

/-! ## The blocking receive -/

/-- The spec's blocking receive on a notification that is not active, up to `maybe_return_sc` (stated for any object
names). -/
theorem receiveSignalBlocked_eq {σ : Fl4SpecA64.State Unit} {t n : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Notification}
    {xt : Fl4SpecA64.Tcb} (hk : σ.kheap n = some (.notification x)) (hkt : σ.kheap t = some (.tcb xt)) (hnt : n ≠ t)
    (g : Fl4SpecA64.ObjRef → Fl4SpecA64.Priority)
    (hq : ∀ y ∈ Fl4SpecA64.ntfnQueueOf x, ∃ z, (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n }))
      t).kheap y = some (.tcb z) ∧ z.tcbPriority = g y) :
    Fl4SpecA64.receiveSignalBlocked (Z := Unit) t n true σ = Fl4SpecA64.maybeReturnSc n t
      (updK (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t) n
        (.notification { x with ntfnObj := .waitingNtfn (specIns (Fl4SpecA64.ntfnQueueOf x) g xt.tcbPriority t) })) := by
  have hk2 : (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t).kheap n =
      some (.notification x) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt2 : (stsAct (updK σ t (.tcb { xt with tcbState := .blockedOnNotification n })) t).kheap t =
      some (.tcb { xt with tcbState := .blockedOnNotification n }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  unfold Fl4SpecA64.receiveSignalBlocked
  simp only [↓reduceIte]
  rw [nd_bind_one (setThreadState_eq _ hkt), nd_bind_one (tcbNtfnAppend_eq hk2 hkt2 g hq)]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

theorem tsCode_six {ts : Fl4SpecA64.ThreadState} (h : tsCode ts = 6) : ∃ m, ts = .blockedOnNotification m :=
  tsCode_six' h

/-- A TCB not blocked on a notification is in no notification queue. -/
theorem not_member {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : NtfnStateRel N T m σ) {t : U64} (ht : t ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hnb : ∀ m, xt.tcbState ≠ .blockedOnNotification m) :
    ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → (specPtr t) ∉ z.ntfnObj.ntfnQueue := by
  intro n hn z hz hm
  obtain ⟨-, h6, -⟩ := (hR.at_ntfn hn hz).obj.blocked hm
  have := (hR.at_tcb ht hkt).st
  rw [h6] at this
  obtain ⟨m', e⟩ := tsCode_six this.symm
  exact hnb m' e

theorem six_val : sched.TS_BLOCKED_ON_NTFN.val = 6 := by unfold sched.TS_BLOCKED_ON_NTFN; rfl

theorem prio_ge_iff (p q : U64) (v g : Fl4SpecA64.Priority) (hp : p.val = v.toNat) (hq : q.val = g.toNat) :
    (!decide (p > q)) = decide (g ≥ v) := by
  have e1 : (p > q) ↔ g.toNat < v.toNat := by rw [gt_iff_val, hp, hq]
  have e2 : (g ≥ v) ↔ v.toNat ≤ g.toNat := BitVec.le_def
  by_cases h : v.toNat ≤ g.toNat
  · have h1 : ¬ p > q := fun h' => by have := e1.1 h'; omega
    have h2 : g ≥ v := e2.2 h
    simp [h1, h2]
  · have h1 : p > q := e1.2 (by omega)
    have h2 : ¬ g ≥ v := fun h' => h (e2.1 h')
    simp [h1, h2]

/-- The spec's ordered insertion of `t` into a priority-sorted queue named by `specPtr` is FL4's `insPrio`
(priorities related by `m`). -/
theorem specIns_map {σ2 : Fl4SpecA64.State Unit} {m : U64 → U64} {xs : List U64} {t : U64}
    {pt : Fl4SpecA64.Priority} (hsorted : PrioSorted (fun y => m (prioA y)) xs) (hpt : (m (prioA t)).val = pt.toNat)
    (hpr : ∀ y ∈ xs, ∃ z, σ2.kheap (specPtr y) = some (.tcb z) ∧ (m (prioA y)).val = z.tcbPriority.toNat) :
    specIns (xs.map specPtr) (prioOf σ2) pt (specPtr t) =
      (insPrio (fun y => m (prioA y)) (m (prioA t)) t xs).map specPtr := by
  rw [specIns, List.takeWhile_map, List.dropWhile_map]
  simp only [insPrio_eq_sorted _ _ t xs hsorted, List.map_append, List.map_cons]
  have hc : ∀ y ∈ xs, ((fun y => @decide (prioOf σ2 y ≥ pt) (Classical.propDecidable _)) ∘ specPtr) y =
      (fun y => !decide (m (prioA t) > m (prioA y))) y := by
    intro y hy
    obtain ⟨z, hz, hzr⟩ := hpr y hy
    have hpz : prioOf σ2 (specPtr y) = z.tcbPriority := by simp [prioOf, hz]
    simp only [Function.comp, hpz]
    convert (prio_ge_iff _ _ _ _ hpt hzr).symm using 2
  rw [takeWhile_congr' hc, dropWhile_congr' hc]

/-- The blocking receive's `ntfn_append`: the notification related to the waiting one with FL4's insertion. -/
theorem block_append (hP : NPlaced T N) (s s2 s3 : S) (σ2 : Fl4SpecA64.State Unit) {t n : U64} (ht : t ∈ T)
    (hn : n ∈ N) {x : Fl4SpecA64.Notification} {xt : Fl4SpecA64.Tcb}
    (hk2 : σ2.kheap (specPtr n) = some (.notification x))
    (hkt2 : σ2.kheap (specPtr t) = some (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) }))
    {xs : List U64} (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs) (hxs : x.ntfnObj.ntfnQueue = xs.map specPtr)
    (htxs : t ∉ xs) (hsorted : PrioSorted (fun y => L.mem s (prioA y)) xs)
    (hwp : ∀ y ∈ T, y ≠ t → L.mem s2 (prioA y) = L.mem s (prioA y))
    (hf3 : FootEq N T (L.mem s2) (L.mem s3)) (hR3 : NtfnStateRel N T (L.mem s3) σ2) :
    notification.ntfn_append st s3 n t ⦃ s4 => NtfnStateRel N T (L.mem s4) (updK σ2 (specPtr n) (.notification
        { x with ntfnObj := .waitingNtfn ((insPrio (fun y => L.mem s3 (prioA y)) (L.mem s3 (prioA t)) t xs).map specPtr) }))
      ∧ WritesIn st s3 s4 (NWrite N T) ⦄ := by
  obtain ⟨xs3, hQ3, hxs3, hB3⟩ := (hR3.at_ntfn hn hk2).obj.queue
  have e3 : xs3 = xs := by
    rw [hxs] at hxs3
    exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs3).symm
  subst e3
  have hxt3 := hR3.at_tcb ht hkt2
  -- priorities agree with those of `s`
  have hpr : ∀ y ∈ xs3, L.mem s3 (prioA y) = L.mem s (prioA y) := by
    intro y hy
    have hyT := hQ.mem y hy
    have hyt : y ≠ t := fun e => htxs (e ▸ hy)
    exact (hf3.tfields hP hyT).prio.trans (hwp y hyT hyt)
  have hsorted3 : PrioSorted (fun y => L.mem s3 (prioA y)) xs3 := prioSorted_congr hsorted hpr
  refine WP.spec_mono (ntfn_append_full hP s3 hn t xs3 hQ3 ht htxs) ?_
  rintro s4 ⟨hA1, hA2, hA3⟩
  set ys := insPrio (fun y => L.mem s3 (prioA y)) (L.mem s3 (prioA t)) t xs3
  have hblk3 : L.mem s3 (tBlockA t) = n := specPtr_inj (hxt3.blk (specPtr n) rfl)
  have hR4 : NtfnStateRel N T (L.mem s4)
      (updK σ2 (specPtr n) (.notification { x with ntfnObj := .waitingNtfn (ys.map specPtr) })) := by
    have hx2 := hR3.at_ntfn hn hk2
    refine hR3.upd_ntfn hn _ hA3.ntfn hA3.tcb (fun y hy hb => hA3.links y hy ?_) ⟨?_, ?_, ?_, ?_⟩
    · intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hb hblk3
      · exact hb (hB3 y hm).2
    · refine ⟨hA2, ys, insPrio_ne_nil hsorted3, rfl, hA1, fun y hy => ?_⟩
      have hyT : y ∈ T := by
        rcases mem_insPrio_sorted hsorted3 hy with rfl | hy'
        · exact ht
        · exact hQ.mem y hy'
      have e := hA3.tcb y hyT
      rcases mem_insPrio_sorted hsorted3 hy with rfl | hy'
      · exact ⟨by rw [e.st, hxt3.st]; rfl, by rw [e.blk]; exact hblk3⟩
      · exact ⟨by rw [e.st]; exact (hB3 y hy').1, by rw [e.blk]; exact (hB3 y hy').2⟩
    · show x.ntfnBoundTcb = _; rw [hA3.bound]; exact hx2.bound
    · rw [hA3.bound]; exact hx2.bound_mem
    · show x.ntfnSc = _; rw [hA3.sc]; exact hx2.sc
  exact ⟨hR4, hA3.foot⟩

/-- The spec side of the blocking receive, down to `maybe_return_sc`. -/
theorem block_spec_eq {σ σ2 : Fl4SpecA64.State Unit} {t n : U64} {x : Fl4SpecA64.Notification} {xt : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (hσ2 : stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) })) (specPtr t) =
      σ2)
    (hq : ∀ y ∈ Fl4SpecA64.ntfnQueueOf x, ∃ z, σ2.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ2 y)
    {l : List Fl4SpecA64.ObjRef} (hl : specIns (Fl4SpecA64.ntfnQueueOf x) (prioOf σ2) xt.tcbPriority (specPtr t) = l)
    (cb : Fl4SpecA64.Badge) (cr : Fl4SpecA64.CapRights) :
    Fl4SpecA64.receiveSignal (Z := Unit) (specPtr t) (.notificationCap (specPtr n) cb cr) true σ =
      Fl4SpecA64.maybeReturnSc (specPtr n) (specPtr t) (updK σ2 (specPtr n) (.notification
        { x with ntfnObj := .waitingNtfn l })) := by
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  rw [receiveSignal_notActive hk hna,
    receiveSignalBlocked_eq hk hkt hnt (prioOf σ2) (by rw [hσ2]; exact hq), hσ2, hl]

/-- What blocking `t` on `n` changes (`BlockStep`), at the spec state after the notification update. -/
theorem block_step {σ σ2 : Fl4SpecA64.State Unit} {t n : U64} {x : Fl4SpecA64.Notification} {xt : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkt2 : σ2.kheap (specPtr t) = some (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) }))
    (hkoth : ∀ p, p ≠ specPtr t → σ2.kheap p = σ.kheap p)
    (hsa2 : σ2.schedulerAction = σ.schedulerAction ∨ σ2.schedulerAction = .chooseNewThread)
    (hct2 : σ2.curTime = σ.curTime) (hrq2 : σ2.releaseQueue = σ.releaseQueue) (y : Fl4SpecA64.Notification) :
    BlockStep σ (updK σ2 (specPtr n) (.notification y)) (specPtr t) (specPtr n) := by
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  refine ⟨hsa2, hct2, hrq2, fun p h1 h2 => ?_, ⟨x, y, hk, by rw [updK_kheap, Function.update_self]⟩,
    ⟨xt, { xt with tcbState := .blockedOnNotification (specPtr n) }, hkt,
      by rw [updK_kheap, Function.update_of_ne (Ne.symm hnt), hkt2], rfl, rfl⟩⟩
  rw [updK_kheap, Function.update_of_ne h2, hkoth p h1]

/-- **The blocking receive after `schedule_tcb`**: the priority-ordered insertion, the notification made waiting,
then `maybe_return_sched_context` (`σ2`: the spec state `set_thread_state` leaves; a separate declaration, so the
kernel checks it apart from the state-word part, see `wake_spine`). -/
theorem block_tail (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    (s s2 s3 : S) (a : A) (σ σ2 : Fl4SpecA64.State Unit) {t n : U64} (ht : t ∈ T) (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} {xt : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr n) = some (.notification x))
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (hσ2 : stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) })) (specPtr t) =
      σ2)
    (hk2 : σ2.kheap (specPtr n) = some (.notification x))
    (hkt2 : σ2.kheap (specPtr t) = some (.tcb { xt with tcbState := .blockedOnNotification (specPtr n) }))
    (hkoth : ∀ p, p ≠ specPtr t → σ2.kheap p = σ.kheap p)
    (hsa2 : σ2.schedulerAction = σ.schedulerAction ∨ σ2.schedulerAction = .chooseNewThread)
    (hct2 : σ2.curTime = σ.curTime) (hrq2 : σ2.releaseQueue = σ.releaseQueue) (hid2 : σ2.idleThread = σ.idleThread)
    {xs : List U64} (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs) (hxs : x.ntfnObj.ntfnQueue = xs.map specPtr)
    (htxs : t ∉ xs) (hsorted : PrioSorted (fun y => L.mem s (prioA y)) xs)
    (hwp : ∀ y ∈ T, y ≠ t → L.mem s2 (prioA y) = L.mem s (prioA y))
    (hf3 : FootEq N T (L.mem s2) (L.mem s3)) (hR3 : NtfnStateRel N T (L.mem s3) σ2) (hS3 : SR s3 σ2)
    (cb : Fl4SpecA64.Badge) (cr : Fl4SpecA64.CapRights) (hAR : ActReady σ) (hnidle : (specPtr t) ≠ σ.idleThread) :
    (do
      let s4 ← notification.ntfn_append st s3 n t
      let s5 ← notification.maybe_return_sched_context st s4 n t
      ok (s5, a)) ⦃ r =>
      ¬ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) true σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) true σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  refine WP.spec_bind (block_append hP s s2 s3 σ2 ht hn hk2 hkt2 hQ hxs htxs hsorted hwp hf3 hR3) ?_
  rintro s4 ⟨hR4, hW4⟩
  have hsorted3 : PrioSorted (fun y => L.mem s3 (prioA y)) xs := prioSorted_congr hsorted (fun y hy =>
    (hf3.tfields hP (hQ.mem y hy)).prio.trans (hwp y (hQ.mem y hy) (fun e => htxs (e ▸ hy))))
  have hq : ∀ y ∈ Fl4SpecA64.ntfnQueueOf x, ∃ z, σ2.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ2 y := by
    intro y hy
    have hy' : y ∈ x.ntfnObj.ntfnQueue := hy
    rw [hxs] at hy'
    obtain ⟨y', hy'x, rfl⟩ := List.mem_map.1 hy'
    obtain ⟨z, hz, -⟩ := hR3.tcb y' (hQ.mem y' hy'x)
    exact ⟨z, hz, by simp [prioOf, hz]⟩
  have hlist := specIns_map (σ2 := σ2) hsorted3 (hR3.at_tcb ht hkt2).prio (fun y hy => by
    obtain ⟨z, hz, hzr⟩ := hR3.tcb y (hQ.mem y hy)
    exact ⟨z, hz, hzr.prio⟩)
  have hq' : Fl4SpecA64.ntfnQueueOf x = xs.map specPtr := hxs
  rw [block_spec_eq hk hkt hna hσ2 hq
    (l := (insPrio (fun y => L.mem s3 (prioA y)) (L.mem s3 (prioA t)) t xs).map specPtr) (by rw [hq']; exact hlist) cb cr]
  have hSR4 := hH.stable _ _ _ _ hS3 hW4 (NtfnStep.ntfnK
      (y := { x with ntfnObj := .waitingNtfn ((insPrio (fun y => L.mem s3 (prioA y)) (L.mem s3 (prioA t)) t xs).map specPtr) })
      hk2 rfl rfl) (Endp.NoBlockE.ntfnK _ _ _)
  refine WP.spec_bind (hO.returnSc s4 σ _ t n hR4 hSR4 ht hn hAR
    (block_step hk hkt hkt2 hkoth hsa2 hct2 hrq2 _) (by
      show specPtr t ≠ σ2.idleThread
      rw [hid2]; exact hnidle)) ?_
  rintro s5 ⟨hnf, σ', hm, hf, hv, hS⟩
  simp only [WP.spec_ok]
  exact ⟨hnf, σ', hm, hR4.frame hP hf hv, hS⟩

/-- **Blocking receive** on an idle or waiting notification. -/
theorem receive_signal_block (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : ∀ m, xt.tcbState ≠ .blockedOnNotification m)
    {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x))
    (hna : ∀ b, x.ntfnObj ≠ .activeNtfn b)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs → PrioSorted (fun y => L.mem s (prioA y)) xs)
    (cb : Fl4SpecA64.Badge) (cr : Fl4SpecA64.CapRights) (hAR : ActReady σ) (hNQ : NotQueued σ (specPtr t))
    (hRB : RelIfBound σ (specPtr t)) (hsane : ∀ u, σ.schedulerAction = .switchThread u → u ≠ (specPtr t))
    (hnidle : (specPtr t) ≠ σ.idleThread) :
    notification.receive_signal st ar s a t n true ⦃ r =>
      ¬ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) true σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) true σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hx := hR.at_ntfn hn hk
  have hxt := hR.at_tcb ht hkt
  have hnm := not_member hR ht hkt hnb
  -- the queue
  obtain ⟨xs, hQ, hxs, hB, hst⟩ : ∃ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) n) xs ∧
      x.ntfnObj.ntfnQueue = xs.map specPtr ∧ (∀ y ∈ xs, BlockedOn (L.mem s) n y) ∧
      (stOf (L.mem s) n = obj.NTFN_IDLE ∨ stOf (L.mem s) n = obj.NTFN_WAITING) := by
    have := hx.obj
    cases h : x.ntfnObj with
    | idleNtfn =>
      rw [h] at this
      exact ⟨[], this.2, rfl, by simp, Or.inl (stOf_idle (T := T) (h ▸ hx.obj) rfl)⟩
    | waitingNtfn q =>
      rw [h] at this
      obtain ⟨h1, xs, -, rfl, h2, h3⟩ := this
      exact ⟨xs, h2, rfl, h3, Or.inr (stOf_waiting (T := T) (h ▸ hx.obj) rfl)⟩
    | activeNtfn b => exact absurd h (hna b)
  have htxs : t ∉ xs := fun h => hnm n hn x hk (by rw [hxs]; exact List.mem_map_of_mem h)
  have hsorted := hsort xs hQ
  -- step 1: the state and block-object words
  set x1 : Fl4SpecA64.Tcb := { xt with tcbState := .blockedOnNotification (specPtr n) }
  set σ1 := updK σ (specPtr t) (.tcb x1)
  set s2 := L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) (tBlockA t) n
  obtain ⟨hw1, hoth1⟩ := twr_wr (st := st) hP ht (K := 3328#u64) (Or.inl rfl) s sched.TS_BLOCKED_ON_NTFN
  obtain ⟨hw2, hoth2⟩ := twr_wr (st := st) hP ht (K := 3336#u64) (Or.inr (Or.inl rfl))
    (L.wr s (stA t) sched.TS_BLOCKED_ON_NTFN) n
  rw [← stA_eq] at hw1 hoth1
  rw [← tBlockA_eq] at hw2 hoth2
  have hw := hw1.trans hw2
  have hR1 : NtfnStateRel N T (L.mem s2) σ1 := by
    refine hR.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hnm) ⟨?_, ?_, ?_, ?_⟩
    · show (L.mem s2 (stA t)).val = 6
      rw [stA_eq, hoth2 _ (by simp) (by simp) (by simp), ← stA_eq, rd_wr_eq (foot_st hP ht).1, six_val]
    · intro m hm
      cases hm
      show specPtr (L.mem s2 (tBlockA t)) = (specPtr n)
      rw [rd_wr_eq (foot_blk hP ht).1]
    · show (L.mem s2 (badgeRegA t)).bv = badgeOf xt
      rw [badgeRegA_eq, hoth2 _ (by simp) (by simp) (by simp), hoth1 _ (by simp) (by simp) (by simp),
        ← badgeRegA_eq]; exact hxt.badge
    · show (L.mem s2 (prioA t)).val = xt.tcbPriority.toNat
      rw [prioA_eq', hoth2 _ (by simp) (by simp) (by simp), hoth1 _ (by simp) (by simp) (by simp),
        ← prioA_eq']; exact hxt.prio
  have hSR1 := hH.block _ _ _ _ t hSR hNQ hRB hsane hnidle hw.foot (NtfnStep.tcb hkt (.blockedOnNotification (specPtr n)) xt.tcbArch)
    (fun p x y h1 h2 hp => by
      simp only [Function.update_apply, hp, ↓reduceIte] at h2; rw [h1] at h2; cases h2; exact ⟨rfl, id⟩)
  have hnt : (specPtr n) ≠ (specPtr t) := by intro e; rw [e, hkt] at hk; cases hk
  -- `stsAct` names `specPtr t`: generalized away, with the facts used about it
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, stsAct σ1 (specPtr t) = σ2 := ⟨_, rfl⟩
  have hkh2 : σ2.kheap = σ1.kheap := by rw [← hσ2, stsAct_kheap]
  have hk2 : σ2.kheap (specPtr n) = some (.notification x) := by
    rw [hkh2]; simp [σ1, hnt, hk]
  have hkt2 : σ2.kheap (specPtr t) = some (.tcb x1) := by rw [hkh2]; simp [σ1]
  have hsa2 : σ2.schedulerAction = σ1.schedulerAction ∨ σ2.schedulerAction = .chooseNewThread := by
    rw [← hσ2]; exact stsAct_sa _ _
  have hct2 : σ2.curTime = σ1.curTime := by rw [← hσ2]; exact stsAct_curTime _ _
  have hrq2 : σ2.releaseQueue = σ1.releaseQueue := by rw [← hσ2]; exact stsAct_releaseQueue _ _
  have hid2 : σ2.idleThread = σ1.idleThread := by rw [← hσ2]; exact stsAct_idleThread _ _
  have hkv2 : KView σ1 σ2 := by rw [← hσ2]; exact KView.stsAct _ _
  -- step 2: `schedule_tcb`
  have key : (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_NTFN
      let s2 ← obj.Tcb.set_block_obj st t s1 n
      let s3 ← sched.schedule_tcb st s2 t
      let s4 ← notification.ntfn_append st s3 n t
      let s5 ← notification.maybe_return_sched_context st s4 n t
      ok (s5, a)) ⦃ r =>
      ¬ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) true σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.receiveSignal (specPtr t) (.notificationCap (specPtr n) cb cr) true σ).1 ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
    step
    step
    subst s1_post s2_post
    refine WP.spec_bind (hO.scheduleTcb _ σ1 t hR1 hSR1 ht) ?_
    rintro s3 ⟨hf3, hS3⟩
    rw [hσ2] at hS3
    have hR3 : NtfnStateRel N T (L.mem s3) σ2 := hR1.frame hP hf3 hkv2
    exact block_tail hH hO hP s _ s3 a σ σ2 ht hn hk hkt hna hσ2 hk2 hkt2
      (fun p hp => by rw [hkh2]; simp [σ1, hp]) hsa2 hct2 hrq2 hid2 hQ hxs htxs hsorted
      (fun y hyT hyt => (hw.tcb y hyT hyt).prio) hf3 hR3 hS3 cb cr hAR hnidle
  unfold notification.receive_signal
  step
  rw [st_post, epState_eq] at *
  rcases hst with hst | hst
  · simp only [hst, ↓reduceIte]
    exact key
  · simp only [hst, ntfn_consts.1, ntfn_consts.2.1, show (1#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte]
    exact key

end

end

end Fl4ProofsA64.P3.Notif

namespace Fl4ProofsA64.P3.Endp
open Fl4SpecA64 Fl4Spec Classical Fl4ProofsA64.P3.Notif

noncomputable section

variable {Z : Type}

/-- `tcb_ep_append` on TCBs: the ordered insertion by the spec's priorities (x86 `P3/EpSpec`'s, deferred from
`P3/EpSpecA`). -/
theorem tcbEpAppend_eq {σ : State Z} {t p : ObjRef} {x : Endpoint} {xt : Tcb}
    (hk : σ.kheap p = some (.endpoint x)) (hkt : σ.kheap t = some (.tcb xt)) (g : ObjRef → Priority)
    (hq : ∀ y ∈ x.epQueue, ∃ x, σ.kheap y = some (.tcb x) ∧ x.tcbPriority = g y) (isRecv : Bool) :
    tcbEpAppend (Z := Z) t p isRecv σ = ({((), updK σ p (.endpoint
      (updateEpQueue x (specIns x.epQueue g xt.tcbPriority t) isRecv)))}, False) := by
  unfold tcbEpAppend
  rw [nd_bind_one (getEndpoint_eq hk), nd_pure_bind', nd_bind_one (tcbAppend_eq hkt _ g hq)]
  exact setEndpoint_eq _ hk

end

end Fl4ProofsA64.P3.Endp
