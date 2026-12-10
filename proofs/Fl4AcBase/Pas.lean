/-
P4 (DESIGN.md §9, "Integrity, then confidentiality"), S0: **the architecture-independent part of the policy
abstraction and of `integrity`** (l4v `proof/access-control`, `Types.thy` / `Access.thy`, rt commit
`f44de69e426184f5edff14aeb8d8e03385f33c01`). Both `Fl4SpecA64` and `Fl4Spec` (x86_64) are independent libraries
with separate `Cap` / `State` types, so this module is generic over the label type `L` and the object, IRQ, ASID and
domain index types; each architecture instantiates it (`Fl4ProofsA64/P4/AcDefs`).

Contents (l4v name → here):
* `datatype auth` → `Auth` (l4v's twelve, `AAuth ASIDPoolMapsASID` flattened to `asidPoolMapsAsid`; plus one FL4 MCS
  authority, `schedBind`: **FL4 MCS design clause, subject to S1/S2 refinement**, not an l4v transcription).
* `record 'a PAS` (`Types.thy:100`) → `PAS`; `aag_subjects_have_auth_to(_label)` → `PAS.hasAuthTo(Label)`;
  `policy_wellformed` (`Access.thy:~60`) → `PAS.PolicyWf`.
* The state-independent clauses of `integrity_subjects` with their `refl` / `trans`: object closure (`integrity_obj`
  is the reflexive-transitive closure of an atomic step, so it is transitive by construction), `integrity_interrupts`,
  `integrity_ready_queues`, the FL4 MCS release-queue clause, and the memory clauses `integrity_mem` /
  `integrity_device`.

No [J]/[P]/[W] premises. `IntegrityMem.trans` takes the two thread-state facts of l4v's `integrity_trans` proof
(`can_receive_ipc_backward`, `tsos_tro_running`, `auth_ipc_buffers_tro`) as hypotheses; the architecture file proves
them from its atomic-step relation.
-/
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

namespace Fl4AcBase

/-- l4v `auth` (`Types.thy`): what one agent can do to another. `schedBind` is an FL4 MCS addition: the owner of a
scheduling context may bind it to (donate it to) a thread of the target label. -/
inductive Auth where
  | control | receive | syncSend | notify | reset | grant | call | reply | write | read | deleteDerived
  | asidPoolMapsAsid
  | schedBind
  /-- FL4 (S1, Architect ruling 2026-12-06): the label of a thread whose TCB timer fires a notification it is bound to
  (a notification cap with the read right, or a TCB's bound notification) has this authority over that notification. -/
  | timerBound
  /-- FL4 MCS (S0 delta 2, Architect): a notification cap, whatever its rights, may be named by `schedContextBind`
  (`decodeSchedContextBind` checks no `AllowRead`, as in seL4 MCS). -/
  | ntfnBind
  /-- FL4 MCS (S0 delta 7, P1-4): a notification's authority to **donate** the scheduling context it is bound to (to a thread
  waiting on it), and nothing else: it is distinct from `schedBind`, the owner's authority to rewrite a context's links. -/
  | sigDonate
deriving DecidableEq, Repr

/-- l4v `'a auth_graph`. -/
abbrev AuthGraph (L : Type) := Set (L × Auth × L)

/-- l4v `record 'a PAS` (`Types.thy:100`), generic in the object (`O`), IRQ (`I`), ASID (`A`) and domain (`D`) index
types. `mayActivate` etc. are `Prop` (l4v: `bool`). -/
structure PAS (L O I A D : Type) where
  objAbs : O → L
  asidAbs : A → L
  irqAbs : I → L
  policy : AuthGraph L
  subject : L
  mayActivate : Prop
  mayEditReadyQueues : Prop
  maySendIrqs : Prop
  /-- **Policy flag** (with `mayActivate`, `mayEditReadyQueues`, `maySendIrqs`): TCB timers may fire. -/
  mayFireTimers : Prop
  /-- **Policy flag** (Architect ruling Q1; same shape as `maySendIrqs`): the subject may change scheduling domains
  (`invokeDomain`, `setDomain`); `PolicyWf` then requires it to be in every domain. -/
  mayChangeDomains : Prop
  domainAbs : D → Set L
  /-- **FL4 MCS** (S0 delta 3, G15): the labels that may hold a reply cap with the Grant right (kept outside `policy`; a
  grant-bearing reply cap is a link to its target, `PolicyWf`'s closure). -/
  replyGrantLabels : Set L

namespace PAS

variable {L O I A D : Type}

/-- l4v `aag_subjects_have_auth_to`. -/
def hasAuthTo (aag : PAS L O I A D) (subjects : Set L) (a : Auth) (o : O) : Prop :=
  ∃ s ∈ subjects, (s, a, aag.objAbs o) ∈ aag.policy

/-- l4v `aag_subjects_have_auth_to_label`. -/
def hasAuthToLabel (aag : PAS L O I A D) (subjects : Set L) (a : Auth) (l : L) : Prop :=
  ∃ s ∈ subjects, (s, a, l) ∈ aag.policy

/-- l4v `policy_wellformed` (`Access.thy`): `irqs` is `range pasIRQAbs`, `agent` is `pasSubject`. -/
def PolicyWf (aag : PAS L O I A D) : Prop :=
  (∀ a', (aag.subject, .control, a') ∈ aag.policy → aag.subject = a') ∧
  (∀ a, (aag.subject, a, aag.subject) ∈ aag.policy) ∧
  (∀ s r ep, (s, .grant, ep) ∈ aag.policy → (r, .receive, ep) ∈ aag.policy →
      (s, .control, r) ∈ aag.policy ∧ (r, .control, s) ∈ aag.policy) ∧
  (aag.maySendIrqs → ∀ i ntfn, (aag.irqAbs i, .notify, ntfn) ∈ aag.policy →
      (aag.subject, .notify, ntfn) ∈ aag.policy) ∧
  (∀ s ep, (s, .call, ep) ∈ aag.policy → (s, .syncSend, ep) ∈ aag.policy) ∧
  (∀ s r ep, (s, .call, ep) ∈ aag.policy → (r, .receive, ep) ∈ aag.policy → (r, .reply, s) ∈ aag.policy) ∧
  (∀ s r, (s, .reply, r) ∈ aag.policy → (r, .deleteDerived, s) ∈ aag.policy) ∧
  (∀ l1 l2 l3, (l1, .deleteDerived, l2) ∈ aag.policy → (l2, .deleteDerived, l3) ∈ aag.policy →
      (l1, .deleteDerived, l3) ∈ aag.policy) ∧
  (∀ s r ep, (s, .call, ep) ∈ aag.policy → (r, .receive, ep) ∈ aag.policy → (r, .grant, ep) ∈ aag.policy →
      (s, .control, r) ∈ aag.policy ∧ (r, .control, s) ∈ aag.policy) ∧
  -- FL4 MCS design clause (S1, Architect ruling 2026-12-06): a thread waiting on a notification that is bound to a
  -- scheduling context can be handed that context by a signal, so the context's owner may bind it to the waiter.
  (∀ t ntfn sc, (t, .receive, ntfn) ∈ aag.policy → (ntfn, .sigDonate, sc) ∈ aag.policy →
      (sc, .schedBind, t) ∈ aag.policy) ∧
  -- a fired TCB timer signals the notification its thread is bound to, with the timer owner's authority
  (aag.mayFireTimers → ∀ l n, (l, .timerBound, n) ∈ aag.policy → (aag.subject, .notify, n) ∈ aag.policy) ∧
  -- the subject may change domains only if it belongs to every domain
  (aag.mayChangeDomains → ∀ d, aag.subject ∈ aag.domainAbs d) ∧
  -- FL4 MCS (S0 delta 2, G1): a sender may hand the context it is bound to, to a receiver of the endpoint
  (∀ s t ep sc, (s, .syncSend, ep) ∈ aag.policy → (t, .receive, ep) ∈ aag.policy → (sc, .schedBind, s) ∈ aag.policy →
      (sc, .schedBind, t) ∈ aag.policy) ∧
  -- FL4 MCS (S0 delta 2, G1): a reply returns it to the caller
  (∀ t c sc, (t, .reply, c) ∈ aag.policy → (sc, .schedBind, t) ∈ aag.policy → (sc, .schedBind, c) ∈ aag.policy) ∧
  -- FL4 MCS (S0 delta 2, Architect): whoever may bind a notification to a context is the context's peer
  (∀ s n, (s, .ntfnBind, n) ∈ aag.policy → (n, .sigDonate, s) ∈ aag.policy) ∧
  -- FL4 MCS (S0 delta 3, G15): a caller of an endpoint whose receiver may hold a Grant reply cap is linked both ways
  (∀ s t ep, (s, .call, ep) ∈ aag.policy → (t, .receive, ep) ∈ aag.policy → t ∈ aag.replyGrantLabels →
      (s, .control, t) ∈ aag.policy ∧ ∀ a, (t, a, s) ∈ aag.policy)

end PAS

/-! ### Object closure -/

/-- l4v `integrity_obj`: the reflexive-transitive closure of one atomic step. -/
abbrev IntegrityObj {K : Type} (atomic : Option K → Option K → Prop) : Option K → Option K → Prop :=
  Relation.ReflTransGen atomic

theorem IntegrityObj.refl {K : Type} (atomic : Option K → Option K → Prop) (ko : Option K) :
    IntegrityObj atomic ko ko := Relation.ReflTransGen.refl

theorem IntegrityObj.trans {K : Type} {atomic : Option K → Option K → Prop} {a b c : Option K}
    (h1 : IntegrityObj atomic a b) (h2 : IntegrityObj atomic b c) : IntegrityObj atomic a c :=
  Relation.ReflTransGen.trans h1 h2

/-! ### Interrupts, ready queues, release queue -/

/-- l4v `integrity_interrupts`: `v` is the (IRQ node, state) pair of one IRQ. -/
def IntegrityIrq {L O I A D V : Type} (aag : PAS L O I A D) (subjects : Set L) (i : I) (v v' : V) : Prop :=
  v = v' ∨ aag.irqAbs i ∈ subjects

theorem IntegrityIrq.refl {L O I A D V : Type} (aag : PAS L O I A D) (subjects : Set L) (i : I) (v : V) :
    IntegrityIrq aag subjects i v v := Or.inl rfl

theorem IntegrityIrq.trans {L O I A D V : Type} {aag : PAS L O I A D} {subjects : Set L} {i : I} {v v' v'' : V}
    (h1 : IntegrityIrq aag subjects i v v') (h2 : IntegrityIrq aag subjects i v' v'') :
    IntegrityIrq aag subjects i v v'' := by
  rcases h1 with rfl | h
  · exact h2
  · exact Or.inr h

/-- l4v `integrity_ready_queues`: the threads of a queue whose domain label is outside `subjects` can only grow at
the front, unless `pasMayEditReadyQueues`. -/
def IntegrityRq {L O I A D T : Type} (aag : PAS L O I A D) (subjects queueLabels : Set L) (rq rq' : List T) :
    Prop :=
  aag.mayEditReadyQueues ∨ (queueLabels ∩ subjects = ∅ → ∃ ts, ts ++ rq = rq')

theorem IntegrityRq.refl {L O I A D T : Type} (aag : PAS L O I A D) (subjects queueLabels : Set L) (rq : List T) :
    IntegrityRq aag subjects queueLabels rq rq := Or.inr fun _ => ⟨[], rfl⟩

theorem IntegrityRq.trans {L O I A D T : Type} {aag : PAS L O I A D} {subjects queueLabels : Set L}
    {rq rq' rq'' : List T}
    (h1 : IntegrityRq aag subjects queueLabels rq rq') (h2 : IntegrityRq aag subjects queueLabels rq' rq'') :
    IntegrityRq aag subjects queueLabels rq rq'' := by
  rcases h1 with h | h
  · exact Or.inl h
  rcases h2 with h' | h'
  · exact Or.inl h'
  refine Or.inr fun hd => ?_
  obtain ⟨a, ha⟩ := h hd
  obtain ⟨b, hb⟩ := h' hd
  exact ⟨b ++ a, by rw [List.append_assoc, ha, hb]⟩

/-- **FL4 MCS design clause, subject to S1/S2 refinement** (not in l4v: the release queue is MCS): a thread whose
label is outside `subjects` cannot be dropped from the release queue, unless `pasMayEditReadyQueues`. Threads may be
inserted anywhere: a wake-up by IPC can release a blocked thread with a not-yet-ready refill into the queue. -/
def IntegrityRelQ {L O I A D T : Type} (aag : PAS L O I A D) (subjects : Set L) (lab : T → L) (rq rq' : List T) :
    Prop :=
  aag.mayEditReadyQueues ∨ ∀ t ∈ rq, lab t ∉ subjects → t ∈ rq'

theorem IntegrityRelQ.refl {L O I A D T : Type} (aag : PAS L O I A D) (subjects : Set L) (lab : T → L)
    (rq : List T) : IntegrityRelQ aag subjects lab rq rq := Or.inr fun _ h _ => h

theorem IntegrityRelQ.trans {L O I A D T : Type} {aag : PAS L O I A D} {subjects : Set L} {lab : T → L}
    {rq rq' rq'' : List T}
    (h1 : IntegrityRelQ aag subjects lab rq rq') (h2 : IntegrityRelQ aag subjects lab rq' rq'') :
    IntegrityRelQ aag subjects lab rq rq'' := by
  rcases h1 with h | h
  · exact Or.inl h
  rcases h2 with h' | h'
  · exact Or.inl h'
  exact Or.inr fun t ht hl => h' t (h t ht hl) hl

/-! ### Memory and device memory -/

/-- l4v `integrity_mem` (`Access.thy:~810`, without the obsolete `globals` case). `lab` is `pasObjectAbs` on the
address, `ts` / `ts'` the thread states of the two states (`tcb_states_of_state`), `ipc p'` the authorised IPC buffer
range of thread `p'` in the *initial* state, `recv` is l4v `can_receive_ipc`, `running` the running state. -/
inductive IntegrityMem {L O I A D W TS : Type} (aag : PAS L O I A D) (subjects : Set L) (objAbsOf : O → L)
    (recv : TS → Prop) (running : TS → Prop) (blk : TS → Prop) (runVm : TS → Prop) (act : Prop)
    (ts ts' : O → Option TS) (ipc vmb : O → Set O) (p : O)
    (w w' : W) : Prop where
  | lrefl : objAbsOf p ∈ subjects → IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w'
  | orefl : w = w' → IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w'
  | write : aag.hasAuthTo subjects .write p → IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w'
  | ipcBuf (p' : O) :
      (∃ a, ts p' = some a ∧ recv a) → (∃ a, ts' p' = some a ∧ running a) → p ∈ ipc p' →
      objAbsOf p' ∉ subjects → IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w'
  /-- **FL4** (S0 delta 6, `fl4CompleteRun`'s copy of the VCPU state into the caller's buffer frame, guarded by `act` =
  `mayActivate`): the IPC-buffer frame of a thread (outside the subjects) that is in the guest-running state (`runVm`) in the
  initial state may be written. No terminal-state condition (the thread leaves `runVm` by `tcbVcpuComplete`). -/
  | vmRunBuf (p' : O) :
      act → (∃ a, ts p' = some a ∧ runVm a) → p ∈ vmb p' →
      objAbsOf p' ∉ subjects → IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w'
  /-- **FL4 MCS** (S0 delta 2, G10/G11): the IPC buffer of a thread blocked on a send / reply (`blk`) in the initial
  state may be written by a subject that has `.reply` authority to its label (the reply transfer, the timeout fault).
  No terminal-state condition, so `trans` needs only the backward fact `hBackB`. -/
  | replyBuf (p' : O) :
      (∃ a, ts p' = some a ∧ blk a) → aag.hasAuthToLabel subjects .reply (objAbsOf p') → p ∈ ipc p' →
      objAbsOf p' ∉ subjects → IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w'


/-- l4v `integrity_mem` transitivity (`integrity_trans`'s `intm` step). The three hypotheses are the thread-state
facts l4v proves from object integrity (`can_receive_ipc_backward`, `auth_ipc_buffers_tro`, `tsos_tro_running`);
`ipc` / `ipc'` are the IPC-buffer ranges of the first and second initial state, `vmb` / `vmb'` the run-frame ranges
(`vmRunBuf`, S0 delta 6) likewise. -/
theorem IntegrityMem.trans {L O I A D W TS : Type} {aag : PAS L O I A D} {subjects : Set L} {objAbsOf : O → L}
    {recv running blk runVm : TS → Prop} {act : Prop} {ts ts' ts'' : O → Option TS} {ipc ipc' vmb vmb' : O → Set O} {p : O}
    {w w' w'' : W}
    (hBackB : ∀ p', (∃ a, ts' p' = some a ∧ blk a) → objAbsOf p' ∉ subjects → ∃ a, ts p' = some a ∧ blk a)
    (hBack : ∀ p', (∃ a, ts' p' = some a ∧ recv a) → objAbsOf p' ∉ subjects → ∃ a, ts p' = some a ∧ recv a)
    (hBackV : ∀ p', (∃ a, ts' p' = some a ∧ runVm a) → objAbsOf p' ∉ subjects → ∃ a, ts p' = some a ∧ runVm a)
    (hIpc : ∀ p', p ∈ ipc' p' → objAbsOf p' ∉ subjects → p ∈ ipc p')
    (hVmb : ∀ p', p ∈ vmb' p' → objAbsOf p' ∉ subjects → p ∈ vmb p')
    (hFwd : ∀ p', (∃ a, ts' p' = some a ∧ running a) → objAbsOf p' ∉ subjects →
      ∃ a, ts'' p' = some a ∧ running a)
    (h1 : IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts' ipc vmb p w w')
    (h2 : IntegrityMem aag subjects objAbsOf recv running blk runVm act ts' ts'' ipc' vmb' p w' w'') :
    IntegrityMem aag subjects objAbsOf recv running blk runVm act ts ts'' ipc vmb p w w'' := by
  cases h1 with
  | lrefl h => exact .lrefl h
  | write h => exact .write h
  | orefl e =>
    cases h2 with
    | lrefl h => exact .lrefl h
    | write h => exact .write h
    | orefl e' => exact .orefl (e.trans e')
    | ipcBuf p' hr hrun hp hl => exact .ipcBuf p' (hBack p' hr hl) hrun (hIpc p' hp hl) hl
    | replyBuf p' hb ha hp hl => exact .replyBuf p' (hBackB p' hb hl) ha (hIpc p' hp hl) hl
    | vmRunBuf p' ha hv hp hl => exact .vmRunBuf p' ha (hBackV p' hv hl) (hVmb p' hp hl) hl
  | replyBuf p' hb ha hp hl =>
    cases h2 with
    | lrefl h => exact .lrefl h
    | write h => exact .write h
    | orefl _ => exact .replyBuf p' hb ha hp hl
    | ipcBuf _ _ _ _ _ => exact .replyBuf p' hb ha hp hl
    | replyBuf _ _ _ _ _ => exact .replyBuf p' hb ha hp hl
    | vmRunBuf _ _ _ _ _ => exact .replyBuf p' hb ha hp hl
  | ipcBuf p' hr hrun hp hl =>
    cases h2 with
    | lrefl h => exact .lrefl h
    | write h => exact .write h
    | orefl _ => exact .ipcBuf p' hr (hFwd p' hrun hl) hp hl
    | ipcBuf _ _ _ _ _ => exact .ipcBuf p' hr (hFwd p' hrun hl) hp hl
    | replyBuf _ _ _ _ _ => exact .ipcBuf p' hr (hFwd p' hrun hl) hp hl
    | vmRunBuf _ _ _ _ _ => exact .ipcBuf p' hr (hFwd p' hrun hl) hp hl
  | vmRunBuf p' ha hv hp hl =>
    cases h2 with
    | lrefl h => exact .lrefl h
    | write h => exact .write h
    | orefl _ => exact .vmRunBuf p' ha hv hp hl
    | ipcBuf _ _ _ _ _ => exact .vmRunBuf p' ha hv hp hl
    | replyBuf _ _ _ _ _ => exact .vmRunBuf p' ha hv hp hl
    | vmRunBuf _ _ _ _ _ => exact .vmRunBuf p' ha hv hp hl

/-- l4v `integrity_device`. -/
inductive IntegrityDevice {L O I A D W : Type} (aag : PAS L O I A D) (subjects : Set L) (objAbsOf : O → L)
    (p : O) (w w' : W) : Prop where
  | lrefl : objAbsOf p ∈ subjects → IntegrityDevice aag subjects objAbsOf p w w'
  | orefl : w = w' → IntegrityDevice aag subjects objAbsOf p w w'
  | write : aag.hasAuthTo subjects .write p → IntegrityDevice aag subjects objAbsOf p w w'

theorem IntegrityDevice.trans {L O I A D W : Type} {aag : PAS L O I A D} {subjects : Set L} {objAbsOf : O → L}
    {p : O} {w w' w'' : W} (h1 : IntegrityDevice aag subjects objAbsOf p w w')
    (h2 : IntegrityDevice aag subjects objAbsOf p w' w'') : IntegrityDevice aag subjects objAbsOf p w w'' := by
  cases h1 with
  | lrefl h => exact .lrefl h
  | write h => exact .write h
  | orefl e =>
    cases h2 with
    | lrefl h => exact .lrefl h
    | write h => exact .write h
    | orefl e' => exact .orefl (e.trans e')

end Fl4AcBase
