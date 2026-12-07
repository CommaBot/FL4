/-
P4 (DESIGN.md §9, "Integrity, then confidentiality"), **C0: the confidentiality policy layer**, architecture-independent
(imports `Fl4AcBase.Pas` read-only, so Integrity does not rebuild). Design record: `handoff/a64p10-conf-c0-proposal.md`
(approved by the Architect, 2026-12-07, with rulings: time/timers are nondeterministic input at domain boundaries and timing
channels are out of scope; the confidentiality configuration has `numDomains ≥ 2`, domain ↔ label one-to-one).

l4v source: `proof/infoflow/InfoFlow.thy` at `f44de69e426184f5edff14aeb8d8e03385f33c01` (identical to `seL4/l4v` master):
* `subjectReads` (15 rules) → `SubjectReads`; `subjectAffects` (13 rules) → `SubjectAffects`; rule names are kept where
  there is an l4v counterpart (`reads_read` → `read`, `reads_ep` → `ep`, `reads_read_queued_thread_read_ep` → `queued`,
  `affects_write` → `write`, `affects_ep_bound_trans` → `epBoundTrans`, …).
* `aag_can_read`, `aag_can_read_irq`, `aag_can_read_asid`, `aag_can_read_domain`, `aag_can_affect_label`,
  `aag_can_affect*` → `PAS.canRead*`, `PAS.canAffectLabel`, `PAS.canAffect*`.
* `pas_domains_distinct` → `PasDomainsDistinct`; `pas_wellformed_noninterference` (`PasUpdates.thy:22`) → `PolicyWfNI`
  (per-label `PolicyWf`, distinct domains; l4v's `SilcLabel` clause is dropped: FL4 has no silc label. `cdt_same_label` in `P4/AcConf`
  covers only the part of `silc_inv` about derivation edges: **cross-label finality** (`isFinalCap'` scans every slot; a cap's
  finality may depend on another label's slots) is an **open obligation for the cap-delete stage** (C4)).

FL4 MCS design clauses (not in l4v, whose InfoFlow proof has no MCS): tags **R1**–**R4**, **A1**, **A2** and `ntfnBind`
as in the proposal §2 table.
* R1 — `timerBound` is a `Notify` in the queue rule (`queued`); `epBoundTrans`, `send`, `ep` likewise.
* R2 — `timerOwner`: whoever reads the notification a timer fires into reads the timer's owner (the fire guard must agree).
* R3 — `sigDonate`: a readable notification's donated context is readable.
* R4 — `schedBind` (reads): the thread side of a context reads the context's owner.
* A1 — `sigDonate` (affects): a signal on a notification with a donated context affects the context's label.
* A2 — `schedFwd` / `schedBack`: `schedBind` is two-way for affects.
* `ntfnBind` is `Read ∪ Write` on the notification.
`SchedMutual` (a `PolicyWfNI` field): a cross-label `schedBind` edge is admitted only if the rest of the policy (the graph
without `schedBind` edges) already lets the two labels affect each other.

**Reply stack (accepted by the Architect, 2026-12-07; design `handoff/a64p10-conf-replystack.md`).** A Call whose Reply object
links threads of different labels pushes the caller onto a stack that shares the scheduling context the callee runs on. The rule:
*a reader of any member of the stack reads what every member writes into that shared context.* The C0 rules need no change for the
cross-label Call / Reply steps (they hold given the time input is the same on both sides); returning the context moves the thread
that currently holds it out of its queue, which may be a thread the observer cannot read: that step is the one extra lemma of the
return line (C3d).

No premises. No [J]/[P]/[W].
-/
import Fl4AcBase.Pas

namespace Fl4AcBase

variable {L : Type}

/-- l4v `subjectReads` (+ FL4 MCS rules `ntfnBind`, `timerOwner`, `sigDonate`, `schedBind`): the labels whose state subject `l` may read. -/
inductive SubjectReads (g : AuthGraph L) (l : L) : L → Prop where
  /-- l4v `reads_read`. -/
  | read {l' : L} : (l, .read, l') ∈ g → SubjectReads g l l'
  /-- l4v `reads_lrefl`. -/
  | lrefl : SubjectReads g l l
  /-- l4v `reads_ep`. -/
  | ep {auth : Auth} {ep : L} : (l, auth, ep) ∈ g → (auth = .syncSend ∨ auth = .receive) → SubjectReads g l ep
  /-- l4v `reads_read_queued_thread_read_ep`. **R1**: `timerBound` counts as `Notify`. -/
  | queued {a : L} {auth' : Auth} {ep t : L} {auth : Auth} :
      (a, auth', ep) ∈ g → (auth' = .notify ∨ auth' = .syncSend ∨ auth' = .reset ∨ auth' = .timerBound) →
      (t, auth, ep) ∈ g → (auth = .syncSend ∨ auth = .receive) → SubjectReads g l t → SubjectReads g l ep
  /-- l4v `reads_read_page_read_thread`. -/
  | pageThread {b t : L} : SubjectReads g l b → (t, .write, b) ∈ g → SubjectReads g l t
  /-- l4v `reads_read_thread_read_pages`. -/
  | threadPages {t p : L} : SubjectReads g l t → (t, .read, p) ∈ g → SubjectReads g l p
  /-- l4v `read_sync_ep_read_senders`. -/
  | epSenders {ep b : L} : SubjectReads g l ep → (b, .syncSend, ep) ∈ g → SubjectReads g l b
  /-- l4v `read_sync_ep_call_senders`. -/
  | epCallers {ep b : L} : SubjectReads g l ep → (b, .call, ep) ∈ g → SubjectReads g l b
  /-- l4v `read_sync_ep_read_receivers`. -/
  | epReceivers {ep b : L} : SubjectReads g l ep → (b, .receive, ep) ∈ g → SubjectReads g l b
  /-- l4v `read_reply_thread_read_thread`. -/
  | replyFwd {t' t : L} : SubjectReads g l t' → (t, .reply, t') ∈ g → SubjectReads g l t
  /-- l4v `read_reply_thread_read_thread_rev`. -/
  | replyRev {t' t : L} : SubjectReads g l t' → (t', .reply, t) ∈ g → SubjectReads g l t
  /-- l4v `read_delder_thread_read_thread`. -/
  | delFwd {t' t : L} : SubjectReads g l t' → (t, .deleteDerived, t') ∈ g → SubjectReads g l t
  /-- l4v `read_delder_thread_read_thread_rev`. -/
  | delRev {t' t : L} : SubjectReads g l t' → (t', .deleteDerived, t) ∈ g → SubjectReads g l t
  /-- **FL4 MCS**: `ntfnBind` is `Read ∪ Write` on the notification (the decode reads its binding and returns an error). -/
  | ntfnBind {n : L} : (l, .ntfnBind, n) ∈ g → SubjectReads g l n
  /-- **FL4 MCS, R2**: the reader of a notification reads every owner of a timer that fires into it. -/
  | timerOwner {n o : L} : SubjectReads g l n → (o, .timerBound, n) ∈ g → SubjectReads g l o
  /-- **FL4 MCS, R3**: the context a notification donates is read with it. -/
  | sigDonate {n sc : L} : SubjectReads g l n → (n, .sigDonate, sc) ∈ g → SubjectReads g l sc
  /-- **FL4 MCS, R4**: whoever reads a thread-side label reads the context owner bound to it (the return path reads the chain). -/
  | schedBind {a b : L} : SubjectReads g l b → (a, .schedBind, b) ∈ g → SubjectReads g l a

/-- l4v `subjectAffects` (+ FL4 MCS: `timerBound` as `Notify`, `ntfnBind`, `sigDonate`, `schedBind`): the labels subject `l` may affect. -/
inductive SubjectAffects (g : AuthGraph L) (l : L) : L → Prop where
  /-- l4v `affects_lrefl`. -/
  | lrefl : SubjectAffects g l l
  /-- l4v `affects_write`. -/
  | write {auth : Auth} {l' : L} : (l, auth, l') ∈ g → (auth = .control ∨ auth = .write) → SubjectAffects g l l'
  /-- l4v `affects_ep`. **FL4**: `timerBound` (a fired timer is a signal; one-way, nothing flows back). -/
  | ep {auth : Auth} {l' : L} : (l, auth, l') ∈ g →
      (auth = .receive ∨ auth = .notify ∨ auth = .syncSend ∨ auth = .call ∨ auth = .reset ∨ auth = .timerBound) →
      SubjectAffects g l l'
  /-- l4v `affects_send` (the receiver's IPC buffer label). **FL4**: `timerBound`. -/
  | send {auth : Auth} {ep l' l'' : L} : (l, auth, ep) ∈ g →
      (auth = .syncSend ∨ auth = .notify ∨ auth = .call ∨ auth = .timerBound) →
      (l', .receive, ep) ∈ g → (l', .write, l'') ∈ g → SubjectAffects g l l''
  /-- l4v `affects_recv`: synchronous sends provide a back-channel from receiver to sender. -/
  | recv {ep l' : L} : (l, .receive, ep) ∈ g → (l', .syncSend, ep) ∈ g → SubjectAffects g l l'
  /-- l4v `affects_reply_back`. -/
  | replyBack {l' : L} : (l', .reply, l) ∈ g → SubjectAffects g l l'
  /-- l4v `affects_reply`. -/
  | reply {l' l'' : L} : (l, .reply, l') ∈ g → (l', .write, l'') ∈ g → SubjectAffects g l l''
  /-- l4v `affects_delete_derived`. -/
  | deleteDerived {l' : L} : (l, .deleteDerived, l') ∈ g → SubjectAffects g l l'
  /-- l4v `affects_delete_derived2`. -/
  | deleteDerived2 {l' l'' : L} : (l, .deleteDerived, l') ∈ g → (l'', .deleteDerived, l') ∈ g → SubjectAffects g l l''
  /-- l4v `affects_reset`. -/
  | reset {ep l' l'' : L} {auth : Auth} : (l, .reset, ep) ∈ g → (l', auth, ep) ∈ g →
      (auth = .syncSend ∨ auth = .receive) → (l', .write, l'') ∈ g → SubjectAffects g l l''
  /-- l4v `affects_asidpool_map`. -/
  | asidPool {l' : L} : (l, .asidPoolMapsAsid, l') ∈ g → SubjectAffects g l l'
  /-- l4v `affects_ep_bound_trans`. **FL4**: `timerBound` as `Notify`. -/
  | epBoundTrans {ep tcb ntfn : L} {auth : Auth} : (tcb, .receive, ntfn) ∈ g → (tcb, .receive, ep) ∈ g →
      (l, auth, ntfn) ∈ g → (auth = .notify ∨ auth = .timerBound) → SubjectAffects g l ep
  /-- **FL4 MCS**: `ntfnBind` is `Read ∪ Write` on the notification. -/
  | ntfnBind {n : L} : (l, .ntfnBind, n) ∈ g → SubjectAffects g l n
  /-- **FL4 MCS, A1**: a signal (or fired timer) on a notification with a donated context writes the context. -/
  | sigDonate {auth : Auth} {n sc : L} : (l, auth, n) ∈ g → (auth = .notify ∨ auth = .timerBound) →
      (n, .sigDonate, sc) ∈ g → SubjectAffects g l sc
  /-- **FL4 MCS, A2**: the owner of a bound context affects the thread side. -/
  | schedFwd {l' : L} : (l, .schedBind, l') ∈ g → SubjectAffects g l l'
  /-- **FL4 MCS, A2**: the thread side returns, replies or yields the context: it affects the owner. -/
  | schedBack {l' : L} : (l', .schedBind, l) ∈ g → SubjectAffects g l l'

/-! ### The policy abstraction's reads and affects (l4v `aag_can_read*`, `aag_can_affect*`) -/

namespace PAS

variable {O I A D : Type} (aag : PAS L O I A D)

/-- l4v `aag_can_read`. -/
def canRead (x : O) : Prop := SubjectReads aag.policy aag.subject (aag.objAbs x)

/-- l4v `aag_can_read_irq`. -/
def canReadIrq (x : I) : Prop := SubjectReads aag.policy aag.subject (aag.irqAbs x)

/-- l4v `aag_can_read_asid`. -/
def canReadAsid (x : A) : Prop := SubjectReads aag.policy aag.subject (aag.asidAbs x)

/-- l4v `aag_can_read_domain`: some label of the domain is readable. -/
def canReadDomain (x : D) : Prop := ∃ l ∈ aag.domainAbs x, SubjectReads aag.policy aag.subject l

/-- l4v `aag_can_affect_label`: the subject can affect some label that `l` can read. -/
def canAffectLabel (l : L) : Prop :=
  ∃ d, SubjectAffects aag.policy aag.subject d ∧ SubjectReads aag.policy l d

/-- l4v `aag_can_affect`. -/
def canAffect (l : L) (x : O) : Prop := aag.canAffectLabel l ∧ SubjectReads aag.policy l (aag.objAbs x)

/-- l4v `aag_can_affect_irq`. -/
def canAffectIrq (l : L) (x : I) : Prop := aag.canAffectLabel l ∧ SubjectReads aag.policy l (aag.irqAbs x)

/-- l4v `aag_can_affect_asid`. -/
def canAffectAsid (l : L) (x : A) : Prop := aag.canAffectLabel l ∧ SubjectReads aag.policy l (aag.asidAbs x)

/-- l4v `aag_can_affect_domain`. -/
def canAffectDomain (l : L) (x : D) : Prop :=
  aag.canAffectLabel l ∧ ∃ l' ∈ aag.domainAbs x, SubjectReads aag.policy l l'

/-- The labels of a policy: those of objects and of domains (l4v `range pasObjectAbs ∪ ⋃ (range pasDomainAbs)`). -/
def labels : Set L := Set.range aag.objAbs ∪ {l | ∃ d, l ∈ aag.domainAbs d}

/-- l4v `pas_domains_distinct`: every domain has exactly one label (a label may own several domains). -/
def DomainsDistinct : Prop := ∀ d, ∃ l, aag.domainAbs d = {l}

end PAS

/-- The authority graph without the context-binding edges (what `SchedMutual` judges donation against). -/
def noSchedGraph (g : AuthGraph L) : AuthGraph L := {e | e ∈ g ∧ e.2.1 ≠ .schedBind}

/-- **FL4 MCS, Architect ruling 2026-12-07**: a passive context may be shared across labels only under mutual flow: for each
`schedBind` edge between different labels, the policy minus `schedBind` edges lets each affect the other. -/
def SchedMutual (g : AuthGraph L) : Prop :=
  ∀ a b, (a, .schedBind, b) ∈ g → a ≠ b →
    SubjectAffects (noSchedGraph g) a b ∧ SubjectAffects (noSchedGraph g) b a

/-- l4v `pas_wellformed_noninterference` (`PasUpdates.thy:22`) for FL4: the access-control `PolicyWf` holds with **every** label
as the subject, domains are distinct, and donation is mutual (`SchedMutual`). -/
structure PolicyWfNI {O I A D : Type} (aag : PAS L O I A D) : Prop where
  wfAll : ∀ l ∈ aag.labels, ({ aag with subject := l } : PAS L O I A D).PolicyWf
  distinct : aag.DomainsDistinct
  schedMutual : SchedMutual aag.policy

/-- **The confidentiality configuration** (Architect ruling 2026-12-07; separate from P1/P2's `NUM_DOMAINS = 1`): `n ≥ 2` domains
(injectively embedded in the domain type `D`: the spec's domain type is wider than `numDomains`) in bijection with `n` labels, each
of their label sets a singleton; the spare domains of `D` have one label too (l4v's remark on `pas_domains_distinct`: an empty
domain goes into some label), so `DomainsDistinct` follows. `exCfg` is an inhabitant. -/
structure NIConfig {O I A D : Type} (aag : PAS L O I A D) where
  numDomains : Nat
  two_le : 2 ≤ numDomains
  dom : Fin numDomains → D
  lab : Fin numDomains → L
  dom_inj : Function.Injective dom
  lab_inj : Function.Injective lab
  abs_eq : ∀ i, aag.domainAbs (dom i) = {lab i}
  spare : ∀ d, d ∉ Set.range dom → ∃ l, aag.domainAbs d = {l}

namespace NIConfig

variable {O I A D : Type} {aag : PAS L O I A D}

/-- A confidentiality configuration makes domains distinct. -/
theorem distinct (c : NIConfig aag) : aag.DomainsDistinct := by
  intro d
  by_cases h : d ∈ Set.range c.dom
  · obtain ⟨i, rfl⟩ := h
    exact ⟨c.lab i, c.abs_eq i⟩
  · exact c.spare d h

end NIConfig

/-- In a `PolicyWfNI` policy, `control` stays inside one label (l4v `policy_wellformed`'s first clause, for every subject). -/
theorem PolicyWfNI.control_same {O I A D : Type} {aag : PAS L O I A D} (h : PolicyWfNI aag) {l l' : L}
    (hl : l ∈ aag.labels) (e : (l, .control, l') ∈ aag.policy) : l = l' :=
  ((h.wfAll l hl).1 l' e)

/-! ### Examples: the direction table, in Lean

Four labels. `lo` and `hi` are the two security levels (information may flow `lo → hi` in the positive graphs); `mid` and `aux`
play a thread / notification / owner in the rule examples. Every rule of the `§2` table has a positive example; the negative
ones show that the reverse flow is not derivable (`lo`'s side is closed under the rules: a closure-invariant by induction). -/

section Examples

inductive ExL | lo | hi | mid | aux
deriving DecidableEq

open ExL

/-- A finite authority graph (membership in a list: `simp [gOf]` decides it). -/
def gOf (l : List (ExL × Auth × ExL)) : AuthGraph ExL := {e | e ∈ l}

/-- L→H asynchronous signal. -/
def gSig : AuthGraph ExL := gOf [(lo, .notify, hi)]
/-- L→H TCB timer firing into a notification of `hi`. -/
def gTimer : AuthGraph ExL := gOf [(lo, .timerBound, hi)]
/-- A cross-label donation with no flow edges besides it. -/
def gSched1 : AuthGraph ExL := gOf [(lo, .schedBind, hi)]
/-- A cross-label donation with `Call`-style flows both ways. -/
def gSched2 : AuthGraph ExL := gOf [(lo, .schedBind, hi), (lo, .syncSend, hi), (hi, .syncSend, lo)]

-- positive: L→H signal and L→H timer
example : SubjectAffects gSig lo hi := .ep (auth := .notify) (by simp [gSig, gOf]) (by decide)
example : SubjectAffects gTimer lo hi := .ep (auth := .timerBound) (by simp [gTimer, gOf]) (by decide)

-- negative: H→L is not derivable, for signal and for timer (affects and reads)
theorem gSig_not_affects : ¬ SubjectAffects gSig hi lo := by
  intro h
  have key : ∀ x, SubjectAffects gSig hi x → x = hi := by
    intro x hx; induction hx <;> simp_all [gSig, gOf]
  simpa using key _ h

theorem gSig_not_reads : ¬ SubjectReads gSig lo hi := by
  intro h
  have key : ∀ x, SubjectReads gSig lo x → x = lo := by
    intro x hx; induction hx <;> simp_all [gSig, gOf]
  simpa using key _ h

theorem gTimer_not_affects : ¬ SubjectAffects gTimer hi lo := by
  intro h
  have key : ∀ x, SubjectAffects gTimer hi x → x = hi := by
    intro x hx; induction hx <;> simp_all [gTimer, gOf]
  simpa using key _ h

theorem gTimer_not_reads : ¬ SubjectReads gTimer lo hi := by
  intro h
  have key : ∀ x, SubjectReads gTimer lo x → x = lo := by
    intro x hx; induction hx <;> simp_all [gTimer, gOf]
  simpa using key _ h

-- the owner's flow into the notification's readers: `hi` reads `lo` (R2), the intended direction
example : SubjectReads gTimer hi lo := .timerOwner .lrefl (by simp [gTimer, gOf])

-- mutual-flow `schedBind`: admitted; one-way `schedBind`: rejected
theorem gSched2_mutual : SchedMutual gSched2 := by
  intro a b hab hne
  have h : a = lo ∧ b = hi := by simp_all [gSched2, gOf]
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨.ep (auth := .syncSend) (by simp [noSchedGraph, gSched2, gOf]) (by decide),
    .ep (auth := .syncSend) (by simp [noSchedGraph, gSched2, gOf]) (by decide)⟩

theorem gSched1_not_mutual : ¬ SchedMutual gSched1 := by
  intro h
  have := (h lo hi (by simp [gSched1, gOf]) (by decide)).1
  have key : ∀ x, SubjectAffects (noSchedGraph gSched1) lo x → x = lo := by
    intro x hx; induction hx <;> simp_all [noSchedGraph, gSched1, gOf]
  simpa using key _ this

-- the rest of the table: one concrete graph per rule
/-- R1: `lo` reads `mid`, `mid` receives on `hi`, a timer fires into `hi`: `lo` reads `hi`. -/
def gR1 : AuthGraph ExL := gOf [(lo, .read, mid), (mid, .receive, hi), (aux, .timerBound, hi)]
example : SubjectReads gR1 lo hi :=
  .queued (a := aux) (auth' := .timerBound) (t := mid) (auth := .receive) (by simp [gR1, gOf]) (by decide)
    (by simp [gR1, gOf]) (by decide) (.read (by simp [gR1, gOf]))
/-- R3: a notification's donated context is read with it. -/
example : SubjectReads (gOf [(hi, .sigDonate, aux)]) hi aux := .sigDonate .lrefl (by simp [gOf])
/-- R4: the thread side reads the owner of the context bound to it. -/
example : SubjectReads (gOf [(aux, .schedBind, hi)]) hi aux := .schedBind .lrefl (by simp [gOf])
/-- `ntfnBind`: reads and affects the notification. -/
example : SubjectReads (gOf [(lo, .ntfnBind, hi)]) lo hi := .ntfnBind (by simp [gOf])
example : SubjectAffects (gOf [(lo, .ntfnBind, hi)]) lo hi := .ntfnBind (by simp [gOf])
/-- A1: a signal, or a timer, on a notification with a donated context affects the context's label. -/
example : SubjectAffects (gOf [(lo, .notify, mid), (mid, .sigDonate, hi)]) lo hi :=
  .sigDonate (auth := .notify) (n := mid) (by simp [gOf]) (by decide) (by simp [gOf])
example : SubjectAffects (gOf [(lo, .timerBound, mid), (mid, .sigDonate, hi)]) lo hi :=
  .sigDonate (auth := .timerBound) (n := mid) (by simp [gOf]) (by decide) (by simp [gOf])
/-- A2: `schedBind` affects both ways. -/
example : SubjectAffects gSched1 lo hi := .schedFwd (by simp [gSched1, gOf])
example : SubjectAffects gSched1 hi lo := .schedBack (by simp [gSched1, gOf])
/-- A fired timer reaches the waiting receiver's IPC-buffer label (`send`) and a thread bound to the notification (`epBoundTrans`). -/
example : SubjectAffects (gOf [(lo, .timerBound, mid), (hi, .receive, mid), (hi, .write, aux)]) lo aux :=
  .send (auth := .timerBound) (ep := mid) (l' := hi) (by simp [gOf]) (by decide) (by simp [gOf]) (by simp [gOf])
example : SubjectAffects (gOf [(hi, .receive, mid), (hi, .receive, aux), (lo, .timerBound, mid)]) lo aux :=
  .epBoundTrans (tcb := hi) (ntfn := mid) (auth := .timerBound) (by simp [gOf]) (by simp [gOf]) (by simp [gOf]) (by decide)

/-! ### An inhabitant of `PolicyWfNI` and `NIConfig` (two labels, three domains) -/

/-- Two labels. -/
inductive Lv | lo | hi
deriving DecidableEq

/-- Every label has every authority over itself; between the two labels only `syncSend` (mutual flow) and `schedBind`
(donation allowed). -/
def edgeB (a : Lv) (x : Auth) (b : Lv) : Bool :=
  decide (a = b) || (match x with | .syncSend => true | .schedBind => true | _ => false)

/-- The policy abstraction over three domains: `0 ↦ lo`, `1 ↦ hi`, and the spare `2 ↦ lo`. -/
def exPas (sub : Lv) : PAS Lv Unit Unit Unit (Fin 3) where
  objAbs := fun _ => Lv.lo
  asidAbs := fun _ => Lv.lo
  irqAbs := fun _ => Lv.lo
  policy := {e | edgeB e.1 e.2.1 e.2.2 = true}
  subject := sub
  mayActivate := False
  mayEditReadyQueues := False
  maySendIrqs := False
  mayFireTimers := False
  mayChangeDomains := False
  domainAbs := fun d => if d.val = 1 then {Lv.hi} else {Lv.lo}
  replyGrantLabels := ∅

theorem exPas_wf (sub : Lv) : (exPas sub).PolicyWf := by
  unfold PAS.PolicyWf
  repeat' apply And.intro
  all_goals simp_all [exPas, edgeB]

theorem exPas_mutual (sub : Lv) : SchedMutual (exPas sub).policy := by
  intro a b _ _
  have hsy : ∀ x y : Lv, (x, Auth.syncSend, y) ∈ noSchedGraph (exPas sub).policy := by
    intro x y; simp [noSchedGraph, exPas, edgeB]
  exact ⟨.ep (auth := .syncSend) (hsy a b) (by decide), .ep (auth := .syncSend) (hsy b a) (by decide)⟩

theorem exPas_ni (sub : Lv) : PolicyWfNI (exPas sub) where
  wfAll := fun l _ => exPas_wf l
  distinct := fun d => by
    by_cases h : d.val = 1
    · exact ⟨Lv.hi, by simp [exPas, h]⟩
    · exact ⟨Lv.lo, by simp [exPas, h]⟩
  schedMutual := exPas_mutual sub

/-- The confidentiality configuration of the example: domains `0` and `1`, labels `lo` and `hi`. -/
def exCfg : NIConfig (exPas Lv.lo) where
  numDomains := 2
  two_le := Nat.le_refl 2
  dom := fun i => ⟨i.val, by have := i.isLt; omega⟩
  lab := fun i => if i.val = 1 then Lv.hi else Lv.lo
  dom_inj := fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
  lab_inj := fun a b h => by
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val = 1 <;> by_cases h2 : b.val = 1 <;> simp [h1, h2] at h <;> omega
  abs_eq := fun i => by by_cases h : i.val = 1 <;> simp [exPas, h]
  spare := fun d hd => by
    have h2 : ¬ d.val < 2 := fun h => hd ⟨⟨d.val, h⟩, Fin.ext rfl⟩
    have h1 : d.val ≠ 1 := by omega
    exact ⟨Lv.lo, by simp [exPas, h1]⟩

end Examples

end Fl4AcBase
