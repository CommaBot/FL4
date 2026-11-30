/-
P1 (aarch64, gen 73): **`DropOK` from liveness** (Architect ruling of 2026-11-28 12:52Z, item 1): the objects a reset
drops are dead and unreferenced because every live object is named by a cap, and a childless RAM untyped's region
holds no key cap (MdbUt's `cdt.ensure_no_children.noKey`).

* **`LiveQ st H Cs s q`** (l4v `live`, per kind, the negation of QueueHeapDrop's `DeadQ` plus the incoming links P1
  carries without a back-pointer):
  * TCB (`LiveT`): not `INACTIVE`, or a bound SC, a bound notification, a yield-to SC, an armed timer
    (`timer_deadline ≠ 0`; `TimerRB.no_link` puts every timer-tree member here), on a debug list (`DbgIn`: named by
    some TCB's `debug_next` / `debug_prev` or a core's `DEBUG_TCBS` head), or some SC's `YIELD_FROM`;
  * endpoint: `epState ≠ 0` (queued threads);
  * notification: waiting (`epState = 1`), a bound TCB or an SC;
  * reply: a caller (`rTcbA ≠ 0`; the reply stack enters through `ValidReplies`);
  * SC (`LiveS`): a TCB, a reply stack, a notification, a yield-from TCB, active (`REFILL_MAX ≠ 0`), or some TCB's
    `YIELD_TO`.
  The incoming clauses (debug links, yield links) stand where P1 carries the link typed but not symmetric (`TimerOK`
  / `DbgTz`, `YT`); the bound links (`BndS`), the SC-TCB links and the timer trees (`TimerRB`) are symmetric and
  need none.
* **`NamesA c q k`**: `c` is a key cap (`RngKeyA`: physical, not untyped, not a frame) whose `ptrA` lies in the
  object `[q, q + 2^k.bits)`. **`soa_key`** / **`NamesA.soa`**: it is closed under `cdt::is_final_capability`'s
  equivalence `same_object_as` (objects.rs:137–153) in both argument orders, so **`NamesA.survivor`**: a slot whose
  cap names `q` and is not final has an `OS` neighbour naming `q` (MdbCovZL's `nonfinal_nb`).
* **`LiveNamed st H Cs OS ia ie s`** (l4v `if_live_then_nonz_cap`): every live heap object outside the idle area
  `[ia, ie)` is named by a cap in an `OS` slot.
* **`ValidReplies st H s`** (l4v `valid_replies`: the replies on an SC's reply stack are blocked replies): the reply an
  SC's `REPLY` word, a reply's `NEXT` (head bit clear) or `PREV` word names has a caller.
* **`A64Layout st H OS ia ie s`** (case fact, the AArch64 boot layout): no heap object at 0; the kernel state block
  `[ksb, ksb + 223488)` does not wrap; the current idle thread lies in the idle area `[ia, ie)`, which misses every
  RAM untyped region of `OS`. Sources: `crates/fl4-kernel-aarch64/src/lib.rs:55–73` (`IdleArea`, a kernel static
  beside `KsArea`: `MAX_CPUS` strides of 8192 bytes, each a 4 KiB idle TCB and a 256-byte idle SC, `boot.rs:65–68`,
  `create_idle_threads` `boot.rs:677–702`), `lib.rs:674–678` (`idle_base`, the kernel image excluded from the
  untypeds), QueueSlotTy's `OSOK.nz` for the null address. (gen 75) Every RAM untyped's base is non-null: the boot RAM
  untypeds are kernel-window addresses (`crates/fl4-kernel-aarch64/src/lib.rs`: `BootParams.free` holds
  `pptr(start)` of each free RAM range), and a retype's RAM children lie inside their parent (so a retype never places
  a heap object at 0; x86 P3 `WinPlaced`'s `0 < A`).
* **`SysPlace`**: `UtDecP.of_bundle`'s placement / lookup facts of the invoked slot as one flat record beside `SysZ`.
* **`DropOK.of_alive`** (any drop set): `DropOK` from `BXI`, `ValidReplies`, the decode's `act` / `run` / `csc`, the
  live objects and the idle thread kept, and the kernel words off the drop. **`DropOK.of_liveNamed`**: at a
  childless RAM untyped slot, `DropOK` of its region from QueueInvAll's `DecPre`, `SysZ`, `SysPlace`, `LiveNamed`,
  `ValidReplies` and `A64Layout`. **`UtDecP.of_live`**: MdbUtR's `UtDecP` with no `drop` case fact left.

Named premises: none. Case facts: `SysPlace`, `LiveNamed`, `ValidReplies`, `A64Layout` (definitions here). (gen 75)
`A64Layout` gained the field `ut0` (def body, in place; see its source above). (gen 93, Architect ruling of
2026-11-29 00:42Z, item 1) `A64Layout` gained the field **`kslo`** (MdbLiveX's gen-92 case fact `KsLoApart`: no `OS`
slot covers a state-block word `ksb + o`, `o < 224`; `StZ`'s `KsOffA` does not imply it — it places the RAM
untyped regions, not the `OS` slots). Source: the state block `KS` is a kernel static (`KsArea`,
`crates/fl4-kernel-aarch64/src/lib.rs`), never a CNode or TCB, whose slots are the only `OS` slots (`OSOK.slot`);
l4v `valid_global_refs`. Kept along cap maps (`OS` fixed) and by retype (`OS` only shrinks, MdbLiveU `live_end`).

(gen 101, Architect ruling of 2026-11-29 03:48Z, item 1) `A64Layout` gained the field **`idleScIn`**: the idle
thread's SC (the word `scA (idleW s)`) lies in `[ia, ie)`. Source: `crates/fl4-kernel-aarch64/src/lib.rs:55–73`
(`IdleArea`: each 8192-byte stride holds the idle TCB at `base` and the idle SC at `base + 4096`,
`crates/fl4-core/src/boot.rs:677–705` `create_idle_threads` / `create_idle_thread` binding the two); no syscall
writes the idle thread's `SC` word (every `SC`-field write is to another thread, or clears a word `BoundInv.idle`
keeps non-null).

(gen 80, Architect ruling of 2026-11-28 16:57Z, form (B)) **`ValidReplies` strengthened in place** to l4v's
`valid_replies`: every reply an SC's `REPLY` word, a reply's `NEXT` (head bit clear) or `PREV` word names is a
blocked reply (**`RBlk`**: a caller, blocked on reply). Its carriers: **`BorK T s s'`** (threads blocked on reply stay
so; `refl`, `trans`, `of_eq`) and **`RBlk.keep`** (`TCB` word kept, `BorK`, `ReplyInv0.back`).

(gen 82, Architect ruling of 2026-11-28 17:33Z) **The full l4v MCS reply invariant set in `ValidReplies`** (in place,
form (ii); `ReplyInv` untouched; audit in handoff §86): **`schd`** (S1, an SC's stack top names it back with the head
bit; the converse is `RHead`), **`nxpv`** / **`pvnx`** (S2 / S3, `NEXT` / `PREV` adjacency), **`rank`** (acyclicity: a
rank strictly decreasing along non-head `NEXT` edges; **`ValidReplies.reach`** — every `NEXT` chain is finite, `Acc`
over **`RStep`** — and **`ValidReplies.acyc`** — no 1-, 2-, k-cycle). The TCB ↔ reply symmetry (`ReplyInv0.reply` /
`.recv` / `.back`) and the bound / active SC facts (`SCsOK.rep`, `ReplyInv0.idle`, `TSc`) were already carried.
The link-keeping transfer: record **`RKeep`** (the SCs `Ks` / replies `Kr` keep their link words and blocked
replies, other objects of the new heap have null links, links stay in `Kr`), **`RKeep.same`**, **`ValidReplies.tr`**.

(gen 88, Architect ruling of 2026-11-28 21:26Z, F1) **`NamesA` drops Zombies** (def body, in place, l4v
`zobj_refs`: `if_live_then_nonz_cap` counts no Zombie cap): a name is a key cap that is not a Zombie (`kindA c ≠ 9`).
**`soa_notZm`**: `same_object_as` is false with a Zombie on either side, so `NamesA.soa` (and `NamesA.survivor`)
stay true; `NamesA.alike` keeps it through `AlikeA`'s kind; a new object's cap is no Zombie (`NamesA.newCap`).

(gen 91, F3; handoff §95) **`NamesA` counts a cap only for an object of its kind** (def body, in place, l4v
`valid_cap` with `zobj_refs`: a live TCB / endpoint / notification / reply / SC is named by a Thread / Endpoint /
Notification / Reply / SchedContext cap of its range, **`KMatchA`**). Without it a CNode (or VCPU, page-table) cap
whose pointer lies in a live TCB names the TCB, and a final delete of that cap loses the only name (no invariant
puts CNode pointers off the TCBs: `DelCapOK` allows TCB slot words). **`KMatchA.of_kind`**, **`KMatchA.five`**,
**`soa_kind5`** (`same_object_as` keeps these five kinds) keep `NamesA.soa` / `NamesA.survivor`; `NamesA.alike` keeps
it through `AlikeA`'s kind; `NamesA.newCap` takes `newKind`'s kind facts.
-/
import Fl4ProofsA64.P1.MdbSysZ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Sg Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## Liveness -/

/-- A TCB on a debug list: named by a TCB's debug link or a core's `DEBUG_TCBS` head. -/
def DbgIn (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s : S) (q : U64) : Prop :=
  (∃ y ∈ H.tcbs, L.mem s (dnA y) = q ∨ L.mem s (dpA y) = q) ∨
    ∃ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = q

/-- A live TCB (module docstring). -/
def LiveT (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s : S) (q : U64) : Prop :=
  L.mem s (stA q) ≠ sched.TS_INACTIVE ∨ L.mem s (scA q) ≠ 0#u64 ∨ L.mem s (boundA q) ≠ 0#u64 ∨
    L.mem s (yieldA q) ≠ 0#u64 ∨ L.mem s (tdA q) ≠ 0#u64 ∨ DbgIn st H Cs s q ∨
    ∃ c ∈ H.scs, L.mem s (scYieldFromA c) = q

/-- A live SC (module docstring). -/
def LiveS (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s : S) (q : U64) : Prop :=
  L.mem s (scTcbA q) ≠ 0#u64 ∨ L.mem s (scReplyA q) ≠ 0#u64 ∨ L.mem s (scNtfnA q) ≠ 0#u64 ∨
    L.mem s (scYieldFromA q) ≠ 0#u64 ∨ L.rmax s q ≠ 0#u64 ∨ ∃ t ∈ H.tcbs, L.mem s (yieldA t) = q

/-- **A live heap object** (module docstring, l4v `live`). -/
def LiveQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs : Set U64) (s : S) (q : U64) : Prop :=
  (H q = some .tcb ∧ LiveT st H Cs s q) ∨ (H q = some .ep ∧ L.epState s q ≠ 0#u64) ∨
    (H q = some .ntfn ∧ (L.epState s q = 1#u64 ∨ L.mem s (ntfnBtA q) ≠ 0#u64 ∨ L.mem s (ntfnScA q) ≠ 0#u64)) ∨
    (H q = some .reply ∧ L.mem s (rTcbA q) ≠ 0#u64) ∨ (q ∈ H.scs ∧ LiveS st H s q)

section live
variable {s : S} {q : U64}

theorem LiveQ.tcb (h : H q = some .tcb) (l : LiveT st H Cs s q) : LiveQ st H Cs s q := Or.inl ⟨h, l⟩
theorem LiveQ.ntfn (h : H q = some .ntfn)
    (l : L.epState s q = 1#u64 ∨ L.mem s (ntfnBtA q) ≠ 0#u64 ∨ L.mem s (ntfnScA q) ≠ 0#u64) :
    LiveQ st H Cs s q := Or.inr (Or.inr (Or.inl ⟨h, l⟩))
theorem LiveQ.reply (h : H q = some .reply) (l : L.mem s (rTcbA q) ≠ 0#u64) : LiveQ st H Cs s q :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨h, l⟩)))
theorem LiveQ.sc (h : q ∈ H.scs) (l : LiveS st H s q) : LiveQ st H Cs s q := Or.inr (Or.inr (Or.inr (Or.inr ⟨h, l⟩)))

end live

/-! ## Naming caps -/

/-- (gen 91, F3) **The cap's constructor fits the heap kind** (l4v `valid_cap`: a cap's object has the cap's type):
a TCB / endpoint / notification / reply / SC is named only by a Thread / Endpoint / Notification / Reply /
SchedContext cap; an `other` object by any cap. -/
def KMatchA (k : HKind) (c : capability.Cap) : Prop :=
  match k with
  | .tcb => kindA c = 6
  | .ep => kindA c = 2
  | .ntfn => kindA c = 3
  | .reply => kindA c = 4
  | .sc _ => kindA c = 11
  | .other _ => True

/-- **`c` names the object `[q, q + 2^k.bits)`** (module docstring; gen 88: not a Zombie, l4v `zobj_refs`; gen 91:
of the object's kind, `KMatchA`). -/
def NamesA (c : capability.Cap) (q : U64) (k : HKind) : Prop :=
  RngKeyA c ∧ q.val ≤ (ptrA c).val ∧ (ptrA c).val < q.val + 2 ^ k.bits ∧ kindA c ≠ 9 ∧ KMatchA k c

/-- (gen 91) `KMatchA` reads the cap's kind only. -/
theorem KMatchA.of_kind {k : HKind} {c d : capability.Cap} (e : kindA d = kindA c) (h : KMatchA k c) :
    KMatchA k d := by
  cases k <;> first | exact True.intro | (show kindA d = _; rw [e]; exact h)

/-- (gen 91) A cap fitting a live kind is a Thread / Endpoint / Notification / Reply / SchedContext cap. -/
theorem KMatchA.five {k : HKind} {c : capability.Cap} (h : KMatchA k c) (hk : ∀ z, k ≠ .other z) :
    kindA c = 2 ∨ kindA c = 3 ∨ kindA c = 4 ∨ kindA c = 6 ∨ kindA c = 11 := by
  cases k with
  | tcb => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | ep => exact Or.inl h
  | ntfn => exact Or.inr (Or.inl h)
  | reply => exact Or.inr (Or.inr (Or.inl h))
  | sc z => exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  | other z => exact absurd rfl (hk z)

set_option maxHeartbeats 4000000 in
/-- **`same_object_as` keeps a key cap and its base**, in both argument orders. -/
theorem soa_key {c d : capability.Cap} (hk : RngKeyA c)
    (h : objects.same_object_as d c = ok true ∨ objects.same_object_as c d = ok true) :
    RngKeyA d ∧ ptrA d = ptrA c := by
  obtain ⟨hp, hu, hf⟩ := hk
  have ep := physA_eq c
  cases c <;> simp only [isUtA, isFrA, Bool.true_eq_false] at hu hf <;> simp only [objects.cap_is_physical] at ep <;>
    rw [← okinj ep] at hp <;> (try exact absurd hp Bool.false_ne_true) <;>
    rcases h with h | h <;> cases d <;>
    simp only [objects.same_object_as, objects.same_region_as, bind_ok] at h <;>
    (repeat' split at h) <;>
    first
    | exact absurd (okinj h) Bool.false_ne_true
    | ((try casesm* _ ∧ _); subst_vars; exact ⟨⟨physA_of rfl, rfl, rfl⟩, (ptrA_of rfl).trans (ptrA_of rfl).symm⟩)

set_option maxHeartbeats 4000000 in
/-- (gen 88) **`same_object_as` is false with a Zombie on either side** (objects.rs `same_region_as` has no Zombie
arm), so a cap `same_object_as` another is no Zombie (`kindA` 9). -/
theorem soa_notZm {c d : capability.Cap}
    (h : objects.same_object_as d c = ok true ∨ objects.same_object_as c d = ok true) : kindA d ≠ 9 := by
  intro hz
  cases d <;> simp only [kindA] at hz <;> try omega
  rcases h with h | h
  · simp only [objects.same_object_as, objects.same_region_as] at h
    exact absurd (okinj h) Bool.false_ne_true
  · cases c <;> simp only [objects.same_object_as, objects.same_region_as, bind_ok] at h <;>
      (repeat' split at h) <;> exact absurd (okinj h) Bool.false_ne_true

set_option maxHeartbeats 4000000 in
/-- (gen 91) **`same_object_as` keeps a Thread / Endpoint / Notification / Reply / SchedContext cap's kind**
(objects.rs `same_region_as`: each of these arms needs the same constructor). -/
theorem soa_kind5 {c d : capability.Cap}
    (hc : kindA c = 2 ∨ kindA c = 3 ∨ kindA c = 4 ∨ kindA c = 6 ∨ kindA c = 11)
    (h : objects.same_object_as d c = ok true ∨ objects.same_object_as c d = ok true) : kindA d = kindA c := by
  cases c <;> simp only [kindA] at hc <;> (try omega) <;>
    rcases h with h | h <;> cases d <;>
    simp only [objects.same_object_as, objects.same_region_as, bind_ok] at h <;>
    (repeat' split at h) <;>
    first
    | rfl
    | exact absurd (okinj h) Bool.false_ne_true

theorem NamesA.soa {c d : capability.Cap} {q : U64} {k : HKind} (hn : NamesA c q k)
    (h : objects.same_object_as d c = ok true ∨ objects.same_object_as c d = ok true) : NamesA d q k := by
  obtain ⟨kd, e⟩ := soa_key hn.1 h
  refine ⟨kd, by rw [e]; exact hn.2.1, by rw [e]; exact hn.2.2.1, soa_notZm h, ?_⟩
  by_cases ho : ∃ z, k = .other z
  · obtain ⟨z, rfl⟩ := ho; exact True.intro
  · exact KMatchA.of_kind (soa_kind5 (KMatchA.five hn.2.2.2.2 fun z e => ho ⟨z, e⟩) h) hn.2.2.2.2

/-- **A cap that is not final leaves a cap naming its object** (`is_final_capability`'s neighbours). -/
theorem NamesA.survivor {T Ω : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (hm : MdbST st OS s) {x q : U64} {k : HKind}
    (hx : x ∈ OS) (hn : NamesA (capA st s x) q k)
    (hf : cdt.is_final_capability_with_cap st s x (capA st s x) = ok false) :
    ∃ b ∈ OS, b ≠ x ∧ NamesA (capA st s b) q k := by
  obtain ⟨G, par, hM, -⟩ := hm
  obtain ⟨b, hb, hbx, hso⟩ := nonfinal_nb hO.nz hM hx rfl (fun e => RngKeyA.not_null (e ▸ hn.1)) hf
  exact ⟨b, hb, hbx, hn.soa hso⟩

/-! ## The invariants -/

/-- **Every live object off the idle area is named** (module docstring, l4v `if_live_then_nonz_cap`). -/
def LiveNamed (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (s : S) :
    Prop :=
  ∀ q k, H q = some k → LiveQ st H Cs s q → ¬ (ia ≤ q.val ∧ q.val < ie) → ∃ x ∈ OS, NamesA (capA st s x) q k

/-- (gen 80) **A blocked reply**: it has a caller, and the caller is blocked on reply (l4v `valid_replies`'
`reply_tcb_reply_at (λst. st = BlockedOnReply r)`). -/
structure RBlk (st : machine.Store S) [L : LawfulStore st] (s : S) (r : U64) : Prop where
  tcb : L.mem s (rTcbA r) ≠ 0#u64
  blk : L.mem s (stA (L.mem s (rTcbA r))) = sched.TS_BLOCKED_ON_REPLY

/-- **A reply on a reply stack is a blocked reply** (module docstring, l4v `valid_replies`; (gen 80) the caller
blocked on reply, Architect ruling of 2026-11-28 16:57Z, form (B)). -/
structure ValidReplies (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s : S) : Prop where
  screp : ∀ c ∈ H.scs, L.mem s (scReplyA c) ≠ 0#u64 → RBlk st s (L.mem s (scReplyA c))
  rnext : ∀ r ∈ H.replies, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false →
    RBlk st s (L.mem s (rNextA r) &&& ~~~1#u64)
  rprev : ∀ r ∈ H.replies, L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 →
    RBlk st s (L.mem s (rPrevA r) &&& ~~~1#u64)
  /-- (gen 82, S1) An SC's stack top names it back with the head bit (l4v `sym_refs` `SCReply` →
  `ReplySchedContext`; the converse is `RHead`). -/
  schd : ∀ c ∈ H.scs, L.mem s (scReplyA c) ≠ 0#u64 →
    headBit (L.mem s (rNextA (L.mem s (scReplyA c)))) = true ∧
      L.mem s (rNextA (L.mem s (scReplyA c))) &&& ~~~1#u64 = c
  /-- (gen 82, S2) The reply a reply's non-head `NEXT` names has it as its `PREV` (list adjacency, up). -/
  nxpv : ∀ r ∈ H.replies, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false →
    L.mem s (rPrevA (L.mem s (rNextA r) &&& ~~~1#u64)) &&& ~~~1#u64 = r
  /-- (gen 82, S3) The reply a reply's `PREV` names has it as its non-head `NEXT` (list adjacency, down). -/
  pvnx : ∀ r ∈ H.replies, L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 →
    headBit (L.mem s (rNextA (L.mem s (rPrevA r) &&& ~~~1#u64))) = false ∧
      L.mem s (rNextA (L.mem s (rPrevA r) &&& ~~~1#u64)) &&& ~~~1#u64 = r
  /-- (gen 82) **Acyclicity** (l4v: `sc_replies` a finite `distinct` list): a rank strictly decreasing along every
  non-head non-null `NEXT` edge, so the `NEXT` chain from a reply reaches a head-bit SC or a null `NEXT` in finitely
  many steps (`ValidReplies.reach`, `ValidReplies.acyc`). -/
  rank : ∃ f : U64 → Nat, ∀ r ∈ H.replies, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 →
    headBit (L.mem s (rNextA r)) = false → f (L.mem s (rNextA r) &&& ~~~1#u64) < f r

/-- (gen 80) **Threads blocked on reply stay blocked on reply** from `s` to `s'`. -/
def BorK (st : machine.Store S) [L : LawfulStore st] (T : Set U64) (s s' : S) : Prop :=
  ∀ t ∈ T, L.mem s (stA t) = sched.TS_BLOCKED_ON_REPLY → L.mem s' (stA t) = sched.TS_BLOCKED_ON_REPLY

theorem BorK.refl (T : Set U64) (s : S) : BorK st T s s := fun _ _ h => h

theorem BorK.trans {T : Set U64} {s1 s2 s3 : S} (h1 : BorK st T s1 s2) (h2 : BorK st T s2 s3) : BorK st T s1 s3 :=
  fun t ht h => h2 t ht (h1 t ht h)

/-- (gen 80) A `STATE` word kept for every thread but one not blocked on reply. -/
theorem BorK.of_eq {T : Set U64} {s s' : S} (u : U64) (hu : L.mem s (stA u) ≠ sched.TS_BLOCKED_ON_REPLY)
    (h : ∀ t ∈ T, t ≠ u → L.mem s' (stA t) = L.mem s (stA t)) : BorK st T s s' := fun t ht e => by
  by_cases tu : t = u
  · subst tu; exact absurd e hu
  · rw [h t ht tu]; exact e

/-- (gen 80) **A blocked reply stays blocked** when its `TCB` word is kept and blocked-on-reply threads stay so. -/
theorem RBlk.keep {T Rp Scs : Set U64} {s s' : S} {r : U64} (hRI : ReplyInv0 st T Rp Scs s) (hr : r ∈ Rp)
    (h : RBlk st s r) (et : L.mem s' (rTcbA r) = L.mem s (rTcbA r)) (hB : BorK st T s s') : RBlk st s' r :=
  ⟨by rw [et]; exact h.tcb, by rw [et]; exact hB _ (hRI.back r hr h.tcb).2.1 h.blk⟩

/-! ### (gen 82) Acyclicity and the link-keeping transfer -/

/-- (gen 82) One non-head `NEXT` step from reply `r` to reply `r'`. -/
def RStep (st : machine.Store S) [L : LawfulStore st] (s : S) (r r' : U64) : Prop :=
  headBit (L.mem s (rNextA r)) = false ∧ L.mem s (rNextA r) &&& ~~~1#u64 = r' ∧ r' ≠ 0#u64

/-- (gen 82) **Finite-step reachability**: every `NEXT` chain from a heap reply is finite (the targets typed,
`ReplyInv0.next`). -/
theorem ValidReplies.reach {s : S} (VR : ValidReplies st H s)
    (hn : ∀ r ∈ H.replies, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false →
      L.mem s (rNextA r) &&& ~~~1#u64 ∈ H.replies) :
    ∀ r ∈ H.replies, Acc (fun b a => RStep st s a b) r := by
  obtain ⟨f, hf⟩ := VR.rank
  suffices h : ∀ n, ∀ r ∈ H.replies, f r < n → Acc (fun b a => RStep st s a b) r from
    fun r hr => h _ r hr (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro r _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro r hr h
    refine Acc.intro r fun b ⟨hb, e, b0⟩ => ?_
    subst e
    exact ih _ (hn r hr b0 hb) (by have := hf r hr b0 hb; omega)

/-- (gen 82) **No cycle of non-head `NEXT` steps** (1-, 2- and k-cycles alike). -/
theorem ValidReplies.acyc {s : S} (VR : ValidReplies st H s)
    (hn : ∀ r ∈ H.replies, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false →
      L.mem s (rNextA r) &&& ~~~1#u64 ∈ H.replies) {r : U64} (hr : r ∈ H.replies) :
    ¬ Relation.TransGen (RStep st s) r r := by
  obtain ⟨f, hf⟩ := VR.rank
  have key : ∀ b, Relation.TransGen (RStep st s) r b → f b < f r ∧ b ∈ H.replies := by
    intro b h
    induction h with
    | single hs =>
      obtain ⟨hb, e, b0⟩ := hs
      subst e
      exact ⟨hf r hr b0 hb, hn r hr b0 hb⟩
    | tail _ hs ih =>
      obtain ⟨i1, i2⟩ := ih
      obtain ⟨hb, e, b0⟩ := hs
      subst e
      exact ⟨lt_trans (hf _ i2 b0 hb) i1, hn _ i2 b0 hb⟩
  exact fun h => Nat.lt_irrefl _ (key r h).1

/-- (gen 82) **The reply links kept** from `s` (heap `H`) to `s'` (heap `H'`): the SCs `Ks` and replies `Kr` of
`H` keep their `REPLY` / `NEXT` / `PREV` words and their blocked replies, every other object of `H'` has null link
words, and the links of `Ks` / `Kr` at `s` stay inside `Kr`. -/
structure RKeep (st : machine.Store S) [L : LawfulStore st] (H H' : Heap) (Ks Kr : Set U64) (s s' : S) : Prop where
  ks : ∀ c ∈ Ks, c ∈ H.scs
  kr : ∀ r ∈ Kr, r ∈ H.replies
  ns : ∀ c ∈ H'.scs, c ∈ Ks ∨ L.mem s' (scReplyA c) = 0#u64
  nr : ∀ r ∈ H'.replies, r ∈ Kr ∨
    (L.mem s' (rNextA r) &&& ~~~1#u64 = 0#u64 ∧ L.mem s' (rPrevA r) &&& ~~~1#u64 = 0#u64)
  rs : ∀ c ∈ Ks, L.mem s' (scReplyA c) = L.mem s (scReplyA c)
  rn : ∀ r ∈ Kr, L.mem s' (rNextA r) = L.mem s (rNextA r)
  rp : ∀ r ∈ Kr, L.mem s' (rPrevA r) = L.mem s (rPrevA r)
  ts : ∀ c ∈ Ks, L.mem s (scReplyA c) ≠ 0#u64 → L.mem s (scReplyA c) ∈ Kr
  tn : ∀ r ∈ Kr, L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA r)) = false →
    L.mem s (rNextA r) &&& ~~~1#u64 ∈ Kr
  tp : ∀ r ∈ Kr, L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → L.mem s (rPrevA r) &&& ~~~1#u64 ∈ Kr
  blk : ∀ r ∈ Kr, r ≠ 0#u64 → RBlk st s r → RBlk st s' r

/-- (gen 82) `RKeep` over the same heap: every link word kept (targets typed by `ReplyInv0`). -/
theorem RKeep.same {T : Set U64} {s s' : S} (hRI : ReplyInv0 st T H.replies H.scs s)
    (rs : ∀ c ∈ H.scs, L.mem s' (scReplyA c) = L.mem s (scReplyA c))
    (rn : ∀ r ∈ H.replies, L.mem s' (rNextA r) = L.mem s (rNextA r))
    (rp : ∀ r ∈ H.replies, L.mem s' (rPrevA r) = L.mem s (rPrevA r))
    (blk : ∀ r ∈ H.replies, r ≠ 0#u64 → RBlk st s r → RBlk st s' r) : RKeep st H H H.scs H.replies s s' :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h, rs, rn, rp, hRI.screp,
    fun r hr h0 hb => (hRI.next r hr h0).2 hb, hRI.prev, blk⟩

/-- (gen 82) **`ValidReplies` across a step keeping the reply links** (`RKeep`): every clause, the rank unchanged. -/
theorem ValidReplies.tr {H' : Heap} {Ks Kr : Set U64} {s s' : S} (VR : ValidReplies st H s)
    (K : RKeep st H H' Ks Kr s s') : ValidReplies st H' s' := by
  have sK : ∀ c ∈ H'.scs, L.mem s' (scReplyA c) ≠ 0#u64 → c ∈ Ks := fun c hc h0 => (K.ns c hc).resolve_right h0
  have nK : ∀ r ∈ H'.replies, L.mem s' (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → r ∈ Kr := fun r hr h0 =>
    (K.nr r hr).resolve_right fun h => h0 h.1
  have pK : ∀ r ∈ H'.replies, L.mem s' (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → r ∈ Kr := fun r hr h0 =>
    (K.nr r hr).resolve_right fun h => h0 h.2
  obtain ⟨f, hf⟩ := VR.rank
  refine ⟨fun c hc h0 => ?_, fun r hr h0 hb => ?_, fun r hr h0 => ?_, fun c hc h0 => ?_, fun r hr h0 hb => ?_,
    fun r hr h0 => ?_, ⟨f, fun r hr h0 hb => ?_⟩⟩
  · have hk := sK c hc h0
    rw [K.rs c hk] at h0 ⊢
    exact K.blk _ (K.ts c hk h0) h0 (VR.screp c (K.ks c hk) h0)
  · have hk := nK r hr h0
    rw [K.rn r hk] at h0 hb ⊢
    exact K.blk _ (K.tn r hk h0 hb) h0 (VR.rnext r (K.kr r hk) h0 hb)
  · have hk := pK r hr h0
    rw [K.rp r hk] at h0 ⊢
    exact K.blk _ (K.tp r hk h0) h0 (VR.rprev r (K.kr r hk) h0)
  · have hk := sK c hc h0
    rw [K.rs c hk] at h0 ⊢
    rw [K.rn _ (K.ts c hk h0)]
    exact VR.schd c (K.ks c hk) h0
  · have hk := nK r hr h0
    rw [K.rn r hk] at h0 hb ⊢
    rw [K.rp _ (K.tn r hk h0 hb)]
    exact VR.nxpv r (K.kr r hk) h0 hb
  · have hk := pK r hr h0
    rw [K.rp r hk] at h0 ⊢
    rw [K.rn _ (K.tp r hk h0)]
    exact VR.pvnx r (K.kr r hk) h0
  · have hk := nK r hr h0
    rw [K.rn r hk] at h0 hb ⊢
    exact hf r (K.kr r hk) h0 hb

/-- **The AArch64 boot layout** (case fact, module docstring). -/
structure A64Layout (st : machine.Store S) [L : LawfulStore st] (H : Heap) (OS : Set U64) (ia ie : Nat) (s : S) :
    Prop where
  h0 : H 0#u64 = none
  /-- (gen 129, Architect ruling 23:39Z item 4) The whole state block `[ksb, ksb + ks::SIZE)` does not wrap. -/
  ksw : (L.ksb s).val + 788736 ≤ 2 ^ 64
  idleIn : ia ≤ (L.idleW s).val ∧ (L.idleW s).val < ie
  /-- (gen 101, Architect ruling of 2026-11-29 03:48Z, item 1) The idle thread's SC (its `SC` field word) lies in the
  idle area too (module docstring). -/
  idleScIn : ia ≤ (L.mem s (scA (L.idleW s))).val ∧ (L.mem s (scA (L.idleW s))).val < ie
  idleOff : ∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false → ie ≤ p.val ∨ p.val + 2 ^ b.val ≤ ia
  /-- (gen 75) No RAM untyped region starts at the null address (module docstring). -/
  ut0 : ∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false → 0 < p.val
  /-- (gen 93) No `OS` slot covers a low state-block word `ksb + o`, `o < 224` (MdbLiveX's `KsLoApart`; module
  docstring). -/
  kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32)

/-- **The invoked slot's placement and lookup facts** (`UtDecP.of_bundle`'s, module docstring). -/
structure SysPlace (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Sg Rp Nt OS : Set U64) (s : S)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (slot : U64) : Prop where
  heap : HeapOK H
  os : OSOK H.tcbs H.omega Sg OS
  win : WinOK H.tcbs H.omega
  ty : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s
  core0 : 0#u64 ∈ Cs
  ext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS
  src : slot ∈ OS
  slotw : CapSlotW H.tcbs H.omega H.frame slot
  wu : WuApart OS (L.ksb s)

/-! ## `DropOK` -/

theorem ne0_of_heap (h0 : H 0#u64 = none) {x : U64} {k : HKind} (h : H x = some k) : x ≠ 0#u64 := fun e => by
  rw [e, h0] at h; cases h

/-- **`DropOK` from liveness** (module docstring): over any drop set `D` keeping the live objects and the idle
thread, with the kernel words off it. -/
theorem DropOK.of_alive {D : U64 → Prop} {Ac : Set U64} {s : S}
    (hB : BXI st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hH : HeapOK H)
    (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (hact : L.actionW s = 0#u64)
    (hrun : Runnable (L.mem s (stA (L.curW s)))) (hcsc : L.cscW s ∈ Ac)
    (hA : ∀ q k, H q = some k → LiveQ st H Cs s q → ¬ D q) (hI : ¬ D (L.idleW s))
    (hks : ∀ o : U64, o.val < 223488 → o.val % 8 = 0 → OffDrop H D (wa (L.ksb s) o))
    (hnd : ∀ c ∈ Cs, ∀ b : U64, L.nodeBase s c ≤ b.val → b.val < L.nodeBase s c + 4288 → OffDrop H D b) :
    DropOK st H D Cs s := by
  obtain ⟨⟨Q, R, hQ⟩, -, hX, -, hSC⟩ := hB
  have hRI := hX.2.1
  have hE := hX.2.2
  have kept : ∀ x, (x ≠ 0#u64 → ∃ k, H x = some k ∧ LiveQ st H Cs s x) → KeptRef H D x := by
    intro x h hx hD
    by_cases e : x = 0#u64
    · subst e; exact hx h0
    · obtain ⟨k, hk, hl⟩ := h e; exact hA x k hk hl hD
  have tmr : ∀ x, Tz H.tcbs x → (x ∈ H.tcbs → L.mem s (tdA x) ≠ 0#u64) → KeptRef H D x := fun x hz ht =>
    kept x fun h0' => ⟨.tcb, hz.ne0 h0', LiveQ.tcb (hz.ne0 h0') (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (ht (hz.ne0 h0')))))))⟩
  have armed : ∀ x ∈ H.tcbs, (∃ y ∈ H.tcbs, L.mem s (tlA y) = x ∨ L.mem s (trA y) = x ∨ L.mem s (tpA y) = x) ∨
      (∃ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.TIMER_ROOT) = x ∨
        L.mem s (L.nodeAt s c layout.node.TIMER_MIN) = x) → L.mem s (tdA x) ≠ 0#u64 := by
    intro x hx hl hd
    have nl := hE.rb.no_link hQ.tcbs hx hd
    rcases hl with ⟨y, hy, e⟩ | ⟨c, hc, e⟩
    · obtain ⟨a, b, d⟩ := nl.1 y hy
      rcases e with e | e | e
      · exact a e
      · exact b e
      · exact d e
    · obtain ⟨a, b⟩ := nl.2 c hc
      rcases e with e | e
      · exact a e
      · exact b e
  refine
    { heap := hH, h0 := h0, ks := hks, nodes := hnd,
      dead := fun q k hq hD => ?_, cur := ?_, csc := ?_,
      rnext := fun r hr _ hb => kept _ fun h0' =>
        ⟨.reply, (hRI.next r hr h0').2 hb, LiveQ.reply ((hRI.next r hr h0').2 hb) (VR.rnext r hr h0' hb).tcb⟩,
      rprev := fun r hr _ => kept _ fun h0' =>
        ⟨.reply, hRI.prev r hr h0', LiveQ.reply (hRI.prev r hr h0') (VR.rprev r hr h0').tcb⟩,
      screp := fun c hc _ => kept _ fun h0' =>
        ⟨.reply, hRI.screp c hc h0', LiveQ.reply (hRI.screp c hc h0') (VR.screp c hc h0').tcb⟩,
      bnd := fun t ht _ => kept _ fun h0' =>
        ⟨.ntfn, hE.bnd t ht h0', LiveQ.ntfn (hE.bnd t ht h0')
          (Or.inr (Or.inl (by rw [hE.bs.tb t ht h0']; exact ne0_of_heap h0 ht)))⟩,
      scn := fun c hc _ => kept _ fun h0' =>
        ⟨.ntfn, hE.scn c hc h0', LiveQ.ntfn (hE.scn c hc h0')
          (Or.inr (Or.inr (by
            obtain ⟨z, hz⟩ := hc
            rw [hE.bs.sn c ⟨z, hz⟩ (ne0_of_heap h0 hz) h0']; exact ne0_of_heap h0 hz)))⟩,
      ntb := fun n hn _ => kept _ fun h0' =>
        ⟨.tcb, (hE.ntb n hn).ne0 h0', LiveQ.tcb ((hE.ntb n hn).ne0 h0')
          (Or.inr (Or.inr (Or.inl (by rw [hE.bs.nt n hn h0']; exact ne0_of_heap h0 hn))))⟩,
      yto := fun t ht _ => kept _ fun h0' => by
        obtain ⟨z, hz⟩ := hE.yt.2.1 t ht h0'
        exact ⟨.sc z, hz, LiveQ.sc ⟨z, hz⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))))⟩,
      yfrom := fun c hc _ => kept _ fun h0' =>
        ⟨.tcb, hE.yt.2.2 c hc h0', LiveQ.tcb (hE.yt.2.2 c hc h0')
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))))))⟩,
      tl := fun y hy _ =>
        ⟨tmr _ (hE.tm.lt y hy) fun hx => armed _ hx (Or.inl ⟨y, hy, Or.inl rfl⟩),
          tmr _ (hE.tm.rt y hy) fun hx => armed _ hx (Or.inl ⟨y, hy, Or.inr (Or.inl rfl)⟩),
          tmr _ (hE.tm.pt y hy) fun hx => armed _ hx (Or.inl ⟨y, hy, Or.inr (Or.inr rfl)⟩),
          kept _ fun h0' => ⟨.tcb, (hE.tm.dn y hy).ne0 h0', LiveQ.tcb ((hE.tm.dn y hy).ne0 h0')
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨y, hy, Or.inl rfl⟩)))))))⟩,
          kept _ fun h0' => ⟨.tcb, (hE.tm.dp y hy).ne0 h0', LiveQ.tcb ((hE.tm.dp y hy).ne0 h0')
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨y, hy, Or.inr rfl⟩)))))))⟩⟩,
      node := fun c hc =>
        ⟨tmr _ (hE.tm.root c hc) fun hx => armed _ hx (Or.inr ⟨c, hc, Or.inl rfl⟩),
          tmr _ (hE.tm.min c hc) fun hx => armed _ hx (Or.inr ⟨c, hc, Or.inr rfl⟩),
          kept _ fun h0' => ⟨.tcb, (hE.tm.dh c hc).ne0 h0', LiveQ.tcb ((hE.tm.dh c hc).ne0 h0')
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨c, hc, rfl⟩)))))))⟩⟩ }
  · -- dead
    have hn : ¬ LiveQ st H Cs s q := fun hl => hA q k hq hl hD
    have hq0 := ne0_of_heap h0 hq
    refine ⟨fun ht => ?_, fun he => ?_, fun hn' => ?_, fun hr => ?_, fun z hz => ?_⟩
    · have hT : ¬ LiveT st H Cs s q := fun l => hn (LiveQ.tcb ht l)
      simp only [LiveT, not_or, not_not] at hT
      exact ⟨hT.1, hT.2.1, hT.2.2.1, by rw [hact]; exact hq0, fun e => hI (e ▸ hD), hT.2.2.2.1⟩
    · exact Classical.byContradiction fun h => hn (Or.inr (Or.inl ⟨he, h⟩))
    · have hT : ¬ (L.epState s q = 1#u64 ∨ L.mem s (ntfnBtA q) ≠ 0#u64 ∨ L.mem s (ntfnScA q) ≠ 0#u64) :=
        fun l => hn (LiveQ.ntfn hn' l)
      simp only [not_or, not_not] at hT
      exact hT
    · exact Classical.byContradiction fun h => hn (LiveQ.reply hr h)
    · have hT : ¬ LiveS st H s q := fun l => hn (LiveQ.sc ⟨z, hz⟩ l)
      simp only [LiveS, not_or, not_not] at hT
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩
  · -- cur
    exact hA _ _ hQ.curT (LiveQ.tcb hQ.curT (Or.inl (runnable_ne_inactive hrun)))
  · -- csc
    obtain ⟨z, hz⟩ := hE.cur
    exact hA _ _ hz (LiveQ.sc ⟨z, hz⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hSC.act _ ⟨z, hz⟩).1 hcsc)))))))

/-- An object meeting a RAM untyped's region lies inside it (MdbRstD's `RegionIn`). -/
theorem RegionD.inside {lo hi : Nat} (hR : RegionIn H lo hi) {q : U64} {k : HKind} (hq : H q = some k)
    (hD : RegionD H lo hi q) : lo ≤ q.val ∧ q.val + 2 ^ k.bits ≤ hi :=
  hR q k hq (by simpa [RegionD, hq, Option.elim] using hD)

/-- **`DropOK` at a childless RAM untyped slot** (module docstring). -/
theorem DropOK.of_liveNamed {U Ac : Set U64} {s0 : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 cap extra)
    (B : SysZ st H Cs OS s0) (P : SysPlace st H Cs Sg Rp Nt OS s0 extra slot)
    (hc : capA st s0 slot = .Untyped p sb fi false) (LN : LiveNamed st H Cs OS ia ie s0)
    (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0)
    (he : cdt.ensure_no_children st s0 slot = ok (core.result.Result.Ok ())) :
    DropOK st H (RegionD H p.val (p.val + 2 ^ sb.val)) Cs s0 := by
  have hRin : RegionIn H p.val (p.val + 2 ^ sb.val) := B.ur.rin P.src hc
  obtain ⟨G, par, hT, -, -⟩ := B.stz.1.1.tree
  have hNK := cdt.ensure_no_children.noKey P.os hT.utRangeOrd B.stz.1.2.1 P.src hc he
  have hoff := B.stz.2.2 slot P.src p sb fi hc
  have hio := LY.idleOff slot P.src p sb fi hc
  have hA : ∀ q k, H q = some k → LiveQ st H Cs s0 q → ¬ RegionD H p.val (p.val + 2 ^ sb.val) q := by
    intro q k hq hl hD
    obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hD
    have : 1 ≤ 2 ^ k.bits := Nat.one_le_two_pow
    by_cases hia : ia ≤ q.val ∧ q.val < ie
    · rcases hio with h | h <;> omega
    · obtain ⟨x, hx, hk, n1, n2, -⟩ := LN q k hq hl hia
      exact hNK x hx hk ⟨by omega, by omega⟩
  obtain ⟨⟨Q, R, hQ⟩, -⟩ := D.bxi
  refine DropOK.of_alive D.bxi P.heap LY.h0 VR D.act D.run D.csc hA ?_ ?_ ?_
  · intro hD
    obtain ⟨i1, i2⟩ := RegionD.inside hRin (show H (L.idleW s0) = some .tcb from hQ.idleT) hD
    have := LY.idleIn
    simp only [HKind.bits] at i2
    rcases hio with h | h <;> omega
  · intro o ho _ q k hq hD hin
    obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hD
    have hw : (wa (L.ksb s0) o).val = (L.ksb s0).val + o.val := by
      have := LY.ksw
      exact wadd_val (by omega)
    have h1 := hin.1; have h2 := hin.2
    rw [hw] at h1 h2
    rcases hoff.2 with h | h <;> omega
  · intro c hc' b h1 h2 q k hq hD hin
    obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hD
    have h3 := hin.1; have h4 := hin.2
    rcases hoff.1 c hc' with h | h <;> omega

/-- **`UtDecP` with no `drop` case fact** (module docstring): QueueInvAll's `DecPre`, the bundle `SysZ`, the slot's
placement `SysPlace`, the slot read, and the liveness facts `LiveNamed`, `ValidReplies`, `A64Layout`. -/
theorem UtDecP.of_live {U Ac : Set U64} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (B : SysZ st H Cs OS s0) (P : SysPlace st H Cs Sg Rp Nt OS s0 extra slot)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (LN : LiveNamed st H Cs OS ia ie s0)
    (VR : ValidReplies st H s0) (LY : A64Layout st H OS ia ie s0) :
    UtDecP st H Cs Sg Rp Nt OS s0 extra slot p sb fi dev :=
  UtDecP.of_bundle D B P.heap P.os P.win P.ty P.core0 P.ext P.src hcap P.slotw P.wu fun hd ⟨v, he⟩ => by
    subst hd
    cases v
    exact DropOK.of_liveNamed D B P (okinj ((capA_eq s0 slot).symm.trans hcap)) LN VR LY he

/-! ## Boot and transfer -/

/-- **Boot**: every heap object in the idle area (the idle TCBs and SCs, `create_idle_threads`). -/
theorem LiveNamed.ofIdle {ia ie : Nat} {s : S} (h : ∀ q k, H q = some k → ia ≤ q.val ∧ q.val < ie) :
    LiveNamed st H Cs OS ia ie s :=
  fun q k hq _ hn => absurd (h q k hq) hn

/-- **Boot**: no reply object, and no SC with a reply stack. -/
theorem ValidReplies.empty {s : S} (hr : ∀ r, r ∉ H.replies) (hs : ∀ c ∈ H.scs, L.mem s (scReplyA c) = 0#u64) :
    ValidReplies st H s :=
  ⟨fun c hc h => absurd (hs c hc) h, fun r h => absurd h (hr r), fun r h => absurd h (hr r),
    fun c hc h => absurd (hs c hc) h, fun r h => absurd h (hr r), fun r h => absurd h (hr r),
    ⟨fun _ => 0, fun r h => absurd h (hr r)⟩⟩

/-- **`LiveNamed` across a step** (the form every preservation goes through): each object live after the step,
off the idle area, was live before over the same kind, or is named after the step (a new object and its new cap);
every cap naming an object before has a cap naming it after. -/
theorem LiveNamed.transfer {H' : Heap} {OS' : Set U64} {ia ie : Nat} {s s' : S} (h : LiveNamed st H Cs OS ia ie s)
    (hl : ∀ q k, H' q = some k → LiveQ st H' Cs s' q → ¬ (ia ≤ q.val ∧ q.val < ie) →
      (H q = some k ∧ LiveQ st H Cs s q) ∨ ∃ y ∈ OS', NamesA (capA st s' y) q k)
    (hn : ∀ x ∈ OS, ∀ q k, NamesA (capA st s x) q k → ∃ y ∈ OS', NamesA (capA st s' y) q k) :
    LiveNamed st H' Cs OS' ia ie s' := fun q k hq hl' hia => by
  rcases hl q k hq hl' hia with ⟨h1, h2⟩ | hy
  · obtain ⟨x, hx, hnx⟩ := h q k h1 h2 hia
    exact hn x hx q k hnx
  · exact hy

end ST
end R
end W7

end

end Fl4ProofsA64.P1
