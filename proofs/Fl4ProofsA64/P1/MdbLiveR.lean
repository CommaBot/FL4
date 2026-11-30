/-
P1 (aarch64, gen 82): **the reply finaliser's non-donating arms keep `SymL ∧ ValidReplies ∧ A64Layout` and kill
the reply** (Architect ruling of 2026-11-28 17:33Z, item 3), over MdbLiveF's exact-word frame `LvF` and MdbLive's
full `ValidReplies` (stack symmetry S1–S3 and the acyclicity rank, gen 82).

* **`reply_remove r t`, exactly** (`ipc.rs:185–219`): the written set **`RemX r t n p hd`** (named by the start
  values `n` / `p` of `r`'s masked `NEXT` / `PREV` and the head bit `hd`: `t`'s `STATE`, `r`'s `TCB` / `PREV` /
  `NEXT`, `p`'s `NEXT`, and the SC `n`'s `REPLY` (head) or the reply `n`'s `PREV` (not head)) and the values
  **`RemV`** (`r`'s words and `t`'s state null / inactive; popped: the SC names `p`, `p` takes `r`'s raw `NEXT`;
  otherwise the neighbours' links to `r` null). Steps: **`ipc.reply_unlink.lvv`**, **`ipc.reply_pop.lv`** (the
  arm where the caller keeps an SC: no `donate`), **`ipc.reply_remove.lv`**.
* **`ValidReplies.rem`**: from these words `ValidReplies` holds again. Popped: an SC naming `r` is the head's SC
  (S1), now naming `p ≠ r` (S3 against the head bit) whose `NEXT` names it with the head bit; a reply `NEXT`-naming
  `r` is `p` (S2); nothing `PREV`-names `r` (S3). Off the head: no SC names `r` (S1), `NEXT` → `r` only from `p`
  (S2), `PREV` → `r` only from `n` (S3), all cleared; the rank gives `n ≠ r` and `p ≠ r`. A blocked reply other
  than `r` stays blocked (its caller is not `t`: `ReplyInv0.back`). The rank is unchanged (cleared or head words
  are stops).
* **`ipc.cancel_ipc.lvR`**: `cancel_ipc` of a thread waiting to receive (`clear_fault`, `ep_dequeue`,
  `reply_unlink` of its reply, `TS_INACTIVE`) over MdbLiveE's round set `RndX`, its reply's `TCB` null;
  `ValidReplies` by MdbLiveE's `ValidReplies.rnd`.
* Tops **`fin_reply.lv`** (frame `FinRpX`: `STATE` words, SC `REPLY` words, reply words; `ValidReplies`; the reply's
  `TCB` null) and **`fin_reply.live`**: a final reply cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout`
  and leaves the reply dead (cap slots through `K7.fin_reply.blk`'s footprint, `OSKeep.of_kwd7`).

The donating arm (the caller has no SC: `donate → migrate_tcb`) was excluded in gen 82 by the case hypothesis
**`NoDon st s p`**; `fin_reply.lv` keeps it (that lemma covers the non-donating arms only).

(gen 83, Architect ruling of 2026-11-28 18:27Z, item 1) **The donating arm; `NoDon` removed from `fin_reply.live`.**
* Records: **`RemK`** (the words `reply_remove` keeps, `LvF.remK`'s conclusion; `RemK.of_lv`, `RemK.don`), **`YKeep`**
  (yield links, base, core, idle thread), **`DonK`** (what the donation keeps: `YKeep`, every reply word, SC `REPLY`
  word and `STATE` word; `DonK.of_lv`, `DonK.of_mig` for `migrate_tcb`'s footprint, `DonK.trans`), **`DonP`** (what
  the donation needs: the queues, the signal words, the SC's bound thread typed, its core a core, the caller running
  no VCPU, `DbgS`, `DbgTz`; `DonP.pre`). `ValidReplies.remK` (gen 82's `ValidReplies.rem` proof over `RemK`; `rem` its
  corollary), `YieldS.yk`, `DbgTz.lv`.
* **`smp.migrate_tcb.sym`**: `migrate_tcb` keeps `DbgS` — MdbLiveD's `objects.debug_remove.sym`, the affinity write
  (`DbgS.aff_wr`), **`objects.debug_append.view`** / **`DbgS.append`** (a thread on no list linked in front of its
  core's head); the VCPU steps write nothing for a thread running no VCPU (QueueIpc's `migrate_vcpu_idle`).
* **`schedcontext.donate.don`**: the stall (`IpiW.lv`), `dequeue` / `release_remove` (`qfoot_keep`: `Fr`), the old
  bound thread's `SC` field, `reschedule_required` (**`sched.reschedule_required.lvq`**, queues only), then the SC's
  `TCB` word, the caller's `SC` field and `migrate_tcb` (`.sym` with QueueIpc's `.frame`): `DonK ∧ DbgS ∧ DbgTz`.
* `reply_pop`'s shared steps **`ipc.reply_pop.pre`** (first three writes) and **`ipc.reply_pop.tail`** (`PREV`,
  `reply_unlink`), used by `ipc.reply_pop.lv` (proof only) and **`ipc.reply_pop.don`**; **`ipc.reply_remove.don`**;
  **`fin_reply.don`** (the donating arm of the finaliser); **`fin_reply.live`** without `NoDon` (case split on it).

(gen 84, Architect ruling of 2026-11-28 19:15Z, item 1) **`reply_remove_tcb`**: values **`RemT`** (at a stack head
the SC's `REPLY` and `p`'s `NEXT` null), **`ipc.reply_remove_tcb.lv`** (exact, `RemX`), the shared neighbour-clearing
tail **`ipc.reply_remove.mid`** (CPS; `ipc.reply_remove.lv` now uses it, proof only), **`ValidReplies.remKT`** (gen
83's `remK` proof with its popped branch generalised in place to `RemV ∨ RemT`), `ValidReplies.remK` / **`.remT`** its
instances.

(gen 89, Architect ruling of 2026-11-28 21:58Z, item 2) **Written liveness words of live objects**, for MdbLiveP's
reply finaliser: **`DbgIT`** (a debug-list member over `T`), record **`LvK`** (the liveness words of the objects off
a set `E` kept, no debug head moved onto one; `refl` / `trans` / `mono`, **`LvK.ofLv`** from an `LvF` frame),
**`DbgIT.lv`**, record **`DbgK`** (what `migrate_tcb` keeps of the debug lists), **`LvK.of_mig`**. Strengthened in
place (posts only, one more conjunct each): **`smp.migrate_tcb.sym`** (`∧ DbgK`, from the `debug_remove` /
`debug_append` views), **`schedcontext.donate.don`**, **`ipc.reply_pop.don`**, **`ipc.reply_remove.don`** (`∧ LvK`
over the caller, the head's SC, its old thread and the debug members); `fin_reply.don`'s proof takes the new shape.

(gen 124) **`DonPX`** / **`schedcontext.donate.donX`**: `donate.don` over any queue exclusion (the proof moved
there, `donate.don` its corollary by `DonP.toX`; statement unchanged) — for `send_ipc`'s non-call donation.

Named premises: none new. `fin_reply.live` takes the existing [J] `RunVcpuInv` for `K7.fin_reply.blk`'s footprint
(as `K7` / `K8.fin_reply.blk` do) and, in the donating arm, for the caller running no VCPU (`RunVcpuInv.zero`). Case
facts: `ScApart` (as `fin_sc.live`); `NoDon` only in `fin_reply.lv`.
(gen 90, Architect ruling of 2026-11-28 22:29Z, item 1) **`DbgK.of_rm`**: `debug_remove`'s view keeps `DbgK`
(factored out of `smp.migrate_tcb.sym`'s proof, which now uses it; reused by MdbLiveT's `finThrRest.lv`).
-/
import Fl4ProofsA64.P1.MdbLiveE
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

/-! ## Written set and values -/

/-- **`reply_remove r t`'s written set** (module docstring), over `r`'s masked `NEXT` `n`, masked `PREV` `p` and
head bit `hd` at the start. -/
@[reducible] def RemX (r t n p : U64) (hd : Bool) : LvX :=
  ⟨fun a k => a = t ∧ k = 3328, fun a k => hd = true ∧ a = n ∧ k = 32, fun _ _ => False,
    fun a k => (a = r ∧ (k = 0 ∨ k = 8 ∨ k = 16)) ∨ (a = p ∧ k = 16) ∨ (hd = false ∧ a = n ∧ k = 8)⟩

/-- **`reply_remove r t`'s written values** (module docstring); `w` is `r`'s raw `NEXT` at the start. -/
structure RemV (st : machine.Store S) [L : LawfulStore st] (r t n p w : U64) (s' : S) : Prop where
  tcb : L.mem s' (rTcbA r) = 0#u64
  st : L.mem s' (stA t) = sched.TS_INACTIVE
  nx : L.mem s' (rNextA r) = 0#u64
  pv : L.mem s' (rPrevA r) = 0#u64
  pop : headBit w = true → n ≠ 0#u64 → L.mem s' (scReplyA n) = p ∧ (p ≠ 0#u64 → p ≠ r → L.mem s' (rNextA p) = w)
  mid : (headBit w = false ∨ n = 0#u64) →
    (p ≠ 0#u64 → L.mem s' (rNextA p) = 0#u64) ∧ (n ≠ 0#u64 → L.mem s' (rPrevA n) = 0#u64)

/-- (gen 84) **`reply_remove_tcb`'s written values** (`ipc.rs` `reply_remove_tcb`): as `RemV` off the head; at a
stack head the SC `n`'s `REPLY` word is null (not `p`) and `p`'s `NEXT` is null (the lower segment is orphaned). -/
structure RemT (st : machine.Store S) [L : LawfulStore st] (r t n p w : U64) (s' : S) : Prop where
  tcb : L.mem s' (rTcbA r) = 0#u64
  st : L.mem s' (stA t) = sched.TS_INACTIVE
  nx : L.mem s' (rNextA r) = 0#u64
  pv : L.mem s' (rPrevA r) = 0#u64
  pop : headBit w = true → n ≠ 0#u64 → L.mem s' (scReplyA n) = 0#u64 ∧ (p ≠ 0#u64 → L.mem s' (rNextA p) = 0#u64)
  mid : (headBit w = false ∨ n = 0#u64) →
    (p ≠ 0#u64 → L.mem s' (rNextA p) = 0#u64) ∧ (n ≠ 0#u64 → L.mem s' (rPrevA n) = 0#u64)

theorem lvR_next : layout.reply.NEXT.val = 16 := by simp [layout.reply.NEXT]
theorem lvR_prev : layout.reply.PREV.val = 8 := by simp [layout.reply.PREV]
theorem lvR_tcb : layout.reply.TCB.val = 0 := by simp [layout.reply.TCB]
theorem lvR_scr : layout.sc.REPLY.val = 32 := by simp [layout.sc.REPLY]

/-- A liveness word off a written set (unfolding; the remaining disequalities from the context). -/
local macro "lvx_nm" : tactic =>
  `(tactic| (simp only [LvX.u, LvX.tc, LvX.sc, LvX.nt, LvX.rp, LvX.none, RemX, lvR_next, lvR_prev, lvR_tcb,
    lvR_scr, show (16 : Nat) ≠ 0 by decide, show (16 : Nat) ≠ 8 by decide, show (8 : Nat) ≠ 0 by decide,
    show (8 : Nat) ≠ 16 by decide, show (0 : Nat) ≠ 8 by decide, show (0 : Nat) ≠ 16 by decide, eq_self_iff_true, and_true, true_and, and_false, false_and, or_false, false_or, not_or, not_and,
    not_false_eq_true, not_true_eq_false] <;>
    first | assumption | exact ⟨‹_›, ‹_›⟩ | exact fun h => absurd h ‹_›))

theorem LvX.ule {X Y Z : LvX} (h1 : X.le Z) (h2 : Y.le Z) : (X.u Y).le Z :=
  ⟨fun a k h => Or.elim h (h1.1 a k) (h2.1 a k), fun a k h => Or.elim h (h1.2.1 a k) (h2.2.1 a k),
    fun a k h => Or.elim h (h1.2.2.1 a k) (h2.2.2.1 a k), fun a k h => Or.elim h (h1.2.2.2 a k) (h2.2.2.2 a k)⟩

theorem LvX.le_rfl (X : LvX) : X.le X := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem LvX.rp_le {Z : LvX} {b : U64} {j : Nat} (h : Z.r b j) : (LvX.rp b j).le Z :=
  ⟨fun _ _ h' => False.elim h', fun _ _ h' => False.elim h', fun _ _ h' => False.elim h', fun _ _ h' => by
    obtain ⟨rfl, rfl⟩ := h'; exact h⟩

theorem LvX.sc_le {Z : LvX} {b : U64} {j : Nat} (h : Z.c b j) : (LvX.sc b j).le Z :=
  ⟨fun _ _ h' => False.elim h', fun _ _ h' => by obtain ⟨rfl, rfl⟩ := h'; exact h, fun _ _ h' => False.elim h',
    fun _ _ h' => False.elim h'⟩

theorem LvX.tc_le {Z : LvX} {b : U64} {j : Nat} (h : Z.t b j) : (LvX.tc b j).le Z :=
  ⟨fun _ _ h' => by obtain ⟨rfl, rfl⟩ := h'; exact h, fun _ _ h' => False.elim h', fun _ _ h' => False.elim h',
    fun _ _ h' => False.elim h'⟩

/-- `reply_unlink`'s set is in `RemX`. -/
theorem RemX.tail {r t n p : U64} {hd : Bool} : ((LvX.rp r 0).u (LvX.tc t 3328)).le (RemX r t n p hd) :=
  LvX.ule (LvX.rp_le (Or.inl ⟨rfl, Or.inl rfl⟩)) (LvX.tc_le ⟨rfl, rfl⟩)

/-- The words `RemX` keeps. -/
theorem LvF.remK {s s' : S} {r t n p : U64} {hd : Bool} (f : LvF st T Cs Rp Scs Nt (RemX r t n p hd) s s') :
    (∀ x ∈ Rp, x ≠ r → L.mem s' (rTcbA x) = L.mem s (rTcbA x)) ∧
    (∀ x ∈ Rp, x ≠ r → x ≠ p → L.mem s' (rNextA x) = L.mem s (rNextA x)) ∧
    (∀ x ∈ Rp, x ≠ r → (hd = false → x ≠ n) → L.mem s' (rPrevA x) = L.mem s (rPrevA x)) ∧
    (∀ c ∈ Scs, (hd = true → c ≠ n) → L.mem s' (scReplyA c) = L.mem s (scReplyA c)) ∧
    (∀ u ∈ T, u ≠ t → L.mem s' (stA u) = L.mem s (stA u)) := by
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  have oT : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  refine ⟨fun x hx hxr => f.r x hx _ oT (by lvx_nm), fun x hx hxr hxp => f.r x hx _ oN (by lvx_nm),
    fun x hx hxr hxn => f.r x hx _ oP ?_, fun c hc hcn => f.c c hc _ oR ?_, fun u hu hut => ?_⟩
  · simp only [RemX, layout.reply.PREV]
    rintro (⟨e, -⟩ | ⟨-, h⟩ | ⟨hb, e, -⟩)
    · exact hxr e
    · simp at h
    · exact hxn hb e
  · simp only [RemX]
    rintro ⟨hb, e, -⟩
    exact hcn hb e
  · rw [stA_eq]; exact f.t u hu 3328#u64 (by unfold LvO; simp) fun h => hut h.1

/-! ## (gen 83) Kept words along the donating arm -/

/-- (gen 83) **The words `reply_remove r t` keeps** (`LvF.remK`'s conclusion as a record), so that the donation
(which writes words off `LvF`'s liveness words: queue links, debug lists, heads) can stand between two frames. -/
structure RemK (st : machine.Store S) [L : LawfulStore st] (T Rp Scs : Set U64) (r t n p : U64) (hd : Bool)
    (s s' : S) : Prop where
  tc : ∀ x ∈ Rp, x ≠ r → L.mem s' (rTcbA x) = L.mem s (rTcbA x)
  nx : ∀ x ∈ Rp, x ≠ r → x ≠ p → L.mem s' (rNextA x) = L.mem s (rNextA x)
  pv : ∀ x ∈ Rp, x ≠ r → (hd = false → x ≠ n) → L.mem s' (rPrevA x) = L.mem s (rPrevA x)
  sr : ∀ c ∈ Scs, (hd = true → c ≠ n) → L.mem s' (scReplyA c) = L.mem s (scReplyA c)
  st : ∀ u ∈ T, u ≠ t → L.mem s' (stA u) = L.mem s (stA u)

theorem RemK.of_lv {s s' : S} {r t n p : U64} {hd : Bool} (f : LvF st T Cs Rp Scs Nt (RemX r t n p hd) s s') :
    RemK st T Rp Scs r t n p hd s s' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := f.remK
  exact ⟨a1, a2, a3, a4, a5⟩

/-- (gen 83) **The yield links, the state block base, the core and the idle thread kept.** -/
structure YKeep (st : machine.Store S) [L : LawfulStore st] (T Scs : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  cpu : L.cpu s' = L.cpu s
  idle : L.idleW s' = L.idleW s
  yt : ∀ y ∈ T, L.mem s' (yieldA y) = L.mem s (yieldA y)
  yf : ∀ c ∈ Scs, L.mem s' (scYieldFromA c) = L.mem s (scYieldFromA c)

/-- (gen 83) **What the donation keeps**: `YKeep`, every reply word, every SC `REPLY` word, every `STATE` word. -/
structure DonK (st : machine.Store S) [L : LawfulStore st] (T Rp Scs : Set U64) (s s' : S) : Prop
    extends YKeep st T Scs s s' where
  rp : ∀ x ∈ Rp, ∀ o : U64, LvRO o.val → L.mem s' (wa x o) = L.mem s (wa x o)
  rep : ∀ c ∈ Scs, L.mem s' (scReplyA c) = L.mem s (scReplyA c)
  sts : ∀ y ∈ T, L.mem s' (stA y) = L.mem s (stA y)

/-- (gen 83) **What the donation back to `t` from the SC `n` needs** (`schedcontext.donate.don`): the queues, the
signal words, `n`'s bound thread typed, `n`'s core a core, `t` running no VCPU, the debug lists. -/
structure DonP (st : machine.Store S) [L : LawfulStore st] (T Cs Ω Sg : Set U64) (H : Heap) (n t : U64) (s : S) :
    Prop where
  q : ∃ Q R, SchedQueuesInv st T Cs Ω H s Q R
  sg : SgOK st Ω Sg s
  fr : L.mem s (scTcbA n) ≠ 0#u64 → L.mem s (scTcbA n) ∈ T
  core : L.mem s (scCoreA n) ∈ Cs
  rv : L.mem s (runVcpuA t) = 0#u64
  dbg : DbgS st T Cs s
  dz : DbgTz st T Cs s

/-- (gen 124) **`DonP` with the queue invariant over any exclusion `X`**: `send_ipc`'s non-call donation runs with
the dequeued receiver still excluded (`schedcontext.donate.donX`; its proof reads the queue invariant only through
`X`-generic lemmas). -/
structure DonPX (st : machine.Store S) [L : LawfulStore st] (T Cs Ω Sg : Set U64) (H : Heap) (n t : U64) (s : S) :
    Prop where
  q : ∃ X Q R, SchedQueuesInvX st T Cs Ω H X s Q R
  sg : SgOK st Ω Sg s
  fr : L.mem s (scTcbA n) ≠ 0#u64 → L.mem s (scTcbA n) ∈ T
  core : L.mem s (scCoreA n) ∈ Cs
  rv : L.mem s (runVcpuA t) = 0#u64
  dbg : DbgS st T Cs s
  dz : DbgTz st T Cs s

theorem DonP.toX {n t : U64} {s : S} (P : DonP st T Cs Ω Sg H n t s) : DonPX st T Cs Ω Sg H n t s :=
  ⟨P.q.elim fun Q h => h.elim fun R h => ⟨∅, Q, R, h⟩, P.sg, P.fr, P.core, P.rv, P.dbg, P.dz⟩

section keep
variable {s s1 s2 s3 s' : S} {X : LvX}

theorem YKeep.trans (h1 : YKeep st T Scs s1 s2) (h2 : YKeep st T Scs s2 s3) : YKeep st T Scs s1 s3 :=
  ⟨h2.ksb.trans h1.ksb, h2.cpu.trans h1.cpu, h2.idle.trans h1.idle, fun y hy => (h2.yt y hy).trans (h1.yt y hy),
    fun c hc => (h2.yf c hc).trans (h1.yf c hc)⟩

theorem DonK.trans (h1 : DonK st T Rp Scs s1 s2) (h2 : DonK st T Rp Scs s2 s3) : DonK st T Rp Scs s1 s3 :=
  { toYKeep := h1.toYKeep.trans h2.toYKeep
    rp := fun x hx o ho => (h2.rp x hx o ho).trans (h1.rp x hx o ho)
    rep := fun c hc => (h2.rep c hc).trans (h1.rep c hc)
    sts := fun y hy => (h2.sts y hy).trans (h1.sts y hy) }

/-- `YKeep` along a frame writing no yield link. -/
theorem YKeep.of_lv (f : LvF st T Cs Rp Scs Nt X s s') (hT : ∀ y k, X.t y k → k ≠ 3472)
    (hC : ∀ c k, X.c c k → k ≠ 56) : YKeep st T Scs s s' :=
  ⟨f.ksb, f.cpu, f.idle, fun y hy => f.t y hy 3472#u64 (by unfold LvO; simp) fun h => hT _ _ h (by simp),
    fun c hc => f.c c hc _ (by unfold LvSO; simp [layout.sc.YIELD_FROM])
      fun h => hC _ _ h (by simp [layout.sc.YIELD_FROM])⟩

/-- `DonK` along a frame writing no reply word, no SC `REPLY` / `YIELD_FROM` word, no `STATE` / `YIELD_TO` word. -/
theorem DonK.of_lv (f : LvF st T Cs Rp Scs Nt X s s') (hT : ∀ y k, X.t y k → k ≠ 3328 ∧ k ≠ 3472)
    (hC : ∀ c k, X.c c k → k ≠ 32 ∧ k ≠ 56) (hR : ∀ r k, ¬ X.r r k) : DonK st T Rp Scs s s' :=
  { toYKeep := YKeep.of_lv f (fun y k h => (hT y k h).2) (fun c k h => (hC c k h).2)
    rp := fun x hx o ho => f.r x hx o ho (hR _ _)
    rep := fun c hc => f.c c hc _ (by unfold LvSO; simp [layout.sc.REPLY])
      fun h => (hC _ _ h).1 (by simp [layout.sc.REPLY])
    sts := fun y hy => by
      rw [stA_eq]; exact f.t y hy 3328#u64 (by unfold LvO; simp) fun h => (hT _ _ h).1 (by simp) }

/-- **`RemK` through a donation**: the donation keeps every word `RemK` names. -/
theorem RemK.don {r t n p : U64} {hd : Bool} (k1 : RemK st T Rp Scs r t n p hd s s1)
    (d : DonK st T Rp Scs s1 s2) (k2 : RemK st T Rp Scs r t n p hd s2 s') : RemK st T Rp Scs r t n p hd s s' :=
  ⟨fun x hx e => (k2.tc x hx e).trans ((d.rp x hx _ (by unfold LvRO; simp [layout.reply.TCB])).trans (k1.tc x hx e)),
    fun x hx e1 e2 => (k2.nx x hx e1 e2).trans
      ((d.rp x hx _ (by unfold LvRO; simp [layout.reply.NEXT])).trans (k1.nx x hx e1 e2)),
    fun x hx e1 e2 => (k2.pv x hx e1 e2).trans
      ((d.rp x hx _ (by unfold LvRO; simp [layout.reply.PREV])).trans (k1.pv x hx e1 e2)),
    fun c hc e => (k2.sr c hc e).trans ((d.rep c hc).trans (k1.sr c hc e)),
    fun u hu e => (k2.st u hu e).trans ((d.sts u hu).trans (k1.st u hu e))⟩

/-- **`YieldS` over kept yield links.** -/
theorem YieldS.yk (Y : YieldS st T Scs s) (hy : YT st T Scs s) (k : YKeep st T Scs s s') : YieldS st T Scs s' := by
  refine ⟨fun c hc h0 => ?_, fun t ht h0 => ?_⟩
  · rw [k.yf c hc] at h0 ⊢; rw [k.yt _ (hy.2.2 c hc h0)]; exact Y.fy c hc h0
  · rw [k.yt t ht] at h0 ⊢; rw [k.yf _ (hy.2.1 t ht h0)]; exact Y.yf t ht h0

/-- **The debug lists stay typed** along a frame off the debug links. -/
theorem DbgTz.lv (hz : DbgTz st T Cs s) (f : LvF st T Cs Rp Scs Nt X s s')
    (hX : ∀ y k, X.t y k → k ≠ 3576 ∧ k ≠ 3584) : DbgTz st T Cs s' :=
  ⟨fun y hy => by
      rw [show dnA y = wa y 3576#u64 from rfl, f.t y hy 3576#u64 (by unfold LvO; simp) fun h => (hX _ _ h).1 rfl]
      exact hz.dn y hy,
    fun y hy => by
      rw [show dpA y = wa y 3584#u64 from rfl, f.t y hy 3584#u64 (by unfold LvO; simp) fun h => (hX _ _ h).2 rfl]
      exact hz.dp y hy,
    fun c hc => by rw [f.hd c hc]; exact hz.dh c hc⟩

/-- (gen 89) **A debug-list member over `T`**: some thread's debug link or some core's debug head names `q`
(MdbLive's `DbgIn` over `H.tcbs` is this with `T = H.tcbs`). -/
def DbgIT (st : machine.Store S) [L : LawfulStore st] (T Cs : Set U64) (s : S) (q : U64) : Prop :=
  (∃ y ∈ T, L.mem s (dnA y) = q ∨ L.mem s (dpA y) = q) ∨
    ∃ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = q

/-- (gen 89) **The liveness words of the objects off `E` kept** (for MdbLiveM's liveness monotonicity, where `E`
holds only objects live before): every TCB / SC / notification liveness word and every reply `TCB` word of an
object off `E`, and no debug head moved onto an object off `E`. Unlike `LvF`, a step changing debug heads (as
`migrate_tcb`) is one. -/
structure LvK (st : machine.Store S) [L : LawfulStore st] (T Cs Rp Scs Nt : Set U64) (E : U64 → Prop) (s s' : S) :
    Prop where
  t : ∀ y ∈ T, ¬ E y → ∀ K : U64, LvO K.val → L.mem s' (wa y K) = L.mem s (wa y K)
  c : ∀ c ∈ Scs, ¬ E c → ∀ o : U64, LvSO o.val → L.mem s' (wa c o) = L.mem s (wa c o)
  n : ∀ n ∈ Nt, ¬ E n → ∀ o : U64, LvNO o.val → L.mem s' (wa n o) = L.mem s (wa n o)
  r : ∀ r ∈ Rp, ¬ E r → L.mem s' (rTcbA r) = L.mem s (rTcbA r)
  hd : ∀ c ∈ Cs, ∀ q, ¬ E q → L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = q →
    L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = q

theorem LvK.refl (E : U64 → Prop) (s : S) : LvK st T Cs Rp Scs Nt E s s :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ h => h⟩

theorem LvK.trans {E : U64 → Prop} (h1 : LvK st T Cs Rp Scs Nt E s1 s2) (h2 : LvK st T Cs Rp Scs Nt E s2 s3) :
    LvK st T Cs Rp Scs Nt E s1 s3 :=
  ⟨fun y hy he K hK => (h2.t y hy he K hK).trans (h1.t y hy he K hK),
    fun c hc he o ho => (h2.c c hc he o ho).trans (h1.c c hc he o ho),
    fun n hn he o ho => (h2.n n hn he o ho).trans (h1.n n hn he o ho),
    fun r hr he => (h2.r r hr he).trans (h1.r r hr he),
    fun c hc q hq e => h1.hd c hc q hq (h2.hd c hc q hq e)⟩

theorem LvK.mono {E E' : U64 → Prop} (h : LvK st T Cs Rp Scs Nt E s s') (hE : ∀ q, E q → E' q) :
    LvK st T Cs Rp Scs Nt E' s s' :=
  ⟨fun y hy he => h.t y hy (fun e => he (hE _ e)), fun c hc he => h.c c hc (fun e => he (hE _ e)),
    fun n hn he => h.n n hn (fun e => he (hE _ e)), fun r hr he => h.r r hr (fun e => he (hE _ e)),
    fun c hc q hq => h.hd c hc q (fun e => hq (hE _ e))⟩

/-- **An `LvF` step writing only words of objects in `E` is an `LvK E` step.** -/
theorem LvK.ofLv {E : U64 → Prop} (f : LvF st T Cs Rp Scs Nt X s s') (hT : ∀ y k, X.t y k → E y)
    (hC : ∀ c k, X.c c k → E c) (hN : ∀ n k, X.n n k → E n) (hR : ∀ r, X.r r 0 → E r) :
    LvK st T Cs Rp Scs Nt E s s' :=
  ⟨fun y hy he K hK => f.t y hy K hK fun h => he (hT _ _ h),
    fun c hc he o ho => f.c c hc o ho fun h => he (hC _ _ h),
    fun n hn he o ho => f.n n hn o ho fun h => he (hN _ _ h),
    fun r hr he => f.r r hr _ (by unfold LvRO; simp [layout.reply.TCB]) fun h => he (hR _ (by
      simpa [layout.reply.TCB] using h)),
    fun c hc _ _ e => (f.hd c hc).symm.trans e⟩

/-- **Debug-list membership across a frame off the debug links.** -/
theorem DbgIT.lv {q : U64} (f : LvF st T Cs Rp Scs Nt X s s') (hX : ∀ y k, X.t y k → k ≠ 3576 ∧ k ≠ 3584)
    (h : DbgIT st T Cs s' q) : DbgIT st T Cs s q := by
  rcases h with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
  · rw [show dnA y = wa y 3576#u64 from rfl, f.t y hy 3576#u64 (by unfold LvO; simp)
      fun h => (hX _ _ h).1 rfl] at e
    exact Or.inl ⟨y, hy, Or.inl e⟩
  · rw [show dpA y = wa y 3584#u64 from rfl, f.t y hy 3584#u64 (by unfold LvO; simp)
      fun h => (hX _ _ h).2 rfl] at e
    exact Or.inl ⟨y, hy, Or.inr e⟩
  · rw [f.hd c hc] at e
    exact Or.inr ⟨c, hc, e⟩

/-- (gen 89) **What `migrate_tcb t` keeps of the debug lists**: the links of a thread other than `t` that is no
member before, and every head after is `t` or a member before. -/
structure DbgK (st : machine.Store S) [L : LawfulStore st] (T Cs : Set U64) (t : U64) (s s' : S) : Prop where
  dn : ∀ y ∈ T, y ≠ t → ¬ DbgIT st T Cs s y → L.mem s' (dnA y) = L.mem s (dnA y)
  dp : ∀ y ∈ T, y ≠ t → ¬ DbgIT st T Cs s y → L.mem s' (dpA y) = L.mem s (dpA y)
  hd : ∀ c ∈ Cs, L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS) = t ∨
    DbgIT st T Cs s (L.mem s' (L.nodeAt s' c layout.node.DEBUG_TCBS))

/-- (gen 90) **`debug_remove t`'s values keep `DbgK`** (MdbLiveD's `objects.debug_remove.view`): a thread other
than `t` keeps its links unless it is `t`'s neighbour (a member), and the new head of `t`'s core is `t`'s successor
(a member) or the old head (factored out of gen 89's `smp.migrate_tcb.sym`). -/
theorem DbgK.of_rm {s s' : S} {t : U64} (ht : t ∈ T)
    (V : DView st T Cs s s'
      (fun y => if y = t then 0#u64 else
        if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ t ∧ L.mem s (dpA t) ≠ 0#u64 ∧
          y = L.mem s (dpA t) then L.mem s (dnA t) else L.mem s (dnA y))
      (fun y => if y = t then 0#u64 else
        if L.mem s (dnA t) ≠ 0#u64 ∧ y = L.mem s (dnA t) then L.mem s (dpA t) else L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) ∧ L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) = t then
        L.mem s (dnA t) else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) :
    DbgK st T Cs t s s' :=
  ⟨fun y hy hyt hyD => by rw [V.dn y hy, if_neg hyt, if_neg fun h => hyD (Or.inl ⟨t, ht, Or.inr h.2.2.symm⟩)],
    fun y hy hyt hyD => by rw [V.dp y hy, if_neg hyt, if_neg fun h => hyD (Or.inl ⟨t, ht, Or.inl h.2.symm⟩)],
    fun c hc => Or.inr (by
      rw [V.hd c hc]
      split
      · exact Or.inl ⟨t, ht, Or.inl rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩)⟩

/-- `reply_pop`'s tail writes (`r`'s `PREV`, `reply_unlink`) write `t`'s `STATE` word only among the TCB words. -/
theorem RemX.tl (r t : U64) : ∀ y k, ((LvX.rp r 8).u ((LvX.rp r 0).u (LvX.tc t 3328))).t y k → k = 3328 :=
  fun y k hk => by rcases hk with h | h | ⟨-, e⟩ <;> first | exact e | exact (h : False).elim

theorem RemX.tlc (r t : U64) : ∀ c k, ¬ ((LvX.rp r 8).u ((LvX.rp r 0).u (LvX.tc t 3328))).c c k :=
  fun c k hk => by rcases hk with h | h | h <;> exact (h : False).elim

end keep

/-! ## (gen 83) `migrate_tcb` keeps `DbgS` -/

section mig
variable {A : Type _} {ar : machine.Arch A}

/-- **`debug_append`'s values** (`objects.rs:418–427`) for a thread `t` heading no list: `t` links in front of
its core's head `h` (`debug_next t = h`, `debug_prev t = 0`, `debug_prev h = t`) and heads the list. -/
theorem objects.debug_append.view (s : S) (t : U64) (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
    (hc : L.mem s (affA t) ∈ Cs) (ht : t ∈ T) (hD : DbgTz st T Cs s)
    (hnt : L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ t) :
    objects.debug_append st s t ⦃ s' => DView st T Cs s s'
      (fun y => if y = t then L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) else L.mem s (dnA y))
      (fun y => if y = t then 0#u64 else
        if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
          y = L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) then t else L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) then t else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS)) ⦄ := by
  unfold objects.debug_append
  step with obj.Tcb.affinity.spec as ⟨cpu, ecpu⟩
  step with obj.node_get.spec as ⟨hd, ehd⟩
  subst ecpu ehd
  have V1 := (DView.refl (st := st) (T := T) (Cs := Cs) s).wdp hT hN (v := 0#u64) ht
  refine WP.spec_bind (obj.Tcb.set_debug_prev.wr s t 0#u64) fun s1 e1 => ?_
  subst e1
  refine WP.spec_bind (obj.Tcb.set_debug_next.wr _ t _) fun s2 e2 => ?_
  subst e2
  have V2 := V1.wdn hT hN (v := L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS)) ht
  refine WP.spec_bind (Pₘ := fun r : S × U64 => r.2 = t ∧ DView st T Cs s r.1
      (fun y => if y = t then L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) else L.mem s (dnA y))
      (fun y => if y = t then 0#u64 else
        if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
          y = L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) then t else L.mem s (dpA y))
      (fun c => L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) ?_ ?_
  · split
    · rename_i hn
      have hn' : L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 := by simpa using hn
      have hdT := (hD.dh _ hc).ne0 hn'
      refine WP.spec_bind (obj.Tcb.set_debug_prev.wr _ _ t) fun s3 e3 => ?_
      subst e3
      have V3 := V2.wdp hT hN (v := t) hdT
      refine (WP.spec_ok _).2 ⟨rfl, V3.dn, fun y hy => ?_, V3.aff, V3.hd, V3.ksb⟩
      rw [V3.dp y hy]
      by_cases e1 : y = L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS)
      · rw [if_pos e1, if_neg (fun e => hnt (e1.symm.trans e)), if_pos ⟨hn', e1⟩]
      · rw [if_neg e1]
        by_cases e2 : y = t
        · rw [if_pos e2, if_pos e2]
        · rw [if_neg e2, if_neg e2, if_neg (fun h => e1 h.2)]
    · rename_i hn
      have hn' : L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) = 0#u64 := by
        apply UScalar.eq_of_val_eq; simpa using hn
      refine (WP.spec_ok _).2 ⟨rfl, V2.dn, fun y hy => ?_, V2.aff, V2.hd, V2.ksb⟩
      rw [V2.dp y hy]
      by_cases e2 : y = t
      · rw [if_pos e2, if_pos e2]
      · rw [if_neg e2, if_neg e2, if_neg (fun h => h.1 hn')]
  rintro ⟨s3, t1⟩ ⟨e, V3⟩
  try simp only [WP.uncurry'_pair]
  try dsimp only at e
  rw [e]
  refine WP.spec_mono (obj.node_set.spec s3 _ _ _) fun s4 e4 => ?_
  subst e4
  exact V3.whd hT hN hc

/-- **`debug_append`'s values keep `DbgS`** for a thread on no list (`t`'s links null, heading no list): nothing
links to `t` (`DbgS.dn` / `.dp` against its null links), the old head `h` has `debug_prev` null and `t`'s core as
its affinity (`DbgS.hd`), so `t` in front of `h` is again doubly linked and `h` keeps the affinity of its
predecessor. -/
theorem DbgS.append {s s' : S} {t : U64} (hT : TcbPlaced T) (D : DbgS st T Cs s) (hD : DbgTz st T Cs s)
    (hc : L.mem s (affA t) ∈ Cs) (ht : t ∈ T) (hn0 : L.mem s (dnA t) = 0#u64) (hp0 : L.mem s (dpA t) = 0#u64)
    (hnh : ∀ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) ≠ t)
    (V : DView st T Cs s s'
      (fun y => if y = t then L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) else L.mem s (dnA y))
      (fun y => if y = t then 0#u64 else
        if L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
          y = L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) then t else L.mem s (dpA y))
      (fun c => if c = L.mem s (affA t) then t else L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS))) :
    DbgS st T Cs s' := by
  have T0 : ∀ y ∈ T, y ≠ 0#u64 := fun y hy e => (hT y hy).ne0 (by rw [e]; rfl)
  have ht0 := T0 t ht
  have Hd : L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 →
      L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS) ∈ T ∧
        L.mem s (dpA (L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS))) = 0#u64 ∧
        L.mem s (affA (L.mem s (L.nodeAt s (L.mem s (affA t)) layout.node.DEBUG_TCBS))) = L.mem s (affA t) :=
    fun h0 => ⟨(hD.dh _ hc).ne0 h0, D.hd _ hc h0⟩
  have hht := hnh _ hc
  have Vdn := V.dn
  have Vdp := V.dp
  have Vhd := V.hd
  have Vaf := V.aff
  generalize hcpu : L.mem s (affA t) = cpu at hc Hd hht Vdn Vdp Vhd
  generalize hh : L.mem s (L.nodeAt s cpu layout.node.DEBUG_TCBS) = h at Hd hht Vdn Vdp Vhd
  -- nothing links to `t`
  have nN : ∀ y ∈ T, L.mem s (dnA y) ≠ t := fun y hy e => by
    have h1 := D.dn y hy (by rw [e]; exact ht0); rw [e, hp0] at h1; exact T0 y hy h1.symm
  have nP : ∀ y ∈ T, L.mem s (dpA y) ≠ t := fun y hy e => by
    have h1 := D.dp y hy (by rw [e]; exact ht0); rw [e, hn0] at h1; exact T0 y hy h1.symm
  refine ⟨fun y hy h0 => ?_, fun y hy h0 => ?_, fun c hc' h0 => ?_, fun y hy h0 => ?_⟩
  · -- `dn`
    rw [Vdn y hy] at h0 ⊢
    by_cases eyt : y = t
    · rw [if_pos eyt] at h0 ⊢
      rw [Vdp h (Hd h0).1, if_neg hht, if_pos ⟨h0, rfl⟩, eyt]
    · rw [if_neg eyt] at h0 ⊢
      have hzT := (hD.dn y hy).ne0 h0
      rw [Vdp _ hzT, if_neg (nN y hy)]
      have hzh : ¬ (h ≠ 0#u64 ∧ L.mem s (dnA y) = h) := fun ⟨hh0, e⟩ => by
        have h1 := D.dn y hy h0
        rw [e, (Hd hh0).2.1] at h1; exact T0 y hy h1.symm
      rw [if_neg hzh]; exact D.dn y hy h0
  · -- `dp`
    rw [Vdp y hy] at h0 ⊢
    by_cases eyt : y = t
    · rw [if_pos eyt] at h0; exact absurd rfl h0
    rw [if_neg eyt] at h0 ⊢
    by_cases ec : h ≠ 0#u64 ∧ y = h
    · rw [if_pos ec] at h0 ⊢
      rw [Vdn t ht, if_pos rfl, ec.2]
    · rw [if_neg ec] at h0 ⊢
      have hzT := (hD.dp y hy).ne0 h0
      rw [Vdn _ hzT, if_neg (nP y hy)]; exact D.dp y hy h0
  · -- `hd`
    rw [Vhd c hc'] at h0 ⊢
    by_cases ec : c = cpu
    · rw [if_pos ec] at h0 ⊢
      rw [Vdp t ht, if_pos rfl, Vaf t ht, hcpu, ec]
      exact ⟨rfl, rfl⟩
    · rw [if_neg ec] at h0 ⊢
      have hzT := (hD.dh c hc').ne0 h0
      obtain ⟨hz0, hza⟩ := D.hd c hc' h0
      generalize hz : L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = z at h0 hzT hz0 hza
      have hzt : z ≠ t := fun e => hnh c hc' (hz.trans e)
      rw [Vdp z hzT, if_neg hzt, Vaf z hzT]
      have hzh : ¬ (h ≠ 0#u64 ∧ z = h) := fun ⟨hh0, e⟩ => by
        have h1 := (Hd hh0).2.2; rw [← e, hza] at h1; exact ec h1
      rw [if_neg hzh]; exact ⟨hz0, hza⟩
  · -- `aff`
    rw [Vdn y hy] at h0 ⊢
    by_cases eyt : y = t
    · rw [if_pos eyt] at h0 ⊢
      rw [Vaf h (Hd h0).1, Vaf y hy, (Hd h0).2.2, eyt, hcpu]
    · rw [if_neg eyt] at h0 ⊢
      have hzT := (hD.dn y hy).ne0 h0
      rw [Vaf _ hzT, Vaf y hy]; exact D.aff y hy h0

/-- **The affinity write of a thread on no debug list keeps `DbgS`** (`migrate_tcb` between `debug_remove` and
`debug_append`): links and heads are kept, and no list member's affinity changes. -/
theorem DbgS.aff_wr {s : S} {t v : U64} (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
    (D : DbgS st T Cs s) (hD : DbgTz st T Cs s) (ht : t ∈ T) (hn0 : L.mem s (dnA t) = 0#u64)
    (hp0 : L.mem s (dpA t) = 0#u64) (hnh : ∀ c ∈ Cs, L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) ≠ t) :
    DbgS st T Cs (L.wr s (affA t) v) ∧ DbgTz st T Cs (L.wr s (affA t) v) ∧
      L.mem (L.wr s (affA t) v) (dnA t) = 0#u64 ∧ L.mem (L.wr s (affA t) v) (dpA t) = 0#u64 ∧
      (∀ c ∈ Cs, L.mem (L.wr s (affA t) v) (L.nodeAt (L.wr s (affA t) v) c layout.node.DEBUG_TCBS) ≠ t) ∧
      L.mem (L.wr s (affA t) v) (affA t) = v ∧ (∀ c ∈ Cs, NodePlaced st T (L.wr s (affA t) v) c) := by
  have hta := hT t ht
  have haa : Aligned (affA t) := field_aligned (K := 3520#u64) hta (by simp) (by simp)
  have T0 : ∀ y ∈ T, y ≠ 0#u64 := fun y hy e => (hT y hy).ne0 (by rw [e]; rfl)
  have kn : ∀ y ∈ T, L.mem (L.wr s (affA t) v) (dnA y) = L.mem s (dnA y) := fun y hy =>
    rd_ne haa (field_aligned (K := 3576#u64) (hT y hy) (by simp) (by simp))
      (field_ne (K1 := 3520#u64) (K2 := 3576#u64) hta (hT y hy) (by simp) (by simp) (fun _ => by simp))
  have kp : ∀ y ∈ T, L.mem (L.wr s (affA t) v) (dpA y) = L.mem s (dpA y) := fun y hy =>
    rd_ne haa (field_aligned (K := 3584#u64) (hT y hy) (by simp) (by simp))
      (field_ne (K1 := 3520#u64) (K2 := 3584#u64) hta (hT y hy) (by simp) (by simp) (fun _ => by simp))
  have ka : ∀ y ∈ T, y ≠ t → L.mem (L.wr s (affA t) v) (affA y) = L.mem s (affA y) := fun y hy hyt =>
    rd_ne haa (field_aligned (K := 3520#u64) (hT y hy) (by simp) (by simp))
      (field_ne (K1 := 3520#u64) (K2 := 3520#u64) hta (hT y hy) (by simp) (by simp) (fun e => absurd e.symm hyt))
  have kh : ∀ c ∈ Cs, L.mem (L.wr s (affA t) v) (L.nodeAt (L.wr s (affA t) v) c layout.node.DEBUG_TCBS) =
      L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) := fun c hc => by
    rw [nodeAt_wr]
    exact rd_ne haa (nodeAt_aligned (hN c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
      (fun e => node_ne_field (K := 3520#u64) (hN c hc) (by rw [debug_val]; omega) ht hta (by simp) e.symm)
  refine ⟨⟨fun y hy h0 => ?_, fun y hy h0 => ?_, fun c hc h0 => ?_, fun y hy h0 => ?_⟩,
    ⟨fun y hy => by rw [kn y hy]; exact hD.dn y hy, fun y hy => by rw [kp y hy]; exact hD.dp y hy,
      fun c hc => by rw [kh c hc]; exact hD.dh c hc⟩,
    by rw [kn t ht]; exact hn0, by rw [kp t ht]; exact hp0, fun c hc => by rw [kh c hc]; exact hnh c hc,
    rd_eq haa, fun c hc => (hN c hc).wr⟩
  · rw [kn y hy] at h0 ⊢; rw [kp _ ((hD.dn y hy).ne0 h0)]; exact D.dn y hy h0
  · rw [kp y hy] at h0 ⊢; rw [kn _ ((hD.dp y hy).ne0 h0)]; exact D.dp y hy h0
  · rw [kh c hc] at h0 ⊢
    have hm := (hD.dh c hc).ne0 h0
    rw [kp _ hm, ka _ hm (hnh c hc)]; exact D.hd c hc h0
  · rw [kn y hy] at h0 ⊢
    have hzT := (hD.dn y hy).ne0 h0
    have hzt : L.mem s (dnA y) ≠ t := fun e => by
      have h1 := D.dn y hy h0; rw [e, hp0] at h1; exact T0 y hy h1.symm
    have hyt : y ≠ t := fun e => h0 (by rw [e]; exact hn0)
    rw [ka _ hzT hzt, ka y hy hyt]; exact D.aff y hy h0

/-- **`migrate_tcb.sym`** (Architect ruling of 2026-11-28 18:27Z, item 1): `migrate_tcb t cpu` keeps `DbgS` —
`debug_remove` (MdbLiveD's `objects.debug_remove.sym`), the affinity write (`DbgS.aff_wr`), `debug_append`
(`DbgS.append`); the VCPU steps write nothing for a thread running no VCPU (QueueIpc's `migrate_vcpu_idle`). -/
theorem smp.migrate_tcb.sym (hA : P0.ArchTotal ar) (s : S) (a : A) (t cpu : U64) (hT : TcbPlaced T)
    (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hD : DbgTz st T Cs s) (D : DbgS st T Cs s) (hc : L.mem s (affA t) ∈ Cs)
    (hcpu : cpu ∈ Cs) (ht : t ∈ T) (hrv : L.mem s (runVcpuA t) = 0#u64) :
    smp.migrate_tcb st ar s a t cpu ⦃ s' _ => DbgS st T Cs s' ∧ DbgK st T Cs t s s' ⦄ := by
  have hta := hT t ht
  unfold smp.migrate_tcb
  step with obj.Tcb.affinity.spec as ⟨af, haf⟩
  split
  · refine WP.spec_bind (WP.spec_and (objects.debug_remove.sym s t hT hN hD D hc ht)
      (WP.spec_and (objects.debug_remove.frame s t hT hN hD hc ht)
        (objects.debug_remove.view s t hT hN hD hc ht))) fun s1 hh => ?_
    obtain ⟨⟨D1, n1, p1, h1, -⟩, ⟨w1, z1⟩, V1⟩ := hh
    refine WP.spec_bind (hA.fpu_flush _ _) fun a2 _ => ?_
    refine WP.spec_bind (hA.fpu_release _ _) fun a3 _ => ?_
    have rv1 : L.mem s1 (runVcpuA t) = 0#u64 :=
      (w1.mem_eq (field_aligned (K := 3672#u64) hta (by simp) (by simp))
        (notDbgW_field (K := 3672#u64) hT hN ht (by simp) (by simp))).trans hrv
    refine migrate_vcpu_idle hA s1 a3 t cpu rv1 _ fun a4 => ?_
    try dsimp only
    refine WP.spec_bind (obj.Tcb.set_affinity.wr s1 t cpu) fun s2 e2 => ?_
    subst e2
    have hN1 : ∀ c ∈ Cs, NodePlaced st T s1 c := fun c hc' => (hN c hc').ksb w1.1
    obtain ⟨D2, z2, n2, p2, h2, a2', hN2⟩ := DbgS.aff_wr (v := cpu) hT hN1 D1 z1 ht n1 p1 h1
    refine WP.spec_bind (objects.debug_append.view _ t hT hN2 (by rw [a2']; exact hcpu) ht z2
      (by rw [a2']; exact h2 cpu hcpu)) fun s3 V => ?_
    refine (WP.spec_ok _).2 ⟨DbgS.append hT D2 z2 (by rw [a2']; exact hcpu) ht n2 p2 h2 V, ?_⟩
    -- (gen 89) the debug words through the three steps
    have haa : Aligned (affA t) := field_aligned (K := 3520#u64) hta (by simp) (by simp)
    have kn : ∀ y ∈ T, L.mem (L.wr s1 (affA t) cpu) (dnA y) = L.mem s1 (dnA y) := fun y hy =>
      rd_ne haa (field_aligned (K := 3576#u64) (hT y hy) (by simp) (by simp))
        (field_ne (K1 := 3520#u64) (K2 := 3576#u64) hta (hT y hy) (by simp) (by simp) (fun _ => by simp))
    have kp : ∀ y ∈ T, L.mem (L.wr s1 (affA t) cpu) (dpA y) = L.mem s1 (dpA y) := fun y hy =>
      rd_ne haa (field_aligned (K := 3584#u64) (hT y hy) (by simp) (by simp))
        (field_ne (K1 := 3520#u64) (K2 := 3584#u64) hta (hT y hy) (by simp) (by simp) (fun _ => by simp))
    have kh : ∀ c ∈ Cs, L.mem (L.wr s1 (affA t) cpu) (L.nodeAt (L.wr s1 (affA t) cpu) c layout.node.DEBUG_TCBS) =
        L.mem s1 (L.nodeAt s1 c layout.node.DEBUG_TCBS) := fun c hc => by
      rw [nodeAt_wr]
      exact rd_ne haa (nodeAt_aligned (hN1 c hc) (by rw [debug_val]; omega) (by rw [debug_val]))
        (fun e => node_ne_field (K := 3520#u64) (hN1 c hc) (by rw [debug_val]; omega) ht hta (by simp) e.symm)
    have K1 := DbgK.of_rm ht V1
    have hW : L.mem (L.wr s1 (affA t) cpu) (L.nodeAt (L.wr s1 (affA t) cpu) (L.mem (L.wr s1 (affA t) cpu) (affA t))
        layout.node.DEBUG_TCBS) = L.mem s1 (L.nodeAt s1 cpu layout.node.DEBUG_TCBS) := by
      rw [a2']; exact kh cpu hcpu
    refine ⟨fun y hy hyt hyD => ?_, fun y hy hyt hyD => ?_, fun c hc => ?_⟩
    · rw [V.dn y hy, if_neg hyt, kn y hy, K1.dn y hy hyt hyD]
    · have hne : ¬ (L.mem (L.wr s1 (affA t) cpu) (L.nodeAt (L.wr s1 (affA t) cpu)
          (L.mem (L.wr s1 (affA t) cpu) (affA t)) layout.node.DEBUG_TCBS) ≠ 0#u64 ∧
          y = L.mem (L.wr s1 (affA t) cpu) (L.nodeAt (L.wr s1 (affA t) cpu)
            (L.mem (L.wr s1 (affA t) cpu) (affA t)) layout.node.DEBUG_TCBS)) := fun h => by
        have := K1.hd cpu hcpu
        rw [← hW, ← h.2] at this
        exact this.elim hyt hyD
      rw [V.dp y hy, if_neg hyt, if_neg hne, kp y hy, K1.dp y hy hyt hyD]
    · rw [V.hd c hc]
      split
      · exact Or.inl rfl
      · rw [kh c hc]; exact K1.hd c hc
  · try simp only [Aeneas.Std.bind_ok]
    exact (WP.spec_ok _).2 ⟨D, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun c hc => Or.inr (Or.inr ⟨c, hc, rfl⟩)⟩

end mig

/-! ## Atomic steps -/

section atom
variable {A : Type _} {ar : machine.Arch A} {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

/-- **`reply_unlink r t`, exactly**: the frame, `r`'s `TCB` word null and `t` inactive. -/
theorem ipc.reply_unlink.lvv (r t : U64) (hr : r ∈ Rp) (ht : t ∈ T) :
    ipc.reply_unlink st s r t ⦃ s' => LvF st T Cs Rp Scs Nt ((LvX.rp r 0).u (LvX.tc t 3328)) s s' ∧
      L.mem s' (rTcbA r) = 0#u64 ∧ L.mem s' (stA t) = sched.TS_INACTIVE ⦄ := by
  have oT : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s1, e1⟩
  subst e1
  have g1 : LvF st T Cs Rp Scs Nt (LvX.rp r 0) s (L.wr s (rTcbA r) 0#u64) :=
    LvF.wrR C (v := 0#u64) hr (o0 := layout.reply.TCB) (by simp [layout.reply.TCB]) (by simp [layout.reply.TCB])
      (j := 0) (by simp [layout.reply.TCB])
  have v1 : L.mem (L.wr s (rTcbA r) 0#u64) (rTcbA r) = 0#u64 := L.mem_wr_same (C.al_r hr oT)
  exact WP.spec_mono (sched.set_thread_state.lvv (C.wr _ _) t _ ht) fun _ ⟨g2, e2⟩ =>
    ⟨g1.trans g2, (g2.r r hr _ oT False.elim).trans v1, e2⟩

/-- (gen 83) **`reply_pop`'s first three writes** (both arms): the SC `n` names `p`, `p` takes `r`'s raw `NEXT`
`w`, `r`'s `NEXT` null; the frame `RemX` and the written words. -/
theorem ipc.reply_pop.pre {B : Type _} (r t n p w : U64) (hr : r ∈ Rp) (hb : headBit w = true) (hcS : n ∈ Scs)
    (hpR : p ≠ 0#u64 → p ∈ Rp) (k : S → Result B) {P : B → Prop}
    (hk : ∀ s3 : S, LvF st T Cs Rp Scs Nt (RemX r t n p (headBit w)) s s3 →
      WritesIn st s s3 (fun b => b = scReplyA n ∨ (p ≠ 0#u64 ∧ b = rNextA p) ∨ b = rNextA r) →
      L.mem s3 (scReplyA n) = p → (p ≠ 0#u64 → p ≠ r → L.mem s3 (rNextA p) = w) → L.mem s3 (rNextA r) = 0#u64 →
      k s3 ⦃ P ⦄) :
    (do
      let s1 ← obj.Sc.set_reply st n s p
      let s2 ← if p != 0#u64 then obj.Reply.set_next_raw st p s1 w else ok s1
      let s3 ← obj.Reply.set_next st r s2 0#u64 false
      k s3) ⦃ P ⦄ := by
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  step with obj.Sc.set_reply.spec as ⟨s1, e1⟩
  subst e1
  have g1 : LvF st T Cs Rp Scs Nt (LvX.sc n 32) s (L.wr s (scReplyA n) p) :=
    LvF.wrC C (v := p) hcS (o0 := layout.sc.REPLY) (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])
      (j := 32) (by simp [layout.sc.REPLY])
  have v1 : L.mem (L.wr s (scReplyA n) p) (scReplyA n) = p := L.mem_wr_same (C.al_c hcS oR)
  have w1 : WritesIn st s (L.wr s (scReplyA n) p) (· = scReplyA n) := writesIn_wr (C.al_c hcS oR)
  have C1 := C.wr (scReplyA n) p
  refine WP.spec_bind (Pₘ := fun s2 => LvF st T Cs Rp Scs Nt (RemX r t n p (headBit w)) s s2 ∧
      WritesIn st s s2 (fun b => b = scReplyA n ∨ (p ≠ 0#u64 ∧ b = rNextA p) ∨ b = rNextA r) ∧
      L.mem s2 (scReplyA n) = p ∧ (p ≠ 0#u64 → p ≠ r → L.mem s2 (rNextA p) = w)) ?_ ?_
  · split
    · rename_i hp0
      have hp0' : p ≠ 0#u64 := by simpa using hp0
      refine WP.spec_mono (obj.Reply.set_next_raw.val _ p _) fun s2 e2 => ?_
      subst e2
      have g2 : LvF st T Cs Rp Scs Nt (LvX.rp p 16) (L.wr s (scReplyA n) p) _ :=
        LvF.wrR C1 (v := w) (hpR hp0') (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT])
          (by simp [layout.reply.NEXT]) (j := 16) (by simp [layout.reply.NEXT])
      exact ⟨(g1.trans g2).mono (LvX.ule (LvX.sc_le ⟨hb, rfl, rfl⟩) (LvX.rp_le (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        (w1.trans (writesIn_wr (C1.al_r (hpR hp0') oN))).mono fun b hb' =>
          hb'.elim Or.inl fun e => Or.inr (Or.inl ⟨hp0', e⟩),
        (g2.c n hcS _ oR (by lvx_nm)).trans v1, fun _ _ => L.mem_wr_same (C1.al_r (hpR hp0') oN)⟩
    · rename_i hp0
      have hp0' : p = 0#u64 := UScalar.eq_of_val_eq (by simpa using hp0)
      exact (WP.spec_ok _).2 ⟨g1.mono (LvX.sc_le ⟨hb, rfl, rfl⟩), w1.mono fun b hb' => Or.inl hb', v1,
        fun h => absurd hp0' h⟩
  intro s2 ⟨g2, w2, v2, x2⟩
  have C2 := C.of_lv g2
  refine WP.spec_bind (obj.Reply.set_next.val0 s2 r 0#u64) fun s3 e3 => ?_
  rw [zero_link] at e3
  subst e3
  have g3 : LvF st T Cs Rp Scs Nt (LvX.rp r 16) s2 (L.wr s2 (rNextA r) 0#u64) :=
    LvF.wrR C2 (v := 0#u64) hr (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
      (j := 16) (by simp [layout.reply.NEXT])
  exact hk _ ((g2.trans g3).mono (LvX.ule (LvX.le_rfl _) (LvX.rp_le (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))))
    ((w2.trans (writesIn_wr (C2.al_r hr oN))).mono fun b hb' => hb'.elim id fun e => Or.inr (Or.inr e))
    ((g3.c n hcS _ oR (by lvx_nm)).trans v2) (fun hp0 hpr => (g3.r p (hpR hp0) _ oN (by lvx_nm)).trans (x2 hp0 hpr))
    (L.mem_wr_same (C2.al_r hr oN))

/-- (gen 83) **`reply_pop`'s last two steps** (both arms): `r`'s `PREV` null, `reply_unlink`. -/
theorem ipc.reply_pop.tail (a1 : A) (r t : U64) (hr : r ∈ Rp) (ht : t ∈ T) :
    (do
      let s5 ← obj.Reply.set_prev st r s 0#u64
      let s6 ← ipc.reply_unlink st s5 r t
      ok (s6, a1)) ⦃ res => LvF st T Cs Rp Scs Nt ((LvX.rp r 8).u ((LvX.rp r 0).u (LvX.tc t 3328))) s res.1 ∧
        L.mem res.1 (rTcbA r) = 0#u64 ∧ L.mem res.1 (stA t) = sched.TS_INACTIVE ∧ L.mem res.1 (rPrevA r) = 0#u64 ⦄ := by
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  refine WP.spec_bind (obj.Reply.set_prev.val _ r 0#u64) fun s5 e5 => ?_
  rw [zero_or_masked] at e5
  subst e5
  have g5 : LvF st T Cs Rp Scs Nt (LvX.rp r 8) s _ :=
    LvF.wrR C (v := 0#u64) hr (o0 := layout.reply.PREV) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])
      (j := 8) (by simp [layout.reply.PREV])
  have v5 : L.mem (L.wr s (rPrevA r) 0#u64) (rPrevA r) = 0#u64 := L.mem_wr_same (C.al_r hr oP)
  refine WP.spec_bind (ipc.reply_unlink.lvv (C.wr (rPrevA r) 0#u64) r t hr ht) fun s6 ⟨g6, t6, e6⟩ => ?_
  exact (WP.spec_ok _).2 ⟨g5.trans g6, t6, e6, (g6.r r hr _ oP (by lvx_nm)).trans v5⟩

/-- **`reply_pop r t` when `t` keeps an SC** (no `donate`), exactly (`RemX` / `RemV`). -/
theorem ipc.reply_pop.lv (a : A) (r t n p w : U64) (hr : r ∈ Rp) (ht : t ∈ T)
    (hw : L.mem s (rNextA r) = w) (hn : w &&& ~~~1#u64 = n) (hp : L.mem s (rPrevA r) &&& ~~~1#u64 = p)
    (hb : headBit w = true) (hn0 : n ≠ 0#u64) (hcS : n ∈ Scs) (hpR : p ≠ 0#u64 → p ∈ Rp)
    (hsc : L.mem s (scA t) ≠ 0#u64) :
    ipc.reply_pop st ar s a r t ⦃ res => LvF st T Cs Rp Scs Nt (RemX r t n p (headBit w)) s res.1 ∧
      RemV st r t n p w res.1 ⦄ := by
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  unfold ipc.reply_pop
  step with obj.Reply.next.spec as ⟨nx, enx⟩
  step with obj.Reply.prev.spec as ⟨pv, epv⟩
  refine WP.spec_bind (obj.Reply.next_raw.val s r) fun raw eraw => ?_
  rw [hw, hn] at enx; rw [hp] at epv; rw [hw] at eraw
  subst nx pv raw
  refine ipc.reply_pop.pre C r t n p w hr hb hcS hpR _ fun s3 G3 _ v2 w2 v3 => ?_
  have C3 := C.of_lv G3
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  have hi : i ≠ 0#u64 := by
    rw [ei, scA_eq, G3.t t ht 3464#u64 (by unfold LvO; simp) (fun h => absurd h.2 (by simp)), ← scA_eq]
    exact hsc
  refine WP.spec_bind (Pₘ := fun res : S × A => res = (s3, a)) ?_ ?_
  · split
    · rename_i h; exact absurd h hi
    · exact (WP.spec_ok _).2 rfl
  rintro ⟨s4, a4⟩ e4
  try simp only [WP.uncurry'_pair]
  try dsimp only at e4 ⊢
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
  refine WP.spec_mono (ipc.reply_pop.tail C3 _ r t hr ht) fun res ⟨g6, t6, e6, p6⟩ => ⟨(G3.trans g6).mono
    (LvX.ule (LvX.le_rfl _) (LvX.ule (LvX.rp_le (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)) RemX.tail)), t6, e6,
    (g6.r r hr _ oN (by lvx_nm)).trans v3, p6, fun _ _ => ⟨(g6.c n hcS _ oR (by lvx_nm)).trans v2,
      fun hp0 hpr => (g6.r p (hpR hp0) _ oN (by lvx_nm)).trans (w2 hp0 hpr)⟩, fun hm => ?_⟩
  exfalso
  rcases hm with h | h
  · rw [hb] at h; exact absurd h (by decide)
  · exact hn0 h

/-- (gen 84) **The neighbour-clearing tail shared by `reply_remove` (off the head) and `reply_remove_tcb`** (CPS):
`p`'s `NEXT` null, `r`'s `PREV` / `NEXT` null; every other `PREV` word and every SC `REPLY` word kept from `s1`. -/
theorem ipc.reply_remove.mid {B : Type _} (r t n p : U64) (hd : Bool) (hr : r ∈ Rp) (hpR : p ≠ 0#u64 → p ∈ Rp)
    (s1 : S) (g1 : LvF st T Cs Rp Scs Nt (RemX r t n p hd) s s1) (k : S → Result B) {P : B → Prop}
    (hk : ∀ s4 : S, LvF st T Cs Rp Scs Nt (RemX r t n p hd) s s4 → L.mem s4 (rPrevA r) = 0#u64 →
      L.mem s4 (rNextA r) = 0#u64 → (p ≠ 0#u64 → L.mem s4 (rNextA p) = 0#u64) →
      (∀ x ∈ Rp, x ≠ r → L.mem s4 (rPrevA x) = L.mem s1 (rPrevA x)) →
      (∀ c ∈ Scs, L.mem s4 (scReplyA c) = L.mem s1 (scReplyA c)) → k s4 ⦃ P ⦄) :
    (do
      let s2 ← if p != 0#u64 then obj.Reply.set_next st p s1 0#u64 false else ok s1
      let s3 ← obj.Reply.set_prev st r s2 0#u64
      let s4 ← obj.Reply.set_next st r s3 0#u64 false
      k s4) ⦃ P ⦄ := by
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have C1 := C.of_lv g1
  refine WP.spec_bind (Pₘ := fun s2 => LvF st T Cs Rp Scs Nt (RemX r t n p hd) s s2 ∧
      (p ≠ 0#u64 → L.mem s2 (rNextA p) = 0#u64) ∧ (∀ x ∈ Rp, L.mem s2 (rPrevA x) = L.mem s1 (rPrevA x)) ∧
      (∀ c ∈ Scs, L.mem s2 (scReplyA c) = L.mem s1 (scReplyA c))) ?_ ?_
  · split
    · rename_i hp0
      have hp0' : p ≠ 0#u64 := by simpa using hp0
      refine WP.spec_mono (obj.Reply.set_next.val0 s1 p 0#u64) fun s2 e2 => ?_
      rw [zero_link] at e2
      subst e2
      have g2 : LvF st T Cs Rp Scs Nt (LvX.rp p 16) s1 _ :=
        LvF.wrR C1 (v := 0#u64) (hpR hp0') (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT])
          (by simp [layout.reply.NEXT]) (j := 16) (by simp [layout.reply.NEXT])
      exact ⟨(g1.trans g2).mono (LvX.ule (LvX.le_rfl _) (LvX.rp_le (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        fun _ => L.mem_wr_same (C1.al_r (hpR hp0') oN), fun x hx => g2.r x hx _ oP (by lvx_nm),
        fun c hc => g2.c c hc _ oR (by lvx_nm)⟩
    · rename_i hp0
      have hp0' : p = 0#u64 := UScalar.eq_of_val_eq (by simpa using hp0)
      exact (WP.spec_ok _).2 ⟨g1, fun h => absurd hp0' h, fun _ _ => rfl, fun _ _ => rfl⟩
  intro s2 ⟨g2, x2, kp2, kc2⟩
  have C2 := C.of_lv g2
  refine WP.spec_bind (obj.Reply.set_prev.val s2 r 0#u64) fun s3 e3 => ?_
  rw [zero_or_masked] at e3
  subst e3
  have g3 : LvF st T Cs Rp Scs Nt (LvX.rp r 8) s2 _ :=
    LvF.wrR C2 (v := 0#u64) hr (o0 := layout.reply.PREV) (by simp [layout.reply.PREV])
      (by simp [layout.reply.PREV]) (j := 8) (by simp [layout.reply.PREV])
  have v3 : L.mem (L.wr s2 (rPrevA r) 0#u64) (rPrevA r) = 0#u64 := L.mem_wr_same (C2.al_r hr oP)
  have C3 := C2.wr (rPrevA r) 0#u64
  refine WP.spec_bind (obj.Reply.set_next.val0 _ r 0#u64) fun s4 e4 => ?_
  rw [zero_link] at e4
  subst e4
  have g4 : LvF st T Cs Rp Scs Nt (LvX.rp r 16) (L.wr s2 (rPrevA r) 0#u64) _ :=
    LvF.wrR C3 (v := 0#u64) hr (o0 := layout.reply.NEXT) (by simp [layout.reply.NEXT])
      (by simp [layout.reply.NEXT]) (j := 16) (by simp [layout.reply.NEXT])
  have v4 : L.mem (L.wr (L.wr s2 (rPrevA r) 0#u64) (rNextA r) 0#u64) (rNextA r) = 0#u64 :=
    L.mem_wr_same (C3.al_r hr oN)
  refine hk _ (((g2.trans g3).trans g4).mono (LvX.ule (LvX.ule (LvX.le_rfl _)
      (LvX.rp_le (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))) (LvX.rp_le (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))))
    ((g4.r r hr _ oP (by lvx_nm)).trans v3) v4 (fun hp0 => ?_) (fun x hx hxr => ?_) (fun c hc => ?_)
  · by_cases e : p = r
    · rw [e]; exact v4
    · exact (g4.r p (hpR hp0) _ oN (by lvx_nm)).trans ((g3.r p (hpR hp0) _ oN (by lvx_nm)).trans (x2 hp0))
  · exact (g4.r x hx _ oP (by lvx_nm)).trans ((g3.r x hx _ oP (by lvx_nm)).trans (kp2 x hx))
  · exact (g4.c c hc _ oR (by lvx_nm)).trans ((g3.c c hc _ oR (by lvx_nm)).trans (kc2 c hc))

/-- **`reply_remove r t`, exactly** (`RemX` / `RemV`), when a popped stack head's caller keeps an SC. -/
theorem ipc.reply_remove.lv (a : A) (r t : U64) (hr : r ∈ Rp) (ht : t ∈ T) (hRI : ReplyInv0 st T Rp Scs s)
    (hnd : headBit (L.mem s (rNextA r)) = true → L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 →
      L.mem s (scA t) ≠ 0#u64) :
    ipc.reply_remove st ar s a r t ⦃ res => LvF st T Cs Rp Scs Nt (RemX r t (L.mem s (rNextA r) &&& ~~~1#u64)
        (L.mem s (rPrevA r) &&& ~~~1#u64) (headBit (L.mem s (rNextA r)))) s res.1 ∧
      RemV st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) res.1 ⦄ := by
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  have hpR : L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → L.mem s (rPrevA r) &&& ~~~1#u64 ∈ Rp := hRI.prev r hr
  -- off the head: the neighbours' links to `r`, then `r`'s words
  have M : (headBit (L.mem s (rNextA r)) = false ∨ L.mem s (rNextA r) &&& ~~~1#u64 = 0#u64) →
      ∀ s1 : S, LvF st T Cs Rp Scs Nt (RemX r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64)
        (headBit (L.mem s (rNextA r)))) s s1 →
      (L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 → L.mem s1 (rPrevA (L.mem s (rNextA r) &&& ~~~1#u64)) = 0#u64) →
      (do
        let s2 ← if (L.mem s (rPrevA r) &&& ~~~1#u64) != 0#u64
          then obj.Reply.set_next st (L.mem s (rPrevA r) &&& ~~~1#u64) s1 0#u64 false else ok s1
        let s3 ← obj.Reply.set_prev st r s2 0#u64
        let s4 ← obj.Reply.set_next st r s3 0#u64 false
        let s5 ← ipc.reply_unlink st s4 r t
        ok (s5, a)) ⦃ res => LvF st T Cs Rp Scs Nt (RemX r t (L.mem s (rNextA r) &&& ~~~1#u64)
          (L.mem s (rPrevA r) &&& ~~~1#u64) (headBit (L.mem s (rNextA r)))) s res.1 ∧
        RemV st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r))
          res.1 ⦄ := by
    intro hm s1 g1 v1
    generalize hw : L.mem s (rNextA r) = w at hm g1 v1 ⊢
    generalize hn : w &&& ~~~1#u64 = n at hm g1 v1 ⊢
    generalize hp : L.mem s (rPrevA r) &&& ~~~1#u64 = p at hpR g1 ⊢
    have hnR : n ≠ 0#u64 → n ∈ Rp ∧ headBit w = false := fun hn0 => by
      have hb : headBit w = false := hm.resolve_right hn0
      refine ⟨?_, hb⟩
      rw [← hn, ← hw]; exact (hRI.next r hr (by rw [hw, hn]; exact hn0)).2 (by rw [hw]; exact hb)
    refine ipc.reply_remove.mid C r t n p _ hr hpR s1 g1 _ fun s4 g4 p4 n4 x4 kP _ => ?_
    refine WP.spec_bind (ipc.reply_unlink.lvv (C.of_lv g4) r t hr ht) fun s5 ⟨g5, t5, e5⟩ => ?_
    refine (WP.spec_ok _).2 ⟨(g4.trans g5).mono (LvX.ule (LvX.le_rfl _) RemX.tail), t5, e5,
      (g5.r r hr _ oN (by lvx_nm)).trans n4, (g5.r r hr _ oP (by lvx_nm)).trans p4,
      fun hb hn0 => absurd (hm.resolve_right hn0) (by rw [hb]; decide),
      fun _ => ⟨fun hp0 => (g5.r p (hpR hp0) _ oN (by lvx_nm)).trans (x4 hp0), fun hn0 => ?_⟩⟩
    have hnr := (hnR hn0).1
    by_cases e : n = r
    · rw [e]; exact (g5.r r hr _ oP (by lvx_nm)).trans p4
    · exact (g5.r n hnr _ oP (by lvx_nm)).trans ((kP n hnr e).trans (v1 hn0))
  unfold ipc.reply_remove
  step with obj.Reply.next.spec as ⟨nx, enx⟩
  step with obj.Reply.prev.spec as ⟨pv, epv⟩
  subst nx pv
  split
  · rename_i hn0
    have hn0' : L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 := by simpa using hn0
    step with obj.Reply.next_is_head.spec as ⟨b, eb⟩
    split
    · rename_i hb
      have hb' : headBit (L.mem s (rNextA r)) = true := by rw [← eb]; exact hb
      exact ipc.reply_pop.lv C a r t _ _ _ hr ht rfl rfl rfl hb' hn0' ((hRI.next r hr hn0').1 hb') hpR
        (hnd hb' hn0')
    · rename_i hb
      have hb' : headBit (L.mem s (rNextA r)) = false := by rw [← eb]; simpa using hb
      have hnr := (hRI.next r hr hn0').2 hb'
      refine WP.spec_bind (obj.Reply.set_prev.val s _ 0#u64) fun s1 e1 => ?_
      rw [zero_or_masked] at e1
      subst e1
      have g1 : LvF st T Cs Rp Scs Nt (LvX.rp (L.mem s (rNextA r) &&& ~~~1#u64) 8) s _ :=
        LvF.wrR C (v := 0#u64) hnr (o0 := layout.reply.PREV) (by simp [layout.reply.PREV])
          (by simp [layout.reply.PREV]) (j := 8) (by simp [layout.reply.PREV])
      exact M (Or.inl hb') _ (g1.mono (LvX.rp_le (Or.inr (Or.inr ⟨hb', rfl, rfl⟩))))
        fun _ => L.mem_wr_same (C.al_r hnr oP)
  · rename_i hn0
    have hn0' : L.mem s (rNextA r) &&& ~~~1#u64 = 0#u64 := UScalar.eq_of_val_eq (by simpa using hn0)
    try simp only [Aeneas.Std.bind_ok]
    exact M (Or.inr hn0') s ((LvF.refl _ _).mono (LvF.none_le _)) fun h => absurd hn0' h

/-- (gen 84) **`reply_remove_tcb t`, exactly** (`ipc.rs` `reply_remove_tcb`, `cancel_ipc`'s blocked-on-reply arm):
the written set `RemX` of `t`'s reply `r` and the values `RemT` (at a stack head the SC's `REPLY` and `p`'s `NEXT`
null). -/
theorem ipc.reply_remove_tcb.lv (r t : U64) (hrt : L.mem s (replyA t) = r) (hr : r ∈ Rp) (ht : t ∈ T)
    (hnX : L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 →
      (headBit (L.mem s (rNextA r)) = true → L.mem s (rNextA r) &&& ~~~1#u64 ∈ Scs) ∧
      (headBit (L.mem s (rNextA r)) = false → L.mem s (rNextA r) &&& ~~~1#u64 ∈ Rp))
    (hpR : L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → L.mem s (rPrevA r) &&& ~~~1#u64 ∈ Rp) :
    ipc.reply_remove_tcb st s t ⦃ s' => LvF st T Cs Rp Scs Nt (RemX r t (L.mem s (rNextA r) &&& ~~~1#u64)
        (L.mem s (rPrevA r) &&& ~~~1#u64) (headBit (L.mem s (rNextA r)))) s s' ∧
      RemT st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) s' ⦄ := by
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  have oP : LvRO layout.reply.PREV.val := by unfold LvRO; simp [layout.reply.PREV]
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  unfold ipc.reply_remove_tcb
  step with obj.Tcb.reply_obj.spec as ⟨i, ei⟩
  subst ei
  rw [hrt]
  step with obj.Reply.next.spec as ⟨nx, enx⟩
  step with obj.Reply.prev.spec as ⟨pv, epv⟩
  subst nx pv
  generalize hw : L.mem s (rNextA r) = w at hnX ⊢
  generalize hn : w &&& ~~~1#u64 = n at hnX ⊢
  generalize hp : L.mem s (rPrevA r) &&& ~~~1#u64 = p at hpR ⊢
  refine WP.spec_bind (Pₘ := fun s1 => LvF st T Cs Rp Scs Nt (RemX r t n p (headBit w)) s s1 ∧
      (n ≠ 0#u64 → headBit w = false → L.mem s1 (rPrevA n) = 0#u64) ∧
      (headBit w = true → n ≠ 0#u64 → L.mem s1 (scReplyA n) = 0#u64)) ?_ ?_
  · split
    · rename_i hn0
      have hn0' : n ≠ 0#u64 := by simpa using hn0
      step with obj.Reply.next_is_head.spec as ⟨b, eb⟩
      rw [hw] at eb
      subst eb
      split
      · rename_i hb
        have hcS := (hnX hn0').1 hb
        refine WP.spec_mono (obj.Sc.set_reply.spec s n 0#u64) fun s1 e1 => ?_
        subst e1
        have g1 : LvF st T Cs Rp Scs Nt (LvX.sc n 32) s (L.wr s (scReplyA n) 0#u64) :=
          LvF.wrC C (v := 0#u64) hcS (o0 := layout.sc.REPLY) (by simp [layout.sc.REPLY])
            (by simp [layout.sc.REPLY]) (j := 32) (by simp [layout.sc.REPLY])
        exact ⟨g1.mono (LvX.sc_le ⟨hb, rfl, rfl⟩), fun _ hb' => absurd (hb.symm.trans hb') (by decide),
          fun _ _ => L.mem_wr_same (C.al_c hcS oR)⟩
      · rename_i hb
        have hb' : headBit w = false := by simpa using hb
        have hnr := (hnX hn0').2 hb'
        refine WP.spec_mono (obj.Reply.set_prev.val s n 0#u64) fun s1 e1 => ?_
        rw [zero_or_masked] at e1
        subst e1
        have g1 : LvF st T Cs Rp Scs Nt (LvX.rp n 8) s _ :=
          LvF.wrR C (v := 0#u64) hnr (o0 := layout.reply.PREV) (by simp [layout.reply.PREV])
            (by simp [layout.reply.PREV]) (j := 8) (by simp [layout.reply.PREV])
        exact ⟨g1.mono (LvX.rp_le (Or.inr (Or.inr ⟨hb', rfl, rfl⟩))), fun _ _ => L.mem_wr_same (C.al_r hnr oP),
          fun hb'' => absurd (hb''.symm.trans hb') (by decide)⟩
    · rename_i hn0
      have hn0' : n = 0#u64 := UScalar.eq_of_val_eq (by simpa using hn0)
      exact (WP.spec_ok _).2 ⟨(LvF.refl _ _).mono (LvF.none_le _), fun h => absurd hn0' h,
        fun _ h => absurd hn0' h⟩
  intro s1 ⟨g1, v1, c1⟩
  refine ipc.reply_remove.mid C r t n p _ hr hpR s1 g1 _ fun s4 g4 p4 n4 x4 kP kS => ?_
  refine WP.spec_mono (ipc.reply_unlink.lvv (C.of_lv g4) r t hr ht) fun s5 ⟨g5, t5, e5⟩ => ?_
  have xp : p ≠ 0#u64 → L.mem s5 (rNextA p) = 0#u64 := fun hp0 =>
    (g5.r p (hpR hp0) _ oN (by lvx_nm)).trans (x4 hp0)
  refine ⟨(g4.trans g5).mono (LvX.ule (LvX.le_rfl _) RemX.tail), t5, e5,
    (g5.r r hr _ oN (by lvx_nm)).trans n4, (g5.r r hr _ oP (by lvx_nm)).trans p4,
    fun hb hn0 => ⟨?_, xp⟩, fun hm => ⟨xp, fun hn0 => ?_⟩⟩
  · have hcS := (hnX hn0).1 hb
    exact (g5.c n hcS _ oR (by lvx_nm)).trans ((kS n hcS).trans (c1 hb hn0))
  · have hb : headBit w = false := by
      exact hm.resolve_right hn0
    have hnr := (hnX hn0).2 hb
    by_cases e : n = r
    · rw [e]; exact (g5.r r hr _ oP (by lvx_nm)).trans p4
    · exact (g5.r n hnr _ oP (by lvx_nm)).trans ((kP n hnr e).trans (v1 hn0 hb))

/-- **`cancel_ipc t` of a thread waiting to receive**, exactly: MdbLiveE's round set `RndX` (`t`'s `STATE`, its
reply's `TCB`), the reply's `TCB` null. -/
theorem ipc.cancel_ipc.lvR (a : A) (t : U64) {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (ht : t ∈ T) (hrv : L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV)
    (hrp : L.mem s (replyA t) ≠ 0#u64 → L.mem s (replyA t) ∈ Rp) :
    ipc.cancel_ipc st ar s a t ⦃ res => LvF st T Cs Rp Scs Nt (RndX st s t) s res.1 ∧
      (L.mem s (replyA t) ≠ 0#u64 → L.mem res.1 (rTcbA (L.mem s (replyA t))) = 0#u64) ⦄ := by
  have oT : LvRO layout.reply.TCB.val := by unfold LvRO; simp [layout.reply.TCB]
  have ne : sched.TS_BLOCKED_ON_RECV ≠ sched.TS_BLOCKED_ON_SEND := by
    obtain ⟨-, -, hr3, hs4, -⟩ := ts_vals; rw [hr3, hs4]; decide
  have F0 : faults.clear_fault st s t ⦃ s1 => LvF st T Cs Rp Scs Nt LvX.none s s1 ⦄ := by
    unfold faults.clear_fault
    refine WP.spec_mono (obj.Tcb.set_fault_type.spec s t _) fun s1 e1 => ?_
    subst e1
    exact (LvF.wrT C ht (K0 := 3376#u64) (by simp) (by simp) (j := 3376) (by simp)).junk
      (fun _ _ h => by rw [h.2]; unfold LvO; decide) (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)
      (fun _ _ h => False.elim h)
  unfold ipc.cancel_ipc
  refine WP.spec_bind (WP.spec_and (faults.clear_fault.inv s t Q R h ht C.obj C.sub) F0) ?_
  rintro s1 ⟨⟨h1, f1, -, -, -⟩, g1⟩
  have C1 := C.of_lv g1
  have st1 : L.mem s1 (stA t) = sched.TS_BLOCKED_ON_RECV := by
    rw [stA_eq, g1.t t ht 3328#u64 (by unfold LvO; simp) False.elim, ← stA_eq]; exact hrv
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  have hv : v = sched.TS_BLOCKED_ON_RECV := ev.trans st1
  split
  · rename_i hs; exact absurd (hv.symm.trans hs) ne
  try simp only [if_pos hv]
  try (split; swap; · rename_i _ hs; exact absurd hv hs)
  step with obj.Tcb.block_obj.spec as ⟨ep, eep⟩
  subst eep
  refine WP.spec_bind (endpoint.ep_dequeue.inv s1 t Q R h1 ht (by simp) (by rw [st1]; exact Or.inr (Or.inl rfl)))
    fun s2 hh => ?_
  obtain ⟨-, f2, o2, n2, k2, c2, nc2⟩ := hh
  have g2 := LvF.of_dq C1 k2 c2 n2 nc2 f2 o2 (Rp := Rp) (Nt := Nt)
  have C2 := C1.of_lv g2
  try simp only [if_pos hv]
  step with obj.Tcb.reply_obj.spec as ⟨i, ei⟩
  have hi : i = L.mem s (replyA t) :=
    ei.trans ((f2 t ht 3360#u64 (by simp) (by simp) (by simp) (by simp)).trans
      (f1 t ht 3360#u64 (by simp) (by simp) fun _ => by simp))
  have fin : ∀ s3 : S, LvF st T Cs Rp Scs Nt (RndX st s t) s s3 →
      (L.mem s (replyA t) ≠ 0#u64 → L.mem s3 (rTcbA (L.mem s (replyA t))) = 0#u64) →
      (do
        let s4 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
        ok (s4, a)) ⦃ res => LvF st T Cs Rp Scs Nt (RndX st s t) s res.1 ∧
          (L.mem s (replyA t) ≠ 0#u64 → L.mem res.1 (rTcbA (L.mem s (replyA t))) = 0#u64) ⦄ := by
    intro s3 g3 z3
    refine WP.spec_bind (sched.set_thread_state.lvv (C.of_lv g3) t _ ht) fun s4 h4 => ?_
    have g4 := h4.1
    exact (WP.spec_ok _).2 ⟨(g3.trans g4).mono (RndX.u_tc s t), fun h0 =>
      (g4.r _ (hrp h0) _ oT False.elim).trans (z3 h0)⟩
  split
  · rename_i hi0
    have hi0' : i ≠ 0#u64 := by simpa using hi0
    have hiR : i ∈ Rp := by rw [hi]; exact hrp (by rw [← hi]; exact hi0')
    refine WP.spec_bind (ipc.reply_unlink.lvv C2 i t hiR ht) fun s3 h3 => ?_
    obtain ⟨g3, t3, -⟩ := h3
    exact fin s3 ((LvF.trans0 g1 g2 |>.trans g3).mono (LvX.none_u (RndX.le_rp hrv hi)))
      fun _ => by rw [← hi]; exact t3
  · rename_i hi0
    have hi0' : i = 0#u64 := UScalar.eq_of_val_eq (by simpa using hi0)
    simp only [Aeneas.Std.bind_ok]
    exact fin s2 ((LvF.trans0 g1 g2).mono (LvF.none_le _)) fun h0 => absurd (hi.symm.trans hi0') h0

/-! ### (gen 83) The donating arm -/

/-- An `IpiW` step (the stall's `remote_reschedule`: one of the current node's `IPI_PENDING` words) keeps the
queues, writes no liveness word, keeps every TCB field and every `Ω` word. -/
theorem IpiW.lv {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s' : S}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (w : IpiW st s s') :
    SchedQueuesInvX st T Cs Ω H X s' Q R ∧ LvF st T Cs Rp Scs Nt LvX.none s s' ∧
      (∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa y K) = L.mem s (wa y K)) ∧
      ∀ b ∈ Ω, L.mem s' b = L.mem s b := by
  rcases w with rfl | ⟨o, v, ho, rfl⟩
  · exact ⟨h, LvF.refl _ _, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  have hN := C.nodes _ C.cur
  have ho' : o.val < 4288 := by omega
  have h8 : o.val % 8 = 0 := by omega
  have ha := nodeAt_aligned hN ho' h8
  exact ⟨inv_of_free h ((writesIn_wr ha).mono fun b hb => Or.inr ⟨_, C.cur, o, by unfold LowFree; omega, hb⟩),
    LvF.wrNd C ho' h8 (by omega) (by omega), fun y hy K hK hK8 => field_wr_node h C.cur ho' h8 hy hK hK8,
    fun b hb => L.mem_wr_ne ha (C.om b hb).1 (out_ne_node (C.om b hb) C.cur hN ho')⟩

/-- **`reschedule_required` with the queues only** (no `BoundInv`): the enqueue's footprint (`qfoot_keep`) and the
action word write no liveness word and keep the signal words; `RUN_VCPU` words kept (QueueBind's `rv0`). -/
theorem sched.reschedule_required.lvq {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hS : SgOK st Ω Sg s) :
    sched.reschedule_required st s ⦃ s' => LvF st T Cs Rp Scs Nt LvX.none s s' ∧
      (∀ b ∈ Sg, L.mem s' b = L.mem s b) ∧ ∀ y ∈ T, L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) ⦄ := by
  have F : sched.reschedule_required st s ⦃ s' => ∃ s1, Fr st T Sg s s1 ∧
      s' = L.wr s1 (L.nodeAt s1 (L.cpu s1) layout.node.SCHED_ACTION) sched.ACTION_CHOOSE_NEW ⦄ := by
    unfold sched.reschedule_required
    step with sched.action.spec as ⟨act, act_post⟩
    refine WP.spec_bind (Pₘ := fun s1 => Fr st T Sg s s1) ?_ fun s1 f1 =>
      WP.spec_mono (sched.set_action.spec s1 _) fun s2 e2 => ⟨s1, f1, e2⟩
    split
    · split
      · rename_i h1 h2
        have hT : act ∈ T := by
          rcases h.action with e | e | e <;> rw [← act_post] at e
          · rw [e, resume_val] at h1; simp at h1
          · rw [e, choose_val] at h2; simp at h2
          · exact e
        step with sched.is_schedulable.spec as ⟨b, hb⟩
        split
        · have hc := h.aff act hT
          have hp := h.prio act hT
          refine WP.spec_mono (sched.enqueue.foot s act _ h.tcbs hT hp (h.nodes _ hc) (h.nodes _ h.cur)
            ((h.ready _ hc).1.rel _ hp) (fun h0 => h.notQ hT h0 hc hp)) fun s1 hh => ?_
          refine (qfoot_keep h hS (fun w hw => ?_) hc hT p128 hh.1).1
          rcases List.mem_cons.1 hw with rfl | hw
          · exact hT
          · exact h.memT hc hp hw
        · exact (WP.spec_ok _).2 (Fr.refl _ _)
      · exact (WP.spec_ok _).2 (Fr.refl _ _)
    · exact (WP.spec_ok _).2 (Fr.refl _ _)
  refine WP.spec_mono (WP.spec_and F (sched.reschedule_required.rv0 s h)) ?_
  rintro s' ⟨⟨s1, f1, rfl⟩, rv⟩
  have C1 := C.of_ksb f1.ksb f1.cpu
  have hN1 := C1.nodes _ C1.cur
  have ha := nodeAt_aligned hN1 (by rw [act_val]; omega) (by rw [act_val])
  refine ⟨(LvF.of_fr C f1).trans0
    (LvF.wrNd C1 (by rw [act_val]; omega) (by rw [act_val]) (by rw [act_val]; omega) (by rw [act_val]; omega)),
    fun b hb => ?_, rv⟩
  rw [L.mem_wr_ne ha (C1.om _ (C1.sub b hb)).1 (out_ne_node (C1.om _ (C1.sub b hb)) C1.cur hN1 (by rw [act_val]; omega))]
  exact f1.sig b hb

/-- **`DonK` across `migrate_tcb`'s footprint** (the thread's affinity and the debug-list words). -/
theorem DonK.of_mig {s' : S} {t : U64} (ht : t ∈ T)
    (w : WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b)) : DonK st T Rp Scs s s' := by
  have hta := C.tcb t ht
  have kO : ∀ b ∈ Ω, L.mem s' b = L.mem s b := fun b hb => w.mem_eq (C.om b hb).1 (by
    rintro (e | hd)
    · exact out_ne_field (K := 3520#u64) (C.om b hb) ht hta (by simp) (congrArg UScalar.val e).symm
    · exact notDbgW_out C.tcb C.nodes (C.om b hb) hd)
  have kT : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3520 → K.val ≠ 3576 → K.val ≠ 3584 →
      L.mem s' (wa y K) = L.mem s (wa y K) := fun y hy K hK hK8 h1 h2 h3 =>
    w.mem_eq (field_aligned (C.tcb y hy) hK hK8) (by
      rintro (e | hd)
      · exact field_ne (K2 := 3520#u64) (C.tcb y hy) hta hK (by simp) (fun _ => by simpa using h1) e
      · exact notDbgW_field C.tcb C.nodes hy hK ⟨h2, h3⟩ hd)
  refine ⟨⟨w.1, w.2.1, ?_, fun y hy => kT y hy 3472#u64 (by simp) (by simp) (by simp) (by simp) (by simp),
      fun c hc => kO _ (C.scO hc (by simp [layout.sc.YIELD_FROM]) (by simp [layout.sc.YIELD_FROM]))⟩,
    fun x hx o ho => kO _ (C.rpO hx ho.lt.1 ho.lt.2),
    fun c hc => kO _ (C.scO hc (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])),
    fun y hy => by rw [stA_eq]; exact kT y hy 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  unfold LawfulStore.idleW
  rw [w.2.1, nodeAt_of_ksb w.1]
  have hN := C.nodes _ C.cur
  refine w.mem_eq (nodeAt_aligned hN (by rw [idle8]; omega) (by rw [idle8])) ?_
  rintro (e | hd)
  · exact node_ne_field (K := 3520#u64) hN (by rw [idle8]; omega) ht hta (by simp) e
  · exact notDbgW_node C.tcb C.nodes C.cur (by rw [idle8]; omega) (by rw [idle8]; omega) hd

/-- (gen 89) **`LvK` across `migrate_tcb`'s footprint** (`smp.migrate_tcb.frame`, MdbLiveR's `DbgK`): only `t`'s
affinity and the debug words of `t` and of members before change, and the heads move onto `t` or members. -/
theorem LvK.of_mig {s' : S} {t : U64} (ht : t ∈ T)
    (w : WritesIn st s s' (fun b => b = affA t ∨ DbgW st T Cs s b)) (K : DbgK st T Cs t s s') :
    LvK st T Cs Rp Scs Nt (fun q => q = t ∨ DbgIT st T Cs s q) s s' := by
  have hta := C.tcb t ht
  have kO : ∀ b ∈ Ω, L.mem s' b = L.mem s b := fun b hb => w.mem_eq (C.om b hb).1 (by
    rintro (e | hd)
    · exact out_ne_field (K := 3520#u64) (C.om b hb) ht hta (by simp) (congrArg UScalar.val e).symm
    · exact notDbgW_out C.tcb C.nodes (C.om b hb) hd)
  refine ⟨fun y hy he K' hK => ?_, fun c hc _ o hO => kO _ (C.sub _ (C.sgC c hc o hO)),
    fun n hn _ o hO => kO _ (C.sub _ (C.sgN n hn o hO)),
    fun r hr _ => kO _ (C.sub _ (C.obj.rword hr (o := layout.reply.TCB) (by simp [layout.reply.TCB])
      (by simp [layout.reply.TCB]))),
    fun c hc q hq e => by have := K.hd c hc; rw [e] at this; exact absurd this hq⟩
  have hyt : y ≠ t := fun e => he (Or.inl e)
  have hyD : ¬ DbgIT st T Cs s y := fun e => he (Or.inr e)
  have hK' := hK.lt
  by_cases h6 : K'.val = 3576
  · have e : K' = 3576#u64 := UScalar.eq_of_val_eq (by simp [h6])
    subst e; exact K.dn y hy hyt hyD
  by_cases h8 : K'.val = 3584
  · have e : K' = 3584#u64 := UScalar.eq_of_val_eq (by simp [h8])
    subst e; exact K.dp y hy hyt hyD
  exact w.mem_eq (field_aligned (C.tcb y hy) hK'.1 hK'.2) (by
    rintro (e | hd)
    · exact field_ne (K2 := 3520#u64) (C.tcb y hy) hta hK'.1 (by simp) (fun e => absurd e hyt) e
    · exact notDbgW_field C.tcb C.nodes hy hK'.1 ⟨h6, h8⟩ hd)

/-- **`DonP` after `reply_pop`'s first three writes** (`ipc.reply_pop.pre`): they are words of `Ω` off `n`'s
`CORE` word and `t`'s `RUN_VCPU` field, so the queues, `n`'s core and `t`'s `RUN_VCPU` word are kept; the frame
`RemX` keeps `n`'s `TCB` word and the debug lists. -/
theorem DonP.pre {s3 : S} {r t n p : U64} {hd : Bool} (P : DonP st T Cs Ω Sg H n t s) (hr : r ∈ Rp) (hn : n ∈ Scs)
    (hpR : p ≠ 0#u64 → p ∈ Rp) (ht : t ∈ T) (f : LvF st T Cs Rp Scs Nt (RemX r t n p hd) s s3)
    (w : WritesIn st s s3 (fun b => b = scReplyA n ∨ (p ≠ 0#u64 ∧ b = rNextA p) ∨ b = rNextA r)) :
    DonP st T Cs Ω Sg H n t s3 := by
  have hO := C.obj
  have hm : ∀ b, (b = scReplyA n ∨ (p ≠ 0#u64 ∧ b = rNextA p) ∨ b = rNextA r) → b ∈ Ω := by
    rintro b (rfl | ⟨hp0, rfl⟩ | rfl)
    · exact C.scO hn (by simp [layout.sc.REPLY]) (by simp [layout.sc.REPLY])
    · exact C.rpO (hpR hp0) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
    · exact C.rpO hr (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT])
  obtain ⟨Q, R, hq⟩ := P.q
  have hcO : scCoreA n ∈ Ω := ((objs_omega hO C.sub).2 n hn).2.1
  have hcs := sc_facts hO hn
  refine ⟨⟨Q, R, inv_of_free hq (w.mono fun b hb => Or.inl (hm b hb))⟩, P.sg.ksb' w.1, fun h0 => ?_, ?_, ?_,
    P.dbg.lv P.dz f (fun y k hk => ?_), DbgTz.lv P.dz f (fun y k hk => ?_)⟩
  · have e : L.mem s3 (scTcbA n) = L.mem s (scTcbA n) :=
      f.c n hn layout.sc.TCB (Or.inl (by simp [layout.sc.TCB])) (fun h => absurd h.2.2 (by simp [layout.sc.TCB]))
    rw [e] at h0 ⊢; exact P.fr h0
  · have e0 : L.mem s3 (scCoreA n) = L.mem s (scCoreA n) := w.mem_eq (C.om _ hcO).1 (by
      rintro (e | ⟨hp0, e⟩ | e)
      · have h1 := congrArg UScalar.val e; rw [hcs.2.2.1, hcs.2.2.2.2.2.2.1] at h1; omega
      · obtain ⟨-, -, -, rn⟩ := rp_facts hO (hpR hp0)
        exact (rword_ne_sc hO (hpR hp0) (a := rNextA p) ⟨by omega, by omega⟩ n hn).2.1
          (congrArg UScalar.val e).symm
      · obtain ⟨-, -, -, rn⟩ := rp_facts hO hr
        exact (rword_ne_sc hO hr (a := rNextA r) ⟨by omega, by omega⟩ n hn).2.1 (congrArg UScalar.val e).symm)
    rw [e0]; exact P.core
  · have e0 : L.mem s3 (runVcpuA t) = L.mem s (runVcpuA t) :=
      w.mem_eq (field_aligned (K := 3672#u64) (C.tcb t ht) (by simp) (by simp)) fun hb =>
        out_ne_field (K := 3672#u64) (C.om _ (hm _ hb)) ht (C.tcb t ht) (by simp) rfl
    rw [e0]; exact P.rv
  · have := hk.2; refine ⟨?_, ?_, ?_⟩ <;> omega
  · have := hk.2; refine ⟨?_, ?_⟩ <;> omega

/-- **`donate n t`, the words it keeps** (`schedcontext.rs:65–79`): the old bound thread `i` of `n` (if any) is
stalled (`IpiW`), dequeued and taken off the release queue (`qfoot_keep`: `Fr`), its `SC` field cleared, the
scheduler maybe told to reschedule (`reschedule_required.lvq`); then `n`'s `TCB` word, `t`'s `SC` field and
`migrate_tcb` (`smp.migrate_tcb.sym` / `.frame`). Every reply word, SC `REPLY` / `YIELD_FROM` word and `STATE` /
`YIELD_TO` field is kept (`DonK`), and `DbgS` with it. -/
theorem schedcontext.donate.donX (hA : P0.ArchTotal ar) (a : A) (n t : U64) (P : DonPX st T Cs Ω Sg H n t s)
    (hn : n ∈ Scs) (ht : t ∈ T) :
    schedcontext.donate st ar s a n t ⦃ s' _ => DonK st T Rp Scs s s' ∧ DbgS st T Cs s' ∧ DbgTz st T Cs s' ∧
      LvK st T Cs Rp Scs Nt (fun q => q = t ∨ q = n ∨ q = L.mem s (scTcbA n) ∨ DbgIT st T Cs s q) s s' ⦄ := by
  obtain ⟨X, Q, R, h⟩ := P.q
  have hsg : scCoreA n ∈ Sg := (C.obj.fixW n hn).2
  unfold schedcontext.donate
  step with obj.Sc.tcb.spec as ⟨i, ei⟩
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  -- the first half: the old bound thread `i` loses `n`
  refine WP.spec_bind (Pₘ := fun r : S × A => LvF st T Cs Rp Scs Nt (LvX.tc i 3464) s r.1 ∧
      L.mem r.1 (scCoreA n) = L.mem s (scCoreA n) ∧ L.mem r.1 (runVcpuA t) = L.mem s (runVcpuA t)) ?_ ?_
  · split
    · exact (WP.spec_ok _).2 ⟨LvF.refl _ _, rfl, rfl⟩
    rename_i hb
    have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
    have hiT : i ∈ T := by rw [ei]; exact P.fr (by rw [← ei]; exact hi0)
    refine WP.spec_bind (smp.remote_tcb_stall.ipi hA s a i) ?_
    rintro ⟨s2, a2⟩ hh
    simp only [WP.uncurry'_pair] at hh
    try simp only [WP.uncurry'_pair]
    obtain ⟨s1, w1, w2⟩ := hh
    obtain ⟨q1, g1, t1, o1⟩ := IpiW.lv C h w1
    have C1 := C.of_lv g1
    obtain ⟨q2, g2, t2, o2⟩ := IpiW.lv C1 q1 w2
    have C2 := C1.of_lv g2
    have hS2 : SgOK st Ω Sg s2 := P.sg.ksb' (g2.ksb.trans g1.ksb)
    have hc2 := q2.aff i hiT
    have hp2 := q2.prio i hiT
    refine WP.spec_bind (WP.spec_and (sched.dequeue.inv s2 i Q R q2 hiT)
      (sched.dequeue.foot s2 i _ q2.tcbs hiT hp2 (q2.nodes _ hc2) (q2.nodes _ q2.cur)
        ((q2.ready _ hc2).1.rel _ hp2) (q2.queued i hiT).1)) fun s3 hh3 => ?_
    obtain ⟨q3, hw3, -⟩ := hh3
    have hW2 : ∀ w ∈ Q (L.mem s2 (affA i)) (L.mem s2 (prioA i)), w ∈ T := fun w hw => q2.memT hc2 hp2 hw
    obtain ⟨f3, -⟩ := qfoot_keep q2 hS2 hW2 hc2 hiT p128 hw3
    have r3 := field_qfoot q2.tcbs hW2 (q2.nodes _ hc2) (q2.nodes _ q2.cur) hiT hw3 ht (K := 3672#u64) (by simp)
      (by simp) (by simp) (fun _ => by simp)
    have g3 := LvF.of_fr C2 f3
    have C3 := C2.of_lv g3
    have hc3 := q3.aff i hiT
    refine WP.spec_bind (WP.spec_and (sched.release_remove.inv s3 i _ R q3 hiT)
      (sched.release_remove.foot s3 i _ q3.tcbs hiT (q3.nodes _ hc3) (q3.nodes _ q3.cur) (q3.release _ hc3)
        (q3.released i hiT).1)) fun s4 hh4 => ?_
    obtain ⟨q4, hw4, -⟩ := hh4
    have hW3 : ∀ w ∈ R (L.mem s3 (affA i)), w ∈ T := fun w hw => q3.memTR hc3 hw
    obtain ⟨f4, -⟩ := qfoot_keep q3 (hS2.fr f3) hW3 hc3 hiT prel hw4
    have r4 := field_qfoot q3.tcbs hW3 (q3.nodes _ hc3) (q3.nodes _ q3.cur) hiT hw4 ht (K := 3672#u64) (by simp)
      (by simp) (by simp) (fun _ => by simp)
    have g4 := LvF.of_fr C3 f4
    have C4 := C3.of_lv g4
    refine WP.spec_bind (obj.Tcb.set_sc.wr s4 i 0#u64) fun s5 e5 => ?_
    subst e5
    have g5 := LvF.wrT C4 (v := 0#u64) hiT (K0 := 3464#u64) (by simp) (by simp) (j := 3464) (by simp)
    have q5 := inv_wr_field (K := 3464#u64) (v := 0#u64) q4 hiT (by simp) (by simp) (by simp)
    have hia := scA_aligned (C4.tcb i hiT)
    have r5 : L.mem (L.wr s4 (scA i) 0#u64) (runVcpuA t) = L.mem s4 (runVcpuA t) :=
      rd_ne hia (field_aligned (K := 3672#u64) (C4.tcb t ht) (by simp) (by simp))
        (field_ne (K1 := 3464#u64) (K2 := 3672#u64) (C4.tcb i hiT) (C4.tcb t ht) (by simp) (by simp)
          (fun _ => by simp))
    have hcO := C4.sub _ hsg
    have c5 : L.mem (L.wr s4 (scA i) 0#u64) (scCoreA n) = L.mem s4 (scCoreA n) :=
      L.mem_wr_ne hia (C4.om _ hcO).1 (out_ne_field (K := 3464#u64) (C4.om _ hcO) hiT (C4.tcb i hiT) (by simp))
    have C5 := C4.wr (scA i) 0#u64
    have hS5 : SgOK st Ω Sg (L.wr s4 (scA i) 0#u64) := ((hS2.fr f3).fr f4).ksb' (L.ksb_wr _ _ _)
    have G5 : LvF st T Cs Rp Scs Nt (LvX.tc i 3464) s (L.wr s4 (scA i) 0#u64) :=
      ((((g1.trans0 g2).trans0 g3).trans0 g4).trans g5).mono (LvX.none_u (LvX.le_rfl _))
    have K5 : L.mem (L.wr s4 (scA i) 0#u64) (scCoreA n) = L.mem s (scCoreA n) :=
      c5.trans ((f4.sig _ hsg).trans ((f3.sig _ hsg).trans ((o2 _ (C.sub _ hsg)).trans (o1 _ (C.sub _ hsg)))))
    have V5 : L.mem (L.wr s4 (scA i) 0#u64) (runVcpuA t) = L.mem s (runVcpuA t) :=
      r5.trans (r4.trans (r3.trans ((t2 t ht _ (by simp) (by simp)).trans (t1 t ht _ (by simp) (by simp)))))
    have fin : ∀ s6 : S, LvF st T Cs Rp Scs Nt LvX.none (L.wr s4 (scA i) 0#u64) s6 →
        (∀ b ∈ Sg, L.mem s6 b = L.mem (L.wr s4 (scA i) 0#u64) b) →
        (∀ y ∈ T, L.mem s6 (runVcpuA y) = L.mem (L.wr s4 (scA i) 0#u64) (runVcpuA y)) →
        LvF st T Cs Rp Scs Nt (LvX.tc i 3464) s s6 ∧ L.mem s6 (scCoreA n) = L.mem s (scCoreA n) ∧
          L.mem s6 (runVcpuA t) = L.mem s (runVcpuA t) := fun s6 g6 o6 r6 =>
      ⟨(G5.trans g6).mono (LvX.ule (LvX.le_rfl _) (LvF.none_le _)), (o6 _ hsg).trans K5, (r6 t ht).trans V5⟩
    have RR := sched.reschedule_required.lvq C5 q5 hS5
    step with sched.cur_thread.spec as ⟨u1, eu1⟩
    step with tcb_eq.blk as ⟨b1, eb1⟩
    split
    · exact WP.spec_bind RR fun s6 ⟨g6, o6, r6⟩ => (WP.spec_ok _).2 (fin s6 g6 o6 r6)
    · step with sched.action.spec as ⟨i1, ei1⟩
      split
      · exact WP.spec_bind RR fun s6 ⟨g6, o6, r6⟩ => (WP.spec_ok _).2 (fin s6 g6 o6 r6)
      · try simp only [Aeneas.Std.bind_ok]
        exact (WP.spec_ok _).2 (fin _ (LvF.refl _ _) (fun _ _ => rfl) fun _ _ => rfl)
  -- the second half: `n` names `t`, `t` names `n`, `migrate_tcb`
  rintro ⟨s6, a6⟩ ⟨g6, c6, r6⟩
  try simp only [WP.uncurry'_pair]
  try dsimp only at g6 c6 r6
  have C6 := C.of_lv g6
  step with obj.Sc.set_tcb.wr as ⟨s7, e7⟩
  step with obj.Tcb.set_sc.wr as ⟨s8, e8⟩
  subst e7 e8
  have g7 := LvF.wrC C6 (v := t) hn (o0 := layout.sc.TCB) (by simp [layout.sc.TCB]) (by simp [layout.sc.TCB])
    (j := 24) (by simp [layout.sc.TCB])
  have C7 := C6.wr (scTcbA n) t
  have g8 := LvF.wrT C7 (v := n) ht (K0 := 3464#u64) (by simp) (by simp) (j := 3464) (by simp)
  step with obj.Sc.cpu.spec as ⟨cpu, ecpu⟩
  have G8 : LvF st T Cs Rp Scs Nt (((LvX.tc i 3464).u (LvX.sc n 24)).u (LvX.tc t 3464)) s
      (L.wr (L.wr s6 (scTcbA n) t) (scA t) n) := (g6.trans g7).trans g8
  have C8 := C.of_lv G8
  have e8t : ∀ y k, (((LvX.tc i 3464).u (LvX.sc n 24)).u (LvX.tc t 3464)).t y k → k = 3464 := fun y k hk => by
    rcases hk with (⟨-, e⟩ | h) | ⟨-, e⟩ <;> first | exact e | exact (h : False).elim
  have e8c : ∀ c k, (((LvX.tc i 3464).u (LvX.sc n 24)).u (LvX.tc t 3464)).c c k → k = 24 := fun c k hk => by
    rcases hk with (h | ⟨-, e⟩) | h <;> first | exact e | exact (h : False).elim
  have e8r : ∀ r k, ¬ (((LvX.tc i 3464).u (LvX.sc n 24)).u (LvX.tc t 3464)).r r k := fun r k hk => by
    rcases hk with (h | h) | h <;> exact (h : False).elim
  -- `n`'s core word and `t`'s `RUN_VCPU` word through the two writes
  have hcO : scCoreA n ∈ Ω := C.sub _ hsg
  have hTO : scTcbA n ∈ Ω := ((objs_omega C.obj C.sub).2 n hn).1
  have hal7 : Aligned (scTcbA n) := (C.om _ hTO).1
  have hne7 : (scTcbA n).val ≠ (scCoreA n).val := by
    obtain ⟨-, e1, e2, -⟩ := sc_facts C.obj hn; rw [e1, e2]; omega
  have hal8 := scA_aligned (C.tcb t ht)
  have core8 : L.mem (L.wr (L.wr s6 (scTcbA n) t) (scA t) n) (scCoreA n) = L.mem s6 (scCoreA n) := by
    have e1 : L.mem (L.wr (L.wr s6 (scTcbA n) t) (scA t) n) (scCoreA n) = L.mem (L.wr s6 (scTcbA n) t) (scCoreA n) :=
      L.mem_wr_ne hal8 (C.om _ hcO).1 (out_ne_field (K := 3464#u64) (C7.om _ hcO) ht (C.tcb t ht) (by simp))
    have e2 : L.mem (L.wr s6 (scTcbA n) t) (scCoreA n) = L.mem s6 (scCoreA n) := L.mem_wr_ne hal7 (C.om _ hcO).1 hne7
    exact e1.trans e2
  have rv8 : L.mem (L.wr (L.wr s6 (scTcbA n) t) (scA t) n) (runVcpuA t) = L.mem s6 (runVcpuA t) := by
    have e1 : L.mem (L.wr (L.wr s6 (scTcbA n) t) (scA t) n) (runVcpuA t) =
        L.mem (L.wr s6 (scTcbA n) t) (runVcpuA t) :=
      rd_ne hal8 (field_aligned (K := 3672#u64) (C.tcb t ht) (by simp) (by simp))
        (field_ne (K1 := 3464#u64) (K2 := 3672#u64) (C.tcb t ht) (C.tcb t ht) (by simp) (by simp) (fun _ => by simp))
    have e2 : L.mem (L.wr s6 (scTcbA n) t) (runVcpuA t) = L.mem s6 (runVcpuA t) :=
      L.mem_wr_ne hal7 (field_aligned (K := 3672#u64) (C.tcb t ht) (by simp) (by simp))
        (fun e => out_ne_field (K := 3672#u64) (C6.om _ hTO) ht (C.tcb t ht) (by simp) e.symm)
    exact e1.trans e2
  have hcpu : cpu ∈ Cs := by rw [ecpu, core8, c6]; exact P.core
  have haf : L.mem (L.wr (L.wr s6 (scTcbA n) t) (scA t) n) (affA t) ∈ Cs := by
    rw [affA_eq, G8.t t ht 3520#u64 (by unfold LvO; simp) (fun hk => absurd (e8t _ _ hk) (by simp)), ← affA_eq]
    exact h.aff t ht
  have hrv8 := rv8.trans (r6.trans P.rv)
  have D8 := P.dbg.lv P.dz G8 fun y k hk => by rw [e8t y k hk]; decide
  have z8 := DbgTz.lv P.dz G8 fun y k hk => by rw [e8t y k hk]; decide
  refine WP.spec_mono (WP.spec_and (smp.migrate_tcb.sym hA _ a6 t cpu C8.tcb C8.nodes z8 D8 haf hcpu ht hrv8)
    (smp.migrate_tcb.frame hA _ a6 t cpu C8.tcb C8.nodes z8 haf hcpu ht hrv8)) ?_
  rintro ⟨s', a'⟩ hh
  simp only [WP.uncurry'_pair] at hh ⊢
  obtain ⟨⟨D', K'⟩, w', z', -⟩ := hh
  refine ⟨(DonK.of_lv G8 (fun y k hk => by rw [e8t y k hk]; decide) (fun c k hk => by rw [e8c c k hk]; decide)
    e8r).trans (DonK.of_mig C8 ht w'), D', z', ?_⟩
  -- (gen 89) the written liveness words belong to `i`, `n`, `t` and the debug members
  refine (LvK.ofLv G8 (fun y k hk => ?_) (fun c k hk => ?_) (fun _ _ hk => ?_) (fun r hk => (e8r r 0 hk).elim)).trans
    ((LvK.of_mig C8 ht w' K').mono fun q hq => ?_)
  · rcases hk with (⟨e, -⟩ | h) | ⟨e, -⟩
    · exact Or.inr (Or.inr (Or.inl (e.trans ei)))
    · exact (h : False).elim
    · exact Or.inl e
  · rcases hk with (h | ⟨e, -⟩) | h
    · exact (h : False).elim
    · exact Or.inr (Or.inl e)
    · exact (h : False).elim
  · rcases hk with (h | h) | h <;> exact (h : False).elim
  · rcases hq with e | hq
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr (DbgIT.lv G8 (fun y k hk => by rw [e8t y k hk]; decide) hq)))

/-- **`donate n t`, the words it keeps**: `donate.donX` with no queue exclusion (gen 124: the proof moved there). -/
theorem schedcontext.donate.don (hA : P0.ArchTotal ar) (a : A) (n t : U64) (P : DonP st T Cs Ω Sg H n t s)
    (hn : n ∈ Scs) (ht : t ∈ T) :
    schedcontext.donate st ar s a n t ⦃ s' _ => DonK st T Rp Scs s s' ∧ DbgS st T Cs s' ∧ DbgTz st T Cs s' ∧
      LvK st T Cs Rp Scs Nt (fun q => q = t ∨ q = n ∨ q = L.mem s (scTcbA n) ∨ DbgIT st T Cs s q) s s' ⦄ :=
  schedcontext.donate.donX C hA a n t P.toX hn ht

/-- (gen 83) **`reply_pop r t` when `t` has no SC: the donating arm** (Architect ruling of 2026-11-28 18:27Z,
item 1): the words `RemK` keeps and the values `RemV` as in `ipc.reply_pop.lv` (the donation, between `r`'s `NEXT`
and `PREV` writes, keeps every word they name: `schedcontext.donate.don`), `DbgS` and the yield links kept. -/
theorem ipc.reply_pop.don (hA : P0.ArchTotal ar) (a : A) (r t n p w : U64) (hr : r ∈ Rp) (ht : t ∈ T)
    (hw : L.mem s (rNextA r) = w) (hn : w &&& ~~~1#u64 = n) (hp : L.mem s (rPrevA r) &&& ~~~1#u64 = p)
    (hb : headBit w = true) (hn0 : n ≠ 0#u64) (hcS : n ∈ Scs) (hpR : p ≠ 0#u64 → p ∈ Rp)
    (hsc : L.mem s (scA t) = 0#u64) (P : DonP st T Cs Ω Sg H n t s) :
    ipc.reply_pop st ar s a r t ⦃ res => RemK st T Rp Scs r t n p (headBit w) s res.1 ∧ RemV st r t n p w res.1 ∧
      DbgS st T Cs res.1 ∧ DbgTz st T Cs res.1 ∧ YKeep st T Scs s res.1 ∧
      LvK st T Cs Rp Scs Nt (fun q => q = r ∨ q = t ∨ q = n ∨ q = L.mem s (scTcbA n) ∨ DbgIT st T Cs s q) s res.1 ⦄ := by
  have oR : LvSO layout.sc.REPLY.val := by unfold LvSO; simp [layout.sc.REPLY]
  have oN : LvRO layout.reply.NEXT.val := by unfold LvRO; simp [layout.reply.NEXT]
  unfold ipc.reply_pop
  step with obj.Reply.next.spec as ⟨nx, enx⟩
  step with obj.Reply.prev.spec as ⟨pv, epv⟩
  refine WP.spec_bind (obj.Reply.next_raw.val s r) fun raw eraw => ?_
  rw [hw, hn] at enx; rw [hp] at epv; rw [hw] at eraw
  subst nx pv raw
  refine ipc.reply_pop.pre C r t n p w hr hb hcS hpR _ fun s3 G3 W3 v2 w2 v3 => ?_
  have C3 := C.of_lv G3
  have P3 := DonP.pre C P hr hcS hpR ht G3 W3
  step with obj.Tcb.sc.spec as ⟨i, ei⟩
  have hi : i = 0#u64 := by
    rw [ei, scA_eq, G3.t t ht 3464#u64 (by unfold LvO; simp) (fun h => absurd h.2 (by simp)), ← scA_eq]
    exact hsc
  refine WP.spec_bind (Pₘ := fun res : S × A => DonK st T Rp Scs s3 res.1 ∧ DbgS st T Cs res.1 ∧
      DbgTz st T Cs res.1 ∧
      LvK st T Cs Rp Scs Nt (fun q => q = t ∨ q = n ∨ q = L.mem s3 (scTcbA n) ∨ DbgIT st T Cs s3 q) s3 res.1) ?_ ?_
  · split
    · refine WP.spec_mono (schedcontext.donate.don C3 hA a n t P3 hcS ht) ?_
      rintro ⟨s4, a4⟩ h4
      simp only [WP.uncurry'_pair] at h4
      exact h4
    · rename_i h; exact absurd hi h
  rintro ⟨s4, a4⟩ ⟨K4, D4, z4, L4⟩
  try simp only [WP.uncurry'_pair]
  try dsimp only at K4 D4 z4 L4
  have C4 := C3.of_ksb K4.ksb K4.cpu
  refine WP.spec_mono (ipc.reply_pop.tail C4 a4 r t hr ht) fun res ⟨g6, t6, e6, p6⟩ => ?_
  have hX6 := RemX.tl r t
  refine ⟨RemK.don (RemK.of_lv G3) K4
      (RemK.of_lv (g6.mono (LvX.ule (LvX.rp_le (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)) RemX.tail))),
    ⟨t6, e6, (g6.r r hr _ oN (by lvx_nm)).trans ((K4.rp r hr _ oN).trans v3), p6,
      fun _ _ => ⟨(g6.c n hcS _ oR (by lvx_nm)).trans ((K4.rep n hcS).trans v2),
        fun hp0 hpr => (g6.r p (hpR hp0) _ oN (by lvx_nm)).trans ((K4.rp p (hpR hp0) _ oN).trans (w2 hp0 hpr))⟩,
      fun hm => ?_⟩,
    D4.lv z4 g6 (fun y k hk => by rw [hX6 y k hk]; decide), DbgTz.lv z4 g6 (fun y k hk => by rw [hX6 y k hk]; decide),
    (YKeep.of_lv G3 (fun _ _ h => by rw [h.2]; decide) fun _ _ h => by rw [h.2.2]; decide).trans
      (K4.toYKeep.trans (YKeep.of_lv g6 (fun y k hk => by rw [hX6 y k hk]; decide)
        fun c k hk => absurd hk (RemX.tlc r t c k))), ?_⟩
  swap
  -- (gen 89) the written liveness words belong to `r`, `t`, `n`, `n`'s old thread and the debug members
  · have e24 : L.mem s3 (scTcbA n) = L.mem s (scTcbA n) :=
      G3.c n hcS layout.sc.TCB (Or.inl (by simp [layout.sc.TCB])) (fun h => absurd h.2.2 (by simp [layout.sc.TCB]))
    refine (LvK.ofLv G3 (fun y k hk => Or.inr (Or.inl hk.1)) (fun c k hk => Or.inr (Or.inr (Or.inl hk.2.1)))
      (fun _ _ hk => (hk : False).elim) (fun r' hk => ?_)).trans ((L4.mono fun q hq => ?_).trans
        (LvK.ofLv g6 (fun y k hk => ?_) (fun c k hk => absurd hk (RemX.tlc r t c k)) (fun _ _ hk => ?_)
          (fun r' hk => ?_)))
    · rcases hk with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
      · exact Or.inl e
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rcases hq with e | e | e | hq
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e.trans e24))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (DbgIT.lv G3 (fun y k hk => by rw [hk.2]; decide) hq))))
    · rcases hk with h | h | ⟨e, -⟩
      · exact (h : False).elim
      · exact (h : False).elim
      · exact Or.inr (Or.inl e)
    · rcases hk with h | h | h <;> exact (h : False).elim
    · rcases hk with ⟨e, -⟩ | ⟨e, -⟩ | h
      · exact Or.inl e
      · exact Or.inl e
      · exact (h : False).elim
  exfalso
  rcases hm with h | h
  · rw [hb] at h; exact absurd h (by decide)
  · exact hn0 h

/-- (gen 83) **`reply_remove r t` of a popped stack head whose caller has no SC** (the donating arm). -/
theorem ipc.reply_remove.don (hA : P0.ArchTotal ar) (a : A) (r t : U64) (hr : r ∈ Rp) (ht : t ∈ T)
    (hRI : ReplyInv0 st T Rp Scs s) (hb : headBit (L.mem s (rNextA r)) = true)
    (hn0 : L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64) (hsc : L.mem s (scA t) = 0#u64)
    (P : DonP st T Cs Ω Sg H (L.mem s (rNextA r) &&& ~~~1#u64) t s) :
    ipc.reply_remove st ar s a r t ⦃ res => RemK st T Rp Scs r t (L.mem s (rNextA r) &&& ~~~1#u64)
        (L.mem s (rPrevA r) &&& ~~~1#u64) (headBit (L.mem s (rNextA r))) s res.1 ∧
      RemV st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) res.1 ∧
      DbgS st T Cs res.1 ∧ DbgTz st T Cs res.1 ∧ YKeep st T Scs s res.1 ∧
      LvK st T Cs Rp Scs Nt (fun q => q = r ∨ q = t ∨ q = L.mem s (rNextA r) &&& ~~~1#u64 ∨
        q = L.mem s (scTcbA (L.mem s (rNextA r) &&& ~~~1#u64)) ∨ DbgIT st T Cs s q) s res.1 ⦄ := by
  unfold ipc.reply_remove
  step with obj.Reply.next.spec as ⟨nx, enx⟩
  step with obj.Reply.prev.spec as ⟨pv, epv⟩
  subst nx pv
  split
  · step with obj.Reply.next_is_head.spec as ⟨b, eb⟩
    split
    · exact ipc.reply_pop.don C hA a r t _ _ _ hr ht rfl rfl rfl hb hn0 ((hRI.next r hr hn0).1 hb) (hRI.prev r hr)
        hsc P
    · rename_i hb'; exact absurd (eb.trans hb) hb'
  · rename_i hn; exact absurd (UScalar.eq_of_val_eq (by simpa using hn)) hn0


end atom

/-! ## `ValidReplies` after `reply_remove` -/

/-- (gen 84) **`reply_remove` / `reply_remove_tcb` keep `ValidReplies`, over the kept words `RemK`** (gen 83's
`ValidReplies.remK` proof, its popped branch generalised in place to both value records: at a head either the SC
names `p` with `p` taking the head `NEXT` (`RemV`), or the SC's `REPLY` and `p`'s `NEXT` are null (`RemT`), so `p`
is no non-head `NEXT` source and `n` names no top). -/
theorem ValidReplies.remKT {s s' : S} {r t : U64} (VR : ValidReplies st H s)
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (h0 : H 0#u64 = none) (hr : r ∈ H.replies) (ht : t ∈ H.tcbs)
    (hrt : L.mem s (rTcbA r) = t)
    (K : RemK st H.tcbs H.replies H.scs r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64)
      (headBit (L.mem s (rNextA r))) s s')
    (V : RemV st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) s' ∨
      RemT st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) s') :
    ValidReplies st H s' := by
  have R0 := hRI.toReplyInv0
  obtain ⟨kT, kN, kP, kS, kSt⟩ := K
  have nz : ∀ x ∈ H.replies, x ≠ 0#u64 := fun x hx => ne0_of_heap h0 hx
  have nzc : ∀ c ∈ H.scs, c ≠ 0#u64 := fun c ⟨z, hz⟩ => ne0_of_heap h0 hz
  have hrp : L.mem s (replyA t) = r := by
    obtain ⟨-, -, b2, -⟩ := R0.back r hr (by rw [hrt]; exact ne0_of_heap h0 ht)
    rw [hrt] at b2; exact b2
  -- a blocked reply other than `r` stays blocked: its caller is not `t`
  have keepR : ∀ x ∈ H.replies, x ≠ r → RBlk st s x → RBlk st s' x := fun x hx hxr hb => by
    obtain ⟨-, huT, hux, -⟩ := R0.back x hx hb.tcb
    have hut : L.mem s (rTcbA x) ≠ t := fun e => hxr (by rw [← hux, e, hrp])
    exact ⟨by rw [kT x hx hxr]; exact hb.tcb, by rw [kT x hx hxr, kSt _ huT hut]; exact hb.blk⟩
  have hR : L.mem s' (rNextA r) = 0#u64 := V.elim (fun V => V.nx) (fun V => V.nx)
  have hP : L.mem s' (rPrevA r) = 0#u64 := V.elim (fun V => V.pv) (fun V => V.pv)
  have Vmid := V.elim (fun V => V.mid) (fun V => V.mid)
  have Vpop : headBit (L.mem s (rNextA r)) = true → L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 →
      (L.mem s' (scReplyA (L.mem s (rNextA r) &&& ~~~1#u64)) = L.mem s (rPrevA r) &&& ~~~1#u64 ∧
        (L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → L.mem s (rPrevA r) &&& ~~~1#u64 ≠ r →
          L.mem s' (rNextA (L.mem s (rPrevA r) &&& ~~~1#u64)) = L.mem s (rNextA r))) ∨
      (L.mem s' (scReplyA (L.mem s (rNextA r) &&& ~~~1#u64)) = 0#u64 ∧
        (L.mem s (rPrevA r) &&& ~~~1#u64 ≠ 0#u64 → L.mem s' (rNextA (L.mem s (rPrevA r) &&& ~~~1#u64)) = 0#u64)) :=
    fun hb hn0 => V.elim (fun V => Or.inl (V.pop hb hn0)) (fun V => Or.inr (V.pop hb hn0))
  generalize hw : L.mem s (rNextA r) = w at kN kP kS Vpop Vmid
  generalize hn : w &&& ~~~1#u64 = n at kN kP kS Vpop Vmid
  generalize hp : L.mem s (rPrevA r) &&& ~~~1#u64 = p at kN kP kS Vpop Vmid
  obtain ⟨f0, hf⟩ := VR.rank
  have rR : ∀ x, x = r → L.mem s' (rNextA x) &&& ~~~1#u64 = 0#u64 := fun x e => by
    rw [e, hR]; exact zero_or_masked
  have rP : ∀ x, x = r → L.mem s' (rPrevA x) &&& ~~~1#u64 = 0#u64 := fun x e => by
    rw [e, hP]; exact zero_or_masked
  -- `p`, when there, is the reply below `r` (S3)
  have pS : p ≠ 0#u64 → p ∈ H.replies ∧ headBit (L.mem s (rNextA p)) = false ∧
      L.mem s (rNextA p) &&& ~~~1#u64 = r := fun hp0 => by
    have h3 := VR.pvnx r hr (by rw [hp]; exact hp0)
    rw [hp] at h3
    exact ⟨by rw [← hp]; exact R0.prev r hr (by rw [hp]; exact hp0), h3⟩
  -- the reply a non-head `NEXT` names has that reply as `PREV`, so it is `r` only from `p` (S2)
  have s2r : ∀ x ∈ H.replies, L.mem s (rNextA x) &&& ~~~1#u64 ≠ 0#u64 → headBit (L.mem s (rNextA x)) = false →
      x ≠ p → L.mem s (rNextA x) &&& ~~~1#u64 ≠ r := fun x hx h0' hb' hxp e => by
    have h2 := VR.nxpv x hx h0' hb'
    rw [e, hp] at h2; exact hxp h2.symm
  -- the reply a `PREV` names has a non-head `NEXT`, so it is not a head
  have s3h : ∀ x ∈ H.replies, ∀ y, L.mem s (rPrevA x) &&& ~~~1#u64 ≠ 0#u64 →
      L.mem s (rPrevA x) &&& ~~~1#u64 = y → headBit (L.mem s (rNextA y)) = false := fun x hx y h0' e => by
    have h3 := (VR.pvnx x hx h0').1; rw [e] at h3; exact h3
  -- an SC's top has a head `NEXT`, so it is not `p` (S1 against S3)
  have s1p : ∀ c ∈ H.scs, L.mem s (scReplyA c) ≠ 0#u64 → L.mem s (scReplyA c) ≠ p := fun c hc h0' e => by
    have h1 := (VR.schd c hc h0').1
    rw [e] at h1
    exact absurd (h1.symm.trans (pS (e ▸ h0')).2.1) (by decide)
  by_cases hpop : headBit w = true ∧ n ≠ 0#u64
  · -- popped: the head's SC `n` names `p`
    obtain ⟨hb, hn0⟩ := hpop
    have VP := Vpop hb hn0
    have hpr : p ≠ r := fun e => by
      have h3 := (pS (e ▸ nz r hr)).2.1
      rw [e, hw, hb] at h3; exact absurd h3 (by decide)
    have kS' : ∀ c ∈ H.scs, c ≠ n → L.mem s' (scReplyA c) = L.mem s (scReplyA c) := fun c hc e =>
      kS c hc fun _ => e
    have kP' : ∀ x ∈ H.replies, x ≠ r → L.mem s' (rPrevA x) = L.mem s (rPrevA x) := fun x hx e =>
      kP x hx e fun h => absurd (hb.symm.trans h) (by decide)
    -- the top of another SC is not `r`
    have s1r : ∀ c ∈ H.scs, c ≠ n → L.mem s (scReplyA c) ≠ 0#u64 → L.mem s (scReplyA c) ≠ r := fun c hc ec h0' e =>
      ec (by have h1 := (VR.schd c hc h0').2; rw [e, hw, hn] at h1; exact h1.symm)
    -- what `PREV` names is not `r` (a head)
    have s3r : ∀ x ∈ H.replies, L.mem s (rPrevA x) &&& ~~~1#u64 ≠ 0#u64 → L.mem s (rPrevA x) &&& ~~~1#u64 ≠ r :=
      fun x hx h0' e => by have h3 := s3h x hx r h0' e; rw [hw, hb] at h3; exact absurd h3 (by decide)
    -- `p`'s new `NEXT` is a head (`RemV`) or null (`RemT`): never a non-head non-null edge
    have xP : ∀ x ∈ H.replies, x ≠ r → x = p → L.mem s' (rNextA x) &&& ~~~1#u64 ≠ 0#u64 →
        headBit (L.mem s' (rNextA x)) = false → False := fun x hx exr e h0' hb' => by
      subst e
      rcases VP with ⟨-, vp⟩ | ⟨-, vp⟩
      · rw [vp (nz x hx) hpr, hb] at hb'; exact absurd hb' (by decide)
      · rw [vp (nz x hx)] at h0'; exact h0' zero_or_masked
    refine ⟨fun c hc hc0 => ?_, fun x hx hx0 hxb => ?_, fun x hx hx0 => ?_, fun c hc hc0 => ?_,
      fun x hx hx0 hxb => ?_, fun x hx hx0 => ?_, ⟨f0, fun x hx hx0 hxb => ?_⟩⟩
    · by_cases ec : c = n
      · rw [ec] at hc0 ⊢
        rcases VP with ⟨vc, -⟩ | ⟨vc, -⟩
        swap
        · exact absurd vc hc0
        rw [vc] at hc0 ⊢
        have h2 := VR.rprev r hr (by rw [hp]; exact hc0)
        rw [hp] at h2
        exact keepR p (pS hc0).1 hpr h2
      · rw [kS' c hc ec] at hc0 ⊢
        exact keepR _ (R0.screp c hc hc0) (s1r c hc ec hc0) (VR.screp c hc hc0)
    · by_cases exr : x = r
      · exact absurd (rR x exr) hx0
      by_cases exp : x = p
      · exact (xP x hx exr exp hx0 hxb).elim
      rw [kN x hx exr exp] at hx0 hxb ⊢
      exact keepR _ ((R0.next x hx hx0).2 hxb) (s2r x hx hx0 hxb exp) (VR.rnext x hx hx0 hxb)
    · by_cases exr : x = r
      · exact absurd (rP x exr) hx0
      rw [kP' x hx exr] at hx0 ⊢
      exact keepR _ (R0.prev x hx hx0) (s3r x hx hx0) (VR.rprev x hx hx0)
    · by_cases ec : c = n
      · rw [ec] at hc0 ⊢
        rcases VP with ⟨vc, vp⟩ | ⟨vc, -⟩
        swap
        · exact absurd vc hc0
        rw [vc] at hc0 ⊢
        rw [vp hc0 hpr]; exact ⟨hb, hn⟩
      · rw [kS' c hc ec] at hc0 ⊢
        rw [kN _ (R0.screp c hc hc0) (s1r c hc ec hc0) (s1p c hc hc0)]
        exact VR.schd c hc hc0
    · by_cases exr : x = r
      · exact absurd (rR x exr) hx0
      by_cases exp : x = p
      · exact (xP x hx exr exp hx0 hxb).elim
      rw [kN x hx exr exp] at hx0 hxb ⊢
      rw [kP' _ ((R0.next x hx hx0).2 hxb) (s2r x hx hx0 hxb exp)]
      exact VR.nxpv x hx hx0 hxb
    · by_cases exr : x = r
      · exact absurd (rP x exr) hx0
      rw [kP' x hx exr] at hx0 ⊢
      have hyp : L.mem s (rPrevA x) &&& ~~~1#u64 ≠ p := fun e => by
        have h1 := (VR.pvnx x hx hx0).2
        rw [e, (pS (e ▸ hx0)).2.2] at h1; exact exr h1.symm
      rw [kN _ (R0.prev x hx hx0) (s3r x hx hx0) hyp]
      exact VR.pvnx x hx hx0
    · by_cases exr : x = r
      · exact absurd (rR x exr) hx0
      by_cases exp : x = p
      · exact (xP x hx exr exp hx0 hxb).elim
      rw [kN x hx exr exp] at hx0 hxb ⊢
      exact hf x hx hx0 hxb
  · -- off the head: the neighbours' links to `r` cleared
    have hm : headBit w = false ∨ n = 0#u64 := by
      cases e : headBit w
      · exact Or.inl rfl
      · exact Or.inr (Classical.byContradiction fun h => hpop ⟨e, h⟩)
    obtain ⟨vp, vn⟩ := Vmid hm
    -- `n`, when there, is the reply above `r` (S2)
    have nS : n ≠ 0#u64 → n ∈ H.replies ∧ L.mem s (rPrevA n) &&& ~~~1#u64 = r := fun hn0 => by
      have hb : headBit w = false := hm.resolve_right hn0
      have h0' : L.mem s (rNextA r) &&& ~~~1#u64 ≠ 0#u64 := by rw [hw, hn]; exact hn0
      have hb' : headBit (L.mem s (rNextA r)) = false := by rw [hw]; exact hb
      have h2 := VR.nxpv r hr h0' hb'
      rw [hw, hn] at h2
      exact ⟨by rw [← hn, ← hw]; exact (R0.next r hr h0').2 hb', h2⟩
    have kS' : ∀ c ∈ H.scs, L.mem s' (scReplyA c) = L.mem s (scReplyA c) := fun c hc =>
      kS c hc fun hb e => hpop ⟨hb, e ▸ nzc c hc⟩
    -- an SC's top is not `r` (it would be a head)
    have s1r : ∀ c ∈ H.scs, L.mem s (scReplyA c) ≠ 0#u64 → L.mem s (scReplyA c) ≠ r := fun c hc h0' e => by
      obtain ⟨h1, h2⟩ := VR.schd c hc h0'
      rw [e, hw] at h1 h2; rw [hn] at h2
      exact hpop ⟨h1, by rw [h2]; exact nzc c hc⟩
    -- what `PREV` names is `r` only from `n` (S3)
    have s3r : ∀ x ∈ H.replies, L.mem s (rPrevA x) &&& ~~~1#u64 ≠ 0#u64 → x ≠ n →
        L.mem s (rPrevA x) &&& ~~~1#u64 ≠ r := fun x hx h0' exn e => by
      have h3 := (VR.pvnx x hx h0').2
      rw [e, hw, hn] at h3; exact exn h3.symm
    refine ⟨fun c hc hc0 => ?_, fun x hx hx0 hxb => ?_, fun x hx hx0 => ?_, fun c hc hc0 => ?_,
      fun x hx hx0 hxb => ?_, fun x hx hx0 => ?_, ⟨f0, fun x hx hx0 hxb => ?_⟩⟩
    · rw [kS' c hc] at hc0 ⊢
      exact keepR _ (R0.screp c hc hc0) (s1r c hc hc0) (VR.screp c hc hc0)
    · by_cases exr : x = r
      · exact absurd (rR x exr) hx0
      by_cases exp : x = p
      · rw [exp, vp (exp ▸ nz x hx)] at hx0; exact absurd zero_or_masked hx0
      rw [kN x hx exr exp] at hx0 hxb ⊢
      exact keepR _ ((R0.next x hx hx0).2 hxb) (s2r x hx hx0 hxb exp) (VR.rnext x hx hx0 hxb)
    · by_cases exr : x = r
      · exact absurd (rP x exr) hx0
      by_cases exn : x = n
      · rw [exn, vn (exn ▸ nz x hx)] at hx0; exact absurd zero_or_masked hx0
      rw [kP x hx exr fun _ => exn] at hx0 ⊢
      exact keepR _ (R0.prev x hx hx0) (s3r x hx hx0 exn) (VR.rprev x hx hx0)
    · rw [kS' c hc] at hc0 ⊢
      rw [kN _ (R0.screp c hc hc0) (s1r c hc hc0) (s1p c hc hc0)]
      exact VR.schd c hc hc0
    · by_cases exr : x = r
      · exact absurd (rR x exr) hx0
      by_cases exp : x = p
      · rw [exp, vp (exp ▸ nz x hx)] at hx0; exact absurd zero_or_masked hx0
      rw [kN x hx exr exp] at hx0 hxb ⊢
      have hyn : L.mem s (rNextA x) &&& ~~~1#u64 ≠ n := fun e => by
        have h2 := VR.nxpv x hx hx0 hxb
        rw [e, (nS (e ▸ hx0)).2] at h2; exact exr h2.symm
      rw [kP _ ((R0.next x hx hx0).2 hxb) (s2r x hx hx0 hxb exp) fun _ => hyn]
      exact VR.nxpv x hx hx0 hxb
    · by_cases exr : x = r
      · exact absurd (rP x exr) hx0
      by_cases exn : x = n
      · rw [exn, vn (exn ▸ nz x hx)] at hx0; exact absurd zero_or_masked hx0
      rw [kP x hx exr fun _ => exn] at hx0 ⊢
      have hyp : L.mem s (rPrevA x) &&& ~~~1#u64 ≠ p := fun e => by
        have h1 := (VR.pvnx x hx hx0).2
        rw [e, (pS (e ▸ hx0)).2.2] at h1; exact exr h1.symm
      rw [kN _ (R0.prev x hx hx0) (s3r x hx hx0 exn) hyp]
      exact VR.pvnx x hx hx0
    · by_cases exr : x = r
      · exact absurd (rR x exr) hx0
      by_cases exp : x = p
      · rw [exp, vp (exp ▸ nz x hx)] at hx0; exact absurd zero_or_masked hx0
      rw [kN x hx exr exp] at hx0 hxb ⊢
      exact hf x hx hx0 hxb

/-- (gen 83) **`reply_remove` keeps `ValidReplies`, over the kept words `RemK`** (module docstring; (gen 84) the
`RemV` instance of `ValidReplies.remKT`). -/
theorem ValidReplies.remK {s s' : S} {r t : U64} (VR : ValidReplies st H s)
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (h0 : H 0#u64 = none) (hr : r ∈ H.replies) (ht : t ∈ H.tcbs)
    (hrt : L.mem s (rTcbA r) = t)
    (K : RemK st H.tcbs H.replies H.scs r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64)
      (headBit (L.mem s (rNextA r))) s s')
    (V : RemV st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) s') :
    ValidReplies st H s' :=
  VR.remKT hRI h0 hr ht hrt K (Or.inl V)

/-- (gen 84) **`reply_remove_tcb` keeps `ValidReplies`** (the `RemT` instance of `ValidReplies.remKT`). -/
theorem ValidReplies.remT {s s' : S} {r t : U64} (VR : ValidReplies st H s)
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (h0 : H 0#u64 = none) (hr : r ∈ H.replies) (ht : t ∈ H.tcbs)
    (hrt : L.mem s (rTcbA r) = t)
    (K : RemK st H.tcbs H.replies H.scs r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64)
      (headBit (L.mem s (rNextA r))) s s')
    (V : RemT st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) s') :
    ValidReplies st H s' :=
  VR.remKT hRI h0 hr ht hrt K (Or.inr V)

/-- **`reply_remove` keeps `ValidReplies`** (module docstring). -/
theorem ValidReplies.rem {s s' : S} {r t : U64} (VR : ValidReplies st H s)
    (hRI : ReplyInv st H.tcbs H.replies H.scs s) (h0 : H 0#u64 = none) (hr : r ∈ H.replies) (ht : t ∈ H.tcbs)
    (hrt : L.mem s (rTcbA r) = t)
    (f : LvF st H.tcbs Cs H.replies H.scs Nt (RemX r t (L.mem s (rNextA r) &&& ~~~1#u64)
      (L.mem s (rPrevA r) &&& ~~~1#u64) (headBit (L.mem s (rNextA r)))) s s')
    (V : RemV st r t (L.mem s (rNextA r) &&& ~~~1#u64) (L.mem s (rPrevA r) &&& ~~~1#u64) (L.mem s (rNextA r)) s') :
    ValidReplies st H s' :=
  VR.remK hRI h0 hr ht hrt (RemK.of_lv f) V

/-! ## The reply finaliser -/

/-- **The donating arm is not taken** (case hypothesis of `fin_reply.lv`, module docstring): the reply's caller,
blocked on it at a stack head, has an SC. -/
def NoDon (st : machine.Store S) [L : LawfulStore st] (s : S) (p : U64) : Prop :=
  L.mem s (rTcbA p) ≠ 0#u64 → L.mem s (stA (L.mem s (rTcbA p))) = sched.TS_BLOCKED_ON_REPLY →
    headBit (L.mem s (rNextA p)) = true → L.mem s (rNextA p) &&& ~~~1#u64 ≠ 0#u64 →
    L.mem s (scA (L.mem s (rTcbA p))) ≠ 0#u64

/-- The reply finaliser's coarse written set: `STATE` words, SC `REPLY` words, reply words. -/
@[reducible] def FinRpX : LvX := ⟨fun _ k => k = 3328, fun _ k => k = 32, fun _ _ => False, fun _ _ => True⟩

section rpTop
variable {A : Type _} {ar : machine.Arch A} {OS : Set U64} {ia ie : Nat}

/-- **The final reply cap's finalisation, exactly enough** (`objects.rs` `finalise_cap_object`, `Reply` arm, the
non-donating arms): `reply_remove` for a caller blocked on the reply, `cancel_ipc` for a receiver. -/
theorem fin_reply.lv (s : S) (a : A) (p : U64) (x : Bool) (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s)
    (hp : p ∈ H.replies) (h0 : H 0#u64 = none) (VR : ValidReplies st H s) (hnd : NoDon st s p) :
    objects.finalise_cap_object st ar s a (.Reply p x) true ⦃ r =>
      LvF st H.tcbs Cs H.replies H.scs Nt FinRpX s r.2.1 ∧ ValidReplies st H r.2.1 ∧
      L.mem r.2.1 (rTcbA p) = 0#u64 ⦄ := by
  have C := LvC.of_blk h
  have hRI := h.2.2.1.2.1
  have le0 : LvX.none.le FinRpX := LvF.none_le _
  unfold objects.finalise_cap_object
  dsimp only
  split
  swap
  · rename_i hf; exact absurd rfl hf
  refine WP.spec_bind (obj.Reply.tcb.blk s p) fun i ei => ?_
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb
    have hi0 : L.mem s (rTcbA p) = 0#u64 := by rw [← ei]; simpa [eb] using hb
    exact (WP.spec_ok _).2 ⟨(LvF.refl _ _).mono le0, VR, hi0⟩
  rename_i hb
  have hi0 : i ≠ 0#u64 := fun e => hb (by rw [eb, e]; rfl)
  obtain ⟨-, hiT, hip, hst⟩ := hRI.back p hp (by rw [← ei]; exact hi0)
  rw [← ei] at hiT hip hst
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  · rename_i hv
    have hbor : L.mem s (stA i) = sched.TS_BLOCKED_ON_REPLY := by rw [← ev, hv]
    refine WP.spec_bind (ipc.reply_remove.lv C a p i hp hiT hRI.toReplyInv0 fun hb' hn0 => by
      have := hnd (by rw [← ei]; exact hi0) (by rw [← ei]; exact hbor) hb' hn0
      rw [← ei] at this; exact this) ?_
    rintro ⟨s1, a1⟩ ⟨f, V⟩
    exact (WP.spec_ok _).2 ⟨f.mono ⟨fun _ _ h => h.2, fun _ _ h => h.2.2, fun _ _ h => h, fun _ _ _ => trivial⟩,
      VR.rem hRI h0 hp hiT ei.symm f V, V.tcb⟩
  split
  · rename_i _ hv
    have hrecv : L.mem s (stA i) = sched.TS_BLOCKED_ON_RECV := by rw [← ev, hv]
    have hp0 : L.mem s (replyA i) ≠ 0#u64 := by rw [hip]; exact ne0_of_heap h0 hp
    refine WP.spec_bind (ipc.cancel_ipc.lvR C a i h.1.choose_spec.choose_spec hiT hrecv
      (fun h0' => (hRI.recv i hiT hrecv h0').1)) ?_
    rintro ⟨s1, a1⟩ ⟨f, z⟩
    exact (WP.spec_ok _).2 ⟨f.mono ⟨fun _ _ h => h.2, fun _ _ h => False.elim h, fun _ _ h => h, fun _ _ _ => trivial⟩,
      VR.rnd hRI f hiT (by rw [hrecv]; exact blocked_ne_reply (Or.inr (Or.inl rfl))), by rw [← hip]; exact z hp0⟩
  · rename_i hv1 hv2
    exfalso
    rcases hst with e | e
    · exact hv1 (by rw [ev, e])
    · exact hv2 (by rw [ev, e])

/-- (gen 83) **The final reply cap's finalisation, the donating arm** (Architect ruling of 2026-11-28 18:27Z,
item 1): the caller, blocked on the reply at a stack head, has no SC (`¬ NoDon`), so `reply_pop` donates the
head's SC back to it (`ipc.reply_remove.don`). `SymL`, `ValidReplies` (`ValidReplies.remK`) and the reply's `TCB`
word null, the state block base and the idle thread kept. -/
theorem fin_reply.don (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64) (x : Bool)
    (h : BlkOK st H.tcbs Cs Ω H Sg H.replies H.scs Nt Z Ac s) (hp : p ∈ H.replies) (h0 : H 0#u64 = none)
    (VR : ValidReplies st H s) (Y : SymL st H Cs s) (hRV : RunVcpuInv st H.tcbs s) (hnd : ¬ NoDon st s p) :
    objects.finalise_cap_object st ar s a (.Reply p x) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ L.mem r.2.1 (rTcbA p) = 0#u64 ∧ L.ksb r.2.1 = L.ksb s ∧
        L.idleW r.2.1 = L.idleW s ⦄ := by
  have C := LvC.of_blk h
  have hX := h.2.2.1
  have hRI := hX.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  obtain ⟨hi0, hbor, hb, hn0, hsc⟩ : L.mem s (rTcbA p) ≠ 0#u64 ∧
      L.mem s (stA (L.mem s (rTcbA p))) = sched.TS_BLOCKED_ON_REPLY ∧ headBit (L.mem s (rNextA p)) = true ∧
      L.mem s (rNextA p) &&& ~~~1#u64 ≠ 0#u64 ∧ L.mem s (scA (L.mem s (rTcbA p))) = 0#u64 := by
    by_contra hc
    exact hnd fun a1 a2 a3 a4 e => hc ⟨a1, a2, a3, a4, e⟩
  have hnS : L.mem s (rNextA p) &&& ~~~1#u64 ∈ H.scs := (hRI.next p hp hn0).1 hb
  obtain ⟨-, hiT, -, -⟩ := hRI.back p hp hi0
  have P : DonP st H.tcbs Cs Ω Sg H (L.mem s (rNextA p) &&& ~~~1#u64) (L.mem s (rTcbA p)) s :=
    ⟨h.1, h.2.2.2.2, hX.2.2.yt.1 _ hnS, hX.2.2.core _ hnS,
      hRV.zero hiT (fun hv => runnable_ne_reply (Or.inr (Or.inr hv)) hbor), Y.dbg, hz⟩
  unfold objects.finalise_cap_object
  dsimp only
  split
  swap
  · rename_i hf; exact absurd rfl hf
  refine WP.spec_bind (obj.Reply.tcb.blk s p) fun i ei => ?_
  subst ei
  step with obj.Tcb.is_null.spec as ⟨b, eb⟩
  split
  · rename_i hb'; exact (hi0 (by simpa [eb] using hb')).elim
  step with obj.Tcb.state.spec as ⟨v, ev⟩
  split
  · refine WP.spec_bind (ipc.reply_remove.don C hA a p _ hp hiT hRI.toReplyInv0 hb hn0 hsc P) ?_
    rintro ⟨s1, a1⟩ ⟨K, V, D', -, k, -⟩
    try dsimp only at K V D' k
    exact (WP.spec_ok _).2 ⟨⟨D', YieldS.yk Y.yld hX.2.2.yt k⟩, VR.remK hRI h0 hp hiT rfl K V, V.tcb, k.ksb,
      k.idle⟩
  · rename_i hv; exact absurd (ev.trans hbor) hv

/-- **A final reply cap's finalisation keeps `SymL ∧ ValidReplies ∧ A64Layout` and leaves the reply dead**
(Architect ruling of 2026-11-28 17:33Z, item 3; (gen 83) both arms, the donating one by `fin_reply.don`, ruling of
2026-11-28 18:27Z, item 1: no `NoDon`). -/
theorem fin_reply.live (hA : P0.ArchTotal ar) (s : S) (a : A) (p : U64) (x : Bool)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hp : p ∈ H.replies)
    (hOS : OSOK H.tcbs H.omega H.frame OS) (hSA : ScApart H.scs H.scBits OS) (hRV : RunVcpuInv st H.tcbs s)
    (Y : SymL st H Cs s) (VR : ValidReplies st H s) (Ly : A64Layout st H OS ia ie s) :
    objects.finalise_cap_object st ar s a (.Reply p x) true ⦃ r =>
      SymL st H Cs r.2.1 ∧ ValidReplies st H r.2.1 ∧ A64Layout st H OS ia ie r.2.1 ∧ ¬ LiveQ st H Cs r.2.1 p ⦄ := by
  have hX := h.2.2.1
  have hz : DbgTz st H.tcbs Cs s := ⟨hX.2.2.tm.dn, hX.2.2.tm.dp, hX.2.2.tm.dh⟩
  have M : objects.finalise_cap_object st ar s a (.Reply p x) true ⦃ r => SymL st H Cs r.2.1 ∧
      ValidReplies st H r.2.1 ∧ L.mem r.2.1 (rTcbA p) = 0#u64 ∧ L.ksb r.2.1 = L.ksb s ∧
      L.idleW r.2.1 = L.idleW s ⦄ := by
    by_cases hnd : NoDon st s p
    · refine WP.spec_mono (fin_reply.lv s a p x h hp Ly.h0 VR hnd) ?_
      rintro r ⟨f, vr, z⟩
      refine ⟨⟨Y.dbg.lv hz f fun y j hj => ?_, Y.yld.lv hX.2.2.yt f (fun y j hj => ?_) fun c j hj => ?_⟩, vr, z,
        f.ksb, f.idle⟩
      · have : j = 3328 := hj
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · have : j = 3328 := hj
        omega
      · have : j = 32 := hj
        omega
    · exact fin_reply.don hA s a p x h hp Ly.h0 VR Y hRV hnd
  refine WP.spec_mono (WP.spec_and (WP.spec_and M (K7.fin_reply.blk hA s a p x true h hp hRV))
    (fin_reply.si hA s a p x true h hp hRV)) ?_
  rintro r ⟨⟨⟨sy, vr, z, hk, hi⟩, -, hb', fk⟩, si⟩
  have kO : OSKeep st OS s r.2.1 :=
    OSKeep.of_kwd7 hOS h.1.choose_spec.choose_spec h.2.2.2.2.sub hSA (fun e he => he) fk
  refine ⟨sy, vr, Ly.of_ub hk hi (idleSc_of_or hi si hb'.2.1.idle) (UBm.keepO kO), ?_⟩
  rintro (⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, hl⟩ | ⟨⟨w, hk⟩, -⟩)
  · rw [show H p = some .reply from hp] at hk; cases hk
  · rw [show H p = some .reply from hp] at hk; cases hk
  · rw [show H p = some .reply from hp] at hk; cases hk
  · exact hl z
  · rw [show H p = some .reply from hp] at hk; cases hk

end rpTop

end ST
end R
end W7

end

end Fl4ProofsA64.P1
