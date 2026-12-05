/-
P3 (aarch64, A64-P3 Stage 3, T3 G4b / F8, delete hooks): **the record's `SchedValidA` across the cancel hooks**, and
`DelXSV`.

Record edit #6 made `SchedValidA` (`P3/Stage3SchedValidA`) carry F8 (a) `rq`, (b) `act` on the current thread's own SC,
(c) `blk` and (d) `rls`; these are the four clauses of the temporary `FIA` of `P3/Stage3SchedValidStepA`
(`SchedValidB` ∧ release queue), field for field. `FIA.ofValid` / `FIA.toValid` are the two conversions (the Hoare
templates of items 1–4 keep working on the engineering form `FIA`; every statement at the hook boundary below is in
`SchedValidA`).

* `cancelAllSignals_schedValid`, `cancelAllIpc_schedValid`, `cancelBadgedSends_schedValid`: from `SchedValidA` and the
  one side premise `BAs queue σ` (the waiting queue's bound SCs are active), `SchedValidA` after the hook.
  `BAs.ofBlockedV` discharges the premise from F8(c) and "the queue's threads are blocked".
* `DelXSV`: `DelXA6` with `SchedValidA` carried. `DelXA` (`JStage3TA`) does not state F8: `JStage3TA.toJA` takes
  `schedValid` as a separate input, so the delete loop carries it (this module's hook lemmas maintain it).

No premise; new module.
-/
import Fl4ProofsA64.P3.Stage3DelSchedValidA
import Fl4ProofsA64.P3.Stage3DelReplyRemoveA
import Fl4ProofsA64.P3.DelRec6A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

theorem Sched.FIA.ofValid {σ : State Unit} (h : SchedValidA σ) : Sched.FIA σ :=
  ⟨⟨fun d p t hm => by
      obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.rq d p t hm
      exact ⟨⟨x, sc, e, es, a⟩, n⟩,
    fun e1 e2 => by
      obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.act e1 e2
      exact ⟨⟨x, sc, e, es, a⟩, n⟩,
    h.blk⟩,
   fun t ht => by
    obtain ⟨x, sc, e, es, a⟩ := h.rls t ht
    exact ⟨x, sc, e, es, a⟩⟩

theorem Sched.FIA.toValid {σ : State Unit} (h : Sched.FIA σ) : SchedValidA σ :=
  ⟨fun d p t hm => by
      obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.1.rq d p t hm
      exact ⟨⟨x, sc, e, es, a⟩, n⟩,
    fun e1 e2 => by
      obtain ⟨⟨x, sc, e, es, a⟩, n⟩ := h.1.act e1 e2
      exact ⟨⟨x, sc, e, es, a⟩, n⟩,
    h.1.blk,
    fun t ht => by
      obtain ⟨x, sc, e, es, a⟩ := h.2 t ht
      exact ⟨x, sc, e, es, a⟩⟩

namespace Sched

/-- The side premise of the cancel hooks from F8(c): the queue's threads are blocked. -/
theorem BAs.ofBlockedV {σ : State Unit} (h : SchedValidA σ) {q : List ObjRef}
    (hb : ∀ t ∈ q, ∀ x, σ.kheap t = some (.tcb x) → BlockedTsA x.tcbState = true) : BAs q σ :=
  BAs.ofBlocked (FIA.ofValid h) hb

/-- **`cancel_all_signals` keeps `SchedValidA`**. -/
theorem cancelAllSignals_schedValid (n : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ ∀ x q, σ.kheap n = some (.notification x) → x.ntfnObj = .waitingNtfn q → BAs q σ)
      (cancelAllSignals (Z := Unit) n) (fun _ σ => SchedValidA σ) :=
  HT.mono (cancelAllSignals_fia n) (fun _ h => ⟨FIA.ofValid h.1, h.2⟩) (fun _ _ h => h.toValid)

/-- **`cancel_all_ipc` keeps `SchedValidA`**. -/
theorem cancelAllIpc_schedValid (ep : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ ∀ x, σ.kheap ep = some (.endpoint x) → BAs x.epQueue σ)
      (cancelAllIpc (Z := Unit) ep) (fun _ σ => SchedValidA σ) :=
  HT.mono (cancelAllIpc_fia ep) (fun _ h => ⟨FIA.ofValid h.1, h.2⟩) (fun _ _ h => h.toValid)

/-- **`cancel_badged_sends` keeps `SchedValidA`**. -/
theorem cancelBadgedSends_schedValid (ep : ObjRef) (badge : Badge) :
    HT (fun σ => SchedValidA σ ∧ ∀ x, σ.kheap ep = some (.endpoint x) → BAs x.epQueue σ)
      (cancelBadgedSends (Z := Unit) ep badge) (fun _ σ => SchedValidA σ) :=
  HT.mono (cancelBadgedSends_fia ep badge) (fun _ h => ⟨FIA.ofValid h.1, h.2⟩) (fun _ _ h => h.toValid)

/-- **`reply_remove` keeps `SchedValidA`**, given `RqDomPrio` (every ready-queue member sits in its own (domain, priority)
queue; record source `SchedCoreA.inQ` through `SchedRelA`'s tcb prio/domain relation). -/
theorem replyRemove_schedValid (caller r : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ) (replyRemove (Z := Unit) caller r) (fun _ σ => SchedValidA σ) :=
  HT.mono (replyRemove_fia caller r) (fun _ h => ⟨FIA.ofValid h.1, h.2⟩) (fun _ _ h => h.toValid)

end Sched

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {AR : A → HwRootA → Prop}
  {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64}
  {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA}

/-- **The loop invariant plus `SchedValidA`** (`DelXA6` with F8 carried; the delete-hooks record does not state
`SchedValidA`: `JStage3TA` has no `schedValid` field, `JStage3TA.toJA` takes it as the separate input `schedValid`, so the
loop carries it alongside; contract §85, Architect ruling 03:53Z). -/
def DelXSVG {S : Type} (st : machine.Store S) [LawfulStore st] {A : Type} (Ag : Set U64) (AR : A → HwRootA → Prop)
    (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (J5 J7 : JSlotA S) :
    DelWA S A := fun s a σ G => DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G ∧ SchedValidA σ

/-- `DelXSVG` at `Ag = ∅`. -/
abbrev DelXSV {S : Type} (st : machine.Store S) [LawfulStore st] {A : Type} (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64)
    (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (J5 J7 : JSlotA S) :
    DelWA S A := DelXSVG st ∅ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7

variable {Ag : Set U64}

theorem DelXSVG.schedValid (h : DelXSVG st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) : SchedValidA σ := h.2

theorem DelXSVG.delXA6 (h : DelXSVG st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) :
    DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G := h.1

theorem DelXSVG.delXA (h : DelXSVG st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) :
    DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G := DelXA6G.toDelXA h.1

/-- The record is rebuilt from `DelXA6G` and a `SchedValidA` post-state fact (what the hook lemmas above supply). -/
theorem DelXSVG.mk' (h : DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) (v : SchedValidA σ) :
    DelXSVG st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G := ⟨h, v⟩

end

end

end Fl4ProofsA64.P3
