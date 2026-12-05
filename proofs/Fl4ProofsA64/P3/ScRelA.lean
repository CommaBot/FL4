/-
P3 (aarch64, A64-P3-MCS gen 1): **the scheduling-context relation `ScStateRelA`** and its placement `ScPlacedA`
(x86 `P3/ScRel`'s `ScRel1` / `ScRelW`, `P3/SchedRel`'s `SchedSpec.scs` and `SchedRel.scOut` / `scDisj`, ported).

FL4's AArch64 SC layout and refill ring are x86's (`layout.rs` `sc`: `PERIOD` 0, `CONSUMED` 8, `CORE` 16, `TCB` 24,
`REPLY` 32, `NTFN` 40, `BADGE` 48, `YIELD_FROM` 56, `SPORADIC` 64, `REFILL_MAX` 72, `REFILL_HEAD` 80, `REFILL_TAIL`
88, then 16-byte refills), and A64 P1's `Refill` (`RefillsWF`, `L.refills`) is the x86 text re-checked, so x86's
`ScRel1` / `ScRelW` port with these changes by hand:
* **objects named by `specPtr`**: an SC `c` is the spec's object at `scNameA m c` (= JointA's `scRenA m c`, the
  view's idle SC renamed to l4v's `idle_sc_ptr`; `scNameA_eq` in `P3/ScJoinA`), its TCB / notification / yield-from /
  reply words are `optRefS` (= JointA's `optRefA`, `specPtr`, 0 ↔ none);
* **the reply link** (new, ruling 21:07Z item 1): `sc_replies`' head is FL4's `REPLY` word (FL4 keeps the head of the
  reply stack in the SC and links the rest through the replies, `ipc.rs` `reply_push` / `reply_pop` /
  `reply_remove_tcb`, as l4v's `reply_push` conses onto `sc_replies` and `reply_pop` / `reply_remove_tcb` drop the
  head); the rest of the stack is the reply relation's (IPC line);
* `ScRelWA`'s idle clause takes the proposition "this is **some core's** idle SC" (`IdleScA m c`: `∃ k <
  numNodes, m.idleScOf k = specPtr c`; gen 2, ruling 21:31Z Q3: every core's idle SC, not only the view's) in place
  of x86's `sc.bv = σ.idleSc`.
Not related, as on x86: `sc_budget` (FL4 does not store it), FL4's `CORE` word (no spec counterpart: the spec state is
one core's view, `Ext/MultiCore` has no SC affinity).

* `ScRel1A s sc x n` (x86 `ScRel1`): the full relation of a configured SC (`RefillsWF`, header words, ring as list).
* `ScRelWA ii s sc x n` (x86 `ScRelW`): any SC of `C`, configured or not (`act`: the full relation when
  `REFILL_MAX ≠ 0`, the spec's `sc_active`).
* **`ScStateRelA C m s σ`** (x86 `SchedSpec.scs`): every SC of `C` is the spec's `.schedContext x n` at
  `scNameA m c`, related by `ScRelWA`. Self-contained (ruling 21:07Z): outside `JAtZA` / `XSetsA` until the
  coordinated join (handoff `a64p3mcs.md`).
* **`ScPlacedA th ksb C m σ`** (x86 `SchedRel.scOut` / `scDisj`, `ScTopCfg.ScPlaced`): the spec names of `C` are
  distinct (`inj`), the SC objects (`2 ^ (n + 7)` bytes, `ScObjA`) are pairwise disjoint (`disj`) and lie off every
  object of the typed heap `th` and off the kernel-state block (`out`). The SCs are not objects of `th` (JointA's
  `InDomA`; at boot `bootThA` has none), so placement is its own record, like the IPC line's `NPlaced` / `EPlaced`.
* `ScFootA C m σ` (x86 `KFoot`'s SC arm): the words of the related SC objects. **`ScStateRelA.frame`**: the relation
  survives any FL4 step that keeps those words and any spec step that keeps the SC objects;
  `ScPlacedA.th_out` / `.ks_out`: TCB, slot and kernel-block words are not SC words (so the CSpace / TCB leaves keep
  it). **`ScStateRelA.upd`**: writes inside one SC's object and its spec object replaced (same size) by a related
  one keep the relation and the placement.

No named premise. Imports only A64 P1 and `P3/StateRelA` (typed heap, `ksSizeA`, `specPtr`), **not `JointA`**, so
`JointA` can import it when `ScStateRelA` becomes a `JAtZA` field.
-/
import Fl4ProofsA64.P3.StateRelA
import Fl4ProofsA64.P1.Refill
import Fl4ProofsA64.P1.QueueInv
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-! ## Names -/

/-- **The spec name of an FL4 SC in the view of core `m.curCore`** (= JointA's `scRenA`, `ScJoinA.scNameA_eq`): that
core's idle SC is l4v's `idle_sc_ptr`, every other SC its `specPtr`. -/
def scNameA (m : Fl4SpecA64.McState) (p : U64) : Fl4SpecA64.ObjRef :=
  if specPtr p = m.idleScOf m.curCore then Fl4SpecA64.idleScPtr else specPtr p

/-- **`c` is the idle SC of one of the `numNodes` cores** (gen 2, ruling 21:31Z Q3; x86 `sc.bv = σ.idleSc`). -/
def IdleScA (m : Fl4SpecA64.McState) (c : U64) : Prop :=
  ∃ k, k < Fl4SpecA64.fl4A64Platform.numNodes ∧ m.idleScOf k = specPtr c

/-- The view's own idle SC is an idle SC (the view's core is online, `McState.WF`). -/
theorem IdleScA.of_view {m : Fl4SpecA64.McState} {c : U64}
    (hw : m.WF Fl4SpecA64.fl4A64Platform.numNodes) (h : specPtr c = m.idleScOf m.curCore) : IdleScA m c :=
  ⟨m.curCore, hw.curCore_lt, h.symm⟩

/-- An FL4 pointer word as an optional spec reference (= JointA's `optRefA`, `ScJoinA.optRefS_eq`; x86 `optRef`). -/
def optRefS (w : U64) : Option Fl4SpecA64.ObjRef := if w = 0#u64 then none else some (specPtr w)

theorem optRefS_zero : optRefS 0#u64 = none := by simp [optRefS]

theorem optRefS_ne {w : U64} (h : w ≠ 0#u64) : optRefS w = some (specPtr w) := by simp [optRefS, h]

section
variable {S : Type _} (st : machine.Store S) [L : LawfulStore st]

/-- Word `K` of the SC at `sc` (x86 `scW`). -/
def scWA (sc K : U64) : U64 := core.num.U64.wrapping_add sc K

/-- FL4's refill as the spec's (x86 `toRefill`). -/
def toRefillA (r : sporadic.Refill) : Fl4SpecA64.Refill := ⟨r.time.bv, r.amount.bv⟩

/-- The words of the SC at `sc` the relation reads (x86 `ScIn`). -/
def ScInA (s : S) (sc a : U64) : Prop := sc.val ≤ a.val ∧ a.val < sc.val + 96 + 16 * (L.rmax s sc).val

/-- The words of the SC object at `sc` of the spec's size `n` (`2 ^ (n + 7)` bytes, l4v `obj_bits`; x86 `ScObj`). -/
def ScObjA (sc : U64) (n : Nat) (a : U64) : Prop :=
  sc.val ≤ a.val ∧ a.val < sc.val + 2 ^ (n + Fl4SpecA64.minSchedContextBits)

/-- **The SC at `sc` and the spec's `.schedContext x n`** (x86 `ScRel1`, + `reply`). -/
structure ScRel1A (s : S) (sc : U64) (x : Fl4SpecA64.SchedContext) (n : Nat) : Prop where
  wf : RefillsWF st s sc (n + Fl4SpecA64.minSchedContextBits)
  period : x.scPeriod = (L.rperiod s sc).bv
  consumed : x.scConsumed = (L.mem s (scWA sc 8#u64)).bv
  tcb : x.scTcb = optRefS (L.mem s (scWA sc 24#u64))
  reply : x.scReplies.head? = optRefS (L.mem s (scWA sc 32#u64))
  ntfn : x.scNtfn = optRefS (L.mem s (scWA sc 40#u64))
  badge : x.scBadge = (L.mem s (scWA sc 48#u64)).bv
  yieldFrom : x.scYieldFrom = optRefS (L.mem s (scWA sc 56#u64))
  sporadic : x.scSporadic = decide (L.mem s (scWA sc 64#u64) ≠ 0#u64)
  max : (L.rmax s sc).val = x.scRefillMax
  refills : x.scRefills = (L.refills s sc).map toRefillA

/-- **The relation of any SC** (x86 `ScRelW`, + `reply`): the header words, the object placed, `spor` (a sporadic SC
is active), the idle SC (`ii`: it is some core's idle SC, `IdleScA`) configured, and the full `ScRel1A` when active. -/
structure ScRelWA (ii : Prop) (s : S) (sc : U64) (x : Fl4SpecA64.SchedContext) (n : Nat) : Prop where
  pl : Placed sc (n + Fl4SpecA64.minSchedContextBits)
  period : x.scPeriod = (L.rperiod s sc).bv
  consumed : x.scConsumed = (L.mem s (scWA sc 8#u64)).bv
  tcb : x.scTcb = optRefS (L.mem s (scWA sc 24#u64))
  reply : x.scReplies.head? = optRefS (L.mem s (scWA sc 32#u64))
  ntfn : x.scNtfn = optRefS (L.mem s (scWA sc 40#u64))
  badge : x.scBadge = (L.mem s (scWA sc 48#u64)).bv
  yieldFrom : x.scYieldFrom = optRefS (L.mem s (scWA sc 56#u64))
  sporadic : x.scSporadic = decide (L.mem s (scWA sc 64#u64) ≠ 0#u64)
  spor : L.mem s (scWA sc 64#u64) ≠ 0#u64 → (L.rmax s sc).val ≠ 0
  idle : ii → (L.rmax s sc).val ≠ 0
  max : (L.rmax s sc).val = x.scRefillMax
  act : (L.rmax s sc).val ≠ 0 → ScRel1A st s sc x n

end

/-! ## The one-object relation (x86 `ScRel`, ported) -/

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

theorem scWA_val {sc K : U64} (h : sc.val + K.val < 2 ^ 64) : (scWA sc K).val = sc.val + K.val := by
  simp [scWA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

theorem maxA_eqS (sc : U64) : maxA sc = scWA sc 72#u64 := by unfold maxA scWA layout.sc.REFILL_MAX; rfl
theorem headA_eqS (sc : U64) : headA sc = scWA sc 80#u64 := by unfold headA scWA layout.sc.REFILL_HEAD; rfl
theorem tailA_eqS (sc : U64) : tailA sc = scWA sc 88#u64 := by unfold tailA scWA layout.sc.REFILL_TAIL; rfl
theorem periodA_eqS (sc : U64) : periodA sc = scWA sc 0#u64 := by unfold periodA scWA layout.sc.PERIOD; rfl

theorem ScRel1A.rmax_ne0 {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat} (h : ScRel1A st s sc x n) :
    (L.rmax s sc).val ≠ 0 := by
  have := h.wf.min_le; simp at this; omega

/-- Facts about the placement of a related SC (x86 `ScRel1.bounds`). -/
theorem ScRel1A.bounds {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat} (h : ScRel1A st s sc x n) :
    sc.val % 8 = 0 ∧ 2 ≤ (L.rmax s sc).val ∧ sc.val + 96 + 16 * (L.rmax s sc).val ≤ 2 ^ 64 := by
  obtain ⟨h8, hm, hfit⟩ := h.wf.bounds
  have := h.wf.min_le; simp at this
  exact ⟨h8, this, by omega⟩

/-- A configured SC's relation is the weak one (x86 `ScRel1.toW`). -/
theorem ScRel1A.toW {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat} (h : ScRel1A st s sc x n) :
    ScRelWA st ii s sc x n :=
  ⟨h.wf.placed, h.period, h.consumed, h.tcb, h.reply, h.ntfn, h.badge, h.yieldFrom, h.sporadic,
    fun _ => h.rmax_ne0, fun _ => h.rmax_ne0, h.max, fun _ => h⟩

/-- An active SC (`sc_active`): the full relation (x86 `ScRelW.strong`). -/
theorem ScRelWA.strong {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (ha : Fl4SpecA64.scActive x = true) : ScRel1A st s sc x n :=
  h.act (by rw [h.max]; intro e; simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc, e] at ha)

theorem ScRelWA.active_of_rmax {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (hr : (L.rmax s sc).val ≠ 0) : Fl4SpecA64.scActive x = true := by
  unfold Fl4SpecA64.scActive Fl4SpecA64.activeSc; rw [← h.max]; simp; omega

/-- (x86 `ScRelW.bounds`) -/
theorem ScRelWA.bounds {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) :
    sc.val % 8 = 0 ∧ 96 + 16 * (L.rmax s sc).val ≤ 2 ^ (n + Fl4SpecA64.minSchedContextBits) ∧
      sc.val + 96 + 16 * (L.rmax s sc).val ≤ 2 ^ 64 := by
  by_cases h0 : (L.rmax s sc).val = 0
  · have h7 : 2 ^ 7 ≤ 2 ^ (n + Fl4SpecA64.minSchedContextBits) :=
      Nat.pow_le_pow_right (by norm_num) (by simp [Fl4SpecA64.minSchedContextBits])
    have hfit := h.pl.fits
    have hal := h.pl.align
    have hd : 8 ∣ 2 ^ (n + Fl4SpecA64.minSchedContextBits) := by
      have : 2 ^ (n + Fl4SpecA64.minSchedContextBits) = 2 ^ 3 * 2 ^ (n + Fl4SpecA64.minSchedContextBits - 3) := by
        rw [← Nat.pow_add]; congr 1; simp [Fl4SpecA64.minSchedContextBits]; omega
      rw [this]; exact Dvd.dvd.mul_right (by norm_num) _
    refine ⟨?_, by rw [h0]; omega, by rw [h0]; omega⟩
    rw [← Nat.mod_mod_of_dvd sc.val hd, hal]
  · obtain ⟨h8, hm, hfit⟩ := (h.act h0).wf.bounds
    exact ⟨h8, hm, by omega⟩

/-- A header word (offset `K < 96`, a multiple of 8): aligned and read by the relation (x86 `ScRelW.hdr`). -/
theorem ScRelWA.hdr {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) {K : U64} (hK : K.val < 96) (hK8 : K.val % 8 = 0) :
    Aligned (scWA sc K) ∧ ScInA st s sc (scWA sc K) := by
  obtain ⟨h8, h2, hfit⟩ := h.bounds
  have hv := scWA_val (sc := sc) (K := K) (by omega)
  exact ⟨by unfold Aligned; rw [hv]; omega, by unfold ScInA; rw [hv]; omega⟩

/-- The words the relation reads lie in the object (x86 `ScRelW.in_obj`). -/
theorem ScRelWA.in_obj {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) {a : U64} (ha : ScInA st s sc a) : ScObjA sc n a := by
  obtain ⟨h8, hm, hfit⟩ := h.bounds
  unfold ScInA at ha; exact ⟨ha.1, by omega⟩

/-- Memory that agrees on the words of the SC at `sc` (x86 `ScAgree`). -/
def ScAgreeA (st : machine.Store S) [L : LawfulStore st] (s s' : S) (sc : U64) : Prop :=
  ∀ a, Aligned a → ScInA st s sc a → L.mem s' a = L.mem s a

/-- Frame the ring and unchanged header words when the core, badge and
sporadic flag may be rewritten. -/
theorem ScRel1A.cfgWords {s s' : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat} (h : ScRel1A st s sc x n)
    (ha : ∀ a, Aligned a → ScInA st s sc a → a.val ≠ sc.val + 16 → a.val ≠ sc.val + 48 →
      a.val ≠ sc.val + 64 → L.mem s' a = L.mem s a) (badge : Fl4SpecA64.Word64) (sporadic : Bool)
    (hb : badge = (L.mem s' (scWA sc 48#u64)).bv)
    (hs : sporadic = decide (L.mem s' (scWA sc 64#u64) ≠ 0#u64)) :
    ScRel1A st s' sc { x with scBadge := badge, scSporadic := sporadic } n := by
  obtain ⟨h8, h2, hfit⟩ := h.bounds
  have hw : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 16 → K.val ≠ 48 → K.val ≠ 64 →
      L.mem s' (scWA sc K) = L.mem s (scWA sc K) := by
    intro K h1 h2 h16 h48 h64
    have hA := (h.toW (ii := True)).hdr h1 h2
    apply ha _ hA.1 hA.2 <;> rw [scWA_val (by omega)] <;> omega
  have em : L.rmax s' sc = L.rmax s sc := by
    simp only [LawfulStore.rmax, maxA_eqS]; exact hw _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have eh : L.rhead s' sc = L.rhead s sc := by
    simp only [LawfulStore.rhead, headA_eqS]; exact hw _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have et : L.rtail s' sc = L.rtail s sc := by
    simp only [LawfulStore.rtail, tailA_eqS]; exact hw _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have ep : L.rperiod s' sc = L.rperiod s sc := by
    simp only [LawfulStore.rperiod, periodA_eqS]; exact hw _ (by simp) (by simp) (by simp) (by simp) (by simp)
  have hW' : RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) :=
    h.wf.of_hdr em (by rw [eh]; exact h.wf.head_lt) (by rw [et]; exact h.wf.tail_lt)
  have hsz : L.size s' sc = L.size s sc := by simp only [LawfulStore.size, em, eh, et]
  have hrf : ∀ k, L.rf s' sc k = L.rf s sc k := by
    intro k
    have hix : L.ix s' sc k = L.ix s sc k := by simp only [LawfulStore.ix, em, eh]
    have hk := h.wf.ix_lt k
    obtain ⟨-, -, -, -, -, hin⟩ := h.wf.inside
    obtain ⟨h1, h2', h3⟩ := hin _ hk
    unfold LawfulStore.rf LawfulStore.refill
    rw [hix, ha _ (by unfold Aligned; rw [h1]; omega) (by unfold ScInA; rw [h1]; omega)
        (by rw [h1]; omega) (by rw [h1]; omega) (by rw [h1]; omega),
      ha _ (by unfold Aligned; rw [h2']; omega) (by unfold ScInA; rw [h2']; omega)
        (by rw [h2']; omega) (by rw [h2']; omega) (by rw [h2']; omega)]
  have hrs : L.refills s' sc = L.refills s sc := by
    simp only [LawfulStore.refills, hsz]
    exact List.map_congr_left (fun k _ => hrf k)
  exact ⟨hW', by rw [ep]; exact h.period, by rw [hw _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h.consumed,
    by rw [hw _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h.tcb, by rw [hw _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h.reply,
    by rw [hw _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h.ntfn,
    hb, by rw [hw _ (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h.yieldFrom,
    hs, by rw [em]; exact h.max, by rw [hrs]; exact h.refills⟩

/-- The full relation only reads `ScInA` (x86 `ScRel1.agree`). -/
theorem ScRel1A.agree {s s' : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat} (h : ScRel1A st s sc x n)
    (ha : ScAgreeA st s s' sc) : ScRel1A st s' sc x n := by
  have h8 := h.toW (ii := True)
  have b := h8.hdr (K := 48#u64) (by simp) (by simp)
  have q := h8.hdr (K := 64#u64) (by simp) (by simp)
  have r := h.cfgWords (fun a ha' hA _ _ _ => ha a ha' hA) x.scBadge x.scSporadic
    (by rw [ha _ b.1 b.2]; exact h.badge)
    (by rw [ha _ q.1 q.2]; exact h.sporadic)
  cases x
  exact r

/-- The weak relation only reads `ScInA` (x86 `ScRelW.agree`). -/
theorem ScRelWA.agree {ii : Prop} {s s' : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (ha : ScAgreeA st s s' sc) : ScRelWA st ii s' sc x n := by
  have hw : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → L.mem s' (scWA sc K) = L.mem s (scWA sc K) :=
    fun K h1 h2 => ha _ (h.hdr h1 h2).1 (h.hdr h1 h2).2
  have em : L.rmax s' sc = L.rmax s sc := by
    simp only [LawfulStore.rmax, maxA_eqS]; exact hw _ (by simp) (by simp)
  have ep : L.rperiod s' sc = L.rperiod s sc := by
    simp only [LawfulStore.rperiod, periodA_eqS]; exact hw _ (by simp) (by simp)
  exact ⟨h.pl, by rw [ep]; exact h.period, by rw [hw _ (by simp) (by simp)]; exact h.consumed,
    by rw [hw _ (by simp) (by simp)]; exact h.tcb, by rw [hw _ (by simp) (by simp)]; exact h.reply,
    by rw [hw _ (by simp) (by simp)]; exact h.ntfn,
    by rw [hw _ (by simp) (by simp)]; exact h.badge, by rw [hw _ (by simp) (by simp)]; exact h.yieldFrom,
    by rw [hw _ (by simp) (by simp)]; exact h.sporadic,
    fun h0 => by rw [em]; exact h.spor (by rwa [hw _ (by simp) (by simp)] at h0),
    fun h0 => by rw [em]; exact h.idle h0, by rw [em]; exact h.max,
    fun h0 => (h.act (by rwa [em] at h0)).agree ha⟩

/-- **After a ring step** (x86 `ScRel1.ring`): the header words below the ring indices kept and the ring well formed,
the relation holds of the SC with FL4's new refills. -/
theorem ScRel1A.ring {s s' : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat} (h : ScRel1A st s sc x n)
    (hW : RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits))
    (hw : ∀ K : U64, K.val < 80 → K.val % 8 = 0 → L.mem s' (scWA sc K) = L.mem s (scWA sc K)) :
    ScRel1A st s' sc { x with scRefills := (L.refills s' sc).map toRefillA } n := by
  have ep : L.rperiod s' sc = L.rperiod s sc := by
    simp only [LawfulStore.rperiod, periodA_eqS]; exact hw _ (by simp) (by simp)
  have em : L.rmax s' sc = L.rmax s sc := by
    simp only [LawfulStore.rmax, maxA_eqS]; exact hw _ (by simp) (by simp)
  exact ⟨hW, by rw [ep]; exact h.period, by rw [hw _ (by simp) (by simp)]; exact h.consumed,
    by rw [hw _ (by simp) (by simp)]; exact h.tcb, by rw [hw _ (by simp) (by simp)]; exact h.reply,
    by rw [hw _ (by simp) (by simp)]; exact h.ntfn,
    by rw [hw _ (by simp) (by simp)]; exact h.badge, by rw [hw _ (by simp) (by simp)]; exact h.yieldFrom,
    by rw [hw _ (by simp) (by simp)]; exact h.sporadic, by rw [em]; exact h.max, rfl⟩

/-- **Writing the `CONSUMED` word** (x86 `SchedRel.set_sc_consumed`'s SC part, `ScRelW.wr_hdr` at `K = 8`). -/
theorem ScRelWA.set_consumed {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (v : U64) :
    ScRelWA st ii (L.wr s (scWA sc 8#u64) v) sc { x with scConsumed := v.bv } n ∧
      WritesIn st s (L.wr s (scWA sc 8#u64) v) (ScObjA sc n) := by
  obtain ⟨h8, h2, hfit⟩ := h.bounds
  have ha := h.hdr (K := 8#u64) (by simp) (by simp)
  have hv8 : (scWA sc 8#u64).val = sc.val + 8 := by
    have := scWA_val (sc := sc) (K := 8#u64) (by simp; omega); simpa using this
  set s' := L.wr s (scWA sc 8#u64) v
  have hw : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 8 → L.mem s' (scWA sc K) = L.mem s (scWA sc K) := by
    intro K h1 h2 h3
    refine L.mem_wr_ne ha.1 (h.hdr h1 h2).1 ?_
    rw [hv8, scWA_val (sc := sc) (K := K) (by omega)]; omega
  have hww : WritesIn st s s' (ScObjA sc n) :=
    (writesIn_wr ha.1).mono fun b e => by subst e; exact h.in_obj ha.2
  have em : L.rmax s' sc = L.rmax s sc := by
    simp only [LawfulStore.rmax, maxA_eqS]; exact hw _ (by simp) (by simp) (by simp)
  have ep : L.rperiod s' sc = L.rperiod s sc := by
    simp only [LawfulStore.rperiod, periodA_eqS]; exact hw _ (by simp) (by simp) (by simp)
  have eh : L.rhead s' sc = L.rhead s sc := by
    simp only [LawfulStore.rhead, headA_eqS]; exact hw _ (by simp) (by simp) (by simp)
  have et : L.rtail s' sc = L.rtail s sc := by
    simp only [LawfulStore.rtail, tailA_eqS]; exact hw _ (by simp) (by simp) (by simp)
  have e8 : L.mem s' (scWA sc 8#u64) = v := L.mem_wr_same ha.1
  refine ⟨⟨h.pl, by rw [ep]; exact h.period, by rw [e8], by rw [hw _ (by simp) (by simp) (by simp)]; exact h.tcb,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.reply, by rw [hw _ (by simp) (by simp) (by simp)]; exact h.ntfn,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.badge,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.yieldFrom,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.sporadic,
    fun h0 => by rw [em]; exact h.spor (by rwa [hw _ (by simp) (by simp) (by simp)] at h0),
    fun h0 => by rw [em]; exact h.idle h0, by rw [em]; exact h.max, fun h0 => ?_⟩, hww⟩
  have h1 := h.act (by rwa [em] at h0)
  have hW' : RefillsWF st s' sc (n + Fl4SpecA64.minSchedContextBits) :=
    h1.wf.of_hdr em (by rw [eh]; exact h1.wf.head_lt) (by rw [et]; exact h1.wf.tail_lt)
  have hrs : L.refills s' sc = L.refills s sc := by
    obtain ⟨-, -, -, -, -, hin⟩ := h1.wf.inside
    have hsz : L.size s' sc = L.size s sc := by simp only [LawfulStore.size, em, eh, et]
    simp only [LawfulStore.refills, hsz]
    refine List.map_congr_left (fun k _ => ?_)
    have hix : L.ix s' sc k = L.ix s sc k := by simp only [LawfulStore.ix, em, eh]
    obtain ⟨g1, g2, g3⟩ := hin _ (h1.wf.ix_lt k)
    unfold LawfulStore.rf LawfulStore.refill
    rw [hix, L.mem_wr_ne ha.1 (by unfold Aligned; rw [g1]; omega) (by rw [g1, hv8]; omega),
      L.mem_wr_ne ha.1 (by unfold Aligned; rw [g2]; omega) (by rw [g2, hv8]; omega)]
  exact ⟨hW', by rw [ep]; exact h.period, by rw [e8], by rw [hw _ (by simp) (by simp) (by simp)]; exact h.tcb,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.reply, by rw [hw _ (by simp) (by simp) (by simp)]; exact h.ntfn,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.badge,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.yieldFrom,
    by rw [hw _ (by simp) (by simp) (by simp)]; exact h.sporadic, by rw [em]; exact h.max,
    by rw [hrs]; exact h1.refills⟩

end

/-! ## The state relation and its placement -/

section
variable {S : Type _} (st : machine.Store S) [L : LawfulStore st]

/-- **The scheduling-context relation** (module docstring; x86 `SchedSpec.scs`). -/
structure ScStateRelA (C : Set U64) (m : Fl4SpecA64.McState) (s : S) (σ : Fl4SpecA64.State Unit) : Prop where
  sc : ∀ c ∈ C, ∃ x n, σ.kheap (scNameA m c) = some (.schedContext x n) ∧
    ScRelWA st (IdleScA m c) s c x n

end

/-- **The placement of the SCs** (module docstring; x86 `SchedRel.scOut` / `scDisj`). -/
structure ScPlacedA (th : TypedHeapA) (ksb : U64) (C : Set U64) (m : Fl4SpecA64.McState)
    (σ : Fl4SpecA64.State Unit) : Prop where
  /-- Distinct SCs have distinct spec names (JointA's `SchedRelA.scOff` with `scRenA_inj`). -/
  inj : ∀ c ∈ C, ∀ c' ∈ C, scNameA m c = scNameA m c' → c = c'
  /-- Distinct SC objects do not overlap (x86 `scDisj`). -/
  disj : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x n x' n', σ.kheap (scNameA m c) = some (.schedContext x n) →
    σ.kheap (scNameA m c') = some (.schedContext x' n') → ∀ a, ScObjA c n a → ¬ ScObjA c' n' a
  /-- An SC object lies off every object of `th` and off the kernel-state block (x86 `scOut`). -/
  out : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) → ∀ a, ScObjA c n a →
    (∀ p k, th p = some k → a.val < p.val ∨ p.val + k.size ≤ a.val) ∧
    (a.val < ksb.val ∨ ksb.val + ksSizeA ≤ a.val)

/-- **The SC footprint** (x86 `KFoot`'s SC arm): the words of the related SC objects. -/
def ScFootA (C : Set U64) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (a : U64) : Prop :=
  ∃ c ∈ C, ∃ x n, σ.kheap (scNameA m c) = some (.schedContext x n) ∧ ScObjA c n a

/-- The state with object `o` at `p` (x86 `updK`). -/
def updKSc (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (o : Fl4SpecA64.KernelObject) :
    Fl4SpecA64.State Unit :=
  { σ with kheap := Function.update σ.kheap p (some o) }

@[simp] theorem updKSc_kheap (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (o : Fl4SpecA64.KernelObject) :
    (updKSc σ p o).kheap = Function.update σ.kheap p (some o) := rfl

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]

/-- **The frame of the SC relation**: an FL4 step that keeps the SC words and a spec step that keeps the SC objects
keep it. -/
theorem ScStateRelA.frame {C : Set U64} {m : Fl4SpecA64.McState} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) (hm : ∀ a, Aligned a → ScFootA C m σ a → L.mem s' a = L.mem s a)
    (hk : ∀ c ∈ C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c)) : ScStateRelA st C m s' σ' := by
  refine ⟨fun c hc => ?_⟩
  obtain ⟨x, n, hkx, hx⟩ := h.sc c hc
  exact ⟨x, n, by rw [hk c hc]; exact hkx, hx.agree fun a ha hin => hm a ha ⟨c, hc, x, n, hkx, hx.in_obj hin⟩⟩

/-- The frame, from a write set off the SC footprint. -/
theorem ScStateRelA.frameW {C : Set U64} {m : Fl4SpecA64.McState} {s s' : S} {σ σ' : Fl4SpecA64.State Unit}
    (h : ScStateRelA st C m s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ ScFootA C m σ a)
    (hk : ∀ c ∈ C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c)) : ScStateRelA st C m s' σ' :=
  h.frame (fun a ha hf => hw.mem_eq ha fun hw' => hW a hw' hf) hk

/-- The placement only reads the SC objects' sizes. -/
theorem ScPlacedA.of_kheap {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState}
    {σ σ' : Fl4SpecA64.State Unit} (P : ScPlacedA th ksb C m σ)
    (hk : ∀ c ∈ C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c)) : ScPlacedA th ksb C m σ' :=
  ⟨P.inj, fun c hc c' hc' hne x n x' n' h1 h2 => P.disj c hc c' hc' hne x n x' n' (by rw [← hk c hc]; exact h1)
    (by rw [← hk c' hc']; exact h2),
    fun c hc x n h1 => P.out c hc x n (by rw [← hk c hc]; exact h1)⟩

/-- The footprint only reads the SC objects' sizes. -/
theorem ScFootA.of_kheap {C : Set U64} {m : Fl4SpecA64.McState} {σ σ' : Fl4SpecA64.State Unit} {a : U64}
    (h : ScFootA C m σ a) (hk : ∀ c ∈ C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c)) : ScFootA C m σ' a := by
  obtain ⟨c, hc, x, n, h1, h2⟩ := h
  exact ⟨c, hc, x, n, by rw [hk c hc]; exact h1, h2⟩

/-- **An SC word is off every object of `th`** (so off every TCB and every CNode slot). -/
theorem ScPlacedA.th_out {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState}
    {σ : Fl4SpecA64.State Unit} (P : ScPlacedA th ksb C m σ) {a : U64} (ha : ScFootA C m σ a) {p : U64}
    {k : ObjKindA} (hp : th p = some k) : a.val < p.val ∨ p.val + k.size ≤ a.val := by
  obtain ⟨c, hc, x, n, h1, h2⟩ := ha
  exact (P.out c hc x n h1 a h2).1 p k hp

/-- **An SC word is off the kernel-state block** (so off every node word). -/
theorem ScPlacedA.ks_out {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState}
    {σ : Fl4SpecA64.State Unit} (P : ScPlacedA th ksb C m σ) {a : U64} (ha : ScFootA C m σ a) :
    a.val < ksb.val ∨ ksb.val + ksSizeA ≤ a.val := by
  obtain ⟨c, hc, x, n, h1, h2⟩ := ha
  exact (P.out c hc x n h1 a h2).2

/-- **One SC updated** (x86 `SchedRel.sc_updateW`'s SC part): FL4 writes inside the object of `c ∈ C` only, the
spec's object at `scNameA m c` is replaced by one of the same size related to the new state; the relation and the
placement hold after. -/
theorem ScStateRelA.upd {th : TypedHeapA} {ksb : U64} {C : Set U64} {m : Fl4SpecA64.McState} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (h : ScStateRelA st C m s σ) (P : ScPlacedA th ksb C m σ) {c : U64} (hc : c ∈ C)
    {x x' : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m c) = some (.schedContext x n))
    (hw : WritesIn st s s' (ScObjA c n)) (hx' : ScRelWA st (IdleScA m c) s' c x' n) :
    ScStateRelA st C m s' (updKSc σ (scNameA m c) (.schedContext x' n)) ∧
      ScPlacedA th ksb C m (updKSc σ (scNameA m c) (.schedContext x' n)) := by
  have hne : ∀ c' ∈ C, c' ≠ c → scNameA m c' ≠ scNameA m c := fun c' hc' h1 e => h1 (P.inj c' hc' c hc e)
  have hkk : ∀ c' ∈ C, (updKSc σ (scNameA m c) (.schedContext x' n)).kheap (scNameA m c') =
      if c' = c then some (.schedContext x' n) else σ.kheap (scNameA m c') := by
    intro c' hc'
    by_cases e : c' = c
    · subst e; simp
    · rw [if_neg e]; simp [Function.update_of_ne (hne c' hc' e)]
  refine ⟨⟨fun c' hc' => ?_⟩, ⟨P.inj, fun c1 h1 c2 h2 h12 y1 n1 y2 n2 k1 k2 a a1 a2 => ?_,
    fun c1 h1 y1 n1 k1 a a1 => ?_⟩⟩
  · rw [hkk c' hc']
    by_cases e : c' = c
    · subst e; rw [if_pos rfl]; exact ⟨x', n, rfl, hx'⟩
    · rw [if_neg e]
      obtain ⟨y, n', hky, hy⟩ := h.sc c' hc'
      refine ⟨y, n', hky, hy.agree fun a ha hin => hw.mem_eq ha fun hc0 => ?_⟩
      exact P.disj c' hc' c hc e y n' x n hky hk a (hy.in_obj hin) hc0
  · have back : ∀ c0 ∈ C, ∀ y0 n0, (updKSc σ (scNameA m c) (.schedContext x' n)).kheap (scNameA m c0) =
        some (.schedContext y0 n0) → ∃ z, σ.kheap (scNameA m c0) = some (.schedContext z n0) := by
      intro c0 hc0 y0 n0 hk0
      rw [hkk c0 hc0] at hk0
      by_cases e : c0 = c
      · subst e; rw [if_pos rfl] at hk0; cases hk0; exact ⟨x, hk⟩
      · rw [if_neg e] at hk0; exact ⟨y0, hk0⟩
    obtain ⟨z1, g1⟩ := back c1 h1 y1 n1 k1
    obtain ⟨z2, g2⟩ := back c2 h2 y2 n2 k2
    exact P.disj c1 h1 c2 h2 h12 z1 n1 z2 n2 g1 g2 a a1 a2
  · rw [hkk c1 h1] at k1
    by_cases e : c1 = c
    · subst e; rw [if_pos rfl] at k1; cases k1; exact P.out c1 h1 x n hk a a1
    · rw [if_neg e] at k1; exact P.out c1 h1 y1 n1 k1 a a1

end

end

end Fl4ProofsA64.P3.Sched
