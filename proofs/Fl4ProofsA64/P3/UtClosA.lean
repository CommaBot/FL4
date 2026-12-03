/-
P3 (aarch64, A64-P3 Untyped `UtDropA`, closure producers; Architect 00:06Z freeze): **the closure premises of
`UtDropA`'s field lemmas from A64 P1's `DropOK`** (QueueHeapDrop) and the unified record's facts.

* `utD_memA`: the removed spec addresses of a region `[p, p + 2^sb)` are exactly the region's.
* `utD_bridgeA`: on the heap's objects, "removed" is P1's `RegionD`.
* The producers: SC links, queues, replies, yields, endpoints / notifications, the current core's objects, the
  interrupt CNodes.

Premises of this module:
* **[J] `UtIpcHeapA`**: the IPC ghosts' endpoints, notifications and replies are P1 heap objects of those kinds.
  The record has no such field (`JStage3A` places them only in the typed heap).
* The kind-`tcb` / `sc` sets of the record: `Z.T = H.tcbs`, `Z.C = H.scs` (`JEntA`).
Other cores' current and idle objects are not produced here (closure items B [S] and C). New lemmas only.
-/
import Fl4ProofsA64.P3.UtDropA
import Fl4ProofsA64.P1.MdbLive
import Fl4ProofsA64.P1.MdbFrC
import Fl4ProofsA64.P1.QueueDecUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The removed spec addresses of a region -/

/-- The spec addresses spec `deleteObjects` removes for the region at `p` of size `2^sb`. -/
def utDA (p : U64) (sb : Nat) : Set Fl4SpecA64.ObjRef := {x | specPtr p ≤ x ∧ x ≤ specPtr p + 2 ^ sb - 1}

theorem utD_memA {p : U64} {sb : Nat} (hsb : sb < 64) (hp : p.val + 2 ^ sb ≤ 2 ^ 64)
    (hsp : (specPtr p).toNat + 2 ^ sb ≤ 2 ^ 64) (q : U64) :
    specPtr q ∈ utDA p sb ↔ p.val ≤ q.val ∧ q.val < p.val + 2 ^ sb := by
  have h1 : 1 ≤ 2 ^ sb := Nat.one_le_two_pow
  have hlt : 2 ^ sb < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hsb
  have hpow : (2 ^ sb : BitVec 64).toNat = 2 ^ sb := by
    rw [BitVec.toNat_pow, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hlt]
  have htop : (specPtr p + 2 ^ sb - 1).toNat = (specPtr p).toNat + 2 ^ sb - 1 := by
    have e : specPtr p + 2 ^ sb - 1 = specPtr p + (2 ^ sb - 1) := by bv_omega
    have h2 : (2 ^ sb - 1 : BitVec 64).toNat = 2 ^ sb - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hpow]; exact h1), hpow]
      rfl
    rw [e, BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
    omega
  have hq : q.val < 2 ^ 64 := q.bv.isLt
  have hpl : p.val < 2 ^ 64 := p.bv.isLt
  have hsq : (specPtr q).toNat = ((specPtr p).toNat + (q.val + 2 ^ 64 - p.val)) % 2 ^ 64 := by
    have e : specPtr q = specPtr p + (q.bv - p.bv) := by unfold specPtr; bv_omega
    rw [e, BitVec.toNat_add, BitVec.toNat_sub]
    have e1 : q.bv.toNat = q.val := rfl
    have e2 : p.bv.toNat = p.val := rfl
    rw [e1, e2, Nat.add_mod_mod]
    congr 2
    omega
  have hs : (specPtr p).toNat < 2 ^ 64 := (specPtr p).isLt
  show specPtr p ≤ specPtr q ∧ specPtr q ≤ specPtr p + 2 ^ sb - 1 ↔ _
  rw [BitVec.le_def, BitVec.le_def, htop, hsq]
  by_cases h : p.val ≤ q.val
  · have e : ((specPtr p).toNat + (q.val + 2 ^ 64 - p.val)) % 2 ^ 64 =
        ((specPtr p).toNat + (q.val - p.val)) % 2 ^ 64 := by
      rw [show (specPtr p).toNat + (q.val + 2 ^ 64 - p.val) = (specPtr p).toNat + (q.val - p.val) + 2 ^ 64 by omega,
        Nat.add_mod_right]
    rw [e]
    by_cases hw : (specPtr p).toNat + (q.val - p.val) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · by_cases hw : (specPtr p).toNat + (q.val + 2 ^ 64 - p.val) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- **On heap objects, removed is `RegionD`.** `hin`: objects meeting the region lie in it (`UtRV.rin`). -/
theorem utD_bridgeA {H : Heap} {p : U64} {sb : Nat} (hsb : sb < 64) (hp : p.val + 2 ^ sb ≤ 2 ^ 64)
    (hsp : (specPtr p).toNat + 2 ^ sb ≤ 2 ^ 64) (hin : RegionIn H p.val (p.val + 2 ^ sb)) :
    ∀ q k, H q = some k → (specPtr q ∈ utDA p sb ↔ RegionD H p.val (p.val + 2 ^ sb) q) := by
  intro q k hq
  have hk : 1 ≤ 2 ^ k.bits := Nat.one_le_two_pow
  have hR : RegionD H p.val (p.val + 2 ^ sb) q ↔ MeetsR p.val (p.val + 2 ^ sb) q.val (q.val + 2 ^ k.bits) := by
    unfold RegionD
    rw [hq]
    rfl
  rw [utD_memA hsb hp hsp q, hR]
  constructor
  · intro h
    unfold MeetsR
    omega
  · intro h
    obtain ⟨h1, h2⟩ := hin q k hq h
    omega

/-! ## The IPC ghosts in the heap -/

/-- **[J]** The IPC ghosts' objects are P1 heap objects of their kinds. -/
structure UtIpcHeapA (H : Heap) (N E Rp : Set U64) : Prop where
  ntfn : ∀ n ∈ N, H n = some .ntfn
  ep : ∀ e ∈ E, H e = some .ep
  reply : ∀ r ∈ Rp, H r = some .reply

theorem ut_even_maskA {w : U64} (h : w.val % 2 = 0) : w &&& ~~~1#u64 = w ∧ headBit w = false := by
  have h0 : w.bv &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    exact h
  constructor
  · apply UScalar.eq_of_val_eq
    have : (w &&& ~~~1#u64).bv = w.bv := by
      change w.bv &&& ~~~(1#64) = w.bv
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun z : BitVec 64 => z.getLsbD i) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
      by_cases h1 : (1#64).getLsbD i = true
      · rw [h1] at hb ⊢
        simp only [Bool.and_true] at hb
        simp [hb]
      · simp only [Bool.not_eq_true] at h1
        rw [h1]
        simp [hi]
    exact congrArg BitVec.toNat this
  · unfold headBit
    have : (w &&& 1#u64) = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have : (w &&& 1#u64).bv = 0#64 := by
        rw [UScalar.bv_and]
        exact h0
      exact congrArg BitVec.toNat this
    rw [this]
    rfl

/-! ## The producers -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {H : Heap} {R : U64 → Prop} {Cs : Set U64} {s : S} {D : Set Fl4SpecA64.ObjRef}

/-- A heap object not removed in the spec is not dropped from the heap, and conversely. -/
abbrev UtBrA (H : Heap) (R : U64 → Prop) (D : Set Fl4SpecA64.ObjRef) : Prop :=
  ∀ q k, H q = some k → (specPtr q ∈ D ↔ R q)

theorem ut_keptA {q : U64} {k : HKind} (hbr : UtBrA H R D) (hq : H q = some k) (h : ¬ R q) : specPtr q ∉ D :=
  fun hd => h ((hbr q k hq).1 hd)

theorem ut_keptRefA {x : U64} {k : HKind} (hbr : UtBrA H R D) (hk : KeptRef H R x) (hx : H x = some k) :
    specPtr x ∉ D := ut_keptA hbr hx (hk (by rw [hx]; simp))

/-- A TCB that is not inactive is retained. -/
theorem utClos_liveA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) :
    ∀ t ∈ H.tcbs, (L.mem s (stA t)).val ≠ 0 → specPtr t ∉ D := fun t ht h =>
  ut_keptA hbr ht (DK.keepT ht (fun e => h (by rw [e]; simp [sched.TS_INACTIVE])))

/-- A retained TCB's SC word names a retained SC (`utDrop_schedRestA`'s `hsc`). -/
theorem utClos_scA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) {Ω Sg : Set U64} {Ac : Set U64}
    (hB : BXI st H.tcbs Cs Ω H Sg H.replies H.scs H.ntfns H.scBits Ac s) :
    ∀ t ∈ H.tcbs, L.mem s (scA t) ≠ 0#u64 → specPtr (L.mem s (scA t)) ∉ D := by
  obtain ⟨-, -, hX, -, -⟩ := hB
  intro t ht h0
  obtain ⟨h1, h2, -⟩ := hX.2.2.bound t ht h0
  obtain ⟨z, hz⟩ := h1
  have htH : H t = some .tcb := ht
  exact ut_keptA hbr hz (DK.keepSc ⟨z, hz⟩ (Or.inl (by rw [h2]; exact DK.ne0 (by rw [htH]; simp))))

/-- A retained receiver's reply is retained (`utDrop_epStateA`'s `hr`). -/
theorem utClos_recvA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) {Ω Sg : Set U64} {Ac : Set U64}
    {Z : U64 → Nat} {Sc Nt : Set U64}
    (hB : BXI st H.tcbs Cs Ω H Sg H.replies Sc Nt Z Ac s) :
    ∀ t ∈ H.tcbs, (L.mem s (stA t)).val = 3 → L.mem s (tReplyA t) ≠ 0#u64 →
      specPtr (L.mem s (tReplyA t)) ∉ D := by
  obtain ⟨-, -, hX, -, -⟩ := hB
  intro t ht h3 h0
  have hst : L.mem s (stA t) = sched.TS_BLOCKED_ON_RECV :=
    UScalar.eq_of_val_eq (by rw [h3]; simp [sched.TS_BLOCKED_ON_RECV])
  have e : tReplyA t = replyA t := rfl
  rw [e] at h0 ⊢
  obtain ⟨hr, hcall⟩ := hX.2.1.recv t ht hst h0
  have htH : H t = some .tcb := ht
  exact ut_keptA hbr hr (DK.keepR hr (by rw [hcall]; exact DK.ne0 (by rw [htH]; simp)))

/-- The FL4 ready and release queues hold retained TCBs (`utDrop_schedCoreA`'s `hQ` / `hR`; closure item `DeadQ`). -/
theorem utClos_queuesA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) {Ω : Set U64} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (h : SchedQueuesInv st H.tcbs Cs Ω H s Q Rq) :
    (∀ c ∈ Cs, ∀ p : U64, p.val < 256 → ∀ t ∈ Q c p, specPtr t ∉ D) ∧ (∀ c ∈ Cs, ∀ t ∈ Rq c, specPtr t ∉ D) := by
  have run : ∀ t ∈ H.tcbs, Runnable (L.mem s (stA t)) → specPtr t ∉ D := by
    intro t ht hr
    refine utClos_liveA DK hbr t ht ?_
    rcases hr with e | e | e <;> rw [e] <;>
      simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM]
  refine ⟨fun c hc p hp t ht => ?_, fun c hc t ht => ?_⟩
  · exact run t (((h.ready c hc).1.rel p hp).mem t ht) (h.runQ c hc p hp t ht)
  · exact run t ((h.release c hc).mem t ht) (h.runR c hc t ht)

/-- The current thread, the current SC and a pending switch target are retained (the current core). -/
theorem utClos_curA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) {Ω : Set U64} {Q : U64 → U64 → List U64}
    {Rq : U64 → List U64} (h : SchedQueuesInv st H.tcbs Cs Ω H s Q Rq) (hcsc : L.cscW s ∈ H.scs) :
    specPtr (L.curW s) ∉ D ∧ specPtr (L.cscW s) ∉ D ∧ specPtr (L.idleW s) ∉ D ∧
    (∀ u ∈ H.tcbs, L.actionW s = u → u ≠ 0#u64 → specPtr u ∉ D) := by
  have htc : H (L.curW s) = some .tcb := h.curT
  have hid : H (L.idleW s) = some .tcb := h.idleT
  obtain ⟨z, hz⟩ := hcsc
  refine ⟨ut_keptA hbr htc DK.cur, ut_keptA hbr hz DK.csc, ?_, fun u hu e _ => ?_⟩
  · refine ut_keptA hbr hid fun hD => ?_
    exact ((DK.deadOf (by rw [hid]; simp) hD).1 hid).2.2.2.2.1 rfl
  · have huH : H u = some .tcb := hu
    refine ut_keptA hbr huH fun hD => ?_
    exact ((DK.deadOf (by rw [huH]; simp) hD).1 huH).2.2.2.1 e.symm

/-- The yield links (`utDrop_yieldA`'s `hto`). -/
theorem utClos_yieldToA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) :
    ∀ t ∈ H.tcbs, specPtr t ∉ D → L.mem s (yieldA t) ∈ H.scs → specPtr (L.mem s (yieldA t)) ∉ D := by
  intro t ht hk ⟨z, hz⟩
  have htH : H t = some .tcb := ht
  exact ut_keptRefA hbr (DK.yto t ht (fun hr => hk ((hbr t _ htH).2 hr))) hz

/-- A retained SC's yielder is retained (`utDrop_yieldA`'s `hfrom`). -/
theorem utClos_yieldFromA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) {m : Fl4SpecA64.McState}
    {σ : Fl4SpecA64.State Unit} (h : YieldRelA H.tcbs H.scs m (L.mem s) σ) :
    ∀ c ∈ H.scs, specPtr c ∉ D → ∀ y n, σ.kheap (scNameA m c) = some (.schedContext y n) →
      ∀ p, y.scYieldFrom = some p → p ∉ D := by
  intro c hc _ y n hy p hp
  obtain ⟨t, ht, rfl, hm⟩ := h.frm c hc y n hy p hp
  have htH : H t = some .tcb := ht
  refine ut_keptA hbr htH fun hD => ?_
  have h0 := ((DK.deadOf (by rw [htH]; simp) hD).1 htH).2.2.2.2.2
  obtain ⟨z, hz⟩ := hc
  rw [h0] at hm
  rw [← hm, DK.h0] at hz
  cases hz

/-- A retained notification's bound TCB is retained (`utDrop_ntfnStateA`'s `hb`). -/
theorem utClos_ntfnBoundA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) :
    ∀ n ∈ H.ntfns, specPtr n ∉ D → L.mem s (nBoundA n) ∈ H.tcbs → specPtr (L.mem s (nBoundA n)) ∉ D := by
  intro n hn hk ht
  have hnH : H n = some .ntfn := hn
  have e : nBoundA n = ntfnBtA n := rfl
  rw [e] at ht ⊢
  exact ut_keptRefA hbr (DK.ntb n hn (fun hr => hk ((hbr n _ hnH).2 hr))) (show H _ = some .tcb from ht)

/-- A retained reply's links are retained (`utDrop_replyStackA`'s `hlk`). -/
theorem utClos_linksA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) :
    ∀ r ∈ H.replies, specPtr r ∉ D → ∀ w, (w = L.mem s (rNextA r) ∨ w = L.mem s (rPrevA r)) → w ∈ H.replies →
      specPtr w ∉ D := by
  intro r hr hk w hw hwr
  have hrH : H r = some .reply := hr
  have hwH : H w = some .reply := hwr
  have hnR : ¬ R r := fun h => hk ((hbr r _ hrH).2 h)
  have hal : w.val % 2 = 0 := by
    have := DK.heap.align w _ hwH
    simp only [HKind.bits] at this
    omega
  obtain ⟨e1, e2⟩ := ut_even_maskA hal
  rcases hw with h | h
  · have k := DK.rnext r hr hnR (by rw [← h]; exact e2)
    rw [← h, e1] at k
    exact ut_keptRefA hbr k hwH
  · have k := DK.rprev r hr hnR
    rw [← h, e1] at k
    exact ut_keptRefA hbr k hwH

/-- **Every reply on an SC's stack is retained, and so is the SC** (`utDrop_replyStackA`'s `hstk`): the stack's
replies are blocked replies (`ValidReplies`), and a removed SC has an empty stack (`DeadQ`). -/
theorem utClos_stackA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) (VR : ValidReplies st H s)
    {Rp : Set U64} {m : Fl4SpecA64.McState} {σ : Fl4SpecA64.State Unit} {stack : U64 → List U64}
    (hRp : ∀ r ∈ Rp, H r = some .reply) (h : ReplyStackRelA (L.mem s) Rp H.scs σ (scNameA m) stack)
    (hsc : ScStateRelA st H.scs m s σ) :
    ∀ sc ∈ H.scs, ∀ r ∈ stack sc, (specPtr sc ∉ D ↔ specPtr r ∉ D) := by
  intro sc hsc' r hr
  obtain ⟨⟨x, n, hx, hxr⟩, hmem, -, hw⟩ := h.stackRel sc hsc'
  obtain ⟨y, k, hy, hrel⟩ := hsc.sc sc hsc'
  rw [hx] at hy
  cases hy
  have kept : ∀ q ∈ H.replies, RBlk st s q → specPtr q ∉ D := fun q hq hb =>
    ut_keptA hbr hq (DK.keepR hq hb.tcb)
  -- the head is the SC's reply word
  have hne : stack sc ≠ [] := fun e => by rw [e] at hr; exact List.not_mem_nil hr
  have hpos : 0 < (stack sc).length := List.length_pos_iff.2 hne
  have hhead : L.mem s (scWA sc 32#u64) = (stack sc)[0] := by
    have h1 := hrel.reply
    rw [hxr, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h1
    unfold optRefS at h1
    split at h1
    · cases h1
    · exact (specPtr_inj (Option.some.inj h1)).symm
  have hr0 : H ((stack sc)[0]) = some .reply := hRp _ (hmem _ (List.getElem_mem hpos))
  have h0ne : (stack sc)[0] ≠ 0#u64 := fun e => by rw [e, DK.h0] at hr0; cases hr0
  have eA : scReplyA sc = scWA sc 32#u64 := by
    unfold scReplyA scWA
    simp [layout.sc.REPLY]
  have all : ∀ i (hi : i < (stack sc).length), RBlk st s ((stack sc)[i]) := by
    intro i
    induction i with
    | zero =>
      intro _
      have := VR.screp sc hsc' (by rw [eA, hhead]; exact h0ne)
      rwa [eA, hhead] at this
    | succ i ih =>
      intro hi
      have hi' : i < (stack sc).length := by omega
      have hri : H ((stack sc)[i]) = some .reply := hRp _ (hmem _ (List.getElem_mem hi'))
      have hrj : H ((stack sc)[i + 1]) = some .reply := hRp _ (hmem _ (List.getElem_mem hi))
      have hp := (hw i hi').1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp
      have hal : ((stack sc)[i + 1]).val % 2 = 0 := by
        have := DK.heap.align _ _ hrj
        simp only [HKind.bits] at this
        omega
      have e1 := (ut_even_maskA hal).1
      have hne' : (stack sc)[i + 1] ≠ 0#u64 := fun e => by rw [e, DK.h0] at hrj; cases hrj
      have := VR.rprev _ hri (by rw [hp, e1]; exact hne')
      rwa [hp, e1] at this
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  have h1 : specPtr (stack sc)[i] ∉ D := kept _ (hRp _ (hmem _ hr)) (all i hi)
  have h2 : specPtr sc ∉ D := by
    obtain ⟨z, hz⟩ := hsc'
    refine ut_keptA hbr hz fun hD => ?_
    have d := (DK.deadOf (by rw [hz]; simp) hD).2.2.2.2 z hz
    exact h0ne (by rw [← hhead, ← eA]; exact d.2.1)
  exact iff_of_true h2 h1

/-- The spec's references of retained objects (`UtSpecClosedA`). -/
theorem utClos_specA (DK : DropOK st H R Cs s) (hbr : UtBrA H R D) {Z : XSetsA} {m : Fl4SpecA64.McState}
    {κ : U64 → U64} {σ : Fl4SpecA64.State Unit} (_ : Z.T = H.tcbs) (hC : Z.C = H.scs) (_ : Z.Cs = Cs)
    {Ω : Set U64} (hq : SchedQueuesInv st H.tcbs Cs Ω H s Z.Q Z.R) (h : SchedSRA st Z m κ s σ)
    (hcov : ScCovA Z.C m σ) (hA : Fl4SpecA64.idleScPtr ∉ D) : UtSpecClosedA D σ := by
  obtain ⟨hQ, hR⟩ := utClos_queuesA DK hbr hq
  have hcpu : L.cpu s ∈ Cs := hq.cur
  refine ⟨fun u x p _ hu hsc => ?_, fun u hu => ?_, fun d p u hu => ?_⟩
  · obtain ⟨y, n, hp, hy⟩ := h.inv.back u x p hu hsc
    obtain ⟨c, hc, rfl⟩ := hcov p y n hp
    obtain ⟨y', n', hp', hy'⟩ := h.sch.sc c hc
    have e : scRenA m c = scNameA m c := rfl
    rw [e, hp] at hp'
    cases hp'
    rw [hy] at hy'
    have h0 : L.mem s (wa c 24#u64) ≠ 0#u64 := fun e0 => by
      rw [optRefA, ite_eq_left e0] at hy'
      cases hy'
    have hcH : c ∈ H.scs := hC ▸ hc
    have eA : scTcbA c = wa c 24#u64 := by
      unfold scTcbA
      simp [layout.sc.TCB]
    obtain ⟨z, hz⟩ := hcH
    exact scName_keptA hA (ut_keptA hbr hz (DK.keepSc ⟨z, hz⟩ (Or.inl (by rw [eA]; exact h0))))
  · rw [h.rest.rel] at hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    exact hR _ hcpu t ht
  · by_cases hd : d = 0
    · subst hd
      obtain ⟨p', hp'⟩ : ∃ p' : U64, p' = ⟨BitVec.ofNat 64 p.toNat⟩ := ⟨_, rfl⟩
      have hv : p'.val = p.toNat := by
        rw [hp']
        show (BitVec.ofNat 64 p.toNat).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
      have hlt : p'.val < 256 := by rw [hv]; exact p.isLt
      have e : BitVec.ofNat 8 p'.val = p := by rw [hv]; simp
      have := h.rest.rq p' hlt
      rw [e] at this
      rw [this] at hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
      exact hQ _ hcpu p' hlt t ht
    · rw [h.rest.rqDom d p hd] at hu
      exact absurd hu List.not_mem_nil

/-- The interrupt CNodes are retained: they lie in the state block, which the region misses (`KsOffA`). -/
theorem utClos_irqA {p : U64} {sb : Nat} (hsb : sb < 64) (hp : p.val + 2 ^ sb ≤ 2 ^ 64)
    (hsp : (specPtr p).toNat + 2 ^ sb ≤ 2 ^ 64) {kb : U64} (hfit : kb.val + ksSizeA ≤ 2 ^ 64)
    (hoff : p.val + 2 ^ sb ≤ kb.val ∨ kb.val + 223488 ≤ p.val) :
    ∀ i : U64, i.val < 5376 → specPtr (Fl4ProofsA64.P1.irqSlotA kb i) ∉ utDA p sb := by
  intro i hi h
  have := (utD_memA hsb hp hsp _).1 h
  rw [irqSlotA_val hfit hi] at this
  omega

/-! ## Caps, slots and the CDT -/

/-- **The slots inside a childless untyped's region are null** (l4v `if_unsafe_then_cap` with childlessness):
a non-null slot is covered by a cap (`CoverZ`) that is no descendant of the untyped, so lies off its region
(`reset_offCov`). Interrupt slots lie in the state block, which the region misses. -/
theorem utClos_goneNullA {OS : Set U64} {par : U64 → Option U64} (hU : UtInvA st OS par s)
    (cz : CoverZ st OS s) {u p b i : U64} {d : Bool} (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d)
    (hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y u) (hfit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hoff : p.val + 2 ^ b.val ≤ (L.ksb s).val ∨ (L.ksb s).val + 223488 ≤ p.val) :
    ∀ x ∈ OS, p.val ≤ x.val → x.val < p.val + 2 ^ b.val → capA st s x = .Null := by
  intro x hx h1 h2
  by_contra hne
  have hirq : ¬ IslN (L.ksb s) x := by
    rintro ⟨j, hj, rfl⟩
    rw [irqSlotA_val hfit hj] at h1 h2
    omega
  obtain ⟨z, hz, hc⟩ := cz x hx hirq hne
  have := reset_offCov hU hu hcu hnd hz hc.1
  omega

/-- **No retained slot names a removed CNode, TCB or VCPU** (`UtNoCapA`): they are range keys, and a childless
untyped's region holds none (`noKey`). `hsub`: closure item A. -/
theorem utClos_noCapA {OS : Set U64} {th : TypedHeapA} {p : U64} {sb : Nat} (hsb : sb < 64)
    (hp : p.val + 2 ^ sb ≤ 2 ^ 64) (hsp : (specPtr p).toNat + 2 ^ sb ≤ 2 ^ 64)
    (hsub : ∀ a, IsSlotA th a → a ∈ OS)
    (hnk : ∀ c ∈ OS, RngKeyA (capA st s c) →
      ¬ (p.val ≤ (ptrA (capA st s c)).val ∧ (ptrA (capA st s c)).val < p.val + 2 ^ sb)) :
    UtNoCapA (utDA p sb) th (L.mem s) := by
  intro y hy
  have hyO : y ∈ OS := hsub y (isSlot_dropA hy)
  have key : ∀ q : U64, RngKeyA (capA st s y) → ptrA (capA st s y) = q → specPtr q ∉ utDA p sb := by
    intro q hk hq h
    exact hnk y hyO hk (hq ▸ (utD_memA hsb hp hsp q).1 h)
  have e : capAtA (L.mem s) y = capA st s y := by rfl
  rw [e]
  cases hc : capA st s y <;> first
    | trivial
    | (refine key _ ?_ ?_
       · rw [hc]
         exact ⟨okinj ((physA_eq _).symm.trans rfl), rfl, rfl⟩
       · rw [hc]
         exact ptrA_of rfl)

/-- **`DeadA` is not changed by removing the region's (null) slots.** -/
theorem utClos_deadA {OS : Set U64} (hgone : ∀ x ∈ OS, specPtr x ∈ D → capA st s x = .Null) :
    ∀ p, specPtr p ∉ D → DeadA st (dropSetA D OS) s p → DeadA st OS s p := by
  intro p _ h u hu hph
  refine h u ⟨hu, fun hd => ?_⟩ hph
  rw [hgone u hu hd] at hph
  have e : physA capability.Cap.Null = false := okinj ((physA_eq _).symm.trans rfl)
  rw [e] at hph
  cases hph

/-- **No CDT edge or MDB link touches a slot of a removed object** (`utDrop_cdtRelA`'s `hcdt` / `hpar`): both ends
of a link are non-null, and the region's slots are null (`hgone`). `hslot`: a removed object's slots lie in the
region (the typed heap's placement). -/
theorem utClos_linksCdtA {th : TypedHeapA} {σ : Fl4SpecA64.State Unit} {G : MdbGhostA} {lo hi : Nat}
    (h : CdtRelA (L := L) _ th s σ G)
    (hgone : ∀ x, IsSlotA th x → lo ≤ x.val → x.val < hi → capA st s x = .Null)
    (hslot : ∀ sl, AbsSlotA th sl → sl.1 ∈ D → lo ≤ (cslotAddrA sl).val ∧ (cslotAddrA sl).val < hi) :
    (∀ sl q, σ.cdt sl = some q → sl.1 ∉ D ∧ q.1 ∉ D) ∧
    (∀ a b, G.par a = some b → ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = a ∧ sl.1 ∉ D) := by
  have out : ∀ sl, AbsSlotA th sl → cslotAddrA sl ∈ G.chains.flatten → sl.1 ∉ D := by
    intro sl hsl hm hd
    obtain ⟨hs, hne⟩ := (h.tree.lk.members _).1 hm
    obtain ⟨h1, h2⟩ := hslot sl hsl hd
    exact hne (hgone _ hs h1 h2)
  refine ⟨fun sl q hq => ?_, fun a b hab => ?_⟩
  · obtain ⟨h1, h2⟩ := h.cdt_slot sl q hq
    have hp : G.par (cslotAddrA sl) = some (cslotAddrA q) := by
      rw [← h.cdt sl h1, hq]
      rfl
    obtain ⟨m1, m2⟩ := h.tree.tree.par_mem _ _ hp
    exact ⟨out sl h1 m1, out q h2 m2⟩
  · obtain ⟨sl, h1, rfl⟩ := h.par_slot a b hab
    exact ⟨sl, h1, rfl, out sl h1 (h.tree.tree.par_mem _ _ hab).1⟩

/-! ## IPC buffers -/

/-- A retained thread's buffer word is outside a childless untyped's region: its buffer slot holds a RAM frame cap
or `Null` (`BufHold`), and the frame's heap object is kept by A64 P1's `FrameOK` over the dropped heap. -/
theorem utClos_bufA {H : Heap} {OS : Set U64} {par : U64 → Option U64} (hH : HeapOK H) (hF : FrameOK st H OS s)
    (hU : UtInvA st OS par s) {u p b i : U64} {d : Bool} (hu : u ∈ OS) (hcu : capA st s u = .Untyped p b i d)
    (hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y u) (hsb : b.val < 64) (hp : p.val + 2 ^ b.val ≤ 2 ^ 64)
    (hsp : (specPtr p).toNat + 2 ^ b.val ≤ 2 ^ 64) {t w : U64} {rcv : Bool}
    (hx : sbWordA t ∈ OffR p.val (p.val + 2 ^ b.val) OS) (hbc : BufCap (capA st s (sbWordA t)))
    (hl : msg.lookup_ipc_buffer st s rcv t = ok w) (hw : w ≠ 0#u64) : specPtr w ∉ utDA p b.val := by
  have hs : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  unfold msg.lookup_ipc_buffer at hl
  rw [ipc_buffer_word, bind_ok, hs, bind_ok, capA_eq, bind_ok] at hl
  rcases hbc with hn | ⟨ptr, size, rights, x1, x2, x3, x4, hc⟩
  · rw [hn] at hl
    exact absurd (okinj hl).symm hw
  have hF' := FrameOK.reset hF hU hu hcu hnd (OS' := OffR p.val (p.val + 2 ^ b.val) OS) (fun y hy => hy.1)
    (s' := s) (i' := i) hcu (fun _ _ _ => rfl)
  rw [hc] at hl
  simp only [Bool.false_eq_true, ↓reduceIte] at hl
  obtain ⟨bits, hbits⟩ : ∃ bits, size.bits = ok bits := by
    cases size <;> exact ⟨_, rfl⟩
  have hobj := hF' _ hx ptr size rights x1 x2 x3 x4 hc bits hbits
  obtain ⟨hnR, hqH⟩ := Heap.drop_eq_some.1 hobj
  have hfit := hH.fits ptr _ hqH
  simp only [HKind.bits] at hfit
  have h30 : bits.val < 31 := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  -- the buffer address lies in the frame
  have addr : ∀ r : Result U64, (do
        let bits ← capability.FrameSize.bits size
        let i ← lift (bits &&& 63#u64)
        let i1 ← 1#u64 <<< i
        let i2 ← lift (core.num.U64.wrapping_sub i1 1#u64)
        let i3 ← lift (L.mem s (ibWordA t) &&& i2)
        ok (core.num.U64.wrapping_add ptr i3)) = r → r = ok w → ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val := by
    intro r hr hrw
    rw [hrw] at hr
    have h63 : (bits &&& 63#u64).val = bits.val := by
      rw [UScalar.val_and, show (63#u64 : U64).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨i1, e1, h1⟩ : ∃ i1 : U64, (1#u64 <<< (bits &&& 63#u64) : Result U64) = ok i1 ∧ i1.val = 2 ^ bits.val := by
      have : (1#u64 <<< (bits &&& 63#u64) : Result U64) ⦃ z => z.val = 2 ^ bits.val ⦄ := by
        step as ⟨z, hz1, hz2⟩
        rw [h63] at hz1
        have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        simpa [Nat.shiftLeft_eq, U64.size_def, U64.numBits, Nat.mod_eq_of_lt hlt] using hz1
      exact spec_exists_dut this
    rw [hbits, bind_ok] at hr
    simp only [lift, bind_ok] at hr
    rw [e1, bind_ok] at hr
    have e := congrArg UScalar.val (okinj hr)
    have hpos : 1 ≤ 2 ^ bits.val := Nat.one_le_two_pow
    have hm : (core.num.U64.wrapping_sub i1 1#u64).val = 2 ^ bits.val - 1 := by
      have hlt : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have h1v : (1#u64 : U64).val = 1 := rfl
      have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
      rw [core.num.U64.wrapping_sub_val_eq, h1, h1v, hsz]
      omega
    have ha : (L.mem s (ibWordA t) &&& core.num.U64.wrapping_sub i1 1#u64).val < 2 ^ bits.val := by
      rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ hpos
    rw [wa_valP, Nat.mod_eq_of_lt (by omega)] at e
    omega
  have hin : ptr.val ≤ w.val ∧ w.val < ptr.val + 2 ^ bits.val := by
    split at hl
    · exact addr _ rfl hl
    · split at hl
      · exact absurd (okinj hl).symm hw
      · split at hl
        · exact addr _ rfl hl
        · exact absurd (okinj hl).symm hw
  intro hd
  have hr := (utD_memA hsb hp hsp w).1 hd
  apply hnR
  unfold RegionD MeetsR
  rw [hqH]
  simp only [Option.elim, HKind.bits]
  omega

end

end

end Fl4ProofsA64.P3
