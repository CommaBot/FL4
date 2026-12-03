/-
P3 (aarch64, A64-P3 Untyped W2, item 1, non-VSpace part): **the record across the reset's chunk steps** — zeroing a
chunk of the region, lowering the untyped's free index and the preemption point.

After the drop (`UtDropA`) nothing of the record is left in the region, so a chunk step is: FL4 writes that miss the
record's words, and a spec step that changes at most one CNode (`UtCnStepA`: reflexive for the chunk clear, whose
bytes are already zero; the cap rewrite otherwise).

* `UtRdA`: the words the record reads beyond `JAtZAX`'s footprint (`utFr_*`: one lemma per memory-reading field,
  given writes off `UtRdA`).
* `utCn_*`: the spec-only fields across `UtCnStepA`.
* `utFi_*`: the fields that read caps, across a free-index change (`UtFiA`), with the region empty.
* `PPHypUtA`: the preemption point's loop hook (contract J8, x86 `PPHypDW`'s form).

`JAtZAX` itself is `JEntA.writesIn` (chunk clear) and `JAtZAX.of_setcapA` (cap rewrite); `sys.sysl` is A64 P1's
`SysL.dropR`. The VSpace fields wait for `vsrel-1a`.

Premises (hypotheses of the lemmas that need them):
* [J] `PPHypUtA`: the preemption point keeps the loop invariant, with a spec outcome of the same kind (producer
  MCS-18/19, contract J8).
* [J] `EPlaced`, `NPlaced`: the IPC ghosts' placement.
* [J] `hI : SpecIrqA σ'`: the rewritten CNode is not an IRQ node.
-/
import Fl4ProofsA64.P3.Stage3SchedPresA
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.ScYieldRelA
import Fl4ProofsA64.P3.BufNativeFrA
import Fl4ProofsA64.P3.ScStableA
import Fl4ProofsA64.P3.EpSendRecvA
import Fl4ProofsA64.P3.DelSpecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
open Fl4SpecA64 Fl4Spec

/-- **A spec step that changes at most CNodes**: globals, IRQ and ASID tables, user memory and every non-CNode object
kept. -/
structure UtCnStepA (σ σ' : State Unit) : Prop extends SpecGlobA σ σ' where
  kh : ∀ p, σ'.kheap p = σ.kheap p ∨
    ∃ r cs cs', σ.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')
  um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory

theorem UtCnStepA.refl (σ : State Unit) : UtCnStepA σ σ := ⟨SpecGlobA.refl σ, fun _ => Or.inl rfl, rfl⟩

/-- Rewriting one CNode's slots. -/
theorem UtCnStepA.set {σ : State Unit} {p : ObjRef} {r : Nat} {cs cs' : CnodeContents}
    (h : σ.kheap p = some (.cnode r cs)) : UtCnStepA σ (setObjA σ p (.cnode r cs')) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q => ?_, rfl⟩
  by_cases e : q = p
  · subst e; exact Or.inr ⟨r, cs, cs', h, Function.update_self ..⟩
  · exact Or.inl (Function.update_of_ne e ..)

theorem UtCnStepA.keep {σ σ' : State Unit} (H : UtCnStepA σ σ') {p : ObjRef} {ko : KernelObject}
    (h : σ.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) : σ'.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', e1, -⟩
  · rw [e]; exact h
  · rw [h] at e1; exact absurd (Option.some.inj e1) (hk r cs)

theorem UtCnStepA.back {σ σ' : State Unit} (H : UtCnStepA σ σ') {p : ObjRef} {ko : KernelObject}
    (h : σ'.kheap p = some ko) (hk : ∀ r cs, ko ≠ .cnode r cs) : σ.kheap p = some ko := by
  rcases H.kh p with e | ⟨r, cs, cs', -, e2⟩
  · rw [← e]; exact h
  · rw [h] at e2; exact absurd (Option.some.inj e2) (hk r cs')

theorem UtCnStepA.sched {σ σ' : State Unit} (H : UtCnStepA σ σ') : SchedSameA σ σ' := by
  refine ⟨fun p ko hko => ?_, H.cur, H.idle, H.csc, H.rq, H.rls⟩
  have hk : ∀ r cs, ko ≠ .cnode r cs := fun r cs e => by
    rcases hko with ⟨x, e'⟩ | ⟨y, k, e'⟩ <;> rw [e'] at e <;> cases e
  exact ⟨fun h => H.back h hk, fun h => H.keep h hk⟩

theorem UtCnStepA.sstep {σ σ' : State Unit} (H : UtCnStepA σ σ') : SStepA σ σ' := by
  refine ⟨⟨H.cur, H.csc, H.idle, H.time, H.cons, H.repr, H.dom, H.domT⟩, H.act, H.rq, H.rls, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x n h; rw [h]; exact H.keep h (fun _ _ e => by cases e)
  · intro p x h; exact ⟨x, H.keep h (fun _ _ e => by cases e), rfl, rfl, rfl⟩
  · intro p x n h; rw [h]; exact H.back h (fun _ _ e => by cases e)
  · intro p y h; exact ⟨y, H.back h (fun _ _ e => by cases e)⟩
  · intro p y h; exact ⟨y, H.back h (fun _ _ e => by cases e), rfl⟩

theorem UtCnStepA.noBlock {σ σ' : State Unit} (H : UtCnStepA σ σ') : NoBlockESc σ σ' := by
  intro p x y hx hy
  have := (H.keep hx (fun _ _ e => by cases e)).symm.trans hy
  cases this
  exact Or.inl ⟨rfl, id⟩

/-! ## Spec-only fields -/

theorem utCn_scCovA {C : Set U64} {m : McState} {σ σ' : State Unit} (h : ScCovA C m σ) (H : UtCnStepA σ σ') :
    ScCovA C m σ' := fun p x n hk => h p x n (H.back hk (fun _ _ e => by cases e))

theorem utCn_scSizeA {C : Set U64} {m : McState} {σ σ' : State Unit} {f : U64 → Nat}
    (h : ∀ c ∈ C, ∀ x n, σ.kheap (scNameA m c) = some (.schedContext x n) → n + minSchedContextBits ≤ f c)
    (H : UtCnStepA σ σ') :
    ∀ c ∈ C, ∀ x n, σ'.kheap (scNameA m c) = some (.schedContext x n) → n + minSchedContextBits ≤ f c :=
  fun c hc x n hk => h c hc x n (H.back hk (fun _ _ e => by cases e))

theorem utCn_idleNoFaultA {m : McState} {σ σ' : State Unit} (h : IdleNoFaultA m σ) (H : UtCnStepA σ σ') :
    IdleNoFaultA m σ' := fun c hc => by
  obtain ⟨x, hx, hf⟩ := h c hc
  exact ⟨x, H.keep hx (fun _ _ e => by cases e), hf⟩

theorem utCn_sinvA {m : McState} {n : Nat} {σ σ' : State Unit} (h : SInvXA σ m n)
    (H : UtCnStepA σ σ') (hI : SpecIrqA σ') : SInvXA σ' m n :=
  h.of_spec H.sched hI

/-! ## Memory-reading fields -/

/-- **The words the record reads beyond `JAtZAX`'s footprint.** -/
def UtRdA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (N E Rp : Set U64) (Bf : Set (U64 × Word))
    (m : McState) (s : S) (σ : State Unit) (a : U64) : Prop :=
  SReadA st Z m s σ a ∨ EFoot Z.T E Rp Bf a ∨ NFoot N Z.T a ∨ (∃ r ∈ Rp, a = rNextA r ∨ a = rPrevA r) ∨
    ∃ t ∈ Z.T, a = mcpA t ∨ a = yieldA t ∨ a = sbWordA t ∨ a = wa (sbWordA t) 8#u64 ∨ a = wa t 3512#u64 ∨
      a = wa t 3664#u64

/-- Writes off the record's words keep each of them. -/
theorem ut_rd_keepA {Z : XSetsA} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {m : McState} {s s' : S}
    {σ : State Unit} {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hW : ∀ a, W a → ¬ UtRdA st Z N E Rp Bf m s σ a) {a : U64} (hal : Aligned a)
    (hr : UtRdA st Z N E Rp Bf m s σ a) : L.mem s' a = L.mem s a :=
  hw.mem_eq hal (fun h => hW a h hr)

section fr
variable {Z : XSetsA} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {m : McState} {s s' : S} {σ σ' : State Unit}
  {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ a, W a → ¬ UtRdA st Z N E Rp Bf m s σ a)
  (H : UtCnStepA σ σ')
include hw hW H

theorem utFr_schedSRA {κ : U64 → U64} (h : SchedSRA st Z m κ s σ) : SchedSRA st Z m κ s' σ' :=
  h.stable hw (fun a ha hr => hW a ha (Or.inl hr)) H.sstep H.noBlock

theorem utFr_epA (h : EpStateRel Z.T E Rp Bf (L.mem s) σ) (hP : EPlaced Z.T E Rp Bf) :
    EpStateRel Z.T E Rp Bf (L.mem s') σ' := by
  refine h.frame hP (fun a ha hf => ut_rd_keepA hw hW ha (Or.inr (Or.inl hf)))
    ⟨fun p x hk => H.keep hk (fun _ _ e => by cases e),
      fun p x hk => ⟨x, H.keep hk (fun _ _ e => by cases e), rfl⟩,
      fun p x hk => ⟨x, H.keep hk (fun _ _ e => by cases e), rfl, rfl, rfl, rfl, rfl⟩, H.um⟩

theorem utFr_ntfnA (h : NtfnStateRel N Z.T (L.mem s) σ) (hP : NPlaced Z.T N) :
    NtfnStateRel N Z.T (L.mem s') σ' := by
  refine h.frame hP (fun a ha hf => ut_rd_keepA hw hW ha (Or.inr (Or.inr (Or.inl hf))))
    ⟨fun p x hk => H.keep hk (fun _ _ e => by cases e),
      fun p x hk => ⟨x, H.keep hk (fun _ _ e => by cases e), rfl, rfl, rfl⟩⟩

theorem utFr_replyA {C : Set U64} {scRef : U64 → ObjRef} {stack : U64 → List U64}
    (h : ReplyStackRelA (L.mem s) Rp C σ scRef stack) (hal : ∀ r ∈ Rp, Aligned (rNextA r) ∧ Aligned (rPrevA r)) :
    ReplyStackRelA (L.mem s') Rp C σ' scRef stack := by
  refine h.frame (fun r hr => ?_) (fun c _ x n hk => ⟨x, n, H.keep hk (fun _ _ e => by cases e), rfl⟩)
    (fun r _ x hk => ⟨x, H.back hk (fun _ _ e => by cases e), rfl⟩)
  have k : ∀ a, (a = rNextA r ∨ a = rPrevA r) → UtRdA st Z N E Rp Bf m s σ a :=
    fun a ha => Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, ha⟩)))
  exact ⟨ut_rd_keepA hw hW (hal r hr).1 (k _ (Or.inl rfl)), ut_rd_keepA hw hW (hal r hr).2 (k _ (Or.inr rfl))⟩

/-- A TCB word of `UtRdA`'s last disjunct is kept. -/
theorem ut_rd_tcbA {t a : U64} (ht : t ∈ Z.T) (hal : Aligned a)
    (ha : a = mcpA t ∨ a = yieldA t ∨ a = sbWordA t ∨ a = wa (sbWordA t) 8#u64 ∨ a = wa t 3512#u64 ∨
      a = wa t 3664#u64) : L.mem s' a = L.mem s a :=
  ut_rd_keepA hw hW hal (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, ha⟩))))

theorem ut_ibSameA {t : U64} (ht : t ∈ Z.T) (h1 : Aligned (wa t 3512#u64)) (h2 : Aligned (sbWordA t))
    (h3 : Aligned (wa (sbWordA t) 8#u64)) : IbSame (L := L) s s' t :=
  ⟨ut_rd_tcbA hw hW H ht h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    ut_rd_tcbA hw hW H ht h2 (Or.inr (Or.inr (Or.inl rfl))),
    ut_rd_tcbA hw hW H ht h3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

theorem utFr_bufCoverA (h : BufCover st Z.T Bf s σ)
    (hal : ∀ t ∈ Z.T, Aligned (wa t 3512#u64) ∧ Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64)) :
    BufCover st Z.T Bf s' σ' := by
  intro t ht x b sb w hx hb hl
  obtain ⟨h1, h2, h3⟩ := hal t ht
  rw [lookup_ipc_buffer_sameA (ut_ibSameA hw hW H ht h1 h2 h3)] at hl
  exact h t ht x b sb w (H.back hx (fun _ _ e => by cases e)) hb hl

theorem utFr_bufNativeA (h : BufNativeA Z.T (L.mem s))
    (hal : ∀ t ∈ Z.T, Aligned (sbWordA t) ∧ Aligned (wa (sbWordA t) 8#u64)) : BufNativeA Z.T (L.mem s') :=
  h.frame fun t ht => ⟨ut_rd_tcbA hw hW H ht (hal t ht).1 (Or.inr (Or.inr (Or.inl rfl))),
    ut_rd_tcbA hw hW H ht (hal t ht).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

theorem utFr_mcpA (h : McpRelA Z.T (L.mem s) σ) (hal : ∀ t ∈ Z.T, Aligned (mcpA t)) :
    McpRelA Z.T (L.mem s') σ' := fun t ht => by
  obtain ⟨x, hx, he⟩ := h t ht
  refine ⟨x, H.keep hx (fun _ _ e => by cases e), ?_⟩
  rw [ut_rd_tcbA hw hW H ht (hal t ht) (Or.inl rfl)]; exact he

theorem utFr_yieldA {C : Set U64} (h : YieldRelA Z.T C m (L.mem s) σ) (hal : ∀ t ∈ Z.T, Aligned (yieldA t)) :
    YieldRelA Z.T C m (L.mem s') σ' := by
  have k : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) :=
    fun t ht => ut_rd_tcbA hw hW H ht (hal t ht) (Or.inr (Or.inl rfl))
  refine ⟨fun t ht => ?_, fun t ht hnz => ?_, fun c hc y n hy p hp => ?_⟩
  · obtain ⟨x, hx, he⟩ := h.tcb t ht
    exact ⟨x, H.keep hx (fun _ _ e => by cases e), by rw [k t ht]; exact he⟩
  · rw [k t ht] at hnz ⊢
    obtain ⟨hc, y, n, hy, hf⟩ := h.toSc t ht hnz
    exact ⟨hc, y, n, H.keep hy (fun _ _ e => by cases e), hf⟩
  · obtain ⟨t, ht, e1, e2⟩ := h.frm c hc y n (H.back hy (fun _ _ e => by cases e)) p hp
    exact ⟨t, ht, e1, by rw [k t ht]; exact e2⟩

/-- Closure item E's reading: a TCB's VCPU word is kept. -/
theorem utFr_tvcpuA {t : U64} (ht : t ∈ Z.T) (hal : Aligned (wa t 3664#u64)) (h : L.mem s (wa t 3664#u64) = 0#u64) :
    L.mem s' (wa t 3664#u64) = 0#u64 := by rw [ut_rd_tcbA hw hW H ht hal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; exact h

end fr

/-! ## Across a free-index change -/

/-- **FL4's caps across the reset's cap rewrite** (`i' = i`: across a chunk clear): the untyped at `x` keeps its
base, size and device bit; every other slot of `OS` keeps its cap. -/
structure UtFiA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (x p b i i' : U64) (d : Bool)
    (s s' : S) : Prop where
  keep : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y
  old : capA st s x = .Untyped p b i d
  new : capA st s' x = .Untyped p b i' d

section fi
variable {OS : Set U64} {x p b i i' : U64} {d : Bool} {s s' : S} (F : UtFiA st OS x p b i i' d s s')
include F

/-- Every `Untyped` cap after was one before, with the same base, size and device bit. -/
theorem UtFiA.ut {u : U64} (hu : u ∈ OS) {q c fi : U64} {e : Bool} (h : capA st s' u = .Untyped q c fi e) :
    ∃ fi0, capA st s u = .Untyped q c fi0 e ∧ (u ≠ x → fi0 = fi) ∧ (u = x → q = p ∧ c = b ∧ e = d ∧ fi = i') := by
  by_cases ex : u = x
  · subst ex; rw [F.new] at h; cases h
    exact ⟨i, F.old, fun n => absurd rfl n, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · rw [F.keep u hu ex] at h
    exact ⟨fi, h, fun _ => rfl, fun e => absurd e ex⟩

theorem utFi_deadA (hx : x ∈ OS) {q : U64} : DeadA st OS s' q ↔ DeadA st OS s q := by
  have k : ∀ u ∈ OS, physA (capA st s' u) = physA (capA st s u) ∧
      (physA (capA st s u) = true → ptrA (capA st s' u) = ptrA (capA st s u)) := by
    intro u hu
    by_cases ex : u = x
    · subst ex; rw [F.new, F.old]; exact ⟨rfl, fun _ => rfl⟩
    · rw [F.keep u hu ex]; exact ⟨rfl, fun _ => rfl⟩
  refine ⟨fun h u hu hp => ?_, fun h u hu hp => ?_⟩
  · have := h u hu ((k u hu).1.trans hp)
    rwa [(k u hu).2 hp] at this
  · rw [(k u hu).1] at hp
    rw [(k u hu).2 hp]; exact h u hu hp

theorem utFi_utBlkA (hx : x ∈ OS) (h : UtBlk39A st OS s) : UtBlk39A st OS s' := fun u hu q c fi e hc => by
  obtain ⟨fi0, h0, -, -⟩ := F.ut hu hc
  exact h u hu q c fi0 e h0

theorem utFi_idleAnchorA (h : IdleAnchorOffA (st := st) OS s) : IdleAnchorOffA (st := st) OS s' :=
  fun u hu q c fi e hc => by
    obtain ⟨fi0, h0, -, -⟩ := F.ut hu hc
    exact h u hu q c fi0 e h0

/-- `ObjAllocA`: no object of the record meets the region (after the drop). -/
theorem utFi_objAllocA {Z : XSetsA} {H : Heap} (h : ObjAllocA (st := st) Z H OS s)
    (hclr : ∀ q bytes, JointObjectA Z H q bytes → q.val + bytes ≤ p.val ∨ p.val + 2 ^ b.val ≤ q.val) :
    ObjAllocA (st := st) Z H OS s' := fun q bytes hq u hu q' c fi e hc => by
  obtain ⟨fi0, h0, same, atx⟩ := F.ut hu hc
  by_cases ex : u = x
  · obtain ⟨rfl, rfl, -, -⟩ := atx ex
    rcases hclr q bytes hq with k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
  · rw [← same ex]; exact h q bytes hq u hu q' c fi0 e h0

/-- A free address after was free before, or lies in the region. -/
theorem utFi_freeA {dev : Bool → Prop} {n : Nat} (h : UtFreeA st OS s' dev n) :
    UtFreeA st OS s dev n ∨ (dev d ∧ p.val ≤ n ∧ n < p.val + 2 ^ b.val) := by
  obtain ⟨u, hu, q, c, fi, e, hc, hd, h1, h2⟩ := h
  obtain ⟨fi0, h0, same, atx⟩ := F.ut hu hc
  by_cases ex : u = x
  · obtain ⟨rfl, rfl, rfl, -⟩ := atx ex
    exact Or.inr ⟨hd, by omega, h2⟩
  · rw [← same ex] at h1; exact Or.inl ⟨u, hu, q, c, fi0, e, h0, hd, h1, h2⟩

/-- `SpecFreeA`: the spec holds nothing in the region (after the drop), and the CNode step keeps the CDT. -/
theorem utFi_specFreeA {σ σ' : State Unit} (h : SpecFreeA st OS s σ) (H : UtCnStepA σ σ')
    (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hheap : ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ b.val → σ.kheap (specPtr q) = none)
    (hlink : ∀ a c, σ.cdt a = some c → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ b.val →
      a.1 ≠ specPtr q ∧ c.1 ≠ specPtr q)
    (hor : ∀ a, σ.isOriginalCap a = true → ∀ q : U64, p.val ≤ q.val → q.val < p.val + 2 ^ b.val →
      a.1 ≠ specPtr q) : SpecFreeA st OS s' σ' := by
  refine ⟨fun q hq => ?_, fun a c hc q hq => ?_, fun a ha q hq => ?_⟩
  · have old : σ.kheap (specPtr q) = none := by
      rcases utFi_freeA F hq with k | ⟨-, k1, k2⟩
      · exact h.heap q k
      · exact hheap q k1 k2
    rcases H.kh (specPtr q) with e | ⟨r, cs, cs', e1, -⟩
    · rw [e]; exact old
    · rw [old] at e1; cases e1
  · rw [hcdt] at hc
    rcases utFi_freeA F hq with k | ⟨-, k1, k2⟩
    · exact h.cdt a c hc q k
    · exact hlink a c hc q k1 k2
  · rw [horig] at ha
    rcases utFi_freeA F hq with k | ⟨-, k1, k2⟩
    · exact h.orig a ha q k
    · exact hor a ha q k1 k2

/-- `SpecZeroFreeA`: the spec's bytes of a RAM region are zero after `delete_objects`. -/
theorem utFi_specZeroA {σ σ' : State Unit} (h : SpecZeroFreeA st OS s σ) (H : UtCnStepA σ σ')
    (hz : d = false → ∀ a : Word, p.val ≤ (fl4Ptr a).val → (fl4Ptr a).val < p.val + 2 ^ b.val →
      σ.machineState.underlyingMemory a = 0) : SpecZeroFreeA st OS s' σ' := fun a ha => by
  rw [H.um]
  rcases utFi_freeA F ha with k | ⟨hd, k1, k2⟩
  · exact h a k
  · exact hz hd a k1 k2

/-- J2's references across the cap rewrite. -/
theorem utFi_deadExtA (hx : x ∈ OS) {Z : XSetsA} {Rp : Set U64} {stack : U64 → List U64} {σ σ' : State Unit}
    (h : DeadExtA st Z OS Rp stack s σ) (H : UtCnStepA σ σ')
    (ht : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)) :
    DeadExtA st Z OS Rp stack s' σ' := by
  refine ⟨fun v hv hd y hy => ?_, fun r hr hd => h.reply r hr ((utFi_deadA F hx).1 hd), fun j q hq hd => ?_,
    fun t htt hd => ?_⟩
  · exact h.vcpu v hv ((utFi_deadA F hx).1 hd) y (H.back hy (fun _ _ e => by cases e))
  · rw [H.asid] at hq
    exact h.asid j q hq ((utFi_deadA F hx).1 hd)
  · rw [ht t htt]; exact h.tvcpu t htt ((utFi_deadA F hx).1 hd)

end fi

/-! ## The preemption point -/

/-- [J] (contract J8) **The preemption point's loop hook** (x86 `PPHypDW`'s form; producer MCS-18/19): from the
loop invariant `R`, FL4's caps in `OS` are kept and the spec takes an outcome of the same kind, `R` after `Ok`, `Rp`
after a preemption. -/
def PPHypUtA (st : machine.Store S) [L : LawfulStore st] (ar : machine.Arch A) (OS : Set U64)
    (R Rp : S → A → State Unit → Prop) : Prop :=
  ∀ (s : S) (a : A) (σ : State Unit), R s a σ →
    sched.preemption_point st ar s a ⦃ r =>
      (∀ y ∈ OS, capA st r.2.1 y = capA st s y) ∧ ∃ σ',
        ((r.1 = .Ok () ∧ (.ok (), σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1 ∧ R r.2.1 r.2.2 σ') ∨
          (r.1 = .Err .Preempted ∧ (.error (), σ') ∈ ((preemptionPoint (Z := Unit)).run σ).1 ∧
            Rp r.2.1 r.2.2 σ')) ⦄

end

end

end Fl4ProofsA64.P3
