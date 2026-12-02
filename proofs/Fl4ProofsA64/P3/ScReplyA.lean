/-
P3 (aarch64, A64-P3-MCS gen 12): **the SC half of `bind_sc_reply`** on `SchedSRA` (ruling 02:39Z gen-12 item 1: FL4
`sc.REPLY := r` against l4v `sc_replies := r # _`; x86 `P3/ScCallPushRef`'s `push_donate_refines`, its `set_reply` /
`bindScReply` part, and `P3/ScConsumed`'s `Inv.scUpd` route, ported).

FL4 keeps the head of an SC's reply stack in the SC's `REPLY` word and links the rest through the replies' own words
(IPC's footprint); l4v keeps the whole stack in `sc_replies` and points each reply back with `reply_sc`. The relation
(`ScRelWA.reply`, gen 1) relates the head only, so:

* **`ScRelWA.set_reply`** / `scReplyA_eqS` (x86 `ScRelW.wr_hdr` at `K = 32`): writing the `REPLY` word `v` relates the SC
  to the spec's SC with any reply list `l` whose head is `optRefS v`.
* `repStA` / **`setScReplies_eqA`**: l4v `set_sc_obj_ref sc_replies_update` has the single outcome `repStA`.
* **`SchedSRA.setReplyA`** (the SC step): `SchedSRA` after the write and `repStA`, with the frame `MFrA` (a corollary of
  gen 9's `SchedSRA.scObjA`: refills, refill max, period and TCB of the SC kept, the `CORE` word kept).
* **`sc_set_replyA`**: the program `obj.Sc.set_reply` against `set_sc_obj_ref sc_replies_update`.
* The reply objects (l4v `reply_sc`; IPC's objects, outside `SKeepA`): `setReplySc_eqA` (l4v `set_reply_obj_ref
  reply_sc_update` of a reply object), `rscA` (that update, the identity on a non-reply), **`SStepA.replyA`** (a reply
  object update is an `SStepA` step blocking nothing) and **`SchedSRA.rscA`** (it keeps `SchedSRA`, FL4 unchanged).
* **`bindScReply_eqA`** / `bindStA`: l4v `bind_sc_reply N R` of an SC whose head reply (if any) and `R` are reply objects
  has the single outcome `bindStA` (`bindStA_kheapN`, `bindStA_kheapR`, `bindStA_kheapH`, `bindStA_kheap`: its heap).
* **`bind_sc_replyA`** (the SC half of `reply_push`'s `bind_sc_reply`): FL4 `obj.Sc.set_reply sc r` (`r ≠ 0`) against
  l4v `bind_sc_reply (scNameA m sc) (specPtr r)`: single outcome `bindStA`, `SchedSRA` after, FL4 writing in `MWrA`,
  the spec changing that SC's `sc_replies` and the two replies' `reply_sc` only (`SSzA`, the TCBs kept).

No named premise. Hypotheses: `hc` (`sc ∈ Z.C`), `hl` (the new list's head is the word written).
-/
import Fl4ProofsA64.P3.ScDonFromA
import Fl4ProofsA64.P3.ScFrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec -/

section Spec
open Fl4SpecA64

/-- The spec state after `sc_replies := l` at the SC `N`. -/
def repStA (σ : State Unit) (N : ObjRef) (xs : SchedContext) (ns : Nat) (l : List ObjRef) : State Unit :=
  updKSc σ N (.schedContext { xs with scReplies := l } ns)

/-- l4v `set_sc_obj_ref sc_replies_update N l`. -/
theorem setScReplies_eqA {σ : State Unit} {N : ObjRef} {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap N = some (.schedContext xs ns)) (l : List ObjRef) :
    setScObjRef (Z := Unit) scRepliesUpdate N l σ = ({((), repStA σ N xs ns l)}, False) :=
  updateSchedContext_eqA hk _

theorem partialInv_replyA (x : Reply) : partialInv KernelObject.reply (.reply x) = some x := by
  have hu : ∃! y, KernelObject.reply y = .reply x := ⟨x, rfl, fun y h => by cases h; rfl⟩
  unfold partialInv The
  simp only [hu, ↓reduceIte, ↓reduceDIte]
  have h := (Classical.choose_spec hu).1
  injection h with h
  rw [h]

theorem getSimpleKo_replyA {σ : State Unit} {p : ObjRef} {x : Reply} (hk : σ.kheap p = some (.reply x)) :
    getSimpleKo (Z := Unit) KernelObject.reply p σ = ({(x, σ)}, False) := by
  unfold getSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit) (isSimpleType (.reply x)) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  simp only [partialInv_replyA]; rfl

/-- l4v `set_reply_obj_ref reply_sc_update p v` of a reply object. -/
theorem setReplySc_eqA {σ : State Unit} {p : ObjRef} {x : Reply} (hk : σ.kheap p = some (.reply x))
    (v : Option ObjRef) :
    setReplyObjRef (Z := Unit) replyScUpdate p v σ =
      ({((), updKSc σ p (.reply { x with replySc := v }))}, False) := by
  show updateSkObjRef KernelObject.reply replyScUpdate p v σ = _
  unfold updateSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_replyA hk)]
  unfold setSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit) (isSimpleType (.reply x)) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit)
    (partialInv KernelObject.reply (.reply x) ≠ none) σ = ({((), σ)}, False) by
      simp [Fl4Spec.NonDet.assert, partialInv_replyA])]
  exact setObject_eqSc hk rfl

/-- `reply_sc := v` at `p` when `p` is a reply object (the identity otherwise). -/
def rscA (σ : State Unit) (p : ObjRef) (v : Option ObjRef) : State Unit :=
  match σ.kheap p with
  | some (.reply x) => updKSc σ p (.reply { x with replySc := v })
  | _ => σ

theorem rscA_of {σ : State Unit} {p : ObjRef} {x : Reply} (hk : σ.kheap p = some (.reply x)) (v : Option ObjRef) :
    rscA σ p v = updKSc σ p (.reply { x with replySc := v }) := by
  unfold rscA; rw [hk]

/-- `rscA` keeps every object but a reply at `p`, which stays a reply. -/
theorem rscA_kheap (σ : State Unit) (p : ObjRef) (v : Option ObjRef) (q : ObjRef) :
    ((rscA σ p v).kheap q = σ.kheap q) ∨
      (q = p ∧ ∃ x, σ.kheap p = some (.reply x) ∧ (rscA σ p v).kheap q = some (.reply { x with replySc := v })) := by
  unfold rscA
  split
  · rename_i x hx
    by_cases e : q = p
    · subst e; exact Or.inr ⟨rfl, x, hx, by simp [updKSc]⟩
    · exact Or.inl (by simp [updKSc, e])
  · exact Or.inl rfl

theorem rscA_ne {σ : State Unit} {p q : ObjRef} (v : Option ObjRef) (h : q ≠ p) :
    (rscA σ p v).kheap q = σ.kheap q := by
  rcases rscA_kheap σ p v q with e | ⟨e, -⟩
  · exact e
  · exact absurd e h

theorem rscA_fields (σ : State Unit) (p : ObjRef) (v : Option ObjRef) : rscA σ p v = { σ with kheap := (rscA σ p v).kheap } := by
  unfold rscA; split <;> rfl

/-- **A reply object's `reply_sc` update is an `SStepA` step blocking nothing.** -/
theorem SStepA.replyA (σ : State Unit) (p : ObjRef) (v : Option ObjRef) :
    SStepA σ (rscA σ p v) ∧ NoBlockESc σ (rscA σ p v) := by
  have hk : ∀ q, (∀ x, σ.kheap q ≠ some (.reply x)) → (rscA σ p v).kheap q = σ.kheap q := by
    intro q hq
    rcases rscA_kheap σ p v q with e | ⟨rfl, x, hx, -⟩
    · exact e
    · exact absurd hx (hq x)
  have hk' : ∀ q o, (rscA σ p v).kheap q = some o → (∀ x, o ≠ .reply x) → σ.kheap q = some o := by
    intro q o hq ho
    rcases rscA_kheap σ p v q with e | ⟨-, x, -, e⟩
    · rw [← e]; exact hq
    · rw [e] at hq; cases hq; exact absurd rfl (ho _)
  have hf := rscA_fields σ p v
  refine ⟨⟨?_, ?_, ?_, ?_, fun q y n hq => hk q (fun x h => by rw [hq] at h; cases h),
    fun q x hq => ⟨x, by rw [hk q (fun x' h => by rw [hq] at h; cases h)]; exact hq, rfl, rfl, rfl⟩,
    fun q y n hq => (hk' q _ hq (fun _ h => by cases h)).trans hq.symm,
    fun q y hq => ⟨y, hk' q _ hq (fun _ h => by cases h)⟩,
    fun q y hq => ⟨y, hk' q _ hq (fun _ h => by cases h), rfl⟩⟩, fun q x y h1 h2 => Or.inl ?_⟩
  · rw [hf]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hf]
  · rw [hf]
  · rw [hf]
  · rw [hk' q _ h2 (fun _ h => by cases h)] at h1; cases h1; exact ⟨rfl, id⟩

end Spec

/-! ## The `REPLY` word -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem scReplyA_eqS (sc : U64) : scReplyA sc = scWA sc 32#u64 := by unfold scReplyA scWA layout.sc.REPLY; rfl

/-- **Writing an SC's `REPLY` word** (x86 `ScRelW.wr_hdr` at `K = 32`): the spec's SC with any reply list headed by
`optRefS v`. -/
theorem ScRelWA.set_reply {ii : Prop} {s : S} {sc : U64} {x : Fl4SpecA64.SchedContext} {n : Nat}
    (h : ScRelWA st ii s sc x n) (v : U64) (l : List Fl4SpecA64.ObjRef) (hl : l.head? = optRefS v) :
    ScRelWA st ii (L.wr s (scWA sc 32#u64) v) sc { x with scReplies := l } n ∧
      WritesIn st s (L.wr s (scWA sc 32#u64) v) (ScObjA sc n) := by
  obtain ⟨hst, ep, em, hw, hv, hwr⟩ := h.wr_hdr (K := 32#u64) (Or.inr (Or.inr (Or.inl rfl))) v
  have k : ∀ K : U64, K.val < 96 → K.val % 8 = 0 → K.val ≠ 32 →
      L.mem (L.wr s (scWA sc 32#u64) v) (scWA sc K) = L.mem s (scWA sc K) :=
    fun K h1 h2 h3 => hw K h1 h2 (fun e => h3 (by subst e; simp))
  refine ⟨⟨h.pl, by rw [ep]; exact h.period, by rw [k 8#u64 (by simp) (by simp) (by simp)]; exact h.consumed,
    by rw [k 24#u64 (by simp) (by simp) (by simp)]; exact h.tcb, by rw [hv]; exact hl,
    by rw [k 40#u64 (by simp) (by simp) (by simp)]; exact h.ntfn,
    by rw [k 48#u64 (by simp) (by simp) (by simp)]; exact h.badge,
    by rw [k 56#u64 (by simp) (by simp) (by simp)]; exact h.yieldFrom,
    by rw [k 64#u64 (by simp) (by simp) (by simp)]; exact h.sporadic,
    fun h0 => by rw [em]; exact h.spor (by rwa [k 64#u64 (by simp) (by simp) (by simp)] at h0),
    fun h0 => by rw [em]; exact h.idle h0, by rw [em]; exact h.max, fun h0 => ?_⟩, hwr⟩
  have h0' : (L.rmax s sc).val ≠ 0 := by rwa [em] at h0
  have h1 := h.act h0'
  exact ⟨(hst h0').1, by rw [ep]; exact h1.period, by rw [k 8#u64 (by simp) (by simp) (by simp)]; exact h1.consumed,
    by rw [k 24#u64 (by simp) (by simp) (by simp)]; exact h1.tcb, by rw [hv]; exact hl,
    by rw [k 40#u64 (by simp) (by simp) (by simp)]; exact h1.ntfn,
    by rw [k 48#u64 (by simp) (by simp) (by simp)]; exact h1.badge,
    by rw [k 56#u64 (by simp) (by simp) (by simp)]; exact h1.yieldFrom,
    by rw [k 64#u64 (by simp) (by simp) (by simp)]; exact h1.sporadic, by rw [em]; exact h1.max,
    by rw [(hst h0').2]; exact h1.refills⟩

/-- **The SC step** (module docstring): `SchedSRA` and `MFrA` after `sc.REPLY := v` / `sc_replies := l`. -/
theorem SchedSRA.setReplyA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (v : U64) (l : List Fl4SpecA64.ObjRef) (hl : l.head? = optRefS v) :
    SchedSRA st Z m κ (L.wr s (scReplyA sc) v) (repStA σ (scNameA m sc) x n l) ∧
      MFrA (st := st) Z m s (L.wr s (scReplyA sc) v) σ (repStA σ (scNameA m sc) x n l) := by
  obtain ⟨x0, n0, hk0, hx⟩ := H.scr.sc sc hc
  rw [hk] at hk0; cases hk0
  rw [scReplyA_eqS]
  obtain ⟨hx', hw⟩ := hx.set_reply v l hl
  have h32 := hx.hdr (K := 32#u64) (by simp) (by simp)
  have h16 := hx.hdr (K := 16#u64) (by simp) (by simp)
  obtain ⟨-, -, hfit⟩ := hx.bounds
  have hcc : L.mem (L.wr s (scWA sc 32#u64) v) (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [show scCoreA sc = scWA sc 16#u64 by unfold scCoreA scWA layout.sc.CORE; rfl]
    refine L.mem_wr_ne h32.1 h16.1 ?_
    rw [scWA_val (sc := sc) (K := 32#u64) (by simp; omega), scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
    simp
  refine ⟨H.scObjA hc hk hw hx' rfl rfl rfl rfl hcc, hw.mono fun b hb => mwr_scObj hc hk hb,
    SKeepA.of_obj fun q o hq ho => ?_, SSzA.of_upd hk rfl⟩
  have hne : q ≠ scNameA m sc := fun e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  simp [repStA, updKSc, hne, hq]

/-- **`obj.Sc.set_reply` against `set_sc_obj_ref sc_replies_update`** (module docstring). -/
theorem sc_set_replyA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) (v : U64)
    (l : List Fl4SpecA64.ObjRef) (hl : l.head? = optRefS v) :
    obj.Sc.set_reply st sc s v ⦃ s' => ∃ σ',
      Fl4SpecA64.setScObjRef (Z := Unit) Fl4SpecA64.scRepliesUpdate (scNameA m sc) l σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ MFrA (st := st) Z m s s' σ σ' ⦄ := by
  obtain ⟨x, n, hk, -⟩ := H.scr.sc sc hc
  refine WP.spec_mono (obj.Sc.set_reply.spec s sc v) ?_
  rintro s' rfl
  exact ⟨_, setScReplies_eqA hk l, H.setReplyA hc hk v l hl⟩

/-- **A reply object's `reply_sc` update keeps `SchedSRA`** (FL4 unchanged). -/
theorem SchedSRA.rscA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (p : Fl4SpecA64.ObjRef) (v : Option Fl4SpecA64.ObjRef) :
    SchedSRA st Z m κ s (rscA σ p v) :=
  H.stable (WritesIn.refl s fun _ => False) (fun _ h => h.elim) (SStepA.replyA σ p v).1 (SStepA.replyA σ p v).2

/-- The reply update keeps every SC object (so `SSzA`, the SC names' objects and `MWrA`). -/
theorem rscA_sc {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {v : Option Fl4SpecA64.ObjRef}
    {q : Fl4SpecA64.ObjRef} {y : Fl4SpecA64.SchedContext} {n : Nat} :
    (rscA σ p v).kheap q = some (.schedContext y n) ↔ σ.kheap q = some (.schedContext y n) := by
  rcases rscA_kheap σ p v q with e | ⟨rfl, x, hx, e⟩
  · rw [e]
  · rw [e, hx]; constructor <;> intro h <;> cases h

end

end

end Fl4ProofsA64.P3.Sched
