/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 TCB core, base**: two runs of a user-context computation on a readable thread, and of
`rescheduleRequired` after it.

`asUser_rr`: for a deterministic user computation the readable thread's TCB is equal, so both runs get the same result and write the same
TCB. `RschPre` is what `rescheduleRequired_rrX` asks of the first state ([S]/[P]: a pending switch target and its scheduling context are
readable); a write that keeps each thread's context pointer keeps it. No [J]/[W].
-/
import Fl4Proofs.P4.ConfSchedChkX1
import Fl4Proofs.P4.ConfUtArchX
import Fl4Proofs.P4.ConfIrqX
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.AcTcbBase

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### Deterministic user computations -/

/-- At most one outcome from every context. -/
def UDet {α : Type} (m : UserMonad α) : Prop := ∀ u, (m u).1.Subsingleton

theorem UDet.pure {α : Type} (a : α) : UDet (NonDet.pure a : UserMonad α) := fun _ => Set.subsingleton_singleton

theorem UDet.gets {α : Type} (f : UserContext → α) : UDet (NonDet.gets f : UserMonad α) := fun _ => Set.subsingleton_singleton

theorem UDet.modify (f : UserContext → UserContext) : UDet (NonDet.modify f) := fun _ => Set.subsingleton_singleton

theorem UDet.bind {α β : Type} {m : UserMonad α} {k : α → UserMonad β} (hm : UDet m) (hk : ∀ a, UDet (k a)) :
    UDet (NonDet.bind m k) := by
  intro u x hx y hy
  obtain ⟨a, ha, hx'⟩ := hx
  obtain ⟨b, hb, hy'⟩ := hy
  obtain rfl := hm u ha hb
  exact hk a.1 a.2 hx' hy'

theorem UDet.mapM {α β : Type} {f : α → UserMonad β} (hf : ∀ a, UDet (f a)) : ∀ l : List α, UDet (NonDet.mapM f l)
  | [] => UDet.pure _
  | a :: rest => UDet.bind (hf a) fun _ => UDet.bind (UDet.mapM hf rest) fun _ => UDet.pure _

theorem UDet.zipWithM {α β γ : Type} {f : α → β → UserMonad γ} (hf : ∀ a b, UDet (f a b)) :
    ∀ (l : List α) (m : List β), UDet (NonDet.zipWithM f l m)
  | a :: ra, b :: rb => UDet.bind (hf a b) fun _ => UDet.bind (UDet.zipWithM hf ra rb) fun _ => UDet.pure _
  | [], _ => UDet.pure _
  | _ :: _, [] => UDet.pure _

theorem UDet.getRegister (r : Register) : UDet (getRegister r) := UDet.gets _

theorem UDet.setRegister (r : Register) (v : Word) : UDet (setRegister r v) := UDet.modify _

/-! ### `asUser` -/

theorem xtb_asUser_mem {α : Type} {f : UserMonad α} {t : ObjRef} {σ : State DetExt} {y : α × State DetExt}
    (h : y ∈ ((asUser t f : SMonad DetExt α) σ).1) :
    ∃ x uc', σ.kheap t = some (.tcb x) ∧ (y.1, uc') ∈ (f (archTcbContextGet x.tcbArch)).1 ∧
      y.2 = updHeap σ t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) := by
  unfold asUser at h
  obtain ⟨⟨x, s1⟩, hy1, h1⟩ := bind_mem h
  obtain ⟨hx, e1⟩ := getsThe_mem' hy1
  simp only at hx e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, hy3, h3⟩ := bind_mem h2
  have hs3 : s3 = s1 := hy3.2
  have hin : (a, uc') ∈ (f (archTcbContextGet x.tcbArch)).1 := hy3.1
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨old, hold, e5⟩ := setObject_memC hy5
  have e5' : s5 = updHeap s3 t (.tcb { x with tcbArch := archTcbContextSet uc' x.tcbArch }) := (Prod.mk.inj e5).2
  have e6 := pure_mem h5
  refine ⟨x, uc', getTcb_some hx, ?_, ?_⟩
  · rw [e6]; exact hin
  · rw [e6, e5', hs3, e1]

/-- The state `asUser` leaves: one TCB rewritten, its context pointer and everything outside `tcbArch` kept. -/
def ArchWr (t : ObjRef) (σ τ : State DetExt) : Prop :=
  ∃ x ar, σ.kheap t = some (.tcb x) ∧ τ = updHeap σ t (.tcb { x with tcbArch := ar })

theorem asUser_rr {α : Type} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} (hp : aag.canRead p) {f : UserMonad α} (hf : UDet f) : ERun aag l (asUser p f : SMonad DetExt α) s t := by
  intro x hx y hy
  obtain ⟨tx, ux, hk, hm, ex⟩ := xtb_asUser_mem hx
  obtain ⟨ty, uy, hk', hm', ey⟩ := xtb_asUser_mem hy
  have e : s.kheap p = t.kheap p := xcl_kheap hI hA (Or.inl hp)
  rw [hk, hk'] at e
  obtain rfl : tx = ty := by cases e; rfl
  obtain ⟨e1, e2⟩ := Prod.mk.inj (hf _ hm hm')
  subst e2
  refine ⟨e1, ?_⟩
  rw [ex, ey]
  exact ⟨xca_reads_write hI p _, xca_affects_write hA p _⟩

theorem asUser_wr {α : Type} {f : UserMonad α} {p : ObjRef} {σ : State DetExt} {y : α × State DetExt}
    (h : y ∈ ((asUser p f : SMonad DetExt α) σ).1) : ArchWr p σ y.2 := by
  obtain ⟨x, uc, hk, -, e⟩ := xtb_asUser_mem h
  exact ⟨x, _, hk, e⟩

/-! ### `rescheduleRequired` after it -/

/-- What `rescheduleRequired` asks of the first state. -/
structure RschPre (aag : PASX L) (σ : State DetExt) : Prop where
  sw : SwOkX aag σ
  sc : ∀ p x sc, σ.schedulerAction = .switchThread p → σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc

theorem RschPre.archWr {aag : PASX L} {σ τ : State DetExt} {p : ObjRef} (h : RschPre aag σ) (w : ArchWr p σ τ) : RschPre aag τ := by
  obtain ⟨x, ar, hk, rfl⟩ := w
  refine ⟨h.sw, fun q y sc ha hq hs => ?_⟩
  by_cases e : q = p
  · subst e
    have hq' : some (KernelObject.tcb { x with tcbArch := ar }) = some (.tcb y) := by
      rw [← hq]; show _ = Function.update σ.kheap q (some (.tcb { x with tcbArch := ar })) q; rw [Function.update_self]
    cases hq'
    exact h.sc q x sc ha hk hs
  · have hq' : σ.kheap q = some (.tcb y) := by
      rw [← hq]; exact (Function.update_of_ne e _ _).symm
    exact h.sc q y sc ha hq' hs

theorem resched_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (h : RschPre aag s) : ERun aag l (rescheduleRequired : SMonad DetExt Unit) s t := fun x hx y hy => by
  have r := rescheduleRequired_rrX aag l hI hA h.sw h.sc hx hy
  exact ⟨rfl, r.1, r.2.1⟩

end

end Fl4Proofs.P4
