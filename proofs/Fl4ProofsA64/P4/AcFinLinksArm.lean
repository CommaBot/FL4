/-
P4 (DESIGN.md §9), S2f, AArch64: **`Links` across the cancellation steps** (`P4/AcFinLinks`, `P4/AcFinLinksFin`). `KL m`:
every outcome of `m` is link-keeping (`LK`: every SC's `scNtfn` and every notification's `ntfnSc` kept, no such object
appears or vanishes) and cap-keeping (`CapKeepS`). The `KB` leaves are `KL`; the queue and thread-state writes of
`cancelAllIpc`, `cancelAllSignals`, `cancelIpc`, `suspend`, `replyRemove` are too. No premises.
-/
import Fl4ProofsA64.P4.AcFinLinksFin
import Fl4ProofsA64.P4.AcFinBlkFin

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

theorem LK.of_kheap {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) : LK σ σ' where
  sc p y k h := ⟨y, k, by rw [← e]; exact h, rfl⟩
  scF p y k h := ⟨y, k, by rw [e]; exact h, rfl⟩
  nt p z h := ⟨z, by rw [← e]; exact h, rfl⟩
  ntF p z h := ⟨z, by rw [e]; exact h, rfl⟩

/-- Link- and cap-keeping. -/
structure LKC (σ σ' : State Unit) : Prop where
  lk : LK σ σ'
  cap : CapKeepS σ σ'

theorem LKC.trans {σ σ' σ'' : State Unit} (a : LKC σ σ') (b : LKC σ' σ'') : LKC σ σ'' :=
  ⟨a.lk.trans b.lk, fun c hn h => a.cap c hn (b.cap c hn h)⟩

def KL {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, LKC σ x.2

theorem KL.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KL m) (h2 : ∀ a, KL (f a)) :
    KL (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem KL.ofKB {α : Type} {m : SMonad Unit α} (h : KB m) : KL m := fun σ x hx =>
  ⟨⟨(h σ x hx).sc, (h σ x hx).scF, (h σ x hx).nt, (h σ x hx).ntF⟩, (h σ x hx).cap⟩

theorem KL.pure {α : Type} (a : α) : KL (Pure.pure a : SMonad Unit α) := KL.ofKB (KB.pure a)

theorem KL.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : KL m) : KL (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact KL.pure _

theorem KL.maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, KL (f a)) (o : Option α) :
    KL (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact KL.pure _
  | some a => exact h a

theorem KL.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, KL (f a)) : ∀ l, KL (NonDet.mapMx f l)
  | [] => KL.pure ()
  | a :: l => show KL (f a >>= fun _ => NonDet.mapMx f l) from KL.bind (h a) fun _ => KL.mapMx h l

/-! ## The queue and thread-state writes -/

theorem KL.epDequeue (t p : ObjRef) : KL (tcbEpDequeue t p : SMonad Unit Unit) := by
  intro σ x hx
  unfold tcbEpDequeue at hx
  obtain ⟨⟨ep, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getEndpoint_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, hk', e1⟩ := setEndpoint_mem d5
  cases e1
  exact ⟨LK.write hk (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e),
    fun c _ hav => avail_write (new := .endpoint _) hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav⟩

theorem KL.ntfnDequeue (t n : ObjRef) : KL (tcbNtfnDequeue t n : SMonad Unit Unit) := by
  intro σ x hx
  unfold tcbNtfnDequeue at hx
  obtain ⟨⟨nt, s0⟩, hg, d1⟩ := bind_mem hx
  obtain ⟨hk, es⟩ := getNotification_mem hg
  dsimp only at hk es d1
  subst es
  obtain ⟨y2, hy2, d2⟩ := bind_mem d1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, d3⟩ := bind_mem d2
  obtain ⟨hmem, e3⟩ := hy3
  subst e3
  obtain ⟨y4, hy4, d4⟩ := bind_mem d3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨y5, hy5, d5⟩ := bind_mem d4
  have e5 := pure_mem hy5
  subst e5
  dsimp only at hmem d5
  obtain ⟨old, hk', e1⟩ := setNotification_mem d5
  rw [e1]
  exact ⟨LK.write hk (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    (fun z' e => by cases e; exact ⟨nt, rfl, rfl⟩) (fun z e => by cases e; exact ⟨_, rfl, rfl⟩),
    fun c _ hav => avail_write (new := .notification _) hk ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav⟩

/-- Any thread-state write. -/
theorem KL.setState (t : ObjRef) (st : ThreadState) : KL (Fl4SpecA64.setThreadState t st : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.setThreadState at hx
  obtain ⟨⟨u, s1⟩, h2, g2⟩ := bind_mem hx
  obtain ⟨tc, hk, e⟩ := threadSet_memF h2
  have e1 : s1 = updHeap σ t (.tcb { tc with tcbState := st }) := (Prod.mk.inj e).2
  subst e1
  have heap : x.2.kheap = (updHeap σ t (.tcb { tc with tcbState := st })).kheap := setThreadStateAct_kh t _ x g2
  have w : LKC σ (updHeap σ t (.tcb { tc with tcbState := st })) :=
    ⟨LK.write hk (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e),
     fun c _ hav => avail_write (new := .tcb { tc with tcbState := st }) hk
       ⟨rfl, fun _ => ⟨tc, rfl⟩, fun _ _ e => by cases e⟩ c hav⟩
  exact w.trans ⟨LK.of_kheap heap, CapKeepS.of_kheap heap⟩

end

end Fl4ProofsA64.P4
