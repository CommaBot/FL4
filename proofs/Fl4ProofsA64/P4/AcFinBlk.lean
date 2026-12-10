/-
P4 (DESIGN.md §9), S2f, AArch64: **"blocked ⇒ in queue" across finalisation, the state-keeping steps.**
`BlkQ σ` is `AcInvQA`'s two universal fields `blkEp` / `blkNtfn`. `BR σ σ'` says `σ'` keeps every thread's state, every
endpoint queue and every waiting-notification queue of `σ` and has no TCB `σ` lacks; it implies `BlkQ σ → BlkQ σ'`.
`KB m`: every outcome of `m` is `BR`-related to its start (no `FinK`, no premise). The leaves mirror `KT` (`P4/AcFinInvCancel`).
-/
import Fl4ProofsA64.P4.AcFinInvVcpu
import Fl4ProofsA64.P4.AcFinInvCancel
import Fl4ProofsA64.P4.AcInvQA

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

/-- **Blocked ⇒ in queue**: `AcInvQA.blkEp` and `AcInvQA.blkNtfn`. -/
structure BlkQ (σ : State Unit) : Prop where
  ep : ∀ t x e, σ.kheap t = some (.tcb x) → epBlocked x.tcbState = some e →
    ∃ y, σ.kheap e = some (.endpoint y) ∧ t ∈ y.epQueue
  ntfn : ∀ t x n, σ.kheap t = some (.tcb x) → x.tcbState = .blockedOnNotification n →
    ∃ y q, σ.kheap n = some (.notification y) ∧ y.ntfnObj = .waitingNtfn q ∧ t ∈ q

theorem AcInvQA.blkQ {σ : State Unit} (h : AcInvQA σ) : BlkQ σ := ⟨h.blkEp, h.blkNtfn⟩

/-- `σ'` keeps thread states, endpoint queues and waiting queues of `σ`, and has no new TCBs. -/
structure BR (σ σ' : State Unit) : Prop where
  tcb : ∀ t x', σ'.kheap t = some (.tcb x') → ∃ x, σ.kheap t = some (.tcb x) ∧ x'.tcbState = x.tcbState
  ep : ∀ p y, σ.kheap p = some (.endpoint y) → ∃ y', σ'.kheap p = some (.endpoint y') ∧ y'.epQueue = y.epQueue
  ntfn : ∀ p y q, σ.kheap p = some (.notification y) → y.ntfnObj = .waitingNtfn q →
    ∃ y', σ'.kheap p = some (.notification y') ∧ y'.ntfnObj = .waitingNtfn q

theorem BR.refl (σ : State Unit) : BR σ σ where
  tcb _ x h := ⟨x, h, rfl⟩
  ep _ y h := ⟨y, h, rfl⟩
  ntfn _ y q h e := ⟨y, h, e⟩

theorem BR.trans {σ σ' σ'' : State Unit} (a : BR σ σ') (b : BR σ' σ'') : BR σ σ'' where
  tcb t x h := by
    obtain ⟨x1, h1, e1⟩ := b.tcb t x h
    obtain ⟨x0, h0, e0⟩ := a.tcb t x1 h1
    exact ⟨x0, h0, e1.trans e0⟩
  ep p y h := by
    obtain ⟨y1, h1, e1⟩ := a.ep p y h
    obtain ⟨y2, h2, e2⟩ := b.ep p y1 h1
    exact ⟨y2, h2, e2.trans e1⟩
  ntfn p y q h e := by
    obtain ⟨y1, h1, e1⟩ := a.ntfn p y q h e
    exact b.ntfn p y1 q h1 e1

theorem BR.of_kheap {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) : BR σ σ' where
  tcb _ x h := ⟨x, by rw [← e]; exact h, rfl⟩
  ep _ y h := ⟨y, by rw [e]; exact h, rfl⟩
  ntfn _ y q h e' := ⟨y, by rw [e]; exact h, e'⟩

theorem BlkQ.of_BR {σ σ' : State Unit} (h : BlkQ σ) (r : BR σ σ') : BlkQ σ' where
  ep t x e hx he := by
    obtain ⟨x0, h0, es⟩ := r.tcb t x hx
    obtain ⟨y, hy, hq⟩ := h.ep t x0 e h0 (es ▸ he)
    obtain ⟨y', hy', eq⟩ := r.ep e y hy
    exact ⟨y', hy', eq ▸ hq⟩
  ntfn t x n hx he := by
    obtain ⟨x0, h0, es⟩ := r.tcb t x hx
    obtain ⟨y, q, hy, hq, hm⟩ := h.ntfn t x0 n h0 (es ▸ he)
    obtain ⟨y', hy', eq⟩ := r.ntfn n y q hy hq
    exact ⟨y', q, hy', eq, hm⟩

/-- A write of one object that keeps the facts `BR` speaks of. -/
theorem BR.write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (ht : ∀ x', new = .tcb x' → ∃ x, old = .tcb x ∧ x'.tcbState = x.tcbState)
    (he : ∀ y, old = .endpoint y → ∃ y', new = .endpoint y' ∧ y'.epQueue = y.epQueue)
    (hn : ∀ y q, old = .notification y → y.ntfnObj = .waitingNtfn q →
      ∃ y', new = .notification y' ∧ y'.ntfnObj = .waitingNtfn q) : BR σ (updHeap σ p new) where
  tcb t x' h := by
    by_cases e : t = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨x, ho, es⟩ := ht x' (Option.some.inj h)
      exact ⟨x, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨x', h, rfl⟩
  ep q y h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨y', hn', eq⟩ := he y (Option.some.inj h)
      exact ⟨y', by rw [upd_eq, hn'], eq⟩
    · exact ⟨y, by rw [upd_ne e]; exact h, rfl⟩
  ntfn q y qs h hq := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨y', hn', eq⟩ := hn y qs (Option.some.inj h) hq
      exact ⟨y', by rw [upd_eq, hn'], eq⟩
    · exact ⟨y, by rw [upd_ne e]; exact h, hq⟩

/-- The cap is queue-naming or a scheduling-context cap. -/
def NamesQS (c : Cap) : Prop := NamesQ c ∨ ∃ sc n, c = .schedContextCap sc n

/-- Every queue-naming or SC cap of `σ'` is one of `σ`. -/
def CapKeepS (σ σ' : State Unit) : Prop := ∀ c, NamesQS c → Avail σ' c → Avail σ c

theorem CapKeepS.of_kheap {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) : CapKeepS σ σ' :=
  fun c _ h => (avail_kh e c).1 h

theorem not_namesQS_null : ¬ NamesQS .nullCap := fun h => by
  rcases h with (⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, e⟩) | ⟨_, _, e⟩ <;> cases e

theorem ZombieOrNull.not_namesQS {c : Cap} (h : ZombieOrNull c) : ¬ NamesQS c := fun hn => by
  rcases hn with hq | ⟨sc, n, e⟩
  · exact h.not_namesQ hq
  · rcases h with rfl | ⟨_, _, _, rfl⟩ <;> cases e

/-- `BR` and the link fields `Links` reads: SC `scNtfn` and notification `ntfnSc` are kept, no object of those kinds
appears or vanishes, and no queue-naming cap appears. -/
structure BRL (σ σ' : State Unit) : Prop extends BR σ σ' where
  sc : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scNtfn = y.scNtfn
  scF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scNtfn = y.scNtfn
  nt : ∀ p z', σ'.kheap p = some (.notification z') →
    ∃ z, σ.kheap p = some (.notification z) ∧ z'.ntfnSc = z.ntfnSc
  ntF : ∀ p z, σ.kheap p = some (.notification z) →
    ∃ z', σ'.kheap p = some (.notification z') ∧ z'.ntfnSc = z.ntfnSc
  scY : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scYieldFrom = y.scYieldFrom
  scYF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scYieldFrom = y.scYieldFrom
  tcY : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbYieldTo = x.tcbYieldTo
  tcYF : ∀ p x, σ.kheap p = some (.tcb x) → ∃ x', σ'.kheap p = some (.tcb x') ∧ x'.tcbYieldTo = x.tcbYieldTo
  cap : CapKeepS σ σ'

theorem BRL.refl (σ : State Unit) : BRL σ σ where
  toBR := BR.refl σ
  sc _ y k h := ⟨y, k, h, rfl⟩
  scF _ y k h := ⟨y, k, h, rfl⟩
  nt _ z h := ⟨z, h, rfl⟩
  ntF _ z h := ⟨z, h, rfl⟩
  scY _ y k h := ⟨y, k, h, rfl⟩
  scYF _ y k h := ⟨y, k, h, rfl⟩
  tcY _ x h := ⟨x, h, rfl⟩
  tcYF _ x h := ⟨x, h, rfl⟩
  cap _ _ h := h

theorem BRL.trans {σ σ' σ'' : State Unit} (a : BRL σ σ') (b : BRL σ' σ'') : BRL σ σ'' where
  toBR := a.toBR.trans b.toBR
  sc p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := b.sc p y k h
    obtain ⟨y0, k0, h0, e0⟩ := a.sc p y1 k1 h1
    exact ⟨y0, k0, h0, e1.trans e0⟩
  scF p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := a.scF p y k h
    obtain ⟨y2, k2, h2, e2⟩ := b.scF p y1 k1 h1
    exact ⟨y2, k2, h2, e2.trans e1⟩
  nt p z h := by
    obtain ⟨z1, h1, e1⟩ := b.nt p z h
    obtain ⟨z0, h0, e0⟩ := a.nt p z1 h1
    exact ⟨z0, h0, e1.trans e0⟩
  ntF p z h := by
    obtain ⟨z1, h1, e1⟩ := a.ntF p z h
    obtain ⟨z2, h2, e2⟩ := b.ntF p z1 h1
    exact ⟨z2, h2, e2.trans e1⟩
  scY p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := b.scY p y k h
    obtain ⟨y0, k0, h0, e0⟩ := a.scY p y1 k1 h1
    exact ⟨y0, k0, h0, e1.trans e0⟩
  scYF p y k h := by
    obtain ⟨y1, k1, h1, e1⟩ := a.scYF p y k h
    obtain ⟨y2, k2, h2, e2⟩ := b.scYF p y1 k1 h1
    exact ⟨y2, k2, h2, e2.trans e1⟩
  tcY p x h := by
    obtain ⟨x1, h1, e1⟩ := b.tcY p x h
    obtain ⟨x0, h0, e0⟩ := a.tcY p x1 h1
    exact ⟨x0, h0, e1.trans e0⟩
  tcYF p x h := by
    obtain ⟨x1, h1, e1⟩ := a.tcYF p x h
    obtain ⟨x2, h2, e2⟩ := b.tcYF p x1 h1
    exact ⟨x2, h2, e2.trans e1⟩
  cap c hn h := a.cap c hn (b.cap c hn h)

theorem BRL.of_kheap {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) : BRL σ σ' where
  toBR := BR.of_kheap e
  sc p y k h := ⟨y, k, by rw [← e]; exact h, rfl⟩
  scF p y k h := ⟨y, k, by rw [e]; exact h, rfl⟩
  nt p z h := ⟨z, by rw [← e]; exact h, rfl⟩
  ntF p z h := ⟨z, by rw [e]; exact h, rfl⟩
  scY p y k h := ⟨y, k, by rw [← e]; exact h, rfl⟩
  scYF p y k h := ⟨y, k, by rw [e]; exact h, rfl⟩
  tcY p x h := ⟨x, by rw [← e]; exact h, rfl⟩
  tcYF p x h := ⟨x, by rw [e]; exact h, rfl⟩
  cap := CapKeepS.of_kheap e

/-- A write of one object that keeps the facts `BRL` speaks of. -/
theorem BRL.write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (ht : ∀ x', new = .tcb x' → ∃ x, old = .tcb x ∧ x'.tcbState = x.tcbState)
    (he : ∀ y, old = .endpoint y → ∃ y', new = .endpoint y' ∧ y'.epQueue = y.epQueue)
    (hn : ∀ y q, old = .notification y → y.ntfnObj = .waitingNtfn q →
      ∃ y', new = .notification y' ∧ y'.ntfnObj = .waitingNtfn q)
    (hsc : ∀ y' k', new = .schedContext y' k' → ∃ y k, old = .schedContext y k ∧ y'.scNtfn = y.scNtfn)
    (hscF : ∀ y k, old = .schedContext y k → ∃ y' k', new = .schedContext y' k' ∧ y'.scNtfn = y.scNtfn)
    (hnt : ∀ z', new = .notification z' → ∃ z, old = .notification z ∧ z'.ntfnSc = z.ntfnSc)
    (hntF : ∀ z, old = .notification z → ∃ z', new = .notification z' ∧ z'.ntfnSc = z.ntfnSc)
    (htY : ∀ x', new = .tcb x' → ∃ x, old = .tcb x ∧ x'.tcbYieldTo = x.tcbYieldTo)
    (htYF : ∀ x, old = .tcb x → ∃ x', new = .tcb x' ∧ x'.tcbYieldTo = x.tcbYieldTo)
    (hscY : ∀ y' k', new = .schedContext y' k' → ∃ y k, old = .schedContext y k ∧ y'.scYieldFrom = y.scYieldFrom)
    (hscYF : ∀ y k, old = .schedContext y k → ∃ y' k', new = .schedContext y' k' ∧ y'.scYieldFrom = y.scYieldFrom)
    (hcap : CapKeepS σ (updHeap σ p new)) : BRL σ (updHeap σ p new) where
  toBR := BR.write hold ht he hn
  sc q y' k' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨y, k, ho, es⟩ := hsc y' k' (Option.some.inj h)
      exact ⟨y, k, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨y', k', h, rfl⟩
  scF q y k h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨y', k', hn', es⟩ := hscF y k (Option.some.inj h)
      exact ⟨y', k', by rw [upd_eq, hn'], es⟩
    · exact ⟨y, k, by rw [upd_ne e]; exact h, rfl⟩
  nt q z' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨z, ho, es⟩ := hnt z' (Option.some.inj h)
      exact ⟨z, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨z', h, rfl⟩
  ntF q z h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨z', hn', es⟩ := hntF z (Option.some.inj h)
      exact ⟨z', by rw [upd_eq, hn'], es⟩
    · exact ⟨z, by rw [upd_ne e]; exact h, rfl⟩
  scY q y' k' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨y, k, ho, es⟩ := hscY y' k' (Option.some.inj h)
      exact ⟨y, k, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨y', k', h, rfl⟩
  scYF q y k h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨y', k', hn', es⟩ := hscYF y k (Option.some.inj h)
      exact ⟨y', k', by rw [upd_eq, hn'], es⟩
    · exact ⟨y, k, by rw [upd_ne e]; exact h, rfl⟩
  tcY q x' h := by
    by_cases e : q = p
    · subst e
      rw [upd_eq] at h
      obtain ⟨x, ho, es⟩ := htY x' (Option.some.inj h)
      exact ⟨x, ho ▸ hold, es⟩
    · rw [upd_ne e] at h
      exact ⟨x', h, rfl⟩
  tcYF q x h := by
    by_cases e : q = p
    · subst e
      rw [hold] at h
      obtain ⟨x', hn', es⟩ := htYF x (Option.some.inj h)
      exact ⟨x', by rw [upd_eq, hn'], es⟩
    · exact ⟨x, by rw [upd_ne e]; exact h, rfl⟩
  cap := hcap

/-- `m` is `BRL`-related to its start in every outcome. -/
def KB {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, BRL σ x.2

/-- The blocked-queue part only (steps that move a notification's or context's link). -/
def KBb {α : Type} (m : SMonad Unit α) : Prop := ∀ σ, ∀ x ∈ (m σ).1, BR σ x.2

theorem KB.toB {α : Type} {m : SMonad Unit α} (h : KB m) : KBb m := fun σ x hx => (h σ x hx).toBR

theorem KBb.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KBb m) (h2 : ∀ a, KBb (f a)) :
    KBb (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem KB.bind {α β : Type} {m : SMonad Unit α} {f : α → SMonad Unit β} (h1 : KB m) (h2 : ∀ a, KB (f a)) :
    KB (m >>= f) := fun σ x hx => by
  obtain ⟨y, hy, hx'⟩ := bind_mem hx
  exact (h1 σ y hy).trans (h2 y.1 y.2 x hx')

theorem KB.ofKH {α : Type} {m : SMonad Unit α} (h : KH m) : KB m := fun σ x hx => BRL.of_kheap (h σ x hx).1
theorem KB.pure {α : Type} (a : α) : KB (Pure.pure a : SMonad Unit α) := KB.ofKH (KH.pure a)
theorem KB.gets {α : Type} (f : State Unit → α) : KB (NonDet.gets f : SMonad Unit α) := KB.ofKH (KH.gets f)
theorem KB.modify (f : State Unit → State Unit) (h : ∀ s, (f s).kheap = s.kheap)
    (a : ∀ s, (f s).archState.armAsidTable = s.archState.armAsidTable := by intro; rfl) :
    KB (NonDet.modify f : SMonad Unit Unit) := KB.ofKH (KH.modify f h a)
theorem KB.doMachineOp {α : Type} (m : NonDet MachineState α) : KB (Fl4SpecA64.doMachineOp m : SMonad Unit α) :=
  KB.ofKH (KH.doMachineOp m)
theorem KB.same {α : Type} {m : SMonad Unit α} (h : ∀ σ, ∀ x ∈ (m σ).1, x.2 = σ) : KB m :=
  KB.ofKH fun σ x hx => by rw [h σ x hx]; exact HeapSame.refl _
theorem KB.assert (c : Prop) : KB (NonDet.assert c : SMonad Unit Unit) := KB.same fun σ x hx => by
  obtain ⟨-, e⟩ := hx
  rw [e]
theorem KB.get : KB (NonDet.get : SMonad Unit (State Unit)) := KB.same fun σ x hx => by
  have e : x = (σ, σ) := hx
  rw [e]
theorem KB.fail {α : Type} : KB (NonDet.fail : SMonad Unit α) := fun σ x hx => by simp [NonDet.fail] at hx
theorem KB.assertOpt {α : Type} (o : Option α) : KB (NonDet.assertOpt o : SMonad Unit α) := by
  cases o with
  | none => exact KB.fail
  | some a => exact KB.pure a
theorem KB.when {c : Prop} [Decidable c] {m : SMonad Unit Unit} (h : KB m) : KB (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact h
  · exact KB.pure _
theorem KB.maybeM {α : Type} {f : α → SMonad Unit Unit} (h : ∀ a, KB (f a)) (o : Option α) :
    KB (NonDet.maybeM f o) := by
  unfold NonDet.maybeM
  cases o with
  | none => exact KB.pure _
  | some a => exact h a
theorem KB.mapMx {α β : Type} {f : α → SMonad Unit β} (h : ∀ a, KB (f a)) : ∀ l, KB (NonDet.mapMx f l)
  | [] => KB.pure ()
  | a :: l => show KB (f a >>= fun _ => NonDet.mapMx f l) from KB.bind (h a) fun _ => KB.mapMx h l
theorem KB.zipWithMx {α β γ : Type} {f : α → β → SMonad Unit γ} (h : ∀ a b, KB (f a b)) :
    ∀ l1 l2, KB (NonDet.zipWithMx f l1 l2)
  | a :: l, b :: l' => show KB (f a b >>= fun _ => NonDet.zipWithMx f l l') from
      KB.bind (h a b) fun _ => KB.zipWithMx h l l'
  | [], _ => KB.pure ()
  | _ :: _, [] => KB.pure ()

theorem KB.getsTheTcb (p : ObjRef) : KB (NonDet.getsThe (getTcb p) : SMonad Unit Tcb) := KB.ofKH (KH.getsThe _)
theorem KB.threadGet {α : Type} (f : Tcb → α) (p : ObjRef) : KB (Fl4SpecA64.threadGet f p : SMonad Unit α) := by
  unfold Fl4SpecA64.threadGet
  exact KB.bind (KB.getsTheTcb _) fun _ => KB.pure _
theorem KB.getObject (p : ObjRef) : KB (Fl4SpecA64.getObject p : SMonad Unit KernelObject) :=
  KB.same fun σ x hx => by
    obtain ⟨_, -, e⟩ := getObject_memC hx
    rw [e]
theorem KB.getCap (sl : CslotPtr) : KB (Fl4SpecA64.getCap sl : SMonad Unit Cap) :=
  KB.same fun _ _ hx => (getCap_memC hx).2
theorem KB.getSchedContext (p : ObjRef) : KB (Fl4SpecA64.getSchedContext p : SMonad Unit SchedContext) := by
  unfold Fl4SpecA64.getSchedContext
  refine KB.bind (KB.getObject _) fun o => ?_
  cases o <;> first | exact KB.pure _ | exact KB.fail
theorem KB.getSkObjRef {α : Type} [Nonempty α] (C : α → KernelObject) (f : α → Option ObjRef) (p : ObjRef) :
    KB (Fl4SpecA64.getSkObjRef C f p : SMonad Unit (Option ObjRef)) := by
  unfold Fl4SpecA64.getSkObjRef getSimpleKo
  refine KB.bind (KB.bind (KB.getObject _) fun o => KB.bind (KB.assert _) fun _ => ?_) fun _ => KB.pure _
  split
  · exact KB.pure _
  · exact KB.fail

/-! ## Writes -/

theorem br_tcb {σ : State Unit} {t : ObjRef} {x x' : Tcb} (h : σ.kheap t = some (.tcb x))
    (hs : x'.tcbState = x.tcbState) : BR σ (updHeap σ t (.tcb x')) :=
  BR.write h (fun y e => ⟨x, by cases e; rfl, by cases e; exact hs⟩) (fun _ e => by cases e)
    (fun _ _ e => by cases e)

/-- A TCB write keeping its state and its cap slots. -/
theorem brl_tcb {σ : State Unit} {t : ObjRef} {x x' : Tcb} (h : σ.kheap t = some (.tcb x))
    (hs : x'.tcbState = x.tcbState) (hc : capOf (.tcb x') = capOf (.tcb x))
    (hy : x'.tcbYieldTo = x.tcbYieldTo := by rfl) : BRL σ (updHeap σ t (.tcb x')) :=
  BRL.write h (fun y e => ⟨x, by cases e; rfl, by cases e; exact hs⟩) (fun _ e => by cases e)
    (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e)
    (fun y e => ⟨x, by cases e; rfl, by cases e; exact hy⟩) (fun x0 e => by cases e; exact ⟨x', rfl, hy⟩)
    (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    (fun c _ hav => avail_write h ⟨hc, fun _ => ⟨x, rfl⟩, fun _ _ e => by cases e⟩ c hav)

theorem KB.threadSet (f : Tcb → Tcb) (t : ObjRef) (hs : ∀ x, (f x).tcbState = x.tcbState)
    (hc : ∀ x, capOf (.tcb (f x)) = capOf (.tcb x) := by intro x; rfl)
    (hy : ∀ x, (f x).tcbYieldTo = x.tcbYieldTo := by intro x; rfl) :
    KB (Fl4SpecA64.threadSet f t : SMonad Unit Unit) := fun σ x hx => by
  obtain ⟨tc, h, e⟩ := threadSet_memF hx
  rw [e]
  exact brl_tcb h (hs _) (hc _) (hy _)

theorem KB.asUser {α : Type} (t : ObjRef) (f : UserMonad α) : KB (Fl4SpecA64.asUser t f : SMonad Unit α) := by
  intro σ x hx
  unfold Fl4SpecA64.asUser at hx
  obtain ⟨⟨tc, s0⟩, h1, g1⟩ := bind_mem hx
  obtain ⟨hkt, es⟩ := getsTheTcb_mem h1
  dsimp only at hkt es g1
  subst es
  obtain ⟨y2, h2, g2⟩ := bind_mem g1
  have e2 := pure_mem h2
  subst e2
  obtain ⟨⟨⟨a, uc'⟩, s3⟩, h3, g3⟩ := bind_mem g2
  have es3 : s3 = s0 := by
    unfold NonDet.selectF at h3
    exact h3.2
  subst es3
  obtain ⟨y4, h4, g4⟩ := bind_mem g3
  have e4 := pure_mem h4
  subst e4
  obtain ⟨⟨u, s5⟩, h5, g5⟩ := bind_mem g4
  obtain ⟨-, -, e5⟩ := setObject_memC h5
  cases e5
  have e6 := pure_mem g5
  rw [e6]
  exact brl_tcb (x' := { tc with tcbArch := archTcbContextSet uc' tc.tcbArch }) hkt rfl rfl

/-- A write of an object that is not a TCB, endpoint or notification. -/
theorem br_other {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (h1 : ∀ x, old ≠ .tcb x) (h2 : ∀ y, old ≠ .endpoint y) (h3 : ∀ y, old ≠ .notification y)
    (g1 : ∀ x, new ≠ .tcb x) : BR σ (updHeap σ p new) :=
  BR.write hold (fun x e => absurd e (g1 x)) (fun y e => absurd e (h2 y)) (fun y _ e => absurd e (h3 y))

/-- A write of a scheduling context keeping `scNtfn`. -/
theorem brl_sc {σ : State Unit} {p : ObjRef} {y y' : SchedContext} {k k' : Nat}
    (h : σ.kheap p = some (.schedContext y k)) (hn : y'.scNtfn = y.scNtfn)
    (hy : y'.scYieldFrom = y.scYieldFrom := by rfl) :
    BRL σ (updHeap σ p (.schedContext y' k')) :=
  BRL.write h (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun y2 k2 e => by cases e; exact ⟨y, k, rfl, hn⟩) (fun y2 k2 e => by cases e; exact ⟨y', k', rfl, hn⟩)
    (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e)
    (fun y2 k2 e => by cases e; exact ⟨y, k, rfl, hy⟩) (fun y2 k2 e => by cases e; exact ⟨y', k', rfl, hy⟩)
    (fun c _ hav => avail_write (new := .schedContext y' k') h ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav)

/-- A write of a Reply object. -/
theorem brl_reply {σ : State Unit} {p : ObjRef} {z z' : Reply} (h : σ.kheap p = some (.reply z)) :
    BRL σ (updHeap σ p (.reply z')) :=
  BRL.write h (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e)
    (fun _ _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    (fun c _ hav => avail_write (new := .reply z') h ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav)

/-- A write of a notification keeping its waiting queue and `ntfnSc`. -/
theorem brl_ntfn {σ : State Unit} {p : ObjRef} {z z' : Notification} (h : σ.kheap p = some (.notification z))
    (hq : ∀ q, z.ntfnObj = .waitingNtfn q → z'.ntfnObj = .waitingNtfn q) (hs : z'.ntfnSc = z.ntfnSc) :
    BRL σ (updHeap σ p (.notification z')) :=
  BRL.write h (fun _ e => by cases e) (fun _ e => by cases e)
    (fun y q e hq' => by cases e; exact ⟨z', rfl, hq q hq'⟩)
    (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    (fun z2 e => by cases e; exact ⟨z, rfl, hs⟩) (fun z2 e => by cases e; exact ⟨z', rfl, hs⟩)
    (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ _ e => by cases e)
    (fun c _ hav => avail_write (new := .notification z') h ⟨rfl, fun ⟨_, e⟩ => (by cases e), fun _ _ e => by cases e⟩ c hav)

theorem KB.updateSchedContext (p : ObjRef) (f : SchedContext → SchedContext)
    (hn : ∀ s, (f s).scNtfn = s.scNtfn := by intro s; rfl)
    (hyf : ∀ s, (f s).scYieldFrom = s.scYieldFrom := by intro s; rfl) :
    KB (Fl4SpecA64.updateSchedContext p f : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.updateSchedContext at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨ko, h, e⟩ := getObject_memC hy
  subst e
  cases ko with
  | schedContext sc n =>
    obtain ⟨-, -, e⟩ := setObject_memC g
    rw [e]
    exact brl_sc h (hn sc) (hyf sc)
  | _ => simp [NonDet.fail] at g

/-- Blocked-queue part of `updateSchedContext` (any update). -/
theorem KBb.updateSchedContext (p : ObjRef) (f : SchedContext → SchedContext) :
    KBb (Fl4SpecA64.updateSchedContext p f : SMonad Unit Unit) := by
  intro σ x hx
  unfold Fl4SpecA64.updateSchedContext at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨ko, h, e⟩ := getObject_memC hy
  subst e
  cases ko with
  | schedContext sc n =>
    obtain ⟨-, -, e⟩ := setObject_memC g
    rw [e]
    exact br_other h (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
  | _ => simp [NonDet.fail] at g

/-- Blocked-queue part of changing a notification's bound scheduling context. -/
theorem KBb.setNtfnSc (p : ObjRef) (v : Option ObjRef) :
    KBb (setNtfnObjRef ntfnScUpdate p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold setNtfnObjRef updateSkObjRef at hx
  obtain ⟨⟨nt, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getNotification_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setNotification_mem g
  rw [e]
  exact BR.write h (fun _ e => by cases e)
    (fun _ e => by cases e)
    (fun y q e hq => by
      cases e
      exact ⟨ntfnScUpdate (fun _ => v) nt, rfl, hq⟩)

/-- Changing a Reply object's scheduling-context link. -/
theorem KB.setReplySc (p : ObjRef) (v : Option ObjRef) :
    KB (setReplyObjRef replyScUpdate p v : SMonad Unit Unit) := by
  intro σ x hx
  unfold setReplyObjRef updateSkObjRef at hx
  obtain ⟨⟨rep, s0⟩, hg, g⟩ := bind_mem hx
  obtain ⟨h, es⟩ := getReply_mem hg
  dsimp only at h es g
  subst es
  obtain ⟨_, -, e⟩ := setReply_mem g
  rw [e]
  exact brl_reply h

theorem KB.tcbSchedAction (a : ObjRef → List ObjRef → List ObjRef) (t : ObjRef) :
    KB (Fl4SpecA64.tcbSchedAction a t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.tcbSchedAction getTcbQueue setTcbQueue
  exact KB.bind (KB.threadGet _ _) fun _ => KB.bind (KB.threadGet _ _) fun _ =>
    KB.bind (KB.bind (KB.gets _) fun _ => KB.pure _) fun _ => KB.bind (KB.pure _) fun _ => KB.modify _ fun _ => rfl

theorem KB.tcbReleaseRemove (t : ObjRef) : KB (Fl4SpecA64.tcbReleaseRemove t : SMonad Unit Unit) := by
  unfold Fl4SpecA64.tcbReleaseRemove setReleaseQueue
  exact KB.bind (KB.gets _) fun _ => KB.bind (KB.when (KB.modify _ fun _ => rfl)) fun _ =>
    KB.bind (KB.pure _) fun _ => KB.modify _ fun _ => rfl

end

end Fl4ProofsA64.P4
