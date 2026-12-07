/-
P4 (DESIGN.md §9), S2f, AArch64: **the SC ↔ notification link `Links`**, the part of the finalisation loop invariant
that the final notification and SC arms read (`P4/AcFinBlk` `BRL`): an SC's notification names the SC back, and a
cap-named notification's SC (when it is an SC object) names the notification back. `FinK'' := FinK' ∧ Links`.
`Links.ofEntry` derives both from `JStage3EntryA` (`ScExtra0.nsc` for the second), 0 premises. `Links.of_BRL`: every
`BRL` step keeps it; the unbind steps that move both sides are proved in pairs (`P4/AcFinNtfnSc`).
-/
import Fl4ProofsA64.P4.AcFinBlkFin
import Fl4ProofsA64.P4.AcInvQBridgeA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4SpecA64
open Classical

noncomputable section

/-- **The yield fields kept**: every context's `scYieldFrom` and every thread's `tcbYieldTo` are kept, no such object
appears or vanishes (the yield part of `BRL`, `LK`). -/
structure YK (σ σ' : State Unit) : Prop where
  scY : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scYieldFrom = y.scYieldFrom
  scYF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scYieldFrom = y.scYieldFrom
  tcY : ∀ p x', σ'.kheap p = some (.tcb x') → ∃ x, σ.kheap p = some (.tcb x) ∧ x'.tcbYieldTo = x.tcbYieldTo
  tcYF : ∀ p x, σ.kheap p = some (.tcb x) → ∃ x', σ'.kheap p = some (.tcb x') ∧ x'.tcbYieldTo = x.tcbYieldTo

theorem YK.trans {σ σ' σ'' : State Unit} (a : YK σ σ') (b : YK σ' σ'') : YK σ σ'' where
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

theorem YK.of_kheap {σ σ' : State Unit} (e : σ'.kheap = σ.kheap) : YK σ σ' where
  scY p y k h := ⟨y, k, by rw [← e]; exact h, rfl⟩
  scYF p y k h := ⟨y, k, by rw [e]; exact h, rfl⟩
  tcY p x h := ⟨x, by rw [← e]; exact h, rfl⟩
  tcYF p x h := ⟨x, by rw [e]; exact h, rfl⟩

/-- A write of one object that keeps the yield fields. -/
theorem YK.write {σ : State Unit} {p : ObjRef} {old new : KernelObject} (hold : σ.kheap p = some old)
    (htY : ∀ x', new = .tcb x' → ∃ x, old = .tcb x ∧ x'.tcbYieldTo = x.tcbYieldTo)
    (htYF : ∀ x, old = .tcb x → ∃ x', new = .tcb x' ∧ x'.tcbYieldTo = x.tcbYieldTo)
    (hscY : ∀ y' k', new = .schedContext y' k' → ∃ y k, old = .schedContext y k ∧ y'.scYieldFrom = y.scYieldFrom)
    (hscYF : ∀ y k, old = .schedContext y k → ∃ y' k', new = .schedContext y' k' ∧ y'.scYieldFrom = y.scYieldFrom) :
    YK σ (updHeap σ p new) where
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

theorem BRL.yk {σ σ' : State Unit} (r : BRL σ σ') : YK σ σ' := ⟨r.scY, r.scYF, r.tcY, r.tcYF⟩

/-- **The yield link**: a context's yielder yields to it, and a thread's yield target names it as its yielder. -/
structure YL (σ : State Unit) : Prop where
  yFwd : ∀ sc y k t, σ.kheap sc = some (.schedContext y k) → y.scYieldFrom = some t →
    ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbYieldTo = some sc
  yBwd : ∀ t x sc, σ.kheap t = some (.tcb x) → x.tcbYieldTo = some sc →
    ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scYieldFrom = some t

theorem YL.keep {σ σ' : State Unit} (h : YL σ) (r : YK σ σ') : YL σ' where
  yFwd sc y' k' t h1 h2 := by
    obtain ⟨y, k, h0, e⟩ := r.scY sc y' k' h1
    obtain ⟨x, hx, hs⟩ := h.yFwd sc y k t h0 (e.symm.trans h2)
    obtain ⟨x', hx', e'⟩ := r.tcYF t x hx
    exact ⟨x', hx', e'.trans hs⟩
  yBwd t x' sc h1 h2 := by
    obtain ⟨x, hx, e⟩ := r.tcY t x' h1
    obtain ⟨y, k, hy, hs⟩ := h.yBwd t x sc hx (e.symm.trans h2)
    obtain ⟨y', k', hy', e'⟩ := r.scYF sc y k hy
    exact ⟨y', k', hy', e'.trans hs⟩

/-- **`Links`**. -/
structure Links (σ : State Unit) : Prop where
  /-- An SC's notification (off `idle_sc_ptr`) names the SC back. -/
  scNtfn : ∀ sc y k n, σ.kheap sc = some (.schedContext y k) → sc ≠ idleScPtr → y.scNtfn = some n →
    ∃ z, σ.kheap n = some (.notification z) ∧ z.ntfnSc = some sc
  /-- A cap-named notification's SC (an SC object off `idle_sc_ptr`) names the notification back. -/
  ntfnSc : ∀ p, NamedNtfn σ p → ∀ z sc y k, σ.kheap p = some (.notification z) → z.ntfnSc = some sc →
    σ.kheap sc = some (.schedContext y k) → y.scNtfn = some p
  /-- No available cap names `idle_sc_ptr` (`SIdleA.f6`). -/
  noIdleSc : ∀ sc n, Avail σ (.schedContextCap sc n) → sc ≠ idleScPtr
  /-- The yield link (S0 delta 5; `yieldRel` at entry). -/
  yl : YL σ

theorem Links.of_BRL {σ σ' : State Unit} (h : Links σ) (r : BRL σ σ') : Links σ' where
  yl := h.yl.keep r.yk
  scNtfn sc y' k' n h1 hne h2 := by
    obtain ⟨y, k, h0, e⟩ := r.sc sc y' k' h1
    obtain ⟨z, hz, hs⟩ := h.scNtfn sc y k n h0 hne (e.symm.trans h2)
    obtain ⟨z', hz', e'⟩ := r.ntF n z hz
    exact ⟨z', hz', e'.trans hs⟩
  ntfnSc p nm z' sc y' k' h1 h2 h3 := by
    obtain ⟨b, rr, av⟩ := nm
    have nm0 : NamedNtfn σ p := ⟨b, rr, r.cap _ (Or.inl (Or.inr (Or.inl ⟨p, b, rr, rfl⟩))) av⟩
    obtain ⟨z, hz, e⟩ := r.nt p z' h1
    obtain ⟨y, k, hy, e2⟩ := r.sc sc y' k' h3
    exact e2.trans (h.ntfnSc p nm0 z sc y k hz (e.symm.trans h2) hy)
  noIdleSc sc n av := h.noIdleSc sc n (r.cap _ (Or.inr ⟨sc, n, rfl⟩) av)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **`ntfnSc` at a cap-named notification**, from the entry record (`ScExtra0.nsc`). -/
theorem ntfnScCap_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) {sl : CslotPtr} {p : ObjRef} {b r} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.notificationCap p b r)) {z : Notification} {sc : ObjRef}
    {y : SchedContext} {k : Nat} (hz : σ.kheap p = some (.notification z)) (hs : z.ntfnSc = some sc)
    (hk : σ.kheap sc = some (.schedContext y k)) : y.scNtfn = some p := by
  obtain ⟨yv, hyOS, hrel⟩ := slotCap_rel X hsub hh hc
  obtain ⟨nn, hN, hnp, y0, hy0, hobj⟩ := ntfnCap_obj X hyOS hrel
  have hzz : y0 = z := by
    rw [hy0] at hz
    exact KernelObject.notification.inj (Option.some.inj hz)
  subst hzz
  have hs3 := hobj.sc
  rw [hs] at hs3
  have hw : L.mem s (Notif.nScA nn) ≠ 0#u64 := fun h0 => by
    rw [h0] at hs3; simp [Notif.optRef] at hs3
  have hsc : sc = specPtr (L.mem s (Notif.nScA nn)) := by simpa [Notif.optRef, hw] using hs3
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hNH : nn ∈ H.ntfns := X.utIpc.ntfn nn hN
  have hbs := hx.2.2.toScExtra0
  obtain ⟨hcS, e2⟩ := hbs.nsc nn hNH hw
  have hwC : L.mem s (Notif.nScA nn) ∈ Z.C := X.scs.symm ▸ hcS
  obtain ⟨y', k', hk', hrel'⟩ := X.sr.scr.sc _ hwC
  have e2' : L.mem s (scNtfnA (L.mem s (Notif.nScA nn))) = nn := e2
  have hb2 := hrel'.ntfn
  rw [scWA_ntfn, e2', optRefS_ne (hx.1.nt0 nn hNH), hnp] at hb2
  by_cases hn : scNameA m (L.mem s (Notif.nScA nn)) = sc
  · rw [hn] at hk'
    have := (KernelObject.schedContext.inj (Option.some.inj (hk'.symm.trans hk))).1
    rw [← this]
    exact hb2
  · exfalso
    obtain ⟨c, hcC, hpc⟩ := X.scCov sc y k hk
    unfold scNameA at hn hpc
    by_cases h1 : specPtr (L.mem s (Notif.nScA nn)) = m.idleScOf m.curCore
    · rw [if_pos h1] at hn
      by_cases h2 : specPtr c = m.idleScOf m.curCore
      · rw [if_pos h2] at hpc
        exact hn hpc.symm
      · rw [if_neg h2] at hpc
        exact h2 (hpc.symm.trans (hsc.trans h1))
    · rw [if_neg h1] at hn
      exact hn hsc.symm

/-- The yield link, context side (`YieldRelA.frm` and `.tcb`). -/
theorem yFwd_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p : ObjRef} {y : SchedContext} {k : Nat} {t : ObjRef} (hk : σ.kheap p = some (.schedContext y k))
    (hb : y.scYieldFrom = some t) : ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbYieldTo = some p := by
  obtain ⟨c, hc, hpc⟩ := X.scCov p y k hk
  subst hpc
  obtain ⟨t', htT, hspec, hmem⟩ := X.yieldRel.frm c hc y k hk t hb
  obtain ⟨x, hx, hyt⟩ := X.yieldRel.tcb t' htT
  refine ⟨x, by rw [← hspec]; exact hx, ?_⟩
  rw [hyt, hmem]
  have h0 : c ≠ 0#u64 := X.scNZ c hc
  unfold optScA
  rw [if_neg h0]
  rfl

/-- The yield link, thread side (`YieldRelA.tcb` and `.toSc`). -/
theorem yBwd_of
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {q : ObjRef} {x : Tcb} {sc : ObjRef} (hk : σ.kheap q = some (.tcb x)) (hb : x.tcbYieldTo = some sc) :
    ∃ y k, σ.kheap sc = some (.schedContext y k) ∧ y.scYieldFrom = some q := by
  obtain ⟨hT, hq⟩ := specTcb_mem X hk
  obtain ⟨x', hk2, hyt⟩ := X.yieldRel.tcb _ hT
  have hxx : x' = x := by
    rw [hq] at hk2
    exact (KernelObject.tcb.inj (Option.some.inj (hk2.symm.trans hk)))
  subst hxx
  rw [hb] at hyt
  have hw : L.mem s (yieldA (fl4Ptr q)) ≠ 0#u64 := fun h0 => by
    rw [h0] at hyt; simp [optScA] at hyt
  have hp : sc = scRenA m (L.mem s (yieldA (fl4Ptr q))) := by simpa [optScA, hw] using hyt
  obtain ⟨hC, y, n', hy, hyf⟩ := X.yieldRel.toSc _ hT hw
  refine ⟨y, n', by rw [hp]; exact hy, ?_⟩
  rw [hyf, hq]

/-- **`Links` at every kernel entry** (no premise beyond the entry record). -/
theorem Links.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : Links σ where
  scNtfn sc y k n h1 hne h2 := (AcInvQA.ofEntry X).scNtfn sc y k n h1 hne h2
  ntfnSc p nm z sc y k h1 h2 h3 := by
    obtain ⟨b, r, sl, hh, hc⟩ := nm
    exact ntfnScCap_of X X.j5.2.1 hh hc h1 h2 h3
  noIdleSc sc n av := by
    rintro rfl
    obtain ⟨sl, hh, hc⟩ := av
    exact (X.sidle.f6 sl).2.1 n (by rw [specCapAtA_eq_capsOfState hh]; exact hc)
  yl := ⟨fun _ _ _ _ h1 h2 => yFwd_of X h1 h2, fun _ _ _ h1 h2 => yBwd_of X h1 h2⟩

end

end

end Fl4ProofsA64.P4
