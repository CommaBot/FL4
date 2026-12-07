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

/-- **`Links`**. -/
structure Links (σ : State Unit) : Prop where
  /-- An SC's notification (off `idle_sc_ptr`) names the SC back. -/
  scNtfn : ∀ sc y k n, σ.kheap sc = some (.schedContext y k) → sc ≠ idleScPtr → y.scNtfn = some n →
    ∃ z, σ.kheap n = some (.notification z) ∧ z.ntfnSc = some sc
  /-- A cap-named notification's SC (an SC object off `idle_sc_ptr`) names the notification back. -/
  ntfnSc : ∀ p, NamedNtfn σ p → ∀ z sc y k, σ.kheap p = some (.notification z) → z.ntfnSc = some sc →
    σ.kheap sc = some (.schedContext y k) → sc ≠ idleScPtr → y.scNtfn = some p

theorem Links.of_BRL {σ σ' : State Unit} (h : Links σ) (r : BRL σ σ') : Links σ' where
  scNtfn sc y' k' n h1 hne h2 := by
    obtain ⟨y, k, h0, e⟩ := r.sc sc y' k' h1
    obtain ⟨z, hz, hs⟩ := h.scNtfn sc y k n h0 hne (e.symm.trans h2)
    obtain ⟨z', hz', e'⟩ := r.ntF n z hz
    exact ⟨z', hz', e'.trans hs⟩
  ntfnSc p nm z' sc y' k' h1 h2 h3 hne := by
    obtain ⟨b, rr, av⟩ := nm
    have nm0 : NamedNtfn σ p := ⟨b, rr, r.cap _ (Or.inr (Or.inl ⟨p, b, rr, rfl⟩)) av⟩
    obtain ⟨z, hz, e⟩ := r.nt p z' h1
    obtain ⟨y, k, hy, e2⟩ := r.sc sc y' k' h3
    exact e2.trans (h.ntfnSc p nm0 z sc y k hz (e.symm.trans h2) hy hne)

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
    (hk : σ.kheap sc = some (.schedContext y k)) (hne : sc ≠ idleScPtr) : y.scNtfn = some p := by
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
  obtain ⟨c, hc', hpc⟩ := X.scCov sc y k hk
  obtain ⟨hq1, hb1, hx, hsg, hsc2⟩ := X.sys.ent.bxi
  have hNH : nn ∈ H.ntfns := X.utIpc.ntfn nn hN
  have hbs := hx.2.2.toScExtra0
  obtain ⟨hcS, e2⟩ := hbs.nsc nn hNH hw
  have hnid : scNameA m c = specPtr c := by
    by_contra hneq
    apply hne
    rw [hpc]
    unfold scNameA at hneq ⊢
    by_cases hh' : specPtr c = m.idleScOf m.curCore
    · rw [if_pos hh']
    · rw [if_neg hh'] at hneq
      exact absurd rfl hneq
  have hcw : c = L.mem s (Notif.nScA nn) := specPtr_inj (hnid.symm.trans (hpc.symm.trans hsc))
  have e2' : L.mem s (scNtfnA c) = nn := by rw [hcw]; exact e2
  obtain ⟨y', k', hk', hrel'⟩ := X.sr.scr.sc c hc'
  rw [hpc] at hk
  have hyy : y' = y := (KernelObject.schedContext.inj (Option.some.inj (hk'.symm.trans hk))).1
  subst hyy
  have hb2 := hrel'.ntfn
  rw [scWA_ntfn, e2', optRefS_ne (hx.1.nt0 nn hNH), hnp] at hb2
  exact hb2

/-- **`Links` at every kernel entry** (no premise beyond the entry record). -/
theorem Links.ofEntry
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) : Links σ where
  scNtfn sc y k n h1 hne h2 := (AcInvQA.ofEntry X).scNtfn sc y k n h1 hne h2
  ntfnSc p nm z sc y k h1 h2 h3 hne := by
    obtain ⟨b, r, sl, hh, hc⟩ := nm
    exact ntfnScCap_of X X.j5.2.1 hh hc h1 h2 h3 hne

end

end

end Fl4ProofsA64.P4
