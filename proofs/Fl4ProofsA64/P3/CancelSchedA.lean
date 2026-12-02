/-
P3 (AArch64): the IPC cancellation's `schedule_tcb` contract over the merged relation.

**`cancelScheduleA_of_placement`**: `CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ)` from the
IPC/scheduler placement. `schedule_tcb` writes only the current core's action word, which lies
outside every notification and TCB word `NtfnStateRel` reads (`notifFootOffWrite`, a copy of the
private helper chain of `IpcScGlueA`).

No named premise.
-/
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.IpcCancelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched

noncomputable section

section Placement
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}

private theorem typedWordOffStateBlock (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA}
    (hp : Z.th p = some k) (hne : k ≠ .cnode 0) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + k.size) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
  have h := H.place.ks p k hp (fun irq => hne (H.place.irqK hp irq))
  omega

private theorem typedWordOffSc (H : SchedSRN st Z m κ s σ) {p b : U64} {k : ObjKindA}
    (hp : Z.th p = some k) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + k.size) :
    ¬ ScFootA Z.C m σ b := by
  intro h
  have hd := H.scp.th_out h hp
  omega

private theorem schedReadOff (H : SchedSRN st Z m κ s σ) {b : U64}
    (hK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val)
    (hS : ¬ ScFootA Z.C m σ b)
    (hT : ∀ u ∈ Z.T, ∀ off : U64, off.val < 4096 →
      (off = 3520#u64 ∨ off = 3448#u64 ∨ off = 3432#u64 ∨ off = 3464#u64 ∨
        off = 3592#u64 ∨ off = 3480#u64 ∨ off = 3488#u64) → b ≠ wa u off) :
    ¬ SReadA st Z m s σ b := by
  have hk (off : U64) (ho : off.val < ksSizeA) : b ≠ wa (L.ksb s) off := by
    intro eq
    have hfit := H.ksFit
    have hv : (wa (L.ksb s) off).val = (L.ksb s).val + off.val := by rw [wa_valm]; omega
    rw [eq, hv] at hK
    omega
  rintro (⟨c, hc, off, ho, rfl⟩ | e | e | ⟨u, hu, off, hoff, e⟩ | h)
  · have he := H.node_in hc ho
    omega
  · exact hk 8#u64 (by decide) e
  · exact hk 16#u64 (by decide) e
  · apply hT u hu off _ hoff e
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hS h

private theorem otherWordOffSched (H : SchedSRN st Z m κ s σ) {p b : U64} {len : Nat}
    (hp : Z.th p = some (.other len)) (hlo : p.val ≤ b.val) (hhi : b.val < p.val + len) :
    (¬ SReadA st Z m s σ b) ∧ (¬ MWrA (st := st) Z m σ s b) := by
  have hK := typedWordOffStateBlock H hp (by intro e; cases e) hlo hhi
  have hS := typedWordOffSc H hp hlo hhi
  have hT : ∀ t ∈ Z.T, b.val < t.val ∨ t.val + 4096 ≤ b.val := by
    intro t ht
    have hty := (H.thT t).2 ht
    have hne : p ≠ t := by
      rintro rfl
      rw [hty] at hp
      cases hp
    have h := H.place.apart p t (.other len) .tcb hp hty hne
    change p.val + len ≤ t.val ∨ t.val + 4096 ≤ p.val at h
    omega
  refine ⟨schedReadOff H hK hS ?_, H.not_mwr hS hT hK⟩
  intro t ht off hof _ eq
  have h := hT t ht
  rw [eq, Notif.tfield_val (H.core.tcbs t ht) hof] at h
  omega

private theorem tcbFieldOffDistinct (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096) {u off : U64} (hu : u ∈ Z.T)
    (hof : off.val < 4096) (hd : b.val - t.val ≠ off.val) : b ≠ wa u off := by
  intro eq
  have hev := congrArg UScalar.val eq
  rw [Notif.tfield_val (H.core.tcbs u hu) hof] at hev
  by_cases htu : t = u
  · subst u
    omega
  · have h := H.place.apart t u .tcb .tcb ((H.thT t).2 ht) ((H.thT u).2 hu) htu
    change t.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ t.val at h
    omega

private theorem tcbFieldOffRead (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096)
    (hoff : ∀ k : Nat, k = 3520 ∨ k = 3448 ∨ k = 3432 ∨ k = 3464 ∨ k = 3592 ∨ k = 3480 ∨ k = 3488 →
      b.val - t.val ≠ k) : ¬ SReadA st Z m s σ b := by
  have hty := (H.thT t).2 ht
  refine schedReadOff H (typedWordOffStateBlock H hty (by decide) hlo hhi) (typedWordOffSc H hty hlo hhi) ?_
  intro u hu off ho hd
  apply tcbFieldOffDistinct H ht hlo hhi hu ho
  apply hoff
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem tcbFieldOffWrite (H : SchedSRN st Z m κ s σ) {t b : U64} (ht : t ∈ Z.T)
    (hlo : t.val ≤ b.val) (hhi : b.val < t.val + 4096)
    (hoff : ∀ k : Nat, k = 3464 ∨ k = 3480 ∨ k = 3488 ∨ k = 3592 → b.val - t.val ≠ k) :
    ¬ MWrA (st := st) Z m σ s b := by
  have hty := (H.thT t).2 ht
  refine not_mwrA (typedWordOffSc H hty hlo hhi) ?_ (typedWordOffStateBlock H hty (by decide) hlo hhi)
  intro u hu
  exact ⟨tcbFieldOffDistinct H ht hlo hhi hu (off := 3464#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinct H ht hlo hhi hu (off := 3480#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinct H ht hlo hhi hu (off := 3488#u64) (by decide) (hoff _ (by decide)),
    tcbFieldOffDistinct H ht hlo hhi hu (off := 3592#u64) (by decide) (hoff _ (by decide))⟩

private theorem notifFootOffWrite {N : Set U64} (H : SchedSRN st Z m κ s σ)
    (hN : ∀ n ∈ N, Z.th n = some (.other 64)) {b : U64} (hb : Notif.NFoot N Z.T b) :
    ¬ MWrA (st := st) Z m σ s b := by
  rcases hb with ⟨n, hn, hlo, hhi⟩ | ⟨t, ht, h⟩
  · exact (otherWordOffSched H (hN n hn) hlo (by omega)).2
  have hval : b.val = t.val + 3328 ∨ b.val = t.val + 3336 ∨ b.val = t.val + 256 ∨
      b.val = t.val + 3448 ∨ b.val = t.val + 3496 ∨ b.val = t.val + 3504 := by
    rcases h with h | h | h | h | h | h <;>
      rw [h] <;>
      simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
        Notif.prevEp_eq] <;>
      rw [Notif.tfield_val (H.core.tcbs t ht)] <;> simp
  exact tcbFieldOffWrite H ht (by omega) (by omega) (by intro k hk; omega)


end Placement

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The cancellation's `schedule_tcb` contract over `IpcSchedRelA`** (module docstring). -/
theorem cancelScheduleA_of_placement {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64}
    {Bf : Set (U64 × Word)} (P : IpcSchedPlacementA Z.th N E R Bf) :
    CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ) := by
  rintro s σ t hRel ⟨Q, R', H⟩ _
  refine WP.spec_mono (schedule_tcb_refinesA H t (fun _ ht _ hx => (hRel.at_tcb ht hx).st)) ?_
  rintro s' ⟨hw, H'⟩
  exact ⟨fun b hb hf => hw.mem_eq hb (fun eq => notifFootOffWrite H.toSchedSRN P.notification hf
    (eq.symm ▸ swAction (Z := { Z with Q := Q, R := R' }) H)), ⟨Q, R', H'⟩⟩

end
end
end Fl4ProofsA64.P3.Endp
