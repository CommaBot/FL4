/-
P3 (AArch64): the live Reply's removal and refill test as one joint step.

`replyRemoveUnblockJointA` runs `reply_remove` and the reply refill test and returns the
joint state the transfer needs: the scheduler, endpoint and reply-stack relations, both spec
outcomes, the spec frame, and the typed-heap, slot, IPC-buffer and native-frame facts.

[S] `unb`: the local-SC and release-queue premises of the refill test at the reached state.
[J] (TEMPORARY, ruled 17:49Z) `hirqR` / `hirqU`: each concrete step leaves the IRQ-node slot
region unchanged (`IrqSlotsKeepA`); discharged concretely at the Stage-3 merge.
-/
import Fl4ProofsA64.P3.ReplyXferFactsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem reachedA {α : Type} {r : Result α} {P : α → Prop} (step : r ⦃ P ⦄) :
    r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

theorem replyRemoveUnblockJointA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalA (st := st) (Z := Z) (m := m) s σ sc t)
    (hpost : ∀ sc ∈ Z.C, (stack sc).head? = some r → ∀ σ',
      ((replyUnlinkSc (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
        schedContextDonate (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) →
      RelIfBoundSc σ' (specPtr t))
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hirqR : ∀ s1 a1, ipc.reply_remove st ar s a r t = ok (s1, a1) → IrqSlotsKeepA (st := st) s s1)
    (hirqU : ∀ s1 s2, replyUnblockProgramA st s1 t = ok s2 → IrqSlotsKeepA (st := st) s1 s2)
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s)) :
    (do
      let (s1, a1) ← ipc.reply_remove st ar s a r t
      let s2 ← replyUnblockProgramA st s1 t
      ok (s2, a1)) ⦃ out => ∃ Q1 R1 stack' σ1 σ2,
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧
      (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
        ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ out.1 σ2 ∧
      EpStateRel Z.T E R Bf (L.mem out.1) σ2 ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ2 (scNameA m) stack' ∧
      ReplyIsolatedA (L.mem out.1) Z.C stack' r ∧ out.2 = a ∧ RemKeepA σ σ2 ∧
      StateRelA Z.th (L.mem out.1) σ2 ∧ SlotsValidA Z.th (L.mem out.1) ∧
      BufCover st Z.T Bf out.1 σ2 ∧ BufNativeA Z.T (L.mem out.1) ⦄ := by
  have hTcb : ∀ u ∈ Z.T, ∃ x0, σ.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := HE.tcb u hu
    exact ⟨x, hx⟩
  refine WP.spec_bind (reachedA (WP.spec_and
    (reply_remove_relA a H P PE HE HS hr ht cov hkt hkr hb hst hq hsc0 hlocal hpost)
    (reply_remove_footA a H P PE HE HS hr ht hkt hkr hb hst hq cov hsc0 hlocal hpost))) ?_
  rintro ⟨s1, a1⟩ ⟨hreach, ⟨ha, σ1, stack', hu1, ⟨Q1, R1, H1⟩, E1, S1, iso1⟩, w1, σ1', hu1', keep1⟩
  have e1 : σ1' = σ1 := det_outA hu1' hu1
  subst e1
  have X1 := replyXferFactsA H.toSchedSRN PE P hoff w1 keep1 (hirqR s1 a1 hreach) hSt hV hC hNative hTcb
  obtain ⟨hon, hrq⟩ := unb s1 σ1' Q1 R1 H1 keep1
  obtain ⟨x1, hk1, -⟩ := E1.tcb t ht
  refine WP.spec_bind (reachedA (replyUnblockFrameA H1 P PE E1 S1 ht hr iso1 hk1 hon hrq)) ?_
  rintro s2 ⟨hreach2, σ2, hu2, H2, E2, S2', iso2, F, hcur, hmem, hsc⟩
  have keep2 : RemKeepA σ1' σ2 := RemKeepA.of_skeep F.keep hmem
  have w2 : WritesIn st s1 s2 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ1' s1 E R Bf) :=
    F.wr.mono fun b hb => Or.inr (Or.inl hb)
  have hTcb1 : ∀ u ∈ Z.T, ∃ x0, σ1'.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := E1.tcb u hu
    exact ⟨x, hx⟩
  have X2 := replyXferFactsA (Z := { Z with Q := Q1, R := R1 }) H1.toSchedSRN PE P hoff w2 keep2
    (hirqU s1 s2 hreach2) X1.1 X1.2.1 X1.2.2.1 X1.2.2.2 hTcb1
  refine (WP.spec_ok _).2 ⟨Q1, R1, stack', σ1', σ2, hu1, hu2, H2, E2, S2', iso2, ha,
    keep1.trans keep2, X2.1, X2.2.1, X2.2.2.1, X2.2.2.2⟩

end Store
end
end Fl4ProofsA64.P3.Endp
