/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the live Reply's removal with the SC holder queued or not**, the sibling of
`Endp.replyRemoveThenUnblockA` over `ReplyPopLocalQA` (the holder's locality is `aff = cpu` and a no-op stall: no VCPU
or queue condition), with the narrow write set `RemWrA`.

* **`replyRemoveThenUnblockQA`**.
* `ReplyNwA`: the live Reply's narrow write set; `replyNwFootA` (it is inside `ReplyFootW` for a receiver of `Z.T`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyLiveJointA
import Fl4ProofsA64.P3.ReplyRemoveQA
import Fl4ProofsA64.P3.ReplyRemoveFootQA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem reachedQA {α : Type} {r : Result α} {P : α → Prop} (step : r ⦃ P ⦄) :
    r ⦃ v => r = ok v ∧ P v ⦄ := by
  obtain ⟨v, eq, post⟩ := spec_ex_fd step
  rw [eq, WP.spec_ok]
  exact ⟨rfl, post⟩

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- The live Reply's write set: the removal's words, the receiver's registers and the IPC buffers. -/
def ReplyNwA (Z : XSetsA) (m : McState) (σ : State Unit) (s : S) (R : Set U64) (r t : U64)
    (Bf : Set (U64 × Word)) (b : U64) : Prop :=
  RemWrA (st := st) Z m σ s R r t b ∨ RcvRegA t b ∨ BufW Bf b

/-- **The removal, then the refill test from the reached state** (holder queued or not). -/
theorem replyRemoveThenUnblockQA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {r t : U64} (hr : r ∈ R) (ht : t ∈ Z.T)
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    (hsc0 : ∀ sc ∈ Z.C, (stack sc).head? = some r → sc ≠ 0#u64)
    (hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xt.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s σ sc t r)
    (unb : ∀ s1 σ1 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s1 σ1 → RemKeepA σ σ1 →
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) →
      (L.mem s1 (scA t) ≠ 0#u64 → L.mem s1 (scCoreA (L.mem s1 (scA t))) = L.cpu s1) ∧
      (specPtr t ∈ σ1.releaseQueue → ∀ y n,
        σ1.kheap (scNameA m (L.mem s1 (scA t))) = some (.schedContext y n) →
        refillReady σ1.curTime (refillHd y) = false))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (wa y 8#u64))
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s))
    (hC : BufCover st Z.T Bf s σ) (hNative : BufNativeA Z.T (L.mem s)) :
    ipc.reply_remove st ar s a r t ⦃ out => ∃ σ1,
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ1)}, False) ∧ out.2 = a ∧
      replyUnblockProgramA st out.1 t ⦃ s2 => ∃ σ2,
        (getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) >>=
          ifSporadicCurScTestRefillUnblockCheck) σ1 = ({((), σ2)}, False) ∧
        ReplyMidA st Z m κ E R Bf s σ r t s2 σ2 ∧
        WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t) ⦄ ⦄ := by
  have hcls : ¬ inClassRSc xt.tcbState xt.tcbFault := by
    rw [hst]
    simp [inClassRSc, runnable]
  have hTcb : ∀ u ∈ Z.T, ∃ x0, σ.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := HE.tcb u hu
    exact ⟨x, hx⟩
  refine WP.spec_mono (reachedQA (WP.spec_and
    (reply_remove_relQA_sub (st := st) (ar := ar) a H P PE HE HS hr ht cov hkt hkr hb (Or.inl hst) hq hsc0
      hlocal hcls)
    (reply_remove_footQA (st := st) (ar := ar) a H P PE HE HS hr ht hkt hkr hb (Or.inl hst) hq cov hsc0
      hlocal hcls))) ?_
  rintro ⟨s1, a1⟩ ⟨-, ⟨ha, σ1, stack', hu1, ⟨Q1, R1, H1⟩, E1, S1, iso1, -⟩, wn, σ1', hu1', keep1⟩
  dsimp only at ha H1 E1 S1 iso1 wn ⊢
  have e1 : σ1' = σ1 := by
    have := hu1'.symm.trans hu1
    simpa using congrArg Prod.fst this
  subst e1
  have w1 : WritesIn st s s1 (ReplyFootW (st := st) Z m σ s E R Bf) := wn.mono fun b h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr (Or.inl ⟨r, hr, by rw [h, Endp.rTcbA_val]⟩))
    · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ?_⟩)))
      have v := Endp.val_st (PE.tcb t ht)
      rw [h]
      exact ⟨by omega, by rw [v]; unfold TWOffN; omega⟩
    · exact Or.inr (Or.inl h)
  have X1 := replyXferFactsA H.toSchedSRN PE P hoff w1 keep1 (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot H.toSchedSRN PE P w1) hSt hV hC hNative hTcb
  obtain ⟨hon, hrq⟩ := unb s1 σ1' Q1 R1 H1 keep1 hu1
  obtain ⟨x1, hk1, -⟩ := E1.tcb t ht
  obtain ⟨yi, hyi, hyst⟩ := replyRemove_inactiveA hu1
  refine ⟨σ1', hu1, ha, ?_⟩
  refine WP.spec_mono (reachedQA (replyUnblockFrameA H1 P PE E1 S1 ht hr iso1 hk1 hon hrq)) ?_
  rintro s2 ⟨-, σ2, hu2, H2, E2, S2', iso2, F, -, hmem, -⟩
  have keep2 : RemKeepA σ1' σ2 := RemKeepA.of_skeep F.keep hmem
  have w2 : WritesIn st s1 s2 (ReplyFootW (st := st) { Z with Q := Q1, R := R1 } m σ1' s1 E R Bf) :=
    F.wr.mono fun b hb => Or.inr (Or.inl hb)
  have hTcb1 : ∀ u ∈ Z.T, ∃ x0, σ1'.kheap (specPtr u) = some (.tcb x0) := fun u hu => by
    obtain ⟨x, hx, -⟩ := E1.tcb u hu
    exact ⟨x, hx⟩
  have X2 := replyXferFactsA (Z := { Z with Q := Q1, R := R1 }) H1.toSchedSRN PE P hoff w2 keep2
    (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot H1.toSchedSRN PE P w2) X1.1 X1.2.1 X1.2.2.1 X1.2.2.2 hTcb1
  obtain ⟨y2, hy2, o2, ey2⟩ := F.keep.tcb _ _ hyi
  have hz1 : SSzA σ σ1' := (SPresInst.pres (m := replyRemove (Z := Unit) (specPtr t) (specPtr r))) σ ((), σ1')
    (by rw [hu1]; exact Set.mem_singleton _) |>.2.1
  have wn2 : WritesIn st s s2 (RemWrA (st := st) Z m σ s R r t) :=
    (wn.trans F.wr).mono fun b hb => hb.elim id fun h =>
      Or.inr (Or.inr (Or.inr (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl hz1 wn.1 h)))
  refine ⟨σ2, hu2, ⟨Q1, R1, stack', H2, E2, S2', iso2, keep1.trans keep2, X2.1, X2.2.1, X2.2.2.1,
    X2.2.2.2, ⟨y2, hy2, ?_⟩, ReplyFootW.trans rfl rfl w1 hz1 w2, hz1.trans F.sz⟩, wn2⟩
  rw [ey2]
  exact hyst

end Store

end

end Fl4ProofsA64.P3.Endp
