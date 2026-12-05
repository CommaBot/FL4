/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the footprint twins of the shared state-word helpers**.

`set_thread_state_from` / `set_thread_state_rel` / `final_inactive` / `reply_unlink_rel` (`P3/EpCancelA`,
`P3/EpCancelIpcA`, ratified, many users) drop what they write. These siblings add `FpA` (`P3/SchedFootA`): the words
written are endpoint-code words or scheduler words of the entry state. The ratified statements are unchanged.

* `ssz_updK_tcb`, `ssz_updK_reply`, `ssz_of_epStep`: the SC sizes are kept by the IPC spec steps.
* **`set_thread_state_fromF`**, `set_thread_state_relF`, `final_inactiveF`, **`reply_unlink_relF`**.

No named premise.
-/
import Fl4ProofsA64.P3.EpCancelIpcA
import Fl4ProofsA64.P3.SchedFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section SSz

theorem ssz_updK_tcb (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (x : Fl4SpecA64.Tcb) :
    SSzA σ (updK σ p (.tcb x)) := fun q y n h => by
  rw [updK_kheap] at h
  by_cases e : q = p
  · subst e; rw [Function.update_self] at h; cases h
  · rw [Function.update_of_ne e] at h; exact ⟨y, h⟩

theorem ssz_updK_reply (σ : Fl4SpecA64.State Unit) (p : Fl4SpecA64.ObjRef) (x : Fl4SpecA64.Reply) :
    SSzA σ (updK σ p (.reply x)) := fun q y n h => by
  rw [updK_kheap] at h
  by_cases e : q = p
  · subst e; rw [Function.update_self] at h; cases h
  · rw [Function.update_of_ne e] at h; exact ⟨y, h⟩

theorem ssz_of_epStep {σ σ' : Fl4SpecA64.State Unit} (h : EpStep σ σ') : SSzA σ σ' := fun p y n hp => by
  rcases h.2.2 p with e | ⟨x, y', h1, h2⟩ | ⟨x, y', h1, h2, -⟩ | ⟨x, y', h1, h2, -⟩
  · exact ⟨y, by rw [← e]; exact hp⟩
  · rw [h2] at hp; cases hp
  · rw [h2] at hp; cases hp
  · rw [h2] at hp; cases hp

theorem ssz_stsAct (σ : Fl4SpecA64.State Unit) (t : Fl4SpecA64.ObjRef) : SSzA σ (stsAct σ t) :=
  SSzA.of_kheap (stsAct_kheap σ t)

end SSz

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- `set_thread_state_from` with its footprint (from the call's own entry state `(s, σ)`). -/
theorem set_thread_state_fromF (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts)
    (hNB : NoBlockE σ0 (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      FpA st T E R Bf Wr σ s s' ⦄ := by
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hR1, hW1, hS1⟩ := write_state_rel hP s σ hR ht hk hq ts hts code hcode
  have hSR1 := hO.stable _ _ _ _ hSR0 (WritesIn.ew hW0 hW1) (hS0.trans hS1) hNB
  refine WP.spec_mono (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s2 ⟨⟨hf, hS⟩, hw⟩
  exact ⟨hR1.frame hP hf (KView.stsAct' _ _), hS,
    FpA.trans0 hF (FpA.of_ew hW1) (ssz_updK_tcb σ _ _) (FpA.of_wr hw)⟩

theorem set_thread_state_relF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (ts : Fl4SpecA64.ThreadState) (hts : tsCode ts < 3) (code : U64) (hcode : code.val = tsCode ts)
    (hNB : NoBlockE σ (updK σ (specPtr t) (.tcb { x with tcbState := ts }))) :
    sched.set_thread_state st s t code ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := ts })) (specPtr t)) ∧
      FpA st T E R Bf Wr σ s s' ⦄ :=
  set_thread_state_fromF hO.to0 hF.to0 hP hSR s σ hR (WritesIn.refl _ _) (EpStep.refl _) ht hk hq ts hts code hcode hNB

theorem final_inactiveF (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x0 x : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hO0 : OnlyT σ0 σ (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' =>
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      FpA st T E R Bf Wr σ s s' ⦄ :=
  set_thread_state_fromF hO hF hP hSR0 s σ hR hW0 hS0 ht hk hq .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl)
    (NoBlockE.only hk0 (by rw [updK_kheap, Function.update_self]) (hO0.updP _) (Or.inr (Or.inr ⟨rfl, hblk⟩)))

/-- `reply_unlink_rel` with its footprint (from the call's entry state `(s2, σ2)`). -/
theorem reply_unlink_relF (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {s0 : S}
    {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (hR2 : EpStateRel T E R Bf (L.mem s2) σ2) (hW02 : WritesIn st s0 s2 (EWrite T E R Bf)) (hS02 : EpStep σ0 σ2)
    {t : U64} (ht : t ∈ T) {x0 x1 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk2 : σ2.kheap (specPtr t) = some (.tcb x1)) (hO2 : OnlyT σ0 σ2 (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {i : U64} (hiR : i ∈ R) {xr : Fl4SpecA64.Reply} (hkr2 : σ2.kheap (specPtr i) = some (.reply xr)) :
    ipc.reply_unlink st s2 i t ⦃ s3 =>
      EpStateRel T E R Bf (L.mem s3) (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      SR s3 (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      FpA st T E R Bf Wr σ2 s2 s3 ⦄ := by
  have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk2] at hkr2; cases hkr2
  have hal := (a_rtcb hP hiR).1
  have hag := agree_wr (L := L) (s := s2) (v := 0#u64) hal
  have hR3 : EpStateRel T E R Bf (L.mem (L.wr s2 (rTcbA i) 0#u64))
      (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })) :=
    hR2.upd_reply hP hiR _ (hag.mono fun b hb => by rw [rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_zero])
  have hW3 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (EWrite T E R Bf) :=
    (writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨i, hiR, rTcbA_val i⟩)
  have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hk2]
  have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s3, hs3⟩
  subst hs3
  refine WP.spec_mono (final_inactiveF hO hF hP hSR0 _ _ hR3 (WritesIn.ew hW02 hW3)
    (hS02.trans (EpStep.reply hkr2 none)) ht hk0 hk3 (hO2.updO _ fun _ h => by cases h) hblk hq3) ?_
  rintro s4 ⟨h1, h1', h2⟩
  exact ⟨h1, h1', FpA.trans0 hF (FpA.of_ew hW3) (ssz_updK_reply σ2 _ _) h2⟩

end Fl4

end

end Fl4ProofsA64.P3.Endp
