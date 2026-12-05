/-
P3 (aarch64, delete hooks W3, contract §45 step 2, executor 18): **the frames of the record over
`cancel_all_signals`' write set** (`FpSA`: the notification's words and the queued TCBs' state and `Ep` link words,
`SigWrA`, and the scheduler's `MWrA`). That set is inside `SchedStepNWA`, so J5 (`j5_keepA`) and J7 (`J7PpKA`) are
kept; it misses a TCB's cap slots and buffer word, so `BufCover.frameK` applies. No named premise; new module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.DelNtfnBufA
import Fl4ProofsA64.P3.DelNtfnJ5A
import Fl4ProofsA64.P3.SigFootA
import Fl4ProofsA64.P3.Stage3SchedWrNTA
import Fl4ProofsA64.P3.Stage3PreemptTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  {Q : Set U64} {q : U64} [J7PpA st J7]

/-- The loop's write set is a scheduler / IPC-object write set. -/
theorem JStage3BA.sigW_stepNWA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) {b : U64} (h : SigWrA Q q b ∨ MWrA (st := st) Z m σ s b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with (⟨h1, h2⟩ | ⟨t, ht, e⟩) | h
  · exact Or.inr (Or.inl ⟨q, hq, h1, by omega⟩)
  · have htT := hQ ht
    have hfit := (J.sr.core.tcbs t htT).fits
    have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have key : ∀ K : U64, 224 ≤ K.val → K.val < 4096 → K.val ≠ 3664 → K.val ≠ 3672 →
        TcbStepWA Z.T (wa t K) := by
      intro K k1 k2 k3 k4
      have e1 := hv K k2
      refine ⟨t, htT, by omega, by omega, fun h => k3 ?_, fun h => k4 ?_⟩
      · have := congrArg (fun w : U64 => w.val) h
        simp only [e1, hv 3664#u64 (by simp)] at this
        simpa using this
      · unfold runVcpuA at h
        have := congrArg (fun w : U64 => w.val) h
        simp only [e1, hv 3672#u64 (by simp)] at this
        simpa using this
    refine Or.inl (Or.inr ?_)
    rcases e with rfl | rfl | rfl
    · rw [stA_eq]; exact key _ (by simp) (by simp) (by simp) (by simp)
    · exact key 3496#u64 (by simp) (by simp) (by simp) (by simp)
    · exact key 3504#u64 (by simp) (by simp) (by simp) (by simp)
  · exact Or.inl (Or.inl h)

/-- `JStage3BA.sigW_stepNWA` at `JStage3TA`. -/
theorem JStage3TA.sigW_stepNWA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) {b : U64} (h : SigWrA Q q b ∨ MWrA (st := st) Z m σ s b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b :=
  J.toBA.sigW_stepNWA hq hQ h

/-- The loop keeps the `OS` slot words. -/
theorem JStage3BA.sigW_osKeepA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) : OSKeep st OS s s' :=
  OSKeep.of_off J.ent.os w fun y hy o o1 o2 h => by
    have hv : (wa y o).val = y.val + o.val := by
      have := J.ent.os.fit y hy
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.os_offStepNA (J.ent.os.al hy o1 o2) ⟨y, hy, by omega, by omega⟩ h

/-- `JStage3BA.sigW_osKeepA` at `JStage3TA`. -/
theorem JStage3TA.sigW_osKeepA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) : OSKeep st OS s s' :=
  J.toBA.sigW_osKeepA w

/-- **J5 and J7 across a step writing only `SchedStepNWA` words** (the loop, by `sigW_stepNWA`). -/
theorem JStage3BA.j57_stepNWA [J7PpKA st J7]
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (σ' : Fl4SpecA64.State Unit) :
    J5A st Z H OS s' σ' m ∧ J7 Z H OS s' σ' m := by
  have osk := J.sigW_osKeepA w
  have kb : L.ksb s' = L.ksb s := w.1
  have irqW : ∀ i : U64, i.val < 5376 →
      L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) := by
    intro i hi
    have hv := irqWordA_val J.sr.ksFit hi
    have hkb := J.sr.toSchedSRN.ksb_al
    refine w.mem_eq ?_ (J.irq_offStepNA hi)
    show (irqWordA (L.ksb s) i).val % 8 = 0
    unfold Aligned at hkb
    omega
  refine ⟨J.j5_keepA osk kb irqW σ', J7PpKA.keep (st := st) _ _ _ _ _ σ σ' _ J.j7 kb osk ?_⟩
  intro Pt Ub vr b hb
  refine w.mem_eq (vr.al _ hb) ?_
  by_cases h : AsW (L.ksb s) b
  · obtain ⟨o, o1, o2, -, e⟩ := h
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : b.val = (L.ksb s).val + o.val := by
      rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact J.asid_offStepNA (by omega) (by omega)
  · exact J.vsr_offStepNA vr hb h

/-- `JStage3BA.j57_stepNWA` at `JStage3TA`. -/
theorem JStage3TA.j57_stepNWA [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (σ' : Fl4SpecA64.State Unit) :
    J5A st Z H OS s' σ' m ∧ J7 Z H OS s' σ' m :=
  J.toBA.j57_stepNWA w σ'

/-- A TCB word below the cap slots' end, or the IPC buffer word, is not written by the loop. -/
theorem JStage3TA.sigW_tcbWordA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T) {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 224 ∨ K.val = 3512) :
    ¬ (SigWrA Q q (wa t K) ∨ MWrA (st := st) Z m σ s (wa t K)) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hth := (J.sr.thT t).2 ht
  have htH : H t = some .tcb := by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  have hsz : ObjKindA.size .tcb = 4096 := rfl
  -- a word of a TCB of `T` at one of the offsets the loop writes is another word
  have other : ∀ u ∈ Z.T, ∀ K' : U64, K'.val < 4096 → 224 ≤ K'.val → K'.val ≠ 3512 → wa t K ≠ wa u K' := by
    intro u hu K' k1 k2 k3 h
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, hv'] at h'
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth e
      omega
  rintro ((⟨h1, h2⟩ | ⟨u, hu, e⟩) | h | h | ⟨u, hu, e⟩)
  · exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩
      (Or.inl ⟨q, hq, h1, by omega⟩)
  · have huT := hQ hu
    rcases e with e | e | e
    · rw [stA_eq] at e; exact other u huT _ (by simp) (by simp) (by simp) e
    · exact other u huT 3496#u64 (by simp) (by simp) (by simp) e
    · exact other u huT 3504#u64 (by simp) (by simp) (by simp) e
  · obtain ⟨c, hc, x, k, hx, ha⟩ := h
    have := (J.sr.scp.out c hc x k hx _ ha).1 t _ hth
    omega
  · have := J.sr.tcb_ks ht
    unfold SKsA at h
    unfold ksSizeA at this; omega
  · rcases e with e | e | e | e
    · rw [scA_eq] at e; exact other u hu _ (by simp) (by simp) (by simp) e
    · exact other u hu 3480#u64 (by simp) (by simp) (by simp) e
    · exact other u hu 3488#u64 (by simp) (by simp) (by simp) e
    · rw [inqA_eq] at e; exact other u hu _ (by simp) (by simp) (by simp) e

/-- **`BufCover` across the loop.** -/
theorem JStage3TA.bufCover_sigWA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hq : q ∈ N) (hQ : Q ⊆ Z.T)
    (w : WritesIn st s s' (fun b => SigWrA Q q b ∨ MWrA (st := st) Z m σ s b)) (K : NtfnTcbKeepA σ σ') :
    BufCover st Z.T Bf s' σ' := by
  have kept : ∀ t ∈ Z.T, ∀ K : U64, (K.val < 224 ∨ K.val = 3512) → K.val % 8 = 0 →
      L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8
    have htH : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      exact this
    have hal := J.ent.heap.align t _ htH
    have hfit := (J.sr.core.tcbs t ht).fits
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [HKind.bits] at hal
    refine w.mem_eq ?_ (J.sigW_tcbWordA hq hQ ht hK)
    show (wa t K).val % 8 = 0
    omega
  have sb : ∀ t ∈ Z.T, sbWordA t = wa t 64#u64 := by
    intro t _
    have h64 : core.num.U64.wrapping_mul layout.tcb.SLOT_BUFFER layout.cte.SIZE = 64#u64 := by
      first
        | rfl
        | decide
        | (unfold layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl)
    unfold sbWordA
    rw [h64]
  have osk : OSKeep st {y | ∃ t ∈ Z.T, y = sbWordA t} s s' := by
    rintro y ⟨t, ht, rfl⟩
    have hfit := (J.sr.core.tcbs t ht).fits
    have e64 : (wa t 64#u64).val = t.val + 64 := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
    have step : ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
        L.mem s' (wa (sbWordA t) o) = L.mem s (wa (sbWordA t) o) := by
      intro o o1 o2
      have hK : (wa 64#u64 o).val = 64 + o.val := by
        rw [wa_valm, show (64#u64 : U64).val = 64 by simp]; exact Nat.mod_eq_of_lt (by omega)
      have e : wa (sbWordA t) o = wa t (wa 64#u64 o) := by
        apply UScalar.eq_of_val_eq
        have l : (wa (wa t 64#u64) o).val = t.val + 64 + o.val := by
          rw [wa_valm, e64]; exact Nat.mod_eq_of_lt (by omega)
        have r : (wa t (wa 64#u64 o)).val = t.val + (64 + o.val) := by
          rw [wa_valm, hK]; exact Nat.mod_eq_of_lt (by omega)
        rw [sb t ht, l, r]; omega
      rw [e]
      exact kept t ht _ (Or.inl (by omega)) (by omega)
    have e0 : wa (sbWordA t) 0#u64 = sbWordA t := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := step 0#u64 (by simp) (by simp); rwa [e0] at this, step 8#u64 (by simp) (by simp),
      step 16#u64 (by simp) (by simp), step 24#u64 (by simp) (by simp)⟩
  refine BufCover.frameK J.bufCover (fun t ht => ?_) (fun t ht => osk.capA ⟨t, ht, rfl⟩) (fun t ht => ?_) K.buf
  · rw [ibWordA_eq]
    exact kept t ht _ (Or.inr (by simp)) (by simp)
  · obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
    exact ⟨x, hx⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The concrete J5 slot does not read the ghost queues or current objects, so J5 at `Z` is J5 at the queues
`of_schedWrN` writes. -/
theorem J5A_updQ (Z : XSetsA) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
    (curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef) :
    J5A st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } = J5A st Z := rfl

/-- The same for the loop's J7 slot. -/
theorem J7LA_updQ (nA : U64) (Z : XSetsA) (Q : U64 → U64 → List U64) (Rl : U64 → List U64)
    (curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef) :
    J7LA st (J7R2A st ar nA) { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } =
      J7LA st (J7R2A st ar nA) Z := rfl

end

end Fl4ProofsA64.P3
