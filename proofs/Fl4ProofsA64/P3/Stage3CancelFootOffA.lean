/-
P3 (aarch64, A64-P3 Stage 3, e5b): **what `CancelFootA` does not write** (the frame of the frozen cancel footprint).

* `JStage3BA.cancelFoot_tcbOffA`: a TCB word of any `u ∈ T` outside the state word, the `Ep` links and the fault word
  (so `scA u`, `tTflA u`, the `Sched` links, ...) is not in `CancelFootA`.
* `JStage3BA.cancelFoot_ntfnOffA`: no notification word (`nScA n`, ...) is in `CancelFootA`.

Both are consumers' lemmas at the footprint level; the rest of the stage uses them through `WritesIn.mem_eq`.
No named premise. New module.
-/
import Fl4ProofsA64.P3.ReplyHookRecvA
import Fl4ProofsA64.P3.DelEpRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A TCB word outside the state word, the `Ep` links and the fault word is not written by the cancel. -/
theorem JStage3BA.cancelFoot_tcbOffA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t u K : U64} (he : L.mem s (Notif.tBlockA t) ∈ E) (ht : t ∈ Z.T) (hu : u ∈ Z.T) (hK : K.val < 4096)
    (h7 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504) (hf : K.val ≠ 3376) :
    ¬ CancelFootA st Rp Z.T s t (wa u K) := by
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u K).val = u.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have huH : H u = some .tcb := by
    have : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
    exact this
  have hQ : {q | q ∈ Z.T ∧ L.mem s (Notif.tBlockA q) = L.mem s (Notif.tBlockA t)} ⊆ Z.T := fun _ h => h.1
  rintro (h | h | h)
  · have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, val_fault (J.iplaced.e.tcb t ht)] at h'
    by_cases ett : u = t
    · subst ett; omega
    · have := tcb_disj J.iplaced.e hu ht (Ne.symm ett)
      omega
  · rcases J.epSig_casesA he hQ h with h | ⟨v, hv', e⟩
    · exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩ h
    have hfv := (J.sr.core.tcbs v hv').fits
    have other : ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa u K ≠ wa v K' := by
      intro K' k1 k2 h
      have hv'' : (wa v K').val = v.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have h' := congrArg (fun w : U64 => w.val) h
      simp only [hv, hv''] at h'
      by_cases e : v = u
      · subst e; omega
      · have := J.sr.place.apart v u .tcb .tcb ((J.sr.thT v).2 hv') ((J.sr.thT u).2 hu) e
        have hsz : ObjKindA.size .tcb = 4096 := rfl
        omega
    rcases e with e | e | e
    · exact other _ (by simp) (by simpa using h7.1) e
    · exact other _ (by simp) (by simpa using h7.2.1) e
    · exact other _ (by simp) (by simpa using h7.2.2) e
  · have := J.sr.tcb_ks hu
    unfold SKsA at h
    unfold ksSizeA at this
    omega

/-- No notification word is written by the cancel. -/
theorem JStage3BA.cancelFoot_ntfnOffA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t q b : U64} (he : L.mem s (Notif.tBlockA t) ∈ E) (ht : t ∈ Z.T) (hq : q ∈ N)
    (lo : q.val ≤ b.val) (hi : b.val < q.val + 40) :
    ¬ CancelFootA st Rp Z.T s t b := by
  have hP := J.iplaced
  have hw : IpcObjWA N E Rp b := Or.inl ⟨q, hq, lo, by omega⟩
  have hQ : {q | q ∈ Z.T ∧ L.mem s (Notif.tBlockA q) = L.mem s (Notif.tBlockA t)} ⊆ Z.T := fun _ h => h.1
  rintro (h | h | h)
  · have hta := hP.e.tcb t ht
    have hbv : b.val = t.val + 3376 := by rw [h]; exact val_fault hta
    have := hP.n.disj q hq t ht
    omega
  · rcases h with h | ⟨r, hr, e⟩ | ⟨u, hu, h⟩
    · unfold EW at h
      have := hP.ne q hq _ he
      omega
    · have : b.val = r.val := by rw [e, Endp.rTcbA_val]
      have := hP.nr q hq r hr
      omega
    · have huT := hQ hu
      have hta := hP.e.tcb u huT
      have := hP.n.disj q hq u huT
      rcases h with h | h
      · have : b.val = u.val + 3328 := by rw [h, Endp.val_st hta]
        omega
      · unfold TL at h; omega
  · have := J.ipc_ksA hw
    unfold SKsA at h
    unfold ksSizeA at this
    omega

end

end

end Fl4ProofsA64.P3
