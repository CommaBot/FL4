/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2b): **`NtfnWaitKeepA`** (`Stage3IpcFl4KeepA`'s hypothesis) from the narrow
write sets of a send to a waiting receiver (`EpSendFpA.send_ipc_recv_fpA`,
`IpcScSendPushA.send_ipc_recv_pushDonate_fpA`).

* **`JStage3A.tcbWord_offMwrA`**: a TCB's links and block word are not scheduler or SC words.
* **`JStage3A.ntfnWait_sendA`**.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcFl4KeepA
import Fl4ProofsA64.P3.EpSendFpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A}
  {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
variable (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

/-- A TCB word at an offset the scheduler and SC code do not write (links and block word included). -/
theorem JStage3A.tcbWord_offMwrA {t K : U64} (ht : t ∈ Z.T) (hK : K.val < 4096)
    (h : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) :
    ¬ MWrA (st := st) Z m σ s (wa t K) := by
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hth := (J.sr.thT t).2 ht
  have hsz : ObjKindA.size .tcb = 4096 := rfl
  have other : ∀ u ∈ Z.T, ∀ K' : U64, K'.val < 4096 → K.val ≠ K'.val → wa t K ≠ wa u K' := by
    intro u hu K' k1 k2 h
    have hfu := (J.sr.core.tcbs u hu).fits
    have hv' : (wa u K').val = u.val + K'.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have h' := congrArg (fun w : U64 => w.val) h
    simp only [hv, hv'] at h'
    by_cases e : u = t
    · subst e; omega
    · have := J.sr.place.apart u t .tcb .tcb ((J.sr.thT u).2 hu) hth e
      omega
  rintro (c | c | ⟨u, hu, e⟩)
  · obtain ⟨c0, hc, x, k, hx, ha⟩ := c
    have := (J.sr.scp.out c0 hc x k hx _ ha).1 t _ hth
    omega
  · have := J.sr.tcb_ks ht
    unfold SKsA at c
    unfold ksSizeA at this; omega
  · rcases e with e | e | e | e
    · rw [scA_eq] at e; exact other u hu _ (by simp) (by simpa using h.1) e
    · exact other u hu 3480#u64 (by simp) (by simpa using h.2.1) e
    · exact other u hu 3488#u64 (by simp) (by simpa using h.2.2.1) e
    · rw [inqA_eq] at e; exact other u hu _ (by simp) (by simpa using h.2.2.2) e

/-- **`NtfnWaitKeepA`** from `send_ipc_recv_fpA`'s write set: the threads waiting on a notification are not on the
endpoint (`hdb`: the receiver is), so no `Ep` link or block word of theirs is written. The write set may further
have reply objects' words and TCB reply words (the reply push of a donating call). -/
theorem JStage3A.ntfnWait_sendA {W : Prop} {t e d : U64} (ht : t ∈ Z.T) (he : e ∈ E) (hd : d ∈ Z.T)
    (hdb : L.mem s (Notif.tBlockA d) = e)
    (w : WritesIn st s s' (fun b => SendFpA st Z.T Rp Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t e d W b ∨
      (∃ r ∈ Rp, r.val ≤ b.val ∧ b.val < r.val + 32) ∨ ∃ u ∈ Z.T, b = tReplyA u)) :
    NtfnWaitKeepA Z.T N (L.mem s) (L.mem s') := by
  intro y hy hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have notE : ∀ u ∈ Z.T, L.mem s (Notif.tBlockA u) = e → u ≠ y := fun u _ hu c => by
    subst c
    rw [hu] at hN
    have := hP.ne e hN e he
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have apart : ∀ u ∈ Z.T, u ≠ y → u.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ u.val := fun u hu ne => by
      have := J.sr.place.apart u y .tcb .tcb ((J.sr.thT u).2 hu) ((J.sr.thT y).2 hy) ne
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
    refine w.mem_eq hal ?_
    rintro ((c | ⟨r, hr, c⟩ | ⟨-, c⟩ | c | c) | ⟨r, hr, c⟩ | ⟨u, hu, c⟩)
    · rcases c with c | ⟨u, hu, hub, c⟩ | ⟨r, c⟩ | c
      · have := hP.e.et e he y hy; unfold EW at c; omega
      · have := apart u hu (notE u hu hub)
        have := (hP.e.tcb u hu).fits
        unfold TL at c; omega
      · have hfd := (hP.e.tcb d hd).fits
        have h1 := regIdxA_lt r
        rw [Endp.regA_val (hP.e.tcb d hd) h1] at c
        have := apart d hd (notE d hd hdb)
        omega
      · have := hP.e.bt _ c y hy; omega
    · have h1 := hP.e.rt r hr y hy
      have h2 : b.val = r.val := by rw [c, Endp.rTcbA_val]
      omega
    · have h1 : b.val = t.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb t ht)
      by_cases ety : t = y
      · subst ety; omega
      · have := apart t ht ety; omega
    · have h1 : b.val = d.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb d hd)
      have := apart d hd (notE d hd hdb)
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
    · have := hP.e.rt r hr y hy
      omega
    · have h1 : b.val = u.val + 3360 := by rw [c]; exact Endp.val_reply (hP.e.tcb u hu)
      by_cases euy : u = y
      · subst euy; omega
      · have := apart u hu euy; omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

end

end

end Fl4ProofsA64.P3
