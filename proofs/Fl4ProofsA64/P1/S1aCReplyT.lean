/-
P1 (aarch64, A64-P1 completion, stage 1 (a15), part 2): **TCB field writes off the liveness offsets**, for the
Reply cap invocation's fault reply and timeout fault.

* **`FldW`**: a TCB field from offset 224, off the liveness offsets (`LvO`) and off `IPC_BUFFER` / the VCPU links.
  **`FldW.kw8`**: such a word is a `K8` word. **`LvF.ofFld`**: writing such words writes no liveness word.
  **`DMD.ofFld`**: such a step from a `BlkOK` state is a `DMD p` step.
* **`XferRegW.fld`**: the register words (`handle_fault_reply`'s, QueueIpcFoot's `handle_fault_reply.rg`) are `FldW`.
* **`faults.set_fault.fw`**: `set_fault` writes only `FldW` words (the fault and lookup-failure words, 3376–3424).

Named premises: none.
-/
import Fl4ProofsA64.P1.S1aCReplyRm
import Fl4ProofsA64.P1.QueueIpcFoot

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A TCB field off the liveness offsets** (module docstring). -/
def FldW (T : Set U64) (b : U64) : Prop :=
  ∃ y ∈ T, ∃ K : U64, 224 ≤ K.val ∧ K.val < 4096 ∧ K.val % 8 = 0 ∧ ¬ LvO K.val ∧ K.val ≠ 3512 ∧
    K.val ≠ 3664 ∧ K.val ≠ 3672 ∧ b = wa y K

theorem FldW.kw8 {T Cs Sg Scs Es : Set U64} {Z : U64 → Nat} {s : S} {b : U64} (h : FldW T b) :
    K8.KW st T Cs Sg Scs Z Es s b := by
  obtain ⟨y, hy, K, h1, h2, -, h4, h5, h6, h7, e⟩ := h
  refine Or.inl ⟨y, hy, K, h1, h2, ?_, ⟨?_, h6, h7, h5⟩, e⟩ <;> intro e' <;> exact h4 (by unfold LvO; omega)

theorem XferRegW.fld {T : Set U64} {b : U64} (h : XferRegW T ∅ b) : FldW T b := by
  rcases h with ⟨y, hy, K, h1, h2, h3, e⟩ | h
  · exact ⟨y, hy, K, by omega, by omega, h3, by unfold LvO; omega, by omega, by omega, by omega, e⟩
  · exact (h : False).elim

section atom
variable {T Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {s : S} (C : LvC st T Cs Ω Sg Rp Scs Nt Z s)
include C

/-- **Writing `FldW` words writes no liveness word.** -/
theorem LvF.ofFld {s' : S} (w : WritesIn st s s' (FldW T)) : LvF st T Cs Rp Scs Nt LvX.none s s' := by
  have nd : ∀ c ∈ Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
      L.mem s' (L.nodeAt s' c o) = L.mem s (L.nodeAt s c o) := by
    intro c hc o ho h8
    rw [nodeAt_of_ksb w.1]
    refine w.mem_eq (nodeAt_aligned (C.nodes c hc) ho h8) fun hb => ?_
    obtain ⟨y, hy, K, -, h2, -, -, -, -, -, e⟩ := hb
    exact node_ne_field (C.nodes c hc) ho hy (C.tcb y hy) h2 e
  have om : ∀ a ∈ Ω, L.mem s' a = L.mem s a := by
    intro a ha
    refine w.mem_eq (C.om a ha).1 fun hb => ?_
    obtain ⟨y, hy, K, -, h2, -, -, -, -, -, e⟩ := hb
    exact out_ne_field (C.om a ha) hy (C.tcb y hy) h2 (congrArg UScalar.val e).symm
  refine ⟨w.1, w.2.1, ?_, fun c hc => ?_, fun y hy K hK _ => ?_, fun c hc o hO _ => om _ (C.scO hc hO.lt.1 hO.lt.2),
    fun n hn o hO _ => om _ (C.ntO hn hO), fun r hr o hO _ => om _ (C.rpO hr hO.lt.1 hO.lt.2)⟩
  · unfold LawfulStore.idleW; rw [w.2.1]
    exact nd _ C.cur _ (by rw [idle8]; omega) (by rw [idle8])
  · exact nd c hc _ (by rw [debug_val]; omega) (by rw [debug_val])
  · refine w.mem_eq (C.al_t hy hK) fun hb => ?_
    obtain ⟨y', hy', K', -, h2, -, h4, -, -, -, e⟩ := hb
    refine field_ne (C.tcb y hy) (C.tcb y' hy') hK.lt.1 h2 (fun _ ev => h4 ?_) e
    rw [← ev]; exact hK

end atom

/-- **A `FldW` step from a `BlkOK` state is a `DMD p` step.** -/
theorem DMD.ofFld (p : U64) {s s' : S} (h : BK s) (h0 : H 0#u64 = none) (Y : SymL st H Cs s)
    (VR : ValidReplies st H s) (w : WritesIn st s s' (FldW H.tcbs)) : DMD st H Cs p s s' :=
  DMD.ofNone h h0 Y VR (K8.Foot.d (w.mono fun _ hb => FldW.kw8 hb)) (LvF.ofFld (LvC.of_blk h) w)

/-- **`set_fault` writes only `FldW` words** (module docstring). -/
theorem faults.set_fault.fw {T : Set U64} (s : S) (t : obj.Tcb) (f : error.Fault) (hT : TcbPlaced T) (ht : t ∈ T) :
    faults.set_fault st s t f ⦃ s' => WritesIn st s s' (FldW T) ⦄ := by
  have W : ∀ {s₁ : S} (K v : U64), WritesIn st s s₁ (FldW T) → 3376 ≤ K.val → K.val < 3432 →
      K.val % 8 = 0 → WritesIn st s (L.wr s₁ (core.num.U64.wrapping_add t K) v) (FldW T) :=
    fun K v e h1 h2 h3 => (e.trans (writesIn_wr (field_aligned (hT t ht) (by omega) h3))).mono fun b hb =>
      hb.elim id fun e' => ⟨t, ht, K, by omega, by omega, h3, by unfold LvO; omega, by omega, by omega, by omega, e'⟩
  unfold faults.set_fault
  refine WP.spec_bind (Pₘ := fun r : S × U64 × U64 × U64 × U64 => WritesIn st s r.1 (FldW T)) ?_ ?_
  · split
    all_goals first | exact (WP.spec_ok _).2 (WritesIn.refl _ _) | skip
    · refine WP.spec_bind (P0.error.LookupFault.encode.p0 _) ?_
      rintro ⟨lt, l0, l1⟩ -
      try simp only [uncurry_apply_pair]
      refine WP.spec_bind (obj.Tcb.set_lf_type.wr s t lt) fun s2 e2 => ?_
      subst e2
      have h2 := W (s₁ := s) 3408#u64 lt (WritesIn.refl _ _) (by simp) (by simp) (by simp)
      refine WP.spec_bind (obj.Tcb.set_lf_w0.wr _ t l0) fun s3 e3 => ?_
      subst e3
      have h3 := W 3416#u64 l0 h2 (by simp) (by simp) (by simp)
      refine WP.spec_bind (obj.Tcb.set_lf_w1.wr _ t l1) fun s4 e4 => ?_
      subst e4
      have h4 := W 3424#u64 l1 h3 (by simp) (by simp) (by simp)
      refine WP.spec_bind (Pₘ := fun _ : U64 => True) ?_ fun i _ => (WP.spec_ok _).2 h4
      split <;> exact (WP.spec_ok _).2 trivial
    · refine WP.spec_bind (Pₘ := fun _ : U64 => True) ?_ fun i _ =>
        (WP.spec_ok _).2 (WritesIn.refl _ _)
      split <;> exact (WP.spec_ok _).2 trivial
    · refine WP.spec_bind (Pₘ := fun _ : U64 => True) ?_ fun i _ =>
        (WP.spec_ok _).2 (WritesIn.refl _ _)
      split <;> exact (WP.spec_ok _).2 trivial
  · rintro ⟨s1, ty, w0, w1, w2⟩ hh
    try simp only [uncurry_apply_pair]
    simp only at hh
    refine WP.spec_bind (obj.Tcb.set_fault_type.spec s1 t ty) fun s2 e2 => ?_
    subst e2
    have h2 := W (s₁ := s1) 3376#u64 ty hh (by simp) (by simp) (by simp)
    refine WP.spec_bind (obj.Tcb.set_fault_w0.wr _ t w0) fun s3 e3 => ?_
    subst e3
    have h3 := W 3384#u64 w0 h2 (by simp) (by simp) (by simp)
    refine WP.spec_bind (obj.Tcb.set_fault_w1.wr _ t w1) fun s4 e4 => ?_
    subst e4
    have h4 := W 3392#u64 w1 h3 (by simp) (by simp) (by simp)
    exact WP.spec_mono (obj.Tcb.set_fault_w2.wr _ t w2) fun s5 e5 => by
      subst e5; exact W 3400#u64 w2 h4 (by simp) (by simp) (by simp)

end Fl4ProofsA64.P1.W7.R.ST
