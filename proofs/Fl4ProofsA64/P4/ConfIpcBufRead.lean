/-
P4 (DESIGN.md §9), confidentiality **C3i, the IPC buffer is readable** (l4v `lookup_ipc_buffer_has_read_auth`).

`lookupIpcBuffer_recv_read`: the buffer a receive-side `lookupIpcBuffer` returns lies in the receiver's frame cap, which is read-write, so
the policy has `(label t, read, label a)` for every address `a` of the buffer: the read-direction twin of `lookupIpcBuffer_recv`
(`AcIpcBuf`, the `write` edge), proved the same way from `PasRefined.objs` (`.caps`). `ptrRange_canRead`: a thread of the subject's label
reads its own buffer. Hypotheses as `lookupIpcBuffer_recv` (the buffer is aligned, the frame does not wrap): no new ones.

No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcBuf
import Fl4ProofsA64.P4.ConfEquiv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}

theorem lookupIpcBuffer_recv_read {σ : State Z} (hp : PasRefined aag σ) {t : ObjRef} {x : Option ObjRef × State Z}
    (h : x ∈ ((lookupIpcBuffer true t : SMonad Z (Option ObjRef)) σ).1) {tcb : Tcb}
    (hk : σ.kheap t = some (.tcb tcb)) (hal : tcb.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0)
    (hnw : ∀ p R sz dev md, tcb.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
      p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64) :
    x.2 = σ ∧ ∀ b, x.1 = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧
      ∀ a ∈ ptrRange b msgAlignBits, (aag.objAbs t, .read, aag.objAbs a) ∈ aag.policy := by
  refine ⟨(lookupIpcBuffer_ro (Z := Z) true t).ro σ x h, fun b hb => ?_⟩
  unfold lookupIpcBuffer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbIpcBuffer t)).ro σ y1 hy1
  have v1 : y1.1 = tcb.tcbIpcBuffer := by
    unfold threadGet at hy1
    obtain ⟨z, hz, h2⟩ := bind_mem hy1
    unfold NonDet.getsThe at hz
    have hg : getTcb t σ = some tcb := getTcb_eq.mpr hk
    simp only [hg, NonDet.assertOpt, NonDet.pure, Set.mem_singleton_iff] at hz
    have e := pure_mem h2
    rw [e, hz]
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨hc, -⟩ := getCap_memC hy3
  have hcap : capsOfState σ (t, tcbCnodeIndex 2) = some tcb.tcbIpcframe := by
    simp only [capsOfState, hk, capOf]
    exact tcbCnodeMap_ipcframe tcb
  have hc' : capsOfState σ (t, tcbCnodeIndex 2) = some y3.1 := by
    have : capsOfState y1.2 (t, tcbCnodeIndex 2) = some y3.1 := hc
    rwa [e1] at this
  have ec : y3.1 = tcb.tcbIpcframe := by
    rw [hcap] at hc'
    exact (Option.some.inj hc').symm
  have none_case : ∀ {τ : State Z}, x ∈ ((pure none : SMonad Z (Option ObjRef)) τ).1 → False := by
    intro τ hn
    rw [pure_mem hn] at hb
    cases hb
  rw [ec] at h3
  have frame : ∃ p R vms md, tcb.tcbIpcframe = .archObjectCap (.frameCap p R vms false md) ∧
      (vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬(true : Bool) = true) ∧
      x ∈ ((pure (some (p + (y1.1 &&& mask (pageBitsForSize vms)))) : SMonad Z (Option ObjRef)) y3.2).1 := by
    cases hfr : tcb.tcbIpcframe with
    | archObjectCap ac =>
      rw [hfr] at h3
      cases ac with
      | frameCap p R vms dev md =>
        cases dev with
        | true => exact (none_case h3).elim
        | false =>
          dsimp only at h3
          by_cases hR : vmReadWrite ⊆ R ∨ vmReadOnly ⊆ R ∧ ¬(true : Bool) = true
          · rw [if_pos hR] at h3
            exact ⟨p, R, vms, md, rfl, hR, h3⟩
          · rw [if_neg hR] at h3
            exact (none_case h3).elim
      | _ => exact (none_case h3).elim
    | _ =>
      rw [hfr] at h3
      exact (none_case h3).elim
  obtain ⟨p, R, vms, md, hfr, hR, h3⟩ := frame
  have ex := pure_mem h3
  have eb : b = p + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize vms)) := by
    rw [ex] at hb
    have := (Option.some.inj hb).symm
    rw [this, v1]
  have hw : Rights.allowRead ∈ R := by
    rcases hR with h | ⟨_, h⟩
    · exact h (by simp [vmReadWrite])
    · exact absurd rfl h
  have hno := hnw p R vms false md hfr
  have hoff := ipcOffset_bound tcb.tcbIpcBuffer vms hal
  have hpos : 0 < 2 ^ msgAlignBits := Nat.two_pow_pos _
  have hbn : b.toNat = p.toNat + (tcb.tcbIpcBuffer &&& mask (pageBitsForSize vms)).toNat := by
    rw [eb, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, fun a ha => ?_⟩
  · have hin : a ∈ ptrRange p (pageBitsForSize vms) := by
      obtain ⟨a1, a2⟩ := ha
      exact ⟨by omega, by omega⟩
    rw [hfr] at hcap
    exact hp.objs t .read a (.caps (t, tcbCnodeIndex 2) _ a .read hcap
      (by simpa [objRefsAc, archObjRefsAc] using hin)
      (by simp [capAuthConferred, archCapAuthConferred, vspaceCapRightsToAuth, hw]))


/-- A thread of the subject's label reads every address its receive buffer covers. -/
theorem ptrRange_canRead {t : ObjRef} (hown : aag.objAbs t = aag.subject) {b : ObjRef}
    (h : ∀ a ∈ ptrRange b msgAlignBits, (aag.objAbs t, .read, aag.objAbs a) ∈ aag.policy) :
    ∀ a ∈ ptrRange b msgAlignBits, aag.canRead a := fun a ha => by
  have := h a ha
  rw [hown] at this
  exact SubjectReads.read this

end

end Fl4ProofsA64.P4
