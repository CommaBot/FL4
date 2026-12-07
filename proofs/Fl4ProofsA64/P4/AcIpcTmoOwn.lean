/-
P4 (DESIGN.md §9), S3a-T, AArch64: **the timeout fault of the subject's own thread** (`fl4HandleTimeout c ex`, `c` the
subject): the send on its timeout handler endpoint is the subject's own send, so the whole dispatcher (`sendG_dispatch'`,
every endpoint state, grant or not) applies. The handler endpoint's send right comes from `VfhSpecA`; `canDonate` is
`false`, so no donation facts are needed.

No [J]/[P]/[W] premises beyond `VfhSpecA` (derived by `vfhSpec_of_entry`).
-/
import Fl4ProofsA64.P4.AcIpcDisp
import Fl4ProofsA64.P4.AcVfhSpecA
import Fl4ProofsA64.P4.AcIpcTmoKeep

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ σ' : State Z}

/-- What the timeout send uses of the thread and of a receiver waiting at its handler (heap facts only). -/
structure TmoHyp (thread : ObjRef) (tc : Tcb) (σ : State Z) : Prop where
  thr : σ.kheap thread = some (.tcb tc)
  notRecv : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl
  waiting : ∀ ref badge rights, tc.tcbTimeoutHandler = .endpointCap ref badge rights →
    ∀ dest q, σ.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
      σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
      td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
      (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
        p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

/-- **`fl4HandleTimeout`** of the subject's thread. -/
theorem fl4HandleTimeout_own (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {c : ObjRef}
    {ex : Fault} {tc : Tcb} (hvh : validFaultHandler tc.tcbTimeoutHandler) (hown : aag.objAbs c = aag.subject)
    (H : TmoHyp c tc σ) {x : Unit × State Z}
    (h : x ∈ ((fl4HandleTimeout c ex : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  have htc := H.thr
  have hcs0 : capsOfState σ (getTcbTimeoutHandlerPtr c) = some tc.tcbTimeoutHandler := capsOfState_timeout htc
  unfold fl4HandleTimeout at h
  obtain ⟨⟨valid, s1⟩, h1, h2⟩ := bind_mem h
  have hv1 : valid = isEpCap tc.tcbTimeoutHandler ∧ s1 = σ := by
    unfold isValidTimeoutHandler at h1
    obtain ⟨⟨sl, s0⟩, g1, g2⟩ := bind_mem h1
    have e1 : (sl, s0) = (getTcbTimeoutHandlerPtr c, σ) := pure_mem g1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2] at g2
    obtain ⟨⟨cp, s00⟩, g3, g4⟩ := bind_mem g2
    have g := getCap_memC g3
    have e4 : (valid, s1) = (isEpCap cp, s00) := pure_mem g4
    have ecp : cp = tc.tcbTimeoutHandler := Option.some.inj (g.1.symm.trans hcs0)
    refine ⟨(Prod.mk.inj e4).1.trans (by rw [ecp]), (Prod.mk.inj e4).2.trans g.2⟩
  obtain ⟨ev, e1⟩ := hv1
  rw [e1] at h2
  obtain ⟨⟨u, s2⟩, a1, a2⟩ := bind_mem h2
  have av := assert_memS a1
  have hvalid : isEpCap tc.tcbTimeoutHandler = true := by rw [← ev]; exact av.1
  have es2 : s2 = σ := (Prod.mk.inj av.2).2
  rw [es2] at a2
  obtain ⟨⟨slot, s3⟩, a3, a4⟩ := bind_mem a2
  have e3 : (slot, s3) = (getTcbTimeoutHandlerPtr c, σ) := pure_mem a3
  rw [(Prod.mk.inj e3).1, (Prod.mk.inj e3).2] at a4
  obtain ⟨⟨cp, s4⟩, a5, a6⟩ := bind_mem a4
  have g5 := getCap_memC a5
  have es4 : s4 = σ := g5.2
  have ecp : cp = tc.tcbTimeoutHandler := Option.some.inj (g5.1.symm.trans hcs0)
  rw [es4] at a6
  obtain ⟨⟨hb, s5⟩, a7, a8⟩ := bind_mem a6
  rw [ecp] at a7
  unfold fl4SendFaultIpc at a7
  cases hth : tc.tcbTimeoutHandler with
  | endpointCap ref badge rights =>
    rw [hth] at a7
    dsimp only at a7
    obtain ⟨⟨u1, s6⟩, b1, b2⟩ := bind_mem a7
    obtain ⟨t6, ht6, ex6⟩ := threadSet_memT b1
    rw [htc] at ht6
    cases ht6
    have es5 : s6 = updHeap σ c (.tcb { tc with tcbFault := some ex }) := (Prod.mk.inj ex6).2
    have k0 : SendK aag σ c ∅ σ := SendK.start hp htc
    have k5 : SendK aag σ c ∅ s6 := by
      rw [es5]
      refine k0.write hm htc trivial trivial (fun _ => rfl) rfl ?_ (fun _ => ⟨_, rfl⟩) (fun hq => absurd rfl hq)
      exact PasRefined.of_tcbLink (p := c) (t := tc) (t' := { tc with tcbFault := some ex }) hp htc rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (fun sc h => Or.inl h) (fun y hy => Or.inl hy) (fun _ _ _ _ => Or.inl rfl)
    have h5t : s6.kheap c = some (.tcb { tc with tcbFault := some ex }) := by rw [es5, updHeap_eq]
    have i5 : Integrity aag σ s6 := k5.close_own hm hown htc h5t (fun _ => rfl)
    have keep : ∀ q ko, q ≠ c → σ.kheap q = some ko → s6.kheap q = some ko := fun q ko hq hk => by
      rw [es5, updHeap_ne hq]; exact hk
    have hsend : Rights.allowWrite ∈ rights :=
      validFaultHandler_send hvh hth
    have hcs : capsOfState σ (getTcbTimeoutHandlerPtr c) = some (.endpointCap ref badge rights) := by
      rw [hcs0, hth]
    have edge : ∀ a, a ∈ capRightsToAuth rights true → (aag.subject, a, aag.objAbs ref) ∈ aag.policy := fun a ha => by
      rw [← hown]
      exact hp.objs _ _ _ (.caps (getTcbTimeoutHandlerPtr c) _ ref a hcs (by simp [objRefsAc, objRefs]) ha)
    have F : DispBase c ref { tc with tcbFault := some ex } s6 :=
    { thr := h5t
      waiting := fun dest q hep => by
        have hne : ref ≠ c := by
          intro e'
          rw [e', h5t] at hep
          cases hep
        rw [es5, updHeap_ne hne] at hep
        obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := H.waiting ref badge rights hth dest q hep
        have hnd : c ≠ dest := by
          intro e'
          rw [← e', htc] at hd
          cases hd
          exact H.notRecv _ _ _ hst
        exact ⟨reply, td, pl, keep _ _ (Ne.symm hnd) hd, hst, hnd, hal, hnw⟩ }
    obtain ⟨⟨u2, s7⟩, c1, c2⟩ := bind_mem b2
    rw [fl4SendIpc_eqG] at c1
    have R := sendG_dispatch' faultXfer_fl4 hm k5.pas hown hsend edge F (fun hd => absurd hd (by decide))
      (fun hd => absurd hd (by decide)) c1
    have e7 : (hb, s5) = (true, s7) := pure_mem c2
    have e8 : x.2 = s7 := by
      rw [(Prod.mk.inj (pure_mem a8)).2]
      exact (Prod.mk.inj e7).2
    rw [e8]
    exact ⟨Integrity.trans i5 R.1, R.2⟩
  | _ =>
    rw [hth] at hvalid
    simp [isEpCap] at hvalid

/-- What a reply needs of the state its caller is resumed in, when the caller then gets a timeout fault: its timeout
handler is valid and a receiver waiting at it is a good receiver. -/
def TmoFacts (σ : State Z) (t : Tcb) (fault : Option Fault) : Prop :=
  (isEpCap t.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)) →
    validFaultHandler t.tcbTimeoutHandler ∧
    ∀ ref badge rights, t.tcbTimeoutHandler = .endpointCap ref badge rights →
      ∀ dest q, σ.kheap ref = some (.endpoint (.recvEP (dest :: q))) → ∃ reply td pl,
        σ.kheap dest = some (.tcb td) ∧ td.tcbState = .blockedOnReceive ref reply pl ∧
        td.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0 ∧
        (∀ p R sz dev md, td.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
          p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64)

/-- No timeout fault follows: nothing is needed. -/
theorem TmoFacts.of_no {t : Tcb} {fault : Option Fault}
    (h : ¬(isEpCap t.tcbTimeoutHandler = true) ∨ fault.elim false isTimeoutFault = true) : TmoFacts σ t fault :=
  fun hc => by rcases h with n | n; exact absurd hc.1 n; exact absurd n hc.2

/-- The facts at the entry state carry over to a later state of the reply: endpoints are the same, other threads keep
their state and IPC buffer, and the caller's timeout handler is the same (when it is an endpoint). -/
theorem TmoFacts.transport {c : ObjRef} {tc t9 : Tcb} {fault : Option Fault} {s9 : State Z}
    (H : TmoFacts σ tc fault) (hE : EpIff σ s9) (hK : TcbKeep c σ s9) (htc : σ.kheap c = some (.tcb tc))
    (hnr : ∀ ep r pl, tc.tcbState ≠ .blockedOnReceive ep r pl)
    (hh : isEpCap t9.tcbTimeoutHandler = true → t9.tcbTimeoutHandler = tc.tcbTimeoutHandler) :
    TmoFacts s9 t9 fault := by
  intro ⟨he, hf⟩
  have e := hh he
  obtain ⟨hv, hw⟩ := H ⟨by rw [← e]; exact he, hf⟩
  refine ⟨by rw [e]; exact hv, fun ref badge rights hcap dest q hep => ?_⟩
  rw [e] at hcap
  obtain ⟨reply, td, pl, hd, hst, hal, hnw⟩ := hw ref badge rights hcap dest q ((hE ref _).2 hep)
  have hne : dest ≠ c := by
    intro e'
    rw [e', htc] at hd
    cases hd
    exact hnr _ _ _ hst
  obtain ⟨td', hd', s', b', f'⟩ := hK dest td hne hd
  exact ⟨reply, td', pl, hd', by rw [s']; exact hst, by rw [b']; exact hal,
    fun p R sz dev md h => hnw p R sz dev md (by
      rcases f' with f' | ⟨_, g⟩
      · rw [← f']; exact h
      · rw [h] at g; simp [isUntypedCap] at g)⟩

end

end Fl4ProofsA64.P4
