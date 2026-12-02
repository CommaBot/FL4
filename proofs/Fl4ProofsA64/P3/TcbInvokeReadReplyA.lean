/-
P3 (AArch64): ReadRegisters Call badge and tag, and the matching
replyFromKernel steps. [J] The caller is a live, related TCB.
-/
import Fl4ProofsA64.P3.EpXferA
import Fl4ProofsA64.P3.TcbInvokeReadDataA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)} {SR : S → State Unit → Prop}
variable {s : S} {σ : State Unit} {caller : U64} {x : Tcb}

theorem tcbReadRegisters_badgePostA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (hc : caller ∈ T) (hk : σ.kheap (specPtr caller) = some (.tcb x))
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ) :
    obj.Tcb.set_reg st caller s layout.reg.BADGE 0#u64 ⦃ s' =>
      let x' := Notif.setReg x badge_register 0
      let σ' := Notif.updK σ (specPtr caller) (.tcb x')
      s' = L.wr s (Endp.regA caller layout.reg.BADGE) 0#u64 ∧
      asUser (specPtr caller) (setRegister badge_register 0) σ = ({((), σ')}, False) ∧
      σ'.kheap (specPtr caller) = some (.tcb x') ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ⦄ := by
  obtain ⟨hRel, hWrite, hStep⟩ := Endp.write_reg_rel P s σ hE hc hk badge_register 0#u64
  have hSR := O.stable _ _ _ _ hS hWrite hStep (NoBlockE.tcbK hk _ rfl rfl)
  rw [regIdxA_badge] at hRel hSR hWrite
  rw [Endp.set_reg_eqA, WP.spec_ok]
  exact ⟨rfl, Notif.asUser_setRegister_eq badge_register 0 hk, by simp [Notif.updK], hRel, hSR, hWrite⟩

theorem tcbReadRegisters_tagPostA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (hc : caller ∈ T) (hk : σ.kheap (specPtr caller) = some (.tcb x))
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ) (count : U64) (hn : count.val < 128) :
    (do
      let tag ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 count
      msg.set_msg_info st s caller tag) ⦃ s' => ∃ σ',
      setMessageInfo (specPtr caller) ⟨count.bv, 0, 0, 0⟩ σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ∧
      (∃ x', σ'.kheap (specPtr caller) = some (.tcb x') ∧ x' = { x with tcbArch := x'.tcbArch }) ∧
      (∀ p, p ≠ specPtr caller → σ'.kheap p = σ.kheap p) ⦄ := by
  simp only [msginfo.MessageInfo.new, bind_ok]
  refine WP.spec_mono (set_msg_info_specA s caller 0#u64 count hn) ?_
  rintro s' ⟨v, rfl, hv⟩
  have hZero : (0#u64 : U64).bv &&& mask msgLabelBits = (0 : Word) := by rfl
  have hWord := hv.trans (congrArg (fun label : Word =>
    messageInfoToData ⟨count.bv, 0, 0, label⟩) hZero)
  obtain ⟨hRel, hWrite, hStep⟩ := Endp.write_reg_rel P s σ hE hc hk msg_info_register v
  have hSR := O.stable _ _ _ _ hS hWrite hStep (NoBlockE.tcbK hk _ rfl rfl)
  rw [regIdxA_msgInfo] at hRel hSR hWrite
  refine ⟨_, ?_, hRel, hSR, hWrite, ⟨Notif.setReg x msg_info_register v.bv, ?_, rfl⟩, fun p hp => ?_⟩
  · unfold setMessageInfo
    rw [← hWord]
    exact Notif.asUser_setRegister_eq msg_info_register v.bv hk
  · rw [Notif.updK_kheap, Function.update_self]
  · rw [Notif.updK_kheap, Function.update_of_ne hp]

theorem tcbReadRegisters_tagPostKA (O : SchedOpsEA st T E R Bf SR) (P : EPlaced T E R Bf)
    (hc : caller ∈ T) (hk : σ.kheap (specPtr caller) = some (.tcb x))
    (hE : EpStateRel T E R Bf (L.mem s) σ) (hS : SR s σ) (count : U64) (hn : count.val < 128)
    {X : Type} {Q : X → Prop} (K : S → Result X)
    (hK : ∀ s', (∃ σ',
      setMessageInfo (specPtr caller) ⟨count.bv, 0, 0, 0⟩ σ = ({((), σ')}, False) ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ∧
      (∃ x', σ'.kheap (specPtr caller) = some (.tcb x') ∧ x' = { x with tcbArch := x'.tcbArch }) ∧
      (∀ p, p ≠ specPtr caller → σ'.kheap p = σ.kheap p)) → K s' ⦃ Q ⦄) :
    (do
      let tag ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 count
      let sTag ← msg.set_msg_info st s caller tag
      K sTag) ⦃ Q ⦄ := by
  simp only [msginfo.MessageInfo.new, bind_ok]
  refine WP.spec_bind (set_msg_info_specA s caller 0#u64 count hn) ?_
  rintro s' ⟨v, rfl, hv⟩
  have hZero : (0#u64 : U64).bv &&& mask msgLabelBits = (0 : Word) := by rfl
  have hWord := hv.trans (congrArg (fun label : Word =>
    messageInfoToData ⟨count.bv, 0, 0, label⟩) hZero)
  obtain ⟨hRel, hWrite, hStep⟩ := Endp.write_reg_rel P s σ hE hc hk msg_info_register v
  have hSR := O.stable _ _ _ _ hS hWrite hStep (NoBlockE.tcbK hk _ rfl rfl)
  rw [regIdxA_msgInfo] at hRel hSR hWrite
  refine hK _ ⟨_, ?_, hRel, hSR, hWrite, ⟨Notif.setReg x msg_info_register v.bv, ?_, rfl⟩, fun p hp => ?_⟩
  · unfold setMessageInfo
    rw [← hWord]
    exact Notif.asUser_setRegister_eq msg_info_register v.bv hk
  · rw [Notif.updK_kheap, Function.update_self]
  · rw [Notif.updK_kheap, Function.update_of_ne hp]

end

/-- Compose the abstract kernel reply over the same badge and payload
successors returned by the concrete ReadRegisters reply. -/
theorem tcbReadRegisters_replySpecA {σ σBadge σData σTag : State Unit}
    {caller : ObjRef} {buf : Option ObjRef} {words : List Word} {len : LengthType}
    (hLookup : lookupIpcBuffer true caller σ = ({(buf, σ)}, False))
    (hBadge : asUser caller (setRegister badge_register 0) σ = ({((), σBadge)}, False))
    (hData : setMrs caller buf words σBadge = ({(len, σData)}, False))
    (hTag : setMessageInfo caller ⟨len, 0, 0, 0⟩ σData = ({((), σTag)}, False)) :
    replyFromKernel caller (0, words) σ = ({((), σTag)}, False) := by
  unfold replyFromKernel
  rw [Notif.nd_pure_bind']
  dsimp only
  rw [Notif.nd_bind_one hLookup, Notif.nd_bind_one hBadge, Notif.nd_bind_one hData, hTag]

end Fl4ProofsA64.P3
