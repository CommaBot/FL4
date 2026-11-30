/-
# P2 (AArch64 integration, P2-A64X gen 20): **the VM ReplyRecv local path at the joint cut** (`rr_cutOKG`, `rr_cutOKP`)

The Architect's ruling of 05:59Z, step 2, the VM ReplyRecv slot: `CutOKG Ex` (`P2/E2EPCutVA.lean`) for
`rr_localPathG2`, with no new walk.

* the accepted run, **`rr_acc_cutE`**: `rr_acc_cut` at `KU K Ex` (the `Ex` words made user words, as the VM-fault
  path's `vm_acc_cutE`): `VmBase.kU` / `VmRPre.kU` (an `Ex` word is region `.none` and outside the kernel-state block,
  `exOKA_hu`), the ASID words readable at `KU K Ex` (`TabRd` with `TabNoEA`), and `rrRS_kE` (that layout's cut read
  set is `rsE (VEx K Vc vcpuOf Ex) VmRS`);
* the decline: `rr_dec_cutR` (`P2/CutRrA.lean`, stated once over a read cut) at `NvP Ex` (`exOKA_rdCut`);
* **`rr_cutOKG`** (`CutOKG Ex` at `VQT`; `TabNoEA` kept by user writes, `tabNoEA_wrU`, the ASID words being no user
  words by the path's `TabRd`); **`rr_cutOKP`** (its PTE instance: `RegionOKP`, `KsNoEA`).

Premises: `rr_localPathG2`'s, `RrPremVA` (`VcNone` [J], `hTT` [J], `VcUF` [J]), `ExOKA Ex` [J] (PTE instance:
`RegionOKP` [J], `KsNoEA` [J]) and, at the entry, `TabNoEA` [J] (in `VQT`; the epoch contract's, step 3). No [W].
New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.CutSlP
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx CutOKG)

noncomputable section
open Classical

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {A : Type} {ar : machine.Arch A} {s : S}

/-- **`VmBase` at `KU K U'`**: the added words are region-`.none` words outside the kernel-state block. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VmBase.kU (P : VmBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {U' : U64 → Prop}
    (hu : ∀ b, U' b → region K b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488)) :
    VmBase st (KU K U') T Cs Ω H Sg Rp Scs Nt Z Ac s :=
  { P with lay := { P.lay with user := fun b hb => (ku_user.1 hb).elim (P.lay.user b) (hu b) } }

/-- **`VmRPre` at `KU K U'`** (`VmBase.kU`). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VmRPre.kU {rptr ep : U64}
    (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep) {U' : U64 → Prop}
    (hu : ∀ b, U' b → region K b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488)) :
    VmRPre st ar (KU K U') T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep :=
  { Q with base := Q.base.kU hu }

/-- `KU K Ex`'s cut read set is `K`'s cut by `VEx`. -/
theorem rrRS_kE : (fun q => VmRS (st := st) (KU K Ex) Locks s q ∧ NvA (KU K Ex) Vc vcpuOf q) =
    E2EVA.rsE (VEx K Vc vcpuOf Ex) (VmRS (st := st) K Locks) s := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, fun h => h2 (ku_user.2 (Or.inl h)), h3⟩, fun h => h.elim h4 (fun h => h2 (ku_user.2 (Or.inr h)))⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, ku_nu h2 (fun h => h4 (Or.inr h)), h3⟩, fun h => h4 (Or.inl h)⟩

/-- **The accepted VM ReplyRecv local path at the joint cut** (`rr_acc_cut` at `KU K Ex`). -/
theorem rr_acc_cutE (hA : P0.ArchTotal ar) (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T)
    (hX : ExOKA Ex K) {s' : S} {a a' : A} {rptr ep : U64}
    (Q : VmRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks s rptr ep)
    (hTab : TabRd (L := L) (VmRS (st := st) K Locks s) s) (hT : TabNoEA Ex (L.ksb s) (L.mem s))
    (hE : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s))
    (h : syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok (true, s', a')) :
    syscall.handle_reply_recv_vm_local (PathObl.guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (VmRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (VmWS (st := st) K Locks s))) ar s a (rptr, ep) = ok (true, s', a') := by
  have k := rr_acc_cut (K := KU K Ex) (Vc := Vc) (vcpuOf := vcpuOf) hA hVn hTT
    (Q.kU (exOKA_hu hX Q.base.lay.ksf))
    (fun hi hhi => ⟨⟨(hTab hi hhi).1.1, ku_nu (hTab hi hhi).1.2.1 (hT hi hhi).1, (hTab hi hhi).1.2.2⟩,
      fun lo hlo hne => ⟨((hTab hi hhi).2 lo hlo hne).1,
        ku_nu ((hTab hi hhi).2 lo hlo hne).2.1 ((hT hi hhi).2 lo hlo hne), ((hTab hi hhi).2 lo hlo hne).2.2⟩⟩)
    ⟨hE.vof, hE.ctub⟩ hO h
  rw [rrRS_kE] at k
  exact k

end acc

/-! ## The path at the joint cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **`CutOKG Ex` for the VM ReplyRecv local path at `VQT`** (module docstring). Premises: `rr_localPathG2`'s,
`RrPremVA` [J], `ExOKA Ex` [J]; `TabNoEA` [J] at the entry (in `VQT`). No [W]. -/
theorem rr_cutOKG (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (Pm : RrPremVA (st := st) K Vc vcpuOf T (VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep))
    (hXe : ExOKA Ex K) :
    CutOKG Ex K Vc vcpuOf (rr_localPathG2 ar hA hK hU hm hmA huf)
      (VQT K Vc vcpuOf Ex (rr_localPathG2 ar hA hK hU hm hmA huf)) where
  ds := fun s x hp hq hx => (rr_avoidW7 ar hA hK hU hm hmA huf Pm.vn Pm.tt).ds s x hp hq.1.1 hx
  acc := fun s a r hE hQ h hr => by
    obtain ⟨b, s', a'⟩ := r
    change b = true at hr
    subst hr
    change syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok (true, s', a') at h
    change syscall.handle_reply_recv_vm_local (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (VmRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (VmWS (st := st) K Locks s))) ar s a (rptr, ep) = ok (true, s', a')
    have E : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s := hE
    exact rr_acc_cutE hA Pm.vn Pm.tt hXe E.1 E.2.2.2 hQ.2 hQ.1.1 hQ.1.2 h
  dec := by
    intro s a r hE hQ h hr s' r' hAlt h'
    have E : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s := hE
    change syscall.handle_reply_recv_vm_local st ar s a (rptr, ep) = ok r at h
    change syscall.handle_reply_recv_vm_local st ar s' a (rptr, ep) = ok r' at h'
    change syscall.handle_reply_recv_vm_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a
      (rptr, ep) = ok r'
    rw [nvP_eq]
    have hAlt' : Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
    have G : Ag st (VmRS (st := st) K Locks s) s s' := ⟨hAlt'.ksb, hAlt'.cpu, hAlt'.read⟩
    have hr' : r.1 ≠ true := hr
    have hn : r'.1 ≠ true := by
      obtain ⟨b, z, c⟩ := r'
      intro hb
      change b = true at hb
      subst hb
      exact rr_alt_not_acc hA E G h hr' h'
    exact rr_dec_cutR (exOKA_rdCut hXe) hA Pm.vn E hQ.1.1 hQ.1.2 G h' hn
  prog := IsProg.on (rr_isProg S rptr ep) _ _ _
  vqU := fun s b v hp hq hb ha => by
    have E : VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s := hp
    have kb := E.1.base.kb
    exact ⟨Pm.vqU s b v hp hq.1.1 hq.1.2 hb ha,
      tabNoEA_wrU kb.symm (fun hi hhi => by
        have t := (E.2.2.2 hi hhi).1
        rw [← kb] at t
        exact ⟨t.1, t.2.1⟩) hq.2 hb ha⟩

/-- **`rr_cutOKG` at the PTE words** of a rule-9 layout (`exOKA_pte`). Premises: `rr_cutOKG`'s, `RegionOKP` [J],
`KsNoEA` [J]. -/
theorem rr_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp) (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout)
    (hA : P0.ArchTotal ar) (hK : RegionOK Kp.toKLayout) (hU : E2E.UserOK Kp.toKLayout) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar Kp.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, Kp.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar Kp.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ Kp.user →
      Aligned b →
      VmRRPre st ar Kp.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) Kp.toKLayout Locks (L.wr s b v) = VmRS (st := st) Kp.toKLayout Locks s ∧
        VmWS (st := st) Kp.toKLayout Locks (L.wr s b v) = VmWS (st := st) Kp.toKLayout Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (Pm : RrPremVA (st := st) Kp.toKLayout Kp.vcpus Kp.vcpuOf T
      (VmRRPre st ar Kp.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep)) :
    CutOKG (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf (rr_localPathG2 ar hA hK hU hm hmA huf)
      (VQT Kp.toKLayout Kp.vcpus Kp.vcpuOf (· ∈ Kp.ptes) (rr_localPathG2 ar hA hK hU hm hmA huf)) :=
  rr_cutOKG ar hA hK hU hm hmA huf Pm (exOKA_pte hKp hks)

end path

end
end Fl4ProofsA64.P2.AvoidWA
