/-
P3 (aarch64, Stage-3 `hcaps` drop, ruling (b), contract §13.4): **the send and receive joints without `hcaps`**.
`send_ipc_recvA` (`EpSendRecvA`) and `receive_from_senderA` (`EpRecvSendA`) take `hcase` (a faulted sender, or no
extra-cap insert); this module splits on it: the old theorems when it holds, `send_ipc_recvCapsA` /
`receive_from_senderCapsA` otherwise. New module; no existing statement changed.

* **`send_ipc_recvFullA`**, **`receive_from_senderFullA`**: one outcome by membership, `EpStateRel`, the scheduler
  relation, and the footprint `FpA` from the entry state or `XcJointFootA` (cap transfer).

Case hypotheses (no named premise): those of the old theorems with `hcase` replaced by `FaultOKA` for a faulted
sender, and those of `do_ipc_transfer_capsA` at the entry state (as `send_ipc_recvCapsA`).
-/
import Fl4ProofsA64.P3.IpcCapsRecvA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

section Fl4
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}
variable {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}
variable {Wr : State Unit → S → U64 → Prop}

/-- **`send_ipc` to a waiting receiver without `hcase`** (module docstring). -/
theorem send_ipc_recvFullA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (hF : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) Wr)
    {s : S} {a : A} {σ : State Unit} (hPl : PlaceA Z.th (L.ksb s))
    (hR : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : IpcSchedRelA st Z m κ s σ)
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s)) (hC : BufCover st Z.T Bf s σ)
    (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) (hth : Z.th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 3)
    {e d : U64} (he : e ∈ E) {q : List ObjRef} (hk : σ.kheap (specPtr e) = some (.endpoint (.recvEP (specPtr d :: q))))
    (hdh : Z.th d = some .tcb) {xd : Tcb} (hkd : σ.kheap (specPtr d) = some (.tcb xd))
    (hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (hrep : RepOKA σ (specPtr d)) (hon : L.mem s (affA d) = L.cpu s)
    (badge : U64) (g gr : Bool) (blk call cd : Bool)
    (hfault : ∀ f, xt.tcbFault = some f → FaultOKA (L := L) s t (ipcBufOfA true xd) xt f)
    (hbr : (call = false ∧ xt.tcbFault = none ∧ cd = false) ∨
      ((call = true ∨ xt.tcbFault ≠ none) ∧
        ((g = false ∧ gr = false) ∨ ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
        SndRunA σ (specPtr t) xt))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s s1 (EWrite Z.T E R Bf) → EpStep σ σ1 →
      InsBaseA (L := L) AR Z H OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA e (capA st s1 x) ↔ SUnwA (some (specPtr e)) c))
    (hE : ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    endpoint.send_ipc st ar s a blk call badge g gr cd t e ⦃ r => r.2 = a ∧
      ∃ σ', ((), σ') ∈ (sendIpc (Z := Unit) blk call badge.bv g gr cd (specPtr t) (specPtr e) σ).1 ∧
        EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
        (FpA st Z.T E R Bf Wr σ s r.1 ∨ XcJointFootA st AR Z OS m E R Bf Wr s a σ r.1) ⦄ := by
  have hO := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  by_cases hc : (xt.tcbFault = none ∧ (g = false ∨ ipcBufOfA false xt = none ∨
      unat (dataToMessageInfo (xt.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xt.tcbFault = some f ∧ FaultOKA (L := L) s t (ipcBufOfA true xd) xt f
  · refine WP.spec_mono (send_ipc_recvA hO hF PE hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb he hk hdh
      hkd hu hrep hon badge g gr blk call cd hc hbr) ?_
    rintro r ⟨ha, -, σ', hm, hR', hS', hfp⟩
    exact ⟨ha, σ', hm, hR', hS', Or.inl hfp⟩
  · have hft : xt.tcbFault = none := by
      cases e1 : xt.tcbFault with
      | none => rfl
      | some f => exact absurd (Or.inr ⟨f, e1, hfault f e1⟩) hc
    have hbr' : (call = false ∧ cd = false) ∨
        (call = true ∧ ((g = false ∧ gr = false) ∨ ∀ e' r dd, xd.tcbState ≠ .blockedOnReceive e' (some r) dd) ∧
          SndRunA σ (specPtr t) xt) := by
      rcases hbr with ⟨h1, -, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1.resolve_right (fun h => h hft), h2, h3⟩
    refine WP.spec_mono (send_ipc_recvCapsA (AR := AR) (H := H) (OS := OS) P PE hF hPl hR hSR hSt hV hC hNative
      hoff ht hth hkt hnb hft he hk hdh hkd hu hrep hon badge g gr blk call cd hbr' hsub hJ hep hE hRd) ?_
    rintro r ⟨ha, σ', hm, hR', hS', hX⟩
    exact ⟨ha, σ', hm, hR', hS', Or.inr hX⟩

/-- **`receive_from_sender` without `hcase`** (module docstring). -/
theorem receive_from_senderFullA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (hF : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) Wr)
    {s : S} {a : A} {σ : State Unit} (hPl : PlaceA Z.th (L.ksb s))
    (hR : EpStateRel Z.T E R Bf (L.mem s) σ) (hSR : IpcSchedRelA st Z m κ s σ)
    (hSt : StateRelA Z.th (L.mem s) σ) (hV : SlotsValidA Z.th (L.mem s)) (hC : BufCover st Z.T Bf s σ)
    (hNative : BufNativeA Z.T (L.mem s))
    (hoff : ∀ y, IsSlotA Z.th y → ¬ EWrite Z.T E R Bf y ∧ ¬ EWrite Z.T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ Z.T) (hth : Z.th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : Z.th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    (hu : ∀ rp, ipcBufOfA true xt = some rp → ∀ k, k < 128 → inUserFrame (bufAddr rp k) σ)
    (rv : U64) {rep : Option ObjRef} (hrv : optRef rv = rep)
    (hfault : ∀ f, xs.tcbFault = some f → FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f)
    (hbr : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (dd.senderIsCall = false ∧ xs.tcbFault = none ∧ L.mem s (affA sd) = L.cpu s) ∨
      ((dd.senderIsCall = true ∨ xs.tcbFault ≠ none) ∧
        ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ rep = none)))
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hJ : ∀ s1 σ1, EpStateRel Z.T E R Bf (L.mem s1) σ1 → IpcSchedRelA st Z m κ s1 σ1 →
      WritesIn st s s1 (EWrite Z.T E R Bf) → EpStep σ σ1 →
      InsBaseA (L := L) AR Z H OS s1 a σ1 m ∧ TreeA st OS Z.G.chains Z.G.par s1 ∧
        (∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s1 y = .Null) ∧
        ∀ bp ∈ Bf, ∀ k : U64, k.val < 128 →
          ¬ FootA (L := L) Z s1 (bufW bp.1 k) ∧ ¬ InOS OS (bufW bp.1 k))
    (hep : ∀ s1 (x : U64) (c : Cap), CapRelA (capAtA (L.mem s1) x) c →
      (UnwCA e (capA st s1 x) ↔ SUnwA (some (specPtr e)) c))
    (hE : ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ EFoot Z.T E R Bf x)
    (hRd : ∀ s1 σ1, L.ksb s1 = L.ksb s → IpcSchedRelA st Z m κ s1 σ1 →
      ∀ x, W7.CapW H.tcbs {b | InOS OS b} ∅ x → ¬ SReadA st Z m s1 σ1 x) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ r => r.2 = a ∧
      ∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) rep (specPtr sd :: q) σ).1 ∧
        EpStateRel Z.T E R Bf (L.mem r.1) σ' ∧ IpcSchedRelA st Z m κ r.1 σ' ∧
        (FpA st Z.T E R Bf Wr σ s r.1 ∨ XcJointFootA st AR Z OS m E R Bf Wr s a σ r.1) ⦄ := by
  have hO := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
  by_cases hc : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      (xs.tcbFault = none ∧ (dd.senderCanGrant = false ∨ ipcBufOfA false xs = none ∨
        unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0)) ∨
      ∃ f, xs.tcbFault = some f ∧ FaultOKA (L := L) s sd (ipcBufOfA true xt) xs f
  · refine WP.spec_mono (receive_from_senderA hO hF PE hPl s a σ hR hSR hSt hV hC hNative hoff ht hth hkt hnb he
      hk hsh hks hu rv hrv hc hbr) ?_
    rintro r ⟨ha, -, σ', hm, hR', hS', hfp⟩
    exact ⟨ha, σ', hm, hR', hS', Or.inl hfp⟩
  · have hfs : xs.tcbFault = none := by
      cases e1 : xs.tcbFault with
      | none => rfl
      | some f => exact absurd (fun _ _ _ => Or.inr ⟨f, e1, hfault f e1⟩) hc
    have hbr' : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
        (dd.senderIsCall = false ∧ L.mem s (affA sd) = L.cpu s) ∨
        (dd.senderIsCall = true ∧ ((dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false) ∨ rep = none)) :=
      fun e' dd h => (hbr e' dd h).imp (fun h' => ⟨h'.1, h'.2.2⟩)
        (fun h' => ⟨h'.1.resolve_right (fun h => h hfs), h'.2⟩)
    refine WP.spec_mono (receive_from_senderCapsA (AR := AR) (H := H) (OS := OS) P PE hF hPl hR hSR hSt hV hC
      hNative hoff ht hth hkt hnb he hk hsh hks hfs hu rv hrv hbr' hsub hJ hep hE hRd) ?_
    rintro r ⟨ha, σ', hm, hR', hS', hX⟩
    exact ⟨ha, σ', hm, hR', hS', Or.inr hX⟩

end Fl4

end

end Fl4ProofsA64.P3.Endp
