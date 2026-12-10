/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I6 (2/2): `transferCaps` respects the equivalence** (l4v
`transfer_caps_reads_respects`; port of the A64 `ConfExtraLoopB`, `ConfTransferCaps`).

`transferCapsLoop_rr`: induction on the caps with the unwrap branch (a badge word stored in the receive buffer), the copy branch
(`deriveCap` + `capInsert` into the one receive slot) and the stop branch. `transferCaps_rr`: with `getReceiveSlots_sim` (X1) for a
receiver of the subject's label, an aligned, non-wrapping, readable buffer, at most three caps of the subject's own slots, two related
`PasRefined` runs (with `PolicyWfNI`, giving `CdtLab`) end in related states with the same message info.
No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcCapsX1
import Fl4Proofs.P4.ConfCsInsX
import Fl4Proofs.P4.ConfCsInvX
import Fl4Proofs.P4.ConfCsLabX
import Fl4Proofs.P4.AcCsIns

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xcp_liftE_seq {σ ε β : Type} (a : NonDet σ Unit) (b : NonDet σ β) :
    ((NonDetE.liftE a : NonDetE σ ε Unit) >>= fun _ => (NonDetE.liftE b : NonDetE σ ε β)) = NonDetE.liftE (a >>= fun _ => b) :=
  have h1 : ∀ {γ : Type} (m : NonDet σ γ), ExceptT.run (NonDetE.liftE m : NonDetE σ ε γ) = (m >>= fun x => pure (Except.ok x)) := fun _ => rfl
  ExceptT.ext (by
    rw [ExceptT.run_bind, h1, h1]
    funext s
    simp only [ExceptT.bindCont, nd_bind_apply', nd_pure_apply']
    apply Prod.ext
    · ext r
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      aesop
    · simp only [eq_iff_iff]
      aesop)

theorem xcp_pure_bind {σ ε α β : Type} (a : α) (f : α → NonDetE σ ε β) :
    ((pure a : NonDetE σ ε α) >>= f) = f a :=
  ExceptT.ext (funext fun s => by
    simp only [ExceptT.run_bind, ExceptT.run_pure]
    exact nd_pure_bind' _ _ s)

theorem xcp_rr_liftE {ε α : Type} (aag : PASX L) (l : L) {P : State DetExt → Prop} {m : NonDet (State DetExt) α}
    (h : ReadsRespectsX aag l P m) :
    ReadsRespectsX aag l P (ExceptT.run (NonDetE.liftE m : NonDetE (State DetExt) ε α)) :=
  EquivValid.liftM (h := Except.ok) h

theorem xcp_rr_seq {α β : Type} (aag : PASX L) (l : L) {P Q : State DetExt → Prop} {m : NonDet (State DetExt) α}
    {n : NonDet (State DetExt) β} (hm : ReadsRespectsX aag l P m) (hv : NonDet.Valid P m fun _ s => Q s)
    (hn : ReadsRespectsX aag l Q n) : ReadsRespectsX aag l P (m >>= fun _ => n) :=
  EquivValid.mono (EquivValid.bind (Pg := fun _ s => Q s) (fun _ => hn) hm hv) (fun s hs => ⟨hs, hs⟩)

theorem PasRefined.of_setUm {aag : PASX L} {σ : State DetExt} (hp : PasRefined aag σ) (um : Word → Word8) :
    PasRefined aag (setUm σ um) :=
  PasRefined.of_sameHeap hp rfl rfl rfl (fun s s' h => CdtEdgeOk.old hp h rfl rfl)

theorem xcp_setExtraBadge_mem {σ : State DetExt} {rb : ObjRef} {v : Word} {n : Nat} {x : Unit × State DetExt}
    (hal : (bufAddr rb (bufferCptrIndex + n)).toNat % 8 = 0) (hfr : inUserFrame (bufAddr rb (bufferCptrIndex + n)) σ)
    (h : x ∈ ((setExtraBadge rb v n : SMonad DetExt Unit) σ).1) :
    x = ((), setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr rb (bufferCptrIndex + n)) v)) := by
  unfold setExtraBadge at h
  rw [storeWordOffs_eq σ rb _ v hal hfr] at h
  exact Set.mem_singleton_iff.mp h

theorem xcp_setExtraBadge_rr (aag : PASX L) (l : L) (rb : ObjRef) (v : Word) (n : Nat)
    (hal : (bufAddr rb (bufferCptrIndex + n)).toNat % 8 = 0) :
    ReadsRespectsX aag l (fun s => inUserFrame (bufAddr rb (bufferCptrIndex + n)) s) (setExtraBadge rb v n : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  rw [xcp_setExtraBadge_mem hal hs hx, xcp_setExtraBadge_mem hal ht hy]
  refine ⟨rfl, xix_reads_setUm hI _ _ (fun z hz => xib_storeMem_agree (fun y hy => xix_mem_eq hI hy) _ _ z hz), ?_⟩
  exact xix_affects_setUm hA _ _ (fun hc z hz => xib_storeMem_agree (R := fun y => aag.canRead y ∨ SubjectReads aag.policy l (aag.objAbs y))
    (fun y hy => by
      rcases hy with hy | hy
      · exact xix_mem_eq hI hy
      · exact (hA hc).machine.1 y hy) _ _ z (Or.inr hz))

theorem xcp_deriveCap_keep {σ : State DetExt} {slot : CslotPtr} {cap : Cap} {z : Except SyscallError Cap × State DetExt}
    (hz : z ∈ ((deriveCap slot cap : SEMonad DetExt Cap) σ).1) : z.2 = σ := by
  obtain ⟨r, hr⟩ := deriveCap_det slot cap
  rw [hr σ z hz]

theorem xcp_deriveCap_rr (aag : PASX L) (l : L) {slot : CslotPtr} (hsl : aag.canRead slot.1) (cap : Cap) :
    ReadsRespectsX aag l (fun s => CdtLab aag s) (ExceptT.run (deriveCap slot cap : SEMonad DetExt Cap)) := by
  intro s t hI hA hs ht x hx y hy
  obtain ⟨h1, h2, h3⟩ := deriveCap_rr hI hs ht hsl cap hx hy
  rw [h2, h3]
  exact ⟨h1, hI, hA⟩

theorem xcp_capInsert_rrR (aag : PASX L) (l : L) (newCap : Cap) {src dest : CslotPtr} (hsrc : aag.canRead src.1)
    (hdest : aag.canRead dest.1) (hlab : aag.objAbs src.1 = aag.objAbs dest.1) :
    ReadsRespectsX aag l (fun s => CdtLab aag s) (capInsert newCap src dest : SMonad DetExt Unit) :=
  fun s t hI hA hs ht x hx y hy =>
    capInsert_rr hI hA newCap hsrc hdest hlab (hs.parent src) (hs.parent dest) (ht.parent src) (ht.parent dest) hx hy

theorem xcp_setCap_inUserFrame {σ : State DetExt} {c : Cap} {p : ObjRef} {cref : CnodeIndex} {x : Unit × State DetExt}
    (h : x ∈ ((setCap c (p, cref) : SMonad DetExt Unit) σ).1) {a : Word} (ha : inUserFrame a σ) : inUserFrame a x.2 := by
  obtain ⟨ko, ko', hk, hup, ex⟩ := setCap_mem h
  rw [ex]
  refine inUserFrame_updK hk (fun sz hd => ?_) a ha
  subst hd
  cases ko' <;> simp only [CapSlotUpd] at hup

theorem xcp_setUntypedCapAsFull_inUserFrame {σ : State DetExt} {srcCap newCap : Cap} {src : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((setUntypedCapAsFull srcCap newCap src : SMonad DetExt Unit) σ).1) {a : Word} (ha : inUserFrame a σ) :
    inUserFrame a x.2 := by
  unfold setUntypedCapAsFull at h
  by_cases hc : isUntypedCap srcCap ∧ isUntypedCap newCap ∧ objRefOf srcCap = objRefOf newCap ∧ capBitsUntyped srcCap = capBitsUntyped newCap
  · rw [if_pos hc] at h
    exact xcp_setCap_inUserFrame h ha
  · rw [if_neg hc] at h
    rw [(Prod.mk.inj (Set.mem_singleton_iff.mp h)).2]; exact ha

theorem xcp_capInsert_inUserFrame {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capInsert newCap src dest : SMonad DetExt Unit) σ).1) {a : Word} (ha : inUserFrame a σ) :
    inUserFrame a x.2 := by
  obtain ⟨c, s5, s6, -, h5, h6, ex⟩ := capInsert_run h
  have h6' := xcp_setCap_inUserFrame h6 (xcp_setUntypedCapAsFull_inUserFrame h5 ha)
  rw [ex]
  exact h6'

/-- The loop invariant. -/
def XcpLoopP (aag : PASX L) (rb : ObjRef) (n : Nat) (caps : List (Cap × CslotPtr)) (slots : List CslotPtr) (s : State DetExt) : Prop :=
  (slots ≠ [] → CdtLab aag s) ∧
    ∀ i, i < caps.length → inUserFrame (bufAddr rb (bufferCptrIndex + n + i)) s

theorem xcp_transferCapsLoop_rr (aag : PASX L) (l : L) (ep : Option ObjRef) (rb : ObjRef)
    (hbal : ∀ k, bufferCptrIndex ≤ k → k < bufferCptrIndex + 3 → (bufAddr rb k).toNat % 8 = 0) :
    ∀ (caps : List (Cap × CslotPtr)) (n : Nat) (slots : List CslotPtr) (mi : MessageInfo), n + caps.length ≤ 3 →
      (slots = [] ∨ ∃ d, slots = [d] ∧ aag.objAbs d.1 = aag.subject) → (∀ e ∈ caps, aag.objAbs e.2.1 = aag.subject) →
      ReadsRespectsX aag l (XcpLoopP aag rb n caps slots) (transferCapsLoop (Z := DetExt) ep rb n caps slots mi) := by
  intro caps
  induction caps with
  | nil =>
    intro n slots mi hn hs hc
    unfold transferCapsLoop
    exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
  | cons hd more ih =>
    intro n slots mi hn hs hc
    obtain ⟨cap, slot⟩ := hd
    have hn' : n + 1 + more.length ≤ 3 := by simp only [List.length_cons] at hn; omega
    have hcm : ∀ e ∈ more, aag.objAbs e.2.1 = aag.subject := fun e he => hc e (List.mem_cons_of_mem _ he)
    have hslot : aag.objAbs slot.1 = aag.subject := hc (cap, slot) (by simp)
    simp only [transferCapsLoop, constOnFailure, NonDetE.returnOk]
    rw [xcp_pure_bind]
    refine EquivValid.mono (ReadsRespectsX.catch aag l (P := XcpLoopP aag rb n ((cap, slot) :: more) slots) _ ?_) (fun s hs => ⟨hs, trivial⟩)
    by_cases hcond : isEpCap cap ∧ ep = some (objRefOf cap)
    · -- unwrap
      rw [if_pos hcond, xcp_liftE_seq]
      refine xcp_rr_liftE aag l (xcp_rr_seq aag l (Q := XcpLoopP aag rb (n + 1) more slots) ?_ ?_ ?_)
      · refine EquivValid.mono (xcp_setExtraBadge_rr aag l rb (capEpBadge cap) n (hbal _ (by omega) (by simp only [bufferCptrIndex]; omega)))
          (fun s hs => by simpa using hs.2 0 (by simp))
      · intro s hs z hz
        have hal := hbal (bufferCptrIndex + n) (by omega) (by simp only [bufferCptrIndex]; omega)
        have hfr : inUserFrame (bufAddr rb (bufferCptrIndex + n)) s := by simpa using hs.2 0 (by simp)
        rw [xcp_setExtraBadge_mem hal hfr hz]
        refine ⟨fun hne => (hs.1 hne), fun i hi => ?_⟩
        have := hs.2 (i + 1) (by simpa using hi)
        have e : bufferCptrIndex + n + (i + 1) = bufferCptrIndex + (n + 1) + i := by omega
        rw [e] at this
        exact this
      · exact ih (n + 1) slots _ hn' hs hcm
    · by_cases hsl : slots ≠ []
      · rw [if_neg hcond, if_pos hsl]
        obtain ⟨d, hd, hdo⟩ : ∃ d, slots = [d] ∧ aag.objAbs d.1 = aag.subject := hs.resolve_left hsl
        subst hd
        have hdr : aag.canRead d.1 := xix_canRead_of_owned hdo
        have hsr : aag.canRead slot.1 := xix_canRead_of_owned hslot
        refine EquivValid.mono (ReadsRespectsX.bindE aag l (P := XcpLoopP aag rb n ((cap, slot) :: more) [d])
          (Q := XcpLoopP aag rb n ((cap, slot) :: more) [d]) (Pg := fun _ s => XcpLoopP aag rb n ((cap, slot) :: more) [d] s) ?_ ?_ ?_)
          (fun s hs => ⟨hs, hs⟩)
        · exact EquivValid.mono (xcp_deriveCap_rr aag l hsr cap) (fun s hs => hs.1 (by simp))
        · intro s hs z hz a hza
          rw [xcp_deriveCap_keep hz]; exact hs
        · intro cap'
          refine EquivValid.mono (ReadsRespectsX.bindE aag l (P := XcpLoopP aag rb n ((cap, slot) :: more) [d])
            (Q := XcpLoopP aag rb n ((cap, slot) :: more) [d]) (Pg := fun _ s => XcpLoopP aag rb n ((cap, slot) :: more) [d] s) ?_ ?_ ?_)
            (fun s hs => ⟨hs, hs⟩)
          · unfold NonDetE.whenE
            by_cases h : cap' = .nullCap
            · rw [if_pos h]; exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
            · rw [if_neg h]; exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)
          · intro s hs z hz a hza
            unfold NonDetE.whenE at hz
            by_cases h : cap' = .nullCap
            · rw [if_pos h] at hz; rw [(Prod.mk.inj (Set.mem_singleton_iff.mp hz)).2]; exact hs
            · rw [if_neg h] at hz; rw [(Prod.mk.inj (Set.mem_singleton_iff.mp hz)).2]; exact hs
          · intro u
            rw [xcp_liftE_seq]
            refine xcp_rr_liftE aag l (xcp_rr_seq aag l (Q := XcpLoopP aag rb (n + 1) more [d].tail) ?_ ?_ ?_)
            · exact EquivValid.mono (xcp_capInsert_rrR aag l cap' hsr hdr (hslot.trans hdo.symm)) (fun s hs => hs.1 (by simp))
            · intro s hs z hz
              refine ⟨fun h => absurd rfl h, fun i hi => ?_⟩
              have := hs.2 (i + 1) (by simpa using hi)
              have e : bufferCptrIndex + n + (i + 1) = bufferCptrIndex + (n + 1) + i := by omega
              rw [e] at this
              exact xcp_capInsert_inUserFrame hz this
            · exact ih (n + 1) [d].tail _ hn' (Or.inl rfl) hcm
      · rw [if_neg hcond, if_neg hsl]
        exact EquivValid.mono (EquivValid.pure _) (fun _ _ => trivial)

end

end Fl4Proofs.P4
