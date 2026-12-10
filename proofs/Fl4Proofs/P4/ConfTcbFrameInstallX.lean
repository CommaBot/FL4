/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3, `installTcbFrameCap`** (l4v `install_tcb_frame_cap_reads_respects`; the A64
`ConfInvTcbInstall`): delete the buffer slot, set the buffer pointer, insert the frame cap, reschedule when the target is current.
Premises: `RdCtxX` (**[W]**/**[P]**) with `X86HwP`; **[S]** readability and labels, and, when the target is current, the reschedule's
facts after the frame step (`XtcapSched`; the A64 file asks the stronger "no switch pending"). No [J].
-/
import Fl4Proofs.P4.ConfTcbInstallX
import Fl4Proofs.P4.ConfFinAuxX
import Fl4Proofs.P4.ConfSchedChkX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- What `reschedule_required` needs of its start state. -/
def XtcapSched (aag : PASX L) (σ : State DetExt) : Prop :=
  SwOkX aag σ ∧ ∀ p x sc, σ.schedulerAction = .switchThread p → σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc

/-- The frame insertion of `installTcbFrameCap`. -/
def xtcap_frame (target : ObjRef) (slot : CslotPtr) : Option (Cap × CslotPtr) → SMonad DetExt Unit
  | none => return ()
  | some (newCap, srcSlot) =>
      checkCapAt newCap srcSlot (checkCapAt (.threadCap target) slot (capInsert newCap srcSlot (target, tcbCnodeIndex 2)))

theorem xtcap_frame_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hs : CdtLab aag s) (ht : CdtLab aag t) {target : ObjRef} {slot : CslotPtr} {frame : Option (Cap × CslotPtr)}
    (hsrc : ∀ nc sr, frame = some (nc, sr) → aag.canRead sr.1 ∧ aag.objAbs sr.1 = aag.objAbs target)
    (hslot : aag.canRead slot.1) (htgt : aag.canRead target) {x y : Unit × State DetExt}
    (hx : x ∈ (xtcap_frame target slot frame s).1) (hy : y ∈ (xtcap_frame target slot frame t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases frame with
  | none =>
    rw [pure_mem hx, pure_mem hy]; exact ⟨hI, hA⟩
  | some p =>
    obtain ⟨nc, sr⟩ := p
    obtain ⟨h1, h2⟩ := hsrc nc sr rfl
    exact xtcap_insert_rr hI hA hs ht h1 hslot htgt h2 hx hy

/-- What installing the buffer needs: the deletion's premises, the frame's source, and the reschedule's facts after the frame step. -/
def XtcapFPre (aag : PASX L) (l : L) (K : State DetExt → Prop) (s t : State DetExt) (target : ObjRef) (slot : CslotPtr)
    (buffer : Option (VSpaceRef × Option (Cap × CslotPtr))) : Prop :=
  ∀ ptr frame, buffer = some (ptr, frame) → RdRX aag l K (.cTEDeleteCall (target, tcbCnodeIndex 2) true) s t ∧
    (∀ nc sr, frame = some (nc, sr) → aag.canRead sr.1 ∧ aag.objAbs sr.1 = aag.objAbs target) ∧
    ∀ s1 s2 s3, (Except.ok (), s1) ∈ ((capDelete (target, tcbCnodeIndex 2)).run s).1 →
      ((), s2) ∈ ((threadSet (fun x => { x with tcbIpcBuffer := ptr }) target : SMonad DetExt Unit) s1).1 →
      ((), s3) ∈ (xtcap_frame target slot frame s2).1 → target = s3.curThread → XtcapSched aag s3

/-- **`install_tcb_frame_cap_reads_respects`**. -/
theorem installTcbFrameCap_rr [X86HwP] {aag : PASX L} {l : L} {K : State DetExt → Prop} (ctx : RdCtxX aag K) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {target : ObjRef} {slot : CslotPtr}
    {buffer : Option (VSpaceRef × Option (Cap × CslotPtr))} (h : XtcapFPre aag l K s t target slot buffer)
    (hslot : aag.canRead slot.1) (htgt : aag.canRead target) {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((installTcbFrameCap target slot buffer : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((installTcbFrameCap target slot buffer : PMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases buffer with
  | none =>
    rw [returnOkE_mem hx, returnOkE_mem hy]; exact ⟨rfl, hI, hA⟩
  | some p =>
    obtain ⟨ptr, frame⟩ := p
    obtain ⟨R, hsrc, hsch⟩ := h ptr frame rfl
    unfold installTcbFrameCap at hx hy
    dsimp only at hx hy
    rcases bindE_mem hx with ⟨u, s1, h1, hx1⟩ | ⟨e, s1, h1, rfl⟩
    swap
    · rcases bindE_mem hy with ⟨u', t1, g1, -⟩ | ⟨e', t1, g1, rfl⟩
      · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
      · exact capDelete_rr ctx R h1 g1
    rcases bindE_mem hy with ⟨u', t1, g1, hy1⟩ | ⟨e', t1, g1, rfl⟩
    swap
    · exact absurd (capDelete_rr ctx R h1 g1).1 (by simp)
    obtain ⟨-, hI1, hA1⟩ := capDelete_rr ctx R h1 g1
    have ps := capDelete_good ctx R.ps R.ks R.pre h1
    have pt := capDelete_good ctx R.pt R.kt R.pre g1
    rcases bindE_mem hx1 with ⟨u2, s2, h2, hx2⟩ | ⟨e, s2, h2, -⟩
    swap
    · exact (liftE_err h2).elim
    rcases bindE_mem hy1 with ⟨u2', t2, g2, hy2⟩ | ⟨e, t2, g2, -⟩
    swap
    · exact (liftE_err g2).elim
    have a2 := liftE_okD h2
    have b2 := liftE_okD g2
    have W := xfx_tcb_rr hI1 hA1 a2 b2
    have lab : ∀ {σ σ' : State DetExt} {w : Unit}, PasRefined aag σ →
        (w, σ') ∈ ((threadSet (fun x => { x with tcbIpcBuffer := ptr }) target : SMonad DetExt Unit) σ).1 → CdtLab aag σ' := by
      intro σ σ' w hp hm q r hq
      obtain ⟨_, _, e⟩ := threadSet_memF hm
      rw [(Prod.mk.inj e).2] at hq
      exact CdtLab.ofPas hp ctx.wf q r hq
    rcases bindE_mem hx2 with ⟨u3, s3, h3, hx3⟩ | ⟨e, s3, h3, -⟩
    swap
    · exact (liftE_err h3).elim
    rcases bindE_mem hy2 with ⟨u3', t3, g3, hy3⟩ | ⟨e, t3, g3, -⟩
    swap
    · exact (liftE_err g3).elim
    have a3 : (u3, s3) ∈ (xtcap_frame target slot frame s2).1 := by cases frame <;> exact liftE_okD h3
    have b3 : (u3', t3) ∈ (xtcap_frame target slot frame t2).1 := by cases frame <;> exact liftE_okD g3
    have F := xtcap_frame_rr W.1 W.2 (lab ps.1 a2) (lab pt.1 b2) hsrc hslot htgt a3 b3
    rcases bindE_mem hx3 with ⟨c4, s4, h4, hx4⟩ | ⟨e, s4, h4, -⟩
    swap
    · exact (liftE_err h4).elim
    rcases bindE_mem hy3 with ⟨c4', t4, g4, hy4⟩ | ⟨e, t4, g4, -⟩
    swap
    · exact (liftE_err g4).elim
    obtain ⟨hc4, hs4⟩ := Prod.mk.inj (show (c4, s4) = (s3.curThread, s3) from liftE_okD h4)
    obtain ⟨hc4', ht4⟩ := Prod.mk.inj (show (c4', t4) = (t3.curThread, t3) from liftE_okD g4)
    rw [hc4, hs4] at hx4
    rw [hc4', ← F.1.curThread, ht4] at hy4
    obtain ⟨a, sa, ha, rfl⟩ := liftE_mem hx4
    obtain ⟨b, tb, hb, rfl⟩ := liftE_mem hy4
    refine ⟨show (Except.ok a : Except Unit Unit) = Except.ok b from congrArg _ (Subsingleton.elim a b), ?_⟩
    change ReadsEquivX aag sa tb ∧ AffectsEquivX aag l sa tb
    rcases when_memS ha with ⟨c, ma⟩ | ⟨c, e⟩ <;> rcases when_memS hb with ⟨c', mb⟩ | ⟨c', e'⟩
    · have Q := hsch s1 s2 s3 (by cases u; exact h1) (by cases u2; exact a2) (by cases u3; exact a3) c
      have r := rescheduleRequired_rrX aag l F.1 F.2 Q.1 Q.2 ma mb
      exact ⟨r.1, r.2.1⟩
    · exact absurd c c'
    · exact absurd c' c
    · rw [(Prod.mk.inj e).2, (Prod.mk.inj e').2]; exact F

end

end Fl4Proofs.P4
