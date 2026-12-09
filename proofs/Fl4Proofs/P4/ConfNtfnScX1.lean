/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: a notification donates its scheduling context** (l4v
`maybe_donate_sc_reads_respects`): `maybeDonateSc` two-run for a readable thread and notification, and the tail a woken
waiter runs (`xnsc_wakeTail_rr`: donate, switch if schedulable, refill check).

[S]: the notification's context is readable; a context donated to a thread has no holder yet (that is the only case in which
the spec donates), and on the donated state `RelSorted` / `SchedRead`; `XnscAfter` on the outcomes of the donation.
No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfInvScCtlX2
import Fl4Proofs.P4.ConfIpcEvalScX2
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfRefillUnblockX
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfIpcRecvCoreX
import Fl4Proofs.P4.ConfIpcSendDonateX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The state after the donation of `sc` (no holder) to `d`. -/
def xnscGive (σ : State DetExt) (sc d : ObjRef) (c : SchedContext) (n : Nat) (x : Tcb) : State DetExt :=
  updK (updK σ sc (.schedContext (scTcbUpdate (fun _ => some d) c) n)) d (.tcb (tcbSchedContextUpdate (fun _ => some sc) x))

/-- [S] What `maybeDonateSc d ntfnPtr` needs of its start state. -/
structure XnscDon (aag : PASX L) (l : L) (d ntfnPtr : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap d = some (.tcb x)
  ntfn : ∃ nt, σ.kheap ntfnPtr = some (.notification nt)
  give : ∀ x nt sc, σ.kheap d = some (.tcb x) → σ.kheap ntfnPtr = some (.notification nt) → x.tcbSchedContext = none →
    nt.ntfnSc = some sc → aag.canRead sc ∧ ∃ c n, σ.kheap sc = some (.schedContext c n) ∧
      (c.scTcb = none → (RelSorted (xnscGive σ sc d c n x) ∧ SchedRead aag l (xnscGive σ sc d c n x)))

theorem xnsc_donate_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {d ntfnPtr : ObjRef} (hd : aag.canRead d) (hn : aag.canRead ntfnPtr) (hs : XnscDon aag l d ntfnPtr s)
    (ht : XnscDon aag l d ntfnPtr t) {x y : Unit × State DetExt}
    (hx : x ∈ ((maybeDonateSc d ntfnPtr : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((maybeDonateSc d ntfnPtr : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨xd, kd⟩ := hs.thread
  obtain ⟨xd', kd'⟩ := ht.thread
  obtain rfl : xd = xd' := xix_tcb_eq hI hA (Or.inl hd) kd kd'
  obtain ⟨nt, kn⟩ := hs.ntfn
  have kn' : t.kheap ntfnPtr = some (.notification nt) := by
    rw [← kheap_obsX hI hA (Or.inl hn)]
    exact kn
  unfold maybeDonateSc at hx hy
  rw [nd_bind_one (xsc_getTcbObjRef kd _)] at hx
  rw [nd_bind_one (xsc_getTcbObjRef kd' _)] at hy
  have skip : x = ((), s) → y = ((), t) → ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := fun e e' => by
    rw [e, e']
    exact ⟨hI, hA⟩
  rcases when_memS hx with ⟨h0, hx1⟩ | ⟨h0, ex⟩
  swap
  · rcases when_memS hy with ⟨h0', -⟩ | ⟨-, ey⟩
    · exact absurd h0' h0
    exact skip ex ey
  rcases when_memS hy with ⟨-, hy1⟩ | ⟨h0', -⟩
  swap
  · exact absurd h0 h0'
  have g : ∀ σ : State DetExt, σ.kheap ntfnPtr = some (.notification nt) →
      getNtfnObjRef (Z := DetExt) Notification.ntfnSc ntfnPtr σ = ({(nt.ntfnSc, σ)}, False) := fun σ k =>
    xrc_getNtfnObjRef k _
  have hx2 : x ∈ ((NonDet.maybeM (fun scPtr => do
      let scTcb ← getScObjRef SchedContext.scTcb scPtr
      NonDet.when (scTcb = none) <| do
        schedContextDonate scPtr d
        schedContextResume scPtr) nt.ntfnSc : SMonad DetExt Unit) s).1 := by
    have h : x ∈ ((getNtfnObjRef Notification.ntfnSc ntfnPtr >>= NonDet.maybeM (fun scPtr => do
        let scTcb ← getScObjRef SchedContext.scTcb scPtr
        NonDet.when (scTcb = none) <| do
          schedContextDonate scPtr d
          schedContextResume scPtr) : SMonad DetExt Unit) s).1 := hx1
    rw [nd_bind_one (g s kn)] at h
    exact h
  have hy2 : y ∈ ((NonDet.maybeM (fun scPtr => do
      let scTcb ← getScObjRef SchedContext.scTcb scPtr
      NonDet.when (scTcb = none) <| do
        schedContextDonate scPtr d
        schedContextResume scPtr) nt.ntfnSc : SMonad DetExt Unit) t).1 := by
    have h : y ∈ ((getNtfnObjRef Notification.ntfnSc ntfnPtr >>= NonDet.maybeM (fun scPtr => do
        let scTcb ← getScObjRef SchedContext.scTcb scPtr
        NonDet.when (scTcb = none) <| do
          schedContextDonate scPtr d
          schedContextResume scPtr) : SMonad DetExt Unit) t).1 := hy1
    rw [nd_bind_one (g t kn')] at h
    exact h
  cases hsc : nt.ntfnSc with
  | none =>
    rw [hsc] at hx2 hy2
    exact skip hx2 hy2
  | some sc =>
    rw [hsc] at hx2 hy2
    obtain ⟨hrsc, c, n, ks, gs⟩ := hs.give xd nt sc kd kn h0 hsc
    obtain ⟨-, c', n', ks', gt⟩ := ht.give xd nt sc kd' kn' h0 hsc
    have ek := kheap_obsX hI hA (Or.inl hrsc)
    rw [ks, ks'] at ek
    obtain ⟨ec, en⟩ := KernelObject.schedContext.inj (Option.some.inj ek)
    rw [← ec, ← en] at ks' gt
    simp only [NonDet.maybeM] at hx2 hy2
    rw [nd_bind_one (xsc_getScObjRef ks _)] at hx2
    rw [nd_bind_one (xsc_getScObjRef ks' _)] at hy2
    rcases when_memS hx2 with ⟨hf, hx3⟩ | ⟨hf, ex⟩
    swap
    · rcases when_memS hy2 with ⟨hf', -⟩ | ⟨-, ey⟩
      · exact absurd hf' hf
      exact skip ex ey
    rcases when_memS hy2 with ⟨-, hy3⟩ | ⟨hf', -⟩
    swap
    · exact absurd hf hf'
    rw [nd_bind_one (xsc_donate_none ks hf kd)] at hx3
    rw [nd_bind_one (xsc_donate_none ks' hf kd')] at hy3
    have W1 := xbl_write2 hI hA sc (a := .schedContext (scTcbUpdate (fun _ => some d) c) n)
      (b := .schedContext (scTcbUpdate (fun _ => some d) c) n) trivial trivial (fun _ => rfl)
    have W2 := xbl_write2 W1.1 W1.2 d (a := .tcb (tcbSchedContextUpdate (fun _ => some sc) xd))
      (b := .tcb (tcbSchedContextUpdate (fun _ => some sc) xd)) trivial trivial (fun _ => rfl)
    have sd : sc ≠ d := fun e => by
      rw [e, kd] at ks
      cases ks
    have ksc : (xnscGive s sc d c n xd).kheap sc = some (.schedContext (scTcbUpdate (fun _ => some d) c) n) := by
      unfold xnscGive
      rw [updK_kheap, Function.update_of_ne sd, updK_kheap, Function.update_self]
    have kdd : (xnscGive s sc d c n xd).kheap d = some (.tcb (tcbSchedContextUpdate (fun _ => some sc) xd)) := by
      unfold xnscGive
      rw [updK_kheap, Function.update_self]
    obtain ⟨r1, r2, -⟩ := cfgResume_rrX aag l (s := xnscGive s sc d c n xd) (t := xnscGive t sc d c n xd) W2.1 W2.2
      (p := sc) (tp := d) hrsc
      (fun c0 n0 k => by
        rw [ksc] at k
        obtain ⟨e, -⟩ := KernelObject.schedContext.inj (Option.some.inj k)
        rw [← e]
        rfl)
      hd kdd (fun q hq => by
        rw [← Option.some.inj (show some sc = some q from hq)]
        exact hrsc)
      (gs hf) (gt hf) hx3 hy3
    exact ⟨r1, r2⟩

/-- [S] What the rest of a wake needs of the state the donation leaves. -/
structure XnscAfter (aag : PASX L) (d : ObjRef) (σ : State DetExt) : Prop where
  thread : ∃ x, σ.kheap d = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ

/-- The end of a Signal that woke `d`. -/
def xnscWakeTail (d ntfnPtr : ObjRef) : SMonad DetExt Unit := do
  maybeDonateSc d ntfnPtr
  let sched ← NonDet.gets (schedulable d)
  NonDet.when sched <| possibleSwitchTo d
  let scopt ← getTcbObjRef Tcb.tcbSchedContext d
  ifSporadicCurScTestRefillUnblockCheck scopt

theorem xnsc_wakeTail_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {d ntfnPtr : ObjRef} (hd : aag.canRead d) (hn : aag.canRead ntfnPtr) (hs : XnscDon aag l d ntfnPtr s)
    (ht : XnscDon aag l d ntfnPtr t)
    (as_ : ∀ a ∈ ((maybeDonateSc d ntfnPtr : SMonad DetExt Unit) s).1, XnscAfter aag d a.2 ∧
      ∀ b ∈ ((NonDet.when (schedulable d a.2 = true) (possibleSwitchTo d) : SMonad DetExt Unit) a.2).1,
        ∃ x, b.2.kheap d = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)
    (at_ : ∀ a ∈ ((maybeDonateSc d ntfnPtr : SMonad DetExt Unit) t).1, XnscAfter aag d a.2 ∧
      ∀ b ∈ ((NonDet.when (schedulable d a.2 = true) (possibleSwitchTo d) : SMonad DetExt Unit) a.2).1,
        ∃ x, b.2.kheap d = some (.tcb x) ∧ ∀ sc, x.tcbSchedContext = some sc → aag.canRead sc)
    {x y : Unit × State DetExt} (hx : x ∈ ((xnscWakeTail d ntfnPtr) s).1) (hy : y ∈ ((xnscWakeTail d ntfnPtr) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold xnscWakeTail at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨a', ha', g1⟩ := bind_mem hy
  obtain ⟨I1, A1⟩ := xnsc_donate_rr aag l hI hA hd hn hs ht ha ha'
  obtain ⟨F, m⟩ := as_ a ha
  obtain ⟨F', m'⟩ := at_ a' ha'
  obtain ⟨xd, kd, rsc⟩ := F.thread
  obtain ⟨xd', kd', -⟩ := F'.thread
  obtain rfl : xd = xd' := xix_tcb_eq I1 A1 (Or.inl hd) kd kd'
  rw [nd_gets_bind] at h1 g1
  have es : schedulable d a'.2 = schedulable d a.2 :=
    (schedulable_agreeX I1 hd (fun z sc h1' h2' => by
      rw [kd] at h1'
      cases h1'
      exact rsc sc h2')).symm
  rw [es] at g1
  obtain ⟨b, hb, h2⟩ := bind_mem h1
  obtain ⟨b', hb', g2⟩ := bind_mem g1
  have P : ReadsEquivX aag b.2 b'.2 ∧ AffectsEquivX aag l b.2 b'.2 := by
    rcases when_memS hb with ⟨c, k⟩ | ⟨c, e⟩
    · rcases when_memS hb' with ⟨-, k'⟩ | ⟨c', -⟩
      swap
      · exact absurd c c'
      obtain ⟨r1, r2, -⟩ := possibleSwitchTo_rrX aag l I1 A1 F.swok F.swsc hd kd kd' k k'
      exact ⟨r1, r2⟩
    · rcases when_memS hb' with ⟨c', -⟩ | ⟨-, e'⟩
      · exact absurd c' c
      rw [e, e']
      exact ⟨I1, A1⟩
  have hb'' : b' ∈ ((NonDet.when (schedulable d a'.2 = true) (possibleSwitchTo d) : SMonad DetExt Unit) a'.2).1 := by
    rw [es]
    exact hb'
  obtain ⟨z, kz, zsc⟩ := m b hb
  obtain ⟨z', kz', -⟩ := m' b' hb''
  obtain rfl : z = z' := xix_tcb_eq P.1 P.2 (Or.inl hd) kz kz'
  rw [nd_bind_one (xsc_getTcbObjRef kz _)] at h2
  rw [nd_bind_one (xsc_getTcbObjRef kz' _)] at g2
  exact xru_ifCond_rr aag l P.1 P.2 z.tcbSchedContext zsc _ _ h2 g2

end

end Fl4Proofs.P4
