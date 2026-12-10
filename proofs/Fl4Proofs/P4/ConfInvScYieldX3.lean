/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2d: `completeYieldTo` in two runs and the `yieldTo` arm with a pending yield-from** (A64
`ConfInvScYield2`). `completeYieldTo` has one outcome `cyS`: the consumed update, the reply to the yielder, and the two writes that cut the link.
Premises, single-state: [S] the context and the yielder are readable; [S] `YfPreX` (the yielder's `tcbYieldTo` is this context, and it has **no
IPC buffer**); [S] `YtAllX` states `YtPreX` on the computed state `cyS`. No [J]/[P]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfInvScYieldX1
import Fl4Proofs.P4.ConfInvScYieldX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

def cyC (c : SchedContext) : SchedContext := scConsumedUpdate (fun _ => (consVX c).2) c

/-- The state after the reply to `yf`. -/
def cyR (σ : State DetExt) (sc yf : ObjRef) (c : SchedContext) (m : Nat) (x : Tcb) : State DetExt :=
  rfkSX (updK σ sc (.schedContext (cyC c) m)) yf x 0 (wordsFromTime (consVX c).1)

/-- The state after `completeYieldTo yf`. -/
def cyS (σ : State DetExt) (sc yf : ObjRef) (c : SchedContext) (m : Nat) (x : Tcb) : State DetExt :=
  updK (updK (cyR σ sc yf c m x) sc (.schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m)) yf
    (.tcb (tcbYieldToUpdate (fun _ => none) (rfkT3 x 0 (wordsFromTime (consVX c).1))))

/-- [S] A pending yield-from of `yf` on `sc`, `yf` without an IPC buffer. -/
def YfPreX (sc yf : ObjRef) (σ : State DetExt) : Prop :=
  ∃ c m x, σ.kheap sc = some (.schedContext c m) ∧ c.scYieldFrom = some yf ∧ σ.kheap yf = some (.tcb x) ∧ x.tcbYieldTo = some sc ∧
    x.tcbIpcframe = .nullCap

theorem completeYieldTo_eqX {σ : State DetExt} {sc yf : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb}
    (hs : σ.kheap sc = some (.schedContext c m)) (hk : σ.kheap yf = some (.tcb x)) (hyt : x.tcbYieldTo = some sc)
    (hb : x.tcbIpcframe = .nullCap) : (completeYieldTo yf : SMonad DetExt Unit) σ = ({((), cyS σ sc yf c m x)}, False) := by
  have ne : yf ≠ sc := fun e => by rw [e, hs] at hk; cases hk
  have k1 : (updK σ sc (.schedContext (cyC c) m)).kheap yf = some (.tcb x) := by rw [updK_kheap, Function.update_of_ne ne]; exact hk
  have hset : (setConsumed sc yf : SMonad DetExt Unit) σ = ({((), cyR σ sc yf c m x)}, False) := by
    unfold setConsumed
    rw [nd_bind_one (updateConsumed_eqX hs)]
    exact replyFromKernel_eqX k1 hb 0 _
  have k2 : (cyR σ sc yf c m x).kheap yf = some (.tcb (rfkT3 x 0 (wordsFromTime (consVX c).1))) := by simp [cyR, rfkSX]
  have s2 : (cyR σ sc yf c m x).kheap sc = some (.schedContext (cyC c) m) := by
    simp [cyR, rfkSX, Function.update_of_ne ne.symm]
  have hyt2 : (rfkT3 x 0 (wordsFromTime (consVX c).1)).tcbYieldTo = some sc := hyt
  have g : ∀ (τ : State DetExt) (y : Tcb), τ.kheap yf = some (.tcb y) →
      (getTcbObjRef Tcb.tcbYieldTo yf : SMonad DetExt (Option ObjRef)) τ = ({(y.tcbYieldTo, τ)}, False) := fun τ y h => threadGet_eq _ h
  unfold completeYieldTo
  rw [nd_bind_one (g σ x hk), hyt]
  show (setConsumed sc yf >>= fun _ => schedContextCancelYieldTo yf : SMonad DetExt Unit) σ = _
  rw [nd_bind_one hset]
  unfold schedContextCancelYieldTo
  rw [nd_bind_one (g _ _ k2), hyt2]
  simp only [NonDet.maybeM]
  rw [nd_bind_one (xsc_updSc _ s2)]
  exact threadSet_eq _ (by rw [updK_kheap, Function.update_of_ne ne]; exact k2)

theorem cyS_equiv {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (sc yf : ObjRef) (c : SchedContext) (m : Nat) (x : Tcb) :
    ReadsEquivX aag (cyS s sc yf c m x) (cyS t sc yf c m x) ∧ AffectsEquivX aag l (cyS s sc yf c m x) (cyS t sc yf c m x) := by
  have a := xcb_reads_write hI (p := sc) (ko := .schedContext (cyC c) m) (ko' := .schedContext (cyC c) m) trivial trivial (fun _ => rfl)
  have a' := xcb_affects_write hA (p := sc) (ko := .schedContext (cyC c) m) (ko' := .schedContext (cyC c) m) trivial trivial (fun _ => rfl)
  obtain ⟨r, r'⟩ := rfkSX_equiv a a' yf x 0 (wordsFromTime (consVX c).1)
  have b := xcb_reads_write r (p := sc) (ko := .schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m)
    (ko' := .schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m) trivial trivial (fun _ => rfl)
  have b' := xcb_affects_write r' (p := sc) (ko := .schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m)
    (ko' := .schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m) trivial trivial (fun _ => rfl)
  exact ⟨xcb_reads_write b (p := yf) (ko := .tcb (tcbYieldToUpdate (fun _ => none) (rfkT3 x 0 (wordsFromTime (consVX c).1))))
      (ko' := .tcb (tcbYieldToUpdate (fun _ => none) (rfkT3 x 0 (wordsFromTime (consVX c).1)))) trivial trivial (fun _ => rfl),
    xcb_affects_write b' (p := yf) (ko := .tcb (tcbYieldToUpdate (fun _ => none) (rfkT3 x 0 (wordsFromTime (consVX c).1))))
      (ko' := .tcb (tcbYieldToUpdate (fun _ => none) (rfkT3 x 0 (wordsFromTime (consVX c).1)))) trivial trivial (fun _ => rfl)⟩

/-- **`completeYieldTo` respects the equivalence** for a readable yielder of a readable context. -/
theorem completeYieldTo_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {sc yf : ObjRef} (hsr : aag.canRead sc) (hyr : aag.canRead yf) (hs : YfPreX sc yf s) (ht : YfPreX sc yf t)
    {x y : Unit × State DetExt} (hx : x ∈ ((completeYieldTo yf : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((completeYieldTo yf : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, m, xs, ks, -, kk, yt, nb⟩ := hs
  obtain ⟨c', m', xt, ks', -, kk', yt', nb'⟩ := ht
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rw [ks, ks'] at e
  simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have e2 := kheap_obsX hI hA (Or.inl hyr : aag.canRead yf ∨ aag.canAffect l yf)
  rw [kk, kk'] at e2
  obtain rfl : xs = xt := KernelObject.tcb.inj (Option.some.inj e2)
  rw [completeYieldTo_eqX ks kk yt nb] at hx
  rw [completeYieldTo_eqX ks' kk' yt' nb'] at hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact cyS_equiv hI hA sc yf c m xs

theorem yieldTo_some_eqX {σ : State DetExt} {sc yf : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb}
    (hs : σ.kheap sc = some (.schedContext c m)) (hy : c.scYieldFrom = some yf) (hk : σ.kheap yf = some (.tcb x))
    (hyt : x.tcbYieldTo = some sc) (hb : x.tcbIpcframe = .nullCap) :
    (invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) σ = (ytRestX sc) (cyS σ sc yf c m x) := by
  have ne : sc ≠ yf := fun e => by rw [← e, hs] at hk; cases hk
  have s3 : (cyS σ sc yf c m x).kheap sc = some (.schedContext (scYieldFromUpdate (fun _ => none) (cyC c)) m) := by
    unfold cyS; rw [updK_kheap, Function.update_of_ne ne, updK_kheap, Function.update_self]
  have g : ∀ (τ : State DetExt) (d : SchedContext) (n : Nat), τ.kheap sc = some (.schedContext d n) →
      (getScObjRef SchedContext.scYieldFrom sc : SMonad DetExt (Option ObjRef)) τ = ({(d.scYieldFrom, τ)}, False) :=
    fun τ d n h => by unfold getScObjRef; rw [nd_bind_one (xsc_getSc h)]; rfl
  have hblk : (do
      completeYieldTo yf
      let o ← getScObjRef SchedContext.scYieldFrom sc
      NonDet.assert (o = none) : SMonad DetExt Unit) σ = ({((), cyS σ sc yf c m x)}, False) := by
    rw [nd_bind_one (completeYieldTo_eqX hs hk hyt hb), nd_bind_one (g _ _ _ s3)]
    unfold NonDet.assert
    exact Prod.ext (by ext; simp [scYieldFromUpdate]) (by simp [scYieldFromUpdate])
  show (schedContextYieldTo sc : SMonad DetExt (List Data)) σ = _
  unfold schedContextYieldTo
  rw [nd_bind_one (g σ c m hs), hy]
  unfold NonDet.when
  rw [if_pos (Option.some_ne_none yf)]
  refine (nd_bind_one hblk _).trans ?_
  rfl

/-- [S] The whole arm: no pending yield-from, or a pending one of a readable yielder, with `YtPreX` on the computed state. -/
def YtAllX (aag : PASX L) (sc : ObjRef) (σ : State DetExt) : Prop :=
  (YtNoneX sc σ ∧ YtPreX aag sc σ) ∨ ∃ yf, aag.canRead yf ∧ YfPreX sc yf σ ∧
    ∀ c m x, σ.kheap sc = some (.schedContext c m) → σ.kheap yf = some (.tcb x) → YtPreX aag sc (cyS σ sc yf c m x)

/-- **`invokeSchedContext` respects the equivalence, `yieldTo` arm** (yielder without an IPC buffer). -/
theorem invokeSchedContextYieldTo_full_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {sc : ObjRef} (hsr : aag.canRead sc) (hps : YtAllX aag sc s) (hpt : YtAllX aag sc t)
    {x y : List Data × State DetExt}
    (hx : x ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) s).1)
    (hy : y ∈ ((invokeSchedContext (.invokeSchedContextYieldTo sc) : SMonad DetExt (List Data)) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have e := kheap_obsX hI hA (Or.inl hsr : aag.canRead sc ∨ aag.canAffect l sc)
  rcases hps with ⟨hn, hp⟩ | ⟨yf, hyr, ⟨c, m, xf, hs, hyf, hk, hyt, hb⟩, hpost⟩ <;>
    rcases hpt with ⟨hn', hp'⟩ | ⟨yf', -, ⟨c', m', xf', hs', hyf', hk', hyt', hb'⟩, hpost'⟩
  · exact invokeSchedContextYieldTo_rrX aag l hI hA hsr hp hp' hn hn' hx hy
  · exact absurd ((hn c' m' (e.trans hs')).symm.trans hyf') (by simp)
  · exact absurd ((hn' c m (e.symm.trans hs)).symm.trans hyf) (by simp)
  · rw [hs, hs'] at e
    simp only [Option.some.injEq, KernelObject.schedContext.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : yf = yf' := Option.some.inj (hyf.symm.trans hyf')
    have et := kheap_obsX hI hA (Or.inl hyr : aag.canRead yf ∨ aag.canAffect l yf)
    rw [hk, hk'] at et
    obtain rfl : xf = xf' := KernelObject.tcb.inj (Option.some.inj et)
    rw [yieldTo_some_eqX hs hyf hk hyt hb] at hx
    rw [yieldTo_some_eqX hs' hyf hk' hyt hb'] at hy
    obtain ⟨a, a'⟩ := cyS_equiv hI hA sc yf c m xf
    exact ytRest_rrX aag l a a' hsr (hpost c m xf hs hk) (hpost' c m xf hs' hk') hx hy

end

end Fl4Proofs.P4
