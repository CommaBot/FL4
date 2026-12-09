/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: a Reply that returns a scheduling context, the plain arm** (l4v
`do_reply_transfer_reads_respects`): `replyRemove` gives the context back to the caller (`xfr_replyRemove_rr`), then the
refill check, the register transfer, the caller runs, and the tail either switches to it or postpones its context
(`xrsc_tail_rr`).

[S]: `XfrPre`; the facts of the intermediate states, stated on the outcomes of the earlier steps of one run (`XrscPlain`): the
returned context is readable, the transfer is registers only, the caller is not current, and `XrscTail`. The timeout-handler
branch (an insufficient budget with an endpoint handler) is not covered. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfFinReplyX
import Fl4Proofs.P4.ConfTopTimeX
import Fl4Proofs.P4.ConfSchedAwakenX1
import Fl4Proofs.P4.ConfIpcXferX
import Fl4Proofs.P4.ConfRefillUnblockX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- The end of `doReplyTransfer`: a runnable caller with a context is switched to, or its context postponed. -/
def xrscTail (d : ObjRef) (fault : Option Fault) : SMonad DetExt Unit := do
  let scOpt ← getTcbObjRef Tcb.tcbSchedContext d
  let state ← getThreadState d
  NonDet.when (scOpt ≠ none ∧ runnable state) <| do
    let scPtr ← NonDet.assertOpt scOpt
    let sc ← getSchedContext scPtr
    let curtime ← NonDet.gets fun s : State DetExt => s.curTime
    if refillReady curtime (refillHd sc) ∧ refillSufficient 0 (refillHd sc)
    then possibleSwitchTo d
    else do
      let tcb ← NonDet.getsThe (getTcb d)
      if isEpCap tcb.tcbTimeoutHandler ∧ ¬(fault.elim false isTimeoutFault = true)
      then handleTimeout d (.timeout sc.scBadge)
      else postpone scPtr

/-- [S] What the tail needs of its start state. -/
structure XrscTail (aag : PASX L) (l : L) (d : ObjRef) (σ : State DetExt) : Prop where
  scRead : ∀ x sc, σ.kheap d = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ
  bound : ∀ x sc c n, σ.kheap d = some (.tcb x) → x.tcbSchedContext = some sc → σ.kheap sc = some (.schedContext c n) →
    (∀ tp, c.scTcb = some tp → aag.canRead tp) ∧
    (¬ (refillReady σ.curTime (refillHd c) = true ∧ refillSufficient 0 (refillHd c) = true) → isEpCap x.tcbTimeoutHandler = false)
  rel : RelSorted σ ∧ SchedRead aag l σ

theorem xrsc_tail_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {d : ObjRef} (hd : aag.canRead d) (fault : Option Fault) (hs : XrscTail aag l d s) (ht : XrscTail aag l d t)
    {x y : Unit × State DetExt} (hx : x ∈ ((xrscTail d fault) s).1) (hy : y ∈ ((xrscTail d fault) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold xrscTail at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨a', ha', g1⟩ := bind_mem hy
  obtain ⟨xs, kxs, ea⟩ := threadGet_memZ ha
  obtain ⟨xt, kxt, ea'⟩ := threadGet_memZ ha'
  obtain rfl : xs = xt := xix_tcb_eq hI hA (Or.inl hd) kxs kxt
  rw [ea] at h1
  rw [ea'] at g1
  dsimp only at h1 g1
  obtain ⟨b, hb, h2⟩ := bind_mem h1
  obtain ⟨b', hb', g2⟩ := bind_mem g1
  rw [getThreadState_eq kxs] at hb
  rw [getThreadState_eq kxt] at hb'
  rw [Set.mem_singleton_iff.mp hb] at h2
  rw [Set.mem_singleton_iff.mp hb'] at g2
  dsimp only at h2 g2
  rcases when_memS h2 with ⟨hc, h3⟩ | ⟨hc, e⟩
  swap
  · rcases when_memS g2 with ⟨hc', -⟩ | ⟨-, e'⟩
    · exact absurd hc' hc
    rw [e, e']
    exact ⟨hI, hA⟩
  rcases when_memS g2 with ⟨-, g3⟩ | ⟨hc', -⟩
  swap
  · exact absurd hc hc'
  obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.mp hc.1
  rw [hsc] at h3 g3
  obtain ⟨c1, hc1, h4⟩ := bind_mem h3
  obtain ⟨c1', hc1', g4⟩ := bind_mem g3
  have e1 : c1 = (sc, s) := Prod.ext (Option.some.inj (assertOpt_memZ hc1).1).symm (assertOpt_memZ hc1).2
  have e1' : c1' = (sc, t) := Prod.ext (Option.some.inj (assertOpt_memZ hc1').1).symm (assertOpt_memZ hc1').2
  rw [e1] at h4
  rw [e1'] at g4
  dsimp only at h4 g4
  have hrsc : aag.canRead sc := hs.scRead xs sc kxs hsc
  obtain ⟨c2, hc2, h5⟩ := bind_mem h4
  obtain ⟨c2', hc2', g5⟩ := bind_mem g4
  obtain ⟨n, ks⟩ := getSC_mem hc2
  obtain ⟨n', kt⟩ := getSC_mem hc2'
  have ek := kheap_obsX hI hA (Or.inl hrsc)
  rw [ks, kt] at ek
  obtain ⟨esc, en⟩ := KernelObject.schedContext.inj (Option.some.inj ek)
  rw [← esc, ← en] at kt
  have f2 : c2 = (c2.1, s) := by
    rw [xsc_getScG ks] at hc2
    exact Set.mem_singleton_iff.mp hc2
  have f2' : c2' = (c2.1, t) := by
    rw [xsc_getScG kt] at hc2'
    exact Set.mem_singleton_iff.mp hc2'
  rw [f2] at h5
  rw [f2'] at g5
  dsimp only at h5 g5
  obtain ⟨c3, hc3, h6⟩ := bind_mem h5
  obtain ⟨c3', hc3', g6⟩ := bind_mem g5
  have f3 : c3 = (s.curTime, s) := hc3
  have f3' : c3' = (t.curTime, t) := hc3'
  have hct : t.curTime = s.curTime := hI.curTime.symm
  rw [f3] at h6
  rw [f3', hct] at g6
  dsimp only at h6 g6
  by_cases hr : refillReady s.curTime (refillHd c2.1) = true ∧ refillSufficient 0 (refillHd c2.1) = true
  · rw [if_pos hr] at h6 g6
    obtain ⟨r1, r2, -⟩ := possibleSwitchTo_rrX aag l hI hA hs.swok hs.swsc hd kxs kxt h6 g6
    exact ⟨r1, r2⟩
  · rw [if_neg hr] at h6 g6
    have bs := hs.bound xs sc c2.1 n kxs hsc ks
    have bt := ht.bound xs sc c2.1 n kxt hsc kt
    have ne : isEpCap xs.tcbTimeoutHandler = false := bs.2 hr
    obtain ⟨c4, hc4, h7⟩ := bind_mem h6
    obtain ⟨c4', hc4', g7⟩ := bind_mem g6
    have f4 : c4 = (xs, s) := by
      rw [Fl4Proofs.P3.Notif.getTcb_eq kxs] at hc4
      exact Set.mem_singleton_iff.mp hc4
    have f4' : c4' = (xs, t) := by
      rw [Fl4Proofs.P3.Notif.getTcb_eq kxt] at hc4'
      exact Set.mem_singleton_iff.mp hc4'
    rw [f4] at h7
    rw [f4'] at g7
    dsimp only at h7 g7
    have no : ¬ (isEpCap xs.tcbTimeoutHandler = true ∧ ¬(fault.elim false isTimeoutFault = true)) := fun k => by
      rw [ne] at k
      exact Bool.false_ne_true k.1
    rw [if_neg no] at h7 g7
    obtain ⟨r1, r2, -⟩ := postpone_rrX aag l hI hA hrsc
      (fun sc' n'' tp k h => by
        rw [ks] at k
        obtain ⟨e, -⟩ := KernelObject.schedContext.inj (Option.some.inj k)
        exact bs.1 tp (by rw [e]; exact h))
      hs.rel ht.rel h7 g7
    exact ⟨r1, r2⟩

/-- [S] A Reply that returns a context to a caller without a fault: `replyRemove`'s precondition, then the facts of the
intermediate states. -/
structure XrscPlain (aag : PASX L) (l : L) (p r d : ObjRef) (g : Bool) (σ : State DetExt) : Prop where
  pas : PasRefined aag σ
  pre : XfrPre aag d r σ
  mid : ∀ a ∈ ((replyRemove d r : SMonad DetExt Unit) σ).1, ∃ x, a.2.kheap d = some (.tcb x) ∧ x.tcbFault = none ∧
    (∀ sc, x.tcbSchedContext = some sc → aag.canRead sc) ∧
    ∀ b ∈ ((ifSporadicCurScTestRefillUnblockCheck x.tcbSchedContext : SMonad DetExt Unit) a.2).1,
      (∃ x', b.2.kheap d = some (.tcb x') ∧ x'.tcbFault = none) ∧ xix_RegsPre p d g b.2 ∧
      ∀ c ∈ ((doIpcTransfer p none 0 g d : SMonad DetExt Unit) b.2).1, (∃ z, c.2.kheap d = some (.tcb z)) ∧
        d ≠ c.2.curThread ∧
        ∀ e ∈ ((setThreadState d .running : SMonad DetExt Unit) c.2).1, XrscTail aag l d e.2

/-- **A plain Reply that returns a scheduling context respects reads.** -/
theorem xrsc_reply_plain_rr (aag : PASX L) (l : L) (p r d : ObjRef) (g : Bool) (hp : aag.canRead p) (hd : aag.canRead d) :
    ReadsRespectsX aag l (XrscPlain aag l p r d g) (doReplyTransfer p r g : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  refine ⟨rfl, ?_⟩
  obtain ⟨xs, ys, kd, hst, kr, hb, -⟩ := hs.pre
  obtain ⟨xt, yt, kd', hst', kr', hb', -⟩ := ht.pre
  unfold doReplyTransfer at hx hy
  rw [nd_bind_one (getReplyTcb_eq kr), hb] at hx
  rw [nd_bind_one (getReplyTcb_eq kr'), hb'] at hy
  simp only [NonDet.maybeM] at hx hy
  rw [nd_bind_one (getThreadState_eq kd), hst] at hx
  rw [nd_bind_one (getThreadState_eq kd'), hst'] at hy
  dsimp only at hx hy
  rw [nd_bind_one (xsc_assert rfl s)] at hx
  rw [nd_bind_one (xsc_assert rfl t)] at hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨a', ha', g1⟩ := bind_mem hy
  obtain ⟨-, I1, A1⟩ := xfr_replyRemove_rr aag l d r hd s t hI hA ⟨hs.pas, hs.pre⟩ ⟨ht.pas, ht.pre⟩ a ha a' ha'
  obtain ⟨x1, k1, -, sc1, m1⟩ := hs.mid a ha
  obtain ⟨x1', k1', -, -, m1'⟩ := ht.mid a' ha'
  obtain rfl : x1 = x1' := xix_tcb_eq I1 A1 (Or.inl hd) k1 k1'
  rw [nd_bind_one (xsc_getTcbObjRef k1 _)] at h1
  rw [nd_bind_one (xsc_getTcbObjRef k1' _)] at g1
  obtain ⟨b, hbm, h2⟩ := bind_mem h1
  obtain ⟨b', hbm', g2⟩ := bind_mem g1
  obtain ⟨I2, A2⟩ := xru_ifCond_rr aag l I1 A1 x1.tcbSchedContext sc1 _ _ hbm hbm'
  obtain ⟨⟨x2, k2, f2⟩, reg, m2⟩ := m1 b hbm
  obtain ⟨⟨x2', k2', f2'⟩, reg', m2'⟩ := m1' b' hbm'
  rw [nd_bind_one (threadGet_eq Tcb.tcbFault k2), f2] at h2
  rw [nd_bind_one (threadGet_eq Tcb.tcbFault k2'), f2'] at g2
  dsimp only at h2 g2
  obtain ⟨c, hc, h3⟩ := bind_mem h2
  obtain ⟨c', hc', g3⟩ := bind_mem g2
  obtain ⟨-, I3, A3⟩ := xix_rr_regs aag l p d none 0 g hp _ _ I2 A2 reg reg' c hc c' hc'
  obtain ⟨⟨z, kz⟩, dc, m3⟩ := m2 c hc
  obtain ⟨⟨z', kz'⟩, dc', m3'⟩ := m2' c' hc'
  obtain rfl : z = z' := xix_tcb_eq I3 A3 (Or.inl hd) kz kz'
  obtain ⟨e, he, h4⟩ := bind_mem h3
  obtain ⟨e', he', g4⟩ := bind_mem g3
  have run : ∀ σ : State DetExt, σ.kheap d = some (.tcb z) → d ≠ σ.curThread → setThreadState (Z := DetExt) d .running σ =
      ({((), updK σ d (.tcb { z with tcbState := .running }))}, False) := fun σ k n => by
    rw [setThreadState_eq _ k]
    unfold stsAct
    rw [if_neg (fun q => n q.1)]
  have ee : e = ((), updK c.2 d (.tcb { z with tcbState := .running })) := by
    have := he
    rw [run _ kz dc] at this
    exact Set.mem_singleton_iff.mp this
  have ee' : e' = ((), updK c'.2 d (.tcb { z with tcbState := .running })) := by
    have := he'
    rw [run _ kz' dc'] at this
    exact Set.mem_singleton_iff.mp this
  have W := xbl_write2 I3 A3 d (a := .tcb { z with tcbState := .running }) (b := .tcb { z with tcbState := .running })
    trivial trivial (fun _ => rfl)
  have T := m3 e he
  have T' := m3' e' he'
  have k4 : x ∈ ((xrscTail d none) e.2).1 := h4
  have k4' : y ∈ ((xrscTail d none) e'.2).1 := g4
  rw [ee] at T k4
  rw [ee'] at T' k4'
  exact xrsc_tail_rr aag l W.1 W.2 hd none T T' k4 k4'

end

end Fl4Proofs.P4
