/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, I4: a plain Send that donates its scheduling context** (A64 `ConfSendDonate`,
without its `[S]` `NoSwitch` and non-sporadic premises): `sendIpc block false badge cg cgr true p e` to a waiting receiver `d`
with no Reply object and no context, registers-only transfer; `xsd_sendIpc_donate_rr`. `p`, `d` and the donated context `sc` are
readable (the stitched top derives them); `d` is not the current thread; a pending `switchThread` candidate and its context are
readable (`SwOkX`, `XsdSwSc`). No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIpcSendDonateX1
import Fl4Proofs.P4.ConfIpcSendPartnerX1
import Fl4Proofs.P4.ConfRefillUnblockX
import Fl4Proofs.P3.EpRecvSend

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Endp Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `XspRecvHead` with no Reply object; the sender `p` owns the context `sc`, which names `p`. -/
structure XsdHead (aag : PASX L) (p e d : ObjRef) (grant : Bool) (sc : ObjRef) (σ : State DetExt) : Prop
    extends XspRecvHead p e d grant none σ where
  owns : ∀ x, σ.kheap p = some (.tcb x) → x.tcbSchedContext = some sc
  ctx : ∃ c n, σ.kheap sc = some (.schedContext c n) ∧ c.scTcb = some p
  dcur : d ≠ σ.curThread
  swok : SwOkX aag σ
  swsc : XsdSwSc aag σ

/-- What follows the transfer on the donating path. -/
def xsdTail (p d : ObjRef) : SMonad DetExt Unit := do
  let threadSc ← getTcbObjRef Tcb.tcbSchedContext p
  schedContextDonate (the threadSc) d
  setThreadState d .running
  let destSc ← getTcbObjRef Tcb.tcbSchedContext d
  ifSporadicCurScTestRefillUnblockCheck destSc
  possibleSwitchTo d

theorem xsd_sendIpc_eq {aag : PASX L} {p e d sc : ObjRef} {cg : Bool} {σ : State DetExt} (h : XsdHead aag p e d cg sc σ)
    (block : Bool) (badge : Badge) (cgr : Bool) :
    sendIpc (Z := DetExt) block false badge cg cgr true p e σ = xsdTail p d (xspXfer σ p e d badge) := by
  obtain ⟨q, hq⟩ := h.ep
  obtain ⟨hdq, ⟨pd, -, x1, -, hx1, -⟩, hx, ha⟩ := xsp_prefix_facts h.toXspRecvHead badge
  obtain ⟨x2, hx2, -, hsc⟩ := ha.dest
  obtain ⟨pl, hst⟩ := (h.dest x1 (by
    have de : d ≠ e := fun c => by
      obtain ⟨-, -, x, -, hk, -⟩ := h.xfer
      rw [c, hq] at hk; simp at hk
    have k := hx1; unfold xspDeq at k; rwa [updK_kheap, Function.update_of_ne de] at k)).1
  have pe : p ≠ e := fun c => by
    obtain ⟨-, z, -, hz, -⟩ := h.xfer
    rw [c, hq] at hz; simp at hz
  obtain ⟨-, y, -, hy0, -, hf0, -⟩ := h.xfer
  have hy : (xspXfer σ p e d badge).kheap p = some (.tcb y) := (ha.rest p pd pe).trans hy0
  have sc1 : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d (xspXfer σ p e d badge) =
      ({(none, xspXfer σ p e d badge)}, False) := by rw [← hsc]; exact threadGet_eq _ hx2
  have ft : threadGet (Z := DetExt) Tcb.tcbFault p (xspXfer σ p e d badge) = ({(none, xspXfer σ p e d badge)}, False) := by
    rw [← hf0]; exact threadGet_eq _ hy
  unfold sendIpc xsdTail
  rw [nd_bind_one (getEndpoint_eq hq)]
  dsimp only
  rw [nd_bind_one hdq, nd_bind_one (getThreadState_eq hx1), hst]
  dsimp only
  simp only [nd_pure_bind']
  rw [nd_bind_one hx]
  refine (nd_pure_bind' () _ _).trans ?_
  rw [nd_bind_one sc1, nd_bind_one ft]
  simp only [Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false, true_and, NonDet.when, if_true]
  exact (nd_bind_assoc _ _ _ _).symm

/-- The guarded refill check in one run: only the context at `scp` and the timer flag may change. -/
theorem xsd_refill_run {σ : State DetExt} {scp : ObjRef} {c : SchedContext} {n : Nat} (hk : σ.kheap scp = some (.schedContext c n))
    {x : Unit × State DetExt} (hx : x ∈ ((ifSporadicCurScTestRefillUnblockCheck (some scp) : SMonad DetExt Unit) σ).1) :
    (∀ q, q ≠ scp → x.2.kheap q = σ.kheap q) ∧ x.2.schedulerAction = σ.schedulerAction ∧
      ∃ c' n', x.2.kheap scp = some (.schedContext c' n') := by
  have run : x.2 = σ ∨ x ∈ ((refillUnblockCheck scp : SMonad DetExt Unit) σ).1 := by
    unfold ifSporadicCurScTestRefillUnblockCheck ifCondRefillUnblockCheck NonDet.maybeM at hx
    obtain ⟨a1, ha1, h1⟩ := bind_mem hx
    have e1 : a1 = (c, σ) := by rw [xsc_getSc hk] at ha1; exact Set.mem_singleton_iff.mp ha1
    rw [e1] at h1
    obtain ⟨a2, ha2, h2⟩ := bind_mem h1
    have e2 : a2 = (σ.curSc, σ) := ha2
    rw [e2] at h2
    obtain ⟨a3, ha3, h3⟩ := bind_mem h2
    rw [pure_mem ha3] at h3
    dsimp only at h3
    rcases when_memS h3 with ⟨-, hb⟩ | ⟨-, e⟩
    · rcases when_memS hb with ⟨-, hb'⟩ | ⟨-, e⟩
      · exact Or.inr hb'
      · exact Or.inl (by rw [e])
    · exact Or.inl (by rw [e])
  rcases run with e | h
  · rw [e]; exact ⟨fun _ _ => rfl, rfl, c, n, hk⟩
  · obtain ⟨R, -, r⟩ := xru_run scp σ.curTime
    obtain ⟨sc', f, -, e⟩ := r σ c n hk rfl x h
    rw [e]
    exact ⟨fun q hq => Function.update_of_ne hq _ _, rfl, sc', n, Function.update_self _ _ _⟩

/-- What follows the choice of the donated context: donate, run the receiver, refill check, `possible_switch_to`. -/
def xsdAfter (sc d : ObjRef) : SMonad DetExt Unit :=
  schedContextDonate sc d >>= fun _ => setThreadState d .running >>= fun _ =>
    getTcbObjRef Tcb.tcbSchedContext d >>= fun destSc => ifSporadicCurScTestRefillUnblockCheck destSc >>= fun _ =>
      possibleSwitchTo d

/-- **The donating tail respects the equivalence** from two states where `p` owns `sc` and `d` is a thread other than the current one. -/
theorem xsd_after_rr (aag : PASX L) (l : L) {u v : State DetExt} (wI : ReadsEquivX aag u v) (wA : AffectsEquivX aag l u v)
    (sw : SwOkX aag u) (swsc : XsdSwSc aag u) (sw' : SwOkX aag v) (swsc' : XsdSwSc aag v) {p d sc : ObjRef}
    (hp : aag.canRead p) (hd : aag.canRead d) (hscr : aag.canRead sc) {c c' : SchedContext} {n n' : Nat} {xs xs' x2 x2' : Tcb}
    (k1 : u.kheap sc = some (.schedContext c n)) (k1' : v.kheap sc = some (.schedContext c' n')) (kc : c.scTcb = some p)
    (kc' : c'.scTcb = some p) (k2 : u.kheap p = some (.tcb xs)) (k2' : v.kheap p = some (.tcb xs'))
    (k3 : u.kheap d = some (.tcb x2)) (k3' : v.kheap d = some (.tcb x2')) (pd : p ≠ d) (dc : d ≠ u.curThread)
    (dc' : d ≠ v.curThread) {x y : Unit × State DetExt} (hx : x ∈ (xsdAfter sc d u).1) (hy : y ∈ (xsdAfter sc d v).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have exs : xs = xs' := xix_tcb_eq wI wA (Or.inl hp) k2 k2'
  subst exs
  unfold xsdAfter at hx hy
  obtain ⟨a, ha, hx1⟩ := bind_mem hx
  obtain ⟨b, hb, hy1⟩ := bind_mem hy
  have don := xsd_donate_rr aag l wI wA sw swsc hp k1 k1' kc kc' k2 k2' k3 k3' pd ha hb
  have after : ∀ (σ : State DetExt) (c : SchedContext) (n : Nat) (x2 : Tcb) (a : Unit × State DetExt),
      σ.kheap sc = some (.schedContext c n) → c.scTcb = some p → σ.kheap p = some (.tcb xs) → σ.kheap d = some (.tcb x2) →
      d ≠ σ.curThread → SwOkX aag σ → XsdSwSc aag σ → a ∈ ((schedContextDonate sc d : SMonad DetExt Unit) σ).1 →
      a.2.kheap sc = some (.schedContext (scTcbUpdate (fun _ => some d) c) n) ∧
      a.2.kheap d = some (.tcb (tcbSchedContextUpdate (fun _ => some sc) x2)) ∧ d ≠ a.2.curThread ∧
      SwOkX aag a.2 ∧ XsdSwSc aag a.2 := by
    intro σ c n x2 a h1 h2 h3 h4 h5 h6 h7 ha
    obtain ⟨z, hz, ez⟩ := xsd_donate_run h1 h2 h3 h4 pd ha
    obtain ⟨zk, zc, za⟩ := xsd_test_run hz
    have sd : sc ≠ d := fun c => by rw [c, h4] at h1; cases h1
    have ak : a.2.kheap = Function.update (Function.update z.2.kheap sc
        (some (.schedContext (scTcbUpdate (fun _ => some d) c) n))) d
        (some (.tcb (tcbSchedContextUpdate (fun _ => some sc) x2))) := by rw [ez]; rfl
    have act : a.2.schedulerAction = z.2.schedulerAction := by rw [ez]; rfl
    have cur : a.2.curThread = z.2.curThread := by rw [ez]; rfl
    have keep : ∀ r, a.2.schedulerAction = .switchThread r → σ.schedulerAction = .switchThread r ∧ r ≠ p := by
      intro r hr
      rw [act] at hr
      rcases za with ⟨e, ne⟩ | e
      · rw [e] at hr
        refine ⟨hr, fun c => ne ?_⟩
        rw [← c]; exact hr
      · rw [e] at hr; cases hr
    refine ⟨by rw [ak, Function.update_of_ne sd, Function.update_self], by rw [ak, Function.update_self], ?_,
      fun r hr => h6 r (keep r hr).1, fun r y sc' hr hk hy => ?_⟩
    · rw [cur, zc]; exact h5
    by_cases rd : r = d
    · rw [rd, ak, Function.update_self] at hk
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hk
      rw [← hk] at hy
      have : sc = sc' := Option.some.inj hy
      exact this ▸ hscr
    have rs : r ≠ sc := fun c => by rw [c, ak, Function.update_of_ne sd, Function.update_self] at hk; cases hk
    rw [ak, Function.update_of_ne rd, Function.update_of_ne rs, zk, xsc_unbindFrom_kheap,
      Function.update_of_ne (keep r hr).2] at hk
    exact h7 r y sc' (keep r hr).1 hk hy
  obtain ⟨s1, s2, s3, s4, s5⟩ := after u c n x2 a k1 kc k2 k3 dc sw swsc ha
  obtain ⟨t1, t2, t3, t4, t5⟩ := after v c' n' x2' b k1' kc' k2' k3' dc' sw' swsc' hb
  have run : ∀ (σ : State DetExt) (z : Tcb), σ.kheap d = some (.tcb z) → d ≠ σ.curThread →
      setThreadState (Z := DetExt) d .running σ = ({((), updK σ d (.tcb { z with tcbState := .running }))}, False) := by
    intro σ z hk hc
    rw [setThreadState_eq _ hk]
    unfold stsAct
    rw [if_neg (fun c => hc c.1)]
  rw [nd_bind_one (run _ _ s2 s3)] at hx1
  rw [nd_bind_one (run _ _ t2 t3)] at hy1
  have ed : a.2.kheap d = b.2.kheap d := xix_kheap_eq don.1 don.2 (Or.inl hd)
  rw [s2, t2] at ed
  simp only [Option.some.injEq, KernelObject.tcb.injEq] at ed
  rw [← ed] at hy1
  have r := xbl_write2 don.1 don.2 d (a := .tcb { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running })
    (b := .tcb { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running }) trivial trivial fun _ => rfl
  have gd : ∀ σ : State DetExt,
      getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext d
        (updK σ d (.tcb { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running })) =
      ({(some sc, updK σ d (.tcb { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running }))}, False) :=
    fun σ => threadGet_eq (x := { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running }) _
      (by rw [updK_kheap, Function.update_self])
  rw [nd_bind_one (gd _)] at hx1
  rw [nd_bind_one (gd _)] at hy1
  obtain ⟨a', ha', hx2⟩ := bind_mem hx1
  obtain ⟨b', hb', hy2⟩ := bind_mem hy1
  have rf := xru_ifCond_rr aag l r.1 r.2 (some sc) (fun _ e => Option.some.inj e ▸ hscr) _ _ ha' hb'
  have sd : sc ≠ d := fun c => by rw [c, k3] at k1; cases k1
  have fin : ∀ (σ : State DetExt) (c : SchedContext) (n : Nat) (a' : Unit × State DetExt),
      σ.kheap sc = some (.schedContext c n) → SwOkX aag σ → XsdSwSc aag σ →
      a' ∈ ((ifSporadicCurScTestRefillUnblockCheck (some sc) : SMonad DetExt Unit)
        (updK σ d (.tcb { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running }))).1 →
      a'.2.kheap d = some (.tcb { tcbSchedContextUpdate (fun _ => some sc) x2 with tcbState := .running }) ∧
      SwOkX aag a'.2 ∧ XsdSwSc aag a'.2 := by
    intro σ c n a' h1 h2 h3 ha'
    have f := xsd_refill_run (c := c) (n := n) (by rw [updK_kheap, Function.update_of_ne sd]; exact h1) ha'
    refine ⟨by rw [f.1 d sd.symm, updK_kheap, Function.update_self],
      fun q hq => h2 q (f.2.1.symm.trans hq), fun q y sc' hq hk hy => ?_⟩
    by_cases qd : q = d
    · rw [qd, f.1 d sd.symm, updK_kheap, Function.update_self] at hk
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hk
      rw [← hk] at hy
      have : sc = sc' := Option.some.inj hy
      exact this ▸ hscr
    by_cases qs : q = sc
    · obtain ⟨c', n', sk⟩ := f.2.2
      rw [qs, sk] at hk; cases hk
    rw [f.1 q qs, updK_kheap, Function.update_of_ne qd] at hk
    exact h3 q y sc' (f.2.1.symm.trans hq) hk hy
  obtain ⟨u1, u2, u3⟩ := fin a.2 _ _ a' s1 s4 s5 ha'
  have v1 := (fin b.2 _ _ b' t1 t4 t5 hb').1
  have sw' := possibleSwitchTo_rrX aag l rf.1 rf.2 u2 u3 hd u1 v1 hx2 hy2
  exact ⟨rfl, sw'.1, sw'.2.1⟩

/-- **A Send that donates its scheduling context to a waiting receiver respects reads.** -/
theorem xsd_sendIpc_donate_rr (aag : PASX L) (l : L) (p e d sc : ObjRef) (hp : aag.canRead p) (hd : aag.canRead d)
    (hscr : aag.canRead sc) (block : Bool) (badge : Badge) (cg cgr : Bool) :
    ReadsRespectsX aag l (XsdHead aag p e d cg sc) (sendIpc block false badge cg cgr true p e : SMonad DetExt Unit) := by
  intro s t hI hA hs ht x hx y hy
  rw [xsd_sendIpc_eq hs] at hx
  rw [xsd_sendIpc_eq ht] at hy
  have w := xsp_prefix_equiv hp hI hA hs.toXspRecvHead ht.toXspRecvHead badge
  have facts : ∀ σ : State DetExt, XsdHead aag p e d cg sc σ → ∃ c n xs x2,
      (xspXfer σ p e d badge).kheap sc = some (.schedContext c n) ∧ c.scTcb = some p ∧
      (xspXfer σ p e d badge).kheap p = some (.tcb xs) ∧ xs.tcbSchedContext = some sc ∧
      (xspXfer σ p e d badge).kheap d = some (.tcb x2) ∧ p ≠ d ∧ d ≠ (xspXfer σ p e d badge).curThread ∧
      SwOkX aag (xspXfer σ p e d badge) ∧ XsdSwSc aag (xspXfer σ p e d badge) := by
    intro σ h
    obtain ⟨q, hq⟩ := h.ep
    obtain ⟨c, n, hsc, hcp⟩ := h.ctx
    obtain ⟨pd, xs, xr, hks, hkr, -⟩ := h.xfer
    have ha := (xsp_prefix_facts h.toXspRecvHead badge).2.2.2
    obtain ⟨x2, hx2, -, hnone⟩ := ha.dest
    have pe : p ≠ e := fun c => by rw [c, hq] at hks; simp at hks
    have sd : sc ≠ d := fun c => by rw [c, hkr] at hsc; cases hsc
    have se : sc ≠ e := fun c => by rw [c, hq] at hsc; cases hsc
    refine ⟨c, n, xs, x2, (ha.rest sc sd se).trans hsc, hcp, (ha.rest p pd pe).trans hks, h.owns xs hks, hx2, pd,
      h.dcur, h.swok, fun r z sc' hr hk hz => ?_⟩
    by_cases rd : r = d
    · rw [rd, hx2] at hk
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hk
      rw [← hk, hnone] at hz; cases hz
    by_cases re : r = e
    · have : (xspXfer σ p e d badge).kheap e = (xspDeq σ e d).kheap e := by
        unfold xspXfer; rw [updK_kheap, Function.update_of_ne (re ▸ rd)]
      rw [re, this] at hk
      unfold xspDeq at hk
      rw [updK_kheap, Function.update_self] at hk
      cases hk
    rw [ha.rest r rd re] at hk
    exact h.swsc r z sc' hr hk hz
  obtain ⟨c, n, xs, x2, k1, kc, k2, ko, k3, pd, dc, sw, swsc⟩ := facts s hs
  obtain ⟨c', n', xs', x2', k1', kc', k2', ko', k3', -, dc', sw', swsc'⟩ := facts t ht
  generalize xspXfer s p e d badge = u at *
  generalize xspXfer t p e d badge = v at *
  have g : ∀ (σ : State DetExt) (z : Tcb), σ.kheap p = some (.tcb z) → z.tcbSchedContext = some sc →
      xsdTail p d σ = xsdAfter sc d σ := fun σ z h hz => by
    have e : getTcbObjRef (Z := DetExt) Tcb.tcbSchedContext p σ = ({(some sc, σ)}, False) := by
      rw [← hz]; exact threadGet_eq _ h
    unfold xsdTail xsdAfter
    rw [nd_bind_one e]
    rfl
  rw [g u xs k2 ko] at hx
  rw [g v xs' k2' ko'] at hy
  exact xsd_after_rr aag l w.1 w.2 sw swsc sw' swsc' hp hd hscr k1 k1' kc kc' k2 k2' k3 k3' pd dc dc' hx hy

end

end Fl4Proofs.P4
