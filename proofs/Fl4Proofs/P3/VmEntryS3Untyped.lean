/-
The Untyped decoder's shared start facts. The region-read proofs use the
shared restart and the same heap/dead-set ghosts. No native state embedding
or additional platform premises are needed.

The RAM/device spec-side invariants are SpecUtZ, DevRangeS, GpmOutV and
UtInv''. Carry them through the actual successful budget outcome. The
refill-readiness and queue facts come from OffReady and the same outcome.
-/
import Fl4Proofs.P3.VmKEntry
import Fl4Proofs.P3.UnrefDbg
import Fl4Proofs.P3.UnrefBnd
import Fl4Proofs.P3.VsNamedJ
import Fl4Proofs.P3.XTopJointKEntryU14
import Fl4Proofs.P3.XTopJointKEntry35E

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched
open Fl4Proofs.P3.SInvR.G5

noncomputable section

section
variable {S A : Type} {st : machine.Store S} [L : P1.LawfulStore st]
variable {arI : machine.Arch A} {AR : A → Fl4Spec.Cr3 → Prop}
variable {Z : XSets} {H : P1.Heap} {Cs Ac D : Set U64} {Lst : U64 → List U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

/-- **A dead reply is free**: on no call stack, with null links (`DeadP`'s `rTcb`,
`IpcRel.reply`, `RFree`). -/
private theorem JAtZB.replyDead (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {y : U64} (hy : y ∈ Z.R) (hyD : y ∈ D) :
    Detached Z.C Lst y ∧ L.mem s (P1.rNextA y) = 0#u64 ∧ L.mem s (P1.rPrevA y) = 0#u64 := by
  have hH : H y = some .reply := J.zH.2.2.1 y hy
  have d : L.mem s (P1.rTcbA y) = 0#u64 := (J.jcov.dead y hyD).2.2.2.1 hH
  obtain ⟨x, hk, hx⟩ := J.xtop.ipc.reply y hy
  have hn : x.replyTcb = none := by
    rw [hx]; show optRef (L.mem s (P1.rTcbA y)) = none; rw [d]; exact optRef_zero
  exact J.rfree y hy ⟨x, hk, hn⟩

/-- A reply of `Z.R` is even (5-bit aligned in `H`). -/
private theorem JAtZB.replyEven (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {y : U64} (hy : y ∈ Z.R) :
    y.val % 2 = 0 := by
  have := J.kern.heap.align y _ (J.zH.2.2.1 y hy)
  simp only [P1.HKind.bits] at this
  omega

/-- The masked link of a reply: zero, or a live reply. -/
private theorem JAtZB.keptMasked (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {Rg : U64 → Prop}
    (hD : ∀ q k, H q = some k → Rg q → q ∈ D) {x : U64}
    (hx : x = 0#u64 ∨ (x ∈ Z.R ∧ x ∉ D)) : P1.KeptRef H Rg (x &&& ~~~1#u64) := by
  rcases hx with rfl | ⟨hxR, hxD⟩
  · rw [P1.zero_or_masked]; intro h; exact absurd J.kern.h0 h
  · rw [and_not1 x (J.replyEven hxR)]
    intro hH hr
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hH
    exact hxD (hD x k hk hr)

/-- A reply on a call stack is live. -/
private theorem JAtZB.stackLive (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {sc : U64} (hsc : sc ∈ Z.C)
    {y : U64} (hy : y ∈ Lst sc) : y ∈ Z.R ∧ y ∉ D := by
  have hyR := (J.call.stack sc hsc).2.1 y hy
  exact ⟨hyR, fun hyD => (J.replyDead hyR hyD).1 sc hsc hy⟩

/-- **(a) at every `JAtZB` state**, at every region (any `Rg`) whose `H` objects are
all dead (module docstring). -/
private theorem JAtZB.keptA (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) {Rg : U64 → Prop}
    (hD : ∀ q k, H q = some k → Rg q → q ∈ D) : KeptRefsA (L := L) H Rg s := by
  have h0 := J.kern.h0
  have hk0 : ∀ x : U64, x = 0#u64 → P1.KeptRef H Rg x := fun x e h => by subst e; exact absurd h0 h
  have hlive : ∀ x : U64, (H x ≠ none → x ∉ D) → P1.KeptRef H Rg x := fun x h hH hr => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hH
    exact h hH (hD x k hk hr)
  have hr0 : ∀ r ∈ P1.Heap.replies H, r ≠ 0#u64 := fun r hr e => by
    subst e; have : H 0#u64 = some .reply := hr; rw [h0] at this; cases this
  obtain ⟨Q, R, hc, hs⟩ := J.xtop.fin.1.1.1.lists
  refine ⟨fun r hr _ hhb => ?_, fun r hr _ => ?_, fun c hc' _ => ?_, fun t ht _ => ?_, fun c hc' _ => ?_⟩
  · -- a reply's next link
    have hrR : r ∈ Z.R := J.hset.2.2 r hr
    by_cases hon : ∃ sc ∈ Z.C, r ∈ Lst sc
    · obtain ⟨sc, hsc, hm⟩ := hon
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
      have hW := ((J.call.stack sc hsc).2.2.2.2 i hi).2
      rw [e] at hW
      rw [hW] at hhb ⊢
      cases i with
      | zero => rw [headBit_or1] at hhb; cases hhb
      | succ j =>
        have hj : j < (Lst sc).length := by omega
        show P1.KeptRef H Rg ((Lst sc).getD j 0#u64 &&& ~~~1#u64)
        rw [List.getD_eq_getElem _ _ hj]
        exact J.keptMasked hD (Or.inr (J.stackLive hsc (List.getElem_mem hj)))
    · have hdet : Detached Z.C Lst r := fun sc hsc hm => hon ⟨sc, hsc, hm⟩
      obtain ⟨-, hn, -⟩ := J.call.det r hrR hdet
      refine J.keptMasked hD ?_
      by_cases hz : L.mem s (P1.rNextA r) = 0#u64
      · exact Or.inl hz
      · obtain ⟨hR, -, hb⟩ := hn hz
        exact Or.inr ⟨hR, fun hd => hr0 r hr (by rw [← hb]; exact (J.replyDead hR hd).2.2)⟩
  · -- a reply's previous link
    have hrR : r ∈ Z.R := J.hset.2.2 r hr
    by_cases hon : ∃ sc ∈ Z.C, r ∈ Lst sc
    · obtain ⟨sc, hsc, hm⟩ := hon
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
      have hW := ((J.call.stack sc hsc).2.2.2.2 i hi).1
      rw [e] at hW
      rw [hW]
      refine J.keptMasked hD ?_
      by_cases hj : i + 1 < (Lst sc).length
      · rw [List.getD_eq_getElem _ _ hj]
        exact Or.inr (J.stackLive hsc (List.getElem_mem hj))
      · left; rw [List.getD_eq_default _ _ (by omega)]
    · have hdet : Detached Z.C Lst r := fun sc hsc hm => hon ⟨sc, hsc, hm⟩
      obtain ⟨-, -, hp⟩ := J.call.det r hrR hdet
      refine J.keptMasked hD ?_
      by_cases hz : L.mem s (P1.rPrevA r) = 0#u64
      · exact Or.inl hz
      · obtain ⟨hR, -, hb⟩ := hp hz
        exact Or.inr ⟨hR, fun hd => hr0 r hr (by rw [← hb]; exact (J.replyDead hR hd).2.1)⟩
  · -- an SC's reply head
    obtain ⟨z, hz⟩ := hc'
    have hcC : c ∈ Z.C := J.hscC c z hz
    have hW := (J.call.stack c hcC).2.2.2.1
    rw [hW]
    cases hL : Lst c with
    | nil => exact hk0 _ rfl
    | cons y ys =>
      have hy : y ∈ Lst c := by rw [hL]; exact List.mem_cons_self
      obtain ⟨hyR, hyD⟩ := J.stackLive hcC hy
      exact hlive _ fun _ => hyD
  · -- a TCB's yield-to link
    have htT : t ∈ Z.T := by rw [J.tcbs_eq.1]; exact ht
    by_cases hz : L.mem s (P1.yieldA t) = 0#u64
    · exact hk0 _ hz
    obtain ⟨hyC, y, n, hky, hyf⟩ := J.yld.toSc t htT hz
    refine hlive _ fun _ hd => ?_
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have hH := (hJ.sc _ y n (J.c0 _ hyC) hky).2
    have d := ((J.jcov.dead _ hd).2.2.2.2 _ hH).2.2.2
    obtain ⟨y0, n0, hk0', hx⟩ := hs.scs _ hyC
    rw [hky] at hk0'; cases hk0'
    have : y.scYieldFrom = none := by
      rw [hx.yieldFrom, ← scYieldFromA_eq, d]; exact optRef_zero
    rw [hyf] at this; cases this
  · -- an SC's yield-from link
    obtain ⟨z, hz⟩ := hc'
    have hcC : c ∈ Z.C := J.hscC c z hz
    by_cases hw : L.mem s (P1.scYieldFromA c) = 0#u64
    · exact hk0 _ hw
    obtain ⟨y, n, hky, hx⟩ := hs.scs c hcC
    have hyf : y.scYieldFrom = some (L.mem s (P1.scYieldFromA c)).bv := by
      rw [hx.yieldFrom, ← scYieldFromA_eq]; exact Notif.optRef_ne hw
    obtain ⟨t, htT, htb, hyt⟩ := J.yld.frm c hcC y n hky _ hyf
    have et : t = L.mem s (P1.scYieldFromA c) := P1.eq_of_bv htb
    refine hlive _ fun _ hd => ?_
    rw [← et] at hd
    have d := ((J.jcov.dead t hd).1 (J.zH.1 t htT)).2.2.2.2.2
    rw [hyt] at d
    exact J.c0 c hcC d

/-- **(b), carried form, at any `JAtZB` state** (module docstring). -/
private theorem JAtZB.keptBW (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) : KeptRefsBAll (L := L) H D s := by
  have h0 := J.kern.h0
  have hE := J.blk.2.2.1.2.2
  have nz : ∀ q, H q ≠ none → q ≠ 0#u64 := fun q hq e => hq (by rw [e]; exact h0)
  refine ⟨fun t ht hw hD => ?_, fun c hc hw hD => ?_, fun n hn hw hD => ?_⟩
  · -- a TCB's bound notification
    have hw0 : L.mem s (P1.boundA t) ≠ 0#u64 := fun e => hw (by rw [e]; exact h0)
    have hwN : L.mem s (P1.boundA t) ∈ P1.Heap.ntfns H := hE.bnd t ht hw0
    have tb : L.mem s (P1.ntfnBtA (L.mem s (P1.boundA t))) = t := hE.bs.tb t ht hw0
    have d : L.mem s (Notif.nBoundA (L.mem s (P1.boundA t))) = 0#u64 := ((J.jcov.dead _ hD).2.2.1 hwN).2.1
    have e : t = 0#u64 := tb.symm.trans d
    exact nz t (by rw [show H t = some .tcb from ht]; simp) e
  · -- an SC's notification
    have hw0 : L.mem s (P1.scNtfnA c) ≠ 0#u64 := fun e => hw (by rw [e]; exact h0)
    have hwN : L.mem s (P1.scNtfnA c) ∈ P1.Heap.ntfns H := hE.scn c hc hw0
    obtain ⟨z, hz⟩ := id hc
    have hc0 : c ≠ 0#u64 := nz c (by rw [hz]; simp)
    have sn : L.mem s (P1.ntfnScA (L.mem s (P1.scNtfnA c))) = c := hE.bs.sn c hc hc0 hw0
    have d : L.mem s (Notif.nScA (L.mem s (P1.scNtfnA c))) = 0#u64 := ((J.jcov.dead _ hD).2.2.1 hwN).2.2
    exact hc0 (sn.symm.trans d)
  · -- a notification's bound TCB
    have hw0 : L.mem s (P1.ntfnBtA n) ≠ 0#u64 := fun e => hw (by rw [e]; exact h0)
    have hwT : L.mem s (P1.ntfnBtA n) ∈ P1.Heap.tcbs H := (hE.ntb n hn).ne0 hw0
    have hwZ : L.mem s (P1.ntfnBtA n) ∈ Z.T := by rw [J.tcbs_eq.1]; exact hwT
    have nt : L.mem s (P1.boundA (L.mem s (P1.ntfnBtA n))) = n := hE.bs.nt n hn hw0
    have d : L.mem s (Endp.tBoundA (L.mem s (P1.ntfnBtA n))) = 0#u64 :=
      ((J.jcov.dead _ hD).1 (J.zH.1 _ hwZ)).2.2.1
    exact nz n (by rw [show H n = some .ntfn from hn]; simp) (nt.symm.trans d)

/-- **(c), carried form, at any `JAtZB` state** (module docstring). -/
private theorem JAtZB.keptCW (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) : DbgKeptCAll (L := L) H Cs D s := by
  obtain ⟨lst, hW⟩ := J.live.2.1
  have h0 : H 0#u64 = none := J.kern.h0
  have hnl : ∀ c ∈ Cs, ∀ x ∈ lst c, x ∉ D := fun c hc x hx hxD => by
    have hxT : H x = some .tcb := (hW.mem c hc x hx).1
    obtain ⟨d1, d2, -⟩ := J.jcov.dx x hxD hxT
    exact hW.notMem_of_off d1 d2 c hc hx
  have kr : ∀ c ∈ Cs, ∀ w : U64, (w = 0#u64 ∨ w ∈ lst c) → P1.KeptRef H (· ∈ D) w := by
    intro c hc w hw hH hD
    rcases hw with rfl | hw
    · exact hH h0
    · exact hnl c hc w hw hD
  refine ⟨fun y hy => ?_, fun c hc => ?_⟩
  · by_cases hl : ∃ c ∈ Cs, y ∈ lst c
    · obtain ⟨c, hc, hyc⟩ := hl
      refine ⟨kr c hc _ ?_, kr c hc _ ?_⟩
      · rw [hW.next c hc y hyc]; exact nextIn_zero_or_mem _ _
      · rw [hW.prev c hc y hyc]
        rcases prevA_zero_or_mem (lst c) 0#u64 y with h | h | h
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
    · have hn : ∀ c ∈ Cs, y ∉ lst c := fun c hc hyc => hl ⟨c, hc, hyc⟩
      obtain ⟨e1, e2⟩ := hW.off y hy hn
      exact ⟨fun hH _ => hH (by rw [e1]; exact h0), fun hH _ => hH (by rw [e2]; exact h0)⟩
  · refine kr c hc _ ?_
    have e : L.mem s (L.nodeAt s c layout.node.DEBUG_TCBS) = (lst c).headD 0#u64 := hW.head c hc
    rw [e]; exact headD_zero_or_mem _

/-- No kept object links into the selected retype range after restart when
every heap object in the range is dead. The restart fixes the heap and dead
set ghosts, so each of the four reference classes is derived there. -/
theorem JAtZB.regionUnrefAt
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hni : Entered σ) :
    RegionUnrefAt (L := L) H Cs D s := by
  intro s1 hs1 lo hi hD
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_eq s
  obtain ⟨hcur, x, hk, hrun⟩ := J.curRunnable hni hct
  have htcb := (J.xtop.curTcb hcur).1
  obtain ⟨Lst', J1, _⟩ := J.restartJB hcur hk htcb hrun hs1
  have hDead : DeadUnarmed (L := L) H D s1 := fun q hq hH => (J1.jcov.dx q hq hH).2.2
  obtain ⟨⟨_, _, h0⟩, _, hX, _, _⟩ := J1.blk
  have hTimer := timerKeptDAll_of J1.kern.h0 h0.tcbs hX.2.2.tm hX.2.2.rb hDead
  exact ⟨keptRefsP3_iff.2 ⟨J1.keptA hD, J1.keptBW.region hD⟩,
    dbgTimerKept_iff.2 ⟨J1.keptCW.region hD, hTimer.region hD⟩⟩

/-- Native joint states use the same shared region proof. -/
theorem JAtZ.regionUnrefFromBase (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hni : Entered σ) : RegionUnrefAt (L := L) H Cs D s :=
  J.toB.regionUnrefAt hni

/-- **(F1) C17 / C23 / C24 vsReach at a `JAtZB` state with `VsNamed`**: every
table reached from the `NeedR` roots misses a childless untyped cap's region
(module docstring). -/
private theorem JAtZB.vsReachMiss (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hN : Vs.VsNamed Z.th (L.mem s) (L.ksb s)) {x p sb fi : U64} {dv : Bool} (hx : x ∈ Z.G.chains.flatten)
    (hcx : capV (L.mem s) x = .Untyped p sb fi dv) (hnd : ∀ y, ¬ Mdb.Desc Z.G.par y x) :
    Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s) (L.ksb s)
      (Vs.NeedR Z.th (L.mem s) 5) (Vs.NeedR Z.th (L.mem s) 4) (Vs.NeedR Z.th (L.mem s) 3)
      (Vs.NeedR Z.th (L.mem s) 2) (Vs.NeedR Z.th (L.mem s) 1) := by
  have hca : capAt (L.mem s) x = ok (.Untyped p sb fi dv) := by rw [capAt_capV, hcx]
  have hsb : sb.val < 64 := capAt_untyped_inv hca
  have hrx := J.ut.reg x hx (by rw [hcx]; exact physF_ut _ _ _ _)
  rw [hcx] at hrx
  obtain ⟨-, -, hfit⟩ := ut_range hsb hrx
  intro k q hR
  have hy : ∃ y, IsSlot Z.th y ∧ Vs.VKey (capV (L.mem s) y) = some (k, q) := by
    rcases hR.split hN J.vsc with ⟨y, hy, hn⟩ | ⟨a, v, hw⟩
    · exact ⟨y, hy, (Vs.vkey_vneed hn).1⟩
    · obtain ⟨y, hy, hk, -⟩ := hN.named _ _ _ _ hw
      exact ⟨y, hy, hk⟩
  obtain ⟨y, hy, hk⟩ := hy
  obtain ⟨hp, hs, hph, hnu⟩ := Vs.vkey_tab hk
  exact J.tabOff hsb hfit hx hcx hnd hy hp hs hph hnu

/-- **(F1) The premise shape: C17 / C23 / C24 vsReach at the caller's restart
state** (`JUtPath.vsReach`, `JUtPathM(U16).vsReach`, `JDevPath.vsReach` with
`x = cslotAddr sl`): `set_thread_state Restart` keeps the slots and the `VObj`
words (`restart_top`), so a reach at `s1` is one at `s` (`VsReach.frame`). -/
theorem JAtZB.vsReachMissRestart (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hN : Vs.VsNamed Z.th (L.mem s) (L.ksb s)) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) {x p sb fi : U64} {dv : Bool} (hx : x ∈ Z.G.chains.flatten)
    (hcx : capV (L.mem s) x = .Untyped p sb fi dv) (hnd : ∀ y, ¬ Mdb.Desc Z.G.par y x) :
    ∀ s1, sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1) := by
  intro s1 hs1
  obtain ⟨hcur, x0, hk, hrun⟩ := J.curRunnable hni hct
  have hF := J.xtop.fin
  have h := Vs.restart_top s a σ ct x0 hF.1 hF.2.1 hcur.symm hk hrun
  rw [hs1, WP.spec_ok] at h
  obtain ⟨-, -, -, hks, hmV⟩ := h
  have hSS : SlotsSame Z.th (L.mem s) (L.mem s1) := slotsSame_of_vobj J.xtop.rel.1 hmV
  have hc : ∀ y, IsSlot Z.th y → capV (L.mem s1) y = capV (L.mem s) y := fun y hy => hSS.capV hy
  obtain ⟨hWt, hWp⟩ := Vs.walk_of_vobj hF.1.2.vs hF.1.2.pt hmV
  intro k q hR
  rw [hks] at hR
  simp only [Vs.NeedR.congr hc] at hR
  have hN' := J.vsc.needR
  exact J.vsReachMiss hN hx hcx hnd k q
    (hR.frame hF.2.1 hF.2.2.1 hF.2.2.2.1 hWt hWp hN'.1 hN'.2.1 hN'.2.2.1 hN'.2.2.2.1 hN'.2.2.2.2)

/-- The exact childless range of the selected Untyped slot misses every
native table reached from the VSpace roots after the caller's restart. -/
theorem JAtZB.vsReachSelected [VxE Z]
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct)
    {sl : Fl4Spec.CslotPtr} (hsl : AbsSlot Z.th sl) {p sb fi : U64} {dev : Bool}
    (hc : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped p sb fi dev))
    (hnd : ∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr sl)) {s1 : S}
    (hs1 : sched.set_thread_state st s ct sched.TS_RESTART = ok s1) :
    Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
      (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4)
      (Vs.NeedR Z.th (L.mem s1) 3) (Vs.NeedR Z.th (L.mem s1) 2)
      (Vs.NeedR Z.th (L.mem s1) 1) := by
  have hx := ((J.xtop.rel.2.1.2.2.1.members _).2 ⟨hsl.isSlot, _, hc, by intro h; cases h⟩)
  exact J.vsReachMissRestart (J.carry.vsNamed (VxE.eq (Z := Z))) hni hct hx (capV_of_capAt hc) hnd s1 hs1

/-- Native joint states use the shared restart and VSpace frame. -/
theorem JAtZ.vsReachRestartFromBase
    (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hN : Vs.VsNamed Z.th (L.mem s) (L.ksb s)) (hni : Entered σ) {ct : U64}
    (hct : sched.cur_thread st s = ok ct) {x p sb fi : U64} {dv : Bool} (hx : x ∈ Z.G.chains.flatten)
    (hcx : capV (L.mem s) x = .Untyped p sb fi dv) (hnd : ∀ y, ¬ Mdb.Desc Z.G.par y x) :
    ∀ s1, sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1) :=
  J.toB.vsReachMissRestart hN hni hct hx hcx hnd

/-- RAM Untyped regions miss the kernel node block. -/
theorem JAtZB.utNodesOfJoint
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) : UtNodesJ (L.mem s) Z.G (L.ksb s) :=
  utNodesJ_of_ks J.jcov.ks

/-- **`UtZero` from the spec's `SpecUtZ`** (INV-PLAN E17): an MDB slot's
non-device untyped cap is the spec's `untypedCap false p sb fi` there. -/
theorem JAtZB.utZeroOfSpec (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hS : SpecUtZ σ) :
    UtZero (L.mem s) Z.G σ := by
  intro x hx p sb fi hc w h1 h2
  have hR := J.xtop.rel.2.1.1
  have hM := J.xtop.rel.2.1.2.2.1
  obtain ⟨ysl, hys, rfl⟩ := ((hM.members _).1 hx).1.abs
  obtain ⟨c, ac, hc', hca, hg⟩ := hR.abs_cap hys
  rw [capV_of_capAt hc'] at hc; subst hc
  rw [hca.abs] at hg
  have hcap := (SInvU.getCap_capAt (x := (_, σ)) (by rw [hg]; exact Set.mem_singleton _)).2
  exact hS ysl p.bv sb.val fi.val hcap w h1 h2

/-- **The bridge** (module docstring): `DevFreeT` from the spec's `DevRangeS` at a `JAtZB` state. -/
theorem JAtZB.devFreeOfSpec {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hD : SInvDV.DevRangeS σ) : DevFreeT (L.mem s) Z.G σ := by
  intro x hx p sb fi d hc hP o ko ho
  obtain ⟨hd, -⟩ := hP
  subst hd
  obtain ⟨sl0, hA0, rfl⟩ := ((J.xtop.rel.2.1.2.2.1.members x).1 hx).1.abs
  obtain ⟨c0, ac0, hc0, hca0, hg0⟩ := J.xtop.rel.2.1.1.abs_cap hA0
  rw [capAt_capV, hc] at hc0; cases eq_of_ok_eq hc0
  rw [hca0.abs] at hg0
  have ha0 := (getCap_set_iff σ sl0.1 sl0.2 _).1 (congrArg Prod.fst hg0)
  have h := hD sl0.1 sl0.2 p.bv sb.val fi.val ha0 o ko ho
  unfold SInvDV.InUsed at h
  simp only [UScalar.bv_toNat] at h
  omega

/-- **C27 at a `JAtZB` state from the spec fact** (module docstring). -/
theorem JAtZB.devGpmOfSpec {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
    {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit}
    (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (hI : SInvGp.GpmOutV σ) (hU : SInvU.UtInv'' σ) :
    DevGpm (L.mem s) Z.G σ := by
  intro x hx p sb fi hcv hr
  have hM := J.xtop.rel.2.1.2.2.1
  obtain ⟨sl, hAs, rfl⟩ := ((hM.members x).1 hx).1.abs
  obtain ⟨c0, ac0, hc0, hca0, hg0⟩ := J.xtop.rel.2.1.1.abs_cap hAs
  rw [capAt_capV, hcv] at hc0; cases eq_of_ok_eq hc0
  rw [hca0.abs] at hg0
  have ha0 := (getCap_set_iff σ sl.1 sl.2 _).1 (congrArg Prod.fst hg0)
  have hsc : (SInvU.uV σ).2.1 sl = some (absCap (.Untyped p sb fi true)) := by
    show SInvU.capAt σ sl = _; rw [SInv.vfh_capAt]; exact ha0
  obtain ⟨hn, hal, -⟩ := utWf_of hU sl true p.bv sb.val fi.val hsc
  have hn' : sb.val < 64 := by simp [Fl4Spec.untypedMaxBits] at hn; omega
  refine hI (default : Fl4Spec.Irq) sl _ hsc ?_
  show σ.archState.x64GlobalPml4 ∈ SInvU.delR p.bv sb.val
  exact (SInvU.mem_delR_iff hn' (fit_of_align hn' hal) _).2 hr

/-- The RAM-zero bridge also applies to native states. -/
theorem JAtZ.utZeroOfSpec (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ) (h : SpecUtZ σ) :
    UtZero (L.mem s) Z.G σ := J.toB.utZeroOfSpec h

/-- The device-range bridge also applies to native states. -/
theorem JAtZ.devFreeOfSpec (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (h : SInvDV.DevRangeS σ) : DevFreeT (L.mem s) Z.G σ :=
  J.toB.devFreeOfSpec h

/-- The global-PML4 bridge also applies to native states. -/
theorem JAtZ.devGpmOfSpec (J : JAtZ (L := L) arI AR Z H Cs Ac Lst D s a σ)
    (hI : SInvGp.GpmOutV σ) (hU : SInvU.UtInv'' σ) : DevGpm (L.mem s) Z.G σ :=
  J.toB.devGpmOfSpec hI hU

end

section
variable {σ σb : Fl4Spec.State Unit}

/-- A passing budget keeps the device Untyped global-PML4 exclusion and the
Untyped view's well-formedness. [J] Only these entry projections are needed. -/
theorem BudgetAt.gpmOutAndUtInv (h : BudgetAt σ σb true)
    (hI : SInvGp.GpmOutV σ) (hU : SInvU.UtInv'' σ) :
    SInvGp.GpmOutV σb ∧ SInvU.UtInv'' σb := by
  obtain ⟨σ0, h0, hb⟩ := h
  have hv : SInvU.uV σb = SInvU.uV σ := (SInvGp.budget_view hb).trans (SInvGp.fip_view h0)
  have hg := (SInvGp.budget_gpm (y := (true, σb)) hb).trans (SInvGp.fip_gpm h0)
  refine ⟨?_, ?_⟩
  · unfold SInvGp.GpmOutV
    rw [hv, hg]
    exact hI
  · show SInvU.UtInv''V (SInvU.uV σb)
    rwa [hv]

/-- A passing budget keeps RAM Untyped zeroing. [J] The RAM-zero invariant
is used without the unrelated I/O-port or other spec premises. -/
theorem BudgetAt.utZeroSpec (h : BudgetAt σ σb true) (hnd : Fl4Spec.numDomains = 1)
    {x : Fl4Spec.Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hZ : SpecUtZ σ) : SpecUtZ σb := by
  obtain ⟨⟨σu, hu, ebu⟩, ek, _⟩ := BudgetAt.shape27 hnd hk h
  have ek' : σb.kheap = Function.update σ.kheap σ.curThread
      (some (.tcb (setReg x .faultIP (x.tcbArch.tcbContext.userRegs .nextIP - 2)))) := ek
  rw [Sched.updateTimeStamp_eq' hnd
    (doMachineOp_single (getCurrentTime_eq (faultIPSt σ σ.curThread x).machineState))] at hu
  have e := congrArg Prod.snd (Set.mem_singleton_iff.1 hu)
  dsimp only at e
  have hm : σb.machineState.underlyingMemory = σ.machineState.underlyingMemory := by
    rw [ebu, e]
    rfl
  intro sl p sz fi hc b hlo hhi
  rw [hm]
  exact hZ sl p sz fi (by rw [← capAt_updTcb hk (by rfl) ek']; exact hc) b hlo hhi

/-- Entry readiness propagates through the actual passing budget. [J] These
facts allow CNode and Untyped to form their restart or preemption conditions. -/
theorem BudgetAt.dispatchReadiness (h : BudgetAt σ σb true) (hnd : Fl4Spec.numDomains = 1)
    {x : Fl4Spec.Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (hni : Entered σ)
    (hVM : ValidMachineTime σ) (hOff : OffReady σ) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p) :
    Entered σb ∧ ValidMachineTime σb ∧ OffReady σb ∧ (∀ d p, σb.curThread ∉ σb.readyQueues d p) := by
  obtain ⟨⟨σu, hu, ebu⟩, _, hcur, _, _, hq⟩ := BudgetAt.shape27 hnd hk h
  have hOb : OffReady σb := by
    rw [ebu]
    exact SInvO.offReady_updateTimeStamp (σ := faultIPSt σ σ.curThread x) hVM
      (SInvR.G4.offReady_faultIPSt (t := σ.curThread) (x := x) hOff) hu
  exact ⟨h.entered hnd hk hni, h.vmt hnd, hOb, fun d p => by rw [hcur, hq]; exact hnq d p⟩

end

end

end Fl4Proofs.P3
