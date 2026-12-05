/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the nested timeout send of a Reply, handler endpoint with a waiting
receiver**, at the record (shared by the live and the faulted Reply arm).

The Reply's SC tail takes the timeout send of the woken caller `t` from the mid-Reply state (`ReplyTmoMidA`, the
facts `do_reply_transfer_keepTA` / `_keepFTA` hand over). **`JStage3A.replyTmoRecvA`** runs it by kernel entry 2's
`handle_timeout_recvBA` and rebuilds the record from the Reply's pre-state (`J`, at `s1` / `σ1`) by
`JStage3A.of_ipcStepUXA`: the spec step `σ1 → σ4 → σ4 with the timeout fault → τ` is one `SIKXA` (movers `t` and the
receiver `d`), the write set is the Reply's (`IpcFpA ∨ RepWA`) with the nested send's (mapped back to the pre-state)
and `t`'s fault words. The P1 parts of the record (`BXI`, `SysL`, `SymL`, `UserOK`, J7) are the caller's
(`ReplyTmoOutA`).

* `ReplyTmoOutA`: the outcome (the record at the reached state, given the P1 parts).
* `inUserFrame_sikxA`, `ntfnWaitMA_compA`: the user frames across `SIKXA`; `NtfnWaitKeepMA` composed.

Named premises: [P] `hmax`, `htu`, `hconv` (`handle_timeout_recvBA`'s), `hCs`, `one` (`numNodes = 1`). Case
selectors: the handler cap (`hslot`, `hcap`, `hgc`, `he`) and a receiver waiting on its endpoint (`hk`). Inputs from the
arm: `M` (the mid state), `wk` (the Reply's notification waiters kept), `hrt` (reply-object thread words kept but the
caller's). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyTmoMidA
import Fl4ProofsA64.P3.Stage3ReplyTmoFootA
import Fl4ProofsA64.P3.Stage3SikxAlgA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)

/-- **The outcome of the nested timeout send**: the record at the reached state, given its P1 parts. -/
def ReplyTmoOutA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Word)) (κ : U64 → U64) (n : Nat) (nA : U64) (m : McState)
    (a : A) (s' : S) (a' : A) (σ' : State Unit) : Prop :=
  a' = a ∧ ∃ Q Rl stack', ∀ (_ : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (_ : SysL st H Z.Cs OS ia ie s') (_ : SymL st H Z.Cs s')
    (_ : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s') (_ : J7A st (J7R2A st ar nA) Z H OS s' σ' m),
    JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a σ' m

end

section
variable {i : ObjRef} {M N : ObjRef → Prop} {don : Bool}

/-- The user frames across `SIKXA`. -/
theorem inUserFrame_sikxA {σ σ' : State Unit} (K : SIKXA i M N don σ σ') {a : Word} (h : inUserFrame a σ) :
    inUserFrame a σ' := by
  obtain ⟨sz, hsz⟩ := h
  refine ⟨sz, ?_⟩
  rcases K.obj (a &&& ~~~(mask (pageBitsForSize sz))) with o | ⟨x, y, e1, -, -⟩
  · rw [hsz] at o
    generalize eb : σ'.kheap _ = b at o
    cases o
    rfl
  · rw [hsz] at e1; cases e1

end

theorem ntfnWaitMA_compA {M M' : ObjRef → Prop} {T N : Set U64} {m1 m2 m3 : U64 → U64}
    (h1 : NtfnWaitKeepMA M T N m1 m2) (h2 : NtfnWaitKeepA T N m2 m3) (hM : ∀ p, M p → M' p) :
    NtfnWaitKeepMA M' T N m1 m3 := by
  intro y hy hn hN
  obtain ⟨a1, b1, c1⟩ := h1 y hy (fun c => hn (hM _ c)) hN
  obtain ⟨a2, b2, c2⟩ := h2 y hy (by rw [a1]; exact hN)
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s1 : S} {a : A} {σ1 : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The nested timeout send to a waiting receiver, at the record** (module docstring). -/
theorem JStage3A.replyTmoRecvA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s1 a σ1 m)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (one : fl4A64Platform.numNodes = 1)
    (hsw : ∀ u, σ1.schedulerAction ≠ .switchThread u)
    (hcurR : ∀ z, σ1.kheap σ1.curThread = some (.tcb z) → runnable z.tcbState = true)
    {t : U64} (ht : t ∈ Z.T) (hcur : specPtr t ≠ σ1.curThread)
    (hidle : ∀ c < fl4A64Platform.numNodes, specPtr t ≠ m.idleThreadOf c)
    {xt0 : Tcb} {rr : ObjRef} (hkt0 : σ1.kheap (specPtr t) = some (.tcb xt0))
    (hst0 : xt0.tcbState = .blockedOnReply rr)
    {σ0 : State Unit} {Wn : U64 → Prop} {s4 : S} {σ4 : State Unit} {Q : U64 → U64 → List U64}
    {R' : U64 → List U64} {stack' : U64 → List U64} {x : Tcb}
    (MD : ReplyTmoMidA st Z m κ E Rp Bf s1 σ1 σ0 t Wn s4 σ4 Q R' stack' x)
    (wk : NtfnWaitKeepMA (· = specPtr t) Z.T N (L.mem s1) (L.mem s4))
    (hrt : ∀ q ∈ Rp, L.mem s4 (Endp.rTcbA q) ≠ L.mem s1 (Endp.rTcbA q) → L.mem s1 (Endp.rTcbA q) = t)
    {sc : U64} {y : SchedContext} {k : Nat} (badge : U64) (hsc : L.mem s4 (scA t) = sc) (h0 : sc ≠ 0#u64)
    (hy : σ4.kheap (scNameA m sc) = some (.schedContext y k))
    {slot ep hbg : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s4 = ok (.Endpoint ep hbg sd rv g gr))
    (hgc : tcbCnodeMap x (tcbCnodeIndex 4) = some (.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr)))
    (he : ep ∈ E) {d : U64} {q : List ObjRef}
    (hk : σ4.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q)))) :
    faults.handle_timeout st ar s4 a t (.Timeout badge) ⦃ o => ∃ σ',
      ((), σ') ∈ (fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ4).1 ∧
      ReplyTmoOutA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ n nA m a o.1 o.2 σ' ∧
      Sched.RepEndA σ1 σ' ⦄ := by
  have HB := MD.sr
  have hx4 := MD.kx
  have K04 : SIKXA σ1.idleThread (· = specPtr t) (· = specPtr t) true σ1 σ4 := SIKXA.ofClr MD.keep MD.clr
  have fr4 := K04.frame
  have hcur4 : σ4.curThread = σ1.curThread := by rw [fr4]
  have hidle4 : σ4.idleThread = σ1.idleThread := by rw [fr4]
  have hσ0f : ∀ p, p ≠ specPtr t → σ0.kheap p = σ1.kheap p := fun p hp => by
    rcases MD.clr with e | ⟨z, -, e⟩
    · rw [e]
    · rw [e]; exact faultClrA_ne hp
  -- the caller `t`
  have hnI : specPtr t ≠ σ1.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi⟩ := J.sinv.idleTcb
    rw [← e, hkt0] at hxi; cases hxi; rw [hst0] at hsi; cases hsi
  have hidl : ∀ c < n, m.idleThreadOf c ≠ specPtr t := fun c hc e => by
    obtain ⟨xi, hxi, hsi⟩ := J.sidle.f3 c hc
    rw [e, hkt0] at hxi; cases hxi; rw [hst0] at hsi; cases hsi
  have hsc0 : L.mem s4 (scA t) ≠ 0#u64 := hsc ▸ h0
  obtain ⟨x0, hx0, hxs0⟩ := HB.sch.tcb t ht
  have ex0 : x0 = x := KernelObject.tcb.inj (Option.some.inj (hx0.symm.trans hx4))
  subst x0
  have hxs' : x.tcbSchedContext = some (scNameA m sc) := by
    rw [hxs0, hsc, optScA, if_neg h0]
    rfl
  have hNI : NotIdleScA m (scNameA m sc) := HB.inv.tcbScNotIdle _ x _ hx4 hxs' hidle
  have hname : scNameA m sc = specPtr sc := scNameA_eq_of_notIdle hNI
  have hxsc : x.tcbSchedContext = some (specPtr (L.mem s4 (scA t))) := by rw [hsc, ← hname]; exact hxs'
  have hky : σ4.kheap (specPtr (L.mem s4 (scA t))) = some (.schedContext y k) := by rw [hsc, ← hname]; exact hy
  have hRun : SndRunA σ4 (specPtr t) x :=
    ⟨MD.run, ⟨MD.nq, MD.nrel⟩, fun u e => (MD.nsw u e).2, by rw [hidle4]; exact hnI⟩
  have hD : DonA σ4 (specPtr t) x := by
    intro c hc
    rw [hxs'] at hc
    cases hc
    refine ⟨hNI.1, fun y' k' hy' => ?_⟩
    obtain ⟨z, j, hz, hb⟩ := HB.inv.back _ x _ hx4 hxs'
    rw [hy'] at hz; cases hz
    exact hb
  -- the write set of the Reply part and the relations at the mid state
  have wI : WritesIn st s1 s4 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) := MD.w.mono fun b h => by
    rcases h with h | h | ⟨q', hq, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · have h2 := replyNextPlaceA (Z := Z) J.iplaced.e hq
      have h3 := replyPrevPlaceA (Z := Z) J.iplaced.e hq
      refine Or.inr ⟨q', hq, ?_⟩
      rcases h with h | h <;> rw [h] <;> omega
  have tw4 := J.tw_ipcA wI
  have KN4 : IpcKeepNA σ1 σ4 := Fl4ProofsA64.P3.SIKXA.ipcKeepN K04
  have kb4 : L.ksb s4 = L.ksb s1 := MD.w.1
  have slotK : ∀ y', IsSlotA Z.th y' → capAtA (L.mem s4) y' = capAtA (L.mem s1) y' := by
    intro y' hy'
    have keep := slotWordsKeepA J.sr.toSchedSRN J.iplaced.e J.ipcPlace J.slotOffEwA MD.w
      (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot J.sr.toSchedSRN J.iplaced.e J.ipcPlace MD.w) _ hy'
    unfold capAtA
    rw [keep.1, keep.2]
  have hSt4 : StateRelA Z.th (L.mem s4) σ4 := by
    have h := J.j.1.st.congrA (mem' := L.mem s4) fun y' hy' => slotK y' (slotW_isSlot J.sr.place hy')
    refine ⟨fun p r hp => ?_, fun u hu => ?_⟩
    · obtain ⟨cs, h1, h2', h3⟩ := h.cnode p r hp
      refine ⟨cs, ?_, h2', h3⟩
      rcases K04.obj (specPtr p) with o | ⟨x', y', e1, -, -⟩
      · rw [h1] at o
        generalize eb : σ4.kheap _ = b at o
        cases o
        rfl
      · rw [h1] at e1; cases e1
    · obtain ⟨x1, h1, h2'⟩ := h.tcb u hu
      obtain ⟨y1, hy1, g⟩ := K04.tcbF h1
      exact ⟨y1, hy1, by rw [g.caps]; exact h2'⟩
  have hV4 : SlotsValidA Z.th (L.mem s4) := fun y' hy' => by rw [slotK y' hy']; exact J.j.1.cv y' hy'
  have at_ : ∀ u ∈ Z.T, ∃ x', σ1.kheap (specPtr u) = some (.tcb x') := fun u hu => by
    obtain ⟨x', hx', -⟩ := J.ntfn.tcb u hu
    exact ⟨x', hx'⟩
  have hC4 : BufCover st Z.T Bf s4 σ4 := by
    intro u hu y' b sb v hy' hb hl
    obtain ⟨x', hx'⟩ := at_ u hu
    obtain ⟨y0, hy0, -, hfr, hbuf, -, -⟩ := KN4.tcb _ _ hx'
    rw [hy'] at hy0
    cases hy0
    have hb0 : ipcBufOfA b x' = some sb := by
      unfold ipcBufOfA at hb ⊢
      rwa [hfr, hbuf] at hb
    have hib : IbSame (L := L) s1 s4 u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tw4 u hu _ (by simp) (by simp)
      · rw [sbWordA_eq]; exact tw4 u hu _ (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw4 u hu _ (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu x' b sb v hx' hb0 hl
  have hN4 : BufNativeA Z.T (L.mem s4) := by
    apply J.bufNative.frame
    intro u hu
    rw [sbWordA8_eq, sbWordA_eq]
    exact ⟨tw4 u hu _ (by simp) (by simp), tw4 u hu _ (by simp) (by simp)⟩
  have hM4 : McpRelA Z.T m (L.mem s4) σ4 :=
    J.mcp.congrA (fun u hu => ⟨tw4 u hu _ (by simp) (by simp), tw4 u hu _ (by simp) (by simp)⟩) fun u hu x' hx' => by
      obtain ⟨y', hy', -, -, -, hm, -, hf⟩ := KN4.tcb _ _ hx'
      exact ⟨y', hy', hm, hf⟩
  have ye : ∀ u ∈ Z.T, L.mem s4 (Fl4ProofsA64.P1.yieldA u) = L.mem s1 (Fl4ProofsA64.P1.yieldA u) := fun u hu => by
    unfold Fl4ProofsA64.P1.yieldA; exact tw4 u hu _ (by simp) (by simp)
  have hY4 : YieldRelA Z.T Z.C m (L.mem s4) σ4 := by
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hc y' k' h p hp => ?_⟩
    · obtain ⟨x', hx', e⟩ := J.yieldRel.tcb u hu
      obtain ⟨y', hy', -, -, -, -, hyt, -⟩ := KN4.tcb _ _ hx'
      exact ⟨y', hy', by rw [ye u hu, hyt]; exact e⟩
    · rw [ye u hu] at h ⊢
      obtain ⟨hC, y', k', hy', e⟩ := J.yieldRel.toSc u hu h
      obtain ⟨y'', k'', hy'', e'⟩ := KN4.scF _ _ _ hy'
      exact ⟨hC, y'', k'', hy'', e'.trans e⟩
    · obtain ⟨y0, k0, h0', e⟩ := KN4.scB _ _ _ h
      obtain ⟨u, hu, e1, e2⟩ := J.yieldRel.frm c hc y0 k0 h0' p (e ▸ hp)
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩
  -- the receiver `d`
  obtain ⟨-, xs, -, hq', hQ, hB⟩ := MD.ep.at_ep he hk
  have hdx : d ∈ xs := by
    have : specPtr d ∈ xs.map specPtr := by rw [← hq']; exact List.mem_cons_self
    obtain ⟨y', hy', e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy'
  have hd : d ∈ Z.T := hQ.mem d hdx
  have hdb : L.mem s4 (Notif.tBlockA d) = ep := (hB d hdx).2
  obtain ⟨xd, hkd, rd⟩ := MD.ep.tcb d hd
  obtain ⟨e', rep, dd, hstd⟩ := tsCode_three (rd.st.symm.trans (hB d hdx).1)
  have hdth : Z.th d = some .tcb := (J.sr.thT d).2 hd
  have hdt : specPtr d ≠ specPtr t := fun e => by
    rw [e, hx4] at hkd; cases hkd
    have r := MD.run
    rw [hstd] at r
    cases r
  have hdt' : d ≠ t := fun e => hdt (by rw [e])
  obtain ⟨xd1, hkd1, gd⟩ := K04.tcbB hkd
  have hstd1 : xd1.tcbState = xd.tcbState := (gd.st.resolve_right fun c => hdt c.1).symm
  have hbuf1 : ipcBufOfA true xd = ipcBufOfA true xd1 := by unfold ipcBufOfA; rw [gd.frame, gd.buf]
  have hal : ∀ rb, ipcBufOfA true xd = some rb → (bufAddr rb 0).toNat % 8 = 0 := fun rb h =>
    J.bufAlign0A hd hkd1 true rb (hbuf1 ▸ h)
  have hu : ∀ rp, ipcBufOfA true xd = some rp → ∀ k', k' < 128 → inUserFrame (bufAddr rp k') σ4 := fun rp h k' hk' =>
    inUserFrame_sikxA K04 (J.bufFrameA hd hkd1 true rp (hbuf1 ▸ h) k' hk')
  have hrep : RepOKA σ4 (specPtr d) := by
    intro z hz e2 r2 dd2 hs2
    rw [hkd] at hz; cases hz
    have hs1 : xd1.tcbState = .blockedOnReceive e2 (some r2) dd2 := hstd1.trans hs2
    obtain ⟨z1, hz1, rel1⟩ := J.ep.tcb d hd
    rw [hkd1] at hz1; cases hz1
    obtain ⟨hr1, hr2⟩ := rel1.recv e2 (some r2) dd2 hs1
    have hiR := hr2 (by simp)
    have h0' : L.mem s1 (tReplyA d) ≠ 0#u64 := fun e => by rw [e, optRef_zero] at hr1; cases hr1
    have er : r2 = specPtr (L.mem s1 (tReplyA d)) := by
      rw [optRef_ne h0'] at hr1; exact (Option.some.inj hr1).symm
    obtain ⟨xr, hxr, hbk⟩ := J.repOKA hd xd1 hkd1 e2 r2 dd2 hs1
    obtain ⟨xr1, hkr1, hb1⟩ := J.ep.reply _ hiR
    obtain ⟨xr4, hkr4, hb4⟩ := MD.ep.reply _ hiR
    rw [← er] at hkr1 hkr4
    rw [hxr] at hkr1; cases hkr1
    refine ⟨xr4, hkr4, ?_⟩
    rw [hb4]
    by_cases ew : L.mem s4 (Endp.rTcbA (L.mem s1 (tReplyA d))) = L.mem s1 (Endp.rTcbA (L.mem s1 (tReplyA d)))
    · rw [ew, ← hb1, hbk]
    · have et := hrt _ hiR ew
      rw [hb1, et, optRef_ne (J.sr.place.nz t _ ((J.sr.thT t).2 ht))] at hbk
      exact absurd (specPtr_inj (Option.some.inj hbk)) (fun e => hdt' e.symm)
  have hon : L.mem s4 (affA d) = L.cpu s4 := by
    have x1 := hCs _ (HB.core.aff d hd)
    have y1 := hCs _ HB.sch.cpuCs
    exact UScalar.eq_of_val_eq (by omega)
  have hgc' : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ4 =
      ({(.endpointCap (specPtr ep) hbg.bv (rightsOfA sd rv g gr), σ4)}, False) := getCap_tcb_eqA hx4 hgc
  refine WP.spec_mono (handle_timeout_recvBA (st := st) (ar := ar) (N := N) (Z := { Z with Q := Q, R := R' }) a J.ipcPlace J.iplaced.e MD.ep
    J.sr.place hSt4 hV4 hC4 hN4 J.slotOffEwA hmax htu hconv HB hM4 hY4 ht hx4 hRun hD hslot hcap hgc' he hk hd hkd
    hu hal hrep hon hidle hsc0 hxsc hky badge) ?_
  rintro ⟨s5, a5⟩ ⟨ha5, τ, hfl, hsi, ⟨Q5, R5, HQ⟩, HE5, w45, sz45⟩
  refine ⟨τ, by rw [hfl]; exact Set.mem_singleton _, ?_⟩
  -- the spec steps from the faulted mid state
  obtain ⟨x1, ex1⟩ : ∃ x1 : Tcb, x1 = { x with tcbFault := some (.timeout badge.bv) } := ⟨_, rfl⟩
  obtain ⟨σf, eσf⟩ : ∃ σf : State Unit, σf = updK σ4 (specPtr t) (.tcb x1) := ⟨_, rfl⟩
  have hx1f : x1.tcbFault ≠ none := by rw [ex1]; simp
  have hx1f' : x1.tcbFault = some (.timeout badge.bv) := by subst ex1; rfl
  have hx1sc : x1.tcbSchedContext = x.tcbSchedContext := by subst ex1; rfl
  have hcm : tcbCnodeMap x1 = tcbCnodeMap x := by subst ex1; rfl
  have hmem : ((), τ) ∈ (sendIpc (Z := Unit) true false hbg.bv g gr false (specPtr t) (specPtr ep) σf).1 := by
    have h' := hsi
    rw [← ex1, ← eσf] at h'
    rw [h']; exact Set.mem_singleton _
  have hept : specPtr ep ≠ specPtr t := fun e => by rw [e, hx4] at hk; cases hk
  have far1 : ∀ p, p ≠ specPtr t → σf.kheap p = σ4.kheap p := fun p hp => by rw [eσf]; simp [updK, hp]
  have hkt1 : σf.kheap (specPtr t) = some (.tcb x1) := by rw [eσf]; simp [updK]
  have hk1 : σf.kheap (specPtr ep) = some (.endpoint (.recvEP (specPtr d :: q))) := by
    rw [far1 _ hept]; exact hk
  have hkd1' : σf.kheap (specPtr d) = some (.tcb xd) := by rw [far1 _ hdt]; exact hkd
  have hSt1 : StateRelA Z.th (L.mem s4) σf := by
    refine ⟨fun p r hp => ?_, fun u hu => ?_⟩
    · obtain ⟨cs, h1, h2', h3⟩ := hSt4.cnode p r hp
      have hne : specPtr p ≠ specPtr t := fun e => by rw [e, hx4] at h1; cases h1
      exact ⟨cs, by rw [far1 _ hne]; exact h1, h2', h3⟩
    · obtain ⟨x2, h1, h2'⟩ := hSt4.tcb u hu
      by_cases e : specPtr u = specPtr t
      · rw [e] at h1
        have e5 : x2 = x := KernelObject.tcb.inj (Option.some.inj (h1.symm.trans hx4))
        subst x2
        exact ⟨x1, by rw [e]; exact hkt1, hcm ▸ h2'⟩
      · exact ⟨x2, by rw [far1 _ e]; exact h1, h2'⟩
  have hD1 : DonA σf (specPtr t) x1 := fun sc' hs' =>
    ⟨(hD sc' (hx1sc ▸ hs')).1, fun y' k' hy' => (hD sc' (hx1sc ▸ hs')).2 y' k' (by
      have hne : sc' ≠ specPtr t := fun e => by rw [e, hkt1] at hy'; cases hy'
      rwa [far1 _ hne] at hy')⟩
  have hdI : specPtr d ≠ σ1.idleThread := fun e => by
    obtain ⟨xi, hxi, hsi'⟩ := J.sinv.idleTcb
    rw [← e, hkd1] at hxi; cases hxi; rw [hstd1, hstd] at hsi'; cases hsi'
  let Mx : ObjRef → Prop := fun o => o = specPtr t ∨ o = specPtr d
  let Nx : ObjRef → Prop := fun o => o = specPtr d
  have K2 : SIKA σ1.idleThread Mx Nx true σf τ :=
    sendIpc_recv_sikFA (i := σ1.idleThread) (M := Mx) (N := Nx) J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal
      true false hbg.bv g gr false (Or.inr ⟨_, hx1f'⟩) (Or.inl rfl) (Or.inr rfl) rfl hnI hdI hD1
      (fun h => by cases h) (fun _ => rfl) _ hmem
  have Q2 : QSendA σf τ :=
    sendIpc_recv_qsA (i := σ1.idleThread) (M := Mx) (N := Nx) J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal
      true false hbg.bv g gr false (Or.inr ⟨_, hx1f'⟩) (Or.inl rfl) (Or.inr rfl) rfl hnI hdI hD1
      (fun h => by cases h) (fun h => by cases h)
      (fun e2 r2 dd2 h => by
        obtain ⟨xr, k2, b2⟩ := hrep xd hkd e2 r2 dd2 h
        exact ⟨xr, by rw [far1 _ (fun e => by rw [e, hx4] at k2; cases k2)]; exact k2, by rw [b2]; simp⟩) _ hmem
  have U2 : UFrA (BufBytesA (ipcBufOfA true xd)) σf τ :=
    sendIpc_recv_ufrFA J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal true false hbg.bv g gr false
      (Or.inr ⟨_, hx1f'⟩) _ hmem
  have SV4 : SchedValidA σ4 := MD.fia.1.toA MD.fia.2
  have SV1 : SchedValidA σf := by rw [eσf, ex1]; exact SchedValidA.faultA SV4 hx4 _
  have RQ1 : RqDomPrio σf := by rw [eσf, ex1]; exact rqDomPrio_faultA MD.dom hx4 _
  have actT1 : ActTcbA σf (specPtr t) := by
    obtain ⟨z, c, hz, hzc, ha⟩ := MD.bnd x _ hx4 hxs'
    rw [hx4] at hz; cases hz
    rw [hxs'] at hzc; cases hzc
    obtain ⟨y', k', hy', act⟩ := ha
    refine ⟨x1, scNameA m sc, hkt1, hx1sc.trans hxs', y', k', ?_, act⟩
    rw [far1 _ (fun e => by rw [e, hx4] at hy'; cases hy')]; exact hy'
  have hbr : (false = false ∧ false = false ∧ x1.tcbFault = none) ∨
      ((false = true ∨ x1.tcbFault ≠ none) ∧ ((g = false ∧ gr = false) ∨ rep = none)) ∨
      ((false = true ∨ x1.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ specPtr t ≠ specPtr d ∧
        ActTcbA σf (specPtr t) ∧ (false = true → xd.tcbSchedContext = none)) ∨
      ((false = true ∨ x1.tcbFault ≠ none) ∧ (g = true ∨ gr = true) ∧ rep ≠ none ∧ false = true ∧
        specPtr t ≠ specPtr d ∧ xd.tcbSchedContext ≠ none ∧ ActTcbA σf (specPtr t)) := by
    by_cases hg' : g = true ∨ gr = true
    · by_cases hr : rep = none
      · exact Or.inr (Or.inl ⟨Or.inr hx1f, Or.inr hr⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Or.inr hx1f, hg', hr, hdt.symm, actT1, fun h => by cases h⟩))
    · refine Or.inr (Or.inl ⟨Or.inr hx1f, Or.inl ?_⟩)
      simp only [not_or, Bool.not_eq_true] at hg'
      exact hg'
  have SV5 : SchedValidA τ :=
    sendIpc_recv_schedValidFA J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal true false hbg.bv g gr false
      (Or.inr ⟨_, hx1f'⟩) hstd (hbr.imp id (Or.imp id (Or.imp id Or.inl))) SV1 RQ1 _ hmem
  have run5 : StIs (specPtr d) .running τ := sendIpc_recv_runningA hk1 true false hbg.bv g gr false _ hmem
  have snd5 := sendIpc_fault_senderA J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal hstd hdt.symm
    hx1f true hbg.bv g gr (Or.inr ⟨_, hx1f'⟩) _ hmem
  -- the composed spec step
  have KA : SIKXA σ1.idleThread (· = specPtr t) Nx true σ1 σ4 :=
    K04.narrowN (N' := Nx) (fun y' e d' p => e ▸ MD.nq d' p) (fun y' e h => (MD.nsw _ h).2 (e ▸ rfl))
  have KB : SIKXA σ1.idleThread Mx Nx true σ1 σ4 := KA.mono (M' := Mx) (fun _ h => Or.inl h) (fun _ h => h) id
  have KF : SIKXA σ1.idleThread Mx Nx true σ4 σf := by
    rw [eσf, ex1]; exact SIKXA.updFault hx4 _
  have K15 : SIKXA σ1.idleThread Mx Nx true σ1 τ := (KB.transX KF).transS K2
  have Qf : QKeepA σ4 σf := by
    rw [eσf, ex1]
    exact (QKeepA.upd hx4 (QObjA.ofTcb (y := { x with tcbFault := some (.timeout badge.bv) }) rfl)).trans
      (QKeepA.of_kheap rfl ⟨rfl, rfl, rfl, rfl⟩)
  have Qs : QSendA σ1 τ := MD.qs.trans (Qf.toSend.trans Q2)
  have fault5 : ∀ p, p ≠ specPtr t → ∀ x', σ1.kheap p = some (.tcb x') → ∃ y', τ.kheap p = some (.tcb y') ∧
      y'.tcbFault = x'.tcbFault := fun p hp x' hx' => by
    obtain ⟨y4, hy4, g4⟩ := MD.keep.tcbF (show σ0.kheap p = some (.tcb x') by rw [hσ0f p hp]; exact hx')
    obtain ⟨y5, hy5, g5⟩ := K2.tcbF (show σf.kheap p = some (.tcb y4) by rw [far1 p hp]; exact hy4)
    exact ⟨y5, hy5, g5.fault.trans g4.fault⟩
  -- the write sets from the pre-state
  have mapN : ∀ b, (FaultWA t b ∨ TmoFpA st { Z with Q := Q, R := R' } m Rp Bf σ4 s4 t ep d b) →
      IpcFpA st Z E Rp Bf m σ1 s1 b ∨ FaultWA t b := by
    intro b h
    rcases h with h | h
    · exact Or.inr h
    · rcases tmoFpA_splitA (Z := { Z with Q := Q, R := R' }) J.iplaced.e.tcb ht he hd h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (mwr_back (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl MD.sz kb4 h))
  have w45' : WritesIn st s4 s5 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ FaultWA t b) := w45.mono mapN
  have wAll : WritesIn st s1 s5 (fun b => (IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) ∨ FaultWA t b) :=
    (wI.trans w45').mono fun b h => h.elim Or.inl fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr
  have wN : WritesIn st s1 s5 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) := by
    refine (MD.w.trans w45').mono fun b h => ?_
    rcases h with h | h | h
    · exact replyFootW_wA J.iplaced.e h
    · rcases h with h | h
      · exact ewrite_stepNA_buf J.sr.core.tcbs h
      · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (faultTcbStepA J.sr.core.tcbs ht h)))
  -- user memory and the spec frame
  obtain ⟨z0, hz0, U14⟩ := MD.ufr
  have Uf : UFrA (fun _ => False) σ4 σf := by
    rw [eσf, ex1]
    exact UFrA.of_fr (SchedFrameA.upd_tcb (x' := { x with tcbFault := some (.timeout badge.bv) }) hx4 ⟨rfl, rfl, rfl⟩)
  have HS : SpecSchedA σ1 τ := (U14.1.trans Uf.1).trans U2.1
  have SSz : SSzA σ1 τ := (U14.2.1.trans Uf.2.1).trans U2.2.1
  have hz : ∀ w : Word, UtFreeA st OS s1 (fun d => d = false) (fl4Ptr w).val →
      τ.machineState.underlyingMemory w = σ1.machineState.underlyingMemory w := by
    classical
    intro w hw
    have a1 := J.specZero_of_recvBufA ht hz0 (σ' := σ4) (fun v hv => U14.2.2 v hv) w hw
    have a2 := J.specZero_of_recvBufA hd hkd1 (σ' := { σ1 with machineState := { σ1.machineState with
        underlyingMemory := fun v => if BufBytesA (ipcBufOfA true xd) v then τ.machineState.underlyingMemory v
          else σ1.machineState.underlyingMemory v } }) (fun v hv => by
        show (if BufBytesA (ipcBufOfA true xd) v then _ else _) = _
        rw [if_neg (by rw [hbuf1]; exact hv)]) w hw
    by_cases hb : BufBytesA (ipcBufOfA true xd) w
    · have a3 : (if BufBytesA (ipcBufOfA true xd) w then τ.machineState.underlyingMemory w
          else σ1.machineState.underlyingMemory w) = σ1.machineState.underlyingMemory w := a2
      rw [if_pos hb] at a3
      exact a3
    · rw [U2.2.2 w hb, Uf.2.2 w id, a1]
  -- the reply stacks
  have link45 : ∀ q' ∈ Rp, L.mem s5 (rNextA q') = L.mem s4 (rNextA q') ∧
      L.mem s5 (rPrevA q') = L.mem s4 (rPrevA q') := by
    intro q' hq'
    have f : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s5 (wa q' o) = L.mem s4 (wa q' o) :=
      fun o h1 h2 h3 => by
        obtain ⟨al, nw⟩ := J.replyLinks_offA ht hq' o h1 h2 h3
        exact w45'.mem_eq al nw
    exact ⟨f _ (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]) (by simp [layout.reply.NEXT]),
      f _ (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV]) (by simp [layout.reply.PREV])⟩
  have K2f : SIKA σ1.idleThread Mx Nx false σf τ :=
    sendIpc_recv_sikFA (i := σ1.idleThread) (M := Mx) (N := Nx) J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal
      true false hbg.bv g gr false (Or.inr ⟨_, hx1f'⟩) (Or.inl rfl) (Or.inr rfl) rfl hnI hdI hD1
      (fun h => by cases h) (fun _ => rfl) _ hmem
  have RS5 : ReplyStackRelA (L.mem s5) Rp Z.C τ (scNameA m) stack' := by
    refine MD.rs.frame link45 (fun c _ x' k' h => ?_) (fun r' _ y' h => ?_)
    · have hne : scNameA m c ≠ specPtr t := fun e => by rw [e, hx4] at h; cases h
      obtain ⟨y', hy', g'⟩ := K2f.scF (show σf.kheap (scNameA m c) = some (.schedContext x' k') by
        rw [far1 _ hne]; exact h)
      exact ⟨y', k', hy', g'.reps rfl⟩
    · obtain ⟨x', hx', e⟩ := K2f.replyB h
      have hne : specPtr r' ≠ specPtr t := fun e' => by rw [e', hkt1] at hx'; cases hx'
      exact ⟨x', by rw [far1 _ hne] at hx'; exact hx', e⟩
  have sub : ∀ c ∈ Z.C, ∀ q' ∈ stack' c, q' ∈ stack c := by
    intro c hc q' hq'
    obtain ⟨⟨y4, n4, hy4, l4⟩, -⟩ := MD.rs.stackRel c hc
    obtain ⟨⟨y0, n0, hy0, l0⟩, -⟩ := J.reply.stackRel c hc
    obtain ⟨y', k', hy', sb⟩ := MD.rsub _ _ _ hy4
    rw [hy0] at hy'
    cases hy'
    have := sb (specPtr q') (by rw [l4]; exact List.mem_map_of_mem hq')
    rw [l0] at this
    obtain ⟨q'', hq'', e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hq''
  -- the movers
  have hdst1 : xd1.tcbState = .blockedOnReceive e' rep dd := hstd1.trans hstd
  have hkd1x : σ1.kheap (specPtr d) = some (.tcb xd1) := hkd1
  have notM : ∀ c < n, ¬ Mx (m.idleThreadOf c) := by
    intro c hc h
    obtain ⟨y1, hy1, hs1⟩ := J.sidle.f3 c hc
    rcases h with h | h
    · rw [h, hkt0] at hy1; cases hy1; rw [hs1] at hst0; cases hst0
    · rw [h, hkd1x] at hy1; cases hy1; rw [hs1] at hdst1; cases hdst1
  have hMq : ∀ y', Mx y' → ∀ dm pr, y' ∉ σ1.readyQueues dm pr := by
    intro y' hy' dm pr hm
    obtain ⟨z, hz, hr⟩ := J.sinv.rq dm pr _ hm
    rcases hy' with rfl | rfl
    · rw [hkt0] at hz; cases hz; rw [hst0] at hr; cases hr
    · rw [hkd1x] at hz; cases hz; rw [hdst1] at hr; cases hr
  have hdc : specPtr d ≠ σ1.curThread := fun e => by
    have := hcurR xd1 (by rw [← e]; exact hkd1x)
    rw [hdst1] at this; cases this
  have sinv : SInvXA τ m n :=
    K15.sinv J.sinv notM (fun h => h.elim (fun e => hnI e.symm) (fun e => hdI e.symm)) hMq
      (fun y' hy' => by
        cases hy'
        exact ⟨hdc, hdI, fun c hc e => notM c hc (Or.inr e), fun z hz => by rw [run5 z hz]; rfl⟩)
      (fun y' hy' => by cases hy'; exact ⟨xd1, hkd1x⟩) hsw
      (fun y hy hr => by
        obtain ⟨z, hz, hrn⟩ := J.sinv.rlsRun _ hr
        rcases hy with rfl | rfl
        · rw [hkt0] at hz; cases hz; rw [hst0] at hrn; cases hrn
        · rw [hkd1x] at hz; cases hz; rw [hdst1] at hrn; cases hrn)
      (Or.inl (by
        have e1 : τ.consumedTime = σf.consumedTime := by rw [K2.frame]
        have e2 : σf.consumedTime = σ4.consumedTime := by rw [eσf]; rfl
        have e3 : σ4.consumedTime = σ0.consumedTime := by rw [MD.keep.frame]
        have e4 : σ0.consumedTime = σ1.consumedTime := by
          rcases MD.clr with h | ⟨y, -, h⟩
          · rw [h]
          · rw [h]; rfl
        rw [e1, e2, e3, e4]))
      (J.sidle.rdyA J.sinv)
      (K15.faultStA J.sinv.faultSt
        (fun p hp x y hx hy => by
          obtain ⟨y', hy', e⟩ := fault5 p (fun e => hp (Or.inl e)) x hx
          rw [hy] at hy'; cases hy'; exact e)
        (fun p hp y hy hf => by
          rcases hp with rfl | rfl
          · rcases snd5 with h3 | ⟨r, h3⟩
            · rw [h3 y hy]; exact Or.inr (Or.inr rfl)
            · rw [h3 y hy]; exact Or.inr (Or.inl ⟨_, rfl⟩)
          · obtain ⟨y', hy', e⟩ := fault5 _ hdt xd1 hkd1x
            rw [hy] at hy'; cases hy'
            exact absurd (e.trans (FaultStOkA.none J.sinv.faultSt hkd1x (by
              rw [hdst1]; rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h))) hf))
  have idle : IdleNoFaultA m τ := fun c hc => by
    obtain ⟨x', hx', hf⟩ := J.idleNoFault c hc
    obtain ⟨y', hy', e⟩ := fault5 _ (fun e => hidle c hc e.symm) x' hx'
    exact ⟨y', hy', e.trans hf⟩
  have hMs : ∀ u ∈ Z.T, Mx (specPtr u) → ∀ x', σ1.kheap (specPtr u) = some (.tcb x') →
      ∀ p, x'.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x' hx' p hp
    rcases hu with h | h
    · rw [h, hkt0] at hx'; cases hx'; rw [hst0] at hp; cases hp
    · rw [h, hkd1x] at hx'; cases hx'; rw [hdst1] at hp; cases hp
  have afterM : ∀ u ∈ Z.T, Mx (specPtr u) → ∀ x', τ.kheap (specPtr u) = some (.tcb x') →
      Fl4SpecA64.epBlocked x'.tcbState = none ∧ ∀ p, x'.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x' hx'
    rcases hu with h | h
    · rw [h] at hx'
      rcases snd5 with h3 | ⟨r, h3⟩
      · rw [h3 x' hx']; exact ⟨rfl, fun _ h => by cases h⟩
      · rw [h3 x' hx']; exact ⟨rfl, fun _ h => by cases h⟩
    · rw [h] at hx'
      rw [run5 x' hx']; exact ⟨rfl, fun _ h => by cases h⟩
  have hMv : ∀ u ∈ Z.T, Mx (specPtr u) → L.mem s1 (Fl4ProofsA64.P1.stA u) ≠ sched.TS_RUNNING_VM := by
    intro u hu hm h'
    rcases hm with e | e <;> rw [specPtr_inj e] at h'
    · have h5 : (L.mem s1 (stA t)).val = 5 := by rw [(J.ep.at_tcb ht hkt0).st, hst0]; rfl
      rw [h'] at h5; revert h5; unfold sched.TS_RUNNING_VM; simp
    · have h3 : (L.mem s1 (stA d)).val = 3 := by rw [(J.ep.at_tcb hd hkd1x).st, hdst1]; rfl
      rw [h'] at h3; revert h3; unfold sched.TS_RUNNING_VM; simp
  have wk45 : NtfnWaitKeepA Z.T N (L.mem s4) (L.mem s5) :=
    J.ntfnWait_sendGA (W := True) (Z0 := { Z with Q := Q, R := R' }) (s0 := s4) (σ0 := σ4) ht ht he hd hdb
      (fun b h => mwr_back (Z := Z) (Z' := { Z with Q := Q, R := R' }) rfl rfl MD.sz kb4 h)
      (w45.mono fun b h => h.elim Or.inr fun h => Or.inl (h.elim Or.inl fun e => Or.inr (Or.inr ⟨t, ht, e⟩)))
  have wk15 : NtfnWaitKeepMA Mx Z.T N (L.mem s1) (L.mem s5) := ntfnWaitMA_compA wk wk45 (fun _ h => Or.inl h)
  have hrepE : Sched.RepEndA σ1 τ := by
    have act0 : σ0.schedulerAction = σ1.schedulerAction := by
      rcases MD.clr with h | ⟨z, -, h⟩ <;> rw [h] <;> rfl
    have ns4 : NoSwA σ4 := Sched.noSw_midA MD.keep act0 hsw (fun u e => (MD.nsw u e).2)
    have nsf : NoSwA σf := fun u e => ns4 u (by rw [eσf] at e; exact e)
    have E3 := Sched.sendIpc_recv_endA J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal true false hbg.bv g gr false
      (Or.inr ⟨_, hx1f'⟩) hstd (hbr.imp id (Or.imp id (Or.imp id Or.inl))) SV1 RQ1 nsf hD1
      (show specPtr t ≠ σf.idleThread by rw [eσf]; exact fun h => hnI (h.trans hidle4))
      (show specPtr d ≠ σf.idleThread by rw [eσf]; exact fun h => hdI (h.trans hidle4)) _ hmem
    have B2 : Sched.BLA σf τ := Sched.sendIpc_recv_blFA J.sr.place s4 hSt1 hV4 hdth hk1 hkt1 hkd1' hal true false
      hbg.bv g gr false (Or.inr ⟨_, hx1f'⟩) _ hmem
    have B1 : Sched.BLA σ4 σf := by rw [eσf]; exact Sched.BLA.tcbW hx4
    refine ⟨PreO.trans MD.bl (PreO.trans B1 B2), E3.1, fun y' hy' => ?_⟩
    have ne : σ1.curThread ≠ specPtr t := fun h => hcur h.symm
    obtain ⟨z, hz, g'⟩ := K2.tcbB hy'
    have hz4 : σ4.kheap σ1.curThread = some (.tcb z) := by rw [← far1 _ ne]; exact hz
    obtain ⟨x0, hx0, e0⟩ := Sched.curSt_midA MD.keep (hσ0f _ ne) ne z hz4
    exact ⟨x0, hx0, (g'.st.resolve_right fun c => c.1.elim ne (fun h => hdc h.symm)).trans e0⟩
  refine ⟨⟨ha5, Q5, R5, stack', fun bxi sysl symL userOK j7 => ?_⟩, hrepE⟩
  exact J.of_ipcStepUXA (Q := Q5) (Rl := R5) (curOf := Z.curOf) (curScOf := Z.curScOf) wN HS SSz Qs hz
    (fun _ _ => rfl) bxi sysl symL userOK j7 HQ.sched HE5
    (J.ntfn_ipcRFA wAll ht K15 HE5 wk15 hMs (fun u hu hm x' hx' => (afterM u hu hm x' hx').2)) RS5
    (fun q' hq' dead c hc hm => J.deadExt.reply q' hq' dead c hc (sub c hc q' hm)) (Fl4ProofsA64.P3.SIKXA.ipcKeepN K15) idle
    (J.tw_ipcRFA wAll ht) sinv (K15.sidle J.sidle notM (J.sidle.rdyA J.sinv)) (J.runVcpu_ipcRFA wAll ht K15 HE5 hMv)
    (J.blkQ_ipcMXA K15 HE5 wk15 afterM) SV5

end

end

end Fl4ProofsA64.P3
