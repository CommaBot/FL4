/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the live Reply arm at the record**: Reply on a reply object whose caller is
`BlockedOnReply` on it.

* **`JStage3A.ntfnWait_replyA`**: `NtfnWaitKeepMA` from the live Reply's narrow write set (`ReplyNwA`).
* **`JSyscallA.replyLiveA`**: `decode_invocation` on a Reply cap: the message is transferred, the reply object is
  popped (the SC goes back to a caller without one) and the caller runs.
* **`JSyscallA.replyLiveDispA`**: the same arm in the dispatch top's shape (`DispPostA`).

The spec data (reply object, grant, caller) come from the cap read at the entry (`hcap`) and the spec reply object
(`hk` / `hcl`); no free datum.

[S] (scope selectors) `hsnd` (the replier has no fault and no extra caps), `hrcv` (the caller waits `BlockedOnReply`
and has no fault); `h1` (`numNodes = 1`: the SC holder is local). The caller's timeout handler may be an endpoint cap
(the SC tail's nested timeout send, `JStage3A.replyTmoA`): [J] `hte` (it names an endpoint of `E`).
[P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb` (`Fl4MinBudgetAgreeA`), `hmax`, `htu`, `hconv`.
New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyExitA
import Fl4ProofsA64.P3.Stage3ReplyLiveKeepA
import Fl4ProofsA64.P3.Stage3ReplyTmoDispA
import Fl4ProofsA64.P3.Stage3SendBlkArmA
import Fl4ProofsA64.P3.ReplyHookStallA
import Fl4ProofsA64.P3.ReplyCallerA
import Fl4ProofsA64.P3.ReplyNotIdleA
import Fl4ProofsA64.P3.Stage3ReplyDetachedA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState}

/-- **`NtfnWaitKeepMA`** from the live Reply's write set: the threads waiting on a notification are not the caller, so
no `Ep` link or block word of theirs is written. -/
theorem JStage3A.ntfnWait_replyA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
    {r t : U64} (hr : r ∈ Rp) (ht : t ∈ Z.T)
    (w : WritesIn st s s' (ReplyNwA (st := st) Z m σ s Rp r t Bf)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s') := by
  intro y hy hM hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have hyt : y ≠ t := fun c => hM (by rw [c])
  have apart : t.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ t.val := by
    have := J.sr.place.apart t y .tcb .tcb ((J.sr.thT t).2 ht) ((J.sr.thT y).2 hy) hyt.symm
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq hal ?_
    rintro ((c | c | c | c) | c | c)
    · obtain ⟨q, hq, c⟩ := c
      have h1 := hP.e.rt q hq y hy
      have h2 := replyNextPlaceA (Z := Z) hP.e hq
      have h3 := replyPrevPlaceA (Z := Z) hP.e hq
      rcases c with c | c <;> rw [c] at hbv <;> omega
    · have h1 := hP.e.rt r hr y hy
      have h2 : b.val = r.val := by rw [c, Endp.rTcbA_val]
      omega
    · have h1 : b.val = t.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb t ht)
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
    · obtain ⟨i, c⟩ := c
      have h1 := regIdxA_lt i
      rw [Endp.regA_val (hP.e.tcb t ht) h1] at c
      omega
    · have := hP.e.bt _ c y hy; omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

set_option maxHeartbeats 2000000 in
/-- **Reply to a caller blocked on the reply object, at a syscall entry** (module docstring). -/
theorem JSyscallA.replyLiveXA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hte : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → ∀ p b rs, y.tcbTimeoutHandler = .endpointCap p b rs →
      ∃ ep ∈ E, p = specPtr ep) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧
      ((∀ y, σ.kheap (specPtr d) = some (.tcb y) → isEpCap y.tcbTimeoutHandler = false) →
        ∃ σ4, Sched.SIKA σ1.idleThread (· = specPtr d) (· = specPtr d) true σ1 σ4 ∧ σ2.kheap = σ4.kheap ∧
          (∀ x, σ4.kheap (specPtr d) = some (.tcb x) → x.tcbState = .running) ∧
          (∀ u, σ4.schedulerAction ≠ .switchThread u) ∧ Sched.ReplyExitA (specPtr d) (specPtr r) σ1 σ4 σ2) := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, hOS1, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hst1 : L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (stA (L.curW s)) = sched.TS_RESTART :=
    rd_wr_eq (by rw [stA_eq]; exact field_aligned (J.sr.core.tcbs _ J.sr.curT) (by simp) (by simp))
  generalize hs1 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst J1 hOS1 hst1
  set t := L.curW s with ht_def
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have kb1 : L.ksb s1 = L.ksb s := by rw [← hs1]; exact L.ksb_wr _ _ _
  have ct : σ.curThread = specPtr t := J.j.1.sch.curThread
  have ct1 : σ1.curThread = specPtr t := ct
  have htZ : t ∈ Z.T := J.sr.curT
  set xs : Tcb := { xc with tcbState := .restart } with hxs
  have hks : σ1.kheap (specPtr t) = some (.tcb xs) := by
    rw [hσ1, ← ct]; simp [stUpdA, setObjA, hxs]
  have ne1 : specPtr r ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr r) = some (.reply xr) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  -- the caller
  have hH : H r = some .reply := J.utIpc.reply r hr
  have hw : L.mem s1 (Endp.rTcbA r) ≠ 0#u64 ∧ L.mem s1 (Endp.rTcbA r) = d := by
    obtain ⟨y, hy, he⟩ := J1.ep.reply r hr
    rw [hk1] at hy
    obtain rfl := KernelObject.reply.inj (Option.some.inj hy)
    obtain ⟨h0, e⟩ := optRef_some (he.symm.trans hcl)
    exact ⟨h0, specPtr_inj e⟩
  have J1T := J1.toTA ⟨fun u h => absurd h (J.noSwitch u), ⟨xs, by rw [ct1]; exact hks, Or.inr (Or.inl rfl)⟩⟩
    J.noSwitch
  have hd : d ∈ Z.T := hw.2 ▸ (J1T.replyCallerA hH hw.1).1
  obtain ⟨xd, hkdσ, -⟩ := J.ep.tcb d hd
  obtain ⟨hstd, hfd⟩ := hrcv xd hkdσ
  have htd : t ≠ d := by
    intro e
    have hky : σ.kheap (specPtr t) = some (.tcb xc) := ct ▸ hkc
    have hr' : runnable xc.tcbState = true := (runnable_iffA ((J.ep.at_tcb htZ hky).st)).1 J.running
    rw [e, hkdσ] at hky
    cases hky
    rw [hstd] at hr'
    cases hr'
  have hdt : specPtr d ≠ specPtr t := fun h => htd (specPtr_inj h).symm
  have hkd : σ1.kheap (specPtr d) = some (.tcb xd) := by
    rw [hσ1, ct]; simp only [stUpdA, setObjA, Function.update_of_ne hdt]; exact hkdσ
  have hsndx : xs.tcbFault = none ∧ (grant = false ∨ ipcBufOfA false xs = none ∨
      unat (dataToMessageInfo (xs.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) := hsnd xc hkc
  have hq : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr d ∉ z.epQueue := by
    intro e he z hz hm
    obtain ⟨z0, hz0, rel⟩ := J1.ep.ep e he
    rw [hz] at hz0
    cases hz0
    have h5 : (L.mem s1 (Fl4ProofsA64.P1.stA d)).val = 5 := by
      rw [(J1.ep.at_tcb hd hkd).st, hstd]; rfl
    cases z with
    | idleEP => simp [Endpoint.epQueue] at hm
    | sendEP q =>
      obtain ⟨-, xs', -, rfl, -, hq⟩ := rel
      have := (hq d (mem_map_specPtrSc.1 hm)).1
      omega
    | recvEP q =>
      obtain ⟨-, xs', -, rfl, -, hq⟩ := rel
      have := (hq d (mem_map_specPtrSc.1 hm)).1
      omega
  -- the removal's locality at one core
  have hlocal : ∀ sc ∈ Z.C, (stack sc).head? = some r → xd.tcbSchedContext = none →
      ReplyPopLocalQA (st := st) (ar := ar) (Z := Z) (m := m) a s1 σ1 sc d r := by
    intro sc hsc hh _
    obtain ⟨rest, hl⟩ : ∃ rest, stack sc = r :: rest := by
      cases ee : stack sc with
      | nil => rw [ee] at hh; cases hh
      | cons c l =>
        rw [ee] at hh
        cases hh
        exact ⟨l, rfl⟩
    obtain ⟨⟨y, k, hy, hL⟩, -⟩ := J1.reply.stackRel sc hsc
    have cur : ∀ c < fl4A64Platform.numNodes, c = m.curCore := fun c h =>
      (Nat.lt_one_iff.1 (h1 ▸ h)).trans (Nat.lt_one_iff.1 (h1 ▸ J1T.curCore_lt hCs)).symm
    have JL : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7LA st (J7R2A st ar hPl.ipa)) s1 a σ1 m := { J1T with j7 := J1T.j7.toLA }
    refine ⟨notIdleSc_of_repliesA J1.sidle cur hy (by rw [hL, hl]; simp), ?_, ?_⟩
    · rw [JL.onCore_single hCs h1 hd, J1.sr.scCore sc hsc]
      have a1 := J1.scCpu sc hsc
      have a2 := hCs _ J1.j.1.sch.cpuCs
      exact UScalar.eq_of_val_eq (by omega)
    · by_cases hz : L.mem s1 (scTcbA sc) = 0#u64
      · exact Or.inl hz
      have hscH : sc ∈ H.scs := J1.scs.symm ▸ hsc
      have hX := JL.blkA.2.2.1.2.2
      have hf : L.mem s1 (scTcbA sc) ∈ Z.T := J1.tcbs ▸ hX.yt.1 sc hscH hz
      exact Or.inr ⟨_, hf, hX.tsc sc hscH (J1.scNZ sc hsc) hz, JL.onCore_single hCs h1 hf,
        fun s2 hrun => JL.replyStallA hCs h1 hsc hl hf hrun⟩
  have unb : ∀ s2 σ2 Q1 R1, SchedSRA st { Z with Q := Q1, R := R1 } m κ s2 σ2 → RemKeepA σ1 σ2 →
      replyRemove (Z := Unit) (specPtr d) (specPtr r) σ1 = ({((), σ2)}, False) →
      (L.mem s2 (scA d) ≠ 0#u64 → L.mem s2 (scCoreA (L.mem s2 (scA d))) = L.cpu s2) ∧
      (specPtr d ∈ σ2.releaseQueue → ∀ y n,
        σ2.kheap (scNameA m (L.mem s2 (scA d))) = some (.schedContext y n) →
        refillReady σ2.curTime (refillHd y) = false) := by
    intro s2 σ2 Q1 R1 H2 _ hu
    refine ⟨fun h0 => ?_, fun hmem => ?_⟩
    · have hsc : L.mem s2 (scA d) ∈ Z.C := H2.rest.scMem d hd h0
      rw [H2.scCore _ hsc]
      have a1 := J1.scCpu _ hsc
      have a2 := hCs _ H2.sch.cpuCs
      exact UScalar.eq_of_val_eq (by omega)
    · obtain ⟨y, hy, hys⟩ := replyRemove_inactiveA hu
      exact absurd hmem (H2.notQueued hy (by rw [hys]; rfl)).2
  have hoff := J1.slotOffEwA
  have hnq := J1.sr.notQueued hkd (by rw [hstd]; rfl)
  -- the tail's locality at the reached state
  have tailS : ∀ (s4 : S) (σ4 : State Unit) Q4 R4 (x : Tcb),
      SchedSRB st { Z with Q := Q4, R := R4 } m κ s4 σ4 (specPtr d) →
      σ4.kheap (specPtr d) = some (.tcb x) → BoundActive (specPtr d) σ4 →
      SIKA σ1.idleThread (· = specPtr d) (· = specPtr d) true σ1 σ4 →
      WritesIn st s1 s4 (ReplyFootW (st := st) Z m σ1 s1 E Rp Bf) →
      L.mem s4 (affA d) = L.cpu s4 ∧
      (L.mem s4 (scA d) ≠ 0#u64 → L.mem s4 (scCoreA (L.mem s4 (scA d))) = L.cpu s4) ∧
      (∀ sc y n, L.mem s4 (scA d) = sc → sc ≠ 0#u64 →
        σ4.kheap (scNameA m sc) = some (.schedContext y n) → scActive y = true) ∧
      faults.valid_timeout_handler st s4 d = ok (isEpCap x.tcbTimeoutHandler) := by
    intro s4 σ4 Q4 R4 x H4 hx4 B4 K4 w4
    have a2 := hCs _ H4.sch.cpuCs
    refine ⟨?_, fun h0 => ?_, fun sc y k he h0 hy => ?_, ?_⟩
    · have a1 := hCs _ (H4.core.aff d hd)
      exact UScalar.eq_of_val_eq (by omega)
    · have hsc : L.mem s4 (scA d) ∈ Z.C := H4.rest.scMem d hd h0
      rw [H4.scCore _ hsc]
      have a1 := J1.scCpu _ hsc
      exact UScalar.eq_of_val_eq (by omega)
    · obtain ⟨z, hz, hzs⟩ := H4.sch.tcb d hd
      have ez : z = x := KernelObject.tcb.inj (Option.some.inj (hz.symm.trans hx4))
      rw [ez] at hzs
      have hb : x.tcbSchedContext = some (scNameA m sc) := by
        rw [hzs, he, optScA, if_neg h0]
        rfl
      obtain ⟨z, c, hz, hzc, y', k', hy', act⟩ := B4 x _ hx4 hb
      rw [hx4] at hz
      cases hz
      rw [hb] at hzc
      cases hzc
      rw [hy] at hy'
      cases hy'
      exact act
    · have htox : x.tcbTimeoutHandler = xd.tcbTimeoutHandler := by
        obtain ⟨z, hz, g⟩ := K4.tcbF hkd
        rw [hx4] at hz
        cases hz
        have one : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
          simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
        have e : x.tcbTimeoutHandler = xd.tcbTimeoutHandler :=
          Option.some.inj ((one x).symm.trans ((congrFun g.caps (tcbCnodeIndex 4)).trans (one xd)))
        exact e
      have hdth : Z.th d = some .tcb := (J1.sr.thT d).2 hd
      have hsl : IsSlotA Z.th (slotIdx d layout.tcb.SLOT_TIMEOUT_HANDLER) :=
        ⟨d, Or.inr ⟨hdth, 4, by unfold tcbSlotsA; omega, by
          rw [slotIdx_addrA]
          unfold layout.tcb.SLOT_TIMEOUT_HANDLER
          rfl⟩⟩
      have keep := slotWordsKeepA J1.sr.toSchedSRN J1.iplaced.e J1.ipcPlace hoff w4
        (Fl4ProofsA64.P3.Sched.IrqSlotsKeepA.of_replyFoot J1.sr.toSchedSRN J1.iplaced.e J1.ipcPlace w4) _ hsl
      have ecap : capA st s4 (slotIdx d layout.tcb.SLOT_TIMEOUT_HANDLER) =
          capAtA (L.mem s1) (slotIdx d layout.tcb.SLOT_TIMEOUT_HANDLER) := by
        show capAtA (L.mem s4) _ = _
        unfold capAtA
        rw [keep.1, keep.2]
      have rel : CapRelA (capAtA (L.mem s1) (slotIdx d layout.tcb.SLOT_TIMEOUT_HANDLER)) xd.tcbTimeoutHandler := by
        obtain ⟨z, hz, h⟩ := J1.j.1.st.tcb d hdth
        rw [hkd] at hz
        cases hz
        obtain ⟨ac, hac, h⟩ := h 4 (by unfold tcbSlotsA; omega)
        have one : tcbCnodeMap xd (tcbCnodeIndex 4) = some xd.tcbTimeoutHandler := by
          simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
        rw [one] at hac
        cases hac
        have es : slotIdx d layout.tcb.SLOT_TIMEOUT_HANDLER = slotAddrA (specPtr d) (BitVec.ofNat 64 4) := by
          rw [slotIdx_addrA]
          unfold layout.tcb.SLOT_TIMEOUT_HANDLER
          rfl
        rw [es]
        exact h
      rw [htox]
      exact validTimeoutHandler_relA (by rw [ecap]; exact rel)
  have hidle' : ∀ c < fl4A64Platform.numNodes, specPtr d ≠ m.idleThreadOf c := fun c hc e => by
    have hcc : c = m.curCore := (Nat.lt_one_iff.1 (h1 ▸ hc)).trans (Nat.lt_one_iff.1 (h1 ▸ J1T.curCore_lt hCs)).symm
    have ei : m.idleThreadOf c = σ1.idleThread := by
      rw [hcc, J1.sr.sch.core, J1.sr.sch.idleOf _ J1.sr.sch.cpuCs, J1.sr.sch.idle]
      rfl
    obtain ⟨y, hy, hs⟩ := J1.sinv.idleTcb
    rw [← ei, ← e, hkd] at hy
    cases hy
    rw [hstd] at hs
    cases hs
  have keepA := do_reply_transfer_keepTA (st := st) (ar := ar) (a := a) (grant := grant) (n := n)
    (RT := fun s' a' σ' => ReplyTmoOutA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf κ n hPl.ipa m a s' a' σ' ∧
      Sched.RepEndA σ1 σ' ∧
      ∃ y, σ.kheap (specPtr d) = some (.tcb y) ∧ isEpCap y.tcbTimeoutHandler = true) J1.sr J1.ipcPlace
    J1.iplaced.e J1.ep J1.reply hr htZ hd htd hkd hk1 hcl hstd hks hq (J1.scCov.reply _)
    (fun sc hsc _ => J1.scNZ sc hsc) hlocal unb hoff J1.j.1.st J1.j.1.cv J1.bufCover J1.bufNative hsndx.1 hsndx.2
    (J1.bufFrameA hd hkd true) (J1.bufAlign0A hd hkd true) hag hmb
    hidle'
    hfd
    (fun sc hsc y k hy => by
      obtain ⟨y', k', hy', hb⟩ := J1.sr.inv.back (specPtr d) xd sc hkd hsc
      rw [hy] at hy'
      cases hy'
      exact hb)
    J1.sinv J1.sidle J1.schedValid J1.activeReplyScs J.noSwitch hnq.1 (by rw [ct1]; exact hdt)
    ⟨fun u e => J.sact.f1 u e, ⟨xs, by rw [ct1]; exact hks, Or.inr (Or.inl rfl)⟩⟩ tailS
    (fun s4 σ4 Q4 R4 stack4 x MD sc y k badge hsc h0 hy _ hep => by
      have htm : ∃ y, σ.kheap (specPtr d) = some (.tcb y) ∧ isEpCap y.tcbTimeoutHandler = true := by
        obtain ⟨z, hz, g⟩ := MD.keep.tcbF hkd
        rw [MD.kx] at hz
        cases hz
        have one : ∀ z : Tcb, tcbCnodeMap z (tcbCnodeIndex 4) = some z.tcbTimeoutHandler := fun z => by
          simp [tcbCnodeMap, tcbIdx_eq, tcbStage2Slot, tcbHighVSpaceSlot]
        refine ⟨xd, hkdσ, ?_⟩
        rw [← Option.some.inj ((one x).symm.trans ((congrFun g.caps (tcbCnodeIndex 4)).trans (one xd)))]
        exact hep
      refine WP.spec_mono (J1.replyTmoA hmax htu hconv hCs h1 J.noSwitch (fun z hz => by rw [ct1, hks] at hz; cases hz; rfl) hd
        (by rw [ct1]; exact hdt) hidle' hkd hstd (hte xd hkdσ) MD (J1.ntfnWait_replyA hr hd MD.wn)
        (J1.replyTmoRtA hr hd hw.2 (MD.wn.mono fun _ h => Or.inl h)) badge hsc h0 hy hep)
        fun _ ⟨σ', hm, hr', hre⟩ => ⟨σ', hm, hr', hre, htm⟩)
  -- P1's invariants after the transfer
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J1.j7.unp
  have I := J1.delIn hA hPl W
  have D := J.decPreA hslot hext
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact htZ
  have kt := spec_at (sched.set_thread_state.restart_blk (Es := ∅) s t (BXI.blk J.sys.ent.bxi)
    htH (runnable_ok J.running).1 (runnable_ok J.running).2) hst
  have kt1 := kt.2.2.2
  have P := (J.toJStage3A.sysPlace hext hslot hcov).keepO hOS1 kb1
  have p1 := Fl4ProofsA64.P1.W7.R.ST.ipc.do_reply_transfer.rpw (st := st) (ar := ar) (Vc := Z.V) (s := s1) hA a t r grant P
    J1.sys.sysl J1.symL kt.1 I.del.sca I.ts (by rw [kb1]; exact J.ko) I.del.vr hH htH
    (D.rv.restart kt1 (D.rv.zero htH D.nvm))
  obtain ⟨⟨s2, a2⟩, eb, ⟨⟨σ2, hmem, hor⟩, p1post⟩⟩ := exists_of_specA (WP.spec_and keepA p1)
  simp only [WP.uncurry'_pair] at eb hor p1post
  have ha2 : a2 = a := by
    rcases hor with ⟨_, h, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  subst a2
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeReply_programA]
    simp only [ipcInvokeProgramA, cur_thread_ok, bind_ok, ← ht_def, hst]
    rw [show ipc.do_reply_transfer st ar s1 a t r grant = ok (s2, a) from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; unfold DecArmS1aEnt DecArmS1aC; simp)
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  obtain ⟨-, -, -, -, -, userOK, j7⟩ := F
  rcases hor with ⟨stack', -, ⟨Q, Rl, sr2⟩, wD, -, E2, rs2, sub, K, sinv, sidle, sv, Qs,
    ⟨y2, hif, hib, U2⟩, wN, ⟨σ4, K4, hk4, E4, run4, ns4, X4⟩, hrepK⟩ |
    ⟨⟨-, Q, Rl, stack', kT⟩, hrepT, yt, hyt, htm⟩
  swap
  · exact ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, by rw [ct]; exact hmem, hdec, Sched.WakeEndA.ofRep hkc hrepT, Q, Rl, stack',
      kT (BlkOK.bxi p1post.2.2.1) p1post.1 p1post.2.1 userOK j7,
      fun hnt => by rw [hnt yt hyt] at htm; cases htm⟩
  have wI : WritesIn st s1 s2 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) := wD.mono fun b h => by
    rcases h with h | h | ⟨q, hq, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · have h2 := replyNextPlaceA (Z := Z) J1.iplaced.e hq
      have h3 := replyPrevPlaceA (Z := Z) J1.iplaced.e hq
      refine Or.inr ⟨q, hq, ?_⟩
      rcases h with h | h <;> rw [h] <;> omega
  have wS : WritesIn st s1 s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) :=
    wD.mono fun b h => replyFootW_wA J1.iplaced.e h
  have wk := J1.ntfnWait_replyA hr hd wN
  have after : ∀ u ∈ Z.T, specPtr u = specPtr d → ∀ x, σ4.kheap (specPtr u) = some (.tcb x) →
      epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p := by
    intro u _ hu x hx
    rw [run4 x (hu ▸ hx)]
    exact ⟨rfl, fun _ h => by cases h⟩
  have hMv : ∀ u ∈ Z.T, specPtr u = specPtr d → L.mem s1 (stA u) ≠ sched.TS_RUNNING_VM := by
    intro u _ hu h
    rw [specPtr_inj hu] at h
    have h5 : (L.mem s1 (stA d)).val = 5 := by rw [(J1.ep.at_tcb hd hkd).st, hstd]; rfl
    rw [h] at h5
    revert h5
    unfold sched.TS_RUNNING_VM
    simp
  have ntfn4 := J1.ntfn_ipcMA wI K4 E4 wk (fun u _ hu x hx p h => by
    rw [show specPtr u = specPtr d from hu, hkd] at hx
    cases hx
    rw [hstd] at h
    cases h) (fun u hu hm x hx => (after u hu hm x hx).2)
  have ntfn : NtfnStateRel N Z.T (L.mem s2) σ2 :=
    ⟨fun q hq => by rw [hk4]; exact ntfn4.ntfn q hq, fun u hu => by rw [hk4]; exact ntfn4.tcb u hu⟩
  have blk4 := J1.blkQ_ipcMA K4 E4 wk after
  have blkQ : BlkQueuedA Z.T E N (L.mem s2) σ2 :=
    ⟨fun u hu x hx => by rw [hk4] at hx ⊢; exact blk4.ep u hu x hx,
      fun u hu x hx => by rw [hk4] at hx ⊢; exact blk4.ntfn u hu x hx⟩
  have hbuf : ipcBufOfA true y2 = ipcBufOfA true xd := by unfold ipcBufOfA; rw [hif, hib]
  have J2 := J1.of_ipcStepUA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wS U2.1 U2.2.1 Qs
    (J1.specZero_of_recvBufA hd hkd (fun x hx => U2.2.2 x (hbuf.symm ▸ hx))) (fun _ _ => rfl) (BlkOK.bxi p1post.2.2.1)
    p1post.1 p1post.2.1 userOK j7 sr2 E2 ntfn rs2
    (fun q hq dead c hc hm => J1.deadExt.reply q hq dead c hc (sub c hc q hm)) K (J1.tw_ipcA wI) sinv sidle
    (J1.runVcpu_ipcA wI K4 E4 hMv) blkQ sv
  exact ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, by rw [ct]; exact hmem, hdec, Sched.WakeEndA.ofRep hkc hrepK, Q, Rl,
    stack', J2, fun _ => ⟨σ4, K4, hk4, run4, ns4, X4⟩⟩

/-- **`replyLiveXA` without the exit facts** (module docstring). -/
theorem JSyscallA.replyLiveA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hag : fl4MinBudget = MIN_BUDGET) (hmb : ∀ a, Fl4MinBudgetAgreeA ar a)
    {r slot lbl len buf : U64} {grant blk call don fp : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Reply r grant)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hr : r ∈ Rp) {xr : Reply} (hk : σ.kheap (specPtr r) = some (.reply xr)) {d : U64}
    (hcl : xr.replyTcb = some (specPtr d))
    (hsnd : ∀ x, σ.kheap σ.curThread = some (.tcb x) → x.tcbFault = none ∧ (grant = false ∨
      ipcBufOfA false x = none ∨
      unat (dataToMessageInfo (x.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0))
    (hrcv : ∀ y, σ.kheap (specPtr d) = some (.tcb y) →
      y.tcbState = .blockedOnReply (specPtr r) ∧ y.tcbFault = none)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) (hconv : Fl4TicksToUsLegacyAgree)
    (hte : ∀ y, σ.kheap (specPtr d) = some (.tcb y) → ∀ p b rs, y.tcbTimeoutHandler = .endpointCap p b rs →
      ∃ ep ∈ E, p = specPtr ep) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (fl4DoReplyTransfer (Z := Unit) σ.curThread (specPtr r) grant σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      Sched.WakeEndA σ σ2 ∧
      ∃ Q Rl stack', JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  obtain ⟨xc, σ1, σ2, s2, h1, h2, h3, h4, h5, hW, Q, Rl, stack', J2, -⟩ :=
    J.replyLiveXA (lbl := lbl) (len := len) (buf := buf) (blk := blk) (call := call) (don := don) (fp := fp)
      hA hM hPl hfm hCs h1 hag hmb hslot hcov hcap hext hSC hr hk hcl hsnd hrcv hmax htu hconv hte
  exact ⟨xc, σ1, σ2, s2, h1, h2, h3, h4, h5, hW, Q, Rl, stack', J2⟩

end

end

end Fl4ProofsA64.P3
