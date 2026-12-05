/-
P3 (aarch64, A64-P4 `tcbbuf`): **the `install_buffer` step from a chain's mid state**, for a zero and a non-zero buffer
address; the shared core of `JSyscallA.setIpcBuf{Zero,Nz}A` and of the Configure arm.

* **`bufLiveOfFrameA`**, **`frameWord_ne_ibA`**, **`bufMid*A`**: the buffer of a live frame cap; the spec's two
  `check_cap_at`s and `cap_insert`.
* **`JStage3A.reschedP1_stepA`**: `reschedule_required` at a record state, its P1 facts from `JStage3A.p1StepA`.
* **`TcbBufSrcA`**: the source of the step: none (address 0, source slot `0`), or the unmapped copy of a source Frame cap.
* **`TcbMidA.bufStepA`**: `delChainA` on slot 2, `set_ipc_buffer`, `cdt::insert` iff `still_valid`
  (`capInsertTcbBufA`), `reschedule_required` iff the target is the current thread; the spec's `fl4InstallTcbFrameCap`.

Named premises: those of `TcbMidA.delChainA`; [S] the agreement `Md.fr` on the 128 words of a new buffer (`TcbBufSrcA`'s
`⊆ Ag`). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbChainHelpA
import Fl4ProofsA64.P3.Stage3TcbBufStepsA
import Fl4ProofsA64.P3.Stage3TcbReschedA
import Fl4ProofsA64.P3.TcbInvokeSlotA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The buffer of a live frame cap** (module docstring). -/
theorem bufLiveOfFrameA {H : Heap} {OS : Set U64} {s : S} (hH : HeapOK H) (h0 : H 0#u64 = none)
    (hfo : FrameOK st H OS s) {src ptr rights asid va baddr bits : U64} {size : capability.FrameSize} {mp ep : Bool}
    (hsrc : src ∈ OS) (hc : capA st s src = .Frame ptr size rights false mp ep asid va) (hbits : size.bits = ok bits)
    (hbal : baddr.val % 1024 = 0) (hbn : baddr ≠ 0#u64) :
    ptr.val % 2 ^ bits.val = 0 ∧ BufLiveA st OS s (bufAddrOfA ptr baddr bits) := by
  have hfp : H ptr = some (.other bits.val) := hfo src hsrc ptr size rights mp ep asid va hc bits hbits
  have hal : ptr.val % 2 ^ bits.val = 0 := by
    have h := hH.align ptr _ hfp
    simpa [HKind.bits] using h
  obtain ⟨-, h1024, hle, hlt⟩ := bufAddr_rangeA (frame_bitsLtA hbits) hal hbal
  have hp0 : ptr.val ≠ 0 := fun e => by
    have : ptr = 0#u64 := UScalar.eq_of_val_eq e
    rw [this, h0] at hfp
    cases hfp
  refine ⟨hal, fun e => ?_, h1024, fun k hk => ⟨src, hsrc, ptr, size, rights, mp, ep, asid, va, bits, hc, hbits, ?_, ?_⟩⟩
  · have := congrArg UScalar.val e
    rw [show (0#u64 : U64).val = 0 from rfl] at this
    omega
  · rw [bufW_valLiveA h1024 hk]; omega
  · rw [bufW_valLiveA h1024 hk]; omega

/-- **A live frame word is not the IPC-buffer word of a TCB.** -/
theorem frameWord_ne_ibA {H : Heap} {OS : Set U64} {s : S} (hH : HeapOK H) (hfo : FrameOK st H OS s) {t b : U64}
    (hta : TcbAddr t) (htH : H t = some .tcb) (lv : FrameWordLive st OS s b) : wa t 3512#u64 ≠ b := by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, h1, h2⟩ := lv
  have hfp : H ptr = some (.other bits.val) := hfo u hu ptr size rights x1 x2 x3 x4 hc bits hb
  have := frameWord_offA hH hfp htH (fun z => by simp) h1 h2
  have vM : (wa t 3512#u64).val = t.val + 3512 := by
    show (wa t 3512#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3512#u64 : U64).val < 4096)]; rfl
  intro e
  have ev := congrArg UScalar.val e
  simp only [HKind.bits] at this
  omega

end

section spec

/-- The spec's two `check_cap_at`s and `cap_insert` when the source's cap is no longer the new cap's object. -/
theorem bufMidSrcA {σ : State Unit} {target : ObjRef} {κs κsrc : CslotPtr} {newCap source : Cap}
    (hsource : (source, σ) ∈ (getCap (Z := Unit) κsrc σ).1) (hmatch : ¬ fl4TcbSameObject newCap source) :
    ((), σ) ∈ ((getCap (Z := Unit) κsrc >>= fun live =>
        Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) κs >>= fun cap =>
          Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap target) cap)
            (capInsert (Z := Unit) newCap κsrc (target, tcbCnodeIndex 2)))) σ).1 := by
  refine mem_bind_ndD hsource ?_
  rw [Fl4Spec.NonDet.when, if_neg hmatch]
  exact Set.mem_singleton _

/-- … when the invoked slot no longer holds the thread's cap. -/
theorem bufMidInvA {σ : State Unit} {target : ObjRef} {κs κsrc : CslotPtr} {newCap source current : Cap}
    (hsource : (source, σ) ∈ (getCap (Z := Unit) κsrc σ).1) (hmatch : fl4TcbSameObject newCap source)
    (hinvoked : (current, σ) ∈ (getCap (Z := Unit) κs σ).1) (htarget : ¬ fl4TcbSameObject (.threadCap target) current) :
    ((), σ) ∈ ((getCap (Z := Unit) κsrc >>= fun live =>
        Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) κs >>= fun cap =>
          Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap target) cap)
            (capInsert (Z := Unit) newCap κsrc (target, tcbCnodeIndex 2)))) σ).1 := by
  refine mem_bind_ndD hsource ?_
  rw [Fl4Spec.NonDet.when, if_pos hmatch]
  refine mem_bind_ndD hinvoked ?_
  rw [Fl4Spec.NonDet.when, if_neg htarget]
  exact Set.mem_singleton _

/-- … when both hold and the insert runs. -/
theorem bufMidInsA {σ σ' : State Unit} {target : ObjRef} {κs κsrc : CslotPtr} {newCap source current : Cap}
    (hsource : (source, σ) ∈ (getCap (Z := Unit) κsrc σ).1) (hmatch : fl4TcbSameObject newCap source)
    (hinvoked : (current, σ) ∈ (getCap (Z := Unit) κs σ).1) (htarget : fl4TcbSameObject (.threadCap target) current)
    (hinsert : ((), σ') ∈ (capInsert (Z := Unit) newCap κsrc (target, tcbCnodeIndex 2) σ).1) :
    ((), σ') ∈ ((getCap (Z := Unit) κsrc >>= fun live =>
        Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) κs >>= fun cap =>
          Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap target) cap)
            (capInsert (Z := Unit) newCap κsrc (target, tcbCnodeIndex 2)))) σ).1 := by
  refine mem_bind_ndD hsource ?_
  rw [Fl4Spec.NonDet.when, if_pos hmatch]
  refine mem_bind_ndD hinvoked ?_
  rw [Fl4Spec.NonDet.when, if_pos htarget]
  exact hinsert

end spec


section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64} {m : McState}

/-- **`reschedule_required` at a record state** (module docstring). -/
theorem JStage3A.reschedP1_stepA {s : S} {a : A} {σ : State Unit} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (sact : SActA σ) (nsw : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    ∃ s' σ', sched.reschedule_required st s = ok s' ∧
      rescheduleRequired (Z := Unit) σ = ({((), σ')}, False) ∧ σ' = { σ with schedulerAction := .chooseNewThread } ∧
      ∃ Ac' : Set U64,
        JStage3A st AR Z H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a σ' m := by
  obtain ⟨s', σ', hr, -, hres, eσ, W, K⟩ := J.reschedSelf_stepA sact nsw
  have hb : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := BXI.blk J.sys.ent.bxi
  have h0 : H 0#u64 = none := J.sys.sysl.ly.h0
  have F := sched.reschedule_required.dfK s hb
  rw [hr, WP.spec_ok] at F
  obtain ⟨⟨Q, R, q⟩, -⟩ := id hb
  have F2 := K8.sched.reschedule_required.kw8 (Sg := H.frame) (Scs := H.scs) (Z := H.scBits) (Es := ∅) s q
  rw [hr, WP.spec_ok] at F2
  have d : DMD st H Z.Cs 0#u64 s s' := DMD.ofNone hb h0 J.symL J.sys.sysl.vr (K8.Foot.d F2) F.2.2
  obtain ⟨sysl, symL, userOK, -, j7⟩ := J.p1StepA hA hPl (W.mono fun _ hb => Or.inl (Or.inl (Or.inr hb))) d
    (fun k hk => by rw [h0] at hk; cases hk) F.1
  exact ⟨s', σ', hr, hres, eσ, _, K sysl symL userOK (j7 σ' m)⟩

/-- **The source of a chain's buffer step** (module docstring), at the state `s` before the slot-2 delete. -/
def TcbBufSrcA {S : Type} (st : machine.Store S) [L : LawfulStore st] (th : TypedHeapA) (OS Ag : Set U64) (s : S)
    (t slot src baddr : U64) (bc : capability.Cap) (κs : CslotPtr) (frame : Option (Fl4SpecA64.Cap × CslotPtr)) : Prop :=
  (baddr = 0#u64 ∧ src = 0#u64 ∧ frame = none) ∨
  (baddr ≠ 0#u64 ∧ src ≠ 0#u64 ∧ ∃ (ptr rights asid va bits : U64) (size : capability.FrameSize) (mp ep : Bool)
      (κsrc : CslotPtr),
    bc = .Frame ptr size rights false false false 0#u64 0#u64 ∧ size.bits = ok bits ∧ frame = some (absCapA bc, κsrc) ∧
    AbsSlotA th κs ∧ cslotAddrA κs = slot ∧
    (∃ ps : U64, κsrc.1 = specPtr ps ∧ th ps = some (.cnode κsrc.2.length)) ∧ cslotAddrA κsrc = src ∧ slot ∈ OS ∧ src ∈ OS ∧
    slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex 2) ∧ src ≠ cslotAddrA (specPtr t, tcbCnodeIndex 2) ∧
    (capA st s src = .Frame ptr size rights false mp ep asid va ∨ capA st s src = .Null ∨ HomeZA st s src) ∧
    (capA st s slot = .Thread t ∨ capA st s slot = .Null ∨ HomeZA st s slot) ∧
    {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} ⊆ Ag)


set_option maxHeartbeats 16000000 in
/-- **The `install_buffer` step from a chain's mid state** (module docstring). `s0` is the chain's entry state. -/
theorem TcbMidA.bufStepA [PlainStore st] {ct : ObjRef} {s : S} {a : A} {σ : State Unit}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (Md : TcbMidA st AR Clock ct Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar hPl.ipa Ag s a σ m)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    {s0 : S} {Vc Ub Pt Ac1 : Set U64} {K0 : capability.Cap → Prop} {Ty : S → Prop}
    (I : DelIn st ar H Z.Cs OS Vc Ub Pt K0 Ty s0) (R : DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s0 s)
    {t slot src baddr : U64} (ht : Z.th t = some .tcb) {κs : CslotPtr} {bc : capability.Cap}
    {frame : Option (Fl4SpecA64.Cap × CslotPtr)} (hbal : baddr.val % 1024 = 0)
    (hB : TcbBufSrcA st Z.th OS Ag s t slot src baddr bc κs frame) :
    ∃ (r : core.result.Result Unit error.Exc) (s2 : S) (a2 : A) (σ' : State Unit),
      tcb.install_buffer st ar s a t slot baddr (bc, src) = ok (r, s2, a2) ∧
      ∃ (Gi : MdbGhostA) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
        (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
        JStage3A st AR { Z with G := Gi, Q := Q, R := Rl, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a2 σ' m ∧
        ((r = .Ok () ∧ (.ok (), σ') ∈ ((fl4InstallTcbFrameCap (Z := Unit) (specPtr t) κs
              (some (Fl4SpecA64.dataToVref baddr.bv, frame))).run σ).1 ∧
            BodyOKA σ' m ∧ σ'.curThread = σ.curThread) ∨
         (r = .Err .Preempted ∧ (.error (), σ') ∈ ((fl4InstallTcbFrameCap (Z := Unit) (specPtr t) κs
              (some (Fl4SpecA64.dataToVref baddr.bv, frame))).run σ).1 ∧
            BodyPreA σ' m ∧ σ'.curThread = σ.curThread ∧ PreExitA σ' ∧ Clock a2 σ'.machineState)) := by
  have htT : t ∈ H.tcbs := by rw [Md.J.tcbs]; exact (Md.J.j.1.thT t).1 ht
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 2) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨ht, 2, by decide, rfl⟩⟩
  have sbw : cslotAddrA sl = sbWordA t := by
    unfold cslotAddrA
    show slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 2)) = _
    rw [ofBl_tcbIdx 2 (by decide), bufSlot_eqA]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (cslotAddrA sl) := by
    rw [sbw]; simp [obj.Tcb.slot, lift, sbWordA]
  have hslotIdx : slotIdx t layout.tcb.SLOT_BUFFER = cslotAddrA sl :=
    ok_inj_ff ((tcb_slot_val t _).symm.trans hdest)
  have hdOS : cslotAddrA sl ∈ OS := Md.J.j5.2.1 _ (hAd.isSlot Md.J.j.1.place)
  have hdelP := Md.delChainA hPl P hCs I R sl hAd htT (i := layout.tcb.SLOT_BUFFER)
    (by simp [layout.tcb.SLOT_BUFFER]) hslotIdx.symm
  obtain ⟨⟨r, sd, ad⟩, hdel0, hRd, σd, Gd, Dd, hres⟩ := spec_existsA hdelP
  rcases hres with ⟨h1, hnull, hspec, hch, Q, Rl, hw, Ac', Bf', stack', Md2⟩ |
    ⟨h1, hspec, hpre, hcur, hexit, hclk, Q, Rl, hw, Ac', Bf', stack', Jd⟩
  swap
  · subst h1
    have hdecP : tcb.install_buffer st ar s a t slot baddr (bc, src) = ok (.Err .Preempted, sd, ad) := by
      simp only [tcb.install_buffer, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
    exact ⟨_, _, _, σd, hdecP, Gd, Q, Rl, hw, Ac', Bf', stack', Jd,
      Or.inr ⟨rfl, bufSpec_errA _ _ _ hspec, hpre, hcur, hexit, hclk⟩⟩
  subst h1
  have Jd := Md2.J
  have Binv := Md2.body
  have sactd := Md2.sact
  have fa := Md2.fr
  have hct0 : σ.curThread = specPtr (L.curW s) := Md.J.j.1.sch.curThread
  have hcd : σd.curThread = σ.curThread := Binv.2.1.trans Md.body.2.1.symm
  have hcurd : L.curW sd = L.curW s := specPtr_inj ((Jd.j.1.sch.curThread).symm.trans (hcd.trans hct0))
  have ht' : t ∈ ({ Z with G := Gd, Q := Q, R := Rl, hw := hw } : XSetsA).T := (Md.J.j.1.thT t).1 ht
  obtain ⟨yd, hyd, -⟩ := Jd.mcp t ht'
  have hnb := ipcBufNone_ofNullA Dd.rel ht hyd (by rw [← sbw]; exact hnull)
  obtain ⟨blk', K⟩ := Jd.setIpcBuf_stepVA (t := t) ht' hyd hnb baddr hbal
  have hta : TcbAddr t := Jd.sr.core.tcbs t ht'
  have aM : Aligned (wa t 3512#u64) := field_aligned hta (K := 3512#u64) (by simp) (by simp)
  have vM : (wa t 3512#u64).val = t.val + 3512 := by
    show (wa t 3512#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3512#u64 : U64).val < 4096)]; rfl
  have hcurw : L.curW (L.wr sd (wa t 3512#u64) baddr) = L.curW sd := by
    have hq := Jd.sys.ent.bxi.1.choose_spec.choose_spec
    have hn : NodePlaced st H.tcbs sd (L.cpu sd) := hq.nodes _ hq.cur
    have c0 : layout.node.CUR_THREAD.val < 4288 := by simp
    have hw' : WritesIn st sd (L.wr sd (wa t 3512#u64) baddr) (· = wa t 3512#u64) := writesIn_wr aM
    have ecpu : L.cpu (L.wr sd (wa t 3512#u64) baddr) = L.cpu sd := L.cpu_wr _ _ _
    unfold LawfulStore.curW
    rw [ecpu, nodeAt_of_ksb hw'.1]
    refine hw'.mem_eq (nodeAt_aligned hn c0 (by simp)) fun e => ?_
    exact node_ne_field hn c0 htT hta (K := 3512#u64) (by simp) e
  have hBuf : obj.Tcb.set_ipc_buffer st t sd baddr = ok (L.wr sd (wa t 3512#u64) baddr) :=
    eq_of_spec_fd (Fl4ProofsA64.P1.obj.Tcb.set_ipc_buffer.wr sd t baddr)
  set sB := L.wr sd (wa t 3512#u64) baddr with hsB
  set σB := bufStateVA σd (specPtr t) yd baddr with hσB
  have hcurB : L.curW sB = L.curW s := hcurw.trans hcurd
  have wW : WritesIn st sd sB (SchedStepNWA (st := st) N E Rp
      ({ Z with G := Gd, Q := Q, R := Rl, hw := hw } : XSetsA) m σd sd) :=
    (writesIn_wr aM).mono fun b hb => by
      subst hb
      exact Or.inl (Or.inr (tcbStepWA_of_off Jd.iplaced.e.tcb ht' 3512 (by omega) (by omega) (by omega)
        (by omega) vM))
  have R3 := obj.Tcb.set_ipc_buffer.delR I hRd htT hbal
  rw [hBuf, WP.spec_ok] at R3
  have syslB := R3.1.sys
  have symLB := R3.1.sym
  obtain ⟨userB, -, j7B⟩ := Jd.p1StepSyA hA hPl wW ⟨syslB, symLB⟩ blk'
  have JB := K syslB symLB userB (j7B σB m)
  have hkeepB : ∀ y ∈ OS, capA st sB y = capA st sd y := fun y hy => (OSKeep.capA (Jd.osKeep_stepNA wW) hy)
  have dskB : DSkA σd σB :=
    DSkA.upd (p := specPtr t) (o := .tcb yd) (o' := .tcb { yd with tcbIpcBuffer := baddr.bv }) hyd
      (fun y k h => by cases h) (fun y k h => by cases h)
      (fun x'' h => ⟨yd, rfl, by rw [← KernelObject.tcb.inj h]; exact ⟨rfl, Or.inl rfl, rfl⟩⟩)
  have kstep : DelStepA σd σB := (DelStepA.ofWk Jd.sinv.curSc dskB.toDWkA (Or.inl dskB) dskB.ch).1
  have B1 := BodyOKA.stepA Binv kstep
  -- the conditional reschedule, from the record before it
  have tail : ∀ (G2 : MdbGhostA) (Ac2 : Set U64) (Bf2 : Set (U64 × Fl4SpecA64.Word)) (stack2 : U64 → List U64)
      (sf : S) (σf : State Unit),
      JStage3A st AR { Z with G := G2, Q := Q, R := Rl, hw := hw } H OS U Ac2 Pp Tb Lv ia ie N E Rp Bf2 stack2 κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sf ad σf m →
      L.curW sf = L.curW s → DelBodyInvA ct m σf → DSkA σd σf →
      ∃ s' σ' Ac3,
        (if t = L.curW sf then sched.reschedule_required st sf else ok sf) = ok s' ∧
        ((σf.curThread ≠ specPtr t ∧ σ' = σf) ∨
          (σf.curThread = specPtr t ∧ ((), σ') ∈ (rescheduleRequired (Z := Unit) σf).1)) ∧
        JStage3A st AR { Z with G := G2, Q := Q, R := Rl, hw := hw } H OS U Ac3 Pp Tb Lv ia ie N E Rp Bf2 stack2 κ n
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' ad σ' m ∧
        BodyOKA σ' m ∧ σ'.curThread = σ.curThread := by
    intro G2 Ac2 Bf2 stack2 sf σf Jf hcf Bd dsk
    have hct : σf.curThread = specPtr (L.curW sf) := Jf.sr.sch.curThread
    have hcf' : σf.curThread = σ.curThread := Bd.2.1.trans Md.body.2.1.symm
    by_cases hself : t = L.curW sf
    swap
    · refine ⟨sf, σf, _, if_neg hself, Or.inl ⟨fun e => hself ?_, rfl⟩, Jf, Bd.1, hcf'⟩
      exact specPtr_inj (e.symm.trans hct)
    have nsw := Bd.2.2.1
    have sact : SActA σf := by
      refine ⟨fun u e => absurd e (nsw u), ?_⟩
      obtain ⟨y, hy, -⟩ := Jf.mcp _ Jf.sr.curT
      rw [← hct] at hy
      obtain ⟨x, hx, e⟩ := dsk.tcb _ y hy
      obtain ⟨x0, hx0, hs0⟩ := sactd.f2
      have ec : σf.curThread = σd.curThread := Bd.2.1.trans Binv.2.1.symm
      rw [ec] at hx hy ⊢
      rw [hx0] at hx
      cases hx
      exact ⟨y, hy, by rw [e]; exact hs0⟩
    obtain ⟨s', σ', hr', hres', eσ, Ac3, J'⟩ := Jf.reschedP1_stepA hA hPl sact nsw
    have k : DelStepA σf σ' := by
      subst eσ
      exact
        { cur := rfl, time := rfl, last := rfl, csc := rfl, cons := rfl
          rel := fun _ h => h
          sc := fun y k h => ⟨y, h, Or.inl ⟨rfl, rfl, rfl⟩⟩
          act := Or.inr rfl
          ctSt := fun h => by cases h
          off := fun h => ⟨h.1, fun u e => by cases e⟩
          ctSc := CtScKA.refl _ σf }
    have B' := BodyOKA.stepA Bd k
    exact ⟨s', σ', _, (if_pos hself).trans hr',
      Or.inr ⟨hct.trans (by rw [← hself]), by rw [hres']; exact Set.mem_singleton _⟩, J', B'.1,
      B'.2.1.trans Md.body.2.1.symm⟩
  -- `still_valid` fails: no insert
  have skip : tcb.still_valid st sB t slot bc src = ok false →
      ((), σB) ∈ ((match frame with
        | none => Fl4Spec.NonDet.pure ()
        | some (newCap, κsrc) => getCap (Z := Unit) κsrc >>= fun live =>
          Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) κs >>= fun cap =>
            Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap (specPtr t)) cap)
              (capInsert (Z := Unit) newCap κsrc (specPtr t, tcbCnodeIndex 2)))) σB).1 →
      ∃ (r : core.result.Result Unit error.Exc) (s2 : S) (a2 : A) (σ' : State Unit),
        tcb.install_buffer st ar s a t slot baddr (bc, src) = ok (r, s2, a2) ∧
        ∃ (Gi : MdbGhostA) (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
          (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
          JStage3A st AR { Z with G := Gi, Q := Q, R := Rl, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
            (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s2 a2 σ' m ∧
          ((r = .Ok () ∧ (.ok (), σ') ∈ ((fl4InstallTcbFrameCap (Z := Unit) (specPtr t) κs
                (some (Fl4SpecA64.dataToVref baddr.bv, frame))).run σ).1 ∧
              BodyOKA σ' m ∧ σ'.curThread = σ.curThread) ∨
           (r = .Err .Preempted ∧ (.error (), σ') ∈ ((fl4InstallTcbFrameCap (Z := Unit) (specPtr t) κs
                (some (Fl4SpecA64.dataToVref baddr.bv, frame))).run σ).1 ∧
              BodyPreA σ' m ∧ σ'.curThread = σ.curThread ∧ PreExitA σ' ∧ Clock a2 σ'.machineState)) := by
    intro hSV hmid
    obtain ⟨s', σ', Ac3, hs', hlast, J2, B2, c2⟩ := tail Gd Ac' Bf' stack' sB σB JB hcurB B1 dskB
    have hP : tcb.install_buffer st ar s a t slot baddr (bc, src) = ok (.Ok (), s', ad) := by
      rw [tcbInstallBuffer_skipA hdest hdel0 hBuf hSV, hs']; simp only [bind_ok]
    exact ⟨_, _, _, σ', hP, Gd, Q, Rl, hw, Ac3, Bf', stack', J2,
      Or.inl ⟨rfl, bufSpec_okA κs baddr frame hspec hyd hmid hlast, B2, c2⟩⟩
  rcases hB with ⟨-, hs0, rfl⟩ | ⟨hbn, hsrc0, ptr, rights, asid, va, bits, size, mp, ep, κsrc, hbc, hbits, rfl, hAκ, hκ,
    hCsrc, hκsrc, hslot, hsrcOS, hneI, hneS, hS0, hI0, hsub⟩
  · have hn : obj.Slot.is_null src = ok true := by subst hs0; rfl
    exact skip (tcbStillValid_nullA sB t slot src bc hn) (Set.mem_singleton _)
  subst hbc
  set fr : capability.Cap := .Frame ptr size rights false false false 0#u64 0#u64 with hfr
  have hkeepSB : capA st sB src = .Frame ptr size rights false mp ep asid va ∨ capA st sB src = .Null ∨
      HomeZA st sB src := by
    rcases chgZ_keepA (hch src hsrcOS hneS) hS0 with h | h | ⟨zt, k, h⟩
    · exact Or.inl ((hkeepB src hsrcOS).trans h)
    · exact Or.inr (Or.inl ((hkeepB src hsrcOS).trans h))
    · exact Or.inr (Or.inr ⟨zt, k, (hkeepB src hsrcOS).trans h⟩)
  have hkeepIB : capA st sB slot = .Thread t ∨ capA st sB slot = .Null ∨ HomeZA st sB slot := by
    rcases chgZ_keepA (hch slot hslot hneI) hI0 with h | h | ⟨zt, k, h⟩
    · exact Or.inl ((hkeepB slot hslot).trans h)
    · exact Or.inr (Or.inl ((hkeepB slot hslot).trans h))
    · exact Or.inr (Or.inr ⟨zt, k, (hkeepB slot hslot).trans h⟩)
  have hSV := tcbStillValidFr_keptA (st := st) sB t slot src hsrc0 ptr rights asid va size mp ep hkeepSB hkeepIB
  have hnullB : capA st sB (cslotAddrA sl) = .Null := (hkeepB _ hdOS).trans hnull
  obtain ⟨ps, hss1, hss2⟩ := hCsrc
  have hAsrc : AbsSlotA Z.th κsrc := ⟨ps, hss1, Or.inl hss2⟩
  have hsrcSlot : IsSlotA Z.th (cslotAddrA κsrc) := hAsrc.isSlot Md.J.j.1.place
  -- the spec's two reads at the state after the buffer write
  obtain ⟨cS, hgS, hcS⟩ := getCap_eqA JB.j.1.st (show AbsSlotA Z.th κsrc from hAsrc)
  obtain ⟨cI, hgI, hcI⟩ := getCap_eqA JB.j.1.st (show AbsSlotA Z.th κs from hAκ)
  rw [capAtA_eq (st := st), hκsrc] at hcS
  rw [capAtA_eq (st := st), hκ] at hcI
  have mS : (cS, σB) ∈ (getCap (Z := Unit) κsrc σB).1 := by rw [hgS]; exact Set.mem_singleton _
  have mI : (cI, σB) ∈ (getCap (Z := Unit) κs σB).1 := by rw [hgI]; exact Set.mem_singleton _
  have eS : capA st sB src = .Frame ptr size rights false mp ep asid va →
      cS = absCapA (.Frame ptr size rights false mp ep asid va) := fun h => by
    rw [h] at hcS
    exact (CapEqA.eq_abs hcS (fun _ _ _ h => by cases h)).symm
  have eI : capA st sB slot = .Thread t → cI = .threadCap (specPtr t) := fun h => by
    rw [h] at hcI
    exact (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
  have hsameT : fl4TcbSameObject (.threadCap (specPtr t)) (.threadCap (specPtr t)) := by
    simp [fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  have hsameF : fl4TcbSameObject (absCapA fr) (absCapA (.Frame ptr size rights false mp ep asid va)) := by
    cases ep <;> simp [ExtArchCap.stage2FrameCap, ExtArchCap.objRef, hfr, absCapA, absFrameE, ArchCap.isFrameCap, ArchCap.acapObj, ArchCap.acapRights, ArchCap.acapFsize, archCapIsDevice, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap,
      isThreadCap, objRefOf]
  by_cases hv : capA st sB src = .Frame ptr size rights false mp ep asid va ∧ capA st sB slot = .Thread t
  swap
  · rw [decide_eq_false hv] at hSV
    refine skip hSV ?_
    by_cases hS : capA st sB src = .Frame ptr size rights false mp ep asid va
    · have hI : capA st sB slot ≠ .Thread t := fun h => hv ⟨hS, h⟩
      have hnT : ¬ fl4TcbSameObject (.threadCap (specPtr t)) cI := by
        rcases hkeepIB with h | h | ⟨zt, k, h⟩
        · exact absurd h hI
        all_goals
          rw [h] at hcI
          rw [← CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)]
          simp [absCapA, absFrameE, ArchCap.isFrameCap, ArchCap.acapObj, ArchCap.acapRights, ArchCap.acapFsize, archCapIsDevice, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
      exact bufMidInvA mS (by rw [eS hS]; exact hsameF) mI hnT
    · have hnE : ¬ fl4TcbSameObject (absCapA fr) cS := by
        rcases hkeepSB with h | h | ⟨zt, k, h⟩
        · exact absurd h hS
        all_goals
          rw [h] at hcS
          rw [← CapEqA.eq_abs hcS (fun _ _ _ h => by cases h)]
          simp [hfr, absCapA, absFrameE, ArchCap.isFrameCap, ArchCap.acapObj, ArchCap.acapRights, ArchCap.acapFsize, archCapIsDevice, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap,
            isThreadCap, objRefOf]
      exact bufMidSrcA mS hnE
  rw [decide_eq_true hv] at hSV
  obtain ⟨hS, hI⟩ := hv
  have hS' : capA st sB (cslotAddrA κsrc) = .Frame ptr size rights false mp ep asid va := by rw [hκsrc]; exact hS
  have hwf : CapWfA fr := by
    have h := JB.capWfA (y := cslotAddrA κsrc) hsrcSlot
    rw [hS'] at h
    obtain ⟨hr1', hr3', -, hsp⟩ := h
    exact ⟨hr1', hr3', by simp, hsp⟩
  have hw' : CapRt.EncWf fr := by
    have h : CapRt.EncWf (capAtA (L.mem sB) (cslotAddrA κsrc)) := CapRt.decodeF_encWf _ _
    rw [capAtA_eq (st := st), hS'] at h
    have hc0 : CapRt.Canonical 0#u64 := Or.inl fun j hj _ => by simp
    have h' : CapRt.EncWf (.Frame ptr size rights false mp ep asid va) := h
    show CapRt.EncWf (.Frame ptr size rights false false false 0#u64 0#u64)
    cases ep <;> (simp only [CapRt.EncWf] at h' ⊢; exact ⟨h'.1, h'.2.1, by simp, hc0⟩)
  have hno : ¬ IrqNodeA (L.ksb sB) (fl4Ptr sl.1) := by
    change ¬ IrqNodeA (L.ksb sB) (fl4Ptr (specPtr t))
    rw [fl4Ptr_specPtr]
    intro h
    have := JB.j.1.place.irqK ht h
    cases this
  -- the buffer's kernel address: liveness, alignment and the 128-word agreement
  obtain ⟨hptrAl, hl⟩ := bufLiveOfFrameA JB.sys.ent.heap JB.sys.sysl.ly.h0 JB.sys.sysl.sys.fr hsrcOS hS hbits hbal hbn
  have hw1024 := hl.2.1
  have faB : FrAgA st OS Ag sB σB :=
    FrAgA.stepA fa (fun b lv => FrameWordLive.keepA hkeepB lv)
      (fun b al lv => mem_wr_ne' aM al fun e =>
        frameWord_ne_ibA Jd.sys.ent.heap Jd.sys.sysl.sys.fr hta htT lv e) rfl
  have hagB : ∀ k : U64, k.val < 128 → (L.mem sB (bufW (bufAddrOfA ptr baddr bits) k)).bv =
      loadWordAt σB.machineState.underlyingMemory (specPtr (bufW (bufAddrOfA ptr baddr bits) k)) :=
    fun k hk => faB _ (hsub ⟨k, hk, rfl⟩) (bufW_alignedLiveA hw1024 hk) (hl.2.2 k hk)
  have hxOS : cslotAddrA κsrc ∈ OS := by rw [hκsrc]; exact hsrcOS
  have hxy : cslotAddrA κsrc ≠ cslotAddrA sl := by rw [hκsrc]; exact hneS
  have hsc0 : capA st sB (cslotAddrA κsrc) ≠ .Null := by rw [hS']; simp
  have hdecIns : ∀ s2, cdt.insert st sB fr (cslotAddrA κsrc) (cslotAddrA sl) = ok s2 →
      L.curW s2 = L.curW sB ∧
      ∀ s', (if t = L.curW s2 then sched.reschedule_required st s2 else ok s2) = ok s' →
      tcb.install_buffer st ar s a t slot baddr (fr, src) = ok (.Ok (), s', ad) := fun s2 h2 => by
    have hc2 : L.curW s2 = L.curW sB := by
      have h := cdt.insert.curWA JB.sys.ent.os syslB.sys.stz.1.1.mdbS blk' hxOS hdOS hxy (JB.delCanG _ hdOS)
        hsc0 hw'
      rw [h2, WP.spec_ok] at h
      exact h
    refine ⟨hc2, fun s' h => ?_⟩
    rw [hκsrc] at h2
    rw [tcbInstallBuffer_liveA hdest hdel0 hBuf hSV h2, h]
    simp only [bind_ok]
  have hIP : ∀ G', cdt.insert st sB fr (cslotAddrA κsrc) (cslotAddrA sl) ⦃ s2 => SysL st H Z.Cs OS ia ie s2 ∧
      SymL st H Z.Cs s2 ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s2 ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) { Z with G := G', Q := Q, R := Rl, hw := hw } H OS s2 σ' m' ⦄ := fun G' => by
    have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
    have hhp := JB.sys.ent.heap
    exact JB.insertP1A hA hPl (x := cslotAddrA κsrc) (y := cslotAddrA sl) (nc := fr) hxOS hdOS hxy
      (JB.delCanG _ hdOS) hnullB
      (Or.inr ⟨Or.inr ⟨ptr, size, rights, false, false, 0#u64, 0#u64, hfr⟩,
        ⟨fun _ _ _ _ h => (by rw [hfr] at h; cases h), fun _ _ _ h => (by rw [hfr] at h; cases h)⟩⟩)
      (by rw [← hslotIdx]; exact tcb_slot_notEptS hhp htT hi (by simp [layout.tcb.SLOT_BUFFER]))
      ⟨slot, hslot, by rw [hI, ← hslotIdx]; exact CovZ.tcbSlot hhp htT hi⟩ hw' (by simp [hfr])
      (by rw [hS']; exact InsC.frame) (fun _ _ h => by rw [hS'] at h; cases h) (by rw [hS']; rfl) G'
  have hibw : L.mem sB (ibWordA t) = baddr := by rw [ibWordA_eq]; exact L.mem_wr_same aM
  have hspecB : ∀ x, σB.kheap (specPtr t) = some (.tcb x) → x.tcbIpcBuffer = baddr.bv := fun x hx => by
    have e : σB.kheap (specPtr t) = some (.tcb { yd with tcbIpcBuffer := baddr.bv }) := by
      simp [hσB, bufStateVA, updKSc_kheap, Function.update_apply]
    rw [e] at hx
    cases hx
    rfl
  obtain ⟨s2, σ2, hs2, hm, hbk, -, J2⟩ := JStage3A.capInsertTcbBufA (hrd := by rw [hfr]; exact RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h))) (J := JB) κsrc sl (ps := ps) ⟨hss1, hss2⟩
    (t0 := t) ht hsl (by rw [hS']; simp) hnullB (JB.delCanG _ hdOS)
    (nc := fr) (anc := absCapA fr) hwf (CapEqA.of_abs rfl) hw' (by simp [hfr])
    (by rw [hS']; exact Fl4ProofsA64.P3.DerivA.frame ptr size rights false mp ep asid va rights false false 0#u64 0#u64)
    (by rw [hS']; exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ h => by simp [hfr] at h⟩)
    (by rw [hS']; trivial) (by rw [hS']; rfl) (by rw [hS']; rfl) (by rw [hS']; exact Or.inl rfl)
    (fun r b' rs h _ => by
      rw [hS'] at h
      rcases h with h | h <;> simp [absCapA, absFrameE] at h)
    (fun i h => by rw [hS'] at h; cases h) (fun i h => by simp [hfr] at h) (fun i h => by simp [hfr] at h)
    (fun q k j h => by rw [hS'] at h; cases h) (fun h => by rw [hS'] at h; simp [isUtA] at h) (Or.inl hno)
    (fun _ => by simp [hfr, CapValidA])
    ⟨fun _ _ h => by simp [hfr, absCapA, absFrameE] at h, fun _ h => by simp [hfr, absCapA, absFrameE] at h,
      by simp [NoHiPtV, hfr, absCapA, absFrameE]⟩
    hl hagB ⟨ptr, size, rights, false, 0#u64, 0#u64, bits, rfl, hbits, hptrAl, rfl, hbal⟩ hibw hspecB
    (fun s2 h2 => by
      have h := hIP Gd
      rw [h2, WP.spec_ok] at h
      exact h.2.1)
    (fun s2 h2 => by
      have h := hIP Gd
      rw [h2, WP.spec_ok] at h
      exact h.1)
    (fun s2 σ2 h2 _ => by
      have h := hIP (insGA Gd (cslotAddrA κsrc) (cslotAddrA sl)
        (insBA σB κsrc (absCapA fr) (absCapA (capA st sB (cslotAddrA κsrc)))))
      rw [h2, WP.spec_ok] at h
      exact h.2.2.2.2 σ2 m)
  have wk := (capInsert_skA _ _ _ σB ((), σ2) hm).toDWkA
  have B2 := BodyOKA.stepA B1 (delStep_ofKeepA hbk wk.off wk.ctSc)
  obtain ⟨hc2, hd2⟩ := hdecIns s2 hs2
  obtain ⟨s', σ', Ac3, hs', hlast, J3, B3, c3⟩ := tail _ _ _ _ s2 σ2 J2 (hc2.trans hcurB) B2
    (PreO.trans (R := DSkA) dskB (capInsert_skA _ _ _ σB ((), σ2) hm))
  exact ⟨_, _, _, σ', hd2 s' hs', _, Q, Rl, hw, Ac3, _, _, J3, Or.inl ⟨rfl,
    bufSpec_okA κs baddr (some (absCapA fr, κsrc)) hspec hyd
      (bufMidInsA mS (by rw [eS hS]; exact hsameF) mI (by rw [eI hI]; exact hsameT) hm) hlast, B3, c3⟩⟩

end

end

end Fl4ProofsA64.P3
