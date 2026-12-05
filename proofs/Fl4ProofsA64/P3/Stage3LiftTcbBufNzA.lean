/-
P3 (aarch64, A64-P3 setipcbuf): **TCB SetIPCBuffer with a non-zero address on another thread, at the record**.

* **`bufLiveOfFrameA`**: a live non-device frame cap of an `OS` slot, with a 1024-aligned user address `baddr ≠ 0`, gives the
  kernel address `bufAddrOfA ptr baddr bits` of the buffer: `BufLiveA` (non-zero because the heap has no object at 0)
  and the frame's alignment `ptr % 2^bits = 0` (from `FrameOK` and `HeapOK.align`).
* **`frameWord_ne_ibA`**: a live frame word is not the IPC-buffer word `[t + 3512]` of a TCB.
* **`bufMid*A`**: the middle of the spec's `invoke_tcb` for the buffer (the two `check_cap_at`s and `cap_insert`),
  for the three outcomes (source changed, invoked slot changed, insert).
* **`JSyscallA.setIpcBufNzA`**: `decode_invocation` on a Thread cap with the SetIPCBuffer label, a non-zero 1024-aligned
  address and a non-device Frame source: `restartDelGA` on `Ag` = the 128 words of the new buffer, the delete of slot 2,
  `set_ipc_buffer baddr` (`setIpcBuf_stepVA`), `still_valid`, then `cdt::insert` of the unmapped copy
  (`capInsertTcbBufA`, growing `Bf`; the P1 facts at the post-insert state from `JStage3A.insertP1A`) when it holds;
  then `reschedule_required` when the target is the current thread (`JStage3A.reschedSelf_stepA`).

Named premises: those of `JSyscallA.setIpcBufZeroA`, and the entry agreement `hag` ([S], Architect ruling (b'): the 128
words of the new buffer agree between the store and the spec's user memory at entry). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbBufStepsA
import Fl4ProofsA64.P3.Stage3TcbReschedA
import Fl4ProofsA64.P3.Stage3InsP1A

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
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 16000000 in
/-- **TCB SetIPCBuffer with a non-zero address on another thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setIpcBufNzA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t src baddr ptr rights asid va bits : U64} {size : capability.FrameSize} {mp ep : Bool}
    {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
    (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok baddr) (hbn : baddr ≠ 0#u64)
    (hbal : baddr.val % 1024 = 0)
    (hsrcF : capA st s src = .Frame ptr size rights false mp ep asid va) (hbits : size.bits = ok bits)
    (hag : FrAgA st OS {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} s σ)
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun _ => .threadControlCaps (specPtr t) κs none none none none
        (some (Fl4SpecA64.dataToVref baddr.bv,
          some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), κsrc)))) r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  obtain ⟨hsrcM, hsrc0⟩ := tcbExtra0_memA he
  have hsrcOS : src ∈ OS := hext _ hsrcM hsrc0
  obtain ⟨ss', ps, hss1, hss2, hss3, -⟩ := J.toJStage3A.cnSlot_of_covA (hSC _ hsrcM hsrc0)
  have ess : κsrc = ss' :=
    cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hss1, Or.inl hss2⟩ (hκsrc.trans hss3.symm)
  subst ess
  obtain ⟨si', pi, hsi1, hsi2, hsi3, -⟩ := J.toJStage3A.cnSlot_of_covA hcov
  have esi : κs = si' :=
    cslotAddrA_inj J.j.1.place hAκ ⟨pi, hsi1, Or.inl hsi2⟩ (hκ.trans hsi3.symm)
  subst esi
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 2) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 2, by decide, rfl⟩⟩
  have sbw : cslotAddrA sl = sbWordA t := by
    unfold cslotAddrA
    show slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 2)) = _
    rw [ofBl_tcbIdx 2 (by decide), bufSlot_eqA]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (cslotAddrA sl) := by
    rw [sbw]; simp [obj.Tcb.slot, lift, sbWordA]
  have hslotIdx : slotIdx t layout.tcb.SLOT_BUFFER = cslotAddrA sl :=
    ok_inj_ff ((tcb_slot_val t _).symm.trans hdest)
  have hneS : src ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAsrc hAd (hκsrc.trans e)
    have e1 : specPtr ps = specPtr t := by rw [← hss1, h]
    rw [specPtr_inj e1, hthT] at hss2
    cases hss2
  have hneI : slot ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAκ hAd (hκ.trans e)
    have e1 : specPtr pi = specPtr t := by rw [← hsi1, h]
    rw [specPtr_inj e1, hthT] at hsi2
    cases hsi2
  obtain ⟨xr, heq, hset, D1, hdelWP⟩ := J.restartDelGA s a σ m hPl hCnt hslot hcov hext P hCl hCs hag sl hAd
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hslot hcov hext
  have e1 : stUpdA σ σ.curThread xr .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, heq]
  obtain ⟨⟨r, sd, ad⟩, hdel0, σd, Gd, Dd, hres, hW⟩ := spec_existsA hdelWP
  have sysd := J.sysDelSlotA hA hPl hslot hcov hext hcap layout.tcb.SLOT_BUFFER (by simp [layout.tcb.SLOT_BUFFER])
    hstall hr (r := r) (sd := sd) (ad := ad) (by rw [hslotIdx]; exact hdel0)
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hdecFin := fun (rr : core.result.Result Unit error.Exc) (s3 : S) (a3 : A)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (rr, s3, a3)) (σ3 : Fl4SpecA64.State Unit) =>
    J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
      (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmDelQ])
      (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σ3 m
  -- the derived frame
  set fr : capability.Cap := .Frame ptr size rights false false false 0#u64 0#u64 with hfr
  have hCapF : obj.Slot.cap st src s = ok (.Frame ptr size rights false mp ep asid va) :=
    (capA_eq s src).trans (by rw [hsrcF])
  have hal : isAligned baddr.bv msgAlignBits := bufAligned_ofModA baddr hbal
  have hder : tcb.derive_for_buffer st s baddr src = ok (.Ok (fr, src)) := by
    rw [tcbDeriveBuffer_frameA hbn hCapF]
    simp only [tcbBufferCheck_nativeA, bind_ok, Bool.false_eq_true, ite_false, hal, ite_true, hfr]
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.install_buffer st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot baddr (fr, src) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetIPCBuffer_selectedA (sel := (fr, src)) hstall he harg hder hr]
  rcases hres with ⟨hr1, hnull, hspec, hch⟩ | ⟨hr1, hspec⟩
  swap
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, -⟩, hpre⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd, -⟩ := X.toStage3FrA sysd.1 sysd.2 sv
    have hdecP : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Err .Preempted, sd, ad) := by
      rw [hdecBase]
      simp only [tcb.install_buffer, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
    refine ⟨.Err .Preempted, sd, ad, hdecP, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw,
      Ac', Bf', stack', Jd, Or.inr ⟨rfl, fun _ => ?_, hpre.1, hpre.2.1⟩⟩
    rw [e1] at hspec
    exact setIpcBufG_invokeErrA _ _ _ hspec
  subst hr1
  obtain ⟨⟨⟨-, X, sv⟩, -⟩, Binv, Own⟩ := hW
  have sactd : SActA σd := by
    obtain ⟨⟨_, _, _, _, _, _, JT, -⟩, -⟩ := X
    exact JT.sact
  obtain ⟨Q, R, hw, Ac', Bf', stack', Jd, fa⟩ := X.toStage3FrA sysd.1 sysd.2 sv
  rw [e1] at hspec
  have ht' : t ∈ ({ Z with G := Gd, Q := Q, R := R, hw := hw } : XSetsA).T := ht
  obtain ⟨yd, hyd, -⟩ := Jd.mcp t ht'
  have hnb := ipcBufNone_ofNullA Dd.rel hthT hyd (by rw [← sbw]; exact hnull)
  obtain ⟨blk', K⟩ := Jd.setIpcBuf_stepVA (t := t) ht' hyd hnb baddr hbal
  have hcurd : L.curW sd = L.curW s :=
    specPtr_inj ((Jd.j.1.sch.curThread).symm.trans (Binv.2.1.trans hcur0))
  have hta : TcbAddr t := Jd.sr.core.tcbs t ht'
  have aM : Aligned (wa t 3512#u64) := field_aligned hta (K := 3512#u64) (by simp) (by simp)
  have vM : (wa t 3512#u64).val = t.val + 3512 := by
    show (wa t 3512#u64).val = _
    rw [Notif.tfield_val hta (by decide : (3512#u64 : U64).val < 4096)]; rfl
  have hcurw : L.curW (L.wr sd (wa t 3512#u64) baddr) = L.curW sd := by
    have hq := Jd.sys.ent.bxi.1.choose_spec.choose_spec
    have hn : NodePlaced st H.tcbs sd (L.cpu sd) := hq.nodes _ hq.cur
    have c0 : layout.node.CUR_THREAD.val < 4288 := by simp
    have al : Aligned (wa t 3512#u64) := aM
    have hw' : WritesIn st sd (L.wr sd (wa t 3512#u64) baddr) (· = wa t 3512#u64) := writesIn_wr al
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
  -- the P1 facts at the state after the buffer write
  have wW : WritesIn st sd sB (SchedStepNWA (st := st) N E Rp
      ({ Z with G := Gd, Q := Q, R := R, hw := hw } : XSetsA) m σd sd) :=
    (writesIn_wr aM).mono fun b hb => by
      subst hb
      exact Or.inl (Or.inr (tcbStepWA_of_off Jd.iplaced.e.tcb ht' 3512 (by omega) (by omega) (by omega)
        (by omega) vM))
  obtain ⟨syslB, symLB⟩ := J.sysDelBufSetA hA hPl hslot hcov hext hcap hstall hr
    (by rw [hslotIdx]; exact hdel0) baddr hbal
  obtain ⟨userB, -, j7B⟩ := Jd.p1StepSyA hA hPl wW ⟨syslB, symLB⟩ blk'
  have JB := K syslB symLB userB (j7B σB m)
  have hkeepB : ∀ y ∈ OS, capA st sB y = capA st sd y := fun y hy => (OSKeep.capA (Jd.osKeep_stepNA wW) hy)
  -- the source, the invoked slot and the destination after the delete
  have hkeepS : capA st sd src = .Frame ptr size rights false mp ep asid va ∨ capA st sd src = .Null ∨
      HomeZA st sd src := by
    rcases hch src hsrcOS hneS with h | h | h
    · exact Or.inl (h.trans hsrcF)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hkeepI : capA st sd slot = .Thread t ∨ capA st sd slot = .Null ∨ HomeZA st sd slot := by
    rcases hch slot hslot hneI with h | h | h
    · exact Or.inl (h.trans hcap)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hkeepSB : capA st sB src = .Frame ptr size rights false mp ep asid va ∨ capA st sB src = .Null ∨
      HomeZA st sB src := by
    rcases hkeepS with h | h | ⟨zt, k, h⟩
    · exact Or.inl ((hkeepB src hsrcOS).trans h)
    · exact Or.inr (Or.inl ((hkeepB src hsrcOS).trans h))
    · exact Or.inr (Or.inr ⟨zt, k, (hkeepB src hsrcOS).trans h⟩)
  have hkeepIB : capA st sB slot = .Thread t ∨ capA st sB slot = .Null ∨ HomeZA st sB slot := by
    rcases hkeepI with h | h | ⟨zt, k, h⟩
    · exact Or.inl ((hkeepB slot hslot).trans h)
    · exact Or.inr (Or.inl ((hkeepB slot hslot).trans h))
    · exact Or.inr (Or.inr ⟨zt, k, (hkeepB slot hslot).trans h⟩)
  have hSV := tcbStillValidFr_keptA (st := st) sB t slot src hsrc0 ptr rights asid va size mp ep hkeepSB hkeepIB
  have hdOS : cslotAddrA sl ∈ OS := J.j5.2.1 _ (hAd.isSlot J.j.1.place)
  have hnullB : capA st sB (cslotAddrA sl) = .Null := (hkeepB _ hdOS).trans hnull
  have hsrcSlot : IsSlotA Z.th (cslotAddrA κsrc) := hAsrc.isSlot J.j.1.place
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
  have hnSpec : absCapA fr ≠ .nullCap := by simp [hfr, absCapA, absFrameE]
  have hsameT : fl4TcbSameObject (.threadCap (specPtr t)) (.threadCap (specPtr t)) := by
    simp [fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  have hsameF : fl4TcbSameObject (absCapA fr) (absCapA (.Frame ptr size rights false mp ep asid va)) := by
    cases ep <;> simp [ExtArchCap.stage2FrameCap, ExtArchCap.objRef, hfr, absCapA, absFrameE, ArchCap.isFrameCap, ArchCap.acapObj, ArchCap.acapRights, ArchCap.acapFsize, archCapIsDevice, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap,
      isThreadCap, objRefOf]
  have kstep : DelStepA σd σB := by
    have dsk : DSkA σd σB :=
      DSkA.upd (p := specPtr t) (o := .tcb yd) (o' := .tcb { yd with tcbIpcBuffer := baddr.bv }) hyd
        (fun y k h => by cases h) (fun y k h => by cases h)
        (fun x'' h => ⟨yd, rfl, by rw [← KernelObject.tcb.inj h]; exact ⟨rfl, Or.inl rfl, rfl⟩⟩)
    exact (DelStepA.ofWk Jd.sinv.curSc dsk.toDWkA (Or.inl dsk) dsk.ch).1
  have B1 := BodyOKA.stepA Binv kstep
  have dskB : DSkA σd σB :=
    DSkA.upd (p := specPtr t) (o := .tcb yd) (o' := .tcb { yd with tcbIpcBuffer := baddr.bv }) hyd
      (fun y k h => by cases h) (fun y k h => by cases h)
      (fun x'' h => ⟨yd, rfl, by rw [← KernelObject.tcb.inj h]; exact ⟨rfl, Or.inl rfl, rfl⟩⟩)
  -- the conditional reschedule, from the record before it
  have tail : ∀ (G2 : MdbGhostA) (Ac2 : Set U64) (Bf2 : Set (U64 × Fl4SpecA64.Word)) (stack2 : U64 → List U64)
      (sf : S) (σf : Fl4SpecA64.State Unit),
      JStage3A st AR { Z with G := G2, Q := Q, R := R, hw := hw } H OS U Ac2 Pp Tb Lv ia ie N E Rp Bf2 stack2 κ n
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) sf ad σf m →
      L.curW sf = L.curW s → DelBodyInvA σ.curThread m σf → DSkA σd σf →
      (∀ s', (if t = L.curW sf then sched.reschedule_required st sf else ok sf) = ok s' →
        syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (.Ok (), s', ad)) →
      ∃ s' σ' Ac' Bf' stack',
        syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
          ok (.Ok (), s', ad) ∧
        ((σf.curThread ≠ specPtr t ∧ σ' = σf) ∨
          (σf.curThread = specPtr t ∧ ((), σ') ∈ (rescheduleRequired (Z := Unit) σf).1)) ∧
        JStage3A st AR { Z with G := G2, Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
          (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' ad σ' m ∧
        DelBodyInvA σ.curThread m σ' := by
    intro G2 Ac2 Bf2 stack2 sf σf Jf hcf Bd dsk hd
    have hct : σf.curThread = specPtr (L.curW sf) := Jf.sr.sch.curThread
    by_cases hself : t = L.curW sf
    swap
    · refine ⟨sf, σf, _, _, _, hd sf (if_neg hself), Or.inl ⟨fun e => hself ?_, rfl⟩, Jf, Bd⟩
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
    obtain ⟨s', σ', hr', -, hres', eσ, K⟩ := Jf.reschedSelf_stepA sact nsw
    have hd' := hd s' ((if_pos hself).trans hr')
    obtain ⟨-, Ac', sysl', symL', -, userOK', j7'⟩ := hdecFin _ s' ad hd' σ'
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
    exact ⟨s', σ', _, _, _, hd', Or.inr ⟨hct.trans (by rw [← hself]), by rw [hres']; exact Set.mem_singleton _⟩,
      K sysl' symL' userOK' j7', BodyOKA.stepA Bd k⟩
  by_cases hv : capA st sB src = .Frame ptr size rights false mp ep asid va ∧ capA st sB slot = .Thread t
  swap
  · -- `still_valid` fails: no insert
    rw [decide_eq_false hv] at hSV
    obtain ⟨s', σ', Ac2, Bf2, stack2, hdecOk, hlast, J2, B2⟩ := tail Gd Ac' Bf' stack' sB σB JB hcurB B1 dskB
      (fun s' h => by rw [hdecBase, tcbInstallBuffer_skipA hdest hdel0 hBuf hSV, h]; simp only [bind_ok])
    refine ⟨.Ok (), s', ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ', hx', rfl, hset', Gd, Q, R, hw, Ac2, Bf2,
      stack2, J2, Or.inl ⟨rfl, fun _ => ?_, B2.1, B2.2.1⟩⟩
    refine setIpcBufG_invokeA _ baddr hspec hyd ?_ hlast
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
  have hP := JB.j.1.place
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
    have := JB.j.1.place.irqK hthT h
    cases this
  -- the buffer's kernel address: liveness, alignment and the 128-word agreement
  obtain ⟨hptrAl, hl⟩ := bufLiveOfFrameA JB.sys.ent.heap JB.sys.sysl.ly.h0 JB.sys.sysl.sys.fr hsrcOS hS hbits hbal hbn
  have hw1024 := hl.2.1
  have faB : FrAgA st OS {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} sB σB :=
    FrAgA.stepA fa (fun b lv => FrameWordLive.keepA hkeepB lv)
      (fun b al lv => mem_wr_ne' aM al fun e =>
        frameWord_ne_ibA Jd.sys.ent.heap Jd.sys.sysl.sys.fr hta htT lv e) rfl
  have hagB : ∀ k : U64, k.val < 128 → (L.mem sB (bufW (bufAddrOfA ptr baddr bits) k)).bv =
      loadWordAt σB.machineState.underlyingMemory (specPtr (bufW (bufAddrOfA ptr baddr bits) k)) :=
    fun k hk => faB _ ⟨k, hk, rfl⟩ (bufW_alignedLiveA hw1024 hk) (hl.2.2 k hk)
  have hdOS' : cslotAddrA sl ∈ OS := hdOS
  have hxOS : cslotAddrA κsrc ∈ OS := by rw [hκsrc]; exact hsrcOS
  have hxy : cslotAddrA κsrc ≠ cslotAddrA sl := by rw [hκsrc]; exact hneS
  have hsc0 : capA st sB (cslotAddrA κsrc) ≠ .Null := by rw [hS']; simp
  have hdecIns : ∀ s2, cdt.insert st sB fr (cslotAddrA κsrc) (cslotAddrA sl) = ok s2 →
      L.curW s2 = L.curW sB ∧
      ∀ s', (if t = L.curW s2 then sched.reschedule_required st s2 else ok s2) = ok s' →
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s', ad) := fun s2 h2 => by
    have hc2 : L.curW s2 = L.curW sB := by
      have h := cdt.insert.curWA J.sys.ent.os syslB.sys.stz.1.1.mdbS blk' hxOS hdOS' hxy (J.delCanA _ hdOS')
        hsc0 hw'
      rw [h2, WP.spec_ok] at h
      exact h
    refine ⟨hc2, fun s' h => ?_⟩
    rw [hκsrc] at h2
    rw [hdecBase, tcbInstallBuffer_liveA hdest hdel0 hBuf hSV h2, h]
    simp only [bind_ok]
  have hIP : ∀ G', cdt.insert st sB fr (cslotAddrA κsrc) (cslotAddrA sl) ⦃ s2 => SysL st H Z.Cs OS ia ie s2 ∧
      SymL st H Z.Cs s2 ∧ Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s2 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s2 ∧
      ∀ σ' m', J7A st (J7R2A st ar hPl.ipa) { Z with G := G' } H OS s2 σ' m' ⦄ := fun G' => by
    have hi : layout.tcb.SLOT_BUFFER.val < 7 := by simp [layout.tcb.SLOT_BUFFER]
    have hhp := JB.sys.ent.heap
    exact JB.insertP1A hA hPl (x := cslotAddrA κsrc) (y := cslotAddrA sl) (nc := fr) hxOS hdOS' hxy
      (J.delCanA _ hdOS') hnullB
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
  obtain ⟨s2, σ2, hs2, hm, hbk, -, J2⟩ := JStage3A.capInsertTcbBufA (J := JB) κsrc sl (ps := ps) ⟨hss1, hss2⟩
    (t0 := t) hthT hsl (by rw [hS']; simp) hnullB (J.delCanA _ hdOS')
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
      have h := hIP Z.G
      rw [h2, WP.spec_ok] at h
      exact h.2.1)
    (fun s2 h2 => by
      have h := hIP Z.G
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
  obtain ⟨s', σ', Ac2, Bf2, stack2, hdecOk, hlast, J3, B3⟩ := tail _ _ _ _ s2 σ2 J2 (hc2.trans hcurB) B2
    (PreO.trans (R := DSkA) dskB (capInsert_skA _ _ _ σB ((), σ2) hm)) hd2
  refine ⟨.Ok (), s', ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ', hx', rfl, hset', _, Q, R, hw, Ac2, Bf2,
    stack2, J3, Or.inl ⟨rfl, fun _ => ?_, B3.1, B3.2.1⟩⟩
  refine setIpcBufG_invokeA _ baddr hspec hyd ?_ hlast
  exact bufMidInsA mS (by rw [eS hS]; exact hsameF) mI (by rw [eI hI]; exact hsameT) hm

end

end

end Fl4ProofsA64.P3
