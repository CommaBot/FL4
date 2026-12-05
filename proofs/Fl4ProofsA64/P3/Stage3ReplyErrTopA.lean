/-
P3 (aarch64, A64-P3 Lift 1b, 4b): **`invocationA`'s `hErr`**, the code after a decode `Err`.

* `replyErr_walkA`: `reply_error` of a record TCB against `fl4ReplyFromKernelError true` (one outcome).
* `JStage3A.replyErrA`: that walk at the unified record: `A64RelS3` at the spec's outcome (P1 from
  `reply_error.rpw`, J7 by the fixed-witness step, the rest from the IPC views).
* `DecErrSpecA` [J]: **the spec decoder's error correspondence** (every cap kind): a non-preempted decode `Err` is a
  syscall error the spec decode of the same invocation also returns.
* `DecErrKeepA` [J]: such an `Err` keeps the store and the arch relation. Proved for the non-arch caps and IRQ control
  (`DecErrKeepA.of_arch`), so only the arch decoders remain.
* `JSyscallA.hErrA`: `invocationA`'s `hErr` from these two, with `rep = true` (FL4's
  `KERNEL_INVOCATION_REPORT_ERROR_IPC`).

Named premises: [J] `DecErrSpecA`, [J] the arch part of `DecErrKeepA`; [P] `ArchTotal`, `ArchPlat`, `MsiKeepA`;
[S] `hCs`, `numNodes = 1` (non-arch decoder stalls). New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyErrA
import Fl4ProofsA64.P3.Stage3ReplyErrGlueA
import Fl4ProofsA64.P3.Stage3WrapA
import Fl4ProofsA64.P3.Stage3DispErrA
import Fl4ProofsA64.P3.Stage3SiteA
import Fl4ProofsA64.P3.Stage3ScopeA
import Fl4ProofsA64.P3.IrqInvokeDispatchA
import Fl4ProofsA64.P3.Stage3J7StepA
import Fl4ProofsA64.P1.S1aCReplyErr
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

private theorem dbg_idxA : syscall.DEBUG_MESSAGE_START + 1#u64 = ok 7#u64 := by
  unfold syscall.DEBUG_MESSAGE_START
  obtain ⟨z, hz, hv⟩ := spec_existsA (U64.add_spec (x := 6#u64) (y := 1#u64) (by scalar_tac))
  rw [hz]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [hv]; rfl))

/-- **FL4's `reply_error` against the spec's error reply** (module docstring). -/
theorem replyErr_walkA {R7 : Set U64 → JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R7) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (e : error.SysError)
    (e' : SyscallError) (hrel : VsErrRelA (.Sys e) e') :
    syscall.reply_error st s t e ⦃ s' => ∃ σ',
      fl4ReplyFromKernelError (Z := Unit) true (specPtr t) (msgFromSyscallError e') σ = ({((), σ')}, False) ∧
      ErrShapeA σ (specPtr t) x (BufBytesA (ipcBufOfA true x)) σ' ∧
      TcbIpcViewsA st Z m κ N E Rp Bf stack s' σ' ∧ WritesIn st s s' (RepW Bf t) ∧
      WritesIn st s s' (EWrite Z.T E Rp Bf) ⦄ := by
  have hth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  have hP := J.iplaced
  have P := J.ipcPlace
  have V : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ :=
    ⟨⟨Z.Q, Z.R, J.sr⟩, J.ntfn, J.ep, J.reply, J.mcp, J.yieldRel⟩
  obtain ⟨w, ew, hz, hbm⟩ := spec_existsA (lookup_buf_full s σ J.j.1.st hth ht hk J.bufCover J.bufNative true)
  obtain ⟨c, ec, hcl, hcm⟩ := error_codeA e e' hrel
  have hlen := msgErr_lenA e'
  set lab := (msgFromSyscallError e').1 with hlab
  set ms := (msgFromSyscallError e').2 with hms
  have emsg : msgFromSyscallError e' = (lab, ms) := rfl
  have eB : layout.reg.BADGE = regIdxA .x0 := by simp [layout.reg.BADGE, layout.reg.X0, regIdxA]
  -- the badge register
  set x1 := Notif.setReg x .x0 (0#u64 : U64).bv with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  set s1 := L.wr s (Endp.regA t (regIdxA .x0)) 0#u64 with hs1
  obtain ⟨V1, w1, w2⟩ := regW_stepA (st := st) hP P ht (s0 := s) V (WritesIn.refl _ _) (WritesIn.refl _ _) hk .x0 0#u64
  have hk1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1, updK]
  have elk : lookupIpcBuffer (Z := Unit) true (specPtr t) σ = ({(ipcBufOfA true x, σ)}, False) :=
    lookupIpcBuffer_oneA hk
  have ebadge : asUser (Z := Unit) (specPtr t) (setRegister badge_register 0) σ = ({((), σ1)}, False) :=
    asUser_setReg_oneA hk _ _
  have notData : ∀ (y : Tcb) sz, (KernelObject.tcb y) ≠ .archObj (.dataPage false sz) := fun _ _ h => by cases h
  unfold syscall.reply_error
  rw [ew, bind_ok, eB, ut_set_regA, bind_ok]
  change (syscall.error_mrs st s1 t w e >>= _) ⦃ _ ⦄
  cases ho : ipcBufOfA true x with
  | some sb =>
    have hm : (w, sb) ∈ Bf := hbm sb ho
    have h0 : w ≠ 0#u64 := fun h => by have := hz.1 h; rw [ho] at this; cases this
    have I0 : ErrInvA (st := st) Z m κ N E Rp Bf stack t s (mrState σ1 (specPtr t) x1 sb) s1 [] := by
      unfold ErrInvA
      rw [mrState_nil hk1 sb]
      exact ⟨V1, w1, w2⟩
    refine WP.spec_bind (error_mrs_genA (errSetMr_bufA (st := st) hP P ht (bp := (w, sb)) hm h0) rfl I0 e e' hrel) ?_
    rintro ⟨len, s2⟩ ⟨hl, V2, w1', w2'⟩
    try simp only [WP.uncurry'_pair]
    rw [← hms] at hl V2
    simp only [id] at hl
    set σ2 := mrState σ1 (specPtr t) x1 sb ms with hσ2
    set x2 := withRegs x1 (mrRegs x1.tcbArch.tcbContext.userRegs ms) with hx2
    have hk2 : σ2.kheap (specPtr t) = some (.tcb x2) := mrState_kheap _ _ _ _ _
    have h7 : (7#u64 : U64).val < 128 := by simp
    have hbuf := V2.ep.buf (w, sb) hm 7#u64 h7
    set wd := L.mem s2 (bufW w 7#u64) with hwd
    set v := wd &&& ~~~255#u64 with hv
    obtain ⟨V3, hW3⟩ := bufWordW_viewsA hP P V2 hm h7 v
    set s3 := L.wr s2 (bufW w 7#u64) v with hs3
    set σ3 := setUm σ2 (storeMem σ2.machineState.underlyingMemory (bufAddr sb 7) v.bv) with hσ3
    have hk3 : σ3.kheap (specPtr t) = some (.tcb x2) := hk2
    have hw7 : BufW Bf (bufW w 7#u64) := ⟨(w, sb), hm, _, h7, rfl⟩
    have w13 : WritesIn st s s3 (RepW Bf t) :=
      (w1'.trans (writesIn_wr (hP.e.balign _ hw7) (v := v))).mono fun b h => h.elim id (fun e => Or.inr (e ▸ hw7))
    have w23 : WritesIn st s s3 (EWrite Z.T E Rp Bf) := (w2'.trans hW3).mono fun _ h => h.elim id id
    set len1 := wa len 1#u64 with hlen1
    have hl1 : len1.val = ms.length + 1 := by
      simp [len1, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits, hl]; omega
    obtain ⟨mi, emi, hmi⟩ := spec_existsA (to_word_specA c len1 (by omega))
    set x4 := Notif.setReg x2 msg_info_register mi.bv with hx4
    obtain ⟨V4, w14, w24⟩ := regW_stepA (st := st) hP P ht V3 w13 w23 hk3 msg_info_register mi
    set σ4 := updK σ3 (specPtr t) (.tcb x4) with hσ4
    have hne : (w != 0#u64) = true := by simpa using h0
    have eget : msg.buf_get st s2 w 7#u64 = ok wd := by rw [buf_get_eqA]; rfl
    have eprog : ∀ Q : S → Prop, Q (L.wr s3 (Endp.regA t (regIdxA msg_info_register)) mi) →
        (do
          let (s5, len2) ←
            if fl4_abi.config.KERNEL_INVOCATION_REPORT_ERROR_IPC then
              if w != 0#u64 then do
                let i ← syscall.DEBUG_MESSAGE_START + 1#u64
                let wv ← msg.buf_get st s2 w i
                let i1 ← lift (~~~ 255#u64)
                let i2 ← lift (wv &&& i1)
                let s4 ← msg.buf_set st s2 w i i2
                let len2 ← lift (core.num.U64.wrapping_add len 1#u64)
                ok (s4, len2)
              else ok (s2, len)
            else ok (s2, len)
          let i ← error.SysError.code e
          let mi ← msginfo.MessageInfo.new i 0#u64 0#u64 len2
          msg.set_msg_info st s5 t mi) ⦃ Q ⦄ := by
      intro Q hQ
      simp only [fl4_abi.config.KERNEL_INVOCATION_REPORT_ERROR_IPC, ↓reduceIte, hne, dbg_idxA, bind_ok, eget, lift,
        buf_set_eq]
      rw [ec]
      change (ok c >>= fun i => msginfo.MessageInfo.new i 0#u64 0#u64 len1 >>= fun mi' =>
        msg.set_msg_info st s3 t mi') ⦃ Q ⦄
      rw [bind_tc_ok]
      unfold msginfo.MessageInfo.new msg.set_msg_info
      rw [bind_tc_ok]
      change (msginfo.MessageInfo.to_word { label := c, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := len1 }
        >>= fun i => obj.Tcb.set_reg st t s3 layout.reg.MSG_INFO i) ⦃ Q ⦄
      rw [emi, bind_tc_ok, ← regIdxA_msgInfo, ut_set_regA, WP.spec_ok]
      exact hQ
    refine eprog _ ⟨σ4, ?_, ?_, V4, w14, w24⟩
    · have hal : ∀ k, k < 128 → (bufAddr sb k).toNat % 8 = 0 := fun k hk' => by
        have ev : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
          show (BitVec.ofNat 64 k).toNat = k; simp; omega
        have := (V.ep.buf (w, sb) hm ⟨BitVec.ofNat 64 k⟩ (by rw [ev]; exact hk')).2
        rwa [ev] at this
      have huf := J.replyBufFrameA ht hk true sb ho
      have huf1 : ∀ k, k < 128 → inUserFrame (bufAddr sb k) σ1 := fun k hk' =>
        inUserFrame_updK hk (notData _) _ (huf k hk')
      have huf2 : inUserFrame (bufAddr sb 7) σ2 := inUserFrame_updK hk1 (notData _) _ (huf1 7 (by omega))
      have emrs := setMrs_eq (σ := σ1) hk1 sb ms (fun q hq =>
        ⟨hal _ (mrPairs_ltA ms q hq), huf1 _ (mrPairs_ltA ms q hq)⟩)
      have eload : loadWordOffs (Z := Unit) sb (debugMessageStart + 1) σ2 = ({(wd.bv, σ2)}, False) := by
        have h := loadWordOffs_eqA σ2 sb 7 (hal 7 (by omega))
        refine h.trans ?_
        have e2 : wd.bv = loadWordAtA σ2.machineState.underlyingMemory (bufAddrA sb 7) := hbuf.1
        rw [e2]
      have estore : storeWordOffs (Z := Unit) sb (debugMessageStart + 1) (wd.bv &&& ~~~255) σ2 =
          ({((), σ3)}, False) :=
        storeWordOffs_eq σ2 sb 7 _ (hal 7 (by omega)) huf2
      have einfo : messageInfoToData ⟨natToLen (min ms.length msgMaxLength) + 1, 0, 0, lab⟩ = mi.bv := by
        have el : natToLen (min ms.length msgMaxLength) + 1 = len1.bv := by
          rw [bv_ofNat_valA len1 hl1, Nat.min_eq_left (by unfold msgMaxLength; omega)]
          simp [natToLen, BitVec.ofNat_add]
        rw [hmi, el, hcm, hcl]
        try rfl
      have eset : setMessageInfo (Z := Unit) (specPtr t)
          ⟨natToLen (min ms.length msgMaxLength) + 1, 0, 0, lab⟩ σ3 = ({((), σ4)}, False) := by
        unfold setMessageInfo
        rw [einfo]
        exact asUser_setReg_oneA hk3 _ _
      unfold fl4ReplyFromKernelError
      rw [emsg, if_pos rfl]
      dsimp only
      rw [nd_bind_oneA (show (pure (lab, ms) : SMonad Unit (Data × List Data)) σ = ({((lab, ms), σ)}, False) from rfl)]
      dsimp only
      rw [nd_bind_oneA elk, ho, nd_bind_oneA ebadge, nd_bind_oneA emrs]
      dsimp only
      rw [nd_bind_oneA eload, nd_bind_oneA estore]
      exact eset
    · refine ⟨x4.tcbArch.tcbContext, σ4.machineState.underlyingMemory, ?_, fun b hb => ?_⟩
      · simp only [σ4, σ3, σ2, σ1, mrState, setUm, updK, Function.update_idem]
        rfl
      · show storeMem (mrMem σ.machineState.underlyingMemory sb (mrPairs ms)) (bufAddr sb 7) v.bv b = _
        rw [storeBuf_offA (by omega) _ _ _ hb, mrMem_offA hb _ _ (mrPairs_ltA ms)]
  | none =>
    have hw0 : w = 0#u64 := hz.2 ho
    subst hw0
    have I0 : ErrInvA (st := st) Z m κ N E Rp Bf stack t s (mrStateNA σ1 (specPtr t) x1) s1 [] := by
      unfold ErrInvA
      rw [mrStateNA_nil hk1]
      exact ⟨V1, w1, w2⟩
    refine WP.spec_bind (error_mrs_genA (errSetMr_nobufA (st := st) hP P ht) rfl I0 e e' hrel) ?_
    rintro ⟨len, s2⟩ ⟨hl, V2, w1', w2'⟩
    try simp only [WP.uncurry'_pair]
    rw [← hms] at hl V2
    set σ2 := mrStateNA σ1 (specPtr t) x1 ms with hσ2
    set x2 := withRegs x1 (mrRegs x1.tcbArch.tcbContext.userRegs ms) with hx2
    have hk2 : σ2.kheap (specPtr t) = some (.tcb x2) := mrStateNA_kheap _ _ _ _
    simp only at hl
    obtain ⟨mi, emi, hmi⟩ := spec_existsA (to_word_specA c len (by omega))
    set x4 := Notif.setReg x2 msg_info_register mi.bv with hx4
    obtain ⟨V4, w14, w24⟩ := regW_stepA (st := st) hP P ht V2 w1' w2' hk2 msg_info_register mi
    set σ4 := updK σ2 (specPtr t) (.tcb x4) with hσ4
    simp only [fl4_abi.config.KERNEL_INVOCATION_REPORT_ERROR_IPC, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      bind_ok]
    rw [ec]
    change (ok c >>= fun i => msginfo.MessageInfo.new i 0#u64 0#u64 len >>= fun mi' => msg.set_msg_info st s2 t mi') ⦃ _ ⦄
    rw [bind_tc_ok]
    unfold msginfo.MessageInfo.new msg.set_msg_info
    rw [bind_tc_ok]
    change (msginfo.MessageInfo.to_word { label := c, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := len }
      >>= fun i => obj.Tcb.set_reg st t s2 layout.reg.MSG_INFO i) ⦃ _ ⦄
    rw [emi, bind_tc_ok, ← regIdxA_msgInfo, ut_set_regA, WP.spec_ok]
    refine ⟨σ4, ?_, ?_, V4, w14, w24⟩
    · have emrs := setMrs_eqNA (σ := σ1) hk1 ms
      have einfo : messageInfoToData ⟨natToLen (min 4 ms.length), 0, 0, lab⟩ = mi.bv := by
        have el : natToLen (min 4 ms.length) = len.bv := by
          rw [bv_ofNat_valA len hl, Nat.min_comm]; rfl
        rw [hmi, el, hcm, hcl]
        try rfl
      have eset : setMessageInfo (Z := Unit) (specPtr t) ⟨natToLen (min 4 ms.length), 0, 0, lab⟩ σ2 =
          ({((), σ4)}, False) := by
        unfold setMessageInfo
        rw [einfo]
        exact asUser_setReg_oneA hk2 _ _
      unfold fl4ReplyFromKernelError
      rw [emsg, if_pos rfl]
      dsimp only
      rw [nd_bind_oneA (show (pure (lab, ms) : SMonad Unit (Data × List Data)) σ = ({((lab, ms), σ)}, False) from rfl)]
      dsimp only
      rw [nd_bind_oneA elk, ho, nd_bind_oneA ebadge, nd_bind_oneA emrs]
      exact eset
    · refine ⟨x4.tcbArch.tcbContext, σ.machineState.underlyingMemory, ?_, fun _ _ => rfl⟩
      simp only [σ4, σ2, σ1, mrStateNA, setUm, updK, Function.update_idem]
      rfl

/-- **The error reply at the unified record** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JSyscallA.replyErrA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    {a' : A} (har : AR a' Z.hw) (e : error.SysError) (e' : SyscallError) (hrel : VsErrRelA (.Sys e) e') :
    syscall.reply_error st s (L.curW s) e ⦃ s' => ∃ σ',
      fl4ReplyFromKernelError (Z := Unit) true σ.curThread (msgFromSyscallError e') σ = ({((), σ')}, False) ∧
      A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m ⦄ := by
  have J' := J.toJStage3A.arStateA har
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htZ : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨x, hk, -⟩ := J.ep.tcb (L.curW s) htZ
  have hrun := J.curRunA (ct ▸ hk : σ.kheap σ.curThread = some (.tcb x))
  have ht : L.curW s ∈ H.tcbs := by rw [J'.tcbs]; exact htZ
  generalize htdef : L.curW s = t at *
  -- P1
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J'.j7
  have I := J'.delIn hA hPl W
  have hbk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s := by
    obtain ⟨q, b, x', sg, sc⟩ := J'.sys.ent.bxi
    exact ⟨q, b, x', sc, sg⟩
  have p1 := syscall.reply_error.rpw (st := st) t e I J'.sys.sysl J'.symL hbk J'.core0 J'.ko ht
  refine WP.spec_mono (WP.spec_and (replyErr_walkA J' htZ hk e e' hrel) p1) ?_
  rintro s' ⟨⟨σ', hspec, ⟨uc, um, hσ', hum⟩, V, w1, w2⟩, P3⟩
  refine ⟨σ', by rw [ct]; exact hspec, ?_⟩
  have h3 := P3.2.2.1
  have bx3 : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    obtain ⟨q, b, x', sc, sg⟩ := h3
    exact ⟨q, b, x', sg, sc⟩
  have d3 := (fun q => ⟨q.1, q.2, P3.2.2.2.2.1.1, P3.2.2.2.2.2⟩ :
      ArmQIAt st H Z.Cs OS Z.V ia ie s s' ∧ TabKeepOrZero st s s' →
        ArmQIAt st H Z.Cs OS Z.V ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Z.V s s' ∧
          XferSlots2 st H OS Z.V s s')
    (ArmQIAt.ofXC (Vc := Z.V) ⟨P3.1, P3.2.1⟩ ⟨Ac, P3.2.2.1⟩ P3.2.2.2.1 P3.2.2.2.2.1.1.toVs)
  have Fx := S1aStepFix.ofXfer2 (n := hPl.ipa) d3 I.del.vr I.fu I.vcc W.col W.df W.r2 W.sep W.hiK
  have hks : L.ksb s' = L.ksb s := w2.1
  have hPN : PoolNamed st OS s' := d3.1.2.2.2.2.2.1 W.pn
  have hsp : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
    have Fx' := Fx
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := Fx'
    exact schedPage_ptA R' W.sp
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s' σ' m :=
    J7A.of_stepFixedA Fx W.vr hks W.al W.vu hPN hsp (fun b hb o ho => by rw [hks]; exact W.ks b hb o ho)
      (J7R2K.of_stepFixedA (σ' := σ') (m := m) Fx W.ktK)
  -- the spec state
  set x' : Tcb := { x with tcbArch := { x.tcbArch with tcbContext := uc } } with hx'
  have atT : σ'.kheap (specPtr t) = some (.tcb x') := by rw [hσ']; simp [setUm, updK, x']
  have same : ∀ p, p ≠ specPtr t → σ'.kheap p = σ.kheap p := fun p e => by
    rw [hσ']; simp [setUm, updK, Function.update_of_ne e]
  have keepK : ∀ p ob, σ.kheap p = some ob → (∀ y, ob ≠ .tcb y) → σ'.kheap p = some ob := fun p ob h ho => by
    have e : p ≠ specPtr t := fun e => by rw [e, hk] at h; exact ho x (Option.some.inj h).symm
    rw [same p e]; exact h
  have backK : ∀ p ob, σ'.kheap p = some ob → (∀ y, ob ≠ .tcb y) → σ.kheap p = some ob := fun p ob h ho => by
    by_cases e : p = specPtr t
    · rw [e, atT] at h; exact absurd (Option.some.inj h).symm (ho x')
    · rw [← same p e]; exact h
  have tcbF : ∀ p y, σ.kheap p = some (.tcb y) → ∃ y', σ'.kheap p = some (.tcb y') ∧
      y' = { y with tcbArch := y'.tcbArch } := fun p y hy => by
    by_cases e : p = specPtr t
    · rw [e, hk] at hy; cases hy
      exact ⟨x', e ▸ atT, rfl⟩
    · exact ⟨y, by rw [same p e]; exact hy, rfl⟩
  have tcbB : ∀ p y', σ'.kheap p = some (.tcb y') → ∃ y, σ.kheap p = some (.tcb y) ∧
      y' = { y with tcbArch := y'.tcbArch } := fun p y' hy => by
    by_cases e : p = specPtr t
    · rw [e, atT] at hy; cases hy
      exact ⟨x, e ▸ hk, rfl⟩
    · exact ⟨y', by rw [← same p e]; exact hy, rfl⟩
  have HS : SpecSchedA σ σ' :=
    { kh := fun p => by
        by_cases e : p = specPtr t
        · exact Or.inr (Or.inl ⟨x, x', e ▸ hk, e ▸ atT, ⟨rfl, rfl, rfl⟩⟩)
        · exact Or.inl (same p e)
      irqS := by rw [hσ']; rfl
      irqN := by rw [hσ']; rfl
      asid := by rw [hσ']; rfl
      vcur := by rw [hσ']; rfl
      cdt := by rw [hσ']; rfl
      orig := by rw [hσ']; rfl }
  have SSz : SSzA σ σ' := fun p y k h => ⟨y, backK p _ h (fun _ e => by cases e)⟩
  have Qk : QKeepA σ σ' := by
    have h := QKeepA.upd (o' := .tcb x') hk (QObjA.ofTcb rfl)
    rw [hσ']; exact ⟨h.prio, h.ep, h.ntfn, h.sc, h.rt, ⟨rfl, rfl, rfl⟩⟩
  have K : IpcKeepA σ σ' :=
    ⟨fun p y h => by
        obtain ⟨y', h', e⟩ := tcbF p y h
        exact ⟨y', h', by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩,
      fun p y k h => ⟨y, k, keepK p _ h (fun _ e => by cases e), rfl⟩,
      fun p y k h => ⟨y, k, backK p _ h (fun _ e => by cases e), rfl⟩⟩
  have hta : TcbAddr t := J'.sr.core.tcbs t htZ
  -- the words kept
  have tw : ∀ u ∈ Z.T, ∀ O : U64, O.val < 4096 → O.val % 8 = 0 → (O.val < 256 ∨ 552 ≤ O.val) →
      L.mem s' (wa u O) = L.mem s (wa u O) := by
    intro u hu O h1 h8 hO
    have hua := J'.sr.core.tcbs u hu
    have hv := field_val hua h1
    refine w1.mem_eq (field_aligned hua h1 h8) fun h => ?_
    rcases h with ⟨r, hr⟩ | hb
    · have hrv := regA_val hta (regIdxA_lt r)
      have hlt := regIdxA_lt r
      have ev := congrArg UScalar.val hr
      rw [hv, hrv] at ev
      by_cases e : u = t
      · subst e; omega
      · have hf := hua.fits
        have hf' := hta.fits
        have h1' := hua.align
        have h2' := hta.align
        have hne : u.val ≠ t.val := fun h => e (UScalar.eq_of_val_eq h)
        omega
    · have := J'.iplaced.e.bt _ hb u hu; omega
  have stW : ∀ u ∈ Z.T, L.mem s' (stA u) = L.mem s (stA u) := fun u hu => by
    rw [stA_eq]; exact tw u hu _ (by simp) (by simp) (by simp)
  have T : ∀ p y', σ'.kheap p = some (.tcb y') → ∃ y, σ.kheap p = some (.tcb y) ∧ y'.tcbState = y.tcbState ∧
      y'.tcbSchedContext = y.tcbSchedContext ∧ y'.tcbFault = y.tcbFault := fun p y' h => by
    obtain ⟨y, hy, e⟩ := tcbB p y' h
    exact ⟨y, hy, by rw [e], by rw [e], by rw [e]⟩
  have F : ∀ p y, σ.kheap p = some (.tcb y) → ∃ y', σ'.kheap p = some (.tcb y') ∧ y'.tcbState = y.tcbState ∧
      y'.tcbSchedContext = y.tcbSchedContext ∧ y'.tcbFault = y.tcbFault := fun p y h => by
    obtain ⟨y', hy, e⟩ := tcbF p y h
    exact ⟨y', hy, by rw [e], by rw [e], by rw [e]⟩
  have sinv : SInvXA σ' m n := by
    refine J'.sinv.of_fr
      { tcb := fun p y h => ?_, tcb' := fun p y h => ?_, sc := fun p y k => ?_, cur := by rw [hσ']; rfl,
        idle := by rw [hσ']; rfl, csc := by rw [hσ']; rfl, rq := by rw [hσ']; rfl, rls := by rw [hσ']; rfl,
        act := by rw [hσ']; rfl, time := by rw [hσ']; rfl, cons := by rw [hσ']; rfl } ?_
    · obtain ⟨y', hy, e1, e2⟩ := F p y h
      exact ⟨y', hy, e1, e2⟩
    · obtain ⟨y0, hy, e1, e2⟩ := T p y h
      exact ⟨y0, hy, e1, e2⟩
    · exact ⟨fun h => backK _ _ h (fun _ e => by cases e), fun h => keepK _ _ h (fun _ e => by cases e)⟩
    · have h : SpecIrqA (setObjA σ (specPtr t) (.tcb x')) := J'.sinv.irqN.updTcbA hk rfl
      rw [hσ']; exact ⟨h.node, h.slot, h.ref⟩
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hc => by
        obtain ⟨y, hy, hs⟩ := J'.sidle.f3 c hc
        obtain ⟨y', hy', e1, -⟩ := F _ _ hy
        exact ⟨y', hy', e1.trans hs⟩
      f4 := fun y k h => J'.sidle.f4 y k (backK _ _ h (fun _ e => by cases e))
      f5 := fun p y k h he => J'.sidle.f5 p y k (backK _ _ h (fun _ e => by cases e)) (by rw [hσ'] at he; exact he)
      f6 := J'.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr t
        · rw [e, atT, hk]
          try rfl
        · rw [same _ e]
      f7 := fun y k h => by
        have h7 := J'.sidle.f7 y k (backK _ _ h (fun _ e => by cases e))
        have hT : σ'.curTime = σ.curTime := by rw [hσ']; rfl
        rw [hT]; exact h7
      idleSlot := fun c hc => by
        have h0 := J'.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [e, atT]; rw [e, hk] at h0; exact h0
        · rw [same _ e]; exact h0
      idleBound := fun c hc => by
        have h0 := J'.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [e, atT]; rw [e, hk] at h0; exact h0
        · rw [same _ e]; exact h0 }
  have runVcpu : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have rvw : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) :=
      tw u hu 3672#u64 (by simp) (by simp) (by simp)
    rw [rvw] at h0
    rw [stW u hu]
    exact J'.runVcpu u hu h0
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    have tb : ∀ u ∈ Z.T, L.mem s' (tBlockA u) = L.mem s (tBlockA u) := fun u hu =>
      tw u hu 3336#u64 (by simp) (by simp) (by simp)
    refine ⟨fun u hu y h e hb => ?_, fun u hu y h p hb => ?_⟩
    · obtain ⟨y0, hy0, e1, -⟩ := T _ _ h
      obtain ⟨c, z, hz, hm⟩ := J'.blkQ.ep u hu y0 hy0 e (e1 ▸ hb)
      exact ⟨by rw [tb u hu]; exact c, z, keepK _ _ hz (fun _ e => by cases e), hm⟩
    · obtain ⟨y0, hy0, e1, -⟩ := T _ _ h
      obtain ⟨c, z, l, hz, hl, hm⟩ := J'.blkQ.ntfn u hu y0 hy0 p (e1 ▸ hb)
      exact ⟨by rw [tb u hu]; exact c, z, l, keepK _ _ hz (fun _ e => by cases e), hl, hm⟩
  have sv : SchedValidA σ' := by
    have sc : ∀ p, ScActiveAtA σ p → ScActiveAtA σ' p := fun p ⟨y, k, e, act⟩ =>
      ⟨y, k, keepK p _ e (fun _ h => by cases h), act⟩
    have tcbAct : ∀ u, (∃ y c, σ.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ c) →
        ∃ y c, σ'.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ' c :=
      fun u ⟨y, c, h, es, act⟩ => by
        obtain ⟨y', h', -, es'⟩ := F u y h
        exact ⟨y', c, h', es'.1.trans es, sc _ act⟩
    have hq : σ'.readyQueues = σ.readyQueues := by rw [hσ']; rfl
    have hrl : σ'.releaseQueue = σ.releaseQueue := by rw [hσ']; rfl
    have hact : σ'.schedulerAction = σ.schedulerAction := by rw [hσ']; rfl
    have hc : σ'.curThread = σ.curThread := by rw [hσ']; rfl
    have hi : σ'.idleThread = σ.idleThread := by rw [hσ']; rfl
    refine ⟨fun d p u hm => ?_, fun e1 e2 => ?_, fun u y c e1 e2 e3 => ?_, fun u hu => ?_⟩
    · rw [hq] at hm
      obtain ⟨act, nr⟩ := J'.schedValid.rq d p u hm
      exact ⟨tcbAct u act, by rw [hrl]; exact nr⟩
    · rw [hact] at e1
      rw [hc, hi] at e2
      obtain ⟨act, nr⟩ := J'.schedValid.act e1 e2
      rw [hc, hrl]
      exact ⟨tcbAct _ act, nr⟩
    · obtain ⟨y0, hy0, es, ec, -⟩ := T _ _ e1
      exact sc _ (J'.schedValid.blk u y0 c hy0 (es ▸ e2) (ec ▸ e3))
    · rw [hrl] at hu
      exact tcbAct u (J'.schedValid.rls u hu)
  obtain ⟨Q2, R2, H2⟩ := id V.rel
  have J2 := J'.of_replyStepA (Q := Q2) (Rl := R2) (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s') (σ' := σ')
    (w2.mono fun b h => ewrite_stepNA_buf J'.sr.core.tcbs h) HS SSz Qk
    (J'.replyBufZeroA htZ hk (fun b hb => by rw [hσ']; exact hum b hb))
    (fun _ _ => rfl) bx3 P3.1 P3.2.1 (J'.sys.ent.user.ksb hks) j7 H2 V.ep V.ntfn V.stk K
    (fun u hu O hO h8 => tw u hu O (by omega) h8 (by omega)) sinv sidle runVcpu blkQ sv
  refine A64RelS3.ofJ J2 ?_
  refine Sched.BodyOKA.ofEntry J (Or.inl (by rw [hσ']; rfl)) (by rw [hσ']; rfl) (by rw [hσ']; rfl)
    (by rw [hσ']; rfl) (by rw [hσ']; rfl) (by rw [hσ']; rfl) (by rw [hσ']; rfl)
    (fun y' k h => ⟨y', backK _ _ h (fun _ e => by cases e), rfl, rfl, rfl⟩) (fun _ z hz => ?_)
  have ec : σ'.curThread = σ.curThread := by rw [hσ']; rfl
  have hz' : σ'.kheap (specPtr t) = some (.tcb z) := by rw [← ct]; exact hz
  rw [atT] at hz'
  cases hz'
  exact hrun

/-! ## `hErr` -/

/-- `syscall` along a successful front end and a decode error. -/
theorem syscall_errA {α β γ : Type} {mF : FMonad Unit α} {hF : Fl4SpecA64.Fault → SMonad Unit γ}
    {mE : α → SEMonad Unit β} {hE : SyscallError → SMonad Unit γ} {mFin : β → PMonad Unit γ}
    {σ τ : Fl4SpecA64.State Unit} {x : α} {e' : SyscallError} {v : γ} (h1 : mF.run σ = ({(.ok x, σ)}, False))
    (h2 : (.error e', σ) ∈ ((mE x).run σ).1) (h : (v, τ) ∈ (hE e' σ).1) :
    (.ok v, τ) ∈ ((syscall mF hF mE hE mFin).run σ).1 := by
  unfold syscall withoutPreemption
  rw [run_bind_okA (run_liftEA (show (ExceptT.run mF : SMonad Unit _) σ = ({(.ok x, σ)}, False) from h1))]
  dsimp only
  rw [ExceptT.run_bind]
  exact mem_bindA.2 ⟨(.ok (.error e'), σ), liftE_memA (m := ExceptT.run (mE x)) h2, liftE_memA h⟩

variable (st) in
/-- [J] **The spec decoder's error correspondence for the caps satisfying `P`**: a decode `Err` other than
`Preempted` of such a cap is a syscall error which the spec's decode of the same invocation (its front-end values)
also returns. Split per cap group in `P3/Stage3DecErrA`. -/
def DecErrSpecPA (ar : machine.Arch A) (th : TypedHeapA) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (calling blocking donate : Bool) (cptr : U64) (P : capability.Cap → Prop) : Prop :=
  ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
    (x : error.Exc) (s' : S) (a' : A) (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr)
    (c : Fl4SpecA64.Cap) (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (buffer : Option Fl4SpecA64.ObjRef) (args : List Fl4SpecA64.Data),
    msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
    cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
    syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
      calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted → P (capA st s r1.slot) →
    mi.miLabel = info.label.bv → r1.slot = cslotAddrA sl → CapRelA (capA st s r1.slot) c →
    ExtraOKA th (L.mem s) e excaps → AbsSlotA th sl →
    BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer →
    getMessageInfo (Z := Unit) σ.curThread σ = ({(mi, σ)}, False) →
    getCap (Z := Unit) sl σ = ({(c, σ)}, False) →
    lookupIpcBuffer (Z := Unit) false σ.curThread σ = ({(buffer, σ)}, False) →
    (lookupExtraCaps (Z := Unit) σ.curThread buffer mi).run σ = ({(.ok excaps, σ)}, False) →
    getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False) →
    ∃ (e2 : error.SysError) (e' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e' ∧
      (.error e', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel args
        (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1

variable (st) in
/-- [J] **The spec decoder's error correspondence** (every cap kind): `DecErrSpecPA` for all caps. -/
abbrev DecErrSpecA (ar : machine.Arch A) (th : TypedHeapA) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (calling blocking donate : Bool) (cptr : U64) : Prop :=
  DecErrSpecPA st ar th s a σ calling blocking donate cptr (fun _ => True)

variable (st) in
/-- [J] **A decode `Err` other than `Preempted` keeps the store and the arch relation.** -/
def DecErrKeepA (ar : machine.Arch A) (AR : A → HwRootA → Prop) (Z : XSetsA) (s : S) (a : A)
    (blocking calling donate : Bool) (cptr : U64) (P : capability.Cap → Prop) : Prop :=
  ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
    (x : error.Exc) (s' : S) (a' : A),
    msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
    cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
    syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
      calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
    P (capA st s r1.slot) → s' = s ∧ AR a' Z.hw

/-- **`DecErrKeepA` from its arch caps**: the non-arch caps and IRQ control keep the store and the arch relation. -/
theorem DecErrKeepA.of_arch (hA : P0.ArchTotal ar) (hM : MsiKeepA ar AR)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {blocking calling donate : Bool} {cptr : U64}
    (hArch : DecErrKeepA st ar AR Z s a blocking calling donate cptr (fun c => ¬ NonArchA c ∧ c ≠ .IrqControl)) :
    DecErrKeepA st ar AR Z s a blocking calling donate cptr (fun _ => True) := by
  intro info buf r1 e x s' a' einfo ebuf elr eex hd hne _
  by_cases hn : NonArchA (capA st s r1.slot)
  · obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
    have k := syscall.decode_invocation.errKA hA s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot)
      blocking calling donate false buf e hn (J.stallSitesA hCs h1 Q.hOS)
    rw [hd, WP.spec_ok] at k
    have e2 := Prod.mk.inj (k x rfl hne)
    exact ⟨e2.1, by rw [e2.2]; exact J.j.1.ar⟩
  by_cases hi : capA st s r1.slot = .IrqControl
  · have k := interrupt.decode_irq_control.errKA (st := st) (ar := ar) hA s a (fun a => AR a Z.hw) J.j.1.ar
      (fun irq dev ev cpu => hM.msi_map a irq dev ev cpu _ J.j.1.ar) info.label (msgLenA info buf) r1.slot buf e
    have hd' := hd
    rw [hi, decodeIrqControl_programA] at hd'
    rw [hd', WP.spec_ok] at k
    exact k x rfl hne
  exact hArch info buf r1 e x s' a' einfo ebuf elr eex hd hne ⟨hn, hi⟩

/-- **`invocationA`'s `hErr`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JSyscallA.hErrA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (calling blocking donate : Bool) (cptr : U64)
    (hSpec : DecErrSpecA st ar Z.th s a σ calling blocking donate cptr)
    (hKeep : DecErrKeepA st ar AR Z s a blocking calling donate cptr (fun _ => True)) :
    ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved)
        (e : Aeneas.Std.Array obj.Slot 3#usize) (x : error.Exc) (s' : S) (a' : A),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) cptr = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (.Err x, s', a') → x ≠ error.Exc.Preempted →
      (match x with
        | .Sys e2 => if calling then (do let s2 ← syscall.reply_error st s' (L.curW s) e2
                                         ok (core.result.Result.Ok (), s2, a'))
                     else ok (core.result.Result.Ok (), s', a')
        | _ => ok (core.result.Result.Ok (), s', a') : Result (core.result.Result Unit error.Exc × S × A))
      ⦃ r => r.1 = .Ok () ∧ ∃ τ,
        (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) true calling blocking donate false
          (Fl4SpecA64.toBl cptr.bv)).run σ).1 ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs r.2.1 r.2.2 τ m ⦄ := by
  intro info buf r1 e x s' a' einfo ebuf elr eex hd hne
  obtain ⟨es, har⟩ := hKeep info buf r1 e x s' a' einfo ebuf elr eex hd hne trivial
  subst es
  have ct : σ.curThread = specPtr (L.curW s') := J.j.1.sch.curThread
  have htZ : L.curW s' ∈ Z.T := J.sr.curT
  have hth : Z.th (L.curW s') = some .tcb := (J.j.1.thT _).2 htZ
  obtain ⟨y, hk, -⟩ := J.ep.tcb (L.curW s') htZ
  -- the spec's front end, as `invocationA`'s
  obtain ⟨info', einfo', hlab, -, hext, -⟩ := spec_existsA (msg_info_specA (L := L) s' (L.curW s'))
  obtain rfl : info' = info := by rw [einfo] at einfo'; exact (okinj einfo').symm
  set mi := Fl4SpecA64.dataToMessageInfo (y.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register) with hmi
  have hmw := (J.ep.at_tcb htZ hk).regView.1
  have gmi : getMessageInfo (Z := Unit) (specPtr (L.curW s')) σ = ({(mi, σ)}, False) := getMessageInfo_eqA hk
  obtain ⟨buf', ebuf', hbuf0, hbufS⟩ :=
    spec_existsA (lookup_buf_full s' σ J.j.1.st hth htZ hk J.bufCover J.bufNative false)
  obtain rfl : buf' = buf := by rw [ebuf] at ebuf'; exact (okinj ebuf').symm
  have eIB : lookupIpcBuffer (Z := Unit) false (specPtr (L.curW s')) σ = ({(ipcBufOfA false y, σ)}, False) :=
    lookupIpcBuffer_eqA hk false
  have hBV : BufViewA (L.mem s') σ.machineState.underlyingMemory buf' (ipcBufOfA false y) := by
    cases ho : ipcBufOfA false y with
    | none => rw [hbuf0.2 ho]; exact bufViewA_none _ _
    | some sb =>
      refine J.ep.bufView (hbufS sb ho) fun h => ?_
      rw [hbuf0.1 h] at ho; cases ho
  obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA
    (lookup_slot_refinesA Z.th s' σ J.j.1.st J.j.1.cv (L.curW s') hth cptr)
  obtain rfl : lr = .Ok r1 := by rw [elr] at elr'; exact (okinj elr').symm
  cases se with
  | error _ => exact hrel.1.elim
  | ok v =>
  obtain ⟨sl, rest⟩ := v
  obtain ⟨⟨hsl, -⟩, p, hp1, hp, -⟩ := hrel
  obtain ⟨c, hcr, hgc⟩ := J.j.1.st.slot_capA hp1 hp
  have lcs := lcs_okA (ofBl (Fl4SpecA64.toBl cptr.bv)) hse hgc
  have hn : info'.extra_caps.val = unat mi.miExtraCaps := by
    show info'.extra_caps.bv.toNat = _; rw [hext, hmw]
  have hn3 : info'.extra_caps.val ≤ 3 := by
    show info'.extra_caps.bv.toNat ≤ 3; rw [hext, hmw]; exact extra_le3A _
  obtain ⟨r2, er2, hx⟩ := spec_existsA
    (lookup_extra_relA J.j.1.st J.j.1.cv hth buf' (ipcBufOfA false y) hBV info' mi hn hn3)
  obtain rfl : r2 = .Ok e := by rw [eex] at er2; exact (okinj er2).symm
  obtain ⟨excaps, hrun, hok⟩ := hx
  obtain ⟨args, gargs⟩ : ∃ args, getMrs (Z := Unit) (specPtr (L.curW s')) (ipcBufOfA false y) mi σ =
      ({(args, σ)}, False) := ⟨_, getMrs_eqA hk _ hBV.al mi⟩
  have hcr' : CapRelA (capA st s' r1.slot) c := by rw [hsl, ← capAtA_eq]; exact hcr
  have hlab' : mi.miLabel = info'.label.bv := by
    rw [hlab, hmw]
    exact label_maskA _
  obtain ⟨e2, e', rfl, hrel, hdec⟩ := hSpec info' buf' r1 e x s' a' mi sl c excaps (ipcBufOfA false y) args einfo ebuf
    elr eex hd hne trivial hlab' hsl hcr' hok ⟨p, hp1, Or.inl hp⟩ hBV (by rw [ct]; exact gmi) hgc (by rw [ct]; exact eIB)
    (by rw [ct]; exact hrun) (by rw [ct]; exact gargs)
  have front : (frontSpecA (specPtr (L.curW s')) (Fl4SpecA64.toBl cptr.bv) mi).run σ =
      ({(.ok (sl, c, excaps, ipcBufOfA false y), σ)}, False) := by
    unfold frontSpecA
    rw [run_bind_okA lcs]
    dsimp only
    rw [run_bind_okA (run_liftEA eIB), run_bind_okA hrun]
    rfl
  have decRun : (.error e', σ) ∈ ((decSpecA calling (specPtr (L.curW s')) (Fl4SpecA64.toBl cptr.bv) mi
      (sl, c, excaps, ipcBufOfA false y)).run σ).1 := by
    unfold decSpecA
    dsimp only
    rw [run_bind_okA (run_liftEA gargs)]; exact hdec
  have whole : ∀ τ, ((), τ) ∈ ((NonDet.when calling <|
        fl4ReplyFromKernelError (Z := Unit) true (specPtr (L.curW s')) (msgFromSyscallError e')) σ).1 →
      (.ok (), τ) ∈ ((fl4HandleInvocationR (Z := Unit) true calling blocking donate false
        (Fl4SpecA64.toBl cptr.bv)).run σ).1 := fun τ h => by
    have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) σ =
        ({(specPtr (L.curW s'), σ)}, False) := by rw [← ct]; rfl
    rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA gc)]
    unfold withoutPreemption
    rw [run_bind_okA (run_liftEA gmi)]
    exact syscall_errA front decRun h
  dsimp only
  cases calling with
  | false =>
    rw [if_neg Bool.false_ne_true, WP.spec_ok]
    refine ⟨rfl, σ, whole σ ?_, A64RelS3.ofJ (J.toJStage3A.arStateA har) J.bodyOKA⟩
    unfold Fl4Spec.NonDet.when
    exact Set.mem_singleton _
  | true =>
    rw [if_pos rfl]
    refine WP.spec_bind (J.replyErrA hA hPl har e2 e' hrel) fun s2 ⟨τ, hrun2, R⟩ => ?_
    rw [WP.spec_ok]
    refine ⟨rfl, τ, whole τ ?_, R⟩
    unfold Fl4Spec.NonDet.when
    rw [if_pos rfl, ← ct, hrun2]
    exact Set.mem_singleton _

/-- **Send, NBSend and Call with the decode errors closed**: `sendBodyScopeA` with `hErr` from `hErrA`. -/
theorem _root_.Fl4ProofsA64.P3.JSyscallA.sendBodyErrA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (hCnt : Sched.CounterStepA σ)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hIP : IrqPlatA st ar) {pending : SMonad Unit Unit} (call : Fl4SpecA64.Syscall)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall)
    (hFault : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      blocking = true → ∀ (f : error.Fault) (f' : Fl4SpecA64.Fault), CapFaultCorrA f f' →
      faults.handle_fault st ar s a (L.curW s) f ⦃ r => ∃ τ, ((), τ) ∈ (handleFault (Z := Unit) σ.curThread f' σ).1 ∧
        A64RelS3 st AR ar hPl.ipa n Z.Cs r.1 r.2 τ m ⦄)
    (hArm : ∀ calling blocking donate,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      ∀ (info : msginfo.MessageInfo) (buf : U64) (r1 : cspace.Resolved) (e : Aeneas.Std.Array obj.Slot 3#usize)
        (mi : Fl4SpecA64.MessageInfo) (sl : Fl4SpecA64.CslotPtr) (c : Fl4SpecA64.Cap)
        (excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (buffer : Option Fl4SpecA64.ObjRef) (argsU : List U64),
      msg.msg_info st s (L.curW s) = ok info → msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      cspace.lookup_slot st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) = ok (.Ok r1) →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok e) →
      SiteA st Z OS s σ info buf r1.slot e mi sl c excaps buffer argsU →
      ∀ (r0 : core.result.Result Unit error.Exc) (s0 : S) (a0 : A),
      syscall.decode_invocation st ar s a info.label (msgLenA info buf) r1.slot (capA st s r1.slot) blocking
        calling donate false buf e = ok (r0, s0, a0) → (∀ x, r0 = .Err x → x = error.Exc.Preempted) →
      ∃ Out, DispScopeA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n ar s a σ m hPl.ipa info.label
        (msgLenA info buf) r1.slot blocking calling donate false buf e Out)
    (hSpec : ∀ calling blocking donate,
      DecErrSpecA st ar Z.th s a σ calling blocking donate (L.mem s (regWA (L.curW s) layout.reg.CAP)))
    (hKeep : ∀ calling blocking donate,
      DecErrKeepA st ar AR Z s a blocking calling donate (L.mem s (regWA (L.curW s) layout.reg.CAP)) (fun _ => True))
    (hPre : ∀ calling blocking donate s' a' τ,
      DispatchInvokeAtA (L.mem s (regWA (L.curW s) layout.reg.CAP)) (L.mem s (regWA (L.curW s) layout.reg.REPLY))
        (L.mem s (regWA (L.curW s) layout.reg.NBSEND_RECV_DEST)) call calling blocking donate false
        (L.mem s (regWA (L.curW s) layout.reg.CAP)) →
      syscall.handle_invocation st ar s a calling blocking donate false (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
        ok (.Err error.Exc.Preempted, s', a') → A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' τ m ∧ PreExitA τ →
      syscall.after_invocation st ar s' a' (.Err error.Exc.Preempted) ⦃ r =>
        r.1 = false ∧ StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m) (fl4PreemptionPath pending) τ r.2 ⦄) :
    syscall.dispatch_syscall st ar s a (syscallNumberA call) ⦃ r =>
      StepPostA (fun s a τ => A64RelS3 st AR ar hPl.ipa n Z.Cs s a τ m)
        (fl4SettleDispatch pending (fl4DispatchSyscall (fl4HandleInvocationR (Z := Unit) true) call)) σ r ⦄ :=
  J.sendBodyScopeA (hCnt := hCnt) hA hM hPl hfm hIP true call hc hFault hArm
    (fun calling blocking donate _ => J.hErrA hA hPl calling blocking donate _ (hSpec calling blocking donate)
      (hKeep calling blocking donate)) hPre

end

end

end Fl4ProofsA64.P3.ReplyErr
