/-
P3 (aarch64, A64-P3 Lift 1b, part C): **`DecErrSpecPA` for Thread caps**.

* `DecErrSpecPA.thread`: `DecErrSpecPA`'s statement for Thread caps at every label, unknown ones included.

Premises: P0 `ArchTotal`; [S] `h1` (`numNodes = 1`); [P] `hCs` (the cores are below `numNodes`), [P] `ArchPlat`
(`pauth`). New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbSpaceA
import Fl4ProofsA64.P3.Stage3PinVsA
import Fl4ProofsA64.P3.NoChildA
import Fl4ProofsA64.P3.Stage3StallA
import Fl4ProofsA64.P3.Stage3OffAsEA
import Fl4ProofsA64.P3.Stage3DecErrMiscA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64
  Classical

noncomputable section

/-- The Thread caps. -/
def ThreadCapA : capability.Cap → Prop
  | .Thread _ => True
  | _ => False

/-- A message label has 52 bits. -/
theorem msg_info_label_ltA {S : Type} {st : machine.Store S} {s : S} {t : U64} {info : msginfo.MessageInfo}
    (h : msg.msg_info st s t = ok info) : info.label.val < 2 ^ 52 := by
  unfold msg.msg_info at h
  obtain ⟨w, -, h⟩ := bind_eq_ok_std h
  unfold msginfo.MessageInfo.from_word_clamped at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok_std h
  have el : info.label = m.label := by
    split at h <;> (cases ok_inj_ff h; rfl)
  unfold msginfo.MessageInfo.from_word at hm
  obtain ⟨i, hi, hm⟩ := bind_eq_ok_std hm
  obtain ⟨i1, -, hm⟩ := bind_eq_ok_std hm
  obtain ⟨i2, -, hm⟩ := bind_eq_ok_std hm
  obtain ⟨i3, -, hm⟩ := bind_eq_ok_std hm
  obtain ⟨i4, -, hm⟩ := bind_eq_ok_std hm
  obtain ⟨i5, -, hm⟩ := bind_eq_ok_std hm
  cases ok_inj_ff hm
  rw [el]
  show i.val < 2 ^ 52
  have hs : (w >>> 12#i32 : Result U64) ⦃ r => r.val < 2 ^ 52 ⦄ := by
    step as ⟨r, hr⟩
    have hw : w.val < 2 ^ 64 := by scalar_tac
    simp_all [Nat.shiftRight_eq_div_pow]
    omega
  rw [hi, WP.spec_ok] at hs
  exact hs

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState} {calling blocking donate : Bool} {cptr : U64}

set_option maxHeartbeats 4000000 in
/-- **`DecErrSpecPA` for Thread caps** (module docstring). -/
theorem DecErrSpecPA.thread (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hPlat : ArchPlat ar) :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr
      ThreadCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo ebuf elr eex hd hne hP hlab hsl hcr hok hab hbv
    gmi ggc glb gex gmrs
  have hT := hP
  obtain ⟨t, hc⟩ : ∃ t, capA st s r1.slot = .Thread t := by
    revert hT
    generalize capA st s r1.slot = c0
    intro h
    cases c0 <;> first | exact ⟨_, rfl⟩ | exact h.elim
  obtain ⟨-, argsU, hargsE, hlen, hargsU⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  obtain ⟨_, _, _, _, _, _, Q⟩ := J.siteA einfo ebuf elr eex
  have hPl := J.j.1.place
  have hst : smp.remote_tcb_stall st ar s a t = ok (s, a) := (J.stallSitesA hCs h1 Q.hOS).1 t hc
  have hcur : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hc2 : c = .threadCap (specPtr t) := by
    have e := hcr.2
    rw [hc] at e
    exact e.symm
  subst hc2
  have hd0 : tcb.decode st ar s a info.label t ⟨msgLenA info buf, buf, calling, r1.slot, e⟩ = ok (.Err x, s', a') := by
    have hd2 := hd
    rw [hc, decodeTcb_programA, if_neg Bool.false_ne_true] at hd2
    exact hd2
  set ctx : tcb.Ctx := ⟨msgLenA info buf, buf, calling, r1.slot, e⟩ with hctx
  have hAr : TcbArgsA st s ctx argsU := by
    refine ⟨hlen, fun i v hv => ?_⟩
    unfold tcb.arg
    simp only [cur_thread_ok, bind_ok]
    exact hargsU i v hv
  have hX : ExtraOKA Z.th (L.mem s) ctx.extra excaps := hok
  have hth : ∀ p, exAtA ctx.extra 0 ≠ 0#u64 → capA st s (exAtA ctx.extra 0) = .Thread p → p ∈ Z.T := by
    intro p h0 hp
    have hm : exAtA e 0 ∈ e.val := by
      have hl : e.val.length = 3 := by simpa using e.property
      have : exAtA e 0 = e.val[0]'(by omega) := by
        simp [exAtA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < e.val.length by omega)]
      rw [this]; exact List.getElem_mem _
    have hx := Q.hext _ hm h0
    exact J.tcbs ▸ (J.toJStage3A.slotCapTy hx).1.2.2.2.2.2 p hp
  have hM : McpRelA Z.T m (L.mem s) σ := J.mcp
  have done : ∀ (l : Fl4SpecA64.Fl4Label), fl4LabelOf mi.miLabel = l →
      DecEA σ x (fl4DecodeTcbInvocation (Z := Unit) l (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl excaps
        buffer) →
      ∃ (e2 : error.SysError) (e' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e' ∧
        (.error e', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
          (Fl4SpecA64.toBl cptr.bv) sl (.threadCap (specPtr t)) excaps buffer).run σ).1 := by
    rintro l hl ⟨e', hrun, hrel⟩
    have hrel' : VsErrRelA x e' := hrel
    obtain ⟨e2, hxe⟩ := sys_of_vsErrRelA hrel'
    refine ⟨e2, e', hxe, hrel', ?_⟩
    have hd' : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
        (Fl4SpecA64.toBl cptr.bv) sl (.threadCap (specPtr t)) excaps buffer =
        fl4DecodeTcbInvocation (fl4LabelOf mi.miLabel) (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl excaps
          buffer := rfl
    rw [hd', hl, hrun]
    exact Set.mem_singleton _
  have lift : ∀ {β : Type} {f : β → Fl4Invocation} {d : SEMonad Unit β}, DecEA σ x d →
      DecEA σ x (Fl4Spec.NonDetE.liftME f d) := by
    rintro β f d ⟨e', hr, hrel⟩
    exact ⟨e', run_liftME_errA hr, hrel⟩
  have lab : ∀ k : U64, info.label = k → fl4LabelOf mi.miLabel = labNA k.val := by
    intro k hk
    rw [hlab, hk, fl4LabelOf_bvA]
  have hnc : ∀ (i : Nat) (hi : i < excaps.length), isUtA (capA st s (exAtA ctx.extra i)) = true →
      NoChildrenRelA (st := st) s σ (exAtA ctx.extra i) (excaps[i]).2 := by
    intro i hi hu
    have hf := srcOK_factsA hPl (hX.2.1 i hi)
    obtain ⟨-, hS, hx, -, ps, hth', hy1⟩ := hf
    have hAs : AbsSlotA Z.th (excaps[i]).2 := ⟨ps, hy1, Or.inl hth'⟩
    have hsO : cslotAddrA (excaps[i]).2 ∈ OS := J.j5.2.1 _ (hx ▸ hS)
    change isUtA (capA st s (exAtA e i)) = true at hu
    change NoChildrenRelA (st := st) s σ (exAtA e i) _
    rw [show exAtA e i = cslotAddrA (excaps[i]).2 from hx] at hu ⊢
    obtain ⟨q, b, ix, ee, hcu⟩ := isUtA_ut hu
    exact noChildren_of_adjA hPl J.sys.ent.os (J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn))
      J.j.1.cdt hAs hsO hcu (J.sys.sysl.sys.stz.1.2.1 _ hsO hu)
  by_cases hknown : tcbLabelNumberA info.label.val
  swap
  · rw [decodeTcb_unknown_programA (msg_info_label_ltA einfo) hknown hst] at hd0
    cases tcbErr_injA hd0
    have hu : ¬ tcbLabelNumberA mi.miLabel.toNat := by rw [hlab]; exact hknown
    refine ⟨.IllegalOperation, .illegalOperation, rfl, Or.inl trivial, ?_⟩
    rw [decodeTcb_unknown_specA hu]
    exact (run_throwErrorD (α := Fl4Invocation) SyscallError.illegalOperation σ).symm ▸ Set.mem_singleton _
  have is : ∀ k : U64, info.label.val = k.val → info.label = k := fun k h => UScalar.eq_of_val_eq h
  have cases11 : info.label.val = 2 ∨ info.label.val = 3 ∨ info.label.val = 4 ∨ info.label.val = 6 ∨
      info.label.val = 7 ∨ info.label.val = 9 ∨ info.label.val = 12 ∨ info.label.val = 13 ∨
      info.label.val = 16 ∨ info.label.val = 17 ∨ info.label.val = 20 ∨ info.label.val = 8 ∨
      info.label.val = 14 ∨ info.label.val = 15 ∨ info.label.val = 18 ∨ info.label.val = 19 ∨
      info.label.val = 73 ∨ info.label.val = 72 ∨
      info.label.val = 10 ∨ info.label.val = 11 ∨ info.label.val = 5 := by
    unfold tcbLabelNumberA at hknown
    omega
  rcases cases11 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have e0 := is fl4_abi.label.TCBReadRegisters (by rw [fl4_abi.label.TCBReadRegisters]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBReadRegisters]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (2#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeReadRegisters (argsU.map UScalar.bv) (.threadCap (specPtr t)) by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact tcbReadRegisters.decErrA hst hAr hcur hd0
  · have e0 := is fl4_abi.label.TCBWriteRegisters (by rw [fl4_abi.label.TCBWriteRegisters]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBWriteRegisters]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (3#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeWriteRegisters (argsU.map UScalar.bv) (.threadCap (specPtr t)) by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact tcbWriteRegisters.decErrA hst hAr hcur hd0
  · have e0 := is fl4_abi.label.TCBCopyRegisters (by rw [fl4_abi.label.TCBCopyRegisters]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBCopyRegisters]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (4#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeCopyRegisters (argsU.map UScalar.bv) (.threadCap (specPtr t))
          (excaps.map Prod.fst) by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact tcbCopyRegisters.decErrA hA hne hst hAr hPl hX hd0
  · have e0 := is fl4_abi.label.TCBSetPriority (by rw [fl4_abi.label.TCBSetPriority]; exact h)
    rw [e0, tcbSetPriority_programA hst] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetPriority]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (6#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeSetPriority (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl
          excaps by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact (tcbPrio.decErrA hA hAr hPl hX hth hM true sl _ hd0 hne).1
  · have e0 := is fl4_abi.label.TCBSetMCPriority (by rw [fl4_abi.label.TCBSetMCPriority]; exact h)
    rw [e0, tcbSetMCPriority_programA hst] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetMCPriority]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (7#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeSetMcpriority (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl
          excaps by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact (tcbPrio.decErrA hA hAr hPl hX hth hM false sl _ hd0 hne).2
  · have e0 := is fl4_abi.label.TCBSetTimeoutEndpoint (by rw [fl4_abi.label.TCBSetTimeoutEndpoint]; exact h)
    rw [e0, tcbSetTimeoutEndpoint_programA hst] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetTimeoutEndpoint]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (9#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeSetTimeoutEp (.threadCap (specPtr t)) sl excaps by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact tcbTimeout.decErrA hA hPl hX sl _ hd0 hne
  · have e0 := is fl4_abi.label.TCBSuspend (by rw [fl4_abi.label.TCBSuspend]; exact h)
    rw [e0] at hd0
    exact (tcbSuspend.decErrA hst hd0).elim
  · have e0 := is fl4_abi.label.TCBResume (by rw [fl4_abi.label.TCBResume]; exact h)
    rw [e0] at hd0
    exact (tcbResume.decErrA hst hd0).elim
  · have e0 := is fl4_abi.label.TCBSetTLSBase (by rw [fl4_abi.label.TCBSetTLSBase]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetTLSBase]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (16#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeSetTlsBase (argsU.map UScalar.bv) (.threadCap (specPtr t)) by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    exact tcbSetTLSBase.decErrA hst hne hAr hd0
  · have e0 := is fl4_abi.label.TCBSetFlags (by rw [fl4_abi.label.TCBSetFlags]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetFlags]
    exact lift (tcbSetFlags.decErrA hA hne hst hAr hd0)
  · have e0 := is fl4_abi.label.TCBSetTimer (by rw [fl4_abi.label.TCBSetTimer]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetTimer]
    exact lift (tcbSetTimer.decErrA hst hAr hd0)
  · have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy Q.hOS).1.2.2.2.2.2 t hc
    have e0 := is fl4_abi.label.TCBSetSchedParams (by rw [fl4_abi.label.TCBSetSchedParams]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetSchedParams]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (8#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeSetSchedParams (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl
          excaps by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    obtain ⟨u, hk, hks⟩ := J.sr.sch.tcb t htT
    obtain ⟨u', hk', hr⟩ := J.ep.tcb t htT
    obtain rfl : u = u' := Fl4SpecA64.KernelObject.tcb.inj (Option.some.inj (hk.symm.trans hk'))
    have hbl := isBlockedWordA (st := st) (s := s) (t := t) (ts := u.tcbState) (by rw [← Notif.tsCode_eqA]; exact hr.st)
    refine tcbSchedParams.decErrA hA hne hst hAr hPl hX hth hM hk hks hbl hcur ?_ sl hd0
    intro p b h0 hcap
    have hm : exAtA e 1 ∈ e.val := by
      have hl : e.val.length = 3 := by simpa using e.property
      have : exAtA e 1 = e.val[1]'(by omega) := by
        simp [exAtA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < e.val.length by omega)]
      rw [this]; exact List.getElem_mem _
    have hx := Q.hext _ hm h0
    have hH : H p = some (.sc b.val) := (J.capTy _ hx).2.2.2.1 p b hcap
    have hp : p ∈ Z.C := by
      rw [← J.scs]; exact ⟨_, hH⟩
    exact tcbScViewA_of J.sr.toSchedSRN hp (J.scNZ p hp)
      ((J.toJStage3A.toTA J.sact J.noSwitch).ciSc _ hx p b hcap)
  · have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy Q.hOS).1.2.2.2.2.2 t hc
    have e0 := is fl4_abi.label.TCBBindNotification (by rw [fl4_abi.label.TCBBindNotification]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBBindNotification]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (14#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeBindNotification (.threadCap (specPtr t)) excaps by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    obtain ⟨y, hk, hr⟩ := J.ep.tcb t htT
    refine tcbBind.decErrA hst hPl hX hk hr.bound J.ntfn ?_ hd0
    intro p b sd rc h0 hcap
    have hm : exAtA e 0 ∈ e.val := by
      have hl : e.val.length = 3 := by simpa using e.property
      have : exAtA e 0 = e.val[0]'(by omega) := by
        simp [exAtA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < e.val.length by omega)]
      rw [this]; exact List.getElem_mem _
    exact J.ipcHeapCov.ntfn p ((J.capTy _ (Q.hext _ hm h0)).2.1 p b sd rc hcap)
  · have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy Q.hOS).1.2.2.2.2.2 t hc
    have e0 := is fl4_abi.label.TCBUnbindNotification (by rw [fl4_abi.label.TCBUnbindNotification]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBUnbindNotification]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (15#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeUnbindNotification (.threadCap (specPtr t)) by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    obtain ⟨y, hk, hr⟩ := J.ep.tcb t htT
    exact tcbUnbind.decErrA hst hk hr.bound hd0
  · have e0 := is fl4_abi.label.TCBReadFPU (by rw [fl4_abi.label.TCBReadFPU]; exact h)
    rw [e0, tcbReadFPU_programA hst] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBReadFPU]
    exact lift (tcbFpu.decErrA true hAr hPl hX _ hd0)
  · have e0 := is fl4_abi.label.TCBWriteFPU (by rw [fl4_abi.label.TCBWriteFPU]; exact h)
    rw [e0, tcbWriteFPU_programA hst] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBWriteFPU]
    exact lift (tcbFpu.decErrA false hAr hPl hX _ hd0)
  · have e0 := is fl4_abi.label.TCBSetHighVSpace (by rw [fl4_abi.label.TCBSetHighVSpace]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetHighVSpace]
    exact lift (tcbHigh.decErrA hA hne hst hPl hX J.j.1.vs
      (fun r hr => let ⟨es, hk, _⟩ := J.j.1.ext.s2root r hr; ⟨es, hk⟩) _ _ hd0)
  · have e0 := is fl4_abi.label.TCBSetPACKeys (by rw [fl4_abi.label.TCBSetPACKeys]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetPACKeys]
    have hT : L.curW s ∈ Z.T := J.sr.curT
    have hRV : RegViewA (L.mem s) σ (L.curW s) := fun xs h => (J.ep.at_tcb hT h).regView
    obtain ⟨xs, hks, -⟩ := J.j.1.curViewA hRV
    refine lift (tcbPac.decErrA hst hAr hPlat buffer (fun v hv => ?_) hd0)
    exact fl4Arg0_runA hcur hks buffer hbv.al mi (by rw [← hcur]; exact gmrs) (by rw [List.getElem?_map, hv]; rfl)
  · have e0 := is fl4_abi.label.TCBSetIPCBuffer (by rw [fl4_abi.label.TCBSetIPCBuffer]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetIPCBuffer]
    refine lift (d := decodeTcbInvocation _ _ _ _ _) ?_
    rw [show decodeTcbInvocation (Z := Unit) (specLabelWord (labNA (10#u64 : U64).val)) (argsU.map UScalar.bv)
        (.threadCap (specPtr t)) sl excaps = decodeSetIpcBuffer (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl
          excaps by
      unfold decodeTcbInvocation; rw [gen_specWordA]; rfl]
    refine tcbBuf.decErrA hA hne hst hAr hPl hX (fun y ys hy hu => ?_) _ sl hd0
    have hy0 : 0 < excaps.length := by rw [hy]; simp
    have e0' : excaps[0] = y := by simp [hy]
    exact e0' ▸ hnc 0 hy0 hu
  · have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy Q.hOS).1.2.2.2.2.2 t hc
    have e0 := is fl4_abi.label.TCBSetSpace (by rw [fl4_abi.label.TCBSetSpace]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBSetSpace]
    refine lift (f := Fl4Invocation.invokeTCB) (d := fl4DecodeSetSpace _ _ _ _) ?_
    exact tcbSpace.decErrA hA hne hst hAr hPl hX J.finStA ((J.j.1.thT _).2 htT) hnc sl hd0
  · have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy Q.hOS).1.2.2.2.2.2 t hc
    have e0 := is fl4_abi.label.TCBConfigure (by rw [fl4_abi.label.TCBConfigure]; exact h)
    rw [e0] at hd0
    refine done _ (lab _ e0) ?_
    rw [fl4_abi.label.TCBConfigure]
    refine lift (f := Fl4Invocation.invokeTCB) (d := fl4DecodeTcbConfigure _ _ _ _) ?_
    exact tcbConfig.decErrA hA hne hst hAr hPl hX J.finStA ((J.j.1.thT _).2 htT) hnc sl hd0

end

end

end Fl4ProofsA64.P3.ReplyErr
