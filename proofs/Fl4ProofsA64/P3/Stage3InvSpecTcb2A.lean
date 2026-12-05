/-
P3 (aarch64, A64-P3 Lift 1c, TCB slice 2): **`InvSpecA` for SetFlags and SetPACKeys** (`TcbScopeA.setFlags`,
`TcbScopeA.setPacKeys`).

SetFlags: the spec decode (`decodeFl4SetFlags`) of the two message words; the perform is `invokeFl4Tcb` followed by
`fl4FinishTcbReply` (the arm's `Out`, with the current thread kept across the invoke).
WriteFPU: the spec decode (`decodeFl4FpuTransfer`) of the extra frame cap and the offset word; the frame is named at
`specPtr (ptr + offset)` (Lift 3d's `bec4981e6` form of the arm).
SetPACKeys: the spec decode reads the flag word and ten key words from the caller's registers and IPC buffer
(`tcbSetPacKeys_selectedSpecA`); the perform is the empty `invokeFl4Tcb`.

Named premises: those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcbA
import Fl4ProofsA64.P3.TcbInvokePacSelectA
import Fl4ProofsA64.P3.Stage3TcbFpuA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The spec message word `i` is FL4's `tcb::arg i`. -/
theorem tcbArgA {s : S} {info : msginfo.MessageInfo} {len buf slot p : U64} {call : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo} {args : List Data} {i : U64}
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf) (hi : i.val < len.val)
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ i = ok p) :
    args.length = len.val ∧ args[i.val]? = some p.bv := by
  obtain ⟨-, argsU, hae, hl, hargs⟩ := B
  have hlen : argsU.length = len.val := by rw [hlnI]; exact hl.symm
  have hlt : i.val < argsU.length := by omega
  obtain ⟨y, hy⟩ : ∃ y, argsU[i.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
  have h := hargs i y hy
  unfold tcb.arg at hp
  rw [cur_thread_ok, bind_ok] at hp
  have e : y = p := ok_inj_ff (h.symm.trans hp)
  subst e
  refine ⟨by rw [hae, List.length_map, hlen], ?_⟩
  rw [hae, List.getElem?_map, hy]
  rfl

/-- The `fl4PerformInvocation` of SetFlags from the arm's pieces. -/
theorem perfSetFlags_memA {blk call don : Bool} {t : ObjRef} {clear set : Data} {σ0 σ1 σ2 σ3 : State Unit}
    {d : List Data}
    (hinv : (.ok d, σ2) ∈ ((invokeFl4Tcb (Z := Unit) (.setFlags t clear set)).run σ1).1)
    (hcur : σ2.curThread = σ0.curThread)
    (hrun : ((), σ3) ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ0.curThread (0, d))
      Fl4SpecA64.setThreadState (Z := Unit) σ0.curThread .running) σ2).1) :
    (.ok [], σ3) ∈ ((fl4PerformInvocation (Z := Unit) blk call don (.invokeFl4TCB (.setFlags t clear set))).run σ1).1 := by
  have e : fl4PerformInvocation (Z := Unit) blk call don (.invokeFl4TCB (.setFlags t clear set)) =
      (do
        let words ← invokeFl4Tcb (.setFlags t clear set)
        Fl4Spec.NonDetE.liftE (fl4FinishTcbReply call words)
        Fl4Spec.NonDetE.returnOk []) := rfl
  rw [e]
  have hf : ((), σ3) ∈ ((fl4FinishTcbReply (Z := Unit) call d) σ2).1 := by
    unfold fl4FinishTcbReply
    have hg : (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ2 = ({(σ2.curThread, σ2)}, False) := rfl
    rw [nd_bind_oneA hg, hcur]
    exact hrun
  exact run_bind_memA hinv (run_bind_memA (liftE_memA' (a := ()) (s1 := σ3) hf) (Set.mem_singleton _))

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **SetFlags** (`TcbScopeA.setFlags`). -/
theorem JSyscallA.tcbSetFlags_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {clear set : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetFlags) (hlen : ¬ len < 2#u64)
    (hclear : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok clear)
    (hset : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok set)
    {σ1 σ2 : State Unit} {d : List Data}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hinv : (.ok d, σ2) ∈ ((invokeFl4Tcb (Z := Unit) (.setFlags (specPtr t) clear.bv set.bv)).run σ1).1)
    (hcur : σ2.curThread = σ.curThread)
    (hrun : ((), σ') ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have hl2 : 2 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hclear
  obtain ⟨-, g1'⟩ := tcbArgA B hlnI (i := 1#u64) (by simp; omega) hset
  have g0 : args[0]? = some clear.bv := by simpa using g0'
  have g1 : args[1]? = some set.bv := by simpa using g1'
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetFlags) := by
    rw [hlbl, fl4_abi.label.TCBSetFlags]; rfl
  have hdec : (.ok (Fl4Invocation.invokeFl4TCB (.setFlags (specPtr t) clear.bv set.bv)), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1 := by
    rw [ec, hlab]
    show (_ ∈ ((fl4DecodeTcbInvocation (fl4LabelOf lbl.bv) args (.threadCap (specPtr t)) sl excaps buffer).run σ).1)
    rw [e]
    show (_ ∈ ((NonDetE.liftME Fl4Invocation.invokeFl4TCB (decodeFl4SetFlags (Z := Unit) args (specPtr t))).run σ).1)
    have hd : (decodeFl4SetFlags (Z := Unit) args (specPtr t)).run σ =
        ({(.ok (.setFlags (specPtr t) clear.bv set.bv), σ)}, False) := by
      unfold decodeFl4SetFlags
      have : ¬ args.length < 2 := by omega
      simp only [NonDetE.whenE, this, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, g0, g1, the_someA]
      rfl
    rw [run_liftME_okA hd]
    exact Set.mem_singleton _
  refine ⟨_, σ1, hdec, hsp, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨perfSetFlags_memA hinv hcur hrun, fun _ _ _ => rfl⟩⟩

/-- **SetPACKeys** (`TcbScopeA.setPacKeys`). -/
theorem JSyscallA.tcbSetPacKeys_invSpecA
    {info : msginfo.MessageInfo} {flags : U64} {xc : Tcb}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    (hmrs : getMrs (Z := Unit) σ.curThread buffer mi σ = ({(args, σ)}, False))
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetPACKeys) (hlen : ¬ len < 11#u64)
    (hflags : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hmask : flags &&& ~~~fl4_abi.consts.pac_flag.MASK = 0#u64)
    (hsupported : flags ≠ 0#u64 → fl4A64Platform.hasPauth = true)
    (hkc : σ.kheap σ.curThread = some (.tcb xc)) {σ1 : State Unit}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hinv : ∀ f ks, (invokeFl4Tcb (Z := Unit) (.setPacKeys (specPtr t) f ks)).run σ1 = ({(.ok [], σ1)}, False))
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ1 := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have hl11 : 11 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hflags
  have g0 : args[0]? = some flags.bv := by simpa using g0'
  have hmrs' := hmrs.symm.trans (getMrs_eqA hkc buffer hBV.al mi)
  have hargs : args = specMrsA xc.tcbArch.tcbContext.userRegs buffer σ.machineState.underlyingMemory
      (unat mi.miLength) := by
    have := congrArg Prod.fst hmrs'
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 this)).1
  have hlenLe : args.length ≤ unat mi.miLength := by rw [hargs]; exact specMrsA_len_le _ _ _ _
  have hv0 : specArgA xc.tcbArch.tcbContext.userRegs buffer σ.machineState.underlyingMemory 0 = flags.bv := by
    obtain ⟨hlt, hlo⟩ := specMrsA_lo xc.tcbArch.tcbContext.userRegs buffer σ.machineState.underlyingMemory
      (unat mi.miLength) 0 (by omega) (by omega)
    rw [← hargs] at hlo hlt
    rw [getElem!_pos args 0 hlt] at hlo
    have h0 : args[0]? = some args[0] := List.getElem?_eq_getElem hlt
    rw [g0] at h0
    have := Option.some.inj h0
    unfold specArgA
    rw [if_pos (by omega), ← hlo, ← this]
  have hd : (decodeFl4SetPacKeys (Z := Unit) args buffer (specPtr t)).run σ =
      ({(.ok (.setPacKeys (specPtr t) flags.bv
        ((List.range' 1 10).map (specArgA xc.tcbArch.tcbContext.userRegs buffer σ.machineState.underlyingMemory))), σ)},
        False) := by
    have := tcbSetPacKeys_selectedSpecA (σ := σ) (caller := xc) (target := specPtr t) (buf := buffer) (args := args)
      (value := specArgA xc.tcbArch.tcbContext.userRegs buffer σ.machineState.underlyingMemory) hkc hBV.al
      (by omega) (fun _ _ => rfl) (by rw [hv0]; exact (tcbPacMask_eqA flags).1 hmask)
      (fun h => hsupported (fun e => h (by rw [hv0, e]; rfl)))
    rw [hv0] at this
    exact this
  have e : fl4LabelOf lbl.bv = .ext .tcbSetPACKeys := by
    rw [hlbl, fl4_abi.label.TCBSetPACKeys]; rfl
  have hdec : (.ok (Fl4Invocation.invokeFl4TCB (.setPacKeys (specPtr t) flags.bv
        ((List.range' 1 10).map (specArgA xc.tcbArch.tcbContext.userRegs buffer σ.machineState.underlyingMemory)))), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1 := by
    rw [ec, hlab]
    show (_ ∈ ((fl4DecodeTcbInvocation (fl4LabelOf lbl.bv) args (.threadCap (specPtr t)) sl excaps buffer).run σ).1)
    rw [e]
    show (_ ∈ ((NonDetE.liftME Fl4Invocation.invokeFl4TCB
      (decodeFl4SetPacKeys (Z := Unit) args buffer (specPtr t))).run σ).1)
    rw [run_liftME_okA hd]
    exact Set.mem_singleton _
  refine ⟨_, σ1, hdec, hsp, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  have hp : ∀ f ks, (.ok [], σ1) ∈ ((fl4PerformInvocation (Z := Unit) blk call don
      (.invokeFl4TCB (.setPacKeys (specPtr t) f ks))).run σ1).1 := fun f ks => by
    show (.ok [], σ1) ∈ ((invokeFl4Tcb (Z := Unit) (.setPacKeys (specPtr t) f ks)).run σ1).1
    rw [hinv]
    exact Set.mem_singleton _
  exact ⟨[], Or.inl ⟨hp _ _, fun _ _ _ => rfl⟩⟩

/-- A frame cap's rights word (`1 ≤ r ≤ 3`) other than `VM_KERNEL_ONLY` is not the spec's kernel-only rights. -/
theorem vmRights_ne_koA {r : U64} (h : 1 ≤ r.val ∧ r.val ≤ 3) (hne : r ≠ capability.VM_KERNEL_ONLY) :
    vmRightsOfA r ≠ vmKernelOnly := by
  have h1 : capability.VM_KERNEL_ONLY.val = 1 := by unfold capability.VM_KERNEL_ONLY; rfl
  intro e
  unfold vmRightsOfA at e
  by_cases h3 : r.val = 3
  · rw [if_pos h3] at e
    have hm := (Set.ext_iff.1 e .allowRead).1 (by simp [vmReadWrite])
    simp [vmKernelOnly] at hm
  · by_cases h2 : r.val = 2
    · rw [if_neg h3, if_pos h2] at e
      have hm := (Set.ext_iff.1 e .allowRead).1 (by simp [vmReadOnly])
      simp [vmKernelOnly] at hm
    · exact hne (UScalar.eq_of_val_eq (by omega))

local notation "wa" => core.num.U64.wrapping_add

/-- **WriteFPU and ReadFPU** (`TcbScopeA.writeFpu`, `TcbScopeA.readFpu`): `tf` is the direction (`true`: the FPU
state goes to the frame, which must then be read-write). -/
theorem JSyscallA.tcbFpu_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {fs offset ptr rights asid va : U64} {size : capability.FrameSize}
    {mapped stage2 tf : Bool}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = if tf then fl4_abi.label.TCBReadFPU else fl4_abi.label.TCBWriteFPU)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some fs)) (hlen : len ≥ 1#u64)
    (hoff : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok offset)
    (hfcap : capA st s fs = .Frame ptr size rights false mapped stage2 asid va)
    (hread : rights ≠ capability.VM_KERNEL_ONLY)
    (hrw : tf = true → rights = capability.VM_READ_WRITE) (halign : offset.val % 64 = 0)
    (hroom : offset.val + 520 ≤ fpuFrameBytesPubA size)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((invokeFl4Tcb (Z := Unit) (.fpuTransfer (specPtr t) tf (specPtr (wa ptr offset)))).run
      σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨⟨c1, sl0⟩, rest, ex, hrel⟩ := tcbExtraHeadA hx he
  have hwf := hrel.1
  rw [hfcap] at hwf
  have e1 : absCapA (.Frame ptr size rights false mapped stage2 asid va) = c1 := by
    have := hrel.2
    rw [hfcap] at this
    exact this
  have hF : fl4TcbFrame c1 = some (specPtr ptr, vmRightsOfA rights, frameSizeOfA size, false) := by
    rw [← e1]; unfold absCapA; cases stage2 <;> rfl
  have hko := vmRights_ne_koA ⟨hwf.1, hwf.2.1⟩ hread
  have hsize : 2 ^ pageBitsForSize (frameSizeOfA size) = fpuFrameBytesPubA size := by cases size <;> rfl
  have hl1 : 1 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hoff
  have g0 : args[0]? = some offset.bv := by simpa using g0'
  have e : fl4LabelOf lbl.bv = if tf then .ext .tcbReadFpu else .ext .tcbWriteFpu := by
    cases tf
    · rw [hlbl, if_neg Bool.false_ne_true, fl4_abi.label.TCBWriteFPU]; rfl
    · rw [hlbl, if_pos rfl, fl4_abi.label.TCBReadFPU]; rfl
  have hn : ¬ ((((c1, sl0) :: rest : List (Cap × CslotPtr)) = []) ∨ args.length < 1) := by
    exact not_or.2 ⟨List.cons_ne_nil _ _, by omega⟩
  have hcond : ¬ (false = true ∨ vmRightsOfA rights = vmKernelOnly ∨ (tf = true ∧ vmRightsOfA rights ≠ vmReadWrite)) := by
    cases tf
    · simp [hko]
    · have h3 : rights.val = 3 := by rw [hrw rfl]; unfold capability.VM_READ_WRITE; rfl
      have hv : vmRightsOfA rights = vmReadWrite := by unfold vmRightsOfA; rw [if_pos h3]
      simp [hko, hv]
      all_goals (try simp only [vmReadWrite, vmKernelOnly])
      all_goals exact (Set.insert_nonempty _ _).ne_empty
  have hcond2 : ¬ (offset.bv.toNat % 64 ≠ 0 ∨ offset.bv.toNat ≥ 2 ^ pageBitsForSize (frameSizeOfA size) ∨
      2 ^ pageBitsForSize (frameSizeOfA size) - offset.bv.toNat < fl4FpuStateSize) := by
    unfold fl4FpuStateSize
    have : offset.bv.toNat = offset.val := rfl
    omega
  have hd : (decodeFl4FpuTransfer (Z := Unit) tf args (specPtr t) ((c1, sl0) :: rest)).run σ =
      ({(.ok (.fpuTransfer (specPtr t) tf (specPtr (wa ptr offset))), σ)}, False) := by
    unfold decodeFl4FpuTransfer
    simp only [NonDetE.whenE, hn, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, g0, Sched.the_someA,
      List.getElem?_cons_zero, hF, hcond, hcond2, specPtr_wa]
    rfl
  have hdec : (.ok (Fl4Invocation.invokeFl4TCB (.fpuTransfer (specPtr t) tf (specPtr (wa ptr offset)))), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1 := by
    rw [ec, hlab, ex]
    show (_ ∈ ((fl4DecodeTcbInvocation (fl4LabelOf lbl.bv) args (.threadCap (specPtr t)) sl ((c1, sl0) :: rest)
      buffer).run σ).1)
    rw [e]
    have hm : ((.ok (Fl4Invocation.invokeFl4TCB (.fpuTransfer (specPtr t) tf (specPtr (wa ptr offset)))), σ) ∈
        ((NonDetE.liftME Fl4Invocation.invokeFl4TCB
        (decodeFl4FpuTransfer (Z := Unit) tf args (specPtr t) ((c1, sl0) :: rest))).run σ).1) := by
      rw [run_liftME_okA hd]
      exact Set.mem_singleton _
    cases tf <;> exact hm
  refine ⟨_, σ1, hdec, hsp, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  have hp : (.ok [], σ') ∈ ((fl4PerformInvocation (Z := Unit) blk call don
      (.invokeFl4TCB (.fpuTransfer (specPtr t) tf (specPtr (wa ptr offset))))).run σ1).1 := hperf
  exact ⟨[], Or.inl ⟨hp, fun _ _ _ => rfl⟩⟩

end

end

end Fl4ProofsA64.P3
