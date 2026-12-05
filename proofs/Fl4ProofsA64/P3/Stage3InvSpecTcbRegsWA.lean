/-
P3 (aarch64, A64-P3 Stage 4, line tcbregw): **`InvSpecA` for the TCB WriteRegisters arms** (`TcbScopeA.writeRegs`).

The spec decode of the actual Thread cap, label and message words (`flags`, `count`, then the register values) has the
invocation `Out` performs: the spec's `values` (`args` from word 2, `count` of them) are the argument words the front
end read from the caller's registers and IPC buffer (`specArgA` at the tracked buffer `sbo`).

Named premises: those of the arm (`JSyscallA.writeRegsA`). New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcbA
import Fl4ProofsA64.P3.Stage3InvSpecTcb2A
import Fl4ProofsA64.P3.Stage3TcbRegWriteArmA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem testBit0_of_andA {f : U64} (h : f &&& 1#u64 = 0#u64) : testBit f.bv 0 = false := by
  have h1 : f.bv &&& 1#64 = 0#64 := by
    have := congrArg UScalar.bv h
    simpa [UScalar.bv_and] using this
  have h2 := congrArg (fun b : BitVec 64 => b.getLsbD 0) h1
  simpa [BitVec.getLsbD_and] using h2

theorem testBit1_of_andA {f : U64} (h : f &&& 2#u64 = 0#u64) : testBit f.bv 1 = false := by
  rw [← (tcbCopyRegisters_flagBitsA f).2.1]
  simp [h]

theorem testBit0_of_neA {f : U64} (h : f &&& 1#u64 ≠ 0#u64) : testBit f.bv 0 = true := by
  rw [← (tcbCopyRegisters_flagBitsA f).1]
  simp [h]

theorem testBit1_of_neA {f : U64} (h : f &&& 2#u64 ≠ 0#u64) : testBit f.bv 1 = true := by
  rw [← (tcbCopyRegisters_flagBitsA f).2.1]
  simp [h]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **WriteRegisters** (`TcbScopeA.writeRegs`). -/
theorem JSyscallA.tcbWriteRegs_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {flags count tl : U64} {sbo : Option ObjRef} {xc : Tcb}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBWriteRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
    (htail : len - 2#u64 = ok tl) (henough : ¬ tl < count) (hself : t ≠ L.curW s)
    {res : Bool} (hres : testBit flags.bv 0 = res) (hlen120 : len.val ≤ 120)
    (hBN : sbo = none → buf = 0#u64)
    (hBS : ∀ sb, sbo = some sb → (buf, sb) ∈ Bf ∧ buf ≠ 0#u64)
    (hkc : σ.kheap σ.curThread = some (.tcb xc)) {σ1 : State Unit}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.writeRegisters (specPtr t) res
      ((List.range count.val).map fun i =>
        specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2))
      ArchDefaultExtraRegisters)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, ht, -⟩ := J.tcbTargetA hslot hcap hc
  have hl2 : 2 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hf
  obtain ⟨-, g1'⟩ := tcbArgA B hlnI (i := 1#u64) (by simp; omega) hn
  have g0 : args[0]? = some flags.bv := by simpa using g0'
  have g1 : args[1]? = some count.bv := by simpa using g1'
  -- the tail length
  obtain ⟨z, hz, hzv⟩ := spec_existsA (UScalar.sub_spec (x := len) (y := 2#u64) (by scalar_tac))
  have hzt : tl = z := ok_inj_ff (htail.symm.trans hz)
  subst hzt
  have htlv : tl.val = len.val - 2 := by simpa using hzv.1
  have hcle : count.val ≤ tl.val := by
    have : ¬ tl.val < count.val := henough
    omega
  obtain ⟨r, hr⟩ : ∃ r, args = flags.bv :: count.bv :: r := by
    rcases args with _ | ⟨a0, _ | ⟨b0, r0⟩⟩
    · simp at hal; omega
    · simp at hal; omega
    · simp at g0 g1
      exact ⟨r0, by rw [g0, g1]⟩
  have hrl : r.length = tl.val := by rw [hr] at hal; simp at hal; omega
  -- the argument words are the spec's
  have hct : L.curW s ∈ Z.T := J.sr.curT
  have hcur : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have hkc' : σ.kheap (specPtr (L.curW s)) = some (.tcb xc) := hcur ▸ hkc
  have hBV' : BufViewA (L.mem s) σ.machineState.underlyingMemory buf sbo := by
    cases sbo with
    | none => rw [hBN rfl]; exact bufViewA_none _ _
    | some sb => exact J.ep.bufView (hBS sb rfl).1 (hBS sb rfl).2
  have hmr := (J.ep.regView hct xc hkc').2
  have hword : ∀ k, 2 ≤ k → k < len.val →
      args[k]? = some (specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory k) := by
    intro k hk2 hk
    obtain ⟨-, argsU, hae, hl, hargs⟩ := B
    have hlt : k < argsU.length := by rw [← hl, ← hlnI]; exact hk
    obtain ⟨y0, hy0⟩ : ∃ y0, argsU[k]? = some y0 := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hkv : (⟨BitVec.ofNat 64 k⟩ : U64).val = k := by
      show (BitVec.ofNat 64 k).toNat = k
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := len.hBounds; simp [U64.size_def, U64.numBits] at this; omega)
    have h := hargs ⟨BitVec.ofNat 64 k⟩ y0 (by rw [hkv]; exact hy0)
    obtain ⟨x, hx, hxv⟩ := syscall_arg_relA (st := st) hmr hBV' ⟨BitVec.ofNat 64 k⟩
      (by rw [hkv]; omega)
    have e : y0 = x := ok_inj_ff (h.symm.trans hx)
    subst e
    rw [hae, List.getElem?_map, hy0]
    exact congrArg some (hxv.trans (by rw [hkv]))
  have hvals : r.take count.val = (List.range count.val).map fun i =>
      specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < count.val
    · have hk : args[i + 2]? = some (specArgA xc.tcbArch.tcbContext.userRegs sbo σ.machineState.underlyingMemory (i + 2)) :=
        hword (i + 2) (by omega) (by omega)
      rw [hr] at hk
      simp only [List.getElem?_cons_succ] at hk
      rw [List.getElem?_take, if_pos hi, List.getElem?_map, List.getElem?_range hi]
      simpa using hk
    · rw [List.getElem?_take, if_neg hi, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
      rfl
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbWriteRegisters) := by
    rw [hlbl, fl4_abi.label.TCBWriteRegisters]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .writeRegisters (specPtr t) res (r.take count.val) ArchDefaultExtraRegisters) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) (by rw [hvals]; exact hperf)
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeWriteRegisters
  rw [hr]
  have hnl : ¬ r.length < unat count.bv := by
    show ¬ r.length < count.val
    omega
  have hne : ¬ specPtr t = σ.curThread := by rw [hcur]; exact fun e => hself (specPtr_inj e)
  simp only [NonDetE.whenE, hnl, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
  rw [run_bind_okD (run_liftE_stD (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ =
    ({(σ.curThread, σ)}, False) from rfl))]
  simp only [NonDetE.whenE, hne, ↓reduceIte, ndE_pure_bindA, hres]
  rfl


/-- **CopyRegisters, register transfer only** (`TcbScopeA.copyRegs`). -/
theorem JSyscallA.tcbCopyRegs_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {flags src srcSlot : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBCopyRegisters)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok srcSlot))
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hsc : capA st s srcSlot = .Thread src)
    (hres1 : flags &&& 1#u64 = 0#u64) {r2 : Bool} (hres2 : testBit flags.bv 1 = r2)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.copyRegisters (specPtr t) (specPtr src) false r2
      (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨he', hlen⟩ := tcbExtraLenA he
  obtain ⟨arest, ea⟩ := tcbArg0A B hlnI hlen hf
  obtain ⟨y1, rest, ex, hrel⟩ := tcbExtraHeadA hx he'
  have hc2 : CapEqA (.Thread src) y1.1 := by rw [← hsc]; exact hrel.2
  have hy1 : y1.1 = .threadCap (specPtr src) := (show absCapA (.Thread src) = y1.1 from hc2).symm
  have hbits := tcbCopyRegisters_flagBitsA flags
  have hb0 : testBit flags.bv 0 = false := by rw [← hbits.1]; simp [hres1]
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbCopyRegisters) := by
    rw [hlbl, fl4_abi.label.TCBCopyRegisters]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .copyRegisters (specPtr t) (specPtr src) (testBit flags.bv 0) (testBit flags.bv 1)
    (testBit flags.bv 2) (testBit flags.bv 3) ArchDefaultExtraRegisters) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) (by rw [hb0, hres2]; exact hperf)
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  rw [ea, ex, List.map_cons, hy1]
  exact tcbCopyRegisters_selectedSpecA σ (specPtr t) (specPtr src) flags.bv arest (rest.map Prod.fst)

end

end

end Fl4ProofsA64.P3
