/-
P3 (aarch64, A64-P3 Stage 4, line tcbregr): **`InvSpecA` of TCB ReadRegisters** (`TcbScopeA.readRegsSend`).

* **`JSyscallA.tcbReadRegs_invSpecA`**: the spec decode of the actual Thread cap and message words (`flags`, `count`)
  is `.readRegisters t (testBit flags 0) count ArchDefaultExtraRegisters` (`tcbReadRegisters_selectedSpecA`), and the
  arm's `Out` (the perform from the post-`Restart` state, reply `[]`) is the `PerfSpecA` of that invocation.

Named premises: those of the arm. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcb3A
import Fl4ProofsA64.P3.TcbInvokeReadPostA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
  {mi : MessageInfo} {args : List Data} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef}

/-- A count in `[1, 36]` as bit-vector bounds. -/
theorem readRegsRangeA {count : U64} (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) :
    count.bv ≥ 1 ∧ count.bv ≤ 36 := by
  constructor
  · show (1 : BitVec 64) ≤ count.bv
    rw [BitVec.le_def]; simp; scalar_tac
  · rw [BitVec.le_def]; simp; scalar_tac

/-- **ReadRegisters with the suspension bit `sp`** (the base of `tcbReadRegs_invSpecA` and `tcbReadRegsSusp_invSpecA`). -/
theorem JSyscallA.tcbReadRegs_invSpecGA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {flags count : U64} (sp : Bool) (hbit : testBit flags.bv 0 = sp)
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
    (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4PerformInvocation blk call don
      (.invokeTCB (.readRegisters (specPtr t) sp count.bv ArchDefaultExtraRegisters))).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have hl2 : 2 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA (call := call) B hlnI (i := 0#u64) (by simp; omega) hf
  obtain ⟨-, g1'⟩ := tcbArgA (call := call) B hlnI (i := 1#u64) (by simp; omega) hn
  have g0 : args[0]? = some flags.bv := by simpa using g0'
  have g1 : args[1]? = some count.bv := by simpa using g1'
  obtain ⟨rest, ea⟩ : ∃ rest, args = flags.bv :: count.bv :: rest := by
    match args, g0, g1 with
    | _ :: _ :: r, g0, g1 =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1
      exact ⟨r, by rw [g0, g1]⟩
  have hother : specPtr t ≠ σ.curThread := fun e =>
    hself (specPtr_inj (e.trans J.j.1.sch.curThread))
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbReadRegisters) := by
    rw [hlbl, fl4_abi.label.TCBReadRegisters]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  have hdec : (.ok (Fl4Invocation.invokeTCB (.readRegisters (specPtr t) sp count.bv ArchDefaultExtraRegisters)), σ)
      ∈ ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1 := by
    rw [ec]
    refine tcbDec_genA hl rfl hg fun h => ?_
    unfold decodeTcbInvocation
    rw [h]
    dsimp only
    rw [ea, ← hbit]
    exact tcbReadRegisters_selectedSpecA (readRegsRangeA hlo hhi) hother
  refine ⟨_, σ1, hdec, hsp, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨hperf, fun _ _ _ => rfl⟩⟩


/-- **ReadRegisters (no suspension, `call` the invocation's `Call` flag)** (`TcbScopeA.readRegsSend`, `readRegsCall`). -/
theorem JSyscallA.tcbReadRegs_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {flags count : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
    (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s) (hsuspend : (flags &&& 1#u64) = 0#u64)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4PerformInvocation blk call don
      (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hbit : testBit flags.bv 0 = false := by
    have h0 : flags.bv &&& 1 = 0 := by
      have := congrArg UScalar.bv hsuspend
      simpa using this
    have h1 : (flags.bv &&& 1).getLsbD 0 = false := by rw [h0]; rfl
    simpa [testBit, BitVec.getLsbD_and] using h1
  exact J.tcbReadRegs_invSpecGA false hbit hslot hcap hc B hlnI hlab hlbl hlen hf hn hlo hhi hself hsp hperf cptr

/-- **ReadRegisters with the suspension bit set** (`TcbScopeA.readRegsSendSusp`, `readRegsCallSusp`). -/
theorem JSyscallA.tcbReadRegsSusp_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {flags count : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok count)
    (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s) (hsuspend : (flags &&& 1#u64) ≠ 0#u64)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4PerformInvocation blk call don
      (.invokeTCB (.readRegisters (specPtr t) true count.bv ArchDefaultExtraRegisters))).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hbit : testBit flags.bv 0 = true := by
    by_contra hb
    have hb' : testBit flags.bv 0 = false := by simpa using hb
    have h0 : flags.bv &&& 1 = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have hb'' : flags.bv.getLsbD 0 = false := hb'
        rw [BitVec.getLsbD_and, hb'']
        rfl
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    have ueq : ∀ {x y : U64}, x.bv = y.bv → x = y := fun {x y} h => by cases x; cases y; cases h; rfl
    exact hsuspend (ueq (by simpa using h0))
  exact J.tcbReadRegs_invSpecGA true hbit hslot hcap hc B hlnI hlab hlbl hlen hf hn hlo hhi hself hsp hperf cptr

end

end

end Fl4ProofsA64.P3
