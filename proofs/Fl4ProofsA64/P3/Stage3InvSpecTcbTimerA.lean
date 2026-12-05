/-
P3 (aarch64, A64-P3 Stage 4, tcbtimer): **`InvSpecA` for SetTimer** (`TcbScopeA.setTimer`).

The spec decode (`decodeFl4SetTimer`) of the two message words (deadline, badge); the perform is `invokeFl4Tcb`
alone (no reply: the caller stays `Restart`).

Named premises: those of the arm. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcb2A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **SetTimer** (`TcbScopeA.setTimer`). -/
theorem JSyscallA.tcbSetTimer_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {d bd : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetTimer) (hlen : ¬ len < 2#u64)
    (hd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok d)
    (hbd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok bd)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((invokeFl4Tcb (Z := Unit) (.setTimer (specPtr t) d.bv bd.bv)).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have hl2 : 2 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hd
  obtain ⟨-, g1'⟩ := tcbArgA B hlnI (i := 1#u64) (by simp; omega) hbd
  have g0 : args[0]? = some d.bv := by simpa using g0'
  have g1 : args[1]? = some bd.bv := by simpa using g1'
  have e : fl4LabelOf lbl.bv = .ext .tcbSetTimer := by
    rw [hlbl, fl4_abi.label.TCBSetTimer]; rfl
  have hdec : (.ok (Fl4Invocation.invokeFl4TCB (.setTimer (specPtr t) d.bv bd.bv)), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer).run σ).1 := by
    rw [ec, hlab]
    show (_ ∈ ((fl4DecodeTcbInvocation (fl4LabelOf lbl.bv) args (.threadCap (specPtr t)) sl excaps buffer).run σ).1)
    rw [e]
    show (_ ∈ ((NonDetE.liftME Fl4Invocation.invokeFl4TCB (decodeFl4SetTimer (Z := Unit) args (specPtr t))).run σ).1)
    have hd' : (decodeFl4SetTimer (Z := Unit) args (specPtr t)).run σ =
        ({(.ok (.setTimer (specPtr t) d.bv bd.bv), σ)}, False) := by
      unfold decodeFl4SetTimer
      have : ¬ args.length < 2 := by omega
      simp only [NonDetE.whenE, this, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, g0, g1, the_someA]
      rfl
    rw [run_liftME_okA hd']
    exact Set.mem_singleton _
  refine ⟨_, σ1, hdec, hsp, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨hperf, fun _ _ _ => rfl⟩⟩

end

end

end Fl4ProofsA64.P3
