/-
P3 (aarch64, A64-P4 `tcbcfg`, CP5): **`TcbPreScopeA.invSpecA`**, `InvSpecA` of the TCB cap-write arms' `Preempted`
outcomes (`done = false`): the arm's `Out` gives the restart, the spec's preempted `invoke_tcb` and `PreExitA`; the arm's
lemma (`tcbSetSpace_invSpecA`, `tcbConfigure_invSpecA`) gives the spec decode of the actual cap, label, words and extra
caps. New module; named premises: those of the arms.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcbTopA
import Fl4ProofsA64.P3.Stage3DispTcbPreA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}
  {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **The preempted TCB arms' `InvSpecA`** (module docstring). -/
theorem TcbPreScopeA.invSpecA [PlainStore st] (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : TcbPreScopeA st AR Z OS ar s a σ Clock lbl len slot blk call don fp buf extra Out)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {info : msginfo.MessageInfo} {mi : MessageInfo} (hlab : mi.miLabel = lbl.bv) {sl : CslotPtr} {c : Cap}
    {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {args : List Data}
    (hc : CapRelA (capA st s slot) c) (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (cptr : CapRef) (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hdn : done = false := by
    obtain ⟨s0, a0, σ0, e0, -⟩ := TcbPreScopeA.soundPre hA hM hPl J hfm h
    have e : r = .Err .Preempted := (Prod.mk.inj (okinj (hd.symm.trans e0))).1
    rcases hdone with ⟨-, h2⟩ | ⟨h2, -⟩
    · rw [e] at h2; cases h2
    · exact h2
  subst hdn
  cases h with
  | setSpacePre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hRoots hfhv hcc hccap hwfc hencc hvc hvk
      hvdr hAκ hκ hAf hκf hAc hκc hAv hκv hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, hperf, pre⟩ := hOut
    exact J.tcbSetSpace_invSpecA hslot hcap hc hx B hlnI hlab hlbl he0 he1 he2 hcd hvd hRoots hfhv hcc hccap hvc hvk
      hsl hab hAκ hκ hAf hκf hAc hκc hAv hκv hsp (.inr ⟨rfl, hperf, pre⟩) cptr
  | configureBufZeroPre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hRoots hcc hccap hwfc hencc hvc
      hvk hvdr hAκ hκ hAc hκc hAv hκv hAb hκb hba hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, hperf, pre⟩ := hOut
    exact J.tcbConfigure_invSpecA (bsp := fun _ => some (Fl4SpecA64.dataToVref (0#u64).bv, none)) hslot hcap hc hx B hlnI
      hlab hlbl he0 he1 he2 hcd hvd hba hRoots hcc hccap hvc hvk (fun y _ => bufDecZeroA y) hsl hab hAκ hκ hAc hκc hAv hκv
      hAb hκb hsp (.inr ⟨rfl, hperf, pre⟩) cptr
  | @configureBufPre baddr ptr rights asid va bits size mp ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he0 he1 he2 hcd hvd hRoots hcc hccap hwfc hencc hvc hvk
      hvdr hAκ hκ hAc hκc hAv hκv hAb hκb hba hbn hbal hsrcF hbits hag hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, hperf, pre⟩ := hOut
    exact J.tcbConfigure_invSpecA (bsp := fun y2 => some (Fl4SpecA64.dataToVref baddr.bv,
      some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), y2))) hslot hcap hc hx B hlnI
      hlab hlbl he0 he1 he2 hcd hvd hba hRoots hcc hccap hvc hvk
      (fun y hy => by
        rw [hsrcF] at hy
        exact bufDecNzA y (CapEqA.eq_abs hy.2 (fun _ _ _ h => by cases h)) hbn hbal)
      hsl hab hAκ hκ hAc hκc hAv hκv hAb hκb hsp (.inr ⟨rfl, hperf, pre⟩) cptr

  | setIpcBufZeroPre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he harg hne hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSetIpcBufZero_invSpecA hslot hcap hc hx B hlnI hlab hlbl he harg hsp hperf (.inr ⟨rfl, rfl, pre⟩) cptr
  | setIpcBufPre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he harg hbn hbal hsrcF hbits hag hAκ hκ hAsrc hκsrc
      hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSetIpcBuf_invSpecA hslot hcap hc hx B hlnI hlab hlbl he harg hbn hbal hsrcF hsl hab hAκ hκ hAsrc hκsrc
      hsp hperf (.inr ⟨rfl, rfl, pre⟩) cptr
  | setTimeoutNullPre hCnt P hCl hCs h1 hslot hcov hcap hext hlbl he hnullh hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSetTimeoutNull_invSpecA hslot hcap hc hx hlab hlbl he hnullh hsp hperf (.inr ⟨rfl, rfl, pre⟩) cptr
  | setTimeoutNonNullPre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he hnn hValid hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSetTimeoutNonNull_invSpecA hslot hcap hc hx hlab hlbl he hValid hsl hab hAκ hκ hAsrc hκsrc hsp hperf (.inr ⟨rfl, rfl, pre⟩) cptr
  | setSchedParamsNullPre hCnt P hCl hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he0 he1 he2 hmcp hprio harg hac
      hle1 hle2 hsc hold hfh hne hAκ hκ hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSspNull_invSpecA hslot hcap hc hx B hlnI hlab hlbl hext he0 he1 he2 hmcp hprio harg hac hle1 hle2 hsc
      hold hfh hne hsp hperf (.inr ⟨rfl, rfl, pre⟩) cptr
  | setSchedParamsEpPre hCnt P hCl hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl he0 he1 he2 hmcp hprio harg hac
      hle1 hle2 hsc hold hnn hValid hne hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSspEp_invSpecA hslot hcap hc hx B hlnI hlab hlbl hext he0 he1 he2 hmcp hprio harg hac hle1 hle2 hsc
      hold hValid hne hsl hab hAκ hκ hAsrc hκsrc hsp hperf (.inr ⟨rfl, rfl, pre⟩) cptr
  | setHighVSpaceNullPre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he hn hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSetHighVSpace_invSpecA hslot hcap hc hx hlab hlbl he (Or.inl hn) hsl hab hAκ hκ hAsrc hκsrc hsp (.inr ⟨rfl, hperf, pre⟩) cptr
  | setHighVSpaceLivePre hCnt P hCl hCs h1 hslot hcov hcap hext hSC hlbl he hcsrc hfind hAκ hκ hAsrc hκsrc hdec hrr =>
    obtain ⟨xc, σ1, -, -, hsp, pre, hperf⟩ := hOut
    exact J.tcbSetHighVSpace_invSpecA hslot hcap hc hx hlab hlbl he (Or.inr ⟨_, _, hcsrc, hfind⟩) hsl hab hAκ hκ hAsrc
      hκsrc hsp (.inr ⟨rfl, hperf, pre⟩) cptr

end

end

end Fl4ProofsA64.P3
