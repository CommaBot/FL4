import Fl4ProofsA64.P1.S1aActUtFam
import Fl4ProofsA64.P1.S1aActYieldPlace
import Fl4ProofsA64.P1.S1aBudgetSuff
import Fl4ProofsA64.P3.S1aActUtRunN

/-!
P3 (aarch64, Wave 36 slot 1): **`SysPlace` over the grown heap at the exit state of a Retype step, for any creatable type** (`utRetype_placeG`; the generic form of the `place` block of `utRetype_runN`).

From the per-run hook `UtRetHook` at the prefix's result state `s` (`Arm s cptr`, `Ca a1`), the chain `D` at `s`, `SysPlace`, `UserOK`, `CurRun` and `RunVcpuInv` at `s`, the dispatch `dispatch_syscall … SysSend = ok (X, a2)` and `finish X a2 = ok (y, a')`:
`handle_invocation.untyped.runXG` gives `SysPlace` at the state after the invocation (`X`: it is the dispatch's result, `after_invocation` is the identity on `Ok`), and `syscall.finish.osKeep` carries it to `y`.
Premises: none beyond hypotheses. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

/-- **`SysPlace` over `g'` at the exit state `y` of a `Send` Retype step** (module docstring). -/
theorem utRetype_placeG {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    (KT : KTab AR1 Kt KLv) {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : BS} {a1 : WA} {Ub Ac : Set U64}
    (D : S1aChainD bst AR1 g.H g.Cs g.OS g.Vc g.Uq Ub g.Pt g.Pp g.Tb g.Hr g.Te Kt g.Lv Re g.bits KLv n ia ie Ac K g.Ty s)
    (hal : ∀ b ∈ Ub, Aligned b)
    (Pz : SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s extra slot)
    (hU : UserOK bst g.H.tcbs g.Cs g.H.omega g.H g.U s) (hC : CurRun bst s) (hRV : RunVcpuInv bst g.H.tcbs s)
    {Arm : BS → U64 → Prop} {Ca : WA → Prop} {H' : Heap} {OS1 : Set U64} {q : BS} {aligned nt us win cptr : U64}
    (hRet : UtRetHook bst AR1 g.H g.Cs g.OS g.Vc g.Uq ia ie g.U extra slot true Arm Ca H' OS1 q aligned nt us win)
    (hArm : Arm s cptr) (hCa : Ca a1)
    (creg : obj.Tcb.reg bst (bL.curW s) s layout.reg.CAP = ok cptr)
    {X y : BS} {a2 a' : WA}
    (hdisp : syscall.dispatch_syscall bst AR1 s a1 fl4_abi.syscall.SysSend = ok (X, a2))
    (hfin : syscall.finish bst AR1 X a2 = ok (y, a')) :
    SysPlace bst H' g.Cs H'.frame H'.replies H'.ntfns (s1aRtSlots OS1 false nt us aligned win) y extra slot := by
  obtain ⟨r1, p, sb, fi, info, buf, length, dest, off, a5, lo, hi, Ac0, Ac', s1r, hslot, hlk, hcap, hinfo, hbuf, hex,
    hlen, hdp, masks, hfr, hdec, hE, ntok⟩ := hRet hArm hCa
  have Pz' : SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s extra r1.slot := hslot ▸ Pz
  have hsa0 : SchedAct bst s := fun _ hn =>
    have f := hC hn
    ⟨f.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩
  have hdec' : untyped.decode bst AR1 s a1 info.label length r1.slot (.Untyped p sb fi false) buf extra =
      ok (core.result.Result.Ok (), q, a5) := by
    rw [← syscall.decode_invocation.untyped_eq]; exact hdec
  have hsq : SchedAct bst q := by
    have h := untyped.decode.schedAct Wit2.ar1_total hdp Pz' D.ch.sys hcap masks (fun _ => hfr) hsa0 a1 info.label length buf
    rw [hdec', WP.spec_ok] at h
    exact h
  have E2 := hE _ hal D.ch.kc D.ch.col D.ch.fu
  have hrunX := syscall.handle_invocation.untyped.runXG Wit2.ar1_total KT E2 D
    (E2.sysPlace_fam D ntok rfl) (E2.rvi_fam D ntok hRV) (E2.tcbs_sub D ntok) (E2.tcbZero D ntok hRV)
    (E2.chainD_fam Wit2.ar1_total KT D masks D.ch.col.«case».slot (fun _ => hfr) hdec' ntok)
    hlk hcap hinfo hbuf hex hlen hdec hsq hU
  obtain ⟨⟨res1, X1, a2h⟩, hand, hx⟩ := specEx hrunX
  simp only [WP.uncurry'_pair] at hx
  obtain ⟨⟨H2, OS2, Hr2, Ac2, U2, ⟨eH, eO, -, -⟩, eres, -, -, kd, PX, -, hafter⟩, -⟩ := hx  -- audit:anon-ok destructuring pattern of `runXG`'s postcondition, not a constructor
  subst eres
  have eafter : syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) = ok (true, X1, a2h) := rfl
  have dsp1 : syscall.dispatch_syscall bst AR1 s a1 fl4_abi.syscall.SysSend = ok (X1, a2h) := by
    unfold syscall.dispatch_syscall
    rw [cur_thread_ok, bind_ok, creg, bind_ok, tcb_reg_eqA, bind_ok]
    simp only [↓reduceIte]
    rw [hand, bind_ok]
    show (syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) = ok (X1, a2h)
    rw [eafter]
    simp only [bind_tc_ok]
  have eXY := Prod.mk.inj (okinj (hdisp.symm.trans dsp1))
  obtain ⟨rfl, rfl⟩ := eXY
  rw [eafter, WP.spec_ok] at hafter
  simp only [WP.uncurry'_pair] at hafter
  obtain ⟨UbX, -, DX, -⟩ := kd
  have keep := syscall.finish.osKeep Wit2.ar1_total a2 DX hafter
  obtain ⟨⟨y1, af⟩, hfin1, keepY⟩ := specEx keep
  have ey := Prod.mk.inj (okinj (hfin.symm.trans hfin1))
  obtain ⟨rfl, -⟩ := ey
  subst eH eO
  rw [hslot] at PX
  have wuY : WuApart (s1aRtSlots OS1 false nt us aligned win) (bL.ksb y) := by
    rw [keepY.2]
    exact PX.wu
  exact { PX with ty := PX.ty.keep keepY.1, wu := wuY }

end

end Fl4ProofsA64.P3
