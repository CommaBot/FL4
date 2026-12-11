import Fl4ProofsA64.P3.S1aMainCfgStep
import Fl4ProofsA64.P1.S1aActYieldPlace
import Fl4ProofsA64.P3.S1aRunUser2

/-!
P3 (aarch64, W36 slot 2): **`SysPlace` at the exit of a `Send` entry on the `Configure` arm** (**`cfg_placeG`**). The arm writes `OS` slots (the target's CSpace / VSpace root slots), so
`sysPlace_noOS` does not apply; `SysPlace` comes from `syscall.handle_invocation.cfg.run` and is carried through `syscall.finish` by `syscall.finish.osKeep`.

Premises: **[P]** `∃ hPl : ArchPlat AR1, n = hPl.ipa`; the chain, `SysPlace` and the per-entry facts at the start; the arm (`S1aPre` over `CfgArm`); [J] `RunVcpuInv`. No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

set_option maxHeartbeats 8000000 in
/-- **`SysPlace` at the exit of a `Send` entry on the `Configure` arm** (module docstring). -/
theorem cfg_placeG {Kt : Set U64} {Re KLv : U64 → Nat} {n : U64} {ia ie : Nat} {K : capability.Cap → Prop} {g : S1aG BS}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s y : BS} {a a' : WA} {Ub Ac : Set U64}
    (hP : ∃ hPl : ArchPlat AR1, n = hPl.ipa)
    (D : S1aChainD bst AR1 g.H g.Cs g.OS g.Vc g.Uq Ub g.Pt g.Pp g.Tb g.Hr g.Te Kt g.Lv Re g.bits KLv n ia ie Ac K g.Ty s)
    (Pz : SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s extra slot)
    (hU : UserOK bst g.H.tcbs g.Cs g.H.omega g.H g.U s) (hC : CurRun bst s) (ni : bL.idleW s ≠ bL.curW s)
    (nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv bst g.H.tcbs s)
    (hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => CfgArm bst s c))
    (hsys : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a')) :
    SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS y extra slot := by
  obtain ⟨hPl, rfl⟩ := hP
  have hP : ∃ hPl' : ArchPlat AR1, hPl.ipa = hPl'.ipa := ⟨hPl, rfl⟩
  have hA := Wit2.ar1_total
  have h0 : S1aPre bst AR1 s a (fun s2 a2 => S1aCapArm bst (fun s c => CfgArm bst s c) s2 a2) := hpre
  have hR := syscall.prefix.addRv hA a D Pz hU hRV
    (Q' := fun s2 a2 => RunVcpuInv bst g.H.tcbs s2 ∧
      ∀ cptr, obj.Tcb.reg bst (bL.curW s2) s2 layout.reg.CAP = ok cptr → CfgArm bst s2 cptr)
    (fun _ _ _ _ _ rv hq => ⟨rv, hq⟩) h0
  have hQ := syscall.prefix.addKeep hA a D Pz hU
    (Q' := fun s2 a2 => ∀ cptr, obj.Tcb.reg bst (bL.curW s2) s2 layout.reg.CAP = ok cptr →
      TcbDec bst g.H g.Cs g.OS g.U Ac s2 cptr ∧
      SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s2 extra slot ∧
      LkDec bst g.H g.Cs g.OS g.U Ac s2 cptr ∧ CfgArm bst s2 cptr ∧ SnFlt bst g.H g.Cs g.OS Ac s2)
    (fun s2 a2 d Pz2 hU2 k hq cptr hc => by
      obtain ⟨_, _, D2⟩ := d
      have C2 := hC.of_keep k
      have ni2 := k.ni ni
      have harm := hq.2 cptr hc
      have m := SnDecMinX'.toMinX D2 Pz2 (SnDecMinX'.ofL C2 ni2 (k.nvm nvm) hq.1 (SnDecL.ofTcb (TcbArm.cfg (H := g.H) harm)))
      exact ⟨SnDecMinX.toFull D2 Pz2 hU2 m, Pz2, LkDec.ofMinX D2 Pz2 hU2 m, harm,  -- audit:anon-ok conjunction
        SnFlt.ofCur D2.ch.sys D2.ch.blk Pz2 C2 ni2 hq.1⟩) hR
  have key : syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false ⦃ _ y' _ =>
      SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS y' extra slot ⦄ := by
    unfold syscall.syscall
    step with sched.cur_thread.spec as ⟨t, et⟩
    have et' : t = bL.curW s := et
    subst et'
    refine WP.spec_bind hQ ?_
    intro next hn
    simp only [lift, bind_ok]
    refine WP.spec_bind (syscall.fault_ip_set.chainDK _ D Pz hn) ?_
    rintro s1 ⟨⟨Ub1, -, D1, -⟩, Pz1, h1⟩  -- audit:anon-ok destructuring
    refine WP.spec_bind h1 ?_
    intro f ⟨hf0, hrest⟩
    have hmm := syscall.send_range (number := fl4_abi.syscall.SysSend) (blk := true) (Or.inl ⟨rfl, rfl⟩)
    simp only [hf0, bne_self_eq_false, if_false, hmm.1, hmm.2]
    refine WP.spec_bind (syscall.budget_ok.chainDK (Q := _) hA a D1 hrest) ?_
    rintro ⟨b, s2, a2⟩ ⟨hb, ⟨Ub2, -, D2, -⟩, hq⟩  -- audit:anon-ok destructuring
    subst hb
    simp only [↓reduceIte, Bool.false_eq_true]
    have hd : syscall.dispatch_syscall bst AR1 s2 a2 fl4_abi.syscall.SysSend ⦃ s3 _ =>
        (S1aKD bst AR1 g.H g.Cs g.OS g.Vc g.Uq Ub2 g.Pt g.Pp g.Tb g.Hr g.Te Kt g.Lv Re g.bits KLv hPl.ipa ia ie Ac K g.Ty s2 s3 ∧
          RunVcpuInv bst g.H.tcbs s3) ∧ SysPlace bst g.H g.Cs g.H.frame g.H.replies g.H.ntfns g.OS s3 extra slot ⦄ := by
      refine WP.spec_and (syscall.dispatch_syscall.sendGen.chainDK hA a2 (blk := true) (Or.inl ⟨rfl, rfl⟩) D2
        (Dec := fun s c => TcbDec bst g.H g.Cs g.OS g.U Ac s c)
        (fun cptr hc => by
          obtain ⟨hDec, Pz2, hLk, harm, hFlt⟩ := hq cptr hc
          exact ⟨hDec, fun _ => hFlt, TcbArm.snRun hA hP D2 Pz2 hLk (TcbArm.cfg harm)⟩)
        (fun _ h => KDec.ofSnTcb hA hP D2 h _ _ _ _)) ?_
      obtain ⟨cptr, creg, -⟩ := specEx (WP.spec_and (P0.obj.Tcb.reg.p0 bst (bL.curW s2) s2 layout.reg.CAP bL.total)
        (spec_eq' (P0.obj.Tcb.reg.p0 bst (bL.curW s2) s2 layout.reg.CAP bL.total)))
      obtain ⟨-, Pz2, hLk, harm, -⟩ := hq cptr creg
      obtain ⟨⟨res1, X1, a2h⟩, hand, hx⟩ := specEx (syscall.handle_invocation.cfg.run hA hPl a2 cptr true false D2 Pz2 hLk harm)
      simp only [WP.uncurry'_pair] at hx
      obtain ⟨eres, P1, -⟩ := hx
      subst eres
      have eafter : syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) = ok (true, X1, a2h) := rfl
      have dsp1 : syscall.dispatch_syscall bst AR1 s2 a2 fl4_abi.syscall.SysSend = ok (X1, a2h) := by
        unfold syscall.dispatch_syscall
        rw [cur_thread_ok, bind_ok, creg, bind_ok, tcb_reg_eqA, bind_ok]
        simp only [↓reduceIte]
        rw [hand, bind_ok]
        show (syscall.after_invocation bst AR1 X1 a2h (core.result.Result.Ok ()) >>= fun x => ok (x.2.1, x.2.2)) = ok (X1, a2h)
        rw [eafter]
        simp only [bind_tc_ok]
      rw [dsp1, WP.spec_ok]
      exact P1
    refine WP.spec_bind hd ?_
    rintro ⟨s3, a3⟩ ⟨⟨⟨Ub3, -, D3, -⟩, hRV3⟩, P3⟩  -- audit:anon-ok destructuring
    refine WP.spec_bind (syscall.finish.osKeep hA a3 D3 hRV3) ?_
    rintro ⟨s', a''⟩ ⟨ko, ks⟩
    exact (WP.spec_ok _).2 (SysPlace.keepO P3 ko ks)
  rw [hsys, WP.spec_ok] at key
  exact key

/-- **`cfg_placeG` after a user step** (`run_next_user`'s premises): the entry facts at the user state come from the previous exit state. -/
theorem cfg_place_next {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {g1 : S1aG BS} {y y' : BS} {bl rl : List (U64 × U64)}
    {c sc cn ib : U64} {a a' : WA}
    (exit : S1aExitState bst AR1 g1.H g1.Cs g1.OS g1.Vc g1.Uq g1.Pt g1.Pp g1.Tb g1.Hr g1.Te Kt g1.U g1.Lv Re g1.bits KLv n0 ia ie K g1.Ty y)
    (ni : bL.idleW y ≠ bL.curW y) (R : RunCtx bst g1.H.tcbs c sc cn ib y)
    (hPl : SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y extra slot)
    (P : UsrPage g1 y bl) (hal : ∀ p ∈ bl, Aligned p.1) (hr : ∀ p ∈ rl, p.1.val < 37)
    (hAp : ∀ b, UsrAW bl rl c b → ∀ z ∈ g1.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32))
    (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa) (R' : RunCtx bst g1.H.tcbs c sc cn ib (usrS4 c y bl rl))
    (hpre : S1aPre bst AR1 (usrS4 c y bl rl) a (S1aCapArm bst fun s c => CfgArm bst s c))
    (hsys : syscall.syscall bst AR1 (usrS4 c y bl rl) a fl4_abi.syscall.SysSend false = ok (false, y', a')) :
    SysPlace bst g1.H g1.Cs g1.H.frame g1.H.replies g1.H.ntfns g1.OS y' extra slot := by
  have hW := P.hW hPl.heap
  have w : WritesIn bst y (usrBuf bst y bl) (fun b => b ∈ {b : U64 | ∃ p ∈ bl, p.1 = b}) := usrBuf_writes hal y
  have kOS : OSKeep bst g1.OS y (usrBuf bst y bl) :=
    OSKeep.ofApart hPl.os w (fun b hb z hz => hAp b (Or.inl hb) z hz)
  have hP' := SysPlace.keepO hPl kOS w.1
  have u : UserRegs bst g1.H.tcbs (usrBuf bst y bl) (usrS4 c y bl rl) := usrReg_userRegs R.inT hr _
  have uv : UserVcpu bst g1.Vc (usrS4 c y bl rl) (usrS4 c y bl rl) := UserVcpu.refl _
  have E0 := S1aExitState.user exit ni hW w hP'
  have E1 := (S1aEntryState.userRegs E0 u).1
  obtain ⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni', hRV⟩ := (S1aEntryState.userVcpu E1 uv).1
  have nvm : bL.mem (usrS4 c y bl rl) (stA (bL.curW (usrS4 c y bl rl))) ≠ sched.TS_RUNNING_VM := by
    rw [R'.cur, R'.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  exact cfg_placeG hP D Pz hU hC ni' nvm hRV hpre hsys

end Fl4ProofsA64.P3
