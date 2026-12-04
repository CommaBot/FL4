/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB SetTLSBase on another thread, at the record**.

* **`JStage3A.setTls_stepA`**: the TPIDR_EL0 word of the target and the spec's register write keep the record.
* **`JSyscallA.setTlsA`**: `decode_invocation` on a Thread cap with the SetTLSBase label at a syscall entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall). Success path with `t ≠ L.curW s`; the self-targeted call (which reschedules) and the `Err` returns are not
lifted.
New module.
-/
import Fl4ProofsA64.P3.Stage3TcbWordsA
import Fl4ProofsA64.P3.TcbInvokeThreadFieldsA
import Fl4ProofsA64.P3.EpFootHelpA
import Fl4ProofsA64.P3.ScSwitchA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

private theorem tlsSpecEqA {σ σTls σFinal : State Unit} {t : ObjRef} {x : Tcb} {word : Word}
    (hk : σ.kheap t = some (.tcb x))
    (hTls : σTls = Notif.updK σ t (.tcb (Notif.setReg x tlsBaseRegister word)))
    (htail : ((), σFinal) ∈ ((Fl4Spec.NonDet.when (t = σTls.curThread)
      (rescheduleRequired (Z := Unit))) σTls).1) :
    (.ok [], σFinal) ∈ ((fl4InvokeTcb (.setTLSBase t word)).run σ).1 := by
  have hInfo : archGetSanitiseRegisterInfo (Z := Unit) t σ =
      ({(decide (x.tcbArch.tcbVcpu ≠ none), σ)}, False) := by
    have hVcpu : archThreadGet (Z := Unit) ArchTcb.tcbVcpu t σ = ({(x.tcbArch.tcbVcpu, σ)}, False) := by
      unfold archThreadGet
      rw [nd_bind_oneD (Notif.getTcb_eq hk)]
      rfl
    unfold archGetSanitiseRegisterInfo
    rw [nd_bind_oneD hVcpu]
    rfl
  have hSet := Notif.asUser_setRegister_eq tlsBaseRegister word hk
  rw [← hTls] at hSet
  change (.ok [], σFinal) ∈ ((invokeTcb (.setTLSBase t word)).run σ).1
  simp only [invokeTcb]
  apply mem_liftED
  rw [nd_bind_oneD hInfo]
  have hWord : sanitiseRegister (decide (x.tcbArch.tcbVcpu ≠ none)) tlsBaseRegister word = word := rfl
  rw [hWord, nd_bind_oneD hSet, Notif.nd_gets_bind]
  exact mem_bind_ndD htail rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The spec state after the TLS register write. -/
def tlsStateA (σ : State Unit) (t : ObjRef) (y : Tcb) (v : Fl4SpecA64.Word) : State Unit :=
  updKSc σ t (.tcb (Notif.setReg y tlsBaseRegister v))

/-- The spec's SetTLSBase on a thread other than the current one. -/
theorem tlsSpecOtherA {σ : State Unit} {t : ObjRef} {y : Tcb} {w : Fl4SpecA64.Word}
    (hk : σ.kheap t = some (.tcb y)) (hOther : t ≠ σ.curThread) :
    (.ok [], tlsStateA σ t y w) ∈ ((fl4InvokeTcb (.setTLSBase t w)).run σ).1 := by
  refine tlsSpecEqA (σTls := Notif.updK σ t (.tcb (Notif.setReg y tlsBaseRegister w))) hk rfl ?_
  have h : t ≠ (Notif.updK σ t (.tcb (Notif.setReg y tlsBaseRegister w))).curThread := hOther
  rw [Fl4Spec.NonDet.when, if_neg h]
  rfl

/-- The spec's SetTLSBase on the current thread with no pending switch (the reschedule only sets
`chooseNewThread`). -/
theorem tlsSpecSelfA {σ : State Unit} {t : ObjRef} {y : Tcb} {w : Fl4SpecA64.Word}
    (hk : σ.kheap t = some (.tcb y)) (hc : t = σ.curThread) (hn : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    (.ok [], { tlsStateA σ t y w with schedulerAction := .chooseNewThread }) ∈
      ((fl4InvokeTcb (.setTLSBase t w)).run σ).1 := by
  refine tlsSpecEqA (σTls := Notif.updK σ t (.tcb (Notif.setReg y tlsBaseRegister w))) hk rfl ?_
  have h : t = (Notif.updK σ t (.tcb (Notif.setReg y tlsBaseRegister w))).curThread := hc
  rw [Fl4Spec.NonDet.when, if_pos h]
  rw [rescheduleRequired_noswitchA (σ := Notif.updK σ t (.tcb (Notif.setReg y tlsBaseRegister w))) (fun u => hn u)]
  exact Set.mem_singleton _

set_option maxHeartbeats 2000000 in
/-- **SetTLSBase at the record** (module docstring). -/
theorem JStage3A.setTls_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t v : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) :
    let s' := L.wr s (Endp.regA t (regIdxA tlsBaseRegister)) v
    BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
      (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
        J7A st (J7R2A st ar nA) Z H OS s' (tlsStateA σ (specPtr t) y v.bv) m →
        JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
          s' a (tlsStateA σ (specPtr t) y v.bv) m) := by
  intro s'
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hidx : (regIdxA tlsBaseRegister).val = 35 := rfl
  have hlt : (regIdxA tlsBaseRegister).val < 37 := by omega
  have vb : (Endp.regA t (regIdxA tlsBaseRegister)).val = t.val + 536 := by
    rw [Endp.regA_val hta hlt, hidx]
  have al : Aligned (Endp.regA t (regIdxA tlsBaseRegister)) := (Endp.regA_tf hta hlt).1
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have h := obj.Tcb.set_reg.blk (st := st) s (t := t) (r := regIdxA tlsBaseRegister) (v := v) (by omega)
      (BXI.blk J.sys.ent.bxi) htT
    rw [Endp.set_reg_eqA, WP.spec_ok] at h
    exact h.1
  refine ⟨blk', fun sysl symL userOK j7 => ?_⟩
  have w : WritesIn st s s' (PlainRegW Z.T) :=
    (writesIn_wr al).mono fun b hb => ⟨t, ht, by rw [hb, vb]; omega, by rw [hb, vb]; omega⟩
  obtain ⟨hE, -, -⟩ := write_reg_rel hP.e s σ J.ep ht hy tlsBaseRegister v
  have F : SchedFrameA σ (tlsStateA σ (specPtr t) y v.bv) :=
    SchedFrameA.upd_tcb (x' := Notif.setReg y tlsBaseRegister v.bv) hy ⟨rfl, rfl, rfl⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') (tlsStateA σ (specPtr t) y v.bv) := by
    have key : ∀ q, (tlsStateA σ (specPtr t) y v.bv).kheap q =
        if q = specPtr t then some (.tcb (Notif.setReg y tlsBaseRegister v.bv)) else σ.kheap q := by
      intro q
      simp only [tlsStateA, updKSc_kheap, Function.update_apply]
    have feN : Notif.FootEq N Z.T (L.mem s) (L.mem s') := by
      intro b hb hf
      refine mem_wr_ne' al hb fun h => ?_
      have ev : b.val = t.val + 536 := by rw [← h]; exact vb
      rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, h1⟩
      · have := hP.n.disj q hq t ht; omega
      · have hua := hP.e.tcb u hu
        have a1 : t.val % 4096 = 0 := hta.align
        have a2 : u.val % 4096 = 0 := hua.align
        have hv : b.val = u.val + 3328 ∨ b.val = u.val + 3336 ∨ b.val = u.val + 256 ∨ b.val = u.val + 3448 ∨
            b.val = u.val + 3496 ∨ b.val = u.val + 3504 := by
          rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
            rw [h1] <;>
            simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.prioA_eq', Notif.nextEp_eq,
              Notif.prevEp_eq] <;>
            rw [Notif.tfield_val hua] <;> simp
        omega
    have kvN : Notif.KView σ (tlsStateA σ (specPtr t) y v.bv) := by
      refine ⟨fun q z h => ?_, fun q z h => ?_⟩
      · rw [key, if_neg (fun e => by rw [e, hy] at h; cases h)]; exact h
      · by_cases e : q = specPtr t
        · rw [e, hy] at h
          cases h
          exact ⟨Notif.setReg y tlsBaseRegister v.bv, by rw [key, if_pos e], rfl, rfl, rfl⟩
        · exact ⟨z, by rw [key, if_neg e]; exact h, rfl, rfl, rfl⟩
    exact J.ntfn.frame hP.n feN kvN
  exact J.of_plainTcbA ht hy (Notif.setReg y tlsBaseRegister v.bv).tcbArch rfl w blk' sysl symL userOK j7 hE ntfn

set_option maxHeartbeats 2000000 in
/-- **TCB SetTLSBase on another thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setTlsA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t v : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetTLSBase) (hlen : ¬ len < 1#u64)
    (hv : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok v) (hne : t ≠ L.curW s) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have R := J1.setTls_stepA (st := st) (v := v) ht hy
  obtain ⟨-, K⟩ := R
  set s2 := L.wr s1 (Endp.regA t (regIdxA tlsBaseRegister)) v with hs2
  have hcur1 : σ1.curThread = specPtr (L.curW s1) := J1.j.1.sch.curThread
  have hcur0 : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have eq1 : L.curW s1 = L.curW s := specPtr_inj (hcur1.symm.trans hcur0)
  have hidx : layout.reg.TLS_BASE = regIdxA tlsBaseRegister := by
    rw [layout.reg.TLS_BASE, layout.reg.TPIDR_EL0]
    rfl
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetTLSBase_postA (ctx := ⟨len, buf, call, slot, extra⟩) hstall hlen hv hr, hidx]
    dsimp only
    rw [← hs2]
    have e2 : L.curW s2 = L.curW s := by
      refine Eq.trans ?_ eq1
      have hq := J1.sys.ent.bxi.1.choose_spec.choose_spec
      have hn : NodePlaced st H.tcbs s1 (L.cpu s1) := hq.nodes _ hq.cur
      have hta : TcbAddr t := J1.sr.core.tcbs t ht
      have htT : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
      have c0 : layout.node.CUR_THREAD.val < 4288 := by simp
      have hlt : (regIdxA tlsBaseRegister).val < 37 := Endp.regIdxA_lt _
      have al : Aligned (Endp.regA t (regIdxA tlsBaseRegister)) := (Endp.regA_tf hta hlt).1
      have er : Endp.regA t (regIdxA tlsBaseRegister) = wa t 536#u64 := by
        apply UScalar.eq_of_val_eq
        have h1 : (regIdxA tlsBaseRegister).val = 35 := rfl
        have h2 : (536#u64 : U64).val = 536 := by simp
        rw [Endp.regA_val hta hlt, Notif.tfield_val hta (by omega : (536#u64 : U64).val < 4096), h1, h2]
      have hw : WritesIn st s1 s2 (· = Endp.regA t (regIdxA tlsBaseRegister)) := writesIn_wr al
      have ecpu : L.cpu s2 = L.cpu s1 := L.cpu_wr _ _ _
      unfold LawfulStore.curW
      rw [ecpu, nodeAt_of_ksb hw.1]
      refine hw.mem_eq (nodeAt_aligned hn c0 (by simp)) fun e => ?_
      exact node_ne_field hn c0 htT hta (K := 536#u64) (by simp) (e.trans er)
    rw [if_neg (fun e => hne (e.trans e2)), bind_ok]
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (tlsStateA σ1 (specPtr t) y v.bv) m
  have J2 := K sysl symL userOK j7
  refine ⟨xc, σ1, _, _, hkc, rfl, hsp, ?_, hdec, Z.Q, Z.R, J2, Sched.BodyEndA.ofTcbUpd J hkc hy rfl⟩
  refine tlsSpecOtherA hy ?_
  show specPtr t ≠ σ1.curThread
  rw [hcur1, eq1]
  exact fun e => hne (specPtr_inj e)

end

end

end Fl4ProofsA64.P3
