import Fl4ProofsA64.P1.S1aActArmEntRv
import Fl4ProofsA64.P1.S1aCSendEV
import Fl4ProofsA64.P1.S1aCReplyW
import Fl4ProofsA64.P1.S1aKsbGen
import Fl4ProofsA64.P1.S1aActXferX

/-!
P1 (aarch64, A64-P1 Wave-29 slot 4): **`Send` / `NBSend` on an Endpoint cap, from the start-state facts.**

* **`EpArm`**: the lookups give an Endpoint cap with the send right.
* **`syscall.decode_invocation.epSend`**: the arm returns `Ok`, keeps [J] `RunVcpuInv` and `SchedAct` (`send_ipc.rvX` / `.schedActX`).
* **`syscall.handle_invocation.ep.run`** / **`EpArm.snRun`**, **`InvDec.ofEp`**: the run and decode hooks of `sendGen`.
* **`syscall.syscall.sendE.entBA`** / **`.entCA`**: as `sendC3.entBA` / `.entCA` (`entCA`: `RunVcpuInv` at the exit).

No `[S]`; [P] `P0.ArchTotal`, [J] `RunVcpuInv`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s
local notation "KDc" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  KDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp
local notation "ID" Ub:max s:max a:max c:max call:max blk:max don:max fp:max =>
  InvDec st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s a c call blk don fp

variable (st) in
/-- **The Endpoint-send arm**: the lookups give an Endpoint cap with the send right. -/
def EpArm (s : S) (cptr : U64) : Prop :=
  ∃ r1 e b rv g gr buf info e', cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) ∧
    obj.Slot.cap st r1.slot s = ok (.Endpoint e b true rv g gr) ∧ msg.msg_info st s (L.curW s) = ok info ∧
    msg.lookup_ipc_buffer st s false (L.curW s) = ok buf ∧
    ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e')

theorem InvLk.ofEp {s : S} {cptr : U64} (h : EpArm st s cptr) : InvLk st s cptr := by
  obtain ⟨r1, e, b, rv, g, gr, buf, info, e', h1, h2, h3, h4, h5⟩ := h
  exact ⟨r1, _, buf, info, e', h1, h2, h3, h4, h5⟩

theorem SnDecL.ofEp {s : S} {cptr : U64} (h : EpArm st s cptr) : SnDecL st SnArmE XnoneG s cptr := by
  intro r1 cap buf info e er ec ei eb ee
  obtain ⟨r1', e0, b, rv, g, gr, buf', info', e', hlk, hcap, -⟩ := h
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  exact ⟨Or.inr ⟨e0, b, rv, g, gr, rfl⟩, trivial⟩

set_option maxHeartbeats 8000000 in
/-- **The Endpoint-send arm of `decode_invocation`** (any `call` / `don`): `Ok`, [J] `RunVcpuInv` and `SchedAct` kept. -/
theorem syscall.decode_invocation.epSend (hA : P0.ArchTotal ar) {s : S} {e b : U64} {rv g gr : Bool} (D : CD Ub s)
    (Dp : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b true rv g gr) extra)
    (Pp' : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b true rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b true rv g gr) blk call don fp buf extra
      ⦃ r s1 _ => r = core.result.Result.Ok () ∧ RunVcpuInv st H.tcbs s1 ∧ (SchedAct st s → SchedAct st s1) ⦄ := by
  have hH : H e = some .ep := Dp.cap.1.1 e b true rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := Dp.bxi.1.choose_spec.choose_spec.curT
  have hT := Dp.bxi.1.choose_spec.choose_spec.tcbs
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := Dp.bxi.2.1.resume Dp.act
  unfold syscall.decode_invocation
  rw [cur_thread_ok, bind_ok]
  dsimp only
  rw [ite_eq_left rfl]
  have sa : sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 => SchedAct st s → SchedAct st s1 ⦄ := by
    obtain ⟨Q, R, q⟩ := Dp.bxi.blk.1
    by_cases hs : SchedAct st s
    · exact WP.spec_mono (sched.set_thread_state.schedAct s _ _ q hct hs) fun _ h _ => h
    · exact WP.spec_mono (sched.set_thread_state.restart_blk (Es := ∅) s _ Dp.bxi.blk hct (runnable_ok Dp.run).1
        (runnable_ok Dp.run).2) fun _ _ h => absurd h hs
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.restartQ D.I Dp Pp' D.ch.sys D.ch.sym)
    (sched.set_thread_state.restart_blk (Es := ∅) s _ Dp.bxi.blk hct (runnable_ok Dp.run).1 (runnable_ok Dp.run).2)) sa) ?_
  rintro s1 ⟨⟨⟨R1, -, k1, -⟩, h1, -, e1, kt1⟩, sa1⟩
  have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
  have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
    rw [hH] at hk; cases hk
    exact ⟨slot, Pp'.src, by rw [k1.capA Pp'.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
  have hc1 := Dp.cb.restart hT kt1 e1
  have cur1 : L.curW s1 = L.curW s := kt1.curW
  have R1v := Dp.rv.restart kt1 (Dp.rv.zero hct Dp.nvm)
  have hvm1 : L.mem s1 (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [e1]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM]
  have hdon : don = true → L.mem s1 (scA (L.curW s)) ≠ 0#u64 := fun _ => by rw [kt1.scf hct]; exact hsc
  have rvS : endpoint.send_ipc st ar s1 a blk call b g gr don (L.curW s) e ⦃ s2 _ => RunVcpuInv st H.tcbs s2 ⦄ :=
    endpoint.send_ipc.rvX hA s1 a blk call b g gr don (L.curW s) e (Pp'.keepO k1 kb1) D.I.del.sca D.I.ts R1.sys
      R1.sym hp h1 (Dp.user.ksb kb1) hc1 hdon hH R1v hvm1
  have saS : endpoint.send_ipc st ar s1 a blk call b g gr don (L.curW s) e
      ⦃ s2 _ => SchedAct st s → SchedAct st s2 ⦄ := by
    by_cases hs : SchedAct st s
    · exact WP.spec_mono (endpoint.send_ipc.schedActX hA s1 a blk call b g gr don (L.curW s) e (Pp'.keepO k1 kb1)
        D.I.del.sca D.I.ts R1.sys R1.sym hp h1 (Dp.user.ksb kb1) hc1 hdon hH R1v (sa1 hs) (fun _ => cur1))
        fun r h => by
          obtain ⟨s2, a2⟩ := r
          simp only [WP.uncurry'_pair] at h ⊢
          exact fun _ => h
    · exact WP.spec_mono rvS fun r _ => by
        obtain ⟨s2, a2⟩ := r
        simp only [WP.uncurry'_pair]
        exact fun h => absurd h hs
  refine WP.spec_bind (WP.spec_and rvS saS) ?_
  rintro ⟨s2, a2⟩ ⟨h2, h3⟩
  simp only [WP.uncurry'_pair] at h2 h3
  exact (WP.spec_ok _).2 ⟨rfl, h2, h3⟩

set_option maxHeartbeats 4000000 in
/-- **`handle_invocation` on the Endpoint-send arm** (`Send` shape): `Ok`, `SysPlace` and [J] `RunVcpuInv` after (the tail
as in `handle_invocation.ntfn.run`). -/
theorem syscall.handle_invocation.ep.run (hA : P0.ArchTotal ar) {s : S} (a : A) (cptr : U64) (blk : Bool) (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (harm : EpArm st s cptr) :
    syscall.handle_invocation st ar s a false blk false false cptr ⦃ r s1 _ => r = core.result.Result.Ok () ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot ∧ RunVcpuInv st H.tcbs s1 ⦄ := by
  obtain ⟨r1, e0, b, rv, g, gr, buf, info, e, hlk, hcap, hinfo, hbuf, hex⟩ := harm
  obtain ⟨Dp, Pp'⟩ := hDec r1 _ buf info e hlk hcap hinfo hbuf hex
  have hct : L.curW s ∈ H.tcbs := D.ch.blk.1.choose_spec.choose_spec.curT
  unfold syscall.handle_invocation
  rw [cur_thread_ok, bind_ok, hinfo, bind_ok, hlk, bind_ok]
  dsimp only
  rw [hcap, bind_ok, hbuf, bind_ok, hex, bind_ok]
  dsimp only
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ fun length _ => ?_
  · split <;> (try split) <;> exact (WP.spec_ok _).2 trivial
  have dec := syscall.decode_invocation.epSend hA D Dp Pp' hcap a info.label length blk false false false buf
  have arm := syscall.decode_invocation.ep_armV hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a info.label length
    blk false false false buf
  have armS := syscall.decode_invocation.ep_armSAt hA D.I Dp Pp' D.ch.sys D.ch.sym D.ch.hks hcap a info.label length
    blk false false false buf
  refine WP.spec_bind (WP.spec_and dec (WP.spec_and arm armS)) ?_
  rintro ⟨r3, s1, a1⟩ ⟨hd, ha, hS⟩
  simp only [WP.uncurry'_pair] at hd ha hS ⊢
  obtain ⟨rfl, hRV, -⟩ := hd
  obtain ⟨⟨hSys, -⟩, hb, -, -, hvk, -⟩ := ha
  have P1 : SysPlace st H Cs H.frame H.replies H.ntfns OS s1 extra slot :=
    SysPlace.ofXfer Pz hSys.1.sys.stz.1.1.mdbS hS.2.2.2 hvk.ksb
  try dsimp only
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  by_cases hr : i = sched.TS_RESTART
  · rw [ite_eq_left hr]
    have hsr : L.mem s1 (stA (L.curW s)) = sched.TS_RESTART := by rw [← ei]; exact hr
    have hz : L.mem s1 (runVcpuA (L.curW s)) = 0#u64 :=
      hRV.zero hct (by rw [hsr]; simp [sched.TS_RESTART, sched.TS_RUNNING_VM])
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨⟨Q, Rq, q⟩, -, hX, -, hSg⟩ := hb
    refine WP.spec_bind (WP.spec_and (sched.set_thread_state.sysPlace q P1 hct sched.TS_RUNNING)
      (sched.set_thread_state.rvi s1 _ _ Q Rq q hct hX.1 hSg.sub hRV (Or.inr hz))) fun s3 h3 => ?_
    exact (WP.spec_ok _).2 ⟨rfl, h3.1, h3.2.2⟩
  · rw [ite_eq_right hr]
    exact (WP.spec_ok _).2 ⟨rfl, P1, hRV⟩

/-- **`SnRun` holds on the Endpoint-send arm**. -/
theorem EpArm.snRun (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} {blk : Bool} (D : CD Ub s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (hDec : LkDec st H Cs OS U Ac s cptr)
    (harm : EpArm st s cptr) : SnRun st ar H Cs OS Ac extra slot blk s a cptr := by
  refine WP.spec_mono (syscall.handle_invocation.ep.run hA a cptr blk D Pz hDec harm) ?_
  rintro ⟨r, s1, a1⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨rfl, P, R⟩ := h
  exact ⟨P, fun e he => by simp at he, (WP.spec_ok _).2 R⟩

set_option maxHeartbeats 8000000 in
/-- **The decode hook on the Endpoint-send arm** (the `Send` shape). -/
theorem InvDec.ofEp (hA : P0.ArchTotal ar) {s : S} {a : A} {cptr : U64} {blk : Bool} (D : CD Ub s)
    (hKD : KDc Ub s a cptr false blk false false) (hLk : LkDec st H Cs OS U Ac s cptr) (hs : SchedAct st s)
    (harm : EpArm st s cptr) : ID Ub s a cptr false blk false false := by
  intro r1 cap buf info e length er ec ei eb er2
  obtain ⟨Dp, Pp'⟩ := hLk r1 cap buf info e er ec ei eb er2
  obtain ⟨r1', e0, b, rv, g, gr, buf', info', e', hlk, hcap, -⟩ := harm
  rw [er] at hlk; cases ok_inj_ff hlk
  rw [ec] at hcap; cases ok_inj_ff hcap
  refine WP.spec_mono (WP.spec_and (hKD r1 _ buf info e length er ec ei eb er2)
    (syscall.decode_invocation.epSend hA D Dp Pp' ec a info.label length blk false false false buf)) fun r h => ?_
  obtain ⟨r, s1, a1⟩ := r
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨hk, rfl, -, hsa⟩ := h
  exact ⟨hk, hsa hs, by simp, fun hc => absurd hc (by simp)⟩

set_option maxHeartbeats 16000000 in
/-- **`Send` / `NBSend` on an Endpoint cap keep `SchedAct` and give `CurRun`**, from the start-state facts. -/
theorem syscall.syscall.sendE.entBA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s' ⦄ :=
  syscall.syscall.sendGen.entBA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmE)
    (Dec := fun s c => SnDecE st H Cs OS U Ac s c) (Arm := fun s c => EpArm st s c) hpre
    (fun h => SnDecL.ofEp h) (fun h => SnDecFull.toE h) (fun h => InvLk.ofEp h)
    (fun D2 Pz2 hLk2 harm => EpArm.snRun hA D2 Pz2 hLk2 harm)
    (fun h => syscall.syscall.sendE.entK hA a hnum D Pz h hU) (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (fun D2 hsa h harm => InvDec.ofEp hA D2 (KDec.ofSnE hA D2 h _ _ _ _)
      (fun r1 cap buf info e x1 x2 x3 x4 x5 => let y := h r1 cap buf info e x1 x2 x3 x4 x5; ⟨y.2.1, y.2.2⟩) hsa harm)

set_option maxHeartbeats 16000000 in
/-- **`sendE.entBA` plus [J] `RunVcpuInv` at the exit.** -/
theorem syscall.syscall.sendE.entCA (hA : P0.ArchTotal ar) {s : S} (a : A) {number : Std.I64} {blk : Bool}
    (hnum : (number = fl4_abi.syscall.SysSend ∧ blk = true) ∨ (number = fl4_abi.syscall.SysNBSend ∧ blk = false))
    (D : CD Ub s) (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (nvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (hRV : RunVcpuInv st H.tcbs s)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧
            ∀ cptr, obj.Tcb.reg st (L.curW s2) s2 layout.reg.CAP = ok cptr → EpArm st s2 cptr ⦄ ⦄ ⦄ ⦄) :
    syscall.syscall st ar s a number false ⦃ _ s' _ =>
      (S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s') ∧ RunVcpuInv st H.tcbs s' ⦄ :=
  syscall.syscall.sendGen.entCA hA a hnum D Pz hU hC ni nvm hRV (G := SnArmE)
    (Post := fun s' => S1aStepEnt st H Cs OS U ia ie s' ∧ SchedAct st s' ∧ CurRun st s')
    (Dec := fun s c => SnDecE st H Cs OS U Ac s c) (Arm := fun s c => EpArm st s c) hpre
    (fun h => SnDecL.ofEp h) (fun h => SnDecFull.toE h)
    (fun D2 Pz2 hLk2 harm => EpArm.snRun hA D2 Pz2 hLk2 harm)
    (fun D2 h _ _ _ _ => KDec.ofSnE hA D2 h _ _ _ _)
    (syscall.syscall.sendE.entBA hA a hnum D Pz hU hC ni nvm hRV hpre)

end Fl4ProofsA64.P1.W7.R.ST
