/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **TCB UnbindNotification at the record**.

* **`JStage3A.unbindNtfn_stepA`**: `unbind_notification t` on a bound thread keeps the record (the TCB-side unlink of
  delete-hooks' `thrUnbind_recA`, carried back to `JStage3A` with `of_ipcStepA`).
* **`JSyscallA.unbindNtfnA`**: `decode_invocation` on a Thread cap with the UnbindNotification label at a syscall
  entry.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1` (`numNodes = 1`, the remote
stall). The thread has a bound notification (`hb`; the other case is an `Err` return, not lifted).
New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3SignalIdleA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3TcbNtfnFrA
import Fl4ProofsA64.P3.DelThrUnbindA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The spec state after unbinding the notification at `p` from the thread at `t`. -/
def unbindStateA (σ : State Unit) (p t : ObjRef) (x : Notification) (y : Tcb) : State Unit :=
  updKSc (updKSc σ p (.notification { x with ntfnBoundTcb := none })) t (.tcb { y with tcbBoundNotification := none })

set_option maxHeartbeats 2000000 in
/-- **`unbind_notification` at the record** (module docstring). -/
theorem JStage3A.unbindNtfn_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    {t : U64} (ht : t ∈ Z.T) (h0 : L.mem s (boundA t) ≠ 0#u64) :
    ∃ x y, L.mem s (boundA t) ∈ N ∧
      σ.kheap (specPtr (L.mem s (boundA t))) = some (.notification x) ∧ σ.kheap (specPtr t) = some (.tcb y) ∧
      y.tcbBoundNotification = some (specPtr (L.mem s (boundA t))) ∧
      ∃ s', notification.unbind_notification st s t = ok s' ∧
        BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' ∧
        (SysL st H Z.Cs OS ia ie s' → SymL st H Z.Cs s' → Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s' →
          J7A st (J7R2A st ar nA) Z H OS s'
            (unbindStateA σ (specPtr (L.mem s (boundA t))) (specPtr t) x y) m →
          JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a
            (unbindStateA σ (specPtr (L.mem s (boundA t))) (specPtr t) x y) m) := by
  have T := J.toTA sact noSwitch
  have hP := J.iplaced
  have htT : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have blk := BXI.blk J.sys.ent.bxi
  set p := L.mem s (boundA t) with hpdef
  have hpN : p ∈ N := J.ipcHeapCov.ntfn _ (blk.2.2.1.2.2.bnd t htT h0)
  have back : L.mem s (Notif.nBoundA p) = t := blk.2.2.1.2.2.bs.tb t htT h0
  have t0 : t ≠ 0#u64 := J.sr.place.nz t _ ((J.sr.thT t).2 ht)
  obtain ⟨y, hy, hrel⟩ := J.ep.tcb t ht
  obtain ⟨x, hk, hnrel⟩ := J.ntfn.ntfn p hpN
  have hxb : x.ntfnBoundTcb = some (specPtr t) := by rw [hnrel.bound, back]; exact Notif.optRef_ne t0
  have hyb : y.tcbBoundNotification = some (specPtr p) := by
    have : tBoundA t = boundA t := rfl
    rw [hrel.bound, this, ← hpdef]; exact Notif.optRef_ne h0
  have eun : notification.unbind_notification st s t = ok (L.wr (L.wr s (ntfnBtA p) 0#u64) (boundA t) 0#u64) :=
    tcbUnbindNtfnWritesA s t p h0 hpdef.symm
  set s' := L.wr (L.wr s (ntfnBtA p) 0#u64) (boundA t) 0#u64 with hs'
  set σ' := unbindStateA σ (specPtr p) (specPtr t) x y with hσ'
  have sp : unbindNotification (Z := Unit) (specPtr t) σ = ({((), σ')}, False) :=
    tcbUnbindNotification_specA hk hy hyb
  have blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' := by
    have h := Fl4ProofsA64.P1.notification.unbind_notification.blk (st := st) s t blk htT
    rwa [eun, WP.spec_ok] at h
  refine ⟨x, y, hpN, hk, hy, hyb, s', eun, blk', fun sysl symL userOK j7 => ?_⟩
  obtain ⟨s2, e2, σ2, sp2, T2, w2, -, -, -, -, -, tw⟩ :=
    exists_of_specA (T.thrUnbind_recA (st := st) ht)
  rw [eun] at e2
  obtain rfl := ok_inj_ff e2
  have eσ : σ2 = σ' := by
    rw [sp] at sp2
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst sp2))).2.symm
  subst eσ
  rw [← hpdef] at w2
  have ne : specPtr t ≠ specPtr p := fun e => by rw [e, hk] at hy; cases hy
  have key : ∀ q, σ'.kheap q =
      if q = specPtr t then some (.tcb { y with tcbBoundNotification := none })
      else if q = specPtr p then some (.notification { x with ntfnBoundTcb := none }) else σ.kheap q := by
    intro q
    simp only [hσ', unbindStateA, updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) →
      σ'.kheap q = some o := fun q o h n1 n2 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm),
      if_neg (fun e => by rw [e, hk] at h; exact n2 x (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z, o ≠ .notification z) →
      σ.kheap q = some o := fun q o h n1 n2 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · split at h
      · exact absurd (Option.some.inj h).symm (n2 _)
      · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ w, σ'.kheap q = some (.tcb w) ∧ w.tcbState = z.tcbState ∧
      w.tcbSchedContext = z.tcbSchedContext ∧ w.tcbFault = z.tcbFault ∧ w.tcbIpcframe = z.tcbIpcframe ∧
      w.tcbIpcBuffer = z.tcbIpcBuffer ∧ w.tcbMcpriority = z.tcbMcpriority ∧ w.tcbYieldTo = z.tcbYieldTo ∧ w.tcbFlags = z.tcbFlags := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨{ y with tcbBoundNotification := none }, by rw [key, if_pos e], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have e' : q ≠ specPtr p := fun c => by rw [c, hk] at h; cases h
      exact ⟨z, by rw [key, if_neg e, if_neg e']; exact h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have bwdT : ∀ q w, σ'.kheap q = some (.tcb w) → ∃ z, σ.kheap q = some (.tcb z) ∧ w.tcbState = z.tcbState ∧
      w.tcbSchedContext = z.tcbSchedContext := by
    intro q w h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl, rfl⟩
    · split at h
      · cases h
      · exact ⟨w, h, rfl, rfl⟩
  have K : IpcKeepA σ σ' := by
    refine ⟨fun q z h => ?_, fun q z k h => ⟨z, k, keepO q _ h (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩,
      fun q z k h => ⟨z, k, backO q _ h (fun _ e => by cases e) (fun _ e => by cases e), rfl⟩⟩
    obtain ⟨w, hw, -, -, f, g, h', i, j, j'⟩ := fwdT q z h
    exact ⟨w, hw, f, g, h', i, j, j'⟩
  have F : SchedFrameA σ σ' := tcbNtfnPair_frameA hk hy ⟨rfl, rfl, rfl⟩
  have hfit : p.val + 64 ≤ 2 ^ 64 := by
    have := hP.n.ntfn p hpN
    exact this.fits
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w2.mono fun b hb => by
    rcases hb with rfl | rfl
    · exact ntfnBtA_stepNA hpN hfit
    · exact boundA_stepNA hP.e.tcb ht
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e) (fun _ e => by cases e))
    (fun u z h => by
      obtain ⟨w, hw, -, e, -⟩ := fwdT u z h
      exact ⟨w, hw, e⟩)
    (fun u w h => bwdT u w h)
  have Qk : QKeepA σ σ' := QKeepA.ofBwd fun q o h => by
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb y, by rw [e]; exact hy, QObjA.ofTcb rfl⟩
    · split at h
      · rename_i e
        cases h
        exact ⟨.notification x, by rw [e]; exact hk, QObjA.ofNtfn (List.Sublist.refl _)⟩
      · exact ⟨o, h, QObjA.refl o⟩
  exact J.of_ipcStepA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) w F.1 F.2.1 Qk F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 T2.sr T2.ep T2.ntfn T2.reply K
    (fun u hu O h h8 => tw.1 u hu O (by omega) h8 (by omega))
    T2.sinv T2.sidle T2.runVcpu T2.blkQ sv

set_option maxHeartbeats 2000000 in
/-- **TCB UnbindNotification at a syscall entry** (module docstring). -/
theorem JSyscallA.unbindNtfnA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBUnbindNotification) (hb : L.mem s (boundA t) ≠ 0#u64) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ2) ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) none)).run σ1).1 ∧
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
  have sact : SActA σ1 :=
    { f1 := fun u h => by
        have : σ1.schedulerAction = σ.schedulerAction := rfl
        rw [this, J.act] at h; cases h
      f2 := ⟨{ xc with tcbState := .restart }, by rw [hσ1]; simp [stUpdA, setObjA], Or.inr (Or.inl rfl)⟩ }
  have noSw : ∀ u, σ1.schedulerAction ≠ .switchThread u := fun u => J.noSwitch u
  have hbound : L.mem s1 (boundA t) = L.mem s (boundA t) := by
    have hct : TcbAddr (L.curW s) := J.sr.core.tcbs _ J.sr.curT
    have hta : TcbAddr t := J.sr.core.tcbs t ht
    refine mem_wr_ne' (by rw [stA_eq]; exact field_aligned hct (by simp) (by simp))
      (field_aligned hta (K := 3368#u64) (by simp) (by simp)) ?_
    intro e
    have ev := congrArg UScalar.val e
    have v1 : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
      rw [stA_eq, Notif.tfield_val hct (by decide : (3328#u64 : U64).val < 4096)]; rfl
    have v2 : (boundA t).val = t.val + 3368 := by
      show (wa t 3368#u64).val = _
      rw [Notif.tfield_val hta (by decide : (3368#u64 : U64).val < 4096)]; rfl
    have a1 : t.val % 4096 = 0 := hta.align
    have a2 : (L.curW s).val % 4096 = 0 := hct.align
    omega
  have hb1 : L.mem s1 (boundA t) ≠ 0#u64 := by rw [hbound]; exact hb
  have R := J1.unbindNtfn_stepA (st := st) sact noSw ht hb1
  obtain ⟨x, y, hpN, hk, hy, hyb, s2, eun, -, K⟩ := R
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  have hnz : L.mem s (boundA t) ≠ 0#u64 := hb
  have perf := tcbUnbindNotification_performA (st := st) (ar := ar) (T := Z.T) (N := N)
    (ctx := ⟨len, buf, call, slot, extra⟩) (σRestart := σ1) hstall hb hr hnz hbound J1.iplaced.n ht
    (hbound ▸ hpN) (hbound ▸ hk) hy (hbound ▸ hyb)
  obtain ⟨⟨r, s3, a3⟩, ed, er, ea, es, -, hmem⟩ := exists_of_specA perf
  simp only at er ea es hmem
  subst er ea
  have es2 : s3 = s2 := by
    have := tcbUnbindNtfnWritesA (st := st) s1 t (L.mem s (boundA t)) hnz hbound
    rw [this] at eun
    rw [es]; exact ok_inj_ff eun
  subst es2
  have hdec : syscall.decode_invocation st ar s a3 lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), s3, a3) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    exact ed
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec
    (unbindStateA σ1 (specPtr (L.mem s1 (boundA t))) (specPtr t) x y) m
  have J2 := K sysl symL userOK j7
  refine ⟨xc, σ1, _, s3, hkc, rfl, hsp, ?_, hdec, Z.Q, Z.R, J2, Sched.BodyEndA.ofNtfnTcb J hkc hk hy rfl⟩
  rw [hbound]
  exact hmem

end

end

end Fl4ProofsA64.P3
