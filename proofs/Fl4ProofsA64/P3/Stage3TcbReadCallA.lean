/-
P3 (aarch64, A64-P3 Stage 4, line tcbregr): **TCB ReadRegisters, Call, no source suspension, at the record**.

* **`JSyscallA.readRegsCallA`**: `decode_invocation` on a Thread cap with the ReadRegisters label, `Call` flag set,
  suspension bit clear, at a syscall entry: the caller's `Restart`, the reply (badge `0`, the register words in the message
  registers and the caller's IPC buffer, the message info; `tcbReadRegisters_callReplyFA`) and the caller's `Running`.
  The record is rebuilt once, at the final state, from the entry's J-state after the `Restart` by `of_replyStepA`; the
  relations come from the spec step being `SIKA` / `UQBA` (`Stage3TcbReadCallSpecA`) and the fine write set
  `RcvRegA caller ∨ BufW Bf` (registers of the caller and tracked buffer words).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`; [S] `h1`; decode-site facts `hlen`, `hf`, `hn`,
`hlo`, `hhi`, `hself`; **[S] `hu`** (F2: the caller's receive-buffer frames are user frames, the S3 user-memory relation;
a selector at the reached state, not an all-states premise). New module.
-/
import Fl4ProofsA64.P3.Stage3TcbReadRegsA
import Fl4ProofsA64.P3.TcbInvokeReadCallFineA
import Fl4ProofsA64.P3.Stage3TcbReadCallSpecA
import Fl4ProofsA64.P3.TcbReadJointA
import Fl4ProofsA64.P3.Stage3ReplyErrGlueA
import Fl4ProofsA64.P3.Stage3IpcFl4KeepA
import Fl4ProofsA64.P3.Stage3RecvBufA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **TCB ReadRegisters (Call, no suspension) at a syscall entry** (module docstring). -/
theorem JSyscallA.readRegsCallA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t flags count : U64} {blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBReadRegisters) (hlen : ¬ len < 2#u64)
    (hf : tcb.arg st s ⟨len, buf, true, slot, extra⟩ 0#u64 = ok flags)
    (hn : tcb.arg st s ⟨len, buf, true, slot, extra⟩ 1#u64 = ok count)
    (hlo : ¬ count < 1#u64) (hhi : ¬ 36#u64 < count) (hself : t ≠ L.curW s) (hsuspend : (flags &&& 1#u64) = 0#u64)
    (hu : ∀ x, σ.kheap σ.curThread = some (.tcb x) → ∀ rp, ipcBufOfA true x = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) σ) :
    ∃ xc σ1 σ3 s3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      (.ok [], σ3) ∈ ((fl4PerformInvocation blk true don
        (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk true don false buf extra =
        ok (.Ok (), s3, a) ∧
      ∃ Ac' Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧ Sched.BodyEndA σ σ3 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  set c0 := L.curW s with hc0
  have hcZ : c0 ∈ Z.T := J.sr.curT
  have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
  have hcur1 : L.curW s1 = c0 := specPtr_inj (J1.j.1.sch.curThread.symm.trans ct)
  have hr : tcb.restart_caller st s = ok s1 := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, hst]
  obtain ⟨y, hy, -⟩ := J1.mcp t ht
  have hkc1 : σ1.kheap (specPtr c0) = some (.tcb { xc with tcbState := .restart }) := by
    simp only [hσ1, stUpdA, setObjA, ← ct, Function.update_self]
  have hfar : ∀ q, q ≠ specPtr c0 → σ1.kheap q = σ.kheap q := fun q hq => by
    simp only [hσ1, stUpdA, setObjA, ← ct, Function.update_of_ne (ct ▸ hq)]
  have hu1 : ∀ rp, ipcBufOfA true { xc with tcbState := .restart } = some rp → ∀ k, k < 128 →
      inUserFrame (bufAddr rp k) σ1 := by
    intro rp hrp k hk
    have h := hu xc hkc rp hrp k hk
    unfold inUserFrame at h ⊢
    obtain ⟨sz, hsz⟩ := h
    refine ⟨sz, ?_⟩
    have hq : (bufAddr rp k &&& ~~~(mask (pageBitsForSize sz))) ≠ specPtr c0 := by
      intro e
      rw [e, ← ct, hkc] at hsz
      cases hsz
    rw [hfar _ hq]
    exact hsz
  have hN : count.val ≤ 36 := by
    have h : ¬ 36 < count.val := hhi
    omega
  -- the current thread's scheduling facts at the state after the Restart (as in the Send arm)
  have hscx1 : L.mem s (scA c0) ≠ 0#u64 := RS.cur.2.1
  set w := L.mem s (scA c0) with hw
  have hwC : w ∈ Z.C := J.j.1.rest.scMem c0 hcZ hscx1
  have farA : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 →
      L.mem s1 (wa c0 K) = L.mem s (wa c0 K) := by
    have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
    intro K k1 k2 k3
    exact mem_wr_ne' sA (field_aligned hca k1 k2)
      (by rw [stA_eq]; exact field_ne (K2 := K) hca hca (by simp) k1 (fun _ => by simpa using Ne.symm k3))
  have hscU : L.mem s1 (scA c0) = w := farA 3464#u64 (by simp) (by simp) (by simp)
  have hiqU : L.mem s1 (inqA c0) = L.mem s (inqA c0) := farA 3592#u64 (by simp) (by simp) (by simp)
  have hscx : xc.tcbSchedContext = some (scRenA m w) := by
    obtain ⟨z, hz, -, hsx⟩ := J.j.1.sch.tcb c0 hcZ
    rw [← ct, hkc] at hz; cases hz
    rw [hsx]; unfold optScA; rw [← hw, if_neg hscx1]
  have hpos : ∃ z k, σ1.kheap (scRenA m w) = some (.schedContext z k) ∧ 0 < z.scRefillMax := by
    have hbx := J.sys.ent.bxi
    obtain ⟨-, -, -, -, hS⟩ := hbx
    have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
    have hrm : L.rmax s w ≠ 0#u64 := (hS.act w hwH).1 RS.cur.2.2
    obtain ⟨z, k, ez, ezr⟩ := J.j.1.rest.refillMax w hwC
    have e3 : L.rmax s w = L.mem s (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
    rw [e3] at hrm
    have hp0 : 0 < z.scRefillMax := by
      rw [ezr]; exact Nat.pos_of_ne_zero (fun e => hrm (UScalar.eq_of_val_eq (by simpa using e)))
    refine ⟨z, k, ?_, hp0⟩
    simp only [hσ1, stUpdA, setObjA]
    rw [Function.update_of_ne (fun e => by rw [e, hkc] at ez; cases ez)]; exact ez
  have hrq : specPtr c0 ∉ σ1.releaseQueue := by
    show specPtr c0 ∉ σ.releaseQueue
    rw [J.j.1.rest.rel]; intro hm
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 hm
    have e' : q = c0 := specPtr_inj eq
    subst e'
    have haf := J.sq.inR _ J.sq.cur _ hq
    exact ((J.sq.released _ (by rw [J.tcbs]; exact hcZ)).2 (by rw [haf]; exact hq)) RS.cur.1
  have hneSC : scRenA m w ≠ specPtr c0 := by
    obtain ⟨z, k, ez, -⟩ := hpos
    intro e; rw [e, hkc1] at ez; cases ez
  have hcsc1 : σ1.curSc ≠ specPtr c0 := by
    intro e
    obtain ⟨y0, j, h0⟩ := J.curInv.sc
    rw [show σ1.curSc = σ.curSc from rfl, ← ct] at e
    rw [e, hkc] at h0; cases h0
  have hdecEq : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk true don false buf extra =
      tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ⟨len, buf, true, slot, extra⟩ := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
  have hcall : (⟨len, buf, true, slot, extra⟩ : tcb.Ctx).call = true := rfl
  have hWP : tcb.decode st ar s a fl4_abi.label.TCBReadRegisters t ⟨len, buf, true, slot, extra⟩ ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σ3 Q2 R2, (.ok [], σ3) ∈ ((fl4PerformInvocation blk true don
        (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1 ∧
        Sched.BodyEndA σ σ3 m ∧
        ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 →
          SysL st H Z.Cs OS ia ie r.2.1 → SymL st H Z.Cs r.2.1 →
          Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.2.1 →
          J7A st (J7R2A st ar hPl.ipa) Z H OS r.2.1 σ3 m →
          JStage3A st AR { Z with Q := Q2, R := R2 } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar hPl.ipa)) r.2.1 a σ3 m ⦄ := by
    rw [tcbReadRegisters_acceptedA hstall hlen hf hn hlo hhi hself hr, hcall, hsuspend]
    refine WP.spec_bind (Pₘ := fun r : S × A => r.2 = a ∧ ∃ σ3 Q2 R2, (.ok [], σ3) ∈ ((fl4PerformInvocation blk true don
        (.invokeTCB (.readRegisters (specPtr t) false count.bv ArchDefaultExtraRegisters))).run σ1).1 ∧
        Sched.BodyEndA σ σ3 m ∧
        ∀ Ac', BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.1 →
          SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
          Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.1 →
          J7A st (J7R2A st ar hPl.ipa) Z H OS r.1 σ3 m →
          JStage3A st AR { Z with Q := Q2, R := R2 } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar hPl.ipa)) r.1 a σ3 m) ?_ ?_
    swap
    · rintro ⟨sFinal, aFinal⟩ ⟨h1, h2⟩
      exact (WP.spec_ok _).2 ⟨rfl, h1, h2⟩
    rw [tcbReadRegisters_callProgramA]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
    rw [hcur1]
    have hne : t ≠ c0 := hself
    have hs1c : L.curW s1 = c0 := hcur1
    refine tcbReadRegisters_callReplyFA (schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) J1.ipcPlace)
      J1.iplaced.e s1 σ1 J1.ep ⟨Z.Q, Z.R, J1.sr⟩ J1.j.1.st J1.bufCover J1.bufNative ht hcZ hne
      ((J1.sr.thT c0).2 hcZ) hy hkc1 hu1 hN _ ?_
    rintro sTag ⟨σT, hReply, hET, ⟨Q2, R2, hST⟩, hWT, ⟨xT, hkT, hxT⟩, hOth⟩
    have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
    have hxTst : xT.tcbState = .restart := congrArg Tcb.tcbState hxT
    have hxTsc : xT.tcbSchedContext = some (scRenA m w) := (congrArg Tcb.tcbSchedContext hxT).trans hscx
    -- the words the reply keeps
    have keepT : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 552 ≤ K.val) →
        L.mem sTag (wa u K) = L.mem s1 (wa u K) := by
      intro u hu K k1 k8 kr
      have hua := J1.sr.core.tcbs u hu
      refine hWT.mem_eq (field_aligned hua k1 k8) ?_
      have hv := field_val hua k1
      rintro (⟨r, hr⟩ | hb)
      · have hrv := regA_val hca (regIdxA_lt r)
        have hlt := regIdxA_lt r
        have ev : (wa u K).val = (Endp.regA c0 (regIdxA r)).val := hr
        rw [hv, hrv] at ev
        by_cases e : u = c0
        · subst e; omega
        · have hf := hua.fits
          have hf' := hca.fits
          have h1' := hua.align
          have h2' := hca.align
          have hne : u.val ≠ c0.val := fun h => e (UScalar.eq_of_val_eq h)
          omega
      · have := J1.iplaced.e.bt _ hb u hu
        omega
    have hscT : L.mem sTag (scA c0) = w := (keepT c0 hcZ 3464#u64 (by simp) (by simp) (Or.inr (by simp))).trans hscU
    have hiqT : L.mem sTag (inqA c0) = L.mem s (inqA c0) :=
      (keepT c0 hcZ 3592#u64 (by simp) (by simp) (Or.inr (by simp))).trans hiqU
    have hwH : w ∈ H.scs := by rw [J.scs]; exact hwC
    obtain ⟨-, -, -, -, hS1⟩ := J1.sys.ent.bxi
    have hcH : c0 ∈ H.tcbs := by rw [J.tcbs]; exact hcZ
    have hmΩ : maxA w ∈ H.omega := hS1.sub _ (hS1.all _ hwH).2.1
    have hma : Aligned (maxA w) := (J1.sq.omega _ hmΩ).1
    have hrmT : L.rmax sTag w ≠ 0#u64 := by
      obtain ⟨z, k, ez, ezr⟩ := hST.rest.refillMax w hwC
      obtain ⟨z0, k0, ez0, hp0⟩ := hpos
      rw [hOth _ hneSC, ez0] at ez
      cases ez
      have e3' : L.rmax sTag w = L.mem sTag (wa w 72#u64) := by unfold LawfulStore.rmax; rw [maxA_eqA]
      rw [e3']
      intro h
      rw [h] at ezr
      simp at ezr
      omega
    have hmxT : stA c0 ≠ maxA w := fun h =>
      out_ne_field (J1.sq.omega _ hmΩ) hcH hca (K := 3328#u64) (by simp)
        (by rw [← stA_eq]; exact congrArg UScalar.val h)
    have eRun : sched.set_thread_state st sTag c0 sched.TS_RUNNING = ok (L.wr sTag (stA c0) sched.TS_RUNNING) :=
      set_thread_state_run_wrA hca (by rw [hscT]; exact hscx1) (by rw [hscT]; exact hrmT)
        (by rw [hiqT]; exact RS.cur.1) (by rw [hscT]; exact hma) (by rw [hscT]; exact hmxT)
    -- the spec: the reply and the caller's Running
    have hKT : SIKA σ1.idleThread (fun p => p = specPtr c0) (fun _ => False) false σ1 σT :=
      (replyFromKernel_sikA (i := σ1.idleThread) (M := fun p => p = specPtr c0) (N := fun _ => False) (don := false)
        (specPtr c0) _) σ1 ((), σT) (by rw [hReply]; rfl)
    have hrqT : specPtr c0 ∉ σT.releaseQueue := fun h => hrq (hKT.rls _ h)
    have hsch : schedulable (specPtr c0) (setObjA σT (specPtr c0) (.tcb { xT with tcbState := .running })) = true := by
      obtain ⟨ysc, nsc, hysc, hpos'⟩ := hpos
      refine schedulable_ofA (x := { xT with tcbState := .running }) (n := nsc) (by simp [setObjA]) rfl hxTsc
        (y := ysc) ?_ hpos' hrqT
      simpa [setObjA, Function.update_of_ne hneSC, hOth _ hneSC] using hysc
    have hscneT : σT.curSc ≠ specPtr c0 := by
      have e : σT.curSc = σ1.curSc := by rw [hKT.frame]
      rw [e]; exact hcsc1
    obtain ⟨σ3, hset, e3, KT, Uq⟩ := finishCall_specA hkc1 hReply hkT hsch hscneT
    rw [eRun]
    simp only [bind_ok]
    rw [WP.spec_ok]
    set s3 := L.wr sTag (stA c0) sched.TS_RUNNING with hs3
    have same3 : ∀ p, p ≠ specPtr c0 → σ3.kheap p = σ1.kheap p := fun p e => by
      rw [e3]; simp [stUpdA, setObjA, Function.update_of_ne e, hOth p e]
    have at3 : σ3.kheap (specPtr c0) = some (.tcb { xT with tcbState := .running }) := by
      rw [e3]; simp [stUpdA, setObjA]
    have hstv : (stA c0).val = c0.val + 3328 := by
      rw [stA_eq, field_val hca (by decide)]; simp
    -- the write sets
    have ewR : ∀ b, RcvRegA c0 b → EWrite Z.T E Rp Bf b := fun b ⟨r, hr⟩ => by
      have hrv := regA_val hca (regIdxA_lt r)
      have hlt := regIdxA_lt r
      rw [hrv] at hr
      exact Or.inr (Or.inr (Or.inl ⟨c0, hcZ, Or.inl ⟨by omega, by unfold TWOffN; omega⟩⟩))
    have ewS : EWrite Z.T E Rp Bf (stA c0) :=
      Or.inr (Or.inr (Or.inl ⟨c0, hcZ, Or.inl ⟨by omega, by unfold TWOffN; omega⟩⟩))
    have w3 := hWT.trans (writesIn_wr (s := sTag) (v := sched.TS_RUNNING) sA)
    have w3I0 : WritesIn st s1 s3 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b) :=
      w3.mono fun b h => by
        rcases h with (h | h) | h
        · exact Or.inl (ewR b h)
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · rw [h]; exact Or.inl ewS
    have w3I : WritesIn st s1 s3 (fun b => IpcFpA st Z E Rp Bf m σ1 s1 b ∨ RepWA Rp b) :=
      w3I0.mono fun _ h => Or.inl h
    have wN3 : WritesIn st s1 s3 (fun b => SchedStepNWA (st := st) N E Rp Z m σ1 s1 b ∨ BufW Bf b) :=
      w3.mono fun b h => by
        rcases h with (h | h) | h
        · exact ewrite_stepNA_buf J1.sr.core.tcbs (ewR b h)
        · exact Or.inr h
        · rw [h]; exact Or.inl (stA_stepNA J1.sr.core.tcbs hcZ)
    have keep3 : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 552 ≤ K.val) →
        K.val ≠ 3328 → L.mem s3 (wa u K) = L.mem s1 (wa u K) := by
      intro u hu K k1 k8 kr k3
      have hua := J1.sr.core.tcbs u hu
      refine (mem_wr_ne' sA (field_aligned hua k1 k8) ?_).trans (keepT u hu K k1 k8 kr)
      intro e
      have ev := congrArg UScalar.val e
      rw [hstv, field_val hua k1] at ev
      by_cases eu : u = c0
      · subst eu; omega
      · have hf := hua.fits
        have hf' := hca.fits
        have h1' := hua.align
        have h2' := hca.align
        have hne : u.val ≠ c0.val := fun h => eu (UScalar.eq_of_val_eq h)
        omega
    refine ⟨rfl, σ3, Q2, R2, ?_, ?_, ?_⟩
    · -- the spec's perform
      have hFinish : fl4FinishTcbReply true (((frame_registers ++ gp_registers).take count.bv.toNat).map
          y.tcbArch.tcbContext.userRegs) σ1 = ({((), σ3)}, False) := by
        unfold fl4FinishTcbReply
        rw [nd_bind_oneSc (show (Fl4Spec.NonDet.gets fun s : State Unit => s.curThread) σ1 =
          ({(σ1.curThread, σ1)}, False) from rfl)]
        rw [show σ1.curThread = specPtr c0 from ct]
        rw [nd_bind_oneSc (show (Fl4Spec.NonDet.when true (replyFromKernel (Z := Unit) (specPtr c0)
          (0, ((frame_registers ++ gp_registers).take count.bv.toNat).map y.tcbArch.tcbContext.userRegs))) σ1 =
          ({((), σT)}, False) from hReply)]
        exact hset
      unfold fl4PerformInvocation
      rw [run_bind_okD (readRegsSpec_noSuspendA hy count.bv), run_bind_okD (run_liftE_stD hFinish)]
      rfl
    · -- the body-end facts
      have hact : σ3.schedulerAction = .resumeCurThread ∨ σ3.schedulerAction = .chooseNewThread := by
        rcases KT.act with h | h | ⟨y', hy', -⟩
        · left; rw [h]; exact J.act
        · right; exact h
        · exact hy'.elim
      have hsw : SwA σ3 := fun u h => by rcases hact with e | e <;> rw [e] at h <;> cases h
      have hcurS : σ3.curThread = σ.curThread := Uq.2.ct
      refine Sched.BodyEndA.ofRestartSw J hkc hsw Uq.2.time Uq.2.lmt hcurS Uq.2.csc Uq.2.used ?_ ?_ ?_
      · rw [ct]; exact fun h => hrq (KT.rls _ h)
      · intro y' k h
        have e : σ3.kheap σ.curSc = σ1.kheap σ.curSc := same3 _ hcsc1
        exact ⟨y', by rw [← e]; exact h, rfl, rfl, rfl⟩
      · intro _ x' hx'
        rw [ct, at3] at hx'
        cases hx'
        exact Or.inl rfl
    · intro Ac' bx sysl symL userOK j7
      have T2 : StEqA Z.T (L.mem sTag) σT := fun u hu y' hy' => (hET.at_tcb hu hy').st
      have hrunT : runnable xT.tcbState = true := by rw [hxTst]; rfl
      have hvn : sched.TS_RUNNING.val = tsCodeA .running := by rw [ts_vals.1]; rfl
      have srh := sc_set_runnable_stateA (Z := { Z with Q := Q2, R := R2 }) hST T2 hcZ hkT hrunT (ts := .running)
        rfl hvn
      rw [eRun, WP.spec_ok] at srh
      obtain ⟨τ, hτ, sr3, -, -, -⟩ := srh
      have eτ : τ = σ3 := by
        rw [hset] at hτ
        exact ((Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hτ))).2).symm
      rw [eτ] at sr3
      have notQ : ∀ e ∈ E, ∀ z, σT.kheap (specPtr e) = some (.endpoint z) → specPtr c0 ∉ z.epQueue := by
        intro e he z hz hq
        obtain ⟨z', hz', rel⟩ := hET.ep e he
        rw [hz] at hz'
        obtain rfl := KernelObject.endpoint.inj (Option.some.inj hz')
        obtain ⟨qs, _, hqs, members⟩ := rel.queue
        rw [hqs, List.mem_map] at hq
        obtain ⟨u, hu, hEq⟩ := hq
        have eu : u = c0 := specPtr_inj hEq
        subst eu
        have state := (members c0 hu).2
        rw [(hET.at_tcb hcZ hkT).st] at state
        simp [hxTst] at state
        exact absurd state (by decide)
      have code : sched.TS_RUNNING.val = Notif.tsCode .running := by rw [ts_vals.1]; rfl
      have eσ : Notif.updK σT (specPtr c0) (.tcb { xT with tcbState := .running }) = σ3 := by rw [e3]; rfl
      have ep3 : EpStateRel Z.T E Rp Bf (L.mem s3) σ3 := by
        have h := (Endp.write_state_rel J1.iplaced.e sTag σT hET hcZ hkT notQ .running (by decide) _ code).1
        rw [eσ] at h; exact h
      have hMs : ∀ u ∈ Z.T, specPtr u = specPtr c0 → ∀ x, σ1.kheap (specPtr u) = some (.tcb x) →
          ∀ p, x.tcbState ≠ .blockedOnNotification p := by
        intro u hu hm x hx p h
        rw [hm, hkc1] at hx; cases hx; cases h
      have hMs' : ∀ u ∈ Z.T, specPtr u = specPtr c0 → ∀ x, σ3.kheap (specPtr u) = some (.tcb x) →
          ∀ p, x.tcbState ≠ .blockedOnNotification p := by
        intro u hu hm x hx p h
        rw [hm, at3] at hx; cases hx; cases h
      have wk : NtfnWaitKeepA Z.T N (L.mem s1) (L.mem s3) := by
        intro u hu _
        simp only [Notif.tBlockA_eq, Notif.prevEp_eq, Notif.nextEp_eq]
        exact ⟨keep3 u hu _ (by simp) (by simp) (Or.inr (by simp)) (by simp),
          keep3 u hu _ (by simp) (by simp) (Or.inr (by simp)) (by simp),
          keep3 u hu _ (by simp) (by simp) (Or.inr (by simp)) (by simp)⟩
      have ntfn3 := J1.ntfn_ipcA w3I KT ep3 wk hMs hMs'
      have rp3 := J1.reply_ipcA w3I0 KT
      have tw : ∀ u ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 →
          O.val % 8 = 0 → L.mem s3 (wa u O) = L.mem s1 (wa u O) :=
        fun u hu O hO h8 => keep3 u hu O (by omega) h8 (by omega) (by omega)
      have notM : ∀ c < n, ¬ (m.idleThreadOf c = specPtr c0) := by
        intro c hc e
        obtain ⟨y1, hy1, hs1⟩ := J1.sidle.f3 c hc
        rw [e, hkc1] at hy1; cases hy1; cases hs1
      have hMI : ¬ (σ1.idleThread = specPtr c0) := by
        intro e
        obtain ⟨y1, hy1, hs1⟩ := J1.sinv.idleTcb
        rw [e, hkc1] at hy1; cases hy1; cases hs1
      have hMq : ∀ y, y = specPtr c0 → ∀ d p, y ∉ σ1.readyQueues d p := by
        intro y hy d p hm
        subst hy
        exact (J1.sinv.ctQ J.act d p) (by rw [show σ1.curThread = specPtr c0 from ct]; exact hm)
      have hMf : ∀ p, p = specPtr c0 → ∀ x y', σ1.kheap p = some (.tcb x) → σ3.kheap p = some (.tcb y') →
          y'.tcbFault ≠ none → FaultStA y'.tcbState := by
        intro p hp x y' hx hy' hf
        subst hp
        rw [hkc1] at hx; cases hx
        rw [at3] at hy'; cases hy'
        exfalso; apply hf
        have h0 : ({ xc with tcbState := .restart } : Tcb).tcbFault = none :=
          FaultStOkA.none J1.sinv.faultSt hkc1 (by rintro (⟨_, _, h⟩ | ⟨_, h⟩ | h) <;> cases h)
        exact (congrArg Tcb.tcbFault hxT).trans h0
      have sinv3 : SInvXA σ3 m n :=
        KT.sinv J1.sinv notM hMI hMq (fun y hy => hy.elim) (fun y hy => hy.elim) J.noSwitch
          (fun y hy => by rw [hy]; exact hrq) (J1.sidle.rdyA J1.sinv) hMf
      have sidle3 : SIdleA σ3 m n := KT.sidle J1.sidle notM (J1.sidle.rdyA J1.sinv)
      have hMv : ∀ u ∈ Z.T, specPtr u = specPtr c0 → L.mem s1 (stA u) ≠ sched.TS_RUNNING_VM := by
        intro u hu hm h
        rw [specPtr_inj hm, hs1, L.mem_wr_same sA] at h
        revert h; unfold sched.TS_RESTART sched.TS_RUNNING_VM; decide
      have rv3 := J1.runVcpu_ipcA w3I KT ep3 hMv
      have bq3 := J1.blkQ_ipcA KT ep3 wk (fun u hu hm x hx => by
        rw [show specPtr u = specPtr c0 from hm, at3] at hx; cases hx
        exact ⟨rfl, fun _ h => by cases h⟩)
      have sc' : ∀ p, ScActiveAtA σ1 p → ScActiveAtA σ3 p := fun p ⟨y1, k1, e1, act⟩ => by
        have hne : p ≠ specPtr c0 := fun h => by rw [h, hkc1] at e1; cases e1
        exact ⟨y1, k1, by rw [same3 p hne]; exact e1, act⟩
      have tcbAct : ∀ u, (∃ y c, σ1.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ1 c) →
          ∃ y c, σ3.kheap u = some (.tcb y) ∧ y.tcbSchedContext = some c ∧ ScActiveAtA σ3 c := by
        intro u ⟨y1, c, e1, es, act⟩
        by_cases hu : u = specPtr c0
        · subst hu
          rw [hkc1] at e1; cases e1
          exact ⟨{ xT with tcbState := .running }, c, at3, (congrArg Tcb.tcbSchedContext hxT).trans es, sc' _ act⟩
        · exact ⟨y1, c, by rw [same3 u hu]; exact e1, es, sc' _ act⟩
      have hrl' : ∀ u ∈ σ3.releaseQueue, u ∈ σ1.releaseQueue := KT.rls
      have sv3 : SchedValidA σ3 := by
        refine ⟨fun d p u hm => ?_, fun e1 e2 => ?_, fun u y' c e1 e2 e3' => ?_, fun u hu => ?_⟩
        · have hm1 : u ∈ σ1.readyQueues d p := by
            rcases KT.rq d p u hm with h | h | h
            · exact h
            · exact h.elim
            · exact absurd h (J.noSwitch u)
          obtain ⟨act, nr⟩ := J1.schedValid.rq d p u hm1
          exact ⟨tcbAct u act, fun h => nr (hrl' u h)⟩
        · have e1' := Uq.2.act e1
          have e2' : σ1.curThread ≠ σ1.idleThread := by
            rw [← Uq.2.ct, ← Uq.2.idle]; exact e2
          obtain ⟨act, nr⟩ := J1.schedValid.act e1' e2'
          refine ⟨by rw [Uq.2.ct]; exact tcbAct _ act, fun h => nr ?_⟩
          rw [← Uq.2.ct]; exact hrl' _ h
        · by_cases h : u = specPtr c0
          · rw [h, at3] at e1; cases e1; simp [BlockedTsA] at e2
          · rw [same3 u h] at e1
            exact sc' _ (J1.schedValid.blk u y' c e1 e2 e3')
        · exact tcbAct u (J1.schedValid.rls u (hrl' u hu))
      exact J1.of_replyStepA (Q := Q2) (Rl := R2) (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s3) (σ' := σ3)
        wN3 Uq.1.1.1 Uq.1.1.2.1 Uq.1.2 (J1.specZero_of_recvBufA hcZ hkc1 Uq.1.1.2.2) (fun _ _ => rfl)
        bx sysl symL userOK j7 sr3 ep3 ntfn3 rp3 KT.ipcKeep tw sinv3 sidle3 rv3 bq3 sv3
  obtain ⟨⟨res, s3, a3⟩, hdec', hP⟩ := exists_of_specA hWP
  obtain ⟨h1', h2', σ3, Q2, R2, hperf, hB, hJ⟩ := hP
  simp only at h1' h2' hJ
  have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk true don false buf extra =
      ok (.Ok (), s3, a) := by rw [hdecEq, hdec', h1', h2']
  obtain ⟨-, Ac', sysl, symL, bx, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σ3 m
  exact ⟨xc, σ1, σ3, s3, hkc, rfl, hsp, hperf, hd, Ac', Q2, R2, hJ Ac' bx sysl symL userOK j7, hB⟩

end

end

end Fl4ProofsA64.P3
