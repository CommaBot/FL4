/-
P3 (aarch64, A64-P3 Lift 1c, T3 dispatch): **the SchedContext group's `InvSpecA`** (`ScScopeA.invSpecA`).

For each arm of `ScScopeA`: the spec decode of the actual cap (the looked-up slot's), label and extra cap (the head of
the front end's `lookup_extra_caps`, `scExtraHeadA`) has the invocation the arm's `Out` performs, and the perform and
the spec's epilogue (`epiSpecA`) reach the arm's final state. The spec data are the FL4 data the arm's constructor
pins (the SC of the invoked cap, the notification of the extra cap, the SC's bound thread).

Named premises: those of the arms (`ScScopeA.sound`). New module.
-/
import Fl4ProofsA64.P3.Stage3DispScA
import Fl4ProofsA64.P3.Stage3InvSpecFrontA
import Fl4ProofsA64.P3.Stage3InvSpecIpcA
import Fl4ProofsA64.P3.IpcInvokeDispatchA
import Fl4ProofsA64.P3.ScDecodeOpA
import Fl4ProofsA64.P3.ScConsumeOpA
import Fl4ProofsA64.P3.ScYieldTopA
import Fl4ProofsA64.P3.ScBindTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- An SC invocation's perform. -/
theorem perfSc_memA {blk call don : Bool} {i : SchedContextInvocation} {σ1 σ2 : State Unit} {d : List Data}
    (h : invokeSchedContext (Z := Unit) i σ1 = ({(d, σ2)}, False)) :
    (.ok d, σ2) ∈ ((fl4PerformInvocation (Z := Unit) blk call don (.invokeSchedContext i)).run σ1).1 := by
  have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeSchedContext i) =
      Fl4Spec.NonDetE.liftE (invokeSchedContext (Z := Unit) i) := by
    cases blk <;> cases call <;> cases don <;> rfl
  rw [run]
  refine liftE_memA ?_
  rw [h]
  exact Set.mem_singleton _

/-- The spec decode of UnbindObject of the SC's bound thread, not the current one. -/
theorem decodeUnbindObject_tcb_eqA {σ : State Unit} {sc u : ObjRef} {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap sc = some (.schedContext xs ns)) (h : xs.scTcb = some u) (hne : u ≠ σ.curThread)
    (rest : List Cap) :
    (decodeSchedContextUnbindObject (Z := Unit) sc (.threadCap u :: rest)).run σ =
      ({(.ok (.invokeSchedContextUnbindObject sc (.threadCap u)), σ)}, False) := by
  unfold decodeSchedContextUnbindObject
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA,
    List.head?_cons]
  have ht : the (some (Cap.threadCap u)) = Cap.threadCap u := the_someA _
  simp only [ht]
  rw [run_bind_okA (run_liftEA (getScTcb_eqSc hk))]
  have hget : NonDet.gets (fun s : State Unit => s.curThread) σ = ({(σ.curThread, σ)}, False) := rfl
  simp only [h, ne_eq, not_true_eq_false, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
  rw [run_bind_okA (run_liftEA hget)]
  simp [NonDetE.whenE, hne, NonDetE.returnOk]

/-- `InvSpecA` of an SC invocation that returns no words. -/
theorem InvSpecA.ofScNil {blk call don : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ σ1 σ' : State Unit}
    {i : SchedContextInvocation}
    (hdec : (.ok (Fl4Invocation.invokeSchedContext i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl c excaps buffer).run σ).1)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hinv : invokeSchedContext (Z := Unit) i σ1 = ({([], σ')}, False)) :
    InvSpecA call blk don true label args cptr sl c excaps buffer σ σ' := by
  refine ⟨_, σ1, hdec, hset, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨perfSc_memA hinv, fun _ _ _ => rfl⟩⟩

/-- `InvSpecA` of an SC invocation whose words the spec's epilogue replies. -/
theorem InvSpecA.ofScReply {blk call don : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ σ1 σ2 σ' : State Unit}
    {i : SchedContextInvocation} {d : List Data}
    (hdec : (.ok (Fl4Invocation.invokeSchedContext i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl c excaps buffer).run σ).1)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hinv : invokeSchedContext (Z := Unit) i σ1 = ({(d, σ2)}, False))
    (hst : getThreadState (Z := Unit) σ.curThread σ2 = ({(.restart, σ2)}, False))
    (hrun : ((), σ') ∈ ((do
      Fl4Spec.NonDet.when call (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, d))
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1) :
    InvSpecA call blk don true label args cptr sl c excaps buffer σ σ' := by
  refine ⟨_, σ1, hdec, hset, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  refine ⟨d, Or.inr ⟨σ2, perfSc_memA hinv, ?_⟩⟩
  unfold epiSpecA
  rw [nd_bind_oneA hst]
  exact hrun

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The first extra cap against FL4's `extra_cap`**. -/
theorem scExtraHeadA {th : TypedHeapA} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {excaps : List (Cap × CslotPtr)} {c0 : capability.Cap} (hx : ExtraOKA th (L.mem s) extra excaps)
    (he : schedcontext.extra_cap st s extra 0#usize = ok (some c0)) :
    ∃ y rest, excaps = y :: rest ∧ CapRelA c0 y.1 := by
  have h03 : ¬ (0#usize ≥ 3#usize) := by decide
  unfold schedcontext.extra_cap at he
  simp only [h03, ↓reduceIte, exAtA_idx0, bind_ok, obj.Slot.is_null] at he
  by_cases h0 : exAtA extra 0 = 0#u64
  · exfalso
    simp only [h0, decide_true, ↓reduceIte] at he
    cases ok_inj_ff he
  have hrd : obj.Slot.cap st (exAtA extra 0) s = ok (capAtA (L.mem s) (exAtA extra 0)) := by
    rw [capA_eq, ← capAtA_eq]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, hrd, bind_ok] at he
  have ec : capAtA (L.mem s) (exAtA extra 0) = c0 := Option.some.inj (ok_inj_ff he)
  cases excaps with
  | nil => exact absurd (hx.2.2 0 (by simp) (by omega)) h0
  | cons y rest =>
    obtain ⟨ps, -, -, -, hrel⟩ := hx.2.1 0 (by simp)
    refine ⟨y, rest, rfl, ?_⟩
    simpa only [List.getElem_cons_zero, ec] using hrel

/-- The spec's ConfigureFlags decode reads the label only through `genInvocationType`, and the extra caps only
through their head. -/
theorem decodeSchedCtl_congrA {l1 l2 : Data} {args : List Data} {a : Cap} {r1 r2 : List Cap}
    (h : genInvocationType l1 = genInvocationType l2) :
    decodeFl4SchedControlInvocation (Z := Unit) l1 args (a :: r1) =
      decodeFl4SchedControlInvocation (Z := Unit) l2 args (a :: r2) := by
  unfold decodeFl4SchedControlInvocation
  first
    | (simp only [NonDetE.whenE, NonDetE.unlessE, h, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]; done)
    | (simp [NonDetE.whenE, NonDetE.unlessE, h]; done)
    | (rw [h]; simp [NonDetE.whenE]; done)

/-- **SchedControl ConfigureFlags** (`ScScopeA.configure`): the arm's spec decode (of its words and its extra cap) is
the front end's. -/
theorem scCfg_invSpecA {Z : XSetsA} {s : S} {σ σ1 σ' : State Unit} {slot lbl len buf cpu x0 p sb : U64}
    {call blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {info : msginfo.MessageInfo}
    {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excF : List (Cap × CslotPtr)} {buffer : Option ObjRef}
    {argsF : List Data} {cptr : CapRef}
    (hcap : capA st s slot = .SchedControl cpu) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excF) (B : ArgsLabA st s info buf mi argsF) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.SchedControlConfigureFlags)
    {slbl : Data} (hslbl : genInvocationType slbl = .schedControlConfigureFlags)
    {args : List U64} (hlen : len.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0) (hx0n : x0 ≠ 0#u64)
    (hc0 : capA st s x0 = .SchedContext p sb)
    {excaps : List Cap} (hex : ExtraRelA Z.th (L.mem s) x0 excaps) {iv : SchedControlInvocation}
    (hdec : (decodeFl4SchedControlInvocation (Z := Unit) slbl (args.map UScalar.bv) excaps).run σ =
      ({(.ok iv, σ)}, False))
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hinv : invokeFl4SchedControlConfigureFlags (Z := Unit) iv σ1 = ({((), σ')}, False)) :
    InvSpecA call blk don true mi.miLabel argsF cptr sl c excF buffer σ σ' := by
  have ec : c = .schedControlCap := by
    have h2 := hc.2
    rw [hcap] at h2
    exact h2.symm
  -- the words: the front end's are the arm's
  have eargs : argsF = args.map UScalar.bv := by
    obtain ⟨-, argsU, hae, hl, hargsU⟩ := B
    rw [hae]
    congr 1
    have hlU : argsU.length = len.val := by rw [hlnI]; exact hl.symm
    refine List.ext_getElem (by omega) fun i h1 h2 => ?_
    have hlt : i < 2 ^ 64 := by
      have := len.bv.isLt
      have : len.val = len.bv.toNat := rfl
      omega
    have hj : (⟨BitVec.ofNat 64 i⟩ : U64).val = i := by
      show (BitVec.ofNat 64 i).toNat = i
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    have e1 := hargsU ⟨BitVec.ofNat 64 i⟩ argsU[i] (by rw [hj]; exact List.getElem?_eq_getElem h1)
    have e2 := hargs ⟨BitVec.ofNat 64 i⟩ args[i] (by rw [hj]; exact List.getElem?_eq_getElem h2)
    exact ok_inj_ff (e1.symm.trans e2)
  -- the extra caps: the same head
  have hx0' : exAtA extra 0 = x0 := ok_inj_ff ((exAtA_idx0 extra).symm.trans hx0)
  obtain ⟨y, restF, eF, hyrel⟩ : ∃ y restF, excF = y :: restF ∧ CapRelA (capAtA (L.mem s) x0) y.1 := by
    cases excF with
    | nil => exact absurd (hx.2.2 0 (by simp) (by omega)) (by rw [hx0']; exact hx0n)
    | cons y rest =>
      obtain ⟨ps, -, -, -, hrel⟩ := hx.2.1 0 (by simp)
      refine ⟨y, rest, rfl, ?_⟩
      rw [← hx0']
      simpa only [List.getElem_cons_zero] using hrel
  obtain ⟨a0, rest0, ha0, eE⟩ : ∃ a0 rest0, CapRelA (capAtA (L.mem s) x0) a0 ∧ excaps = a0 :: rest0 := by
    rcases hex with ⟨h0, -⟩ | ⟨-, -, a0, rest0, h, e⟩
    · exact absurd h0 hx0n
    · exact ⟨a0, rest0, h, e⟩
  have hcx : capAtA (L.mem s) x0 = .SchedContext p sb := hc0
  have ey : y.1 = a0 := by
    have h1 := hyrel.2
    have h2 := ha0.2
    rw [hcx] at h1 h2
    exact (show absCapA (.SchedContext p sb) = y.1 from h1).symm.trans h2
  have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedControlConfigureFlags := by
    rw [hlab]; refine genLabel_specA ?_
    rw [hlbl, fl4_abi.label.SchedControlConfigureFlags]; rfl
  have hd2 : (decodeFl4SchedControlInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) argsF
      (excF.map Prod.fst)).run σ = ({(.ok iv, σ)}, False) := by
    rw [eF, eargs, List.map_cons, ey, decodeSchedCtl_congrA (r2 := rest0) (hg.trans hslbl.symm), ← eE]
    exact hdec
  refine ⟨.invokeSchedControl iv, σ1, ?_, hsp, ?_, fun h => by cases h⟩
  · rw [ec]
    show (.ok (Fl4Invocation.invokeSchedControl iv), σ) ∈ ((Fl4Spec.NonDetE.liftME Fl4Invocation.invokeSchedControl
      (decodeFl4SchedControlInvocation (Z := Unit) (specLabelWord (fl4LabelOf mi.miLabel)) argsF
        (excF.map Prod.fst))).run σ).1
    rw [run_liftME_okA hd2]
    exact Set.mem_singleton _
  · unfold PerfSpecA
    rw [if_pos rfl]
    refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
    have run : fl4PerformInvocation (Z := Unit) blk call don (.invokeSchedControl iv) =
        (do Fl4Spec.NonDetE.liftE (invokeFl4SchedControlConfigureFlags (Z := Unit) iv)
            Fl4Spec.NonDetE.returnOk ([] : List Data) : PMonad Unit (List Data)) := by
      cases blk <;> cases call <;> cases don <;> rfl
    rw [run]
    exact perform_thenNilA (liftE_memA (by rw [hinv]; exact Set.mem_singleton _))

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The spec's YieldTo decode** of an SC whose bound thread is another one, at a priority within the caller's MCP,
with no yield pending (FL4's checks, at the words). -/
theorem JSyscallA.scDecodeYieldSpecA {nA : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {sc : U64} (hc : sc ∈ Z.C) (hname : scNameA m sc = specPtr sc)
    (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ L.curW s)
    (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
    (hy : L.mem s (yieldA (L.curW s)) = 0#u64)
    {label : Data} (hl : genInvocationType label = .schedContextYieldTo) (caps : List Cap) :
    (decodeSchedContextInvocation (Z := Unit) label (specPtr sc) caps).run σ =
      ({(.ok (.invokeSchedContextYieldTo (specPtr sc)), σ)}, False) := by
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have Q := J.toJStage3A.yieldQueueA
  have hcH : sc ∈ H.scs := by rw [J.scs]; exact hc
  have ht : L.mem s (scTcbA sc) ∈ Z.T := by rw [← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 sc hcH ht0
  have hct : L.curW s ∈ Z.T := J.sr.curT
  obtain ⟨y, k, hk, hyR⟩ := Q.sched.scr.sc sc hc
  rw [hname] at hk
  have htb : y.scTcb = some (specPtr (L.mem s (scTcbA sc))) := by
    rw [hyR.tcb, ← scTcbA_eqSc, optRefS_ne ht0]
  obtain ⟨xt, hxt, -, -, htP⟩ := Q.sched.rest.prio _ ht
  obtain ⟨xm, hxm, hm, -⟩ := Q.mcp _ hct
  obtain ⟨xy, hxy, hyC⟩ := Q.links.tcb _ hct
  rw [hxm] at hxy
  cases hxy
  exact decodeYieldTo_specA hl caps hk htb hxt hxm Q.sched.sch.curThread (fun e => hne (specPtr_inj e))
    (by rw [GT.gt, BitVec.lt_def, ← htP, ← hm, ← UScalar.lt_equiv]; exact hprio)
    (by rw [hyC, hy]; rfl)

set_option maxHeartbeats 4000000 in
/-- **The SchedContext group's `InvSpecA`** (module docstring). -/
theorem ScScopeA.invSpecA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {lbl len slot : U64} {blk call don fp : Bool} {buf : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Out : State Unit → Prop}
    (h : ScScopeA st AR Z OS ar s a σ m lbl len slot blk call don fp buf extra Out)
    {r : core.result.Result Unit error.Exc} {s' : S} {a' : A} {σ' : State Unit}
    (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (r, s', a')) (hOut : Out σ')
    {done : Bool} (hdone : (done = true ∧ r = .Ok ()) ∨ (done = false ∧ r = .Err error.Exc.Preempted))
    {mi : MessageInfo} (hlab : mi.miLabel = lbl.bv) {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
    {buffer : Option ObjRef} {args : List Data} (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) {info : msginfo.MessageInfo} (B : ArgsLabA st s info buf mi args)
    (hlnI : len = msgLenA info buf) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  have hdn : done = true := by
    obtain ⟨s0, a0, σ0, e0, -⟩ := ScScopeA.soundOk hA hM hPl J hfm h
    have e : r = .Ok () := (Prod.mk.inj (okinj (hd.symm.trans e0))).1
    rcases hdone with ⟨h2, -⟩ | ⟨-, h2⟩
    · exact h2
    · rw [e] at h2; cases h2
  subst hdn
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  -- the invoked SC cap: its object and name
  have front : ∀ {sc sz : U64}, slot ∈ OS → capA st s slot = .SchedContext sc sz →
      sc ∈ Z.C ∧ scNameA m sc = specPtr sc ∧ c = .schedContextCap (specPtr sc) (sz.val - minSchedContextBits) := by
    intro sc sz hslot hcap
    have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
    have hcH : sc ∈ H.scs := ⟨_, hH⟩
    have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
    refine ⟨by rw [← J.scs]; exact hcH, by unfold scNameA; rw [if_neg hci], ?_⟩
    have hc2 : CapEqA (.SchedContext sc sz) c := by rw [← hcap]; exact hc.2
    exact (show absCapA (.SchedContext sc sz) = c from hc2).symm
  -- the extra notification cap
  have ntfn : ∀ {slot p badge : U64} {send recv : Bool}, slot ∈ OS →
      (∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) →
      schedcontext.extra_cap st s extra 0#usize = ok (some (.Notification p badge send recv)) →
      p ∈ N ∧ ∃ sl0 rest, excaps = (.notificationCap (specPtr p) badge.bv (rightsOfA send recv false false), sl0) :: rest := by
    intro slot p badge send recv hslot hext he
    refine ⟨?_, ?_⟩
    · have q := schedcontext.extra_cap.slot (J.decPreA hslot hext) (WritesIn.refl s _)
      rw [he, WP.spec_ok] at q
      obtain ⟨x, hx', hx0, hxc, -⟩ := q _ rfl
      exact J.ipcHeapCov.ntfn p ((T0.capTy x (hext x hx' hx0)).2.1 p badge send recv hxc)
    · obtain ⟨⟨c1, sl1⟩, rest, e, hrel⟩ := scExtraHeadA hx he
      have e1 : absCapA (.Notification p badge send recv) = c1 := hrel.2
      exact ⟨sl1, rest, by rw [e, ← e1]; rfl⟩
  -- the extra TCB cap
  have tcbx : ∀ {slot t : U64}, slot ∈ OS → (∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) →
      schedcontext.extra_cap st s extra 0#usize = ok (some (.Thread t)) →
      t ∈ Z.T ∧ ∃ sl0 rest, excaps = (.threadCap (specPtr t), sl0) :: rest := by
    intro slot t hslot hext he
    refine ⟨?_, ?_⟩
    · have q := schedcontext.extra_cap.slot (J.decPreA hslot hext) (WritesIn.refl s _)
      rw [he, WP.spec_ok] at q
      obtain ⟨x, hx', hx0, hxc, -⟩ := q _ rfl
      exact J.tcbs ▸ (J.toJStage3A.slotCapTy (hext x hx' hx0)).1.2.2.2.2.2 t hxc
    · obtain ⟨⟨c1, sl1⟩, rest, e, hrel⟩ := scExtraHeadA hx he
      have e1 : absCapA (.Thread t) = c1 := hrel.2
      exact ⟨sl1, rest, by rw [e, ← e1]; rfl⟩
  have rdN : ∀ (p : obj.Ntfn) (v : U64), obj.Ntfn.sc st p s = ok v → L.mem s (nScSc p) = v := fun p v h =>
    ok_inj_ff ((eq_of_spec_fd (ntfn_sc_specSc (L := L) s p)).symm.trans h)
  have rdS : ∀ (sc : obj.Sc) (v : U64), obj.Sc.ntfn st sc s = ok v → L.mem s (scWA sc 40#u64) = v := fun sc v h =>
    ok_inj_ff ((eq_of_spec_fd (obj.Sc.ntfn.valA (L := L) s sc)).symm.trans h)
  cases h with
  | bindNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hn hn' =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨hpN, sl0, rest, ex⟩ := ntfn hslot hext he
    obtain ⟨xc, σ1, -, -, hsp, hinv⟩ := hOut
    obtain ⟨y, k, hk, hy⟩ := J.sr.scr.sc _ hcC
    rw [hname] at hk
    obtain ⟨xn, hkn, hrel⟩ := J.ntfn.ntfn _ hpN
    have hs1 : y.scNtfn = none := by rw [hy.ntfn, rdS _ _ hn, optRefS_zero]
    have hs2 : xn.ntfnSc = none := by
      rw [hrel.sc, show Notif.nScA _ = nScSc _ from rfl, rdN _ _ hn']; rfl
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextBind := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextBind]; rfl
    refine InvSpecA.ofScNil ?_ hsp hinv
    rw [ec, decodeSc_okA (inv := .invokeSchedContextBind _ _) ?_]
    · exact Set.mem_singleton _
    rw [ex]
    unfold decodeSchedContextInvocation
    rw [hg]
    exact decodeBind_ntfn_eqA hk hkn hs1 hs2 _ _ _
  | unbindNtfn hCs h1 hslot hcov hcap hext hSC hlbl he hn =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨hpN, sl0, rest, ex⟩ := ntfn hslot hext he
    obtain ⟨xc, σ1, -, -, hsp, hinv⟩ := hOut
    obtain ⟨y, k, hk, hy⟩ := J.sr.scr.sc _ hcC
    rw [hname] at hk
    have p0 := J.sr.place.nz _ _ (J.ipcPlace.notification _ hpN)
    have hs1 := hy.ntfn
    rw [rdS _ _ hn, optRefS_ne p0] at hs1
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextUnbindObject := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextUnbindObject]; rfl
    refine InvSpecA.ofScNil ?_ hsp hinv
    rw [ec, decodeSc_okA (inv := .invokeSchedContextUnbindObject _ _) ?_]
    · exact Set.mem_singleton _
    rw [ex]
    unfold decodeSchedContextInvocation
    rw [hg]
    exact decodeUnbindObject_ntfn_eqA hk hs1 _ _ _
  | consumed hCs h1 hmax htu hslot hcov hcap hext hSC hlbl =>
    obtain ⟨-, -, ec⟩ := front hslot hcap
    obtain ⟨xc, σ1, σ2, d, -, -, hsp, hinv, hst, hrun⟩ := hOut
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextConsumed := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextConsumed]; rfl
    refine InvSpecA.ofScReply ?_ hsp hinv hst hrun
    rw [ec, decodeSc_okA (decodeSchedContextConsumed_eqA hg _)]
    exact Set.mem_singleton _
  | yieldReply hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl ht0 hne hprio hy hyf hon hbound hns =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨xc, σ1, σ2, d, -, -, hsp, hinv, hst, hrun⟩ := hOut
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextYieldTo := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextYieldTo]; rfl
    refine InvSpecA.ofScReply ?_ hsp hinv hst hrun
    rw [ec, decodeSc_okA (J.scDecodeYieldSpecA hcC hname ht0 hne hprio hy hg _)]
    exact Set.mem_singleton _
  | yieldRequeue hCs h1 hmb hmax htu hslot hcov hcap hext hSC hlbl ht0 hne hy hyf hon hbound hprio hlt hsch =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨xc, σ1, σ2, d, -, -, hsp, hinv, hst, hrun⟩ := hOut
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextYieldTo := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextYieldTo]; rfl
    refine InvSpecA.ofScReply ?_ hsp hinv hst hrun
    rw [ec, decodeSc_okA (J.scDecodeYieldSpecA hcC hname ht0 hne hprio hy hg _)]
    exact Set.mem_singleton _
  | configure hCs h1 hT hAgree hslot hcov hcap hext hSC hlbl hslbl hlen hargs hx0 hx0n hc0 hex hdec =>
    obtain ⟨xc, σ1, -, -, hsp, hinv, -⟩ := hOut
    exact scCfg_invSpecA hcap hc hx B hlnI hlab hlbl hslbl hlen hargs hx0 hx0n hc0 hex hdec hsp hinv
  | yieldSwitch hCs h1 hmb hslot hcov hcap hext hSC hlbl ht0 hne hy hyf hon hbound hprio hnlt hsch =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨xc, σ1, -, -, hsp, hinv⟩ := hOut
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextYieldTo := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextYieldTo]; rfl
    refine InvSpecA.ofScNil ?_ hsp hinv
    rw [ec, decodeSc_okA (J.scDecodeYieldSpecA hcC hname ht0 hne hprio hy hg _)]
    exact Set.mem_singleton _
  | bindTcb hCs h1 hmb hslot hcov hcap hext hSC hlbl he hsl hn ht0 hbl hrel =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨ht, sl0, rest, ex⟩ := tcbx hslot hext he
    obtain ⟨xc, σ1, -, -, hsp, hinv⟩ := hOut
    obtain ⟨y, k, hk, hyR⟩ := J.sr.scr.sc _ hcC
    obtain ⟨xt, hkt, hxo⟩ := J.sr.sch.tcb _ ht
    have w0 := ok_inj_ff ((eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s _)).symm.trans hn)
    have wt0 := ok_inj_ff ((eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s _)).symm.trans ht0)
    have hxn : xt.tcbSchedContext = none := by rw [hxo, wt0, optScA, if_pos rfl]
    have hyn : y.scTcb = none := by rw [hyR.tcb, ← scTcbA_eqSc, w0, optRefS_zero]
    have hbx := ok_inj_ff (hbl.symm.trans (Sched.bind_isBlockedA (st := st) (J.stEqA _ ht xt hkt)))
    have hb : ipcQueuedThreadState xt.tcbState = true → scReleased σ.curTime y = true := fun hq =>
      ok_inj_ff ((Sched.bind_scReleasedA J.sr.toSchedSRN hcC hk).symm.trans (hrel (hbx.trans hq)))
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextBind := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextBind]; rfl
    refine InvSpecA.ofScNil ?_ hsp hinv
    rw [ec, decodeSc_okA (inv := .invokeSchedContextBind _ _) ?_]
    · exact Set.mem_singleton _
    rw [ex]
    unfold decodeSchedContextInvocation
    rw [hg]
    rw [hname] at hk
    exact Sched.decodeBind_threadA hkt hk hxn hyn (J.sr.inv.ne hk) hb _
  | unbindTcb hCs h1 hslot hcov hcap hext hSC hlbl he htw hne =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨ht, sl0, rest, ex⟩ := tcbx hslot hext he
    obtain ⟨xc, σ1, -, -, hsp, hinv⟩ := hOut
    obtain ⟨y, k, hk, hyR⟩ := J.sr.scr.sc _ hcC
    rw [hname] at hk
    have w0 := ok_inj_ff ((eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s _)).symm.trans htw)
    have hs1 := hyR.tcb
    rw [← scTcbA_eqSc, w0, optRefS_ne (tcb_ne01Sc (J.sr.core.tcbs _ ht)).1] at hs1
    have htc : specPtr _ ≠ σ.curThread := fun e => hne (specPtr_inj (e.trans J.sr.sch.curThread))
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextUnbindObject := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextUnbindObject]; rfl
    refine InvSpecA.ofScNil ?_ hsp hinv
    rw [ec, decodeSc_okA (inv := .invokeSchedContextUnbindObject _ _) ?_]
    · exact Set.mem_singleton _
    rw [ex]
    unfold decodeSchedContextInvocation
    rw [hg]
    exact decodeUnbindObject_tcb_eqA hk hs1 htc _
  | unbind hCs h1 hslot hcov hcap hext hSC hlbl htw hne =>
    obtain ⟨hcC, hname, ec⟩ := front hslot hcap
    obtain ⟨xc, σ1, -, -, hsp, hinv⟩ := hOut
    obtain ⟨y, k, hk, hyR⟩ := J.sr.scr.sc _ hcC
    rw [hname] at hk
    have w0 := ok_inj_ff ((eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s _)).symm.trans htw)
    have hs1 := hyR.tcb
    rw [← scTcbA_eqSc, w0] at hs1
    have htc : y.scTcb ≠ some σ.curThread := by
      rw [hs1]
      intro e
      unfold optRefS at e
      split at e
      · cases e
      · exact hne (specPtr_inj ((Option.some.inj e).trans J.sr.sch.curThread))
    have hg : genInvocationType (specLabelWord (fl4LabelOf mi.miLabel)) = .schedContextUnbind := by
      rw [hlab]; refine genLabel_specA ?_
      rw [hlbl, fl4_abi.label.SchedContextUnbind]; rfl
    refine InvSpecA.ofScNil ?_ hsp hinv
    rw [ec, decodeSc_okA (decodeUnbind_eqA hk htc hg _)]
    exact Set.mem_singleton _

end

end

end Fl4ProofsA64.P3
