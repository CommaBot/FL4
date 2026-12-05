/-
P3 (aarch64, A64-P3 Lift 1c, TCB slice 1): **`InvSpecA` for the TCB arms of the notification, priority, TLS and
Resume labels** (`TcbScopeA`: `unbindNtfn`, `bindNtfn`, `setMcp`, the five `setPrio*`, `setTls`, `setTlsSelf`,
`resumeRunnable`).

One theorem per label, from the arm's FL4 facts (as its constructor states them) and its `Out`: the spec decode of the
actual thread cap, label, message words and extra cap (the head of the front end's `lookup_extra_caps`) has the
invocation `Out` performs. The spec data are pinned to those FL4 data. The remaining arms (`setPacKeys`, `writeFpu`,
`setFlags`) and the group's assembly are the next slice.

Named premises: those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3DispTcbA
import Fl4ProofsA64.P3.Stage3InvSpecFrontA
import Fl4ProofsA64.P3.ScDecodeOpA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- `InvSpecA` of a TCB invocation whose perform returns no words. -/
theorem InvSpecA.ofTcbNil {blk call don : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ σ1 σ' : State Unit}
    {i : TcbInvocation}
    (hdec : (.ok (Fl4Invocation.invokeTCB i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl c excaps buffer).run σ).1)
    (hset : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hrun : fl4PerformInvocation (Z := Unit) blk call don (.invokeTCB i) = fl4InvokeTcb i)
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (Z := Unit) i).run σ1).1) :
    InvSpecA call blk don true label args cptr sl c excaps buffer σ σ' := by
  refine ⟨_, σ1, hdec, hset, ?_, fun h => by cases h⟩
  unfold PerfSpecA
  rw [if_pos rfl]
  exact ⟨[], Or.inl ⟨by rw [hrun]; exact hperf, fun _ _ _ => rfl⟩⟩

/-- The spec decode of a thread cap under a generic TCB label that FL4 leaves to the ported decoder. -/
theorem tcbDec_genA {call : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {p : ObjRef} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ : State Unit} {i : TcbInvocation}
    {g : GenInvocationLabels}
    (hl : fl4LabelOf label = .spec (.genInvocationLabel g))
    (hrfl : fl4DecodeTcbInvocation (Z := Unit) (.spec (.genInvocationLabel g)) args (.threadCap p) sl excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Invocation.invokeTCB
        (decodeTcbInvocation (specLabelWord (.spec (.genInvocationLabel g))) args (.threadCap p) sl excaps))
    (hg : genInvocationType (specLabelWord (.spec (.genInvocationLabel g))) = g)
    (h : genInvocationType (specLabelWord (.spec (.genInvocationLabel g))) = g →
      (decodeTcbInvocation (Z := Unit) (specLabelWord (.spec (.genInvocationLabel g))) args (.threadCap p) sl
        excaps).run σ = ({(.ok i, σ)}, False)) :
    (.ok (Fl4Invocation.invokeTCB i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl (.threadCap p) excaps buffer).run σ).1 := by
  have e : fl4DecodeInvocation (Z := Unit) call false label args cptr sl (.threadCap p) excaps buffer =
      fl4DecodeTcbInvocation (fl4LabelOf label) args (.threadCap p) sl excaps buffer := rfl
  rw [e, hl, hrfl, run_liftME_okA (h hg)]
  exact Set.mem_singleton _

/-- The label facts of a generic TCB label from the FL4 label word. -/
theorem tcbLabel_genA {lbl : U64} {label : Data} (hlab : label = lbl.bv) {g : GenInvocationLabels}
    (e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel g)) :
    fl4LabelOf label = .spec (.genInvocationLabel g) ∧
      genInvocationType (specLabelWord (.spec (.genInvocationLabel g))) = g := by
  have h := genLabel_specA e
  rw [e] at h
  exact ⟨by rw [hlab, e], h⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`tcb::extra` against the front end's first extra cap**. -/
theorem tcbExtraHeadA {th : TypedHeapA} {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {excaps : List (Cap × CslotPtr)} {len buf slot x : U64} {call : Bool}
    (hx : ExtraOKA th (L.mem s) extra excaps)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some x)) :
    ∃ y rest, excaps = y :: rest ∧ CapRelA (capA st s x) y.1 := by
  have h03 : ¬ (0#usize ≥ 3#usize) := by decide
  unfold tcb.extra at he
  simp only [h03, ↓reduceIte, exAtA_idx0, bind_ok, obj.Slot.is_null] at he
  by_cases h0 : exAtA extra 0 = 0#u64
  · exfalso
    simp only [h0, decide_true, ↓reduceIte] at he
    cases ok_inj_ff he
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at he
  have ex : exAtA extra 0 = x := Option.some.inj (ok_inj_ff he)
  cases excaps with
  | nil => exact absurd (hx.2.2 0 (by simp) (by omega)) h0
  | cons y rest =>
    obtain ⟨ps, -, -, -, hrel⟩ := hx.2.1 0 (by simp)
    refine ⟨y, rest, rfl, ?_⟩
    simpa only [List.getElem_cons_zero, ex, capAtA_eq (st := st)] using hrel

/-- `tcb::extra_with_length` succeeding gives the extra slot and the length bound. -/
theorem tcbExtraLenA {len buf slot x m : U64} {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize m = ok (.Ok x)) :
    tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some x) ∧ m.val ≤ len.val := by
  have h03 : ¬ (0#usize ≥ 3#usize) := by decide
  have hx : ∃ o, tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok o := by
    unfold tcb.extra
    simp only [h03, ↓reduceIte, exAtA_idx0, bind_ok, obj.Slot.is_null]
    by_cases h0 : exAtA extra 0 = 0#u64
    · exact ⟨none, by simp [h0]⟩
    · exact ⟨some (exAtA extra 0), by simp [h0]⟩
  obtain ⟨o, ho⟩ := hx
  unfold tcb.extra_with_length at he
  rw [ho, bind_ok] at he
  cases o with
  | none =>
    simp only [error.truncated] at he
    cases ok_inj_ff he
  | some y =>
    dsimp only at he
    by_cases h : len ≥ m
    · rw [if_pos h] at he
      have e : y = x := core.result.Result.Ok.inj (ok_inj_ff he)
      exact ⟨by rw [ho, e], by scalar_tac⟩
    · rw [if_neg h] at he
      simp only [error.truncated] at he
      cases ok_inj_ff he

/-- The first spec message word is FL4's `tcb::arg 0`. -/
theorem tcbArg0A {s : S} {info : msginfo.MessageInfo} {len buf slot p : U64} {call : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo} {args : List Data}
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf) (hlen : 1 ≤ len.val)
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p) : ∃ rest, args = p.bv :: rest := by
  obtain ⟨-, argsU, hae, hl, hargs⟩ := B
  cases argsU with
  | nil =>
    have : len.val = 0 := by rw [hlnI, hl]; rfl
    omega
  | cons y r =>
    have h := hargs 0#u64 y rfl
    unfold tcb.arg at hp
    rw [cur_thread_ok, bind_ok] at hp
    have e : y = p := ok_inj_ff (h.symm.trans hp)
    exact ⟨r.map UScalar.bv, by rw [hae, e]; rfl⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The invoked thread cap: the spec cap and the target's TCB. -/
theorem JSyscallA.tcbTargetA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {slot t : U64} (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) {c : Cap}
    (hc : CapRelA (capA st s slot) c) :
    c = .threadCap (specPtr t) ∧ t ∈ Z.T ∧ ∃ y, σ.kheap (specPtr t) = some (.tcb y) := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  obtain ⟨y, hy, -⟩ := J.mcp t ht
  have hc2 : CapEqA (.Thread t) c := by rw [← hcap]; exact hc.2
  exact ⟨(show absCapA (.Thread t) = c from hc2).symm, ht, y, hy⟩

/-- **The priority checks' spec side**: the extra thread cap, and `check_prio` against its MCP. -/
theorem JSyscallA.tcbAuthA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {len buf slot p auth argSlot : U64} {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {excaps : List (Cap × CslotPtr)} (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p) :
    ∃ sl0 rest, excaps = (.threadCap (specPtr auth), sl0) :: rest ∧
      (checkPrio (Z := Unit) p.bv (specPtr auth)).run σ = ({(.ok (), σ)}, False) ∧ 1 ≤ len.val := by
  obtain ⟨he', hlen⟩ := tcbExtraLenA he
  obtain ⟨⟨c1, sl0⟩, rest, ex, hrel⟩ := tcbExtraHeadA hx he'
  have e1 : absCapA (.Thread auth) = c1 := by
    have := hrel.2
    rw [hac] at this
    exact this
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  obtain ⟨y, hy, hw, -⟩ := J.mcp auth haT
  refine ⟨sl0, rest, by rw [ex, ← e1]; rfl, ?_, by simpa using hlen⟩
  have hn : ¬ p.bv > ucast 64 y.tcbMcpriority := by
    have h1 : p.val ≤ y.tcbMcpriority.toNat := by rw [← hw]; exact Nat.le_of_not_lt hle
    have h2 : (ucast 64 y.tcbMcpriority).toNat = y.tcbMcpriority.toNat := by
      have := y.tcbMcpriority.isLt
      simp only [ucast, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by omega)
    rw [GT.gt, BitVec.lt_def, h2]
    exact Nat.not_lt.2 h1
  unfold checkPrio
  rw [run_bind_okA (run_liftEA (threadGet_eqSc Tcb.tcbMcpriority hy))]
  simp only [NonDetE.whenE, hn, ↓reduceIte]
  rfl

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t p auth argSlot : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **UnbindNotification** (`TcbScopeA.unbindNtfn`). -/
theorem JSyscallA.tcbUnbindNtfn_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBUnbindNotification)
    (hb : L.mem s (boundA t) ≠ 0#u64) {σ1 : State Unit}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) none)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, ht, y, hy⟩ := J.tcbTargetA hslot hcap hc
  have hbound : y.tcbBoundNotification = some (specPtr (L.mem s (boundA t))) := by
    have h := (J.ep.at_tcb ht hy).bound
    rw [h, show tBoundA t = boundA t from rfl]
    unfold optRef
    rw [if_neg hb]
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbUnbindNotification) := by
    rw [hlbl, fl4_abi.label.TCBUnbindNotification]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .notificationControl (specPtr t) none) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeUnbindNotification
  dsimp only
  rw [run_bind_okA (run_liftEA (show getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr t) σ =
    ({(some (specPtr (L.mem s (boundA t))), σ)}, False) by
      unfold getTcbObjRef; rw [threadGet_eqSc _ hy, hbound]))]
  dsimp only
  simp only [NonDetE.returnOk, ndE_pure_bindA]
  rfl

/-- **BindNotification** (`TcbScopeA.bindNtfn`). -/
theorem JSyscallA.tcbBindNtfn_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {ns badge : U64} {send : Bool}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBBindNotification)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some ns))
    (hns : ns ∈ OS) (hncap : capA st s ns = .Notification p badge send true)
    (hfree : L.mem s (boundA t) = 0#u64) (hq : obj.Ntfn.head st p s = ok 0#u64)
    (hnfree : obj.Ntfn.bound_tcb st p s = ok 0#u64) {σ1 : State Unit}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.notificationControl (specPtr t) (some (specPtr p)))).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, ht, y, hy⟩ := J.tcbTargetA hslot hcap hc
  have hbound : y.tcbBoundNotification = none := by
    have h := (J.ep.at_tcb ht hy).bound
    rw [h, show tBoundA t = boundA t from rfl, hfree]
    rfl
  have hpN : p ∈ N := by
    have hH := (J.toJStage3A.slotCapTy hns).1.1
    rw [hncap] at hH
    exact J.ipcHeapCov.ntfn p (hH.2.1 p badge send true rfl).2
  obtain ⟨⟨c1, sl0⟩, rest, ex, hrel⟩ := tcbExtraHeadA hx he
  have e1 : absCapA (.Notification p badge send true) = c1 := by
    have := hrel.2
    rw [hncap] at this
    exact this
  have ex' : excaps = (.notificationCap (specPtr p) badge.bv (rightsOfA send true false false), sl0) :: rest := by
    rw [ex, ← e1]; rfl
  obtain ⟨x, hk, hr⟩ := J.ntfn.ntfn p hpN
  have hnb : x.ntfnBoundTcb = none := by
    have h := eq_of_spec_fd (Notif.obj.Ntfn.bound_tcb.spec (st := st) s p)
    rw [hnfree] at h
    rw [hr.bound, ← ok_inj_ff h]
    rfl
  have hhead : L.mem s (epHeadA p) = 0#u64 := by
    have e : core.num.U64.wrapping_add p layout.ntfn.HEAD = epHeadA p := by
      unfold epHeadA layout.ntfn.HEAD layout.ep.HEAD
      rfl
    unfold obj.Ntfn.head at hq
    simp only [lift, bind_ok, e] at hq
    rw [show st.read s (epHeadA p) = ok (L.mem s (epHeadA p)) from L.read_eq s _] at hq
    exact ok_inj_ff hq
  have hobj : x.ntfnObj = .idleNtfn ∨ ∃ b, x.ntfnObj = .activeNtfn b := by
    have h := hr.obj
    cases hn : x.ntfnObj with
    | idleNtfn => exact Or.inl rfl
    | activeNtfn b => exact Or.inr ⟨b, rfl⟩
    | waitingNtfn q =>
      exfalso
      rw [hn] at h
      obtain ⟨-, xs, hne, -, Q, -⟩ := h
      exact hne ((Q.empty_iff J.iplaced.n.tcb).1 hhead)
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbBindNotification) := by
    rw [hlbl, fl4_abi.label.TCBBindNotification]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .notificationControl (specPtr t) (some (specPtr p))) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeBindNotification
  rw [ex']
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA,
    List.head?_cons, the_someA]
  rw [run_bind_okA (run_liftEA (show getTcbObjRef (Z := Unit) Tcb.tcbBoundNotification (specPtr t) σ =
    ({(none, σ)}, False) by unfold getTcbObjRef; rw [threadGet_eqSc _ hy, hbound]))]
  have hrecv : ¬ (AllowRecv ∉ rightsOfA send true false false) := by
    cases send <;> simp [rightsOfA, AllowRecv]
  dsimp only [Fl4SpecA64.the]
  simp only [ndE_pure_bindA, hrecv, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk]
  rw [run_bind_okA (run_liftEA (getNotification_eq hk))]
  rcases hobj with h | ⟨b, h⟩ <;> rw [h, hnb] <;> rfl

/-- **SetMCPriority** (`TcbScopeA.setMcp`). -/
theorem JSyscallA.tcbSetMcp_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetMCPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none
      (some (BitVec.ofNat 8 p.val, specPtr auth)) none none)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨sl0, rest, ex, hchk, hlen⟩ := J.tcbAuthA hx he harg hac hle
  obtain ⟨arest, ea⟩ := tcbArg0A B hlnI hlen hp
  have eu : ucast 8 p.bv = BitVec.ofNat 8 p.val := by
    apply BitVec.eq_of_toNat_eq
    simp [ucast]
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetMCPriority) := by
    rw [hlbl, fl4_abi.label.TCBSetMCPriority]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .threadControlSched (specPtr t) sl none
    (some (BitVec.ofNat 8 p.val, specPtr auth)) none none) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) (hperf sl)
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeSetMcpriority
  rw [ea, ex]
  simp only [List.length_cons, Nat.succ_ne_zero, or_self, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk,
    ndE_pure_bindA, List.getElem?_cons_zero]
  dsimp only [Fl4SpecA64.the]
  rw [run_bind_okA hchk, eu]
  rfl

/-- **SetPriority** (the five `TcbScopeA.setPrio*` arms: they differ in the target's state only). -/
theorem JSyscallA.tcbSetPrio_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetPriority)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok argSlot))
    (hp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok p)
    (harg : argSlot ∈ OS) (hac : capA st s argSlot = .Thread auth) (hle : ¬ L.mem s (mcpA auth) < p)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs none none
      (some (BitVec.ofNat 8 p.val, specPtr auth)) none)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨sl0, rest, ex, hchk, hlen⟩ := J.tcbAuthA hx he harg hac hle
  obtain ⟨arest, ea⟩ := tcbArg0A B hlnI hlen hp
  have eu : ucast 8 p.bv = BitVec.ofNat 8 p.val := by
    apply BitVec.eq_of_toNat_eq
    simp [ucast]
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetPriority) := by
    rw [hlbl, fl4_abi.label.TCBSetPriority]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .threadControlSched (specPtr t) sl none none
    (some (BitVec.ofNat 8 p.val, specPtr auth)) none) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) (hperf sl)
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeSetPriority
  rw [ea, ex]
  simp only [List.length_cons, Nat.succ_ne_zero, or_self, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk,
    ndE_pure_bindA, List.getElem?_cons_zero]
  dsimp only [Fl4SpecA64.the]
  rw [run_bind_okA hchk, eu]
  rfl

/-- **SetTLSBase** (`TcbScopeA.setTls`, `setTlsSelf`). -/
theorem JSyscallA.tcbSetTls_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {info : msginfo.MessageInfo} {v : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetTLSBase) (hlen : ¬ len < 1#u64)
    (hv : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok v)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.setTLSBase (specPtr t) v.bv)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨arest, ea⟩ := tcbArg0A B hlnI (by scalar_tac) hv
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetTLSBase) := by
    rw [hlbl, fl4_abi.label.TCBSetTLSBase]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .setTLSBase (specPtr t) v.bv) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeSetTlsBase
  rw [ea]
  simp only [List.length_cons, Nat.succ_ne_zero, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk,
    ndE_pure_bindA, List.getElem?_cons_zero, the_someA]
  have eu : ucast 64 v.bv = v.bv := by simp [ucast]
  rw [eu]
  rfl

/-- **Resume** (`TcbScopeA.resumeRunnable`, `TcbScopeA.resumeStopped`). -/
theorem JSyscallA.tcbResume_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBResume) {σ1 : State Unit}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.resume (specPtr t))).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbResume) := by
    rw [hlbl, fl4_abi.label.TCBResume]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .resume (specPtr t)) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  rfl


/-- **Suspend** (`TcbScopeA.suspend`). -/
theorem JSyscallA.tcbSuspend_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSuspend) {σ1 : State Unit}
    (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.suspend (specPtr t))).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSuspend) := by
    rw [hlbl, fl4_abi.label.TCBSuspend]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .suspend (specPtr t)) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  rfl

end

end

end Fl4ProofsA64.P3
