/-
P3 (aarch64, A64-P3 non-vacuity witness 2b): **no thread runs a guest at the witness's body end** (no longer needed by the top).

The body of the witness's `Send` / `NBSend` / `Call` is the CNode Copy. `wit_bodyNoVm` follows every outcome of the
spec operation `kOpA` from `witSA`: the `FAULT_IP` write is the identity, a budget prefix that answers `true` writes no
TCB, the front lookups and the decode each have one outcome (`cnCopy_decodeEqA`: an `insertCall`), and the perform
(`capInsert`) and the epilogue create no `runningVM` thread. No preemption: the operation never throws.

The tops have no `hNat` any more; the NoVm lemmas stay as witness facts.

Premises: those of `wit_tierA` ([P] `OpaqueWA`, the witness parameters). New module.
-/
import Fl4ProofsA64.P3.A64Wit2TierA
import Fl4ProofsA64.P3.A64Wit2bNatA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Classical

noncomputable section

/-! ## Operations that never throw and create no `runningVM` thread -/

/-- Every outcome of `m` is a value satisfying `P`, at a state with no new `runningVM` thread. -/
def OkVmA {ε α : Type} (P : α → Prop) (m : NonDetE (State Unit) ε α) : Prop :=
  ∀ s x, x ∈ (m.run s).1 → (∃ a, x.1 = .ok a ∧ P a) ∧ VmKA s x.2

theorem OkVmA.bind {ε α β : Type} {P : α → Prop} {Q : β → Prop} {m : NonDetE (State Unit) ε α}
    {f : α → NonDetE (State Unit) ε β} (hm : OkVmA P m) (hf : ∀ a, P a → OkVmA Q (f a)) : OkVmA Q (m >>= f) := by
  intro s x hx
  rw [ExceptT.run_bind] at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain ⟨⟨a, e, pa⟩, k⟩ := hm s y hy
  rw [e] at hx
  obtain ⟨v, k'⟩ := hf a pa y.2 x hx
  exact ⟨v, PreO.trans k k'⟩

theorem OkVmA.lift {ε α : Type} {m : SMonad Unit α} (h : PresR VmKA m) :
    OkVmA (fun _ => True) (NonDetE.liftE (ε := ε) m) := by
  intro s x hx
  unfold NonDetE.liftE at hx
  rw [ExceptT.run_lift] at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl := mem_pureA hx
  exact ⟨⟨y.1, rfl, trivial⟩, h s y hy⟩

theorem OkVmA.pure {ε α : Type} {P : α → Prop} {a : α} (h : P a) :
    OkVmA P (Pure.pure a : NonDetE (State Unit) ε α) := by
  intro s x hx
  obtain rfl := mem_pureA (show x ∈ (NonDet.pure (Except.ok a) s).1 from hx)
  exact ⟨⟨a, rfl, h⟩, PreO.refl _⟩

/-- A lifted step that moves the state. -/
theorem run_lift_bindA {ε α β : Type} {m : SMonad Unit α} {a : α} {s s' : State Unit} (h : m s = ({(a, s')}, False))
    (f : α → NonDetE (State Unit) ε β) : (NonDetE.liftE (ε := ε) m >>= f).run s = (f a).run s' := by
  have e : (NonDetE.liftE (ε := ε) m).run s = ({(.ok a, s')}, False) := by
    unfold NonDetE.liftE
    rw [ExceptT.run_lift]
    show (m >>= _) s = _
    rw [nd_bind_oneSc h]
    rfl
  rw [ExceptT.run_bind, nd_bind_oneSc e]

/-! ## The leaves of CNode Copy -/

instance (c : Cap) (sl : CslotPtr) : VPresInst (setCap (Z := Unit) c sl) :=
  ⟨fun s x hx p y hy v => by
    obtain ⟨-, -, -, -, -, kb, -⟩ := setCap_tkeepA c sl s x hx
    obtain ⟨z, hz, -, e⟩ := kb p y hy
    exact ⟨z, hz, e ▸ v⟩⟩

instance (t : Cdt) : VPresInst (setCdt (Z := Unit) t) :=
  ⟨fun s x hx p y hy v => by
    unfold setCdt at hx
    obtain ⟨z, hz, hx⟩ := mem_bindA.1 hx
    obtain rfl : z = (s, s) := hz
    obtain rfl : x = ((), { s with cdt := t }) := hx
    exact ⟨y, hy, v⟩⟩

instance (c : Cap) (src dst : CslotPtr) : VPresInst (capInsert (Z := Unit) c src dst) :=
  ⟨by
    unfold capInsert setUntypedCapAsFull getCap updateCdt setOriginal doExtendedOp
    vmpres⟩

instance (t : ObjRef) (buf : Option ObjRef) : TPresInst (setMrs (Z := Unit) t buf []) :=
  ⟨setMrs_tpres _ _ _ (Nat.zero_le _)⟩

instance (calling : Bool) (t : ObjRef) : VPresInst (epiSpecA calling t []) :=
  ⟨by
    unfold epiSpecA replyFromKernel setMessageInfo
    vmpres⟩

/-- The perform and epilogue of a `Copy` never throw and create no `runningVM` thread. -/
theorem copyFin_okVm (blocking calling donate : Bool) (t : ObjRef) (c : Cap) (src dst : CslotPtr) :
    OkVmA (fun _ => True) (finSpecA blocking calling donate t (.invokeCNode (.insertCall c src dst))) := by
  unfold finSpecA withoutPreemption
  refine (OkVmA.lift VPresInst.pres).bind fun _ _ => ?_
  have e : fl4PerformInvocation (Z := Unit) blocking calling donate (.invokeCNode (.insertCall c src dst)) =
      (NonDetE.liftE (capInsert (Z := Unit) c src dst) >>= fun _ => Pure.pure []) := rfl
  rw [e]
  refine OkVmA.bind (P := fun l => l = []) ?_ fun reply hr => ?_
  · exact (OkVmA.lift VPresInst.pres).bind fun _ _ => OkVmA.pure rfl
  · subst hr
    exact OkVmA.lift VPresInst.pres

/-- A budget prefix that answers `true` creates no `runningVM` thread: the charging branch answers `false`. -/
theorem budgetOk_vm {σ τ : State Unit} (h : (true, τ) ∈ (fl4BudgetOk (Z := Unit) σ).1) : VmKA σ τ := by
  unfold fl4BudgetOk at h
  obtain ⟨⟨u, s1⟩, h1, h⟩ := mem_bindA.1 h
  have k1 : VmKA σ s1 := by
    have P : PresR VmKA (fl4UpdateTimestamp (Z := Unit)) := by
      unfold fl4UpdateTimestamp
      refine PresR.bind VPresInst.pres fun _ => PresR.modify _ fun _ p y hy v => ⟨y, hy, v⟩
    exact P σ _ h1
  unfold fl4CheckBudgetRestart at h
  obtain ⟨⟨result, s2⟩, h2, h⟩ := mem_bindA.1 h
  obtain ⟨⟨cur, s3⟩, h3, h⟩ := mem_bindA.1 h
  obtain ⟨⟨ts, s4⟩, h4, h⟩ := mem_bindA.1 h
  obtain ⟨⟨u', s5⟩, h5, h⟩ := mem_bindA.1 h
  have e := mem_pureA h
  obtain ⟨er, es⟩ := Prod.mk.inj e
  subst er es
  have k3 : VmKA s2 s3 := (VPresInst.pres (m := NonDet.gets fun s : State Unit => s.curThread)) _ _ h3
  have k4 : VmKA s3 s4 := (VPresInst.pres (m := getThreadState (Z := Unit) cur)) _ _ h4
  have k5 : VmKA s4 τ := by
    rw [NonDet.when, if_neg (fun h => h.1 rfl)] at h5
    obtain ⟨-, rfl⟩ := Prod.mk.inj (mem_pureA h5)
    exact PreO.refl _
  have k2 : VmKA s1 s2 := by
    unfold fl4CheckBudget at h2
    obtain ⟨⟨csc, t1⟩, g1, h2⟩ := mem_bindA.1 h2
    obtain ⟨⟨used, t2⟩, g2, h2⟩ := mem_bindA.1 h2
    obtain ⟨⟨suf, t3⟩, g3, h2⟩ := mem_bindA.1 h2
    have a1 : VmKA s1 t1 := (VPresInst.pres (m := NonDet.gets fun s : State Unit => s.curSc)) _ _ g1
    have a2 : VmKA t1 t2 := (VPresInst.pres (m := NonDet.gets fun s : State Unit => s.consumedTime)) _ _ g2
    have a3 : VmKA t2 t3 := (VPresInst.pres (m := fl4GetScRefillSufficient (Z := Unit) csc used)) _ _ g3
    refine PreO.trans a1 (PreO.trans a2 (PreO.trans a3 ?_))
    cases suf with
    | true =>
      rw [if_pos rfl] at h2
      obtain ⟨⟨d, t4⟩, g4, h2⟩ := mem_bindA.1 h2
      obtain ⟨-, es⟩ := Prod.mk.inj (mem_pureA h2)
      subst es
      exact (VPresInst.pres (m := NonDet.gets (isCurDomainExpired (Z := Unit)))) _ _ g4
    | false =>
      rw [if_neg Bool.false_ne_true] at h2
      obtain ⟨⟨d, t4⟩, g4, h2⟩ := mem_bindA.1 h2
      obtain ⟨⟨d', t5⟩, g5, h2⟩ := mem_bindA.1 h2
      cases (Prod.mk.inj (mem_pureA h2)).1
  exact PreO.trans k1 (PreO.trans k2 (PreO.trans k3 (PreO.trans k4 k5)))

end

end Fl4ProofsA64.P3.Sched

/-! ## The witness -/

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4Spec Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

local instance witPlainB : PlainStore bst := ⟨fun _ => rfl⟩

local notation "SL2" => (bwv (RRb + 64))
local notation "RC" => capability.Cap.CNode (bwv RRb) 13#u64 51#u64 0#u64

/-- No thread of `witSAc c0` runs a guest: its TCBs are the running root and the idle ones. -/
theorem wit_noVmC {c0 : WitMsg} {now mt sl : U64} {uw : U64 → U64} : NoVmA (witSAc c0 now mt sl uw) := by
  intro p x hp v
  change Function.update (w1KA KB IB 1 now mt sl) (specPtr (bwv RTb)) (some (.tcb (witTcbA c0))) p = some (.tcb x) at hp
  by_cases c : p = specPtr (bwv RTb)
  · subst c
    rw [Function.update_self] at hp
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hp)
    cases v
  rw [Function.update_of_ne c] at hp
  unfold w1KA bootKA at hp
  split_ifs at hp <;> cases hp <;> cases v

/-- No thread of the Send witness's spec state runs a guest. -/
theorem wit_noVm {now mt sl : U64} {uw : U64 → U64} : NoVmA (witSA now mt sl uw) := wit_noVmC

set_option maxHeartbeats 4000000 in
/-- **Every outcome of the CNode Copy invocation at the witness** creates no `runningVM` thread and does not throw. -/
theorem wit_invoke_okVm {Z : XSetsA} {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw) {ab : WA}
    {τ : Fl4SpecA64.State Unit} (Jr : WitJ Z WitMsg.copy r wNow mt sl uw (witS r wNow mt sl uw) ab τ)
    (rep calling blocking donate : Bool) {x : Tcb}
    (hk : τ.kheap (specPtr (bL.curW (witS r wNow mt sl uw))) = some (.tcb x)) :
    ∀ y, y ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
        (toBl (bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP)).bv)).run τ).1 →
      y.1 = .ok () ∧ VmKA τ y.2 := by
  intro y hy
  have cp : bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP) = 2#u64 := by
    rw [curW2]
    have e : layout.reg.CAP = 0#u64 := by simp [layout.reg.CAP, layout.reg.X0]
    rw [e, wit_regWord 0#u64 (by simp)]
    simp [witRtW, WitMsg.copy]
  rw [cp] at hy
  have einfo : msg.msg_info bst (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) =
      ok { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } := by
    rw [curW2]; exact wit_msgInfo
  have ebuf : msg.lookup_ipc_buffer bst (witS r wNow mt sl uw) false (bL.curW (witS r wNow mt sl uw)) =
      ok (bwv IPb) := by rw [curW2]; exact wit_ipcBuffer
  have elr : cspace.lookup_slot bst (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) 2#u64 =
      ok (.Ok { slot := SL2, bits_left := 0#u64 }) := by
    rw [curW2]; exact wit_lookupSlot (by simp) (by rw [sl2v]; simp)
  have eex : ipc.lookup_extra_caps bst (witS r wNow mt sl uw) (bL.curW (witS r wNow mt sl uw)) (bwv IPb)
      { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 } = ok (.Ok witExtra) := by
    rw [curW2]; exact wit_extraCaps U
  obtain ⟨mi, sl', c, excaps, buffer, argsU, Q⟩ := Jr.siteA einfo ebuf elr eex
  have F := Q.F
  have ct : τ.curThread = specPtr (bL.curW (witS r wNow mt sl uw)) := Jr.j.1.sch.curThread
  -- the CNode Copy arm's facts
  obtain ⟨p, rx, gs, g, hslc⟩ : ∃ p rx gs g, capA bst (witS r wNow mt sl uw) SL2 = .CNode p rx gs g :=
    ⟨_, _, _, _, sl2_cap⟩
  obtain ⟨s', hdec⟩ := wit_decodeOk (r := r) (now := wNow) (mt := mt) (sl := sl) U AR1 ab false false false
  have hlen : msgLenA { label := 24#u64, caps_unwrapped := 0#u64, extra_caps := 1#u64, length := 5#u64 }
      (bwv IPb) = 5#u64 := by
    unfold msgLenA
    have n : msg.N_MSG_REGISTERS = 4#u64 := by simp [msg.N_MSG_REGISTERS]
    have ne : (bwv IPb) ≠ 0#u64 := fun e => by
      have := congrArg UScalar.val e
      rw [vIP] at this
      simp at this
    simp [n, ne]
  obtain ⟨X⟩ := Jr.cnCopy_armA Q hslc (Or.inl (by rw [u64_eq_iffA]; have := lblA_copy; simpa using this.symm))
    (bB := false) (bC := false) (bD := false) (s' := s') (a' := ab)
    (by rw [hlen, show capA bst (witS r wNow mt sl uw) SL2 = RC from sl2_cap]; exact hdec)
  -- the spec's front lookups and decode, one outcome each
  have htZ : bL.curW (witS r wNow mt sl uw) ∈ Z.T := Jr.sr.curT
  have hth : Z.th (bL.curW (witS r wNow mt sl uw)) = some .tcb := (Jr.j.1.thT _).2 htZ
  obtain ⟨lr, elr', se, hse, hrel⟩ := spec_existsA
    (lookup_slot_refinesA Z.th (witS r wNow mt sl uw) τ Jr.j.1.st Jr.j.1.cv _ hth 2#u64)
  obtain rfl := ok_inj_ff (elr'.symm.trans elr)
  cases se with
  | error _ => exact hrel.1.elim
  | ok v =>
  obtain ⟨sl2, rest⟩ := v
  obtain ⟨⟨hsl, -⟩, q, hq1, hq, -⟩ := hrel
  have esl : sl2 = sl' := cslotAddrA_inj Q.place ⟨q, hq1, Or.inl hq⟩ F.pin.habs (hsl.symm.trans F.pin.hslot)
  subst esl
  have lcs := lcs_okA (ofBl (toBl (2#u64 : U64).bv)) hse F.pin.hcap
  have front : (frontSpecA τ.curThread (toBl (2#u64 : U64).bv) mi).run τ =
      ({(.ok (sl2, c, excaps, buffer), τ)}, False) := by
    rw [ct]
    have eb := F.pin.hbuf
    have ex := F.pin.hex
    rw [ct] at eb ex
    unfold frontSpecA
    rw [run_bind_okA lcs]
    dsimp only
    rw [run_bind_okA (run_liftEA eb), run_bind_okA ex]
    rfl
  obtain ⟨anc, -, -, hD⟩ := cnCopy_decodeEqA (mv := false) (call := calling) (lbl := 24#u64) Jr F rfl
    (by simp) ⟨_, X.hCs.1, Or.inl X.hCs.2⟩ ⟨_, X.hCd.1, Or.inl X.hCd.2⟩ X.hsn X.hdn X.hn X.hslc X.hl4 X.hi X.hd0
    X.hres X.hx0 X.h0 X.h2 X.h3 X.hroot X.hsrc X.hcop
  have dec : (decSpecA calling τ.curThread (toBl (2#u64 : U64).bv) mi (sl2, c, excaps, buffer)).run τ =
      ({(.ok (.invokeCNode (.insertCall anc X.ss X.sd)), τ)}, False) := by
    unfold decSpecA
    dsimp only
    rw [run_bind_okA (run_liftEA F.pin.hargs)]
    exact hD _
  have gc : (NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) τ = ({(τ.curThread, τ)}, False) := rfl
  rw [fl4HandleInvocationR_piecesA, run_bind_okA (run_liftEA gc)] at hy
  unfold withoutPreemption at hy
  rw [run_bind_okA (run_liftEA F.pin.hmi), syscall_okA front dec] at hy
  obtain ⟨⟨u, e, -⟩, k⟩ := copyFin_okVm _ _ _ _ _ _ _ τ y hy
  exact ⟨e, k⟩

set_option maxHeartbeats 4000000 in
/-- The post-budget record of the witness's send: no guest runs there, the cptr register reads as booted, and the
invocation returns `ok` (it is not preempted). -/
theorem wit_postBudget (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) :
    ∃ τ, fl4BudgetOk (Z := Unit) (witSA wNow mt sl uw) = ({(true, τ)}, False) ∧ NoVmA τ ∧
      getCapReg (Z := Unit) cap_register τ = ({(toBl
        (bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP)).bv, τ)}, False) ∧
      ∀ rep calling blocking donate y, y ∈ ((fl4HandleInvocationR (Z := Unit) rep calling blocking donate false
          (toBl (bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP)).bv)).run τ).1 →
        y.1 = .ok () ∧ VmKA τ y.2 := by
  -- the post-budget record
  have I := wit_entryIn O (r := r) (mt := mt) (uw := uw) hsl hr a ha
  obtain ⟨a1, hb, -⟩ := wit_budget_id O hsl hr a ha (uw := uw) (mt := mt) (r := r)
  have budget := JSyscallA.budgetOkSysA (AR' := fun _ _ => True) I.J I.hvp I.P I.hClock I.hnd I.C I.hC I.hNow I.hAr I.hmb
    (fun s1 a1 σ1 _ e _ _ _ _ _ _ _ suf => by
      rw [wit_hsuf O hsl e] at suf
      exact absurd (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst suf))).1 (by decide))
  obtain ⟨⟨b, sb, ab⟩, eb, τ, e1, -, tr⟩ := spec_existsA budget
  have ee := ok_inj_ff (eb.symm.trans hb)
  have hsb : sb = witS r wNow mt sl uw := congrArg (fun p => p.2.1) ee
  have hb1 : b = true := congrArg Prod.fst ee
  obtain ⟨Jr, -⟩ := tr hb1
  rw [hsb] at Jr
  have e1' : fl4BudgetOk (Z := Unit) (witSA wNow mt sl uw) = ({(true, τ)}, False) := by
    rw [hb1] at e1; exact e1
  -- the spec prefix
  have nvτ : NoVmA τ := wit_noVm.of_vm (budgetOk_vm (by rw [e1']; exact Set.mem_singleton _))
  have htZ : bL.curW (witS r wNow mt sl uw) ∈ witZA.T := Jr.sr.curT
  obtain ⟨x, hk, -⟩ := Jr.ep.tcb _ htZ
  have ct : τ.curThread = specPtr (bL.curW (witS r wNow mt sl uw)) := Jr.j.1.sch.curThread
  have reg : x.tcbArch.tcbContext.userRegs cap_register =
      (bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP)).bv := by
    have e : Endp.regA (bL.curW (witS r wNow mt sl uw)) (regIdxA cap_register) =
        regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP := by
      unfold Endp.regA regWA
      rw [UScalar.eq_of_val_eq (show (regIdxA cap_register).val = layout.reg.CAP.val by
        simp [cap_register, capRegister, regIdxA, layout.reg.CAP, layout.reg.X0])]
    rw [← e]
    exact ((Jr.ep.at_tcb htZ hk).regs cap_register).symm
  have capRead : getCapReg (Z := Unit) cap_register τ = ({(toBl
      (bL.mem (witS r wNow mt sl uw) (regWA (bL.curW (witS r wNow mt sl uw)) layout.reg.CAP)).bv, τ)}, False) := by
    unfold getCapReg NonDet.liftM
    rw [nd_gets_bindSc, ct, nd_bind_singleA' (asUser_getRegister_eqA hk _), reg]
    rfl
  exact ⟨τ, e1', nvτ, capRead, fun rep calling blocking donate y hy => wit_invoke_okVm U Jr rep calling blocking donate hk y hy⟩

set_option maxHeartbeats 4000000 in
/-- **No thread runs a guest after any outcome of the witness's `Send` / `NBSend` / `Call`.** -/
theorem wit_bodyNoVm (O : OpaqueWA) {r mt sl : U64} {uw : U64 → U64} (U : WitUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (a : WA)
    (ha : WClock a (witSA wNow mt sl uw).machineState) (number : I64) (rep : Bool) (call : Syscall)
    (hc : call = .sysSend ∨ call = .sysNBSend ∨ call = .sysCall) {τf : Fl4SpecA64.State Unit}
    (h : ((), τf) ∈ (kOpA (.syscall number rep call) (witSA wNow mt sl uw)).1) : NoVmA τf := by
  obtain ⟨τ, e1', nvτ, capRead, invOk⟩ := wit_postBudget O U hsl hr a ha (mt := mt) (r := r)
  have inv : ∀ calling blocking donate y,
      y ∈ ((NonDetE.liftE (getCapReg (Z := Unit) cap_register) >>= fun cptr =>
        fl4HandleInvocationR (Z := Unit) rep calling blocking donate false cptr).run τ).1 →
      y.1 = .ok () ∧ VmKA τ y.2 := fun calling blocking donate y hy => by
    rw [run_bind_okA (run_liftEA capRead)] at hy
    exact invOk rep calling blocking donate y hy
  have body : ∀ y, y ∈ ((fl4HandleEvent (Z := Unit) rep (.syscallEvent call)).run (witSA wNow mt sl uw)).1 →
      y.1 = .ok () ∧ VmKA τ y.2 := fun y hy => by
    unfold fl4HandleEvent at hy
    dsimp only at hy
    rw [run_lift_bindA e1'] at hy
    simp only [Fl4Spec.NonDetE.whenE, ↓reduceIte, fl4HandleSyscall] at hy
    rcases hc with rfl | rfl | rfl <;> simp only [fl4HandleSyscallWith] at hy <;> exact inv _ _ _ y hy
  unfold kOpA at h
  dsimp only at h
  rw [nd_gets_bindSc, nd_bind_oneSc wit_pc] at h
  obtain ⟨⟨v, σ1⟩, hv, h⟩ := mem_bindA.1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (mem_pureA h)
  unfold Fl4Spec.NonDetE.handleE at hv
  rw [ExceptT.run_mk] at hv
  obtain ⟨y, hy, hv⟩ := mem_bindA.1 hv
  obtain ⟨ey, ky⟩ := body y hy
  rw [ey] at hv
  obtain ⟨-, es⟩ := Prod.mk.inj (mem_pureA hv)
  subst es
  exact nvτ.of_vm ky


end

end Fl4ProofsA64.P3.Wit
