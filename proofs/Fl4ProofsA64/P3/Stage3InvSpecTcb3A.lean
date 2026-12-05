/-
P3 (aarch64, A64-P3 Lift 1c, TCB labels): **`InvSpecA` for the labels' TCB arms** (`TcbScopeA.setIpcBufZero`,
`setTimeoutNull`, `setTimeoutNonNull`, `setSchedParamsNull`, `setSchedParamsEp`).

Per arm: the spec decode of the actual thread cap, label, message words and extra caps has the invocation the arm's
`Out` performs. With a null handler the install ignores the invoked slot and the handler's source slot
(`fl4InstallTcbCap_nullA`). `SetSchedParams` with an unchanged SC decodes to no SC change.

Named premises: those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcb2A
import Fl4ProofsA64.P3.Stage3TcbSchedScA
import Fl4ProofsA64.P3.TcbInvokeTimeoutA
import Fl4ProofsA64.P3.TcbInvokeSchedSelectA
import Fl4ProofsA64.P3.ScBindTopA
import Fl4ProofsA64.P3.Stage3TcbBufStepsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- A null-cap install is the deletion alone: neither the invoked slot nor the source slot matters. -/
theorem fl4InstallTcbCap_nullA (t : ObjRef) (κ κ' a b : CslotPtr) (n : Nat) :
    fl4InstallTcbCap (Z := Unit) t κ n (some (.nullCap, a)) = fl4InstallTcbCap t κ' n (some (.nullCap, b)) := by
  unfold fl4InstallTcbCap
  simp [NonDetE.unlessE]

/-- A valid FL4 fault handler is represented by its abstract cap, which is a valid spec handler. -/
theorem tcbHandlerA {c : capability.Cap} {y : Fl4SpecA64.Cap} (h : CapRelA c y)
    (hv : faults.valid_fault_handler c = ok true) : absCapA c = y ∧ validFaultHandler y := by
  have hn : ∀ p m a v, c ≠ .PageTable p m a v := by
    rintro p m a v rfl
    simp only [faults.valid_fault_handler] at hv
    cases ok_inj_ff hv
  have ey : absCapA c = y := by
    have e := h.2
    revert e
    unfold CapEqA
    split
    · exact absurd rfl (hn _ _ _ _)
    · exact id
  exact ⟨ey, ey ▸ (tcbValidFaultHandlerA c h.1).1 hv⟩

/-- `getScReleased` of an SC whose refills are non-empty when active. -/
private theorem tcbGetScReleasedA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hne : scActive x = true → x.scRefills ≠ []) :
    getScReleased (Z := Unit) p σ = ({(scReleased σ.curTime x, σ)}, False) := by
  have hr : scActive x = true → readScRefillReady (Z := Unit) p σ = some (refillReady σ.curTime (refillHd x)) := by
    intro ha
    show Option.bind (readRefillHead p σ) (fun h => Option.bind (Lookup.asks (fun s : State Unit => s.curTime) σ)
      (fun ct => Lookup.oreturn (refillReady ct h) σ)) = _
    rw [readRefillHead_eqA hk (hne ha)]; rfl
  have ha : readScActive (Z := Unit) p σ = some (scActive x) := by
    show Option.bind (readSchedContext p σ) (fun sc => Lookup.oreturn (scActive sc) σ) = _
    rw [readSchedContext_eqA hk]; rfl
  have e : readScReleased (Z := Unit) p σ = some (scReleased σ.curTime x) := by
    show Option.bind (readScActive p σ) (fun a => (if a then readScRefillReady p else Lookup.oreturn false) σ) = _
    rw [ha]
    cases h : scActive x
    · simp [scReleased, h, Lookup.oreturn]
    · simp [scReleased, h, hr h]
  simp [getScReleased, NonDet.getsThe, e, NonDet.assertOpt]; rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A successful `tcb::extra_with_length`: the extra cap exists, the length suffices and the slot is that one. -/
theorem tcbExtraAtA {th : TypedHeapA} {s : S} {excaps : List (Cap × CslotPtr)}
    {len buf slot x n : U64} {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hX : ExtraOKA th (L.mem s) extra excaps) {i : Usize} (hi : i.val < 3)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ i n = ok (.Ok x)) :
    i.val < excaps.length ∧ n ≤ len ∧ x = exAtA extra i.val := by
  have hidx : Aeneas.Std.Array.index_usize extra i = ok (exAtA extra i.val) := index_exAtA extra i hi
  have h3 : ¬ i ≥ 3#usize := by scalar_tac
  unfold tcb.extra_with_length tcb.extra at he
  simp only [h3, ↓reduceIte, hidx, bind_ok, obj.Slot.is_null] at he
  by_cases h0 : exAtA extra i.val = 0#u64
  · simp only [h0, decide_true, ↓reduceIte, bind_ok, error.truncated] at he
    cases ok_inj_ff he
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at he
  have hlt : i.val < excaps.length := Nat.lt_of_not_le fun c => h0 (hX.2.2 _ c hi)
  by_cases h : len ≥ n
  · rw [if_pos h] at he
    exact ⟨hlt, h, (core.result.Result.Ok.inj (ok_inj_ff he)).symm⟩
  · rw [if_neg h] at he
    simp only [error.truncated] at he
    cases ok_inj_ff he

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t src : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {info : msginfo.MessageInfo}

/-- **SetIPCBuffer with a zero address** (`TcbScopeA.setIpcBufZero`). -/
theorem JSyscallA.tcbSetIpcBufZero_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
    (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok 0#u64)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
      (some (Fl4SpecA64.dataToVref (0#u64).bv, none)))).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨hex, hn, -⟩ := tcbExtraAtA (st := st) hx (by simp) he
  have hl1 : 1 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) harg
  have g0 : args[0]? = some (0#u64 : U64).bv := by simpa using g0'
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetIPCBuffer) := by
    rw [hlbl, fl4_abi.label.TCBSetIPCBuffer]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .threadControlCaps (specPtr t) sl none none none none
    (some (Fl4SpecA64.dataToVref (0#u64).bv, none))) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) (hperf sl)
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  dsimp only
  unfold decodeSetIpcBuffer
  have ha : ¬ args.length = 0 := by omega
  obtain ⟨y, ys, rfl⟩ : ∃ y ys, excaps = y :: ys := by
    cases excaps with
    | nil => simp at hex
    | cons y ys => exact ⟨y, ys, rfl⟩
  have hx0 : ¬ (y :: ys).length = 0 := by simp
  have hz : Fl4SpecA64.dataToVref (0#u64 : U64).bv = 0 := rfl
  simp only [ha, hx0, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, g0, List.getElem?_cons_zero]
  dsimp only [Fl4SpecA64.the, Option.getD_some]
  simp only [hz, ↓reduceIte, ndE_pure_bindA]
  rfl

/-- **SetTimeoutEndpoint with a null handler** (`TcbScopeA.setTimeoutNull`). -/
theorem JSyscallA.tcbSetTimeoutNull_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {κsrc : CslotPtr}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 0#u64 = ok (.Ok src))
    (hnullh : capA st s src = .Null)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : ∀ κs : CslotPtr, (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none
      (some (.nullCap, κsrc)) none none none)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨hex, -, es⟩ := tcbExtraAtA (st := st) hx (by simp) he
  simp only [UScalar.ofNatCore_val_eq] at hex es
  match excaps, hx, hex with
  | y0 :: ys, hx, _ =>
    have f := srcOK_factsA J.j.1.place (hx.2.1 0 (by simp))
    have c0 := f.2.2.2.1
    rw [capAtA_eq (st := st)] at c0
    simp only [List.getElem_cons_zero] at c0
    rw [← es, hnullh] at c0
    have ey : y0.1 = .nullCap := (show absCapA .Null = y0.1 from c0.2).symm
    have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetTimeoutEndpoint) := by
      rw [hlbl, fl4_abi.label.TCBSetTimeoutEndpoint]; rfl
    obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
    have hp : (.ok [], σ') ∈ ((fl4InvokeTcb (Z := Unit) (.threadControlCaps (specPtr t) sl none
        (some (.nullCap, y0.2)) none none none)).run σ1).1 := by
      have h := hperf sl
      simp only [fl4InvokeTcb] at h ⊢
      rwa [fl4InstallTcbCap_nullA (specPtr t) sl sl κsrc y0.2 4] at h
    refine InvSpecA.ofTcbNil (i := .threadControlCaps (specPtr t) sl none (some (.nullCap, y0.2)) none none none)
      ?_ hsp (by cases blk <;> cases call <;> cases don <;> rfl) hp
    rw [ec]
    refine tcbDec_genA hl rfl hg fun h => ?_
    unfold decodeTcbInvocation
    rw [h]
    dsimp only
    have hv : validFaultHandler y0.1 := Or.inr ey.symm
    unfold decodeSetTimeoutEp
    have hck : (checkHandlerEp (Z := Unit) 1 y0).run σ = ({(.ok y0, σ)}, False) := by
      unfold checkHandlerEp
      simp only [hv, NonDetE.unlessE, not_true_eq_false, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
      rfl
    have hl1 : ¬ (y0 :: ys).length < 1 := by simp
    simp only [hl1, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, List.getElem?_cons_zero]
    rw [run_bind_okA (show (checkHandlerEp (Z := Unit) 1 (Fl4SpecA64.the (some y0))).run σ = ({(.ok y0, σ)}, False)
      from hck)]
    have ep : y0 = (.nullCap, y0.2) := Prod.ext ey rfl
    rw [← ep]
    rfl

/-- **SetTimeoutEndpoint with an endpoint handler** (`TcbScopeA.setTimeoutNonNull`). -/
theorem JSyscallA.tcbSetTimeoutNonNull_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {κs κsrc : CslotPtr}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 0#u64 = ok (.Ok src))
    (hValid : faults.valid_fault_handler (capA st s src) = ok true)
    (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none
      (some (absCapA (capA st s src), κsrc)) none none none)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨hex, -, es⟩ := tcbExtraAtA (st := st) hx (by simp) he
  simp only [UScalar.ofNatCore_val_eq] at hex es
  have eκ : κs = sl := cslotAddrA_inj J.j.1.place hAκ hab (hκ.trans hsl)
  subst eκ
  match excaps, hx, hex with
  | y0 :: ys, hx, _ =>
    have f := srcOK_factsA J.j.1.place (hx.2.1 0 (by simp))
    obtain ⟨-, -, hx0, c0, ps, hth, hy1⟩ := f
    rw [capAtA_eq (st := st)] at c0
    simp only [List.getElem_cons_zero] at c0 hx0 hth hy1
    rw [← es] at c0 hx0
    obtain ⟨ey, hv⟩ := tcbHandlerA c0 hValid
    have eκs : κsrc = y0.2 :=
      cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hy1, Or.inl hth⟩ (hκsrc.trans hx0)
    rw [ey, eκs] at hperf
    have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetTimeoutEndpoint) := by
      rw [hlbl, fl4_abi.label.TCBSetTimeoutEndpoint]; rfl
    obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
    refine InvSpecA.ofTcbNil (i := .threadControlCaps (specPtr t) κs none (some y0) none none none)
      ?_ hsp (by cases blk <;> cases call <;> cases don <;> rfl) hperf
    rw [ec]
    refine tcbDec_genA hl rfl hg fun h => ?_
    unfold decodeTcbInvocation
    rw [h]
    dsimp only
    unfold decodeSetTimeoutEp
    have hck : (checkHandlerEp (Z := Unit) 1 y0).run σ = ({(.ok y0, σ)}, False) := by
      unfold checkHandlerEp
      simp only [hv, NonDetE.unlessE, not_true_eq_false, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA]
      rfl
    have hl1 : ¬ (y0 :: ys).length < 1 := by simp
    simp only [hl1, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, List.getElem?_cons_zero]
    rw [run_bind_okA (show (checkHandlerEp (Z := Unit) 1 (Fl4SpecA64.the (some y0))).run σ = ({(.ok y0, σ)}, False)
      from hck)]
    rfl

theorem nonDetE_assocBufA {σ ε α β γ : Type}
    (m : Fl4Spec.NonDetE σ ε α) (f : α → Fl4Spec.NonDetE σ ε β) (g : β → Fl4Spec.NonDetE σ ε γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change ((m >>= f) >>= g).run s = (m >>= fun a => f a >>= g).run s
  simp only [ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk, Fl4Spec.NonDet.bind, Fl4Spec.NonDet.pure]
  apply Prod.ext
  · ext ⟨r, s'⟩; constructor
    · rintro ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hg⟩
      cases a with
      | error e =>
        simp only [Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact ⟨(.error e, s1), ha, hg⟩
      | ok x => exact ⟨(.ok x, s0), ha, ⟨(b, s1), hb, hg⟩⟩
    · rintro ⟨⟨a, s0⟩, ha, hfg⟩
      cases a with
      | error e => exact ⟨(.error e, s0), ⟨(.error e, s0), ha, Set.mem_singleton _⟩, hfg⟩
      | ok x =>
        rcases hfg with ⟨⟨b, s1⟩, hb, hg⟩
        exact ⟨(b, s1), ⟨(.ok x, s0), ha, hb⟩, hg⟩
  · apply propext; constructor
    · rintro ((hm | ⟨⟨a, s0⟩, ha, hf⟩) | ⟨⟨b, s1⟩, ⟨⟨a, s0⟩, ha, hb⟩, hg⟩)
      · exact Or.inl hm
      · cases a with
        | error e => exact False.elim hf
        | ok x => exact Or.inr ⟨(.ok x, s0), ha, Or.inl hf⟩
      · cases a with
        | error e =>
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact False.elim hg
        | ok x => exact Or.inr ⟨(.ok x, s0), ha, Or.inr ⟨(b, s1), hb, hg⟩⟩
    · rintro (hm | ⟨⟨a, s0⟩, ha, hfg⟩)
      · exact Or.inl (Or.inl hm)
      · cases a with
        | error e => exact False.elim hfg
        | ok x =>
          rcases hfg with hf | ⟨⟨b, s1⟩, hb, hg⟩
          · exact Or.inl (Or.inr ⟨(.ok x, s0), ha, hf⟩)
          · exact Or.inr ⟨(b, s1), ⟨(.ok x, s0), ha, hb⟩, hg⟩

/-- **The spec's `derive_cap` of a Frame cap** is the unmapped copy of it. -/
theorem deriveFrameSpecA (σ : State Unit) (sl : CslotPtr) (ptr rights asid va : U64) (size : capability.FrameSize)
    (mp ep : Bool) :
    (deriveCap (Z := Unit) sl (absCapA (.Frame ptr size rights false mp ep asid va))).run σ =
      ({(.ok (absCapA (.Frame ptr size rights false false false 0#u64 0#u64)), σ)}, False) := by
  cases ep <;> simp [absCapA, absFrameE, deriveCap, archDeriveCap, ExtArchCap.deriveWith, mapDataA] <;> rfl

set_option maxHeartbeats 1600000 in
/-- **SetIPCBuffer with a non-zero address and a Frame source** (`TcbScopeA.setIpcBuf`). -/
theorem JSyscallA.tcbSetIpcBuf_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {κs κsrc : CslotPtr} {baddr ptr rights asid va : U64} {size : capability.FrameSize} {mp ep : Bool}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
    (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok baddr) (hbn : baddr ≠ 0#u64)
    (hbal : baddr.val % 1024 = 0)
    (hsrcF : capA st s src = .Frame ptr size rights false mp ep asid va)
    (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none none none
      (some (Fl4SpecA64.dataToVref baddr.bv,
        some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), κsrc))))).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨hex, hlen1, es⟩ := tcbExtraAtA (st := st) hx (by simp) he
  simp only [UScalar.ofNatCore_val_eq] at hex es
  have eκ : κs = sl := cslotAddrA_inj J.j.1.place hAκ hab (hκ.trans hsl)
  subst eκ
  have hl1 : 1 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) harg
  have g0 : args[0]? = some baddr.bv := by simpa using g0'
  match excaps, hx, hex with
  | y0 :: ys, hx, _ =>
    have f := srcOK_factsA J.j.1.place (hx.2.1 0 (by simp))
    obtain ⟨-, -, hx0, c0, ps, hth, hy1⟩ := f
    rw [capAtA_eq (st := st)] at c0
    simp only [List.getElem_cons_zero] at c0 hx0 hth hy1
    rw [← es] at c0 hx0
    rw [hsrcF] at c0
    have ey : absCapA (.Frame ptr size rights false mp ep asid va) = y0.1 :=
      CapEqA.eq_abs c0.2 (fun _ _ _ h => by cases h)
    have eκs : κsrc = y0.2 :=
      cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hy1, Or.inl hth⟩ (hκsrc.trans hx0)
    rw [eκs] at hperf
    have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetIPCBuffer) := by
      rw [hlbl, fl4_abi.label.TCBSetIPCBuffer]; rfl
    obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
    refine InvSpecA.ofTcbNil (i := .threadControlCaps (specPtr t) κs none none none none
      (some (Fl4SpecA64.dataToVref baddr.bv,
        some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), y0.2)))) ?_ hsp
      (by cases blk <;> cases call <;> cases don <;> rfl) hperf
    rw [ec]
    refine tcbDec_genA hl rfl hg fun h => ?_
    unfold decodeTcbInvocation
    rw [h]
    dsimp only
    unfold decodeSetIpcBuffer
    have ha : ¬ args.length = 0 := by omega
    have hx0' : ¬ (y0 :: ys).length = 0 := by simp
    have hz : ¬ Fl4SpecA64.dataToVref baddr.bv = 0 := fun h0 => hbn (UScalar.eq_of_val_eq (by
      have := congrArg BitVec.toNat h0
      simpa [Fl4SpecA64.dataToVref] using this))
    have hder := deriveFrameSpecA σ y0.2 ptr rights asid va size mp ep
    rw [ey] at hder
    have hchk : (checkValidIpcBuffer (Z := Unit) (Fl4SpecA64.dataToVref baddr.bv)
        (absCapA (.Frame ptr size rights false false false 0#u64 0#u64))).run σ = ({(.ok (), σ)}, False) := by
      show (checkValidIpcBuffer (Z := Unit) baddr.bv _).run σ = _
      rw [tcbBufferCheck_specA]
      simp [bufAligned_ofModA baddr hbal]
    simp only [ha, hx0', NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, g0, List.getElem?_cons_zero]
    dsimp only [Fl4SpecA64.the, Option.getD_some]
    simp only [hz, ↓reduceIte, ndE_pure_bindA]
    simp only [nonDetE_assocBufA]
    rw [run_bind_okA hder, run_bind_okA hchk]
    simp only [ndE_pure_bindA]
    rfl

/-- `decode_update_sc` of an accepted `sched_params_sc`: the SC change it decodes (`none` when the SC is kept,
`some none` for a detach, `some (some sc)` for a bind). -/
theorem JSyscallA.tcbUpdateScA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {scSlot v : U64} {y : Cap} (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t)
    (hOS : scSlot ≠ 0#u64 → scSlot ∈ OS) (hnz : scSlot ≠ 0#u64) (hy : CapRelA (capA st s scSlot) y)
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) :
    (decodeUpdateSc (Z := Unit) (.threadCap (specPtr t)) sl y).run σ =
      ({(.ok (scUpdC (L.mem s (scA t)) v), σ)}, False) := by
  have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  obtain ⟨u, hk, hks⟩ := J.sr.sch.tcb t htT
  have hold : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
  have hbl := Sched.bind_isBlockedA (st := st) (J.stEqA _ htT u hk)
  have hcur : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  have htcb : (Fl4Spec.NonDetE.liftE (getTcbObjRef Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)) :
      Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok u.tcbSchedContext, σ)}, False) :=
    run_liftEA (threadGet_eqSc Fl4SpecA64.Tcb.tcbSchedContext hk)
  have hcapA : obj.Slot.cap st scSlot s = ok (capA st s scSlot) := capA_eq (st := st) s scSlot
  by_cases h0 : capA st s scSlot = .Null
  · have ey : y = .nullCap := by
      have e := hy.2
      rw [h0] at e
      exact e.symm
    subst ey
    have hne : t ≠ L.curW s := fun hc => by
      rw [tcbSchedParamsSc_nullA (h0 ▸ hcapA), if_pos hc] at hsc
      cases ok_inj_ff hsc
    rw [tcbSchedParamsSc_nullA (h0 ▸ hcapA), if_neg hne] at hsc
    have v0 : v = 0#u64 := (core.result.Result.Ok.inj (ok_inj_ff hsc)).symm
    subst v0
    have hct : (Fl4Spec.NonDetE.liftE (Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) :
        Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok σ.curThread, σ)}, False) := run_liftEA rfl
    unfold decodeUpdateSc
    simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindA, show objRefOf (.threadCap (specPtr t)) = specPtr t from rfl]
    rw [run_bind_okA htcb]
    try dsimp only
    rw [run_bind_okA hct]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (specPtr t = σ.curThread)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) = pure () from
      if_neg (by rw [hcur]; exact fun c => hne (specPtr_inj c)), ndE_pure_bindA]
    by_cases ho : L.mem s (scA t) = 0#u64
    · have hn : u.tcbSchedContext = none := by rw [hks, ho, optScA, if_pos rfl]
      simp only [ndE_pure_bindA, hn, ne_eq, not_true_eq_false, ↓reduceIte, scUpdC, ho]
      rfl
    · have hn : u.tcbSchedContext ≠ none := by rw [hks, optScA, if_neg ho]; exact fun h => by cases h
      simp only [ndE_pure_bindA, ne_eq, hn, not_false_eq_true, ↓reduceIte, scUpdC, ho]
      rfl
  by_cases hS : ∃ p b, capA st s scSlot = .SchedContext p b
  swap
  · have hk' : ∀ p b, capA st s scSlot ≠ .SchedContext p b := fun p b c => hS ⟨p, b, c⟩
    rw [tcbSchedParamsSc_badCapA hcapA h0 hk'] at hsc
    cases ok_inj_ff hsc
  obtain ⟨p, b, hq⟩ := hS
  have hxO := hOS hnz
  have hH : H p = some (.sc b.val) := (J.capTy _ hxO).2.2.2.1 p b hq
  have hp : p ∈ Z.C := by rw [← J.scs]; exact ⟨_, hH⟩
  have hni : specPtr p ≠ m.idleScOf m.curCore := (J.toJStage3A.toTA J.sact J.noSwitch).ciSc _ hxO p b hq
  have hname : scNameA m p = specPtr p := by unfold scNameA; exact if_neg hni
  have hren : scRenA m p = specPtr p := by unfold scRenA; exact if_neg hni
  obtain ⟨z, k, hz, hzr⟩ := J.sr.scr.sc p hp
  have hrel := Sched.bind_scReleasedA J.sr.toSchedSRN hp hz
  rw [hname] at hz
  have hgr := tcbGetScReleasedA hz (J.sr.inv.ne hz)
  have ey : y = .schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits) := by
    have e := hy.2
    rw [hq] at e
    exact e.symm
  subst ey
  rw [tcbSchedParamsSc_contextA (show obj.Slot.cap st scSlot s = ok (.SchedContext p b) by rw [hcapA, hq])
    hold] at hsc
  have rel : (do
      let blocked ← sched.is_blocked st s t
      if blocked then
        let released ← sporadic.sc_released st s p
        if released then ok (.Ok p) else error.illegal obj.Sc
      else ok (.Ok p)) = ok (core.result.Result.Ok v) →
      v = p ∧ ¬ (ipcQueuedThreadState u.tcbState = true ∧ ¬ scReleased σ.curTime z = true) := by
    intro h
    rw [hbl, bind_ok] at h
    cases hb : ipcQueuedThreadState u.tcbState
    · rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      exact ⟨(core.result.Result.Ok.inj (ok_inj_ff h)).symm, fun c => Bool.false_ne_true c.1⟩
    · rw [hb] at h
      simp only [ite_true] at h
      rw [hrel, bind_ok] at h
      cases hrl : scReleased σ.curTime z
      · rw [hrl] at h
        simp only [Bool.false_eq_true, ite_false, error.illegal] at h
        cases ok_inj_ff h
      · rw [hrl] at h
        simp only [ite_true] at h
        exact ⟨(core.result.Result.Ok.inj (ok_inj_ff h)).symm, fun c => c.2 rfl⟩
  have hvp : v = p ∧ ¬ (ipcQueuedThreadState u.tcbState = true ∧ ¬ scReleased σ.curTime z = true) ∧
      (L.mem s (scA t) = p ∨ (L.mem s (scA t) = 0#u64 ∧ z.scTcb = none)) := by
    by_cases h1 : L.mem s (scA t) = p
    · rw [if_pos h1] at hsc
      exact ⟨(rel hsc).1, (rel hsc).2, Or.inl h1⟩
    rw [if_neg h1] at hsc
    by_cases h2 : L.mem s (scA t) = 0#u64
    · rw [if_pos h2, show obj.Sc.tcb st p s = ok (L.mem s (scTcbA p)) from eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s p),
        bind_ok] at hsc
      split at hsc
      · rename_i hb0
        exact ⟨(rel hsc).1, (rel hsc).2, Or.inr ⟨h2, by rw [hzr.tcb, ← scTcbA_eqSc, hb0, optRefS_zero]⟩⟩
      · simp only [error.illegal] at hsc
        cases ok_inj_ff hsc
    · rw [if_neg h2] at hsc
      simp only [error.illegal] at hsc
      cases ok_inj_ff hsc
  obtain ⟨vp, hB, hch⟩ := hvp
  subst vp
  have hsct : getScObjRef (Z := Unit) Fl4SpecA64.SchedContext.scTcb (specPtr v) σ = ({(z.scTcb, σ)}, False) := by
    unfold getScObjRef
    rw [nd_bind_oneSc (Sched.getSchedContext_eqA hz)]
    rfl
  have hibk : isBlocked (Z := Unit) (specPtr t) σ = ({(ipcQueuedThreadState u.tcbState, σ)}, False) := by
    have h : getThreadState (Z := Unit) (specPtr t) σ = ({(u.tcbState, σ)}, False) := threadGet_eqSc _ hk
    unfold isBlocked Fl4Spec.NonDet.liftM
    show (getThreadState (Z := Unit) (specPtr t) >>= fun x => pure (ipcQueuedThreadState x)) σ = _
    rw [nd_bind_oneSc h]
    rfl
  have hst : (Fl4Spec.NonDetE.liftE (getScObjRef Fl4SpecA64.SchedContext.scTcb (specPtr v)) :
      Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok z.scTcb, σ)}, False) := run_liftEA hsct
  have hib : (Fl4Spec.NonDetE.liftE (isBlocked (specPtr t)) : Fl4SpecA64.SEMonad Unit _).run σ =
      ({(.ok (ipcQueuedThreadState u.tcbState), σ)}, False) := run_liftEA hibk
  have hgr' : (Fl4Spec.NonDetE.liftE (getScReleased (specPtr v)) : Fl4SpecA64.SEMonad Unit _).run σ =
      ({(.ok (scReleased σ.curTime z), σ)}, False) := run_liftEA hgr
  have hv0 : v ≠ 0#u64 := J.scNZ v hp
  unfold decodeUpdateSc
  simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindA, show objRefOf (.threadCap (specPtr t)) = specPtr t from rfl]
  rw [run_bind_okA htcb]
  try dsimp only
  dsimp only [objRefOf]
  rw [run_bind_okA hst]
  rcases hch with h1 | ⟨h2, hzn⟩
  · have hsome : u.tcbSchedContext = some (specPtr v) := by
      rw [hks, h1, optScA, if_neg hv0, hren]
    simp only [NonDetE.whenE, hsome, ne_eq, not_true_eq_false, false_and, ↓reduceIte, ndE_pure_bindA]
    rw [run_bind_okA hib, run_bind_okA hgr']
    simp only [hB, ↓reduceIte, ndE_pure_bindA, scUpdC, h1]
    rfl
  · have hnone : u.tcbSchedContext = none := by rw [hks, h2, optScA, if_pos rfl]
    simp only [NonDetE.whenE, hnone, hzn, ne_eq, not_true_eq_false, or_self, and_false, ↓reduceIte, ndE_pure_bindA]
    rw [run_bind_okA hib, run_bind_okA hgr']
    simp only [hB, ↓reduceIte, ndE_pure_bindA, scUpdC, h2, hv0.symm, hv0, ne_eq, reduceCtorEq, not_false_eq_true]
    rfl

/-- **The spec decode of SetSchedParams with an unchanged SC**, up to the fault handler's check. -/
theorem JSyscallA.tcbSspDecodeA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {authSlot scSlot fhSlot mcp prio auth v : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok authSlot))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok scSlot))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok fhSlot))
    (hmcp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok mcp)
    (hprio : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok prio)
    (harg : authSlot ∈ OS) (hac : capA st s authSlot = .Thread auth)
    (hle1 : ¬ L.mem s (mcpA auth) < mcp) (hle2 : ¬ L.mem s (mcpA auth) < prio)
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) :
    ∃ y : Cap × CslotPtr, CapRelA (capA st s fhSlot) y.1 ∧ fhSlot = cslotAddrA y.2 ∧ AbsSlotA Z.th y.2 ∧
      (validFaultHandler y.1 →
        (decodeSetSchedParams (Z := Unit) args (.threadCap (specPtr t)) sl excaps).run σ =
          ({(.ok (.threadControlSched (specPtr t) sl (some y) (some (BitVec.ofNat 8 mcp.val, specPtr auth))
            (some (BitVec.ofNat 8 prio.val, specPtr auth)) (scUpdC (L.mem s (scA t)) v)), σ)}, False)) := by
  have hP := J.j.1.place
  obtain ⟨-, hn, es0⟩ := tcbExtraAtA (st := st) hx (by simp) he0
  obtain ⟨-, -, es1⟩ := tcbExtraAtA (st := st) hx (by simp) he1
  obtain ⟨hex, -, es2⟩ := tcbExtraAtA (st := st) hx (by simp) he2
  simp only [UScalar.ofNatCore_val_eq] at hex es0 es1 es2
  have hl2 : 2 ≤ len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hmcp
  obtain ⟨-, g1'⟩ := tcbArgA B hlnI (i := 1#u64) (by simp; omega) hprio
  have g0 : args[0]? = some mcp.bv := by simpa using g0'
  have g1 : args[1]? = some prio.bv := by simpa using g1'
  have haT : auth ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy harg).1.2.2.2.2.2 auth hac
  have chk : ∀ p : U64, ¬ L.mem s (mcpA auth) < p →
      (checkPrio (Z := Unit) p.bv (specPtr auth)).run σ = ({(.ok (), σ)}, False) := by
    intro p hle
    obtain ⟨z, hz, hw, -⟩ := J.mcp auth haT
    have hnot : ¬ p.bv > ucast 64 z.tcbMcpriority := by
      have h1 : p.val ≤ z.tcbMcpriority.toNat := by rw [← hw]; exact Nat.le_of_not_lt hle
      have h2 : (ucast 64 z.tcbMcpriority).toNat = z.tcbMcpriority.toNat := by
        have := z.tcbMcpriority.isLt
        simp only [ucast, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by omega)
      rw [GT.gt, BitVec.lt_def, h2]
      exact Nat.not_lt.2 h1
    unfold checkPrio
    rw [run_bind_okA (run_liftEA (threadGet_eqSc Tcb.tcbMcpriority hz))]
    simp only [NonDetE.whenE, hnot, ↓reduceIte]
    rfl
  have eu : ∀ p : U64, ucast 8 p.bv = BitVec.ofNat 8 p.val := by
    intro p
    apply BitVec.eq_of_toNat_eq
    simp [ucast]
  match excaps, hx, hex with
  | y0 :: y1 :: y2 :: ys, hx, _ =>
    have s0 := srcOK_factsA hP (hx.2.1 0 (by simp))
    have s1 := srcOK_factsA hP (hx.2.1 1 (by simp))
    obtain ⟨-, -, hx2, c2, ps, hth, hy1⟩ := srcOK_factsA hP (hx.2.1 2 (by simp))
    have c0 := s0.2.2.2.1
    have c1 := s1.2.2.2.1
    have n1 := s1.1
    rw [capAtA_eq (st := st)] at c0 c1 c2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at c0 c1 c2 n1 hx2 hth hy1
    rw [← es0, hac] at c0
    rw [← es1] at c1 n1
    rw [← es2] at c2 hx2
    have ey0 : y0.1 = .threadCap (specPtr auth) := (show absCapA (.Thread auth) = y0.1 from c0.2).symm
    have hmem : scSlot ∈ extra.val := by
      have hl : extra.val.length = 3 := by simpa using extra.property
      have : exAtA extra 1 = extra.val[1]'(by omega) := by
        simp [exAtA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < extra.val.length by omega)]
      rw [es1, this]; exact List.getElem_mem _
    have U := J.tcbUpdateScA (sl := sl) (y := y1.1) hslot hcap (fun h => hext _ hmem h) n1 c1 hsc
    refine ⟨y2, c2, hx2, ⟨ps, hy1, Or.inl hth⟩, fun hv => ?_⟩
    have ha : ¬ args.length < 2 := by omega
    have h3 : ¬ (y0 :: y1 :: y2 :: ys).length < 3 := by simp
    unfold decodeSetSchedParams
    simp only [ha, h3, NonDetE.whenE, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, g0, g1,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    dsimp only [Fl4SpecA64.the, Option.getD_some]
    rw [ey0]
    dsimp only
    rw [run_bind_okA (chk mcp hle1), run_bind_okA (chk prio hle2), run_bind_okA U]
    unfold checkHandlerEp
    simp only [hv, NonDetE.unlessE, not_true_eq_false, ↓reduceIte, NonDetE.returnOk, ndE_pure_bindA, eu]
    rfl

/-- **SetSchedParams with a null handler** (`TcbScopeA.setSchedParamsNull`). -/
theorem JSyscallA.tcbSspNull_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {authSlot scSlot fhSlot mcp prio auth v : U64} {κs κsrc : CslotPtr}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetSchedParams)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok authSlot))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok scSlot))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok fhSlot))
    (hmcp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok mcp)
    (hprio : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok prio)
    (harg : authSlot ∈ OS) (hac : capA st s authSlot = .Thread auth)
    (hle1 : ¬ L.mem s (mcpA auth) < mcp) (hle2 : ¬ L.mem s (mcpA auth) < prio)
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v)) (hold : obj.Tcb.sc st t s = ok v)
    (hfh : capA st s fhSlot = .Null)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs (some (.nullCap, κsrc))
      (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth)) none)).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨y, cy, -, -, hdec⟩ := J.tcbSspDecodeA (sl := sl) hslot hcap hx B hlnI hext he0 he1 he2 hmcp hprio harg hac
    hle1 hle2 hsc
  have hsame : scUpdC (L.mem s (scA t)) v = none := by
    have e : L.mem s (scA t) = v := ok_inj_ff ((eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)).symm.trans hold)
    unfold scUpdC; rw [if_pos e]
  rw [hsame] at hdec
  rw [hfh] at cy
  have ey : y.1 = .nullCap := (show absCapA .Null = y.1 from cy.2).symm
  have ep : y = (.nullCap, y.2) := Prod.ext ey rfl
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetSchedParams) := by
    rw [hlbl, fl4_abi.label.TCBSetSchedParams]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  have hp : (.ok [], σ') ∈ ((fl4InvokeTcb (Z := Unit) (.threadControlSched (specPtr t) sl (some y)
      (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth)) none)).run σ1).1 := by
    rw [ep]
    simp only [fl4InvokeTcb] at hperf ⊢
    rwa [fl4InstallTcbCap_nullA (specPtr t) κs sl κsrc y.2 3] at hperf
  refine InvSpecA.ofTcbNil (i := .threadControlSched (specPtr t) sl (some y)
    (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth)) none) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hp
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  exact hdec (Or.inr ey.symm)

/-- **SetSchedParams with an endpoint handler** (`TcbScopeA.setSchedParamsEp`). -/
theorem JSyscallA.tcbSspEp_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {authSlot scSlot fhSlot mcp prio auth v : U64} {κs κsrc : CslotPtr}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetSchedParams)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok authSlot))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok scSlot))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok fhSlot))
    (hmcp : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok mcp)
    (hprio : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok prio)
    (harg : authSlot ∈ OS) (hac : capA st s authSlot = .Thread auth)
    (hle1 : ¬ L.mem s (mcpA auth) < mcp) (hle2 : ¬ L.mem s (mcpA auth) < prio)
    (hsc : tcb.sched_params_sc st s t scSlot = ok (.Ok v))
    (hValid : faults.valid_fault_handler (capA st s fhSlot) = ok true)
    (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = fhSlot)
    {σ1 : State Unit} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : (.ok [], σ') ∈ ((fl4InvokeTcb (.threadControlSched (specPtr t) κs
      (some (absCapA (capA st s fhSlot), κsrc))
      (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth))
      (scUpdC (L.mem s (scA t)) v))).run σ1).1)
    (cptr : CapRef) :
    InvSpecA call blk don true mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  obtain ⟨y, cy, hys, hya, hdec⟩ := J.tcbSspDecodeA (sl := sl) hslot hcap hx B hlnI hext he0 he1 he2 hmcp hprio harg
    hac hle1 hle2 hsc
  obtain ⟨ey, hv⟩ := tcbHandlerA cy hValid
  have eκ : κs = sl := cslotAddrA_inj J.j.1.place hAκ hab (hκ.trans hsl)
  have eκs : κsrc = y.2 := cslotAddrA_inj J.j.1.place hAsrc hya (hκsrc.trans hys)
  rw [ey, eκ, eκs] at hperf
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetSchedParams) := by
    rw [hlbl, fl4_abi.label.TCBSetSchedParams]; rfl
  obtain ⟨hl, hg⟩ := tcbLabel_genA hlab e
  refine InvSpecA.ofTcbNil (i := .threadControlSched (specPtr t) sl (some y)
    (some (BitVec.ofNat 8 mcp.val, specPtr auth)) (some (BitVec.ofNat 8 prio.val, specPtr auth))
    (scUpdC (L.mem s (scA t)) v)) ?_ hsp
    (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  refine tcbDec_genA hl rfl hg fun h => ?_
  unfold decodeTcbInvocation
  rw [h]
  exact hdec hv

end

end

end Fl4ProofsA64.P3
