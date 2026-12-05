/-
P3 (aarch64, A64-P4 `tcbcfg`, CP2): **`InvSpecA` for SetSpace** (`TcbScopeA.setSpace`).

The spec decode of the actual thread cap, label, message words and three extra caps (fault handler, CSpace root, VSpace
root) is `fl4DecodeSetSpace`'s: the invocation the arm's `Out` performs. The roots' derivation is `deriveRoots_valA`
(native or Stage-2 branch of `fl4DecodeSetSpace`), the fault handler's validity `tcbHandlerA`.

Named premises: those of `JSyscallA.setSpaceA`. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcb3A
import Fl4ProofsA64.P3.Stage3InvSpecTcbPerfA
import Fl4ProofsA64.P3.Stage3DecErrTcbValA
import Fl4ProofsA64.P3.Stage3PinVsA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical Fl4ProofsA64.P3.ReplyErr

noncomputable section

/-- The spec decode of a thread cap under the SetSpace label. -/
theorem tcbDec_spaceA {call : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {p : ObjRef} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ : State Unit} {i : TcbInvocation}
    (hl : fl4LabelOf label = .spec (.genInvocationLabel .tcbSetSpace))
    (h : (fl4DecodeSetSpace (Z := Unit) args (.threadCap p) sl excaps).run σ = ({(.ok i, σ)}, False)) :
    (.ok (Fl4Invocation.invokeTCB i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl (.threadCap p) excaps buffer).run σ).1 := by
  have e : fl4DecodeInvocation (Z := Unit) call false label args cptr sl (.threadCap p) excaps buffer =
      fl4DecodeTcbInvocation (fl4LabelOf label) args (.threadCap p) sl excaps buffer := rfl
  rw [e, hl]
  show (.ok (Fl4Invocation.invokeTCB i), σ) ∈
    ((Fl4Spec.NonDetE.liftME Fl4Invocation.invokeTCB (fl4DecodeSetSpace (Z := Unit) args (.threadCap p) sl excaps)).run σ).1
  rw [run_liftME_okA h]
  exact Set.mem_singleton _

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {s : S} {σ : Fl4SpecA64.State Unit} {th : TypedHeapA}

/-- `derive_roots` of an accepted SetSpace against the root decode the spec runs, with the derived caps
(`roots_corrA`'s twin over `deriveRoots_valA`). -/
theorem roots_valA {OS : Set U64} {G : List (List U64)} (F : FinStA st th OS G s σ) {t : U64}
    (ht : th t = some .tcb) {cdata vdata : U64} {cs vs : obj.Slot} {sl sl1 slot : Fl4SpecA64.CslotPtr}
    {y y1 : Fl4SpecA64.Cap} {rest : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (hcr : CapRelA (capA st s cs) y) (hcr1 : CapRelA (capA st s vs) y1)
    (hnc : isUtA (capA st s cs) = true → NoChildrenRelA (st := st) s σ cs sl)
    (hnc1 : isUtA (capA st s vs) = true → NoChildrenRelA (st := st) s σ vs sl1)
    {c v : capability.Cap} (h : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (c, v)))
    (args : List Fl4SpecA64.Data) (P : Fl4SpecA64.Cap → Bool)
    (hP : (P = fun v => isValidVtableRoot v || fl4MappedStage2Root v) ∨
      (P = isValidVtableRoot ∧ fl4MappedStage2Root y1 = false)) :
    ∃ zc zv, CapEqA c zc ∧ CapEqA v zv ∧ (cvProg P (cdata.bv :: vdata.bv :: args) (.threadCap (specPtr t)) slot
        ((y, sl) :: (y1, sl1) :: rest)).run σ =
      ({(.ok (.threadControlCaps (specPtr t) slot none none (some (zc, sl)) (some (zv, sl1)) none), σ)}, False) := by
  refine deriveRoots_valA F ht hcr hcr1 hnc hnc1 P (fun c z _ hw he hd => ?_) h
  rw [vtP_extA hw he]
  rcases hP with rfl | ⟨rfl, hs⟩
  · rfl
  have : fl4MappedStage2Root z = false := by
    cases hz : fl4MappedStage2Root z with
    | false => rfl
    | true => rw [stage2_deriveA hd hz] at hs; exact absurd hs (by simp)
  rw [this, Bool.or_false]

end

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {info : msginfo.MessageInfo}

set_option maxHeartbeats 16000000 in
/-- **SetSpace** (`TcbScopeA.setSpace`). -/
theorem JSyscallA.tcbSetSpace_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {fs cs vs cdata vdata : U64} {ccap vcap : capability.Cap} {κs κfs κcs κvs : CslotPtr}
    {p r gs g gs' g' : U64}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetSpace)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok fs))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok cs))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok vs))
    (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
    (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
    (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
    (hfhv : faults.valid_fault_handler (capA st s fs) = ok true)
    (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
    (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
    (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAf : AbsSlotA Z.th κfs) (hκf : cslotAddrA κfs = fs)
    (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
    (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs)
    {σ1 : State Unit} {done : Bool} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : TcbPerfA done σ' ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs (some (absCapA (capA st s fs), κfs))
      none (some (absCapA ccap, κcs)) (some (absCapA vcap, κvs)) none)).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  subst hccap
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have eκ : κs = sl := cslotAddrA_inj J.j.1.place hAκ hab (hκ.trans hsl)
  subst eκ
  have htT : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  obtain ⟨hex0, hl0, es0⟩ := tcbExtraAtA (st := st) hx (i := 0#usize) (by simp) he0
  obtain ⟨hex1, -, es1⟩ := tcbExtraAtA (st := st) hx (i := 1#usize) (by simp) he1
  obtain ⟨hex2, -, es2⟩ := tcbExtraAtA (st := st) hx (i := 2#usize) (by simp) he2
  simp only [UScalar.ofNatCore_val_eq] at hex0 hex1 hex2 es0 es1 es2
  obtain ⟨y0, y1, y2, ys, rfl⟩ : ∃ y0 y1 y2 ys, excaps = y0 :: y1 :: y2 :: ys := by
    match excaps, hex2 with
    | y0 :: y1 :: y2 :: ys, _ => exact ⟨y0, y1, y2, ys, rfl⟩
  obtain ⟨-, -, hx0, c0, ps0, hth0, hy0⟩ := srcOK_factsA J.j.1.place (hx.2.1 0 (by simp))
  obtain ⟨-, -, hx1, c1, ps1, hth1, hy1⟩ := srcOK_factsA J.j.1.place (hx.2.1 1 (by simp))
  obtain ⟨-, -, hx2, c2, ps2, hth2, hy2⟩ := srcOK_factsA J.j.1.place (hx.2.1 2 (by simp))
  rw [capAtA_eq (st := st)] at c0 c1 c2
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at c0 c1 c2 hx0 hx1 hx2 hth0 hth1 hth2 hy0 hy1 hy2
  rw [← es0] at c0 hx0
  rw [← es1] at c1 hx1
  rw [← es2] at c2 hx2
  have eκf : κfs = y0.2 := cslotAddrA_inj J.j.1.place hAf ⟨ps0, hy0, Or.inl hth0⟩ (hκf.trans hx0)
  have eκc : κcs = y1.2 := cslotAddrA_inj J.j.1.place hAc ⟨ps1, hy1, Or.inl hth1⟩ (hκc.trans hx1)
  have eκv : κvs = y2.2 := cslotAddrA_inj J.j.1.place hAv ⟨ps2, hy2, Or.inl hth2⟩ (hκv.trans hx2)
  have hl1 : 1 < len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hcd
  obtain ⟨-, g1'⟩ := tcbArgA B hlnI (i := 1#u64) (by simp; omega) hvd
  obtain ⟨cc, vv, rest, rfl⟩ : ∃ cc vv rest, args = cc :: vv :: rest := by
    match args, hal.symm ▸ hl1 with
    | cc :: vv :: rest, _ => exact ⟨cc, vv, rest, rfl⟩
  simp at g0' g1'
  subst g0' g1'
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbSetSpace) := by
    rw [hlbl, fl4_abi.label.TCBSetSpace]; rfl
  obtain ⟨hl, -⟩ := tcbLabel_genA hlab e
  obtain ⟨ey0, hv⟩ := tcbHandlerA c0 hfhv
  have hnc1 : isUtA (capA st s cs) = true → NoChildrenRelA (st := st) s σ cs y1.2 := fun h => by
    rw [hcc] at h; simp [isUtA] at h
  have hnc2 : isUtA (capA st s vs) = true → NoChildrenRelA (st := st) s σ vs y2.2 := fun h => by
    rw [hvc] at h
    rcases hvk with ⟨p', b, s', r', g'', gr, e'⟩ | ⟨p', r', g'', b, e'⟩ | ⟨p', m', a', e'⟩ |
      ⟨p', l, m', ad, v', e'⟩ | ⟨p', m', a', e'⟩ <;> (rw [e'] at h; simp [isUtA] at h)
  have hfh : (checkHandlerEp (Z := Unit) 1 y0).run σ = ({(.ok y0, σ)}, False) := by
    unfold checkHandlerEp
    rw [show Fl4Spec.NonDetE.unlessE (σ := State Unit) (validFaultHandler y0.1)
      (Fl4Spec.NonDetE.throwError (SyscallError.invalidCapability 1)) = pure () from if_pos hv]
    simp only [ndE_pure_bindD]
    rfl
  have hw : Fl4Spec.NonDetE.whenE (σ := State Unit)
      ((cdata.bv :: vdata.bv :: rest).length < 2 ∨ (y0 :: y1 :: y2 :: ys).length < 3)
      (Fl4Spec.NonDetE.throwError SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have e1 : (cdata.bv :: vdata.bv :: rest).take 2 = [cdata.bv, vdata.bv] := by simp
  have e2 : ((y0 :: y1 :: y2 :: ys).drop 1).take 2 = [(y1.1, y1.2), (y2.1, y2.2)] := by simp
  have e3 : (the (y0 :: y1 :: y2 :: ys)[2]?) = y2 := by simp [the]
  have e4 : (the (y0 :: y1 :: y2 :: ys)[0]?) = y0 := by simp [the]
  have hdecS : ∃ zc zv, CapEqA (.CNode p r gs' g') zc ∧ CapEqA vcap zv ∧
      (fl4DecodeSetSpace (Z := Unit) (cdata.bv :: vdata.bv :: rest) (.threadCap (specPtr t)) κs (y0 :: y1 :: y2 :: ys)).run σ =
        ({(.ok (.threadControlCaps (specPtr t) κs (some y0) none (some (zc, y1.2)) (some (zv, y2.2)) none), σ)},
          False) := by
    have F := J.finStA
    have ht : Z.th t = some .tcb := (J.j.1.thT t).2 htT
    unfold fl4DecodeSetSpace
    cases hq : fl4MappedStage2Root y2.1 with
    | true =>
      obtain ⟨zc, zv, hzc, hzv, hrun⟩ := roots_valA (σ := σ) (slot := κs) (rest := []) F ht c1 c2 hnc1 hnc2 hRoots []
        _ (Or.inl rfl)
      refine ⟨zc, zv, hzc, hzv, ?_⟩
      rw [if_pos (by rw [e3]; exact hq), hw, run_bind_okD (a := ()) (s' := σ) rfl, e1, e2, fl4CvSpace_progA,
        run_bind_okD hrun, e4, run_bind_okD hfh]
      rfl
    | false =>
      obtain ⟨zc, zv, hzc, hzv, hrun⟩ := roots_valA (σ := σ) (slot := κs) (rest := []) F ht c1 c2 hnc1 hnc2 hRoots []
        _ (Or.inr ⟨rfl, hq⟩)
      refine ⟨zc, zv, hzc, hzv, ?_⟩
      rw [if_neg (by rw [e3, hq]; simp)]
      unfold decodeSetSpace
      rw [hw, run_bind_okD (a := ()) (s' := σ) rfl, e1, e2, decodeCvSpace_progA, run_bind_okD hrun, e4,
        run_bind_okD (a := y0) (s' := σ) rfl, run_bind_okD hfh]
      rfl
  obtain ⟨zc, zv, hzc, hzv, hdecS⟩ := hdecS
  have ezc : absCapA (.CNode p r gs' g') = zc := CapEqA.eq_abs hzc (fun _ _ _ e => by cases e)
  have ezv : absCapA vcap = zv := by
    rcases hvk with ⟨p', b, s', r', g'', gr, e'⟩ | ⟨p', r', g'', b, e'⟩ | ⟨p', m', a', e'⟩ |
      ⟨p', l, m', ad, v', e'⟩ | ⟨p', m', a', e'⟩ <;> (subst e'; exact CapEqA.eq_abs hzv (fun _ _ _ e => by cases e))
  rw [ey0, eκf, ezc, eκc, ezv, eκv] at hperf
  refine InvSpecA.ofTcbNilD (i := .threadControlCaps (specPtr t) κs (some y0) none (some (zc, y1.2))
    (some (zv, y2.2)) none) ?_ hsp (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  exact tcbDec_spaceA hl hdecS

end arm

end

end Fl4ProofsA64.P3
