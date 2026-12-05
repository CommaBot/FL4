/-
P3 (aarch64, A64-P4 `tcbcfg`, CP3): **`InvSpecA` for Configure** (`TcbScopeA.configure*`).

The spec decode of the actual thread cap, label, message words and three extra caps (CSpace root, VSpace root, buffer
frame) is `fl4DecodeTcbConfigure`'s: the buffer decode (`decodeSetIpcBuffer`, a hypothesis of the lemma, proved per
buffer variant by its caller) and then the root decode (`roots_valA`, native or Stage-2 branch).

Named premises: those of the Configure arms. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcbSpaceA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical Fl4ProofsA64.P3.ReplyErr

noncomputable section

/-- The spec decode of a thread cap under the Configure label. -/
theorem tcbDec_cfgA {call : Bool} {label : Data} {args : List Data} {cptr : CapRef} {sl : CslotPtr}
    {p : ObjRef} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {σ : State Unit} {i : TcbInvocation}
    (hl : fl4LabelOf label = .spec (.genInvocationLabel .tcbConfigure))
    (h : (fl4DecodeTcbConfigure (Z := Unit) args (.threadCap p) sl excaps).run σ = ({(.ok i, σ)}, False)) :
    (.ok (Fl4Invocation.invokeTCB i), σ) ∈
      ((fl4DecodeInvocation (Z := Unit) call false label args cptr sl (.threadCap p) excaps buffer).run σ).1 := by
  have e : fl4DecodeInvocation (Z := Unit) call false label args cptr sl (.threadCap p) excaps buffer =
      fl4DecodeTcbInvocation (fl4LabelOf label) args (.threadCap p) sl excaps buffer := rfl
  rw [e, hl]
  show (.ok (Fl4Invocation.invokeTCB i), σ) ∈
    ((Fl4Spec.NonDetE.liftME Fl4Invocation.invokeTCB (fl4DecodeTcbConfigure (Z := Unit) args (.threadCap p) sl excaps)).run σ).1
  rw [run_liftME_okA h]
  exact Set.mem_singleton _

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ σ' : State Unit} {m : McState}
  {call blk don : Bool} {mi : MessageInfo} {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)}
  {buffer : Option ObjRef} {args : List Data} {lbl len slot buf t : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {info : msginfo.MessageInfo}

set_option maxHeartbeats 16000000 in
/-- **Configure** (the buffer part is the hypothesis `hbd`, discharged per variant). -/
theorem JSyscallA.tcbConfigure_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {cs vs bs cdata vdata baddr : U64} {ccap vcap : capability.Cap} {κs κcs κvs κbs : CslotPtr}
    {p r gs g gs' g' : U64} {bsp : CslotPtr → Option (VSpaceRef × Option (Cap × CslotPtr))}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps) (B : ArgsLabA st s info buf mi args) (hlnI : len = msgLenA info buf)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBConfigure)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 3#u64 = ok (.Ok cs))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 3#u64 = ok (.Ok vs))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 3#u64 = ok (.Ok bs))
    (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
    (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
    (hba : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 2#u64 = ok baddr)
    (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
    (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
    (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
    (hbd : ∀ y2 : Cap × CslotPtr, CapRelA (capA st s bs) y2.1 →
      (decodeSetIpcBuffer (Z := Unit) [baddr.bv] (.threadCap (specPtr t)) sl [y2]).run σ =
        ({(.ok (.threadControlCaps (specPtr t) sl none none none none (bsp y2.2)), σ)}, False))
    (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
    (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs)
    (hAb : AbsSlotA Z.th κbs) (hκb : cslotAddrA κbs = bs)
    {σ1 : State Unit} {done : Bool} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : TcbPerfA done σ' ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none
      (some (absCapA ccap, κcs)) (some (absCapA vcap, κvs)) (bsp κbs))).run σ1).1) (cptr : CapRef) :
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
  have eκc : κcs = y0.2 := cslotAddrA_inj J.j.1.place hAc ⟨ps0, hy0, Or.inl hth0⟩ (hκc.trans hx0)
  have eκv : κvs = y1.2 := cslotAddrA_inj J.j.1.place hAv ⟨ps1, hy1, Or.inl hth1⟩ (hκv.trans hx1)
  have eκb : κbs = y2.2 := cslotAddrA_inj J.j.1.place hAb ⟨ps2, hy2, Or.inl hth2⟩ (hκb.trans hx2)
  have hl2 : 2 < len.val := by scalar_tac
  obtain ⟨hal, g0'⟩ := tcbArgA B hlnI (i := 0#u64) (by simp; omega) hcd
  obtain ⟨-, g1'⟩ := tcbArgA B hlnI (i := 1#u64) (by simp; omega) hvd
  obtain ⟨-, g2'⟩ := tcbArgA B hlnI (i := 2#u64) (by simp; omega) hba
  obtain ⟨cc, vv, bb, rest, rfl⟩ : ∃ cc vv bb rest, args = cc :: vv :: bb :: rest := by
    match args, hal.symm ▸ hl2 with
    | cc :: vv :: bb :: rest, _ => exact ⟨cc, vv, bb, rest, rfl⟩
  simp at g0' g1' g2'
  subst g0' g1' g2'
  have e : fl4LabelOf lbl.bv = .spec (.genInvocationLabel .tcbConfigure) := by
    rw [hlbl, fl4_abi.label.TCBConfigure]; rfl
  obtain ⟨hl, -⟩ := tcbLabel_genA hlab e
  have hnc1 : isUtA (capA st s cs) = true → NoChildrenRelA (st := st) s σ cs y0.2 := fun h => by
    rw [hcc] at h; simp [isUtA] at h
  have hnc2 : isUtA (capA st s vs) = true → NoChildrenRelA (st := st) s σ vs y1.2 := fun h => by
    rw [hvc] at h
    rcases hvk with ⟨p', b, s', r', g'', gr, e'⟩ | ⟨p', r', g'', b, e'⟩ | ⟨p', m', a', e'⟩ |
      ⟨p', l, m', ad, v', e'⟩ | ⟨p', m', a', e'⟩ <;> (rw [e'] at h; simp [isUtA] at h)
  have hw1 : Fl4Spec.NonDetE.whenE (σ := State Unit) ((cdata.bv :: vdata.bv :: baddr.bv :: rest).length < 3)
      (Fl4Spec.NonDetE.throwError SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have hw2 : Fl4Spec.NonDetE.whenE (σ := State Unit) ((y0 :: y1 :: y2 :: ys).length < 3)
      (Fl4Spec.NonDetE.throwError SyscallError.truncatedMessage) = pure () := if_neg (by simp)
  have e1 : (cdata.bv :: vdata.bv :: baddr.bv :: rest).take 2 = [cdata.bv, vdata.bv] := by simp
  have e2 : (y0 :: y1 :: y2 :: ys).take 2 = [(y0.1, y0.2), (y1.1, y1.2)] := by simp
  have e3 : (the (y0 :: y1 :: y2 :: ys)[2]?) = y2 := by simp [the]
  have e5 : (the (cdata.bv :: vdata.bv :: baddr.bv :: rest)[2]?) = baddr.bv := by simp [the]
  have e6 : (the (y0 :: y1 :: y2 :: ys)[1]?) = y1 := by simp [the]
  have hbd' := hbd y2 c2
  have hdecS : ∃ zc zv, CapEqA (.CNode p r gs' g') zc ∧ CapEqA vcap zv ∧
      (fl4DecodeTcbConfigure (Z := Unit) (cdata.bv :: vdata.bv :: baddr.bv :: rest) (.threadCap (specPtr t)) κs
        (y0 :: y1 :: y2 :: ys)).run σ =
        ({(.ok (.threadControlCaps (specPtr t) κs none none (some (zc, y0.2)) (some (zv, y1.2)) (bsp y2.2)), σ)},
          False) := by
    have F := J.finStA
    have ht : Z.th t = some .tcb := (J.j.1.thT t).2 htT
    unfold fl4DecodeTcbConfigure
    cases hq : fl4MappedStage2Root y1.1 with
    | true =>
      obtain ⟨zc, zv, hzc, hzv, hrun⟩ := roots_valA (σ := σ) (slot := κs) (rest := []) F ht c0 c1 hnc1 hnc2 hRoots []
        _ (Or.inl rfl)
      refine ⟨zc, zv, hzc, hzv, ?_⟩
      rw [if_pos (by rw [e6]; exact hq), hw1, run_bind_okD (a := ()) (s' := σ) rfl, hw2,
        run_bind_okD (a := ()) (s' := σ) rfl, e5, e3, run_bind_okD hbd', e1, e2, fl4CvSpace_progA, run_bind_okD hrun]
      rfl
    | false =>
      obtain ⟨zc, zv, hzc, hzv, hrun⟩ := roots_valA (σ := σ) (slot := κs) (rest := []) F ht c0 c1 hnc1 hnc2 hRoots []
        _ (Or.inr ⟨rfl, hq⟩)
      refine ⟨zc, zv, hzc, hzv, ?_⟩
      rw [if_neg (by rw [e6, hq]; simp)]
      unfold decodeTcbConfigure
      rw [hw1, run_bind_okD (a := ()) (s' := σ) rfl, hw2, run_bind_okD (a := ()) (s' := σ) rfl, e5, e3]
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD]
      rw [run_bind_okD hbd', e1, e2, decodeCvSpace_progA, run_bind_okD hrun]
      rfl
  obtain ⟨zc, zv, hzc, hzv, hdecS⟩ := hdecS
  have ezc : absCapA (.CNode p r gs' g') = zc := CapEqA.eq_abs hzc (fun _ _ _ e => by cases e)
  have ezv : absCapA vcap = zv := by
    rcases hvk with ⟨p', b, s', r', g'', gr, e'⟩ | ⟨p', r', g'', b, e'⟩ | ⟨p', m', a', e'⟩ |
      ⟨p', l, m', ad, v', e'⟩ | ⟨p', m', a', e'⟩ <;> (subst e'; exact CapEqA.eq_abs hzv (fun _ _ _ e => by cases e))
  rw [eκc, ezc, eκv, ezv, eκb] at hperf
  refine InvSpecA.ofTcbNilD (i := .threadControlCaps (specPtr t) κs none none (some (zc, y0.2))
    (some (zv, y1.2)) (bsp y2.2)) ?_ hsp (by cases blk <;> cases call <;> cases don <;> rfl) hperf
  rw [ec]
  exact tcbDec_cfgA hl hdecS

end arm

end

end Fl4ProofsA64.P3
