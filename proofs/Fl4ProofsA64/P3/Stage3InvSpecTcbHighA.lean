/-
P3 (aarch64, A64-P4 `tcbcfg`, CP1): **`InvSpecA` for the SetHighVSpace arms** (`TcbScopeA.setHighVSpaceNull`,
`setHighVSpaceLive`): the spec decode (`decode_set_high_vspace`) of the actual thread cap, label and extra cap has the
invocation the arm's `Out` performs, `Fl4Invocation.invokeSetHighVSpace` (not `invoke_tcb`).

Named premises: those of the arms. New module.
-/
import Fl4ProofsA64.P3.Stage3InvSpecTcb3A
import Fl4ProofsA64.P3.Stage3LiftTcbHighA
import Fl4ProofsA64.P3.ExtMapFrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ σ' : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **SetHighVSpace** (`TcbScopeA.setHighVSpaceNull` / `setHighVSpaceLive`). -/
theorem JSyscallA.tcbSetHighVSpace_invSpecA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {slot lbl len buf t src : U64} {call blk don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {excaps : List (Cap × CslotPtr)} {c : Cap} {sl : CslotPtr} {mi : MessageInfo} {args : List Data}
    {buffer : Option ObjRef} {κs κsrc : CslotPtr}
    (hslot : slot ∈ OS) (hcap : capA st s slot = .Thread t) (hc : CapRelA (capA st s slot) c)
    (hx : ExtraOKA Z.th (L.mem s) extra excaps)
    (hlab : mi.miLabel = lbl.bv) (hlbl : lbl = fl4_abi.label.TCBSetHighVSpace)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some src))
    (hsrc : setHighVSpaceCapA st s src)
    (hsl : slot = cslotAddrA sl) (hab : AbsSlotA Z.th sl)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src)
    {σ1 : State Unit} {done : Bool} (hsp : setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False))
    (hperf : TcbHighPerfA done σ' ((invokeSetHighVSpace (Z := Unit)
      ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩).run σ1).1) (cptr : CapRef) :
    InvSpecA call blk don done mi.miLabel args cptr sl c excaps buffer σ σ' := by
  obtain ⟨ec, -, -⟩ := J.tcbTargetA hslot hcap hc
  have eκ : κs = sl := cslotAddrA_inj J.j.1.place hAκ hab (hκ.trans hsl)
  subst eκ
  -- the first extra cap is the source
  have ex : exAtA extra 0 = src ∧ src ≠ 0#u64 := by
    have h0 := (tcbExtraSome_memA he).2
    refine ⟨?_, h0⟩
    have h03 : ¬ (0#usize ≥ 3#usize) := by decide
    unfold tcb.extra at he
    simp only [h03, ↓reduceIte, exAtA_idx0, bind_ok, obj.Slot.is_null] at he
    by_cases h : exAtA extra 0 = 0#u64
    · simp only [h, decide_true, ↓reduceIte] at he
      cases ok_inj_ff he
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at he
      exact Option.some.inj (ok_inj_ff he)
  have hlt : 0 < excaps.length := Nat.pos_of_ne_zero fun h => ex.2 (ex.1.symm.trans (hx.2.2 0 (by omega) (by omega)))
  match excaps, hx, hlt with
  | y0 :: ys, hx, _ =>
    have f := srcOK_factsA J.j.1.place (hx.2.1 0 (by simp))
    obtain ⟨-, -, hx0, c0, ps, hth, hy1⟩ := f
    rw [capAtA_eq (st := st)] at c0
    simp only [List.getElem_cons_zero] at c0 hx0 hth hy1
    rw [ex.1] at c0 hx0
    have eκs : κsrc = y0.2 :=
      cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hy1, Or.inl hth⟩ (hκsrc.trans hx0)
    have hl : fl4LabelOf mi.miLabel = .ext .tcbSetHighVSpace := by
      rw [hlab, hlbl, fl4_abi.label.TCBSetHighVSpace]; rfl
    have ey : y0.1 = absCapA (capA st s src) := by
      have h := c0.2
      rcases hsrc with hn | ⟨p, asid, hc', -⟩
      · rw [hn] at h ⊢; exact (CapEqA.eq_abs h (fun _ _ _ e => by cases e)).symm
      · rw [hc'] at h ⊢; exact (CapEqA.eq_abs h (fun _ _ _ e => by cases e)).symm
    have hdec : (decodeSetHighVSpace (Z := Unit) (specPtr t) κs (y0 :: ys)).run σ =
        ({(.ok ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩, σ)}, False) := by
      obtain ⟨y, q⟩ := y0
      subst eκs
      simp only at ey
      subst ey
      rcases hsrc with hn | ⟨p, asid, hc', hfind⟩
      · rw [hn]
        simp only [decodeSetHighVSpace, absCapA]
        rfl
      · have h16 : asid.val < 65536 := by
          have h := c0.1
          rw [hc'] at h
          exact lt_of_lt_of_eq h (by norm_num)
        have hf := find_high_asidA (st := st) J.j.1.vs
          (fun r hr => let ⟨es, hk, _⟩ := J.j.1.ext.s2root r hr; ⟨es, hk⟩) h16
        rw [hfind, WP.spec_ok] at hf
        have hrun := findExtRoot_runX .high (asidOfA asid) σ
        have hcatch : (NonDetE.catch (do
              let r ← findExtRoot (Z := Unit) .high (asidOfA asid)
              NonDetE.returnOk (some r)) (fun _ => pure none)) σ = ({(some (specPtr p), σ)}, False) := by
          refine catch_okX (s' := σ) ?_
          rw [run_bind_okD (a := specPtr p) (s' := σ) (by rw [hrun, hf.2])]
          rfl
        rw [hc']
        simp only [decodeSetHighVSpace, absCapA, asidDataA, ite_true]
        have hder : deriveCap (Z := Unit) κsrc
            (.archObjectCap (.ext (.highVSpaceCap (specPtr p) (some (asidOfA asid))))) =
            NonDetE.returnOk (.archObjectCap (.ext (.highVSpaceCap (specPtr p) (some (asidOfA asid))))) := rfl
        rw [run_bind_okD (run_liftE_stD hcatch), unlessE_pos_bindX rfl, hder]
        unfold NonDetE.returnOk
        rw [ndE_pure_bindD]
        rfl
    have hD : (.ok (Fl4Invocation.invokeSetHighVSpace ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩), σ) ∈
        ((fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr κs (.threadCap (specPtr t)) (y0 :: ys)
          buffer).run σ).1 := by
      have e : fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr κs (.threadCap (specPtr t)) (y0 :: ys)
          buffer = fl4DecodeTcbInvocation (fl4LabelOf mi.miLabel) args (.threadCap (specPtr t)) κs (y0 :: ys)
            buffer := rfl
      have e2 : fl4DecodeTcbInvocation (Z := Unit) (.ext .tcbSetHighVSpace) args (.threadCap (specPtr t)) κs
          (y0 :: ys) buffer = NonDetE.liftME Fl4Invocation.invokeSetHighVSpace
            (decodeSetHighVSpace (specPtr t) κs (y0 :: ys)) := rfl
      rw [e, hl, e2, run_liftME_okA hdec]
      exact Set.mem_singleton _
    rw [← ec] at hD
    have e : fl4PerformInvocation (Z := Unit) blk call don
        (.invokeSetHighVSpace ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩) =
        (do invokeSetHighVSpace (Z := Unit) ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩; NonDetE.returnOk []) := rfl
    rcases hperf with ⟨rfl, hperf⟩ | ⟨rfl, hperf, pre⟩
    · refine ⟨_, σ1, hD, hsp, ?_, fun h => by cases h⟩
      unfold PerfSpecA
      rw [if_pos rfl]
      refine ⟨[], Or.inl ⟨?_, fun _ _ _ => rfl⟩⟩
      rw [e]
      refine mem_bindE_okD hperf ?_
      rw [run_returnOkD]
      exact Set.mem_singleton _
    · refine ⟨_, σ1, hD, hsp, ?_, fun _ => pre⟩
      unfold PerfSpecA
      rw [if_neg Bool.false_ne_true, e]
      exact mem_bindE_errD hperf

end

end

end Fl4ProofsA64.P3
