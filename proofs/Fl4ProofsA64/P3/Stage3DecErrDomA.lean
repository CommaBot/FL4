/-
P3 (aarch64, A64-P3 Lift 1b, rest part A): **`DecErrSpecPA` for the Domain cap** (`DomainSetSet`,
`DomainScheduleConfigure`, `DomainScheduleSetStart` and foreign labels).

Named premises (**`DecErrSpecPA.domain`**):
* [P] `hnum : numDomains = 1` (FL4's one-domain build).
* [J] `hnd : NdOKA st s σ`: the concrete schedule words are the spec's. Discharged at the `of_groups` assembly on the
  integration base, where the record carries the entry's domain chain (`J.domOK` / `NdOKA`).
* [J] `hdl : σ.domainList.length = NUM_DOMAIN_SCHEDULES`. Planned discharge: a length-preserving invariant. The spec
  writes `domainList` only in `domain_schedule_configure` (`List.set`, which keeps the length); the initial state's
  list has two entries (`Init`).

New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrMiscA
import Fl4ProofsA64.P3.DomainSetDispatchA
import Fl4ProofsA64.P3.ScDomainA
import Fl4ProofsA64.P3.Stage3InvSpecL1CtlA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- The Domain cap. -/
def DomCapA : capability.Cap → Prop
  | .Domain => True
  | _ => False

set_option maxRecDepth 8000 in
theorem labNA_domA :
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .domainSetSet) → n = 33)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .domainScheduleConfigure) → n = 34)) ∧
    (∀ n, n < 74 → (labNA n = .spec (.genInvocationLabel .domainScheduleSetStart) → n = 35)) := by
  decide

theorem labNA_domAtA :
    labNA 33 = .spec (.genInvocationLabel .domainSetSet) ∧
    labNA 34 = .spec (.genInvocationLabel .domainScheduleConfigure) ∧
    labNA 35 = .spec (.genInvocationLabel .domainScheduleSetStart) := by
  decide

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`DecErrSpecPA` for the Domain cap** (module docstring). -/
theorem DecErrSpecPA.domain {ar : machine.Arch A}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hnum : numDomains = 1) (hnd : NdOKA (st := st) s σ)
    (hdl : σ.domainList.length = layout.NUM_DOMAIN_SCHEDULES.val)
    {calling blocking donate : Bool} {cptr : U64} :
    DecErrSpecPA st ar Z.th s a σ calling blocking donate cptr DomCapA := by
  intro info buf r1 e x s' a' mi sl c excaps buffer args einfo _ _ _ hd _ hPc hlab _ hcr hok _ hbv gmi _ _ _ gmrs
  obtain ⟨-, argsU, hargsE, hlen, hargs⟩ := J.argsLabA einfo hbv gmi gmrs
  subst hargsE
  have hcap : capA st s r1.slot = .Domain := by
    revert hPc
    cases capA st s r1.slot <;> intro hPc <;> first | rfl | exact hPc.elim
  rw [hcap] at hd hcr
  have hc2 : c = .domainCap := hcr.2.symm
  have run_dec : fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
      (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Invocation.invokeDomain
        (decodeDomainInvocation (specLabelWord (fl4LabelOf info.label.bv)) (argsU.map UScalar.bv) excaps) := by
    rw [hc2, hlab]; rfl
  have wrap : ∀ (e' : SyscallError), SysErrRelA x e' →
      (decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf info.label.bv)) (argsU.map UScalar.bv)
        excaps).run σ = ({(.error e', σ)}, False) →
      ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
        (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel (argsU.map UScalar.bv)
          (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
    intro e' hrel hm
    rw [run_dec]
    exact decErr_ofA (Or.inl hrel) (run_liftME_errA hm)
  have errOf : ∀ {y : error.Exc} {s1 : S} {a1 : A},
      (ok (core.result.Result.Err y, s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) =
        ok (.Err x, s', a') → x = y := by
    intro y s1 a1 h
    have := (Prod.mk.inj (okinj h)).1
    injection this with h'
    exact h'.symm
  have noOk : ∀ {s1 : S} {a1 : A},
      (ok (core.result.Result.Ok (), s1, a1) : Result (core.result.Result Unit error.Exc × S × A)) ≠
        ok (.Err x, s', a') := by
    intro s1 a1 h
    cases (Prod.mk.inj (okinj h)).1
  have gS : genInvocationType (specLabelWord (fl4LabelOf info.label.bv)) = .domainSetSet ↔
      info.label = fl4_abi.label.DomainSetSet := by
    rw [genIff_labelA _ (by decide) 33 (by decide) labNA_domAtA.1 labNA_domA.1, u64_eq_iffA,
      Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainSetSet.val_eq]
  have gC : genInvocationType (specLabelWord (fl4LabelOf info.label.bv)) = .domainScheduleConfigure ↔
      info.label = fl4_abi.label.DomainScheduleConfigure := by
    rw [genIff_labelA _ (by decide) 34 (by decide) labNA_domAtA.2.1 labNA_domA.2.1, u64_eq_iffA,
      Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainScheduleConfigure.val_eq]
  have gT : genInvocationType (specLabelWord (fl4LabelOf info.label.bv)) = .domainScheduleSetStart ↔
      info.label = fl4_abi.label.DomainScheduleSetStart := by
    rw [genIff_labelA _ (by decide) 35 (by decide) labNA_domAtA.2.2 labNA_domA.2.2, u64_eq_iffA,
      Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainScheduleSetStart.val_eq]
  have len0 : ∀ k : U64, msgLenA info buf < k → argsU.length < k.val := by
    intro k h; rw [← hlen]; scalar_tac
  have lenGe : ∀ k : U64, ¬ msgLenA info buf < k → k.val ≤ argsU.length := by
    intro k h; rw [← hlen]; scalar_tac
  have nDom : layout.NUM_DOMAINS.val = 1 := by
    simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]
  have nSch : layout.NUM_DOMAIN_SCHEDULES.val = 2 := by
    simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]
  have hdl2 : σ.domainList.length = 2 := hdl.trans nSch
  rw [decodeDomain_programA] at hd
  simp only [Bool.false_eq_true, ↓reduceIte] at hd
  unfold domain.decode at hd
  simp only [cur_thread_ok, bind_ok] at hd
  by_cases hS : info.label = fl4_abi.label.DomainSetSet
  · rw [if_pos hS] at hd
    have dm : decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf info.label.bv)) (argsU.map UScalar.bv)
        excaps = decodeDomainSet (argsU.map UScalar.bv) excaps := by
      unfold decodeDomainInvocation; rw [gS.2 hS]
    rw [dm] at wrap
    by_cases h0 : msgLenA info buf = 0#u64
    · rw [if_pos h0] at hd
      simp only [error.truncated, bind_ok] at hd
      have : argsU = [] := List.length_eq_zero_iff.1 (by rw [← hlen, h0]; rfl)
      subst this
      refine wrap .truncatedMessage (by rw [errOf hd]; trivial) ?_
      rw [domainSet_specA]; rfl
    rw [if_neg h0] at hd
    obtain ⟨y0, rest, rfl⟩ : ∃ y0 rest, argsU = y0 :: rest := by
      cases h : argsU with
      | nil => exact absurd (UScalar.eq_of_val_eq (by rw [hlen, h]; rfl)) h0
      | cons y rest => exact ⟨y, rest, rfl⟩
    rw [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl, bind_ok] at hd
    by_cases hdom : y0 ≥ layout.NUM_DOMAINS
    · rw [if_pos hdom] at hd
      simp only [error.invalid_arg, bind_ok] at hd
      have hv : y0.bv.toNat ≥ numDomains := by
        rw [hnum]; show 1 ≤ y0.val; scalar_tac
      refine wrap (.invalidArgument 0) (by rw [errOf hd]; rfl) ?_
      rw [domainSet_specA]
      simp only [List.map_cons, if_pos hv]
    rw [if_neg hdom] at hd
    have hv : ¬ y0.bv.toNat ≥ numDomains := by
      rw [hnum]; show ¬ 1 ≤ y0.val; scalar_tac
    rw [exAtA_idx0, bind_ok] at hd
    obtain ⟨hl3, hs, hz⟩ := hok
    by_cases hx0 : exAtA e 0 = 0#u64
    · simp only [obj.Slot.is_null, hx0, decide_true, ↓reduceIte, bind_ok, error.truncated] at hd
      have hex : excaps = [] := by
        cases excaps with
        | nil => rfl
        | cons y rest' => exact absurd hx0 (srcOK_factsA J.j.1.place (hs 0 (by simp))).1
      refine wrap .truncatedMessage (by rw [errOf hd]; trivial) ?_
      rw [domainSet_specA]
      subst hex
      simp only [List.map_cons, if_neg hv]
    obtain ⟨cp, sl0, erest, hexc, -, -, hrel0⟩ := exCap0A ⟨hl3, hs, hz⟩ (exAtA_idx0 e) hx0
    rw [capAtA_eq (st := st)] at hrel0
    replace hrel0 : CapRelA (capA st s (exAtA e 0)) cp := hrel0
    simp only [obj.Slot.is_null, hx0, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, capA_eq] at hd
    have bad : x = .Sys (.InvalidArgument 1#u64) → (∀ t, cp ≠ .threadCap t) →
        ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
          (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
            ((y0 :: rest).map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
      intro hx hn
      refine wrap (.invalidArgument 1) (by rw [hx]; rfl) ?_
      rw [domainSet_specA]
      subst hexc
      simp only [List.map_cons, if_neg hv]
      cases cp <;> first | rfl | exact absurd rfl (hn _)
    generalize capA st s (exAtA e 0) = k at hd hrel0
    have other : (∀ t, k ≠ .Thread t) → ∀ t, cp ≠ .threadCap t := by
      intro hk t h
      rcases hrel0.2.eq_or_pt with h' | ⟨_, _, _, h'⟩
      · rw [h'] at h
        cases k <;> first | exact hk _ rfl | simp [absCapA] at h
      · rw [h'] at h; cases h
    cases k
    case Thread t =>
      obtain ⟨⟨s2, a2⟩, -, hd⟩ := bind_eq_ok hd
      simp only [uncurry_apply_pair] at hd
      obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
      obtain ⟨s4, -, hd⟩ := bind_eq_ok hd
      exact absurd hd noOk
    all_goals
      simp only [error.invalid_arg, bind_ok] at hd
      exact bad (errOf hd) (other (fun _ h => by cases h))
  rw [if_neg hS] at hd
  by_cases hC : info.label = fl4_abi.label.DomainScheduleConfigure
  · rw [if_pos hC] at hd
    have dm : decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf info.label.bv)) (argsU.map UScalar.bv)
        excaps = decodeDomainScheduleConfigure (argsU.map UScalar.bv) := by
      unfold decodeDomainInvocation; rw [gC.2 hC]
    rw [dm] at wrap
    by_cases h3 : msgLenA info buf < 3#u64
    · rw [if_pos h3] at hd
      simp only [error.truncated, bind_ok] at hd
      have : (argsU.map UScalar.bv).length < 2 + timeArgLen := by
        simpa [timeArgLen] using len0 _ h3
      refine wrap .truncatedMessage (by rw [errOf hd]; trivial) ?_
      unfold decodeDomainScheduleConfigure
      simp only [Fl4Spec.NonDetE.whenE]
      rw [if_pos this]
      simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
    rw [if_neg h3] at hd
    have h3' : 3 ≤ argsU.length := lenGe _ h3
    obtain ⟨y0, y1, y2, rest, rfl⟩ : ∃ y0 y1 y2 rest, argsU = y0 :: y1 :: y2 :: rest := by
      match argsU, h3' with
      | y0 :: y1 :: y2 :: rest, _ => exact ⟨y0, y1, y2, rest, rfl⟩
    simp only [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl,
      show msg.syscall_arg st s (L.curW s) buf 1#u64 = ok y1 from hargs 1#u64 y1 rfl,
      show msg.syscall_arg st s (L.curW s) buf 2#u64 = ok y2 from hargs 2#u64 y2 rfl, bind_ok] at hd
    have hlen3 : ¬ (((y0 :: y1 :: y2 :: rest).map UScalar.bv).length < 2 + timeArgLen) := by
      simp [timeArgLen]
    -- the spec's checks, in order
    have spec : ∀ (e' : SyscallError),
        ((y0.val ≥ 1 ∧ e' = .rangeError 0 0) ∨ (¬ y0.val ≥ 1 ∧
          ((y1.val ≥ 1 ∧ e' = .rangeError 0 0) ∨ (¬ y1.val ≥ 1 ∧
            ((y2.bv > maxDomainDuration ∧ e' = .invalidArgument 2) ∨ (¬ y2.bv > maxDomainDuration ∧
              y0.val = σ.domainStartIndex ∧ y2.bv = 0 ∧ e' = .invalidArgument 2)))))) →
        (decodeDomainScheduleConfigure (Z := Unit) ((y0 :: y1 :: y2 :: rest).map UScalar.bv)).run σ =
          ({(.error e', σ)}, False) := by
      intro e' h
      unfold decodeDomainScheduleConfigure
      simp only [Fl4Spec.NonDetE.whenE]
      rw [if_neg hlen3]
      have a0 : unat (Fl4SpecA64.the ((y0 :: y1 :: y2 :: rest).map UScalar.bv)[0]?) = y0.val := rfl
      have a1 : Fl4SpecA64.the ((y0 :: y1 :: y2 :: rest).map UScalar.bv)[1]? = y1.bv := rfl
      have a2 : parseTimeArg 2 ((y0 :: y1 :: y2 :: rest).map UScalar.bv) = y2.bv := rfl
      have u1 : unat y1.bv = y1.val := rfl
      have e1 : (BitVec.ofNat 64 (σ.domainList.length - 2)) = 0 := by rw [hdl2]; rfl
      have e2 : (BitVec.ofNat 64 (numDomains - 1)) = 0 := by rw [hnum]; rfl
      have g : ∀ {β : Type} (f : List (Domain × DomainDuration) → SEMonad Unit β),
          ((Fl4Spec.NonDetE.liftE <| Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.domainList) >>= f).run σ =
            (f σ.domainList).run σ := fun f => run_bind_okD (run_liftEA
          (show Fl4Spec.NonDet.gets (fun s : Fl4SpecA64.State Unit => s.domainList) σ = ({(σ.domainList, σ)}, False)
            from rfl)) f
      have g' : ∀ {β : Type} (f : Nat → SEMonad Unit β),
          ((Fl4Spec.NonDetE.liftE <| Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.domainStartIndex) >>=
            f).run σ = (f σ.domainStartIndex).run σ := fun f => run_bind_okD (run_liftEA
        (show Fl4Spec.NonDet.gets (fun s : Fl4SpecA64.State Unit => s.domainStartIndex) σ =
          ({(σ.domainStartIndex, σ)}, False) from rfl)) f
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, a0, a1, a2, u1]
      rw [g]
      simp only [e1, e2, hdl2, hnum]
      rcases h with ⟨h1, rfl⟩ | ⟨h1, ⟨h2, rfl⟩ | ⟨h2, ⟨h4, rfl⟩ | ⟨h4, h5, h6, rfl⟩⟩⟩
      · rw [if_pos (show y0.val ≥ 2 - 1 from h1)]
        simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
      · rw [if_neg (show ¬ y0.val ≥ 2 - 1 from h1), ndE_pure_bindD, if_pos h2]
        simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
      · rw [if_neg (show ¬ y0.val ≥ 2 - 1 from h1), ndE_pure_bindD, if_neg h2, ndE_pure_bindD, if_pos h4]
        simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
      · have hz : ¬ (y2.bv = 0 ∧ y1.bv ≠ 0) := by
          intro h
          apply h.2
          apply BitVec.eq_of_toNat_eq
          show y1.val = 0
          omega
        rw [if_neg (show ¬ y0.val ≥ 2 - 1 from h1), ndE_pure_bindD, if_neg h2, ndE_pure_bindD, if_neg h4,
          ndE_pure_bindD, if_neg hz, ndE_pure_bindD, g', if_pos ⟨h5, h6⟩]
        simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
    have fin : ∀ (e' : SyscallError), SysErrRelA x e' → _ := fun e' hrel h => wrap e' hrel (spec e' h)
    obtain ⟨i, hi, hd⟩ := bind_eq_ok hd
    have iv : i.val = 1 := by
      have := post_of_okA (P := fun v : U64 => v.val = layout.NUM_DOMAIN_SCHEDULES.val - 1)
        (WP.spec_mono (U64.sub_spec (x := layout.NUM_DOMAIN_SCHEDULES) (y := 1#u64) (by scalar_tac))
          (fun v h => by scalar_tac)) hi
      omega
    by_cases hix : y0 ≥ i
    · rw [if_pos hix] at hd
      obtain ⟨i1, hi1, hd⟩ := bind_eq_ok hd
      simp only [error.range, bind_ok] at hd
      have i1v : i1.val = 0 := by
        have := post_of_okA (P := fun v : U64 => v.val = layout.NUM_DOMAIN_SCHEDULES.val - 2)
          (WP.spec_mono (U64.sub_spec (x := layout.NUM_DOMAIN_SCHEDULES) (y := 2#u64) (by scalar_tac))
            (fun v h => by scalar_tac)) hi1
        omega
      have i1b : i1.bv = 0 := BitVec.eq_of_toNat_eq (by show i1.val = 0; exact i1v)
      exact fin (.rangeError 0 0) (by rw [errOf hd]; exact ⟨rfl, i1b.symm⟩) (Or.inl ⟨by scalar_tac, rfl⟩)
    rw [if_neg hix] at hd
    have n0 : ¬ y0.val ≥ 1 := by scalar_tac
    by_cases hdom : y1 ≥ layout.NUM_DOMAINS
    · rw [if_pos hdom] at hd
      obtain ⟨i1, hi1, hd⟩ := bind_eq_ok hd
      simp only [error.range, bind_ok] at hd
      have i1v : i1.val = 0 := by
        have := post_of_okA (P := fun v : U64 => v.val = layout.NUM_DOMAINS.val - 1)
          (WP.spec_mono (U64.sub_spec (x := layout.NUM_DOMAINS) (y := 1#u64) (by scalar_tac))
            (fun v h => by scalar_tac)) hi1
        omega
      have i1b : i1.bv = 0 := BitVec.eq_of_toNat_eq (by show i1.val = 0; exact i1v)
      exact fin (.rangeError 0 0) (by rw [errOf hd]; exact ⟨rfl, i1b.symm⟩)
        (Or.inr ⟨n0, Or.inl ⟨by scalar_tac, rfl⟩⟩)
    rw [if_neg hdom] at hd
    have n1 : ¬ y1.val ≥ 1 := by scalar_tac
    have y10 : (y1 != 0#u64) = false := by
      have : y1 = 0#u64 := UScalar.eq_of_val_eq (by show y1.val = 0; omega)
      simp [this]
    obtain ⟨mx, hmx, hd⟩ := bind_eq_ok hd
    have mxv : mx.val = 2 ^ 56 - 1 :=
      post_of_okA (P := fun v : U64 => v.val = 2 ^ 56 - 1)
        (WP.spec_mono Fl4ProofsA64.P0.Consts.domain.MAX_DURATION.spec (fun v h => by subst h; rfl)) hmx
    have mxs : maxDomainDuration.toNat = 2 ^ 56 - 1 := by decide
    by_cases hdur : y2 > mx
    · rw [if_pos hdur] at hd
      simp only [error.invalid_arg, bind_ok] at hd
      have : y2.bv > maxDomainDuration := by
        apply BitVec.lt_def.2
        rw [mxs]
        show 2 ^ 56 - 1 < y2.val
        scalar_tac
      exact fin (.invalidArgument 2) (by rw [errOf hd]; rfl) (Or.inr ⟨n0, Or.inr ⟨n1, Or.inl ⟨this, rfl⟩⟩⟩)
    rw [if_neg hdur] at hd
    have ndur : ¬ y2.bv > maxDomainDuration := by
      intro h
      have := BitVec.lt_def.1 h
      rw [mxs] at this
      change 2 ^ 56 - 1 < y2.val at this
      apply hdur
      show mx < y2
      rw [UScalar.lt_equiv]; omega
    have start : ∀ i2, obj.ks_get st s layout.ks.DOM_SCHED_START = ok i2 → i2.val = σ.domainStartIndex := by
      intro i2 h
      rw [eq_of_spec_fd (obj.ks_get.spec (L := L) s _)] at h
      rw [← okinj h]; exact hnd.start
    have last : ∀ i2, obj.ks_get st s layout.ks.DOM_SCHED_START = ok i2 → y0 = i2 → y2 = 0#u64 →
        x = .Sys (.InvalidArgument 2#u64) →
        ∃ (e2 : error.SysError) (e'' : SyscallError), x = .Sys e2 ∧ VsErrRelA x e'' ∧
          (.error e'', σ) ∈ ((fl4DecodeInvocation (Z := Unit) calling false mi.miLabel
            ((y0 :: y1 :: y2 :: rest).map UScalar.bv) (Fl4SpecA64.toBl cptr.bv) sl c excaps buffer).run σ).1 := by
      intro i2 h2 heq h0 hx
      exact fin (.invalidArgument 2) (by rw [hx]; rfl) (Or.inr ⟨n0, Or.inr ⟨n1, Or.inr
        ⟨ndur, by rw [heq]; exact start i2 h2, by rw [h0]; rfl, rfl⟩⟩⟩)
    have done : ∀ {X : Result S} {Y : S → Result S}, (do
        let s1 ← X
        let s2 ← Y s1
        ok (core.result.Result.Ok (), s2, a)) = ok (.Err x, s', a') → False := by
      intro X Y h
      obtain ⟨s1, -, h⟩ := bind_eq_ok h
      obtain ⟨s2, -, h⟩ := bind_eq_ok h
      exact noOk h
    by_cases hz : y2 = 0#u64
    · rw [if_pos hz, y10] at hd
      simp only [Bool.false_eq_true, ↓reduceIte] at hd
      obtain ⟨i2, h2, hd⟩ := bind_eq_ok hd
      by_cases heq : y0 = i2
      · rw [if_pos heq, if_pos hz] at hd
        simp only [error.invalid_arg, bind_ok] at hd
        exact last i2 h2 heq hz (errOf hd)
      · rw [if_neg heq] at hd
        exact (done hd).elim
    · rw [if_neg hz] at hd
      obtain ⟨i2, -, hd⟩ := bind_eq_ok hd
      by_cases heq : y0 = i2
      · rw [if_pos heq, if_neg hz] at hd
        exact (done hd).elim
      · rw [if_neg heq] at hd
        exact (done hd).elim
  rw [if_neg hC] at hd
  by_cases hT : info.label = fl4_abi.label.DomainScheduleSetStart
  · rw [if_pos hT] at hd
    have dm : decodeDomainInvocation (Z := Unit) (specLabelWord (fl4LabelOf info.label.bv)) (argsU.map UScalar.bv)
        excaps = decodeDomainScheduleSetStart (argsU.map UScalar.bv) := by
      unfold decodeDomainInvocation; rw [gT.2 hT]
    rw [dm] at wrap
    by_cases h1 : msgLenA info buf < 1#u64
    · rw [if_pos h1] at hd
      simp only [error.truncated, bind_ok] at hd
      have : (argsU.map UScalar.bv).length = 0 := by
        have := len0 _ h1
        simp at this
        simp [this]
      refine wrap .truncatedMessage (by rw [errOf hd]; trivial) ?_
      unfold decodeDomainScheduleSetStart
      simp only [Fl4Spec.NonDetE.whenE]
      rw [if_pos this]
      simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
    rw [if_neg h1] at hd
    have h1' : 1 ≤ argsU.length := lenGe _ h1
    obtain ⟨y0, rest, rfl⟩ : ∃ y0 rest, argsU = y0 :: rest := by
      match argsU, h1' with
      | y0 :: rest, _ => exact ⟨y0, rest, rfl⟩
    rw [show msg.syscall_arg st s (L.curW s) buf 0#u64 = ok y0 from hargs 0#u64 y0 rfl, bind_ok] at hd
    have spec : ∀ (e' : SyscallError),
        ((y0.val ≥ 2 ∧ e' = .rangeError 0 1) ∨ (¬ y0.val ≥ 2 ∧
          Fl4SpecA64.the σ.domainList[y0.val]? = domainEndMarker ∧ e' = .invalidArgument 0)) →
        (decodeDomainScheduleSetStart (Z := Unit) ((y0 :: rest).map UScalar.bv)).run σ =
          ({(.error e', σ)}, False) := by
      intro e' h
      unfold decodeDomainScheduleSetStart
      simp only [Fl4Spec.NonDetE.whenE]
      rw [if_neg (show ¬ ((y0 :: rest).map UScalar.bv).length = 0 by simp), ndE_pure_bindD]
      have a0 : unat (Fl4SpecA64.the ((y0 :: rest).map UScalar.bv)[0]?) = y0.val := rfl
      have g : ∀ {β : Type} (f : List (Domain × DomainDuration) → SEMonad Unit β),
          ((Fl4Spec.NonDetE.liftE <| Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.domainList) >>= f).run σ =
            (f σ.domainList).run σ := fun f => run_bind_okD (run_liftEA
          (show Fl4Spec.NonDet.gets (fun s : Fl4SpecA64.State Unit => s.domainList) σ = ({(σ.domainList, σ)}, False)
            from rfl)) f
      have e1 : (BitVec.ofNat 64 (σ.domainList.length - 1)) = 1 := by rw [hdl2]; rfl
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, a0]
      rw [g]
      simp only [e1, hdl2]
      rcases h with ⟨h2, rfl⟩ | ⟨h2, h3, rfl⟩
      · rw [if_pos h2]
        simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
      · rw [if_neg h2, ndE_pure_bindD, if_pos h3]
        simp only [Fl4Spec.NonDetE.throwError, ndE_throw_bindD]; rfl
    by_cases hix : y0 ≥ layout.NUM_DOMAIN_SCHEDULES
    · rw [if_pos hix] at hd
      obtain ⟨i1, hi1, hd⟩ := bind_eq_ok hd
      simp only [error.range, bind_ok] at hd
      have i1v : i1.val = 1 := by
        have := post_of_okA (P := fun v : U64 => v.val = layout.NUM_DOMAIN_SCHEDULES.val - 1)
          (WP.spec_mono (U64.sub_spec (x := layout.NUM_DOMAIN_SCHEDULES) (y := 1#u64) (by scalar_tac))
            (fun v h => by scalar_tac)) hi1
        omega
      have i1b : i1.bv = 1 := BitVec.eq_of_toNat_eq (by show i1.val = 1; exact i1v)
      exact wrap (.rangeError 0 1) (by rw [errOf hd]; exact ⟨rfl, i1b.symm⟩)
        (spec _ (Or.inl ⟨by scalar_tac, rfl⟩))
    rw [if_neg hix] at hd
    obtain ⟨dur, hdur, hd⟩ := bind_eq_ok hd
    have hlt : y0 < layout.NUM_DOMAIN_SCHEDULES := by scalar_tac
    obtain ⟨p, d, w, hp, -, hw, hdurw, -, -⟩ := hnd.table y0 hlt
    by_cases hz : dur = 0#u64
    · rw [if_pos hz] at hd
      simp only [error.invalid_arg, bind_ok] at hd
      have hw0 : w = 0#u64 := (okinj (hdurw.symm.trans hdur)).trans hz
      have p2 : p.2 = 0 := by
        rw [hw0] at hw
        have hlt2 : p.2.toNat < 2 ^ 64 :=
          Nat.lt_of_lt_of_le p.2.isLt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
        have h0 : (0#u64 : U64).bv.toNat = (BitVec.setWidth 64 p.2).toNat := congrArg BitVec.toNat hw
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt2] at h0
        apply BitVec.eq_of_toNat_eq
        exact h0.symm
      have p1 : p.1 = 0 := hnd.entry_domain_zero hp
      have pm : p = domainEndMarker := Prod.ext p1 p2
      refine wrap (.invalidArgument 0) (by rw [errOf hd]; rfl) (spec _ (Or.inr ⟨by scalar_tac, ?_, rfl⟩))
      rw [hp, pm]; rfl
    rw [if_neg hz] at hd
    obtain ⟨s1, -, hd⟩ := bind_eq_ok hd
    obtain ⟨s2, -, hd⟩ := bind_eq_ok hd
    obtain ⟨s3, -, hd⟩ := bind_eq_ok hd
    obtain ⟨i1, -, hd⟩ := bind_eq_ok hd
    obtain ⟨s4, -, hd⟩ := bind_eq_ok hd
    obtain ⟨s5, -, hd⟩ := bind_eq_ok hd
    exact absurd hd noOk
  rw [if_neg hT] at hd
  simp only [error.illegal, bind_ok] at hd
  refine wrap .illegalOperation (by rw [errOf hd]; trivial) ?_
  have n1 := mt gS.1 hS
  have n2 := mt gC.1 hC
  have n3 := mt gT.1 hT
  unfold decodeDomainInvocation
  revert n1 n2 n3
  cases genInvocationType (specLabelWord (fl4LabelOf info.label.bv)) <;> intro n1 n2 n3 <;>
    first | rfl | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3

end

end

end Fl4ProofsA64.P3.ReplyErr
