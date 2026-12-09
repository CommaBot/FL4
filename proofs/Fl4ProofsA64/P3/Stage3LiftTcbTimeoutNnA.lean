/-
P3 (aarch64, A64-P3 Lift 3b labels): **TCB SetTimeoutEndpoint with a non-null handler, at the record**.

* **`tcbExtra0_memA`**: the extra slot `extra_with_length` returns is a non-null member of `extra`.
* **`tcbStillValid_keptA`**: after the deletion, `still_valid` of an endpoint handler holds exactly when the source slot
  still holds the handler and the invoked slot still holds the thread's cap (each other cap is that, Null or a zombie).
* **`tcbSlotSkip_srcA`** / **`tcbSlotSkip_invA`**: the spec's `install_tcb_cap` when one of its two `check_cap_at` fails.
* **`delStep_ofKeepA`**: a `BodyKeepA` step keeping the current thread's clauses is a `DelStepA`.
* **`JSyscallA.setTimeoutNonNullA`**: `decode_invocation` on a Thread cap with the SetTimeoutEndpoint label whose extra
  slot holds a valid non-null handler: `restartDelA`, the delete of slot 4, `still_valid`, then `cdt::insert`
  (`capInsertTcbSlotA`) when it holds. The source's cap after the delete is the handler (`ChgZA`), so no premise about
  it is needed.

Named premises: those of `JSyscallA.setTimeoutNullA`, and `A64FrameMasks`. The `Err` returns before the delete are not
lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbTimeoutA
import Fl4ProofsA64.P3.Stage3CapInsertTA
import Fl4ProofsA64.P3.Stage3LiftIrqDecA
import Fl4ProofsA64.P3.TcbInvokeSlotPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem tcbExtra0_memA {c : tcb.Ctx} {n : U64} {src : U64}
    (he : tcb.extra_with_length c 0#usize n = ok (.Ok src)) : src ∈ c.extra.val ∧ src ≠ 0#u64 := by
  unfold tcb.extra_with_length at he
  obtain ⟨o, ho, he⟩ := bind_eq_ok he
  cases o with
  | none =>
    exfalso
    simp only [error.truncated] at he
    cases okinj he
  | some x =>
    simp only at he
    have ex : x = src := by
      split at he
      · exact core.result.Result.Ok.inj (okinj he)
      · exfalso
        simp only [error.truncated] at he
        cases okinj he
    subst ex
    unfold tcb.extra at ho
    split at ho
    · cases okinj ho
    obtain ⟨y, hy, ho⟩ := bind_eq_ok ho
    obtain ⟨b, hb, ho⟩ := bind_eq_ok ho
    have hlen : c.extra.val.length = 3 := by simp
    have hm : y ∈ c.extra.val := by
      obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec c.extra 0#usize (by simp [hlen]))
      have ev : v = y := okinj (hv.symm.trans hy)
      rw [← ev, e]
      exact List.getElem_mem _
    unfold obj.Slot.is_null at hb
    have hb' : b = decide (y = 0#u64) := (okinj hb).symm
    by_cases h0 : y = 0#u64
    · rw [hb', decide_eq_true h0, if_pos rfl] at ho
      cases okinj ho
    · rw [hb', decide_eq_false h0] at ho
      simp only [Bool.false_eq_true, ↓reduceIte] at ho
      have e := Option.some.inj (okinj ho)
      exact e ▸ ⟨hm, h0⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem tcbStillValid_keptA (s : S) (target slot src : U64) (hsrc : src ≠ 0#u64)
    (p b : U64) (x y z w : Bool)
    (hl : capA st s src = .Endpoint p b x y z w ∨ capA st s src = .Null ∨ HomeZA st s src)
    (hi : capA st s slot = .Thread target ∨ capA st s slot = .Null ∨ HomeZA st s slot) :
    tcb.still_valid st s target slot (.Endpoint p b x y z w) src =
      ok (decide (capA st s src = .Endpoint p b x y z w ∧ capA st s slot = .Thread target)) := by
  have hn : obj.Slot.is_null src = ok false := by
    unfold obj.Slot.is_null; rw [decide_eq_false hsrc]
  rw [tcbStillValid_liveA s target slot src _ (capA st s src) hn (capA_eq s src), capA_eq s slot]
  have key : objects.same_object_as (.Thread target) (capA st s slot) =
      ok (decide (capA st s slot = .Thread target)) := by
    rcases hi with e | e | ⟨zt, n, e⟩ <;> rw [e] <;> simp [objects.same_object_as, objects.same_region_as]
  rcases hl with e | e | ⟨zt, n, e⟩ <;> rw [e] <;>
    simp [objects.same_object_as, objects.same_region_as, bind_ok]
  simpa [objects.same_object_as, objects.same_region_as] using key

end

theorem tcbSlotSkip_srcA {σ σd : Fl4SpecA64.State Unit} {target : ObjRef} {index : Nat}
    {invoked src : CslotPtr} {newCap source : Cap}
    (hdel : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (target, tcbCnodeIndex index)).run σ).1)
    (hnew : newCap ≠ .nullCap)
    (hsource : (source, σd) ∈ (getCap (Z := Unit) src σd).1)
    (hmatch : ¬ fl4TcbSameObject newCap source) :
    (.ok (), σd) ∈ ((fl4InstallTcbCap (Z := Unit) target invoked index (some (newCap, src))).run σ).1 := by
  unfold fl4InstallTcbCap
  refine mem_bindE_okD hdel ?_
  rw [Fl4Spec.NonDetE.unlessE, if_neg hnew]
  apply mem_liftED
  change ((), σd) ∈ ((getCap (Z := Unit) src >>= fun live =>
    Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) invoked >>= fun cap =>
      Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap target) cap)
        (capInsert (Z := Unit) newCap src (target, tcbCnodeIndex index)))) σd).1
  refine mem_bind_ndD hsource ?_
  rw [Fl4Spec.NonDet.when, if_neg hmatch]
  exact Set.mem_singleton _

theorem tcbSlotSkip_invA {σ σd : Fl4SpecA64.State Unit} {target : ObjRef} {index : Nat}
    {invoked src : CslotPtr} {newCap source current : Cap}
    (hdel : (.ok (), σd) ∈ ((fl4CapDelete (Z := Unit) (target, tcbCnodeIndex index)).run σ).1)
    (hnew : newCap ≠ .nullCap)
    (hsource : (source, σd) ∈ (getCap (Z := Unit) src σd).1)
    (hmatch : fl4TcbSameObject newCap source)
    (hinvoked : (current, σd) ∈ (getCap (Z := Unit) invoked σd).1)
    (htarget : ¬ fl4TcbSameObject (.threadCap target) current) :
    (.ok (), σd) ∈ ((fl4InstallTcbCap (Z := Unit) target invoked index (some (newCap, src))).run σ).1 := by
  unfold fl4InstallTcbCap
  refine mem_bindE_okD hdel ?_
  rw [Fl4Spec.NonDetE.unlessE, if_neg hnew]
  apply mem_liftED
  change ((), σd) ∈ ((getCap (Z := Unit) src >>= fun live =>
    Fl4Spec.NonDet.when (fl4TcbSameObject newCap live) (getCap (Z := Unit) invoked >>= fun cap =>
      Fl4Spec.NonDet.when (fl4TcbSameObject (.threadCap target) cap)
        (capInsert (Z := Unit) newCap src (target, tcbCnodeIndex index)))) σd).1
  refine mem_bind_ndD hsource ?_
  rw [Fl4Spec.NonDet.when, if_pos hmatch]
  refine mem_bind_ndD hinvoked ?_
  rw [Fl4Spec.NonDet.when, if_neg htarget]
  exact Set.mem_singleton _

theorem delStep_ofKeepA {σ σ' : Fl4SpecA64.State Unit} (K : Sched.BodyKeepA σ σ')
    (off : CtOffA σ.curThread σ → CtOffA σ.curThread σ') (ctSc : CtScKA σ.curThread σ σ') : DelStepA σ σ' where
  cur := K.cur
  time := K.time
  last := K.last
  csc := K.csc
  cons := K.cons
  rel := fun t ht => by rw [K.rel] at ht; exact ht
  sc := fun y' k h => ⟨y', K.sc _ _ _ h, Or.inl ⟨rfl, rfl, rfl⟩⟩
  act := Or.inl K.act
  ctSt := fun _ x h => K.tcb _ _ h
  off := off
  ctSc := ctSc

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 8000000 in
/-- **TCB SetTimeoutEndpoint with a non-null handler at a syscall entry** (module docstring). -/
theorem JSyscallA.setTimeoutNonNullA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetTimeoutEndpoint)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 0#u64 = ok (.Ok src))
    (hnn : capA st s src ≠ .Null) (hValid : faults.valid_fault_handler (capA st s src) = ok true)
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun _ => .threadControlCaps (specPtr t) κs none (some (absCapA (capA st s src), κsrc)) none none none)
      r s3 a3 := by
  obtain ⟨p, b, sn, rv, g, gr, hnc⟩ : ∃ p b sn rv g gr, capA st s src = .Endpoint p b sn rv g gr := by
    generalize capA st s src = c at hnn hValid
    cases c with
    | Null => exact absurd rfl hnn
    | Endpoint p b sn rv g gr => exact ⟨p, b, sn, rv, g, gr, rfl⟩
    | _ => exact absurd (okinj hValid) Bool.false_ne_true
  have hVf : VfhC (.Endpoint p b sn rv g gr) := by
    show faults.valid_fault_handler (.Endpoint p b sn rv g gr) = ok true
    rw [← hnc]; exact hValid
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  obtain ⟨hsrcM, hsrc0⟩ := tcbExtra0_memA he
  have hsrcOS : src ∈ OS := hext _ hsrcM hsrc0
  obtain ⟨ss', ps, hss1, hss2, hss3, -⟩ := J.toJStage3A.cnSlot_of_covA (hSC _ hsrcM hsrc0)
  have ess : κsrc = ss' :=
    cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hss1, Or.inl hss2⟩ (hκsrc.trans hss3.symm)
  subst ess
  obtain ⟨si', pi, hsi1, hsi2, hsi3, -⟩ := J.toJStage3A.cnSlot_of_covA hcov
  have esi : κs = si' :=
    cslotAddrA_inj J.j.1.place hAκ ⟨pi, hsi1, Or.inl hsi2⟩ (hκ.trans hsi3.symm)
  subst esi
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 4) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 4, by decide, rfl⟩⟩
  have hslotIdx : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER = cslotAddrA sl := by
    have h4 : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
    rw [slotIdx_addrA, h4]
    unfold cslotAddrA
    show _ = slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 4))
    rw [ofBl_tcbIdx 4 (by decide)]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok (cslotAddrA sl) := by
    rw [← hslotIdx]; exact tcb_slot_val _ _
  -- the source and the invoked slot are CNode slots, not the destination
  have hneS : src ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAsrc hAd (hκsrc.trans e)
    have e1 : specPtr ps = specPtr t := by rw [← hss1, h]
    rw [specPtr_inj e1, hthT] at hss2
    cases hss2
  have hneI : slot ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAκ hAd (hκ.trans e)
    have e1 : specPtr pi = specPtr t := by rw [← hsi1, h]
    rw [specPtr_inj e1, hthT] at hsi2
    cases hsi2
  obtain ⟨xr, heq, hset, D1, hdelWP⟩ := J.restartDelA s a σ m hPl hCnt hslot hcov hext P hCl hCs sl hAd
  obtain ⟨x', hx', -, hset', -⟩ := J.restartMachA hslot hcov hext
  have e1 : stUpdA σ σ.curThread xr .restart = stUpdA σ σ.curThread x' .restart := by
    have := Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hset.symm.trans hset'))
    exact (Prod.mk.inj this).2
  have hr : tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) := by
    unfold tcb.restart_caller
    rw [cur_thread_ok, bind_ok, heq]
  obtain ⟨⟨r, sd, ad⟩, hdel0, σd, Gd, Dd, hres, hW⟩ := spec_existsA hdelWP
  have sysd := J.sysDelSlotA hA hPl hslot hcov hext hcap layout.tcb.SLOT_TIMEOUT_HANDLER
    (by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]) hstall hr (r := r) (sd := sd) (ad := ad)
    (by rw [hslotIdx]; exact hdel0)
  have hCap : obj.Slot.cap st src s = ok (capA st s src) := capA_eq s src
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      (do
        let (r, sFinal, aFinal) ← tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t
          slot layout.tcb.SLOT_TIMEOUT_HANDLER (capA st s src) src
        ok (r, sFinal, aFinal)) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetTimeoutEndpoint_selectedA hstall he hCap hValid hr]
  rcases hres with ⟨hr1, hnull, hspec, hch⟩ | ⟨hr1, hspec⟩
  swap
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, tm⟩, hpre⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    have hdecP : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Err .Preempted, sd, ad) := by
      rw [hdecBase]
      simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]
    refine ⟨.Err .Preempted, sd, ad, hdecP, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw,
      Ac', Bf', stack', Jd, Or.inr ⟨rfl, fun _ => ?_, hpre.1, hpre.2.1, hpre.preExitA, tm.2.1⟩⟩
    rw [e1] at hspec
    have hSkip (k : Nat) : fl4InstallTcbCap (Z := Unit) (specPtr t) κs k none = Fl4Spec.NonDetE.returnOk () := rfl
    have hrk : (.ok (), stUpdA σ σ.curThread x' .restart) ∈
        ((NonDetE.returnOk (ε := Unit) ()).run (stUpdA σ σ.curThread x' .restart)).1 := by rw [run_returnOkD]; simp
    simp only [fl4InvokeTcb, hSkip]
    refine mem_bindE_okD (a := ()) (s' := stUpdA σ σ.curThread x' .restart) hrk ?_
    simp only [fl4InstallTcbCap]
    exact mem_bindE_errD (mem_bindE_errD hspec)
  subst hr1
  obtain ⟨⟨⟨-, X, sv⟩, -⟩, Binv, Own⟩ := hW
  obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
  rw [e1] at hspec
  have hkeepS : capA st sd src = .Endpoint p b sn rv g gr ∨ capA st sd src = .Null ∨ HomeZA st sd src := by
    rcases hch src hsrcOS hneS with h | h | h
    · exact Or.inl (h.trans hnc)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hkeepI : capA st sd slot = .Thread t ∨ capA st sd slot = .Null ∨ HomeZA st sd slot := by
    rcases hch slot hslot hneI with h | h | h
    · exact Or.inl (h.trans hcap)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hSV := tcbStillValid_keptA (st := st) sd t slot src hsrc0 p b sn rv g gr hkeepS hkeepI
  have hnotnull : capability.Cap.is_null (.Endpoint p b sn rv g gr) = ok false := rfl
  have hnSpec : absCapA (.Endpoint p b sn rv g gr) ≠ .nullCap := by simp [absCapA]
  -- the spec's two reads
  obtain ⟨cS, hgS, hcS⟩ := getCap_eqA Jd.j.1.st (show AbsSlotA Z.th κsrc from hAsrc)
  obtain ⟨cI, hgI, hcI⟩ := getCap_eqA Jd.j.1.st (show AbsSlotA Z.th κs from hAκ)
  rw [capAtA_eq (st := st), hκsrc] at hcS
  rw [capAtA_eq (st := st), hκ] at hcI
  have mS : (cS, σd) ∈ (getCap (Z := Unit) κsrc σd).1 := by rw [hgS]; exact Set.mem_singleton _
  have mI : (cI, σd) ∈ (getCap (Z := Unit) κs σd).1 := by rw [hgI]; exact Set.mem_singleton _
  have eS : capA st sd src = .Endpoint p b sn rv g gr → cS = absCapA (.Endpoint p b sn rv g gr) := fun h => by
    rw [h] at hcS
    exact (CapEqA.eq_abs hcS (fun _ _ _ h => by cases h)).symm
  have eI : capA st sd slot = .Thread t → cI = .threadCap (specPtr t) := fun h => by
    rw [h] at hcI
    exact (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
  have hsameT : fl4TcbSameObject (.threadCap (specPtr t)) (.threadCap (specPtr t)) := by
    simp [fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  have hsameE : fl4TcbSameObject (absCapA (.Endpoint p b sn rv g gr)) (absCapA (.Endpoint p b sn rv g gr)) := by
    simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
  by_cases hv : capA st sd src = .Endpoint p b sn rv g gr ∧ capA st sd slot = .Thread t
  swap
  · rw [decide_eq_false hv] at hSV
    have hdecOk : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), sd, ad) := by
      rw [hdecBase, hnc]
      simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, Bool.false_eq_true, ite_false]
    refine ⟨.Ok (), sd, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset', Gd, Q, R, hw, Ac', Bf',
      stack', Jd, Or.inl ⟨rfl, fun _ => ?_, Binv.1, Binv.2.1⟩⟩
    rw [hnc]
    refine tcbSetTimeoutEndpoint_specPostA ?_
    by_cases hS : capA st sd src = .Endpoint p b sn rv g gr
    · have hI : capA st sd slot ≠ .Thread t := fun h => hv ⟨hS, h⟩
      have hnT : ¬ fl4TcbSameObject (.threadCap (specPtr t)) cI := by
        rcases hkeepI with h | h | ⟨zt, k, h⟩
        · exact absurd h hI
        all_goals
          rw [h] at hcI
          rw [← CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)]
          simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
      exact tcbSlotSkip_invA hspec hnSpec mS (by rw [eS hS]; exact hsameE) mI hnT
    · have hnE : ¬ fl4TcbSameObject (absCapA (.Endpoint p b sn rv g gr)) cS := by
        rcases hkeepS with h | h | ⟨zt, k, h⟩
        · exact absurd h hS
        all_goals
          rw [h] at hcS
          rw [← CapEqA.eq_abs hcS (fun _ _ _ h => by cases h)]
          simp [absCapA, fl4TcbSameObject, fl4TcbFrame, sameObjectAs, sameRegionAs, isEpCap, isThreadCap, objRefOf]
      exact tcbSlotSkip_srcA hspec hnSpec mS hnE
  rw [decide_eq_true hv] at hSV
  obtain ⟨hS, hI⟩ := hv
  have hS' : capA st sd (cslotAddrA κsrc) = .Endpoint p b sn rv g gr := by rw [hκsrc]; exact hS
  have hP := Jd.j.1.place
  have hsrcSlot : IsSlotA Z.th (cslotAddrA κsrc) := hAsrc.isSlot J.j.1.place
  have hdOS : cslotAddrA sl ∈ OS := J.j5.2.1 _ (hAd.isSlot J.j.1.place)
  have hwf : CapWfA (.Endpoint p b sn rv g gr) := by
    have h := Jd.capWfA (y := cslotAddrA κsrc) hsrcSlot
    rwa [hS'] at h
  have hw' : CapRt.EncWf (.Endpoint p b sn rv g gr) := by
    have h : CapRt.EncWf (capAtA (L.mem sd) (cslotAddrA κsrc)) := CapRt.decodeF_encWf _ _
    rwa [capAtA_eq (st := st), hS'] at h
  have hno : ¬ IrqNodeA (L.ksb sd) (fl4Ptr sl.1) := by
    change ¬ IrqNodeA (L.ksb sd) (fl4Ptr (specPtr t))
    rw [fl4Ptr_specPtr]
    intro h
    have := Jd.j.1.place.irqK hthT h
    cases this
  have hdecIns : ∀ s2, cdt.insert st sd (.Endpoint p b sn rv g gr) (cslotAddrA κsrc) (cslotAddrA sl) = ok s2 →
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, ad) := fun s2 h2 => by
    rw [hκsrc] at h2
    rw [hdecBase, hnc]
    simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, h2, Bool.false_eq_true, ite_false, ite_true]
  have hdecFin := fun (s3 : S)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, ad)) (σ3 : Fl4SpecA64.State Unit) =>
    J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
      (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmDelQ])
      (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σ3 m
  obtain ⟨s2, σ2, hs2, hm, hbk, -, J2⟩ := JStage3A.capInsertTcbSlotA (hrd := RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h))) (J := Jd) κsrc sl (ps := ps) ⟨hss1, hss2⟩
    (t0 := t) hthT (i := 4) (by decide) (by decide) (by decide) hsl
    (by rw [hS']; simp) (by exact hnull) (J.delCanA _ hdOS)
    (nc := .Endpoint p b sn rv g gr) (anc := absCapA (.Endpoint p b sn rv g gr)) (fun h => by cases h) (fun _ => hVf) hwf (CapEqA.of_abs rfl) hw' (by simp)
    (by rw [hS']; exact .refl _) (by rw [hS']; exact UA.refl _) (by rw [hS']; trivial) (by rw [hS'])
    (by rw [hS']) (by rw [hS']; exact Or.inl rfl)
    (fun r b' rs h hb => by
      rw [hS'] at h
      rcases h with h | h <;> rw [h] <;> first | rfl | (simp [absCapA] at h))
    (fun i h => by rw [hS'] at h; cases h) (fun i h => by cases h) (fun i h => by cases h)
    (fun q k j h => by rw [hS'] at h; cases h) (fun h => by rw [hS'] at h; cases h) (Or.inl hno)
    (fun h => by rwa [hS'] at h)
    ⟨fun _ _ h => by simp [absCapA] at h, fun _ h => by simp [absCapA] at h,
      fun _ _ _ h => by simp [absCapA] at h⟩
    (fun s2 h2 => by
      obtain ⟨-, -, -, hsym, -⟩ := hdecFin s2 (hdecIns s2 h2) σd
      exact hsym)
    (fun s2 h2 => by
      obtain ⟨-, -, hsys, -⟩ := hdecFin s2 (hdecIns s2 h2) σd
      exact hsys)
    (fun s2 σ2 h2 _ => by
      obtain ⟨-, -, -, -, -, -, j7⟩ := hdecFin s2 (hdecIns s2 h2) σ2
      exact j7)
  have hdecOk := hdecIns s2 hs2
  have wk := (capInsert_skA _ _ _ σd ((), σ2) hm).toDWkA
  have B2 := BodyOKA.stepA Binv (delStep_ofKeepA hbk wk.off wk.ctSc)
  refine ⟨.Ok (), s2, ad, hdecOk, x', stUpdA σ σ.curThread x' .restart, σ2, hx', rfl, hset', _, Q, R, hw, Ac', Bf',
    stack', J2, Or.inl ⟨rfl, fun _ => ?_, B2.1, B2.2.1⟩⟩
  rw [hnc]
  refine tcbSetTimeoutEndpoint_specPostA ?_
  have eSa : absCapA (capA st sd (cslotAddrA κsrc)) = absCapA (.Endpoint p b sn rv g gr) := by rw [hS']
  exact tcbSlotInsert_specA hspec hnSpec mS (by rw [eS hS]; exact hsameE) mI (by rw [eI hI]; exact hsameT) hm

end

end

end Fl4ProofsA64.P3
