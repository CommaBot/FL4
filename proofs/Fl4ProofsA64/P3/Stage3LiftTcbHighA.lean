/-
P3 (aarch64, A64-P4 `tcbcfg`, CP1): **TCB SetHighVSpace at the record**.

`decode_set_high_vspace` with extra slot 0 holding `Null` or a mapped `HighVSpace` cap whose ASID still names it:
`restart_caller`, then `install_tcb_cap` of TCB slot 6 (`restartDelA`'s deletion, `installTcbCapA`).

* **`setHighVSpaceCapA`**: the two admitted source caps (`Null`, or the live window), with the `find_high_asid` hit.
* **`TcbHighOutA`**: `TcbDelOutA`'s shape for the spec's `invoke_set_high_vspace` (`fl4Invocation`'s own constructor, not
  `invoke_tcb`).
* **`JSyscallA.setHighVSpaceA`**: the arm. The target may be the caller.

Named premises: those of `JSyscallA.restartDelA`, [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, [S] `h1`.
The `Err` returns before the deletion are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbInstallA
import Fl4ProofsA64.P3.Stage3TcbPreExitA
import Fl4ProofsA64.P3.TcbInvokeHighSelectA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem tcbExtraSome_memA {c : tcb.Ctx} {src : U64} (he : tcb.extra c 0#usize = ok (some src)) :
    src ∈ c.extra.val ∧ src ≠ 0#u64 := by
  unfold tcb.extra at he
  split at he
  · cases okinj he
  obtain ⟨y, hy, he⟩ := bind_eq_ok he
  obtain ⟨b, hb, he⟩ := bind_eq_ok he
  have hlen : c.extra.val.length = 3 := by simp
  have hm : y ∈ c.extra.val := by
    obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec c.extra 0#usize (by simp [hlen]))
    have ev : v = y := okinj (hv.symm.trans hy)
    rw [← ev, e]
    exact List.getElem_mem _
  unfold obj.Slot.is_null at hb
  have hb' : b = decide (y = 0#u64) := (okinj hb).symm
  by_cases h0 : y = 0#u64
  · rw [hb', decide_eq_true h0, if_pos rfl] at he
    cases okinj he
  · rw [hb', decide_eq_false h0] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    have e := Option.some.inj (okinj he)
    exact e ▸ ⟨hm, h0⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The source caps SetHighVSpace admits** (module docstring): `Null`, or a mapped window whose ASID names it. -/
def setHighVSpaceCapA (st : machine.Store S) [L : LawfulStore st] (s : S) (src : U64) : Prop :=
  capA st s src = .Null ∨
    ∃ p asid, capA st s src = .HighVSpace p true asid ∧ vspace.find_high_asid st s asid = ok (.Ok p)

/-- **`TcbDelOutA` for the spec's `invoke_set_high_vspace`** (module docstring), `Inv κs` the invocation at the invoked
slot `κs`. -/
def TcbHighOutA (st : machine.Store S) [L : LawfulStore st] (AR : A → HwRootA → Prop)
    (Clock : A → Fl4SpecA64.MachineState → Prop) (Z : XSetsA) (H : Heap)
    (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat) (N E Rp : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64) (n : Nat) (m : McState)
    (ar : machine.Arch A) (ipa : U64) (s : S) (a : A) (σ : State Unit)
    (Inv : CslotPtr → SetHighVSpaceInvocation) (κs : CslotPtr) (r : core.result.Result Unit error.Exc) (s3 : S)
    (a3 : A) : Prop :=
  ∃ xc σ1 σ3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ (G' : MdbGhostA) (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
      (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
      JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
        (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m ∧
      ((r = .Ok () ∧ (.ok (), σ3) ∈ ((invokeSetHighVSpace (Z := Unit) (Inv κs)).run σ1).1 ∧
          Sched.BodyEndA σ σ3 m) ∨
        (r = .Err .Preempted ∧ (.error (), σ3) ∈ ((invokeSetHighVSpace (Z := Unit) (Inv κs)).run σ1).1 ∧
          BodyPreA σ3 m ∧ σ3.curThread = σ.curThread ∧ PreExitA σ3 ∧ Clock a3 σ3.machineState))

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 8000000 in
/-- **TCB SetHighVSpace at a syscall entry** (module docstring). -/
theorem JSyscallA.setHighVSpaceA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetHighVSpace)
    (he : tcb.extra ⟨len, buf, call, slot, extra⟩ 0#usize = ok (some src))
    (hsrc : setHighVSpaceCapA st s src)
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbHighOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun κs => ⟨specPtr t, κs, absCapA (capA st s src), κsrc⟩) κs r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  have hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t := by
    obtain ⟨cI, hgI, hcI⟩ := getCap_eqA J.j.1.st hAκ
    rw [capAtA_eq (st := st), hκ, hcap] at hcI
    have eI : cI = .threadCap (specPtr t) := (CapEqA.eq_abs hcI (fun _ _ _ h => by cases h)).symm
    have hcapS : specCapAtA σ κs = some (.threadCap (specPtr t)) := by
      rw [← eI]; exact (getCap_outA (c := cI) (σ' := σ) (by rw [hgI]; exact rfl)).2
    exact fun c hc e => (J.sidle.f6 κs).1 c hc (e ▸ hcapS)
  obtain ⟨hsrcM, hsrc0⟩ := tcbExtraSome_memA he
  have hsrcOS : src ∈ OS := hext _ hsrcM hsrc0
  obtain ⟨ss', ps, hss1, hss2, hss3, -⟩ := J.toJStage3A.cnSlot_of_covA (hSC _ hsrcM hsrc0)
  have ess : κsrc = ss' :=
    cslotAddrA_inj J.j.1.place hAsrc ⟨ps, hss1, Or.inl hss2⟩ (hκsrc.trans hss3.symm)
  subst ess
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 6) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 6, by decide, rfl⟩⟩
  have h6 : layout.tcb.SLOT_HIGH_VSPACE.val = 6 := by simp [layout.tcb.SLOT_HIGH_VSPACE]
  have hslotIdx : slotIdx t layout.tcb.SLOT_HIGH_VSPACE = cslotAddrA sl := by
    rw [slotIdx_addrA, h6]
    unfold cslotAddrA
    show _ = slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex 6))
    rw [ofBl_tcbIdx 6 (by decide)]
  have hdest : obj.Tcb.slot t layout.tcb.SLOT_HIGH_VSPACE = ok (cslotAddrA sl) := by
    rw [← hslotIdx]; exact tcb_slot_val _ _
  have hneS : src ≠ cslotAddrA sl := fun e => by
    have h := cslotAddrA_inj J.j.1.place hAsrc hAd (hκsrc.trans e)
    have e1 : specPtr ps = specPtr t := by rw [← hss1, h]
    rw [specPtr_inj e1, hthT] at hss2
    cases hss2
  have hneI : slot ≠ cslotAddrA sl := fun e => by
    obtain ⟨si', pi, hsi1, hsi2, hsi3, -⟩ := J.toJStage3A.cnSlot_of_covA hcov
    have h := cslotAddrA_inj J.j.1.place (show AbsSlotA Z.th si' from ⟨pi, hsi1, Or.inl hsi2⟩) hAd (hsi3.trans e)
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
  have sysd := J.sysDelSlotA hA hPl hslot hcov hext hcap layout.tcb.SLOT_HIGH_VSPACE
    (by rw [h6]; decide) hstall hr (r := r) (sd := sd) (ad := ad) (by rw [hslotIdx]; exact hdel0)
  have hCap : obj.Slot.cap st src s = ok (capA st s src) := capA_eq s src
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot layout.tcb.SLOT_HIGH_VSPACE
        (capA st s src) src := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    rcases hsrc with hn | ⟨p, asid, hc, hfind⟩
    · rw [hn]
      exact tcbSetHighVSpace_clearA hstall he (hCap.trans (by rw [hn])) hr
    · rw [hc]
      exact tcbSetHighVSpace_liveA hstall he (hCap.trans (by rw [hc])) hfind
        (by simp [objects.derive_cap]) hr
  rcases hres with ⟨hr1, hnull, hspec, hch⟩ | ⟨hr1, hspec⟩
  swap
  · subst hr1
    obtain ⟨⟨⟨-, X, sv⟩, tm⟩, hpre⟩ := hW
    obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
    rw [e1] at hspec
    obtain ⟨hR, hS⟩ := tcbInstallCap_preemptedA (target := t) (src := src) (nc := capA st s src) (κs := κs)
      (κsrc := κsrc) (anc := absCapA (capA st s src)) hdest hdel0 hspec
    refine ⟨.Err .Preempted, sd, ad, hdecBase.trans hR, x', stUpdA σ σ.curThread x' .restart, σd, hx', rfl, hset',
      Gd, Q, R, hw, Ac', Bf', stack', Jd, Or.inr ⟨rfl, hS, hpre.1, hpre.2.1, hpre.preExitA, tm.2.1⟩⟩
  subst hr1
  obtain ⟨⟨⟨-, X, sv⟩, -⟩, Binv, -⟩ := hW
  obtain ⟨Q, R, hw, Ac', Bf', stack', Jd⟩ := X.toStage3A sysd.1 sysd.2 sv
  rw [e1] at hspec
  have hkeep : ∀ y ∈ OS, y ≠ cslotAddrA sl → ∀ c, capA st s y = c →
      capA st sd y = c ∨ capA st sd y = .Null ∨ HomeZA st sd y := fun y hy hne c e => by
    rcases hch y hy hne with h | h | h
    · exact Or.inl (h.trans e)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hK : capA st s src ≠ .Null →
      TcbInsKA H Z.th m n 6 (capA st s src) (capA st s src) (absCapA (capA st s src)) := fun hn => by
    rcases hsrc with h | ⟨p, asid, hc, -⟩
    · exact absurd h hn
    · rw [hc]
      exact tcbInsKA_selfA (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))))
        (RootDerivA.of_p1 ⟨fun _ => rfl, by rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h⟩)
        (fun h => by cases h) (fun h => absurd h (by decide))
  have hdecOk := fun (s3 : S)
      (hR : tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot
        layout.tcb.SLOT_HIGH_VSPACE (capA st s src) src = ok (.Ok (), s3, ad)) => hdecBase.trans hR
  have hdecFin := fun (s3 : S)
      (hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s3, ad)) (σ3 : Fl4SpecA64.State Unit) =>
    J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
      (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmDelQ])
      (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hd σ3 m
  have hP1 : capA st s src ≠ .Null → capA st sd src = capA st s src → capA st sd slot = .Thread t →
      TcbInsP1A st ar hPl.ipa { Z with G := Gd, Q := Q, R := R, hw := hw } H OS ia ie m sd σd (capA st s src)
        (absCapA (capA st s src)) κsrc sl := by
    intro hn hS hI s2 h2
    rw [hκsrc] at h2
    have hnotnull : capability.Cap.is_null (capA st s src) = ok false := by
      generalize capA st s src = c at hn
      cases c <;> first | rfl | exact absurd rfl hn
    have hSV : tcb.still_valid st sd t slot (capA st s src) src = ok true := by
      have hnl : obj.Slot.is_null src = ok false := by unfold obj.Slot.is_null; rw [decide_eq_false hsrc0]
      rw [tcbStillValid_liveA sd t slot src _ (capA st sd src) hnl (capA_eq sd src), capA_eq sd slot, hS,
        (hK hn).same, bind_ok, if_pos rfl, bind_ok, hI]
      simp [objects.same_object_as, objects.same_region_as]
    have hd : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, ad) := hdecOk s2 (by
      simp only [tcb.install_tcb_cap, hdest, hdel0, bind_ok, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, hnotnull, hSV, h2, Bool.false_eq_true, ite_false, ite_true])
    obtain ⟨-, -, hsys, hsym, -, -, -⟩ := hdecFin s2 hd σd
    refine ⟨hsym, hsys, fun σ2 _ => ?_⟩
    obtain ⟨-, -, -, -, -, -, j7⟩ := hdecFin s2 hd σ2
    exact j7
  obtain ⟨s2, σ2, Gi, hR, hS, J2, hbk, dsk, -⟩ := Jd.installTcbCapA (t := t) (i := 6) (slot := slot) (src := src)
    hthT (by decide) (by decide) hidles hdest hdel0 hspec hnull (J.delCanA _ (J.j5.2.1 _ (hAd.isSlot J.j.1.place)))
    (κs := κs) (κsrc := κsrc) hAκ hκ (ps := ps) ⟨hss1, hss2⟩ hκsrc hsrc0
    (nc := capA st s src) (c0 := capA st s src) (anc := absCapA (capA st s src))
    (fun h => by rw [h]; rfl) hK (hkeep src hsrcOS hneS _ rfl) (hkeep slot hslot hneI _ hcap) hP1
  have wk := dsk.toDWkA
  have B2 := BodyOKA.stepA Binv (delStep_ofKeepA hbk wk.off wk.ctSc)
  exact ⟨.Ok (), s2, ad, hdecOk s2 hR, x', stUpdA σ σ.curThread x' .restart, σ2, hx', rfl, hset', Gi, Q, R, hw, Ac', Bf',
    stack', J2, Or.inl ⟨rfl, hS, B2.1, B2.2.1⟩⟩

end

end

end Fl4ProofsA64.P3
