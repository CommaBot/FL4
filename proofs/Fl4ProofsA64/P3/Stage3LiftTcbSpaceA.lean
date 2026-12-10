/-
P3 (aarch64, A64-P4 `tcbcfg`, CP2): **TCB SetSpace at the record**.

`decode_set_space` with three extra slots (fault handler `fs`, CSpace root `cs`, VSpace root `vs`), both roots derived and a
valid fault handler: `restart_caller`, then the three `install_tcb_cap`s (slot 3 fault handler, slot 0 CSpace root, slot 1
VSpace root; `thread_control_caps` flags `SPACE | FAULT`), chained by `TcbMidA.chainStepA` from the chain start
`JSyscallA.tcbChainStartA`.

* **`JSyscallA.setSpaceA`**: the arm. The target may be the caller. `TcbChainOutA`'s `Ok` outcome carries `BodyEndA`; its
  `Preempted` outcome (at slot 3, 0 or 1) carries `BodyPreA`, `PreExitA`, `Clock` and the record at the preempted state.

The three new caps: `fs` itself (`Null`, or an endpoint handler), the CNode root with its new guard (`tcbInsKA_cnodeA`), the
VSpace root (`tcbInsKA_selfA`, a native or Stage-2 root). Named premises: those of `JSyscallA.restartDelA`, [P]
`ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, [S] `h1`. The `Err` returns before the restart are not lifted. The
decode's derive facts (`hcc`, `hccap`, `hvc`, `hvdr`) are state facts implied by `hRoots`. New module.
-/
import Fl4ProofsA64.P3.Stage3TcbChainHelpA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
theorem tcbExtra1_memA {c : tcb.Ctx} {n : U64} {src : U64}
    (he : tcb.extra_with_length c 1#usize n = ok (.Ok src)) : src ∈ c.extra.val ∧ src ≠ 0#u64 := by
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
      obtain ⟨v, hv, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec c.extra 1#usize (by simp [hlen]))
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

theorem capEnc_ofA (s : S) (x : U64) {c : capability.Cap} (h : capA st s x = c) : CapRt.EncWf c := by
  have h' : CapRt.EncWf (capAtA (L.mem s) x) := CapRt.decodeF_encWf _ _
  rwa [capAtA_eq (st := st), h] at h'

theorem tcbSlotRootA (t idx : U64) (i : Nat) (hi : idx.val = i) (hi7 : i < 7) :
    obj.Tcb.slot t idx = ok (cslotAddrA (specPtr t, tcbCnodeIndex i)) := by
  have hslotIdx : slotIdx t idx = cslotAddrA (specPtr t, tcbCnodeIndex i) := by
    rw [slotIdx_addrA, hi]
    unfold cslotAddrA
    show _ = slotAddrA (specPtr t) (Fl4SpecA64.ofBl (tcbCnodeIndex i))
    rw [ofBl_tcbIdx i (by omega)]
  rw [← hslotIdx]
  exact tcb_slot_val _ _

section arm
variable {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 32000000 in
/-- **TCB SetSpace at a syscall entry** (module docstring). -/
theorem JSyscallA.setSpaceA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t fs cs vs cdata vdata : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetSpace)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 2#u64 = ok (.Ok fs))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 2#u64 = ok (.Ok cs))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 2#u64 = ok (.Ok vs))
    (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
    (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
    {ccap vcap : capability.Cap}
    (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
    (hfhv : faults.valid_fault_handler (capA st s fs) = ok true)
    {p r gs g gs' g' : U64} (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
    (hwfc : CapWfA ccap) (hencc : CapRt.EncWf ccap)
    (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
    (hvdr : ∀ s' : S, objects.derive_cap st s' vs vcap = ok (.Ok vcap))
    {κs κfs κcs κvs : CslotPtr}
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAf : AbsSlotA Z.th κfs) (hκf : cslotAddrA κfs = fs)
    (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
    (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    ∃ (xc : Fl4SpecA64.Tcb) (σ1 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb xc) ∧
      σ1 = stUpdA σ σ.curThread xc .restart ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      TcbChainOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa σ σ1
        (.threadControlCaps (specPtr t) κs (some (absCapA (capA st s fs), κfs)) none
          (some (absCapA ccap, κcs)) (some (absCapA vcap, κvs)) none) r s3 a3 := by
  subst hccap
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
  obtain ⟨hfM, hf0⟩ := tcbExtra0_memA he0
  obtain ⟨hcM, hc0⟩ := tcbExtra1_memA he1
  obtain ⟨hvM, hv0⟩ := tcbExtra2_memA he2
  have hfOS : fs ∈ OS := hext _ hfM hf0
  have hcOS : cs ∈ OS := hext _ hcM hc0
  have hvOS : vs ∈ OS := hext _ hvM hv0
  obtain ⟨psf, hCf⟩ := J.toJStage3A.tcbSrcCnA (hSC _ hfM hf0) hAf hκf
  obtain ⟨psc, hCc⟩ := J.toJStage3A.tcbSrcCnA (hSC _ hcM hc0) hAc hκc
  obtain ⟨psv, hCv⟩ := J.toJStage3A.tcbSrcCnA (hSC _ hvM hv0) hAv hκv
  obtain ⟨psI, hCI⟩ := J.toJStage3A.tcbSrcCnA hcov hAκ hκ
  have hP := J.j.1.place
  have nef : ∀ i : Nat, i < 7 → fs ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκf]; exact tcbSlotNeA hP hi hAf hCf hthT
  have nec : ∀ i : Nat, i < 7 → cs ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκc]; exact tcbSlotNeA hP hi hAc hCc hthT
  have nev : ∀ i : Nat, i < 7 → vs ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκv]; exact tcbSlotNeA hP hi hAv hCv hthT
  have neI : ∀ i : Nat, i < 7 → slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκ]; exact tcbSlotNeA hP hi hAκ hCI hthT
  have hag0 : FrAgA st OS (∅ : Set U64) s σ := fun _ h => absurd h (Set.notMem_empty _)
  obtain ⟨x, hkx, hr, hcapK, hset, Md0, Vc, Ub, Pt, Ac1, K0, Ty, I, R0⟩ :=
    J.tcbChainStartA hA hPl hCnt hCl hag0 hslot hcov hext hcap hstall
  have hCapf : obj.Slot.cap st fs s = ok (capA st s fs) := capA_eq s fs
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.thread_control_caps st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot (capA st s fs, fs)
        (capability.Cap.Null, 0#u64) (.CNode p r gs' g', cs) (vcap, vs) 0#u64 (capability.Cap.Null, 0#u64)
        (tcb.UPDATE_SPACE ||| tcb.UPDATE_FAULT) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    exact tcbSetSpace_selectedA hstall he0 he1 he2 hcd hvd hRoots hCapf hfhv hr
  have hfhK := nullOrEp_validFhA J.toJStage3A.capTy hfOS hfhv
  have hdrvF : capA st s fs ≠ .Null → ∀ s' : S, objects.derive_cap st s' fs (capA st s fs) = ok (.Ok (capA st s fs)) ∨
      ∃ p r gs g gs' g', capA st s fs = .CNode p r gs g ∧ capA st s fs = .CNode p r gs' g' := fun hn s' => by
    rcases hfhK with h | ⟨ep, b0, b1, b2, b3, b4, h, -⟩
    · exact absurd h hn
    · exact Or.inl (by rw [h]; simp [objects.derive_cap])
  have hKf : capA st s fs ≠ .Null →
      TcbInsKA H Z.th m n 3 (capA st s fs) (capA st s fs) (absCapA (capA st s fs)) := fun hn => by
    have hk : TcbK (capA st s fs) := by
      rcases hfhK with h | ⟨ep, b0, b1, b2, b3, b4, h, -⟩
      · exact absurd h hn
      · rw [h]; exact Or.inl ⟨_, _, _, _, _, _, rfl⟩
    exact tcbInsKA_selfA hk (by
      rcases hfhK with h | ⟨ep, b0, b1, b2, b3, b4, h, -⟩
      · exact absurd h hn
      · rw [h]; exact RootDerivA.of_no (NoRootKindA.of_ne (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) (NoPtKindA.of_ne (fun _ _ _ _ h => by cases h))) (fun _ => hfhK) (fun _ => hfhv)
  have hncf : capA st s fs ≠ .Null → TcbK (capA st s fs) ∧ CapRt.EncWf (capA st s fs) := fun hn =>
    ⟨(hKf hn).kind, capEnc_ofA s fs rfl⟩
  -- the three steps
  obtain ⟨r3, s2, a1, σ2, h3, R3, o3⟩ := Md0.chainStepA (t := t) (idx := layout.tcb.SLOT_FAULT_HANDLER) (slot := slot)
    (src := fs) (i := 3) hA hPl P hCs I R0 hthT (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (by decide) (by decide)
    (by decide) hidles (tcbSlotRootA t _ 3 (by simp [layout.tcb.SLOT_FAULT_HANDLER]) (by decide)) hAκ hκ (ps := psf)
    hCf hκf hf0 hfOS hslot (nef 3 (by decide)) (neI 3 (by decide))
    (fun h => by rw [h]; rfl) hKf hdrvF hncf (Or.inl (hcapK fs hfOS)) (Or.inl ((hcapK slot hslot).trans hcap))
  rcases o3 with ⟨hr3, hspec3, hch3, hdd3, Gi3, Q3, Rl3, hw3, Ac3, Bf3, stack3, Md3⟩ |
    ⟨hr3, hspec3, hpp3, hcur3, hpre3, hclk3, Gi3, Q3, Rl3, hw3, Ac3, Bf3, stack3, Jd3⟩
  swap
  · subst hr3
    refine ⟨.Err .Preempted, s2, a1, hdecBase.trans (tcbCaps_space_pre3A h3), x, stUpdA σ σ.curThread x .restart, hkx,
      rfl, hset, σ2, Gi3, Q3, Rl3, hw3, Ac3, Bf3, stack3, Jd3, Or.inr ⟨rfl, ?_, hpp3, hcur3, hpre3, hclk3⟩⟩
    exact setSpace_specPre3A hspec3
  subst hr3
  -- slot 0: the CSpace root
  obtain ⟨r0, s4, a2, σ3, h0, R0', o0⟩ := Md3.chainStepA (t := t) (idx := layout.tcb.SLOT_CTABLE) (slot := slot)
    (src := cs) (i := 0) hA hPl P hCs I R3 hthT (by simp [layout.tcb.SLOT_CTABLE]) (by decide) (by decide)
    (by decide) hidles (tcbSlotRootA t _ 0 (by simp [layout.tcb.SLOT_CTABLE]) (by decide)) hAκ hκ (ps := psc)
    hCc hκc hc0 hcOS hslot (nec 0 (by decide)) (neI 0 (by decide)) (c0 := .CNode p r gs g)
    (fun h => by cases h) (fun _ => tcbInsKA_cnodeA (by decide) hwfc hencc)
    (fun _ _ => Or.inr ⟨p, r, gs, g, gs', g', rfl, rfl⟩)
    (fun _ => ⟨Or.inr (Or.inl ⟨_, _, _, _, rfl⟩), hencc⟩)
    (chgZ_keepA (hch3 cs hcOS (nec 3 (by decide))) (Or.inl ((hcapK cs hcOS).trans hcc)))
    (chgZ_keepA (hch3 slot hslot (neI 3 (by decide))) (Or.inl ((hcapK slot hslot).trans hcap)))
  rcases o0 with ⟨hr0, hspec0, hch0, hdd0, Gi0, Q0, Rl0, hw0, Ac0, Bf0, stack0, Md0'⟩ |
    ⟨hr0, hspec0, hpp0, hcur0, hpre0, hclk0, Gi0, Q0, Rl0, hw0, Ac0, Bf0, stack0, Jd0⟩
  swap
  · subst hr0
    refine ⟨.Err .Preempted, s4, a2, hdecBase.trans (tcbCaps_space_pre0A h3 h0), x, stUpdA σ σ.curThread x .restart,
      hkx, rfl, hset, σ3, Gi0, Q0, Rl0, hw0, Ac0, Bf0, stack0, Jd0, Or.inr ⟨rfl, ?_, hpp0, hcur0.trans Md3.body.2.1, hpre0, hclk0⟩⟩
    exact setSpace_specPre0A hspec3 hspec0
  subst hr0
  -- slot 1: the VSpace root
  obtain ⟨r1, s6, a3, σ4, h1', R1', o1⟩ := Md0'.chainStepA (t := t) (idx := layout.tcb.SLOT_VTABLE) (slot := slot)
    (src := vs) (i := 1) hA hPl P hCs I R0' hthT (by simp [layout.tcb.SLOT_VTABLE]) (by decide) (by decide)
    (by decide) hidles (tcbSlotRootA t _ 1 (by simp [layout.tcb.SLOT_VTABLE]) (by decide)) hAκ hκ (ps := psv)
    hCv hκv hv0 hvOS hslot (nev 1 (by decide)) (neI 1 (by decide)) (c0 := vcap)
    (fun h => by rw [h]; rfl) (fun _ => tcbInsKA_selfA hvk (rootDerivA_of_derive (hvdr s)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun _ s' => Or.inl (hvdr s')) (fun _ => ⟨hvk, capEnc_ofA s vs hvc⟩)
    (chgZ_keepA ((hch3 vs hvOS (nev 3 (by decide))).trans (hch0 vs hvOS (nev 0 (by decide))))
      (Or.inl ((hcapK vs hvOS).trans hvc)))
    (chgZ_keepA ((hch3 slot hslot (neI 3 (by decide))).trans (hch0 slot hslot (neI 0 (by decide))))
      (Or.inl ((hcapK slot hslot).trans hcap)))
  rcases o1 with ⟨hr1, hspec1, hch1, hdd1, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Md1⟩ |
    ⟨hr1, hspec1, hpp1, hcur1, hpre1, hclk1, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Jd1⟩
  swap
  · subst hr1
    refine ⟨.Err .Preempted, s6, a3, hdecBase.trans (tcbCaps_space_pre1A h3 h0 h1'), x,
      stUpdA σ σ.curThread x .restart, hkx, rfl, hset, σ4, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Jd1,
      Or.inr ⟨rfl, ?_, hpp1, hcur1.trans Md0'.body.2.1, hpre1, hclk1⟩⟩
    exact setSpace_specPre1A hspec3 hspec0 hspec1
  subst hr1
  refine ⟨.Ok (), s6, a3, hdecBase.trans (tcbCaps_space_okA h3 h0 h1'), x, stUpdA σ σ.curThread x .restart, hkx, rfl,
    hset, σ4, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Md1.J, Or.inl ⟨rfl, setSpace_specA hspec3 hspec0 hspec1, ?_⟩⟩
  exact ⟨Md1.body.1, Md1.body.2.1⟩

end arm

end

end

end Fl4ProofsA64.P3
