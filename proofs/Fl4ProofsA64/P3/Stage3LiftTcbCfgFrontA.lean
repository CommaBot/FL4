/-
P3 (aarch64, A64-P4 `tcbcfg`, CP3): **TCB Configure, the front of the chain**.

`decode_configure` with extra slots (CSpace root `cs`, VSpace root `vs`, buffer frame `bs`): `restart_caller`, then the
slot-0 and slot-1 `install_tcb_cap`s (`thread_control_caps` flags `SPACE | IPC_BUFFER`), chained by `TcbMidA.chainStepA`
from `JSyscallA.tcbChainStartA`; the buffer step (`install_buffer`) follows in `TcbMidA.bufStepA`.

* `configure_spec{Pre0,Pre1,}A`: the spec's `invoke_tcb` of a Configure from the outcomes of its two root installs (and the
  frame-cap install).
* **`JSyscallA.configFrontA`**: the front. Either a root install is preempted (the whole decode is `Err Preempted`, with the
  spec's error), or both succeed and the record is at the mid state `Md1` with the install equations.

Named premises as for `JSyscallA.setSpaceA`. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbSpaceA
import Fl4ProofsA64.P3.Stage3TcbConfigSelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section spec
variable {σ1 σ2 σ3 σ4 σ5 : Fl4SpecA64.State Unit} {t : ObjRef} {κs : CslotPtr} {c0 v0 : Cap × CslotPtr}
  {bf : Option (VSpaceRef × Option (Cap × CslotPtr))}

theorem configure_specPre0A
    (h0 : (.error (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ1).1) :
    (.error (), σ2) ∈ ((fl4InvokeTcb (.threadControlCaps t κs none none (some c0) (some v0) bf)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip]
  rw [run_bind_okD (run_returnOkD () σ1), run_bind_okD (run_returnOkD () σ1)]
  exact mem_bindE_errD h0

theorem configure_specPre1A
    (h0 : (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ1).1)
    (h1 : (.error (), σ3) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 1 (some v0)).run σ2).1) :
    (.error (), σ3) ∈ ((fl4InvokeTcb (.threadControlCaps t κs none none (some c0) (some v0) bf)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip]
  rw [run_bind_okD (run_returnOkD () σ1), run_bind_okD (run_returnOkD () σ1)]
  refine mem_bindE_okD h0 ?_
  exact mem_bindE_errD h1

/-- Both roots installed, the frame cap installed (`hf`): the whole `invoke_tcb` succeeds. -/
theorem configure_specA
    (h0 : (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ1).1)
    (h1 : (.ok (), σ3) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 1 (some v0)).run σ2).1)
    (hf : (.ok (), σ4) ∈ ((fl4InstallTcbFrameCap (Z := Unit) t κs bf).run σ3).1) :
    (.ok [], σ4) ∈ ((fl4InvokeTcb (.threadControlCaps t κs none none (some c0) (some v0) bf)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip]
  rw [run_bind_okD (run_returnOkD () σ1), run_bind_okD (run_returnOkD () σ1)]
  refine mem_bindE_okD h0 ?_
  refine mem_bindE_okD h1 ?_
  refine mem_bindE_okD hf ?_
  rw [run_returnOkD]
  simp

/-- The frame-cap install fails (`Preempted`). -/
theorem configure_specPreFA
    (h0 : (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 0 (some c0)).run σ1).1)
    (h1 : (.ok (), σ3) ∈ ((fl4InstallTcbCap (Z := Unit) t κs 1 (some v0)).run σ2).1)
    (hf : (.error (), σ4) ∈ ((fl4InstallTcbFrameCap (Z := Unit) t κs bf).run σ3).1) :
    (.error (), σ4) ∈ ((fl4InvokeTcb (.threadControlCaps t κs none none (some c0) (some v0) bf)).run σ1).1 := by
  have hSkip (n : Nat) : fl4InstallTcbCap (Z := Unit) t κs n none = Fl4Spec.NonDetE.returnOk () := rfl
  simp only [fl4InvokeTcb, hSkip]
  rw [run_bind_okD (run_returnOkD () σ1), run_bind_okD (run_returnOkD () σ1)]
  refine mem_bindE_okD h0 ?_
  refine mem_bindE_okD h1 ?_
  exact mem_bindE_errD hf

end spec

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64}

set_option maxHeartbeats 32000000 in
/-- **The front of TCB Configure at a syscall entry** (module docstring). -/
theorem JSyscallA.configFrontA [PlainStore st]
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ) (hCl : Clock a σ.machineState) (hag : FrAgA st OS Ag s σ)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot len buf t cs vs : U64} {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 3#u64 = ok (.Ok cs))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 3#u64 = ok (.Ok vs))
    {ccap vcap : capability.Cap}
    (hcc : ∃ p r gs g gs' g', capA st s cs = .CNode p r gs g ∧ ccap = .CNode p r gs' g')
    (hwfc : CapWfA ccap) (hencc : CapRt.EncWf ccap)
    (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
    (hvdr : ∀ s' : S, objects.derive_cap st s' vs vcap = ok (.Ok vcap))
    {κs κcs κvs : CslotPtr}
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
    (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs) :
    ∃ (x : Fl4SpecA64.Tcb) (σ1 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) ∧
      σ1 = stUpdA σ σ.curThread x .restart ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      tcb.restart_caller st s = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      -- a root install is preempted
      ((∀ (flags : U64) (baddr : U64) (bufCap : capability.Cap × obj.Slot),
          flags = (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) →
          ∃ (s' : S) (a' : A) (σ' : Fl4SpecA64.State Unit) (G' : MdbGhostA) (Q : U64 → U64 → List U64) (R : U64 → List U64)
            (hw : HwRootA) (Ac' : Set U64) (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
            tcb.thread_control_caps st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot
              (capability.Cap.Null, 0#u64) (capability.Cap.Null, 0#u64) (ccap, cs) (vcap, vs) baddr bufCap flags =
              ok (.Err .Preempted, s', a') ∧
            JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
              (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s' a' σ' m ∧
            BodyPreA σ' m ∧ σ'.curThread = σ.curThread ∧ PreExitA σ' ∧ Clock a' σ'.machineState ∧
            ∀ bf, (.error (), σ') ∈ ((fl4InvokeTcb (.threadControlCaps (specPtr t) κs none none
              (some (absCapA ccap, κcs)) (some (absCapA vcap, κvs)) bf)).run σ1).1) ∨
       -- both roots installed
       (∃ (s4 s6 : S) (a2 a3 : A) (σ2 σ4 : Fl4SpecA64.State Unit) (G' : MdbGhostA) (Q : U64 → U64 → List U64)
          (R1 : U64 → List U64) (hw : HwRootA) (Ac' : Set U64) (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64)
          (Vc Ub Pt Ac1 : Set U64) (K0 : capability.Cap → Prop) (Ty : S → Prop)
          (I : DelIn st ar H Z.Cs OS Vc Ub Pt K0 Ty s),
          tcb.install_tcb_cap st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot layout.tcb.SLOT_CTABLE ccap cs =
            ok (.Ok (), s4, a2) ∧
          tcb.install_tcb_cap st ar s4 a2 t slot layout.tcb.SLOT_VTABLE vcap vs = ok (.Ok (), s6, a3) ∧
          (.ok (), σ2) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 0 (some (absCapA ccap, κcs))).run σ1).1 ∧
          (.ok (), σ4) ∈ ((fl4InstallTcbCap (Z := Unit) (specPtr t) κs 1 (some (absCapA vcap, κvs))).run σ2).1 ∧
          TcbMidA st AR Clock σ.curThread { Z with G := G', Q := Q, R := R1, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf'
            stack' κ n ar hPl.ipa Ag s6 a3 σ4 m ∧
          DelR st H Z.Cs OS Vc Ub Ac1 Ty ia ie s s6 ∧
          (∀ y ∈ OS, y ≠ cslotAddrA (specPtr t, tcbCnodeIndex 0) → y ≠ cslotAddrA (specPtr t, tcbCnodeIndex 1) →
            ChgZA st s s6 y))) := by
  obtain ⟨p, r, gs, g, gs', g', hcc, hccap⟩ := hcc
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
  obtain ⟨hcM, hc0⟩ := tcbExtra0_memA he1
  obtain ⟨hvM, hv0⟩ := tcbExtra1_memA he2
  have hcOS : cs ∈ OS := hext _ hcM hc0
  have hvOS : vs ∈ OS := hext _ hvM hv0
  obtain ⟨psc, hCc⟩ := J.toJStage3A.tcbSrcCnA (hSC _ hcM hc0) hAc hκc
  obtain ⟨psv, hCv⟩ := J.toJStage3A.tcbSrcCnA (hSC _ hvM hv0) hAv hκv
  obtain ⟨psI, hCI⟩ := J.toJStage3A.tcbSrcCnA hcov hAκ hκ
  have hP := J.j.1.place
  have nec : ∀ i : Nat, i < 7 → cs ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκc]; exact tcbSlotNeA hP hi hAc hCc hthT
  have nev : ∀ i : Nat, i < 7 → vs ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκv]; exact tcbSlotNeA hP hi hAv hCv hthT
  have neI : ∀ i : Nat, i < 7 → slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex i) := fun i hi => by
    rw [← hκ]; exact tcbSlotNeA hP hi hAκ hCI hthT
  obtain ⟨x, hkx, hr, hcapK, hset, Md0, Vc, Ub, Pt, Ac1, K0, Ty, I, R0⟩ :=
    J.tcbChainStartA hA hPl hCnt hCl hag hslot hcov hext hcap hstall
  refine ⟨x, stUpdA σ σ.curThread x .restart, hkx, rfl, hset, hr, ?_⟩
  -- slot 0: the CSpace root
  obtain ⟨r0, s4, a2, σ3, h0, R0', o0⟩ := Md0.chainStepA (t := t) (idx := layout.tcb.SLOT_CTABLE) (slot := slot)
    (src := cs) (i := 0) hA hPl P hCs I R0 hthT (by simp [layout.tcb.SLOT_CTABLE]) (by decide) (by decide)
    (by decide) hidles (tcbSlotRootA t _ 0 (by simp [layout.tcb.SLOT_CTABLE]) (by decide)) hAκ hκ (ps := psc)
    hCc hκc hc0 hcOS hslot (nec 0 (by decide)) (neI 0 (by decide)) (c0 := .CNode p r gs g)
    (fun h => by cases h) (fun _ => tcbInsKA_cnodeA (by decide) hwfc hencc)
    (fun _ _ => Or.inr ⟨p, r, gs, g, gs', g', rfl, rfl⟩)
    (fun _ => ⟨Or.inr (Or.inl ⟨_, _, _, _, rfl⟩), hencc⟩)
    (Or.inl ((hcapK cs hcOS).trans hcc)) (Or.inl ((hcapK slot hslot).trans hcap))
  rcases o0 with ⟨hr0, hspec0, hch0, hdd0, Gi0, Q0, Rl0, hw0, Ac0, Bf0, stack0, Md0'⟩ |
    ⟨hr0, hspec0, hpp0, hcur0, hpre0, hclk0, Gi0, Q0, Rl0, hw0, Ac0, Bf0, stack0, Jd0⟩
  swap
  · subst hr0
    refine Or.inl fun flags baddr bufCap hfl => ?_
    subst hfl
    exact ⟨s4, a2, σ3, Gi0, Q0, Rl0, hw0, Ac0, Bf0, stack0, tcbCaps_cfg_pre0A h0, Jd0, hpp0, hcur0, hpre0, hclk0,
      fun bf => configure_specPre0A hspec0⟩
  subst hr0
  -- slot 1: the VSpace root
  obtain ⟨r1, s6, a3, σ4, h1', R1', o1⟩ := Md0'.chainStepA (t := t) (idx := layout.tcb.SLOT_VTABLE) (slot := slot)
    (src := vs) (i := 1) hA hPl P hCs I R0' hthT (by simp [layout.tcb.SLOT_VTABLE]) (by decide) (by decide)
    (by decide) hidles (tcbSlotRootA t _ 1 (by simp [layout.tcb.SLOT_VTABLE]) (by decide)) hAκ hκ (ps := psv)
    hCv hκv hv0 hvOS hslot (nev 1 (by decide)) (neI 1 (by decide)) (c0 := vcap)
    (fun h => by rw [h]; rfl) (fun _ => tcbInsKA_selfA hvk (rootDerivA_of_derive (hvdr s)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun _ s' => Or.inl (hvdr s')) (fun _ => ⟨hvk, capEnc_ofA s vs hvc⟩)
    (chgZ_keepA (hch0 vs hvOS (nev 0 (by decide))) (Or.inl ((hcapK vs hvOS).trans hvc)))
    (chgZ_keepA (hch0 slot hslot (neI 0 (by decide))) (Or.inl ((hcapK slot hslot).trans hcap)))
  rcases o1 with ⟨hr1, hspec1, hch1, hdd1, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Md1⟩ |
    ⟨hr1, hspec1, hpp1, hcur1, hpre1, hclk1, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Jd1⟩
  swap
  · subst hr1
    refine Or.inl fun flags baddr bufCap hfl => ?_
    subst hfl
    exact ⟨s6, a3, σ4, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, tcbCaps_cfg_pre1A h0 h1', Jd1, hpp1,
      hcur1.trans Md0'.body.2.1, hpre1, hclk1, fun bf => configure_specPre1A hspec0 hspec1⟩
  subst hr1
  exact Or.inr ⟨s4, s6, a2, a3, σ3, σ4, Gi1, Q1, Rl1, hw1, Acx, Bf1, stack1, Vc, Ub, Pt, Ac1, K0, Ty, I, h0, h1',
    hspec0, hspec1, Md1, R1', fun y hy h0' h1'' => (ChgZA.of_eq (hcapK y hy)).trans ((hch0 y hy h0').trans (hch1 y hy h1''))⟩

end arm

end

end Fl4ProofsA64.P3
