/-
P3 (aarch64, A64-P4 `tcbcfg`, CP3): **TCB Configure at the record**.

`decode_configure` with three extra slots (CSpace root `cs`, VSpace root `vs`, buffer frame `bs`) and the buffer address
`baddr` (zero or a non-zero frame address, one statement through `TcbBufSrcA`): `JSyscallA.configFrontA` (restart and
the two root installs), then `TcbMidA.bufStepA` (`install_buffer`), assembled into the outcome `TcbChainOutA`.

* **`TcbBufSrcA.transA`**: the buffer source's entry facts hold again after the two root installs (the root slots are
  neither the buffer source nor the invoked slot).
* **`JSyscallA.configureA`**: the arm.

Named premises as for `JSyscallA.setSpaceA` and `TcbMidA.bufStepA`. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftTcbCfgFrontA
import Fl4ProofsA64.P3.Stage3TcbBufMidA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The buffer source's facts survive the two root installs** (module docstring). -/
theorem TcbBufSrcA.transA {th : TypedHeapA} {OS Ag : Set U64} {s0 s6 : S} {t slot src baddr : U64} {bc : capability.Cap}
    {κs : CslotPtr} {frame : Option (Fl4SpecA64.Cap × CslotPtr)}
    (hB : TcbBufSrcA st th OS Ag s0 t slot src baddr bc κs frame)
    (hK : ∀ y ∈ OS, y ≠ cslotAddrA (specPtr t, tcbCnodeIndex 0) → y ≠ cslotAddrA (specPtr t, tcbCnodeIndex 1) →
      ChgZA st s0 s6 y)
    (hnS : baddr ≠ 0#u64 → src ≠ cslotAddrA (specPtr t, tcbCnodeIndex 0) ∧ src ≠ cslotAddrA (specPtr t, tcbCnodeIndex 1))
    (hnI : baddr ≠ 0#u64 → slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex 0) ∧ slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex 1)) :
    TcbBufSrcA st th OS Ag s6 t slot src baddr bc κs frame := by
  rcases hB with h | ⟨hb, hs, ptr, rights, asid, va, bits, size, mp, ep, κsrc, hbc, hsz, hfr, hAκ, hκ, hCs', hκs, hslOS,
    hsrOS, hn2s, hn2i, hcs, hci, hag⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, hs, ptr, rights, asid, va, bits, size, mp, ep, κsrc, hbc, hsz, hfr, hAκ, hκ, hCs', hκs, hslOS, hsrOS,
      hn2s, hn2i, chgZ_keepA (hK src hsrOS (hnS hb).1 (hnS hb).2) hcs,
      chgZ_keepA (hK slot hslOS (hnI hb).1 (hnI hb).2) hci, hag⟩

/-- **The derived buffer frame for a non-zero aligned address** (module docstring). -/
theorem cfgDeriveBufNzA {s : S} {bs baddr ptr rights asid va : U64} {size : capability.FrameSize} {mp ep : Bool}
    (hbn : baddr ≠ 0#u64) (hbal : baddr.val % 1024 = 0) (hsrcF : capA st s bs = .Frame ptr size rights false mp ep asid va) :
    tcb.derive_for_buffer st s baddr bs = ok (.Ok (.Frame ptr size rights false false false 0#u64 0#u64, bs)) := by
  have hCapF : obj.Slot.cap st bs s = ok (.Frame ptr size rights false mp ep asid va) :=
    (capA_eq s bs).trans (by rw [hsrcF])
  have hal : isAligned baddr.bv msgAlignBits := bufAligned_ofModA baddr hbal
  rw [tcbDeriveBuffer_frameA hbn hCapF]
  simp only [tcbBufferCheck_nativeA, bind_ok, Bool.false_eq_true, ite_false, hal, ite_true]


end

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop} {Ag : Set U64}

set_option maxHeartbeats 32000000 in
/-- **TCB Configure at a syscall entry** (module docstring). -/
theorem JSyscallA.configureA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCnt : CounterStepA σ) (hCl : Clock a σ.machineState) (hag : FrAgA st OS Ag s σ)
    (P : DelPlatA st ar AR Clock) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t cs vs bs cdata vdata baddr src : U64} {blk call don : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBConfigure)
    (he0 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 3#u64 = ok (.Ok cs))
    (he1 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 1#usize 3#u64 = ok (.Ok vs))
    (he2 : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 2#usize 3#u64 = ok (.Ok bs))
    (hcd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok cdata)
    (hvd : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 1#u64 = ok vdata)
    (hba : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 2#u64 = ok baddr)
    {bc : capability.Cap} (hbuf : tcb.derive_for_buffer st s baddr bs = ok (.Ok (bc, src)))
    (hsrcX : baddr ≠ 0#u64 → src = bs) (hbal : baddr.val % 1024 = 0)
    {ccap vcap : capability.Cap}
    (hRoots : tcb.derive_roots st s t cdata vdata cs vs = ok (.Ok (ccap, vcap)))
    {p r gs g gs' g' : U64} (hcc : capA st s cs = .CNode p r gs g) (hccap : ccap = .CNode p r gs' g')
    (hwfc : CapWfA ccap) (hencc : CapRt.EncWf ccap)
    (hvc : capA st s vs = vcap) (hvk : TcbK vcap)
    (hvdr : ∀ s' : S, objects.derive_cap st s' vs vcap = ok (.Ok vcap))
    {κs κcs κvs : CslotPtr} {frame : Option (Fl4SpecA64.Cap × CslotPtr)}
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAc : AbsSlotA Z.th κcs) (hκc : cslotAddrA κcs = cs)
    (hAv : AbsSlotA Z.th κvs) (hκv : cslotAddrA κvs = vs)
    (hB : TcbBufSrcA st Z.th OS Ag s t slot src baddr bc κs frame) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    ∃ (xc : Fl4SpecA64.Tcb) (σ1 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb xc) ∧
      σ1 = stUpdA σ σ.curThread xc .restart ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      TcbChainOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa σ σ1
        (.threadControlCaps (specPtr t) κs none none (some (absCapA ccap, κcs)) (some (absCapA vcap, κvs))
          (some (Fl4SpecA64.dataToVref baddr.bv, frame))) r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) := T0.stall_singleA hCs h1 ht
  obtain ⟨x, σ1, hkx, e1, hset, hr, o⟩ := J.configFrontA hA hPl s a σ m hCnt hCl hag P hCs h1 hslot hcov hcap hext hSC he0 he1
    ⟨p, r, gs, g, gs', g', hcc, hccap⟩ hwfc hencc hvc hvk hvdr hAκ hκ hAc hκc hAv hκv
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.thread_control_caps st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot (capability.Cap.Null, 0#u64)
        (capability.Cap.Null, 0#u64) (ccap, cs) (vcap, vs) baddr (bc, src)
        (tcb.UPDATE_SPACE ||| tcb.UPDATE_IPC_BUFFER) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl]
    exact tcbConfigure_selectedA hstall he0 he1 he2 hcd hvd hba hbuf hRoots hr
  have hnbs : baddr ≠ 0#u64 → (src ≠ cslotAddrA (specPtr t, tcbCnodeIndex 0) ∧ src ≠ cslotAddrA (specPtr t, tcbCnodeIndex 1)) ∧
      (slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex 0) ∧ slot ≠ cslotAddrA (specPtr t, tcbCnodeIndex 1)) := by
    intro hb
    rcases hB with h | ⟨-, -, ptr, rights, asid, va, bits, size, mp, ep, κsrc, hbc, hsz, hfr, hAκ', hκ', hCs', hκs, hslOS,
      hsrOS, -⟩
    · exact absurd h.1 hb
    · obtain ⟨psb, hCb1, hCb2⟩ := hCs'
      have hAs : AbsSlotA Z.th κsrc := ⟨psb, hCb1, Or.inl hCb2⟩
      have hCb : κsrc.1 = specPtr psb ∧ Z.th psb = some (.cnode κsrc.2.length) := ⟨hCb1, hCb2⟩
      obtain ⟨psI, hCI⟩ := J.toJStage3A.tcbSrcCnA hcov hAκ hκ
      have hP := J.j.1.place
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← hκs]; exact tcbSlotNeA hP (by decide) hAs hCb hthT
      · rw [← hκs]; exact tcbSlotNeA hP (by decide) hAs hCb hthT
      · rw [← hκ]; exact tcbSlotNeA hP (by decide) hAκ hCI hthT
      · rw [← hκ]; exact tcbSlotNeA hP (by decide) hAκ hCI hthT
  rcases o with hpre | ⟨s4, s6, a2, a3, σ2, σ4, G', Q, R1, hw, Ac', Bf', stack', Vc, Ub, Pt, Ac1, K0, Ty, I, h0, h1', hs0, hs1,
    Md1, R1', hch⟩
  · obtain ⟨s', a', σ', G', Q, R, hw, Ac', Bf', stack', hc, Jd, hpp, hcur, hpre, hclk, hsp⟩ :=
      hpre _ baddr (bc, src) rfl
    exact ⟨.Err .Preempted, s', a', hdecBase.trans hc, x, σ1, hkx, e1, hset, σ', G', Q, R, hw, Ac', Bf', stack', Jd,
      Or.inr ⟨rfl, hsp _, hpp, hcur, hpre, hclk⟩⟩
  · have hB6 := hB.transA hch (fun hb => (hnbs hb).1) (fun hb => (hnbs hb).2)
    obtain ⟨rb, s2, a5, σ', hinst, Gi, Q, Rl, hw, Ac2, Bf2, stack2, J2, ob⟩ :=
      Md1.bufStepA hA hPl P hCs I R1' hthT hbal hB6
    refine ⟨rb, s2, a5, hdecBase.trans (tcbCaps_cfg_bufA h0 h1' hinst), x, σ1, hkx, e1, hset, σ', Gi, Q, Rl, hw, Ac2, Bf2,
      stack2, J2, ?_⟩
    rcases ob with ⟨rfl, hf, hok, hcur⟩ | ⟨rfl, hf, hp, hcur, hpre, hclk⟩
    · exact Or.inl ⟨rfl, configure_specA hs0 hs1 hf, hok, hcur.trans Md1.body.2.1⟩
    · exact Or.inr ⟨rfl, configure_specPreFA hs0 hs1 hf, hp, hcur.trans Md1.body.2.1, hpre, hclk⟩

end arm

section arm2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A}

/-- **The buffer source of a non-zero-address Configure** (module docstring). -/
theorem JSyscallA.cfgHBnzA {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {hPlipa : U64}
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPlipa)) s a σ m)
    {slot t bs baddr ptr rights asid va bits : U64} {size : capability.FrameSize} {mp ep : Bool}
    {κs κbs : CslotPtr} (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hbs0 : bs ≠ 0#u64) (hbsOS : bs ∈ OS) (hSCb : SlotCov st OS s bs) (hbn : baddr ≠ 0#u64)
    (hsrcF : capA st s bs = .Frame ptr size rights false mp ep asid va) (hbits : size.bits = ok bits)
    {Ag : Set U64} (hag : {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} ⊆ Ag)
    (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot) (hAb : AbsSlotA Z.th κbs) (hκb : cslotAddrA κbs = bs) :
    TcbBufSrcA st Z.th OS Ag s t slot bs baddr (.Frame ptr size rights false false false 0#u64 0#u64) κs
      (some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), κbs)) := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  obtain ⟨psb, hCb⟩ := J.toJStage3A.tcbSrcCnA hSCb hAb hκb
  obtain ⟨psI, hCI⟩ := J.toJStage3A.tcbSrcCnA hcov hAκ hκ
  have hP := J.j.1.place
  refine Or.inr ⟨hbn, hbs0, ptr, rights, asid, va, bits, size, mp, ep, κbs, rfl, hbits, rfl, hAκ, hκ, ⟨psb, hCb⟩, hκb,
    hslot, hbsOS, ?_, ?_, Or.inl hsrcF, Or.inl hcap, hag⟩
  · rw [← hκ]; exact tcbSlotNeA hP (by decide) hAκ hCI hthT
  · rw [← hκb]; exact tcbSlotNeA hP (by decide) hAb hCb hthT

end arm2

end

end Fl4ProofsA64.P3
