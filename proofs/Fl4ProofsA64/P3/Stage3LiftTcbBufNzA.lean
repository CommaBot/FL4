/-
P3 (aarch64, A64-P3 setipcbuf): **TCB SetIPCBuffer at a syscall entry**, address 0 on another thread and a non-zero
address, both from the chain start (`JSyscallA.tcbChainStartA`) and the mid-state buffer step (`TcbMidA.bufStepA`).

* **`JSyscallA.setIpcBufZeroA`**: buffer address 0 (no frame-word agreement, no insert).
* **`JSyscallA.setIpcBufNzA`**: a non-zero 1024-aligned address and a non-device Frame source.

Named premises: those of `JSyscallA.restartDelA` (`DelPlatA`, `hCl`, `hCs`, `hCnt`), [P] `ArchTotal`, `ArchPlat`;
[S] `h1` (`numNodes = 1`, the remote stall), and for a non-zero address the entry agreement `hag` ([S], Architect
ruling (b'): the 128 words of the new buffer agree between the store and the spec's user memory at entry). `MaxSpi`,
`A64FrameMasks` (and for address 0 `hSC`, `hne`) are kept in the statements and not used.
-/
import Fl4ProofsA64.P3.Stage3TcbBufMidA
import Fl4ProofsA64.P3.Stage3TcbChainStartA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {Clock : A → Fl4SpecA64.MachineState → Prop}

set_option maxHeartbeats 4000000 in
/-- **TCB SetIPCBuffer with address 0 on another thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setIpcBufZeroA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t src : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
    (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok 0#u64) (hne : t ≠ L.curW s) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun κs => .threadControlCaps (specPtr t) κs none none none none
        (some (Fl4SpecA64.dataToVref (0#u64).bv, none))) r s3 a3 := by
  have ht : t ∈ Z.T := J.tcbs ▸ (J.toJStage3A.slotCapTy hslot).1.2.2.2.2.2 t hcap
  have hthT : Z.th t = some .tcb := (J.j.1.thT t).2 ht
  have hstall : smp.remote_tcb_stall st ar s a t = ok (s, a) :=
    (J.toJStage3A.toTA J.sact J.noSwitch).stall_singleA hCs h1 ht
  obtain ⟨x, hkx, hr, -, hset, Md, Vc, Ub, Pt, Ac1, K0, Ty, I, R⟩ := J.tcbChainStartA (Ag := ∅) hA hPl hCnt hCl
    FrAgA.nilA hslot hcov hext hcap hstall
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.install_buffer st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot 0#u64 (capA st s src, 0#u64) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetIPCBuffer_selectedA (sel := (capA st s src, 0#u64)) hstall he harg
        (tcbDeriveBuffer_zeroA (capA_eq s src)) hr]
  obtain ⟨r, s3, a3, σ3, hR, G', Q, Rl, hw, Ac', Bf', stack', J3, h⟩ := Md.bufStepA hA hPl P hCs I R (slot := slot)
    (src := 0#u64) (baddr := 0#u64) (bc := capA st s src) (frame := none) hthT (κs := (specPtr t, [])) (by simp)
    (Or.inl ⟨rfl, rfl, rfl⟩)
  refine ⟨r, s3, a3, hdecBase.trans hR, x, _, σ3, hkx, rfl, hset, G', Q, Rl, hw, Ac', Bf', stack', J3, ?_⟩
  rcases h with ⟨hr', hs, hb, hc⟩ | ⟨hr', hs, hb, hc, hx, hk⟩
  · exact Or.inl ⟨hr', fun κs => (bufSpec_invokeA κs _ none).1 hs, hb, hc⟩
  · exact Or.inr ⟨hr', fun κs => (bufSpec_invokeA κs _ none).2 hs, hb, hc, hx, hk⟩

set_option maxHeartbeats 4000000 in
/-- **TCB SetIPCBuffer with a non-zero address on another thread at a syscall entry** (module docstring). -/
theorem JSyscallA.setIpcBufNzA [PlainStore st]
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s) (hCnt : CounterStepA σ)
    (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {slot lbl len buf t src baddr ptr rights asid va bits : U64} {size : capability.FrameSize} {mp ep : Bool}
    {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Thread t)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.TCBSetIPCBuffer)
    (he : tcb.extra_with_length ⟨len, buf, call, slot, extra⟩ 0#usize 1#u64 = ok (.Ok src))
    (harg : tcb.arg st s ⟨len, buf, call, slot, extra⟩ 0#u64 = ok baddr) (hbn : baddr ≠ 0#u64)
    (hbal : baddr.val % 1024 = 0)
    (hsrcF : capA st s src = .Frame ptr size rights false mp ep asid va) (hbits : size.bits = ok bits)
    (hag : FrAgA st OS {b | ∃ k : U64, k.val < 128 ∧ b = bufW (bufAddrOfA ptr baddr bits) k} s σ)
    {κs κsrc : CslotPtr} (hAκ : AbsSlotA Z.th κs) (hκ : cslotAddrA κs = slot)
    (hAsrc : AbsSlotA Z.th κsrc) (hκsrc : cslotAddrA κsrc = src) :
    ∃ r s3 a3, syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (r, s3, a3) ∧
    TcbDelOutA st AR Clock Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n m ar hPl.ipa s a σ
      (fun _ => .threadControlCaps (specPtr t) κs none none none none
        (some (Fl4SpecA64.dataToVref baddr.bv,
          some (absCapA (.Frame ptr size rights false false false 0#u64 0#u64), κsrc)))) r s3 a3 := by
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
  set sl : Fl4SpecA64.CslotPtr := (specPtr t, tcbCnodeIndex 2) with hsl
  have hAd : AbsSlotA Z.th sl := ⟨t, rfl, Or.inr ⟨hthT, 2, by decide, rfl⟩⟩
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
  obtain ⟨x, hkx, hr, hcapK, hset, Md, Vc, Ub, Pt, Ac1, K0, Ty, I, R⟩ := J.tcbChainStartA hA hPl hCnt hCl hag hslot
    hcov hext hcap hstall
  set fr : capability.Cap := .Frame ptr size rights false false false 0#u64 0#u64 with hfr
  have hCapF : obj.Slot.cap st src s = ok (.Frame ptr size rights false mp ep asid va) :=
    (capA_eq s src).trans (by rw [hsrcF])
  have hal : isAligned baddr.bv msgAlignBits := bufAligned_ofModA baddr hbal
  have hder : tcb.derive_for_buffer st s baddr src = ok (.Ok (fr, src)) := by
    rw [tcbDeriveBuffer_frameA hbn hCapF]
    simp only [tcbBufferCheck_nativeA, bind_ok, Bool.false_eq_true, ite_false, hal, ite_true, hfr]
  have hdecBase : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      tcb.install_buffer st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a t slot baddr (fr, src) := by
    rw [hcap, decodeTcb_programA, if_neg Bool.false_ne_true, hlbl,
      tcbSetIPCBuffer_selectedA (sel := (fr, src)) hstall he harg hder hr]
  obtain ⟨r, s3, a3, σ3, hR, G', Q, Rl, hw, Ac', Bf', stack', J3, h⟩ := Md.bufStepA hA hPl P hCs I R (slot := slot)
    (src := src) (baddr := baddr) (bc := fr) (frame := some (absCapA fr, κsrc)) hthT (κs := κs) hbal
    (Or.inr ⟨hbn, hsrc0, ptr, rights, asid, va, bits, size, mp, ep, κsrc, hfr, hbits, rfl, hAκ, hκ, ⟨ps, hss1, hss2⟩,
      hκsrc, hslot, hsrcOS, hneI, hneS, Or.inl ((hcapK src hsrcOS).trans hsrcF), Or.inl ((hcapK slot hslot).trans hcap),
      subset_rfl⟩)
  refine ⟨r, s3, a3, hdecBase.trans hR, x, _, σ3, hkx, rfl, hset, G', Q, Rl, hw, Ac', Bf', stack', J3, ?_⟩
  rcases h with ⟨hr', hs, hb, hc⟩ | ⟨hr', hs, hb, hc, hx, hk⟩
  · exact Or.inl ⟨hr', fun _ => (bufSpec_invokeA κs _ _).1 hs, hb, hc⟩
  · exact Or.inr ⟨hr', fun _ => (bufSpec_invokeA κs _ _).2 hs, hb, hc, hx, hk⟩

end

end

end Fl4ProofsA64.P3
