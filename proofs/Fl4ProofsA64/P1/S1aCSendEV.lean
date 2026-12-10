/-
P1 (aarch64, A64-P1 Wave-16 slot 5, T5): **the `Endpoint`-send arm of `decode_invocation` with `VKeep` and `IrqN`** (prefix `snev_`).

* **`syscall.decode_invocation.ep_armV`**: MdbSendQ's `ep_armSAt` (the caller's restart, then `endpoint.send_ipc`) with S1aEntryRpWVD's
  `send_ipc.recvV` (a receiving endpoint) / `send_ipc.blockV` (an idle or sending one) and the restart's `VKeep` (`VKeep.of_kwd8`, as S1aCSendV's `ntfn_armV`);
  post S1aCReplyVC's `ArmVPost` (the transfer's `XferSlots` as the second of `XferSlots2`, the restart the first).
* **`SnArmE`** / **`SnDecE`**: S1aCSendV's `SnArm` / S1aCSendVC's `SnDec` with an `Endpoint` cap with the send right; **`ArmNPost.toV`**;
  **`syscall.decode_invocation.sendArmE`**: the covered arms post `ArmVPost`.

Named premises: [P] `P0.ArchTotal`; [J] `DecPre.rv` (as `ntfn_armV`). New file only.
-/
import Fl4ProofsA64.P1.S1aCSendV
import Fl4ProofsA64.P1.S1aCReplyVC
import Fl4ProofsA64.P1.S1aEntryRpWVD
import Fl4ProofsA64.P1.MdbSendQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

set_option maxHeartbeats 8000000 in
/-- **The `Endpoint`-send arm of `decode_invocation` with the VCPU frame and `IrqN`** (module docstring). -/
theorem syscall.decode_invocation.ep_armV (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot e b : U64} {rv g gr : Bool}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b true rv g gr) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s))
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b true rv g gr)) (a : A) (lbl len : U64)
    (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b true rv g gr) blk call don fp buf extra
      ⦃ _ s' _ => ArmVPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  have hSA : ScApart H.scs H.scBits OS := I.del.sca
  have hTS : TcbSlotsOS H.tcbs OS := I.ts
  have hH : H e = some .ep := D.cap.1.1 e b true rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := D.bxi.2.1.resume D.act
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  try dsimp only
  try simp only [↓reduceIte]
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.restartQ I D P B Y)
    (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
      (runnable_ok D.run).2)) (sched.set_thread_state.dfA s (L.curW s) sched.TS_RESTART D.bxi.blk hct)) ?_
  rintro s1 ⟨⟨⟨R1, Q1, k1, a1⟩, h1, -, e1, kt1⟩, f1, -⟩
  have kb1 : L.ksb s1 = L.ksb s := R1.jv.ksb
  have hks1 : HeapKsOff H (L.ksb s1) := by rw [kb1]; exact hks
  have ir1 : IrqN st (L.ksb s1) s1 := by rw [kb1]; exact R1.irq
  have A1 := ArmQIAt.ofDelR R1 Q1 a1.toVs
  have fd := K8.Foot.d (foot_noSc (Es := EH H) f1)
  have vk1 : VKeep st H.tcbs Vc s s1 :=
    VKeep.of_kwd8 I.del.os I.del.vc I.del.sca D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.1.1
      D.bxi.blk.2.2.2.2.sub (fun _ he => he) I.vty fd
  obtain ⟨k0, t0, v0⟩ := FootD.oskTabV (Vc := Vc) P.heap P.os I.del.sca I.del.vr hks B.ly.ksw P.core0
    D.bxi.blk.1.choose_spec.choose_spec D.bxi.blk.2.2.2.2.sub (fun _ he => he) fd
  have xc1 : XC st OS Vc s s1 := XC.keep k0 t0
  have xv1 : XV st H OS Vc s s1 := XV.keep v0 k0
  have I1 := DelIn.ofCarry I xc1 xv1 vk1 ir1
  have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
    rw [hH] at hk; cases hk
    exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
  have hc1 := D.cb.restart hT kt1 e1
  have hr1 : L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE := by
    rw [e1]; exact fun h => not_runnable_inactive (h ▸ runnable_restart)
  have hRV1 : RunVcpuInv st H.tcbs s1 := D.rv.restart kt1 (D.rv.zero hct D.nvm)
  by_cases hst1 : L.epState s1 e = 2#u64
  · refine WP.spec_bind (endpoint.send_ipc.recvV hA a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA hTS
      R1.sys R1.sym hH hst1 hp hc1 hr1 (fun _ => by rw [kt1.scf hct]; exact hsc) hRV1 I1 hks1 ir1) fun r hh => ?_
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hh
    obtain ⟨S2, Y2, b2, xc, xv, xs, vk, irq⟩ := hh
    have A2 := ArmQIAt.ofXC (ia := ia) (ie := ie) ⟨S2, Y2⟩ ⟨Ac, b2⟩ xc xv.1.toVs
    have avk := ArmVsK.trans a1 k1 xv.1
    exact (WP.spec_ok _).2 ⟨⟨A1.1.transV A2.1 avk.toVs, A1.2.trans A2.2, avk,
      s1, Or.inl fun z hz => k1.capA hz, xv1, xs, xv⟩, b2, xc1.trans xc, xv1.trans xv, vk1.trans vk, irq⟩
  · obtain ⟨⟨Q2, R2, q2⟩, -⟩ := id h1
    have hst0 : L.epState s1 e = 0#u64 ∨ L.epState s1 e = 1#u64 := by
      rcases ep_state3 q2 hH with e0 | e0 | e0
      · exact Or.inl e0
      · exact Or.inr e0
      · exact absurd e0 hst1
    refine WP.spec_bind (endpoint.send_ipc.blockV a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA
      R1.sys R1.sym hH hst0 hp (fun _ => hc1) hr1 I1 hks1 ir1) fun r hh => ?_
    obtain ⟨s2, a2⟩ := r
    simp only [WP.uncurry'_pair] at hh
    obtain ⟨S2, Y2, b2, xc, xv, ok2, vk, irq⟩ := hh
    have A2 := ArmQIAt.ofXC (ia := ia) (ie := ie) ⟨S2, Y2⟩ ⟨Ac, b2⟩ xc xv.1.toVs
    have avk := ArmVsK.trans a1 k1 xv.1
    exact (WP.spec_ok _).2 ⟨⟨A1.1.transV A2.1 avk.toVs, A1.2.trans A2.2, avk,
      s1, Or.inl fun z hz => k1.capA hz, xv1, Or.inl fun z hz => ok2.capA hz, xv⟩, b2, xc1.trans xc, xv1.trans xv,
      vk1.trans vk, irq⟩

/-- **The arms covered by the `Send` / `NBSend` walk with the `Endpoint`-send arm** (module docstring). -/
def SnArmE (cap : capability.Cap) (lbl : U64) : Prop :=
  SnArm cap lbl ∨ ∃ e b rv g gr, cap = .Endpoint e b true rv g gr

variable (st) in
/-- **The lookups' facts of the invoked cap** (S1aCSendVC's `SnDec` over `SnArmE`). -/
def SnDecE (H : Heap) (Cs OS U Ac : Set U64) (s : S) (cptr : U64) : Prop :=
  ∀ r1 cap buf info e, cspace.lookup_slot st s (L.curW s) cptr = ok (core.result.Result.Ok r1) →
      obj.Slot.cap st r1.slot s = ok cap → msg.msg_info st s (L.curW s) = ok info →
      msg.lookup_ipc_buffer st s false (L.curW s) = ok buf →
      ipc.lookup_extra_caps st s (L.curW s) buf info = ok (core.result.Result.Ok e) →
      SnArmE cap info.label ∧
        DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap e ∧
        SysPlace st H Cs H.frame H.replies H.ntfns OS s e r1.slot

/-- **An `ArmNPost` is an `ArmVPost`** (`OSKeep` as the second transfer, the first the identity). -/
theorem ArmNPost.toV {s q : S} (P : ArmNPost st H Cs OS Vc ia ie Ac s q) : ArmVPost st H Cs OS Vc ia ie Ac s q :=
  ⟨⟨P.1.1, P.1.2.1, P.1.2.2.1, s, XferSlots.refl s, XV.refl s, Or.inl fun z hz => P.1.2.2.2.capA hz, P.2.2.2.1⟩,
    P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2⟩

set_option maxHeartbeats 8000000 in
/-- **`decode_invocation` on the covered arms posts `ArmVPost`** (module docstring). -/
theorem syscall.decode_invocation.sendArmE (hA : P0.ArchTotal ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hks : HeapKsOff H (L.ksb s)) (a : A) {lbl : U64}
    (hc : SnArmE cap lbl) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra
      ⦃ _ s' _ => ArmVPost st H Cs OS Vc ia ie Ac s s' ⦄ := by
  rcases hc with hc | ⟨e, b, rv, g, gr, rfl⟩
  · exact WP.spec_mono (syscall.decode_invocation.sendArm hA I D P B Y hcap hks a hc len blk call don fp buf)
      fun r h => by obtain ⟨_, _, _⟩ := r; exact ArmNPost.toV h
  · exact syscall.decode_invocation.ep_armV hA I D P B Y hks hcap a lbl len blk call don fp buf

end Fl4ProofsA64.P1.W7.R.ST
