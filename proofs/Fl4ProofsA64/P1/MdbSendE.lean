/-
P1 (aarch64, gen 125): **the Endpoint arm of `decode_invocation`** (gen-125 ruling item 2).

* **`syscall.decode_invocation.epL`**: on an Endpoint cap with the send right, the caller's restart (MdbIrqC's
  `sched.set_thread_state.restartS`, QueueInvoke's `restart_blk`), then `send_ipc` on the endpoint's state after the
  restart: receiving — MdbSendC's `endpoint.send_ipc.recvL` (the caller can block by QueueInvoke's
  `CanBlock.restart`, it donates only when bound: BoundInv's `resume` at the decode, kept by the restart; the [J]
  `RunVcpuInv` by QueueInvoke's `RunVcpuInv.restart` from `DecPre.rv`), otherwise MdbSendB's `send_ipc.blockL`;
  without the send right the error leaf. MdbSendB's `ep_blockL` (the block half, gen 124) stays.
* Top **`DecArmLD9`** (`DecArmLD8` ∨ any Endpoint cap) / **`syscall.decode_invocation.armLD9`** (MdbAsidA's
  `armLD8` on the `DecArmLD8` arms, byte-identical; the Endpoint arm by `epL`).

Named premises: none new (QueueDecIrq's [P] `MaxSpi`, QueueSignal's [J] `RunVcpuInv` as in `armLD8`). Case facts:
none new — `armLD9` takes MdbXferL's `hTS` (`TcbSlotsOS`, for the transfer's receive slot), on the Endpoint arm
only.
-/
import Fl4ProofsA64.P1.MdbSendC
import Fl4ProofsA64.P1.MdbAsidA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

set_option maxHeartbeats 2000000 in
/-- **The Endpoint arm of `decode_invocation` keeps `SysL ∧ SymL`** (module docstring). -/
theorem syscall.decode_invocation.epL (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {Rp Nt : Set U64} {e b : U64} {sd rv g gr : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Endpoint e b sd rv g gr)
      extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hSA : ScApart H.scs H.scBits OS) (hTS : TcbSlotsOS H.tcbs OS)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint e b sd rv g gr)) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Endpoint e b sd rv g gr) blk call don fp buf extra
      ⦃ r s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ := by
  have hH : H e = some .ep := D.cap.1.1 e b sd rv g gr rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have hsc : L.mem s (scA (L.curW s)) ≠ 0#u64 := D.bxi.2.1.resume D.act
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e' : ct = L.curW s := ect
  subst e'
  split
  · refine WP.spec_bind (WP.spec_and (sched.set_thread_state.restartS D P B Y)
      (sched.set_thread_state.restart_blk (Es := ∅) s _ D.bxi.blk hct (runnable_ok D.run).1
        (runnable_ok D.run).2)) ?_
    rintro s1 ⟨⟨h1, k1, kb1, B1, Y1⟩, -, -, e1, kt1⟩
    have hp : ∀ k, H e = some k → ∃ x ∈ OS, NamesA (capA st s1 x) e k := fun k hk => by
      rw [hH] at hk; cases hk
      exact ⟨slot, P.src, by rw [k1.capA P.src, okinj ((capA_eq s slot).symm.trans hcap)]; exact names_ep⟩
    have hc1 := D.cb.restart hT kt1 e1
    have hr1 : L.mem s1 (stA (L.curW s)) ≠ sched.TS_INACTIVE := by
      rw [e1]; exact fun h => not_runnable_inactive (h ▸ runnable_restart)
    have post : ∀ r : S × A, SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ∧ (BlkOK st H.tcbs Cs H.omega H H.frame
        H.replies H.scs H.ntfns H.scBits Ac r.1) → (ok ((core.result.Result.Ok () : core.result.Result Unit
          error.Exc), r.1, r.2) : Result _) ⦃ r s' _ => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ :=
      fun r hh => (WP.spec_ok _).2 ⟨hh.1, hh.2.1⟩
    by_cases hst1 : L.epState s1 e = 2#u64
    · refine WP.spec_bind (endpoint.send_ipc.recvL hA a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA hTS
        B1 Y1 hH hst1 hp hc1 hr1 (fun _ => by rw [kt1.scf hct]; exact hsc)
        (D.rv.restart kt1 (D.rv.zero hct D.nvm))) fun r hh => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hh
      exact post (s2, a2) hh
    · obtain ⟨⟨Q1, R1, q1⟩, -⟩ := id h1
      have hst0 : L.epState s1 e = 0#u64 ∨ L.epState s1 e = 1#u64 := by
        rcases ep_state3 q1 hH with e0 | e0 | e0
        · exact Or.inl e0
        · exact Or.inr e0
        · exact absurd e0 hst1
      refine WP.spec_bind (endpoint.send_ipc.blockL a blk call b g gr don (L.curW s) e (P.keepO k1 kb1) h1 hSA B1 Y1
        hH hst0 hp (fun _ => hc1) hr1) fun r hh => ?_
      obtain ⟨s2, a2⟩ := r
      simp only [WP.uncurry'_pair] at hh
      exact post (s2, a2) hh
  · exact (WP.spec_ok _).2 (show SysL st H Cs OS ia ie s ∧ SymL st H Cs s from ⟨B, Y⟩)

/-! ## The decode top -/

/-- (gen 125) The arms of `armLD8` and every Endpoint cap. -/
def DecArmLD9 (cap : capability.Cap) (lbl : U64) : Prop :=
  DecArmLD8 cap lbl ∨ ∃ e b sd rv g gr, cap = .Endpoint e b sd rv g gr

/-- **`decode_invocation` keeps `SysL ∧ SymL` on every `DecArmLD9` arm** (module docstring): MdbAsidA's `armLD8` on
the `DecArmLD8` arms (byte-identical), the Endpoint arm by `epL` under MdbXferL's case fact `hTS`. -/
theorem syscall.decode_invocation.armLD9 (hA : P0.ArchTotal ar) (hM : MaxSpi ar) {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hcap : obj.Slot.cap st slot s = ok cap) (hfm : A64FrameMasks st s)
    (hSA : ScApart H.scs H.scBits OS) (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (a : A) {lbl : U64} (hc : DecArmLD9 cap lbl)
    (hrv : ∀ t, cap = .Thread t → (lbl = fl4_abi.label.TCBSuspend ∨ lbl = fl4_abi.label.TCBReadRegisters) →
      L.mem s (runVcpuA t) = 0#u64)
    (hIB : ∀ t, cap = .Thread t → lbl = fl4_abi.label.TCBReadRegisters → IpcBufC st H OS s)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) (hRV : RunVcpuInv st H.tcbs s)
    (hPO : ∀ p b, cap = .AsidPool p b → lbl = fl4_abi.label.ARMASIDPoolAssign → PoolOff st H Cs OS s)
    (hTS : ∀ e b sd rv g gr, cap = .Endpoint e b sd rv g gr → TcbSlotsOS H.tcbs OS)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ⦄ := by
  rcases hc with hc | ⟨e, b, sd, rv, g, gr, rfl⟩
  · exact syscall.decode_invocation.armLD8 hA hM D P B Y hcap hfm hSA I a hc hrv hIB hIq hSC hRV hPO len blk call
      don fp buf
  · exact WP.spec_mono (syscall.decode_invocation.epL hA D P B Y hSA (hTS e b sd rv g gr rfl) hcap a lbl len blk call
      don fp buf) fun r hr => by
        obtain ⟨_, s', _⟩ := r
        exact ⟨H, OS, hr⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
