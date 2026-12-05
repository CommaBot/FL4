/-
P3 (aarch64, A64-P3 Stage 3, integration exec 8): **the fires loop's signal arm with its quiet cases discharged**.

`JStage3A.fireSigA` gives `hSig` of `JStage3A.fire_recA` / `finishA` / `finishEA` (the record-level `send_signal` on a
fired thread's bound notification) from `FireSigWakeA`, its guest-running arm (the other
waking arms are `JStage3A.sigWakeA`). The quiet arms (an active
notification, or an idle one whose bound thread is neither receive-blocked nor running a guest) are
`JStage3A.irqSignalQuietA`, with A64 P1's invariants after `send_signal` from the record (`send_signal.dmd`, as in
the fires loop). `FireSigWakeA` is the fires-loop twin of the interrupt entry's `IrqSignalHypA`.

Named premises: [J] `FireSigWakeA` (Lift 2a); [P] `ArchTotal`, `ArchPlat`, `hmb`, `hmax`, `htu`; `hCs`; [S]
`numNodes = 1`.

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryIrqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

variable (st ar) in
/-- [J] (Lift 2a) **The fires loop's signal arm on a bound thread running a guest, at the record**: `hSig` of
`JStage3A.fire_recA` at a notification covered by `VmSigA`. -/
def FireSigWakeA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64)
    (κ : U64 → U64) (nA : U64) (m : McState) : Prop :=
  ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64)
    (x : Notification),
    JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
      (J5A st) (J7A st (J7R2A st ar nA)) s a σ m →
    SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
    σ.kheap (specPtr (L.mem s (boundA t))) = some (.notification x) → ¬ QuietSigA σ x → VmSigA σ x →
    notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
      ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
        JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
          fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar nA)) r.1 r.2 σ' m ⦄

set_option maxHeartbeats 1000000 in
/-- **The fires loop's signal arm at the record** (module docstring). -/
theorem JStage3A.fireSigA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {m : McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (W : FireSigWakeA st ar AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ hPl.ipa m) :
    ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄ := by
  intro Q Rl s a σ t badge J sw ht hb
  have hcore : m.curCore < fl4A64Platform.numNodes := by
    rw [J.sr.sch.core]; exact hCs _ J.sr.sch.cpuCs
  have b1 := J.blkA
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hn : L.mem s (boundA t) ∈ H.ntfns := b1.2.2.1.2.2.bnd t htH hb
  have hH : H (L.mem s (boundA t)) = some .ntfn := hn
  have hp : L.mem s (boundA t) ∈ N := J.ipcHeapCov.ntfn _ hH
  obtain ⟨x, hk, -⟩ := J.ntfn.ntfn _ hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, Wj⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl Wj
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  have W0 : SW st H Z.Cs OS Z.V ia ie Ac s s := SW.start J.sys.sysl J.symL J.blkA
  have h0 := W0.1.sys.ly.h0
  have r1 : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
  have bt : L.mem s (ntfnBtA (L.mem s (boundA t))) = t := b1.2.2.1.2.2.bs.tb t htH hb
  have dmd := WP.spec_and (notification.send_signal.dmd hA a _ badge b1 hn hH h0 W0.1.sym W0.1.sys.vr
      (fun y hy hb => r1.blocked hy hb))
    (notification.send_signal.tinv0 hA s a _ badge b1 hn hH r1)
  by_cases hq : QuietSigA σ x
  · refine WP.spec_mono (WP.spec_and (J.irqSignalQuietA hA hcore hmb hmax htu hp hk hq badge) dmd) ?_
    rintro ⟨s3, a3⟩ ⟨⟨ha, x', hs, K⟩, hd⟩
    simp only [WP.uncurry'_pair] at ha K hd ⊢
    obtain ⟨d3, b3⟩ := hd
    subst ha
    refine (fun W3 => ?_) (W0.dmd I hc0 J.ko (fun k hk hia => ?_) d3 b3)
    · obtain ⟨Q', Rl', J3⟩ := K W3.1.sys W3.1.sym (BlkOK.bxi W3.1.blk)
      exact ⟨_, badge.bv, Q', Rl', hs, J3⟩
    · rw [hH] at hk; cases hk
      exact W0.1.sys.ln _ .ntfn hH (LiveQ.ntfn hH (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 htH)))) hia
  by_cases hvm : VmSigA σ x
  · exact W Q Rl s a σ t badge x J sw ht hb hk hq hvm
  refine WP.spec_mono (WP.spec_and (J.sigWakeA hA hCs h1 hmb hmax htu hp hk hq hvm badge) dmd) ?_
  rintro ⟨s3, a3⟩ ⟨⟨ha, σ', hs, -, K⟩, hd⟩
  simp only [WP.uncurry'_pair] at ha K hd ⊢
  obtain ⟨d3, b3⟩ := hd
  subst ha
  refine (fun W3 => ?_) (W0.dmd I hc0 J.ko (fun k hk hia => ?_) d3 b3)
  · obtain ⟨Q', Rl', J3⟩ := K W3.1.sys W3.1.sym
    exact ⟨σ', badge.bv, Q', Rl', hs, J3⟩
  · rw [hH] at hk; cases hk
    exact W0.1.sys.ln _ .ntfn hH (LiveQ.ntfn hH (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 htH)))) hia

end

end

end Fl4ProofsA64.P3.Sched
