/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, step 1): **the record across `timer::fire`**.

`JStage3A.fire_recA`: from the record and `SwA`, `timer.fire` has an `fl4TimerFires` outcome `σ1` at which the record
(at some ready / release queues) and `SwA` hold; so `FireRecA σ1`. The loop invariant carries A64 P1's walk bundle
`SW` (`P1/S1aCSched`), which gives `SysL` / `SymL` after each step. `timer.remove` and `REPROGRAM` are the record
lemmas of `P3/Stage3FireTwinsA` / `P3/Stage3FireReprA`.

Named premises: `hcore` ([S], places core 0 in the record) and `hSig` ([J], Lift 2a): the record-level signal arm, all
cases of `send_signal`, on the bound notification. `SwA` across the signal is `sendSignal_swa` (`P3/Stage3SigSwA`),
its `SigQ` from the record (`JStage3A.sigQA`).
-/
import Fl4ProofsA64.P3.Stage3FiresA
import Fl4ProofsA64.P3.Stage3FireReprA
import Fl4ProofsA64.P3.Stage3DelInA
import Fl4ProofsA64.P3.Stage3SigSwA
import Fl4ProofsA64.P1.S1aCSched
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The record gives `SigQ`**: a record notification's waiting threads are blocked on it. -/
theorem JStage3A.sigQA {J5 J7 : JSlotA S}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {p : U64} (hp : p ∈ N) :
    SigQ (specPtr p) σ := by
  intro x q t hk hw ht
  obtain ⟨x', hk', R⟩ := J.ntfn.ntfn p hp
  rw [hk] at hk'
  have := KernelObject.notification.inj (Option.some.inj hk')
  subst this
  have O := R.obj
  rw [hw] at O
  obtain ⟨-, xs, -, eq, Q, hb⟩ := O
  rw [eq] at ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
  obtain ⟨z, hz, T⟩ := J.ntfn.tcb y (Q.mem y hy)
  obtain ⟨h6, hbl⟩ := hb y hy
  have code : Notif.tsCode z.tcbState = 6 := by rw [← T.st]; exact h6
  refine ⟨z, hz, ?_⟩
  cases e : z.tcbState with
  | blockedOnNotification o =>
    have := T.blk o e
    rw [hbl] at this
    rw [this]
  | ext v => cases v; rw [e] at code; simp [Notif.tsCode] at code
  | _ => rw [e] at code; simp [Notif.tsCode] at code

/-- **The record across `timer::fire`** (module docstring). -/
theorem JStage3A.fire_recA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hcore : m.curCore < fl4A64Platform.numNodes) (hSw : SwA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄) :
    timer.fire st ar s a ⦃ r => ∃ σ1 Q Rl, fl4TimerFires σ σ1 ∧
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ1 m ∧ FireRecA σ1 ⦄ := by
  obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.delIn hA hPl W
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  have hks := J.ko
  have W0 : SW st H Z.Cs OS Z.V ia ie Ac s s := SW.start J.sys.sysl J.symL J.blkA
  let Inv : S → A → State Unit → Prop := fun s1 a1 σ1 =>
    (∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s1 a1 σ1 m) ∧ SwA σ1 ∧ SW st H Z.Cs OS Z.V ia ie Ac s s1
  have h := timer.fire_recA (st := st) (ar := ar) (T := Z.T) (Inv := Inv) ?_ ?_ ?_ ?_ s a σ
    ⟨⟨Z.Q, Z.R, J⟩, hSw, W0⟩
  · refine WP.spec_mono h fun r ⟨σ1, hf, ⟨Q, Rl, J1⟩, sw1, _⟩ => ?_
    exact ⟨σ1, Q, Rl, hf, J1, JStage3A.fireRecA J1 sw1⟩
  · rintro s1 a1 σ1 ⟨⟨Q, Rl, J1⟩, -, -⟩ h0
    exact JStage3A.timerMinA (Z := { Z with Q := Q, R := Rl }) J1 h0
  · rintro s1 a1 σ1 t ⟨⟨Q, Rl, J1⟩, sw1, W1⟩ ht
    have b1 := W1.1.blk
    have h0 := W1.1.sys.ly.h0
    have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
    have SW1 : timer.remove st s1 t ⦃ s2 => SW st H Z.Cs OS Z.V ia ie Ac s s2 ⦄ :=
      WP.spec_mono (timer.remove.dmd 0#u64 t b1 h0 W1.1.sym W1.1.sys.vr htH) fun s2 ⟨d, b2⟩ =>
        W1.dmd0 I hc0 hks d b2
    have R := J1.timerRm_recA ht (WP.spec_mono SW1 fun _ w => ⟨w.1.sys, w.1.sym⟩)
    refine WP.spec_mono (WP.spec_and R SW1) fun s2 ⟨⟨J2, _⟩, W2⟩ => ?_
    exact ⟨⟨⟨Q, Rl, J2⟩, sw1, W2⟩, trivial⟩
  · rintro s1 a1 σ1 t badge ⟨⟨Q, Rl, J1⟩, sw1, W1⟩ ht hb
    have b1 := W1.1.blk
    have h0 := W1.1.sys.ly.h0
    have htH : t ∈ H.tcbs := by rw [J1.tcbs]; exact ht
    have r1 : RunVcpuInv st H.tcbs s1 := J1.tcbs ▸ J1.runVcpu
    have hn : L.mem s1 (boundA t) ∈ H.ntfns := b1.2.2.1.2.2.bnd t htH hb
    have hH : H (L.mem s1 (boundA t)) = some .ntfn := hn
    have bt : L.mem s1 (ntfnBtA (L.mem s1 (boundA t))) = t := b1.2.2.1.2.2.bs.tb t htH hb
    refine WP.spec_mono (WP.spec_and (hSig Q Rl s1 a1 σ1 t badge J1 sw1 ht hb)
      (WP.spec_and (notification.send_signal.dmd hA a1 _ badge b1 hn hH h0 W1.1.sym W1.1.sys.vr
          (fun y hy hb => r1.blocked hy hb))
        (notification.send_signal.tinv0 hA s1 a1 _ badge b1 hn hH r1))) ?_
    rintro ⟨s3, a3⟩ ⟨⟨σ', bd, Q', Rl', hs, J3⟩, hd⟩
    simp only [WP.uncurry'_pair] at hd J3 ⊢
    obtain ⟨d3, b3⟩ := hd
    have hQ : SigQ (specPtr (L.mem s1 (boundA t))) σ1 := JStage3A.sigQA J1 (J1.ipcHeapCov.ntfn _ hH)
    have sw3 : SwA σ' := sendSignal_swa _ bd σ1 ⟨sw1, hQ⟩ ((), σ') (by rw [hs]; rfl)
    obtain ⟨y, hy, -⟩ := J1.ep.tcb t ht
    have hbnd : y.tcbBoundNotification = some (specPtr (L.mem s1 (boundA t))) := by
      have h := (J1.ep.at_tcb ht hy).bound
      rw [h]
      open Fl4ProofsA64.P3.Notif in (change optRef (L.mem s1 (boundA t)) = _; unfold optRef)
      rw [if_neg hb]
    refine ⟨σ', ⟨specPtr t, y, _, bd, hy, hbnd, hs⟩, ⟨Q', Rl', J3⟩, sw3, W1.dmd I hc0 hks (fun k hk hia => ?_) d3 b3⟩
    rw [hH] at hk; cases hk
    exact W1.1.sys.ln _ .ntfn hH (LiveQ.ntfn hH (Or.inr (Or.inl (by rw [bt]; exact ne0_of_heap h0 htH)))) hia
  · rintro s1 a1 σ1 c ⟨⟨Q, Rl, J1⟩, sw1, W1⟩ hc
    have b1 := W1.1.blk
    have h0 := W1.1.sys.ly.h0
    have ec : c = L.cpu s1 := UScalar.eq_of_val_eq hc
    step with obj.node_set.spec as ⟨s4, es4⟩
    subst es4 ec
    have rp : layout.node.REPROGRAM.val = 56 := by simp [layout.node.REPROGRAM]
    obtain ⟨Q1, R1, q⟩ := b1.1
    obtain ⟨d4, b4⟩ := nodeW_step 0#u64 b1 h0 W1.1.sym W1.1.sys.vr (by rw [rp]; unfold LowFree; omega)
      (by rw [rp]; omega) (by rw [rp]; omega)
      (writesIn_wr (nodeAt_aligned (q.nodes _ q.cur) (by rw [rp]; omega) (by rw [rp])))
    have W4 := W1.dmd0 I hc0 hks d4 b4
    have rv : RvSt st Z.T s1 (L.wr s1 (L.nodeAt s1 (L.cpu s1) layout.node.REPROGRAM) 1#u64) := fun y hy => by
      have hyH : y ∈ H.tcbs := by rw [J1.tcbs]; exact hy
      constructor
      · rw [stA_eq, field_wr_node q q.cur (by rw [rp]; omega) (by rw [rp]) hyH (by simp) (by simp)]
      · rw [show runVcpuA y = core.num.U64.wrapping_add y 3672#u64 from rfl,
          field_wr_node q q.cur (by rw [rp]; omega) (by rw [rp]) hyH (by simp) (by simp)]
    exact ⟨⟨Q, Rl, J1.reprog_recA W4.1.blk W4.1.sys W4.1.sym rv⟩, sw1, W4⟩

end

end

end Fl4ProofsA64.P3.Sched
