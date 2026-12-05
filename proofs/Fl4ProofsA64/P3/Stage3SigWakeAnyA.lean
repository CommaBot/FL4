/-
P3 (aarch64, A64-P3 sigwake2): **`send_signal` waking a thread, at the record** (`JStage3A.sigWakeA`): every signal
neither quiet (`QuietSigA`) nor on an idle notification whose bound thread runs a guest (`VmSigA`), from the waiting
(`sigWaiting_stepA`) and bound-receive (`sigBoundRecv_stepA`) arms. No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SigBoundRecA
import Fl4ProofsA64.P3.Stage3SignalIdleA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

/-- An idle notification whose bound thread runs a guest (the VCPU arm of `send_signal`). -/
def VmSigA (σ : State Unit) (x : Notification) : Prop :=
  x.ntfnObj = .idleNtfn ∧ ∃ t y, x.ntfnBoundTcb = some t ∧ σ.kheap t = some (.tcb y) ∧ y.tcbState = .ext .runningVM

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **A waking `send_signal` at the record** (module docstring). -/
theorem JStage3A.sigWakeA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hq : ¬ QuietSigA σ x) (hvm : ¬ VmSigA σ x) (badge : U64) :
    notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧
      ∃ σ', sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), σ')}, False) ∧
        σ'.machineState = σ.machineState ∧
        (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
          ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar nA)) r.1 a σ' m) ⦄ := by
  have fin : notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧
        ∃ σ', sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), σ')}, False) ∧
          BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ∧ RunVcpuInv st Z.T r.1 ∧
          WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ σ'.machineState = σ.machineState ∧
          (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
            Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.1 →
            J7A st (J7R2A st ar nA) Z H OS r.1 σ' m →
            ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
              (J7A st (J7R2A st ar nA)) r.1 a σ' m) ⦄ := by
    cases ho : x.ntfnObj with
    | activeNtfn b0 => exact absurd (Or.inr ⟨b0, ho⟩) hq
    | waitingNtfn q => exact J.sigWaiting_stepA hA hCs h1 hmb hmax htu hp hk ho badge
    | idleNtfn =>
      have hx := J.ntfn.at_ntfn hp hk
      cases hb : x.ntfnBoundTcb with
      | none => exact absurd (Or.inl ⟨ho, fun t h => by rw [hb] at h; cases h⟩) hq
      | some t =>
        obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hb)
        obtain ⟨y, hy, -⟩ := J.ntfn.tcb _ (hx.bound_mem hb0)
        rw [hbt] at hy
        have nvm : y.tcbState ≠ .ext .runningVM := fun h => hvm ⟨ho, t, y, hb, hy, h⟩
        have hrb : Fl4SpecA64.receiveBlocked y.tcbState = true := by
          refine Bool.of_not_eq_false fun h => hq (Or.inl ⟨ho, fun t' h' => ?_⟩)
          rw [hb] at h'; cases h'
          exact ⟨y, hy, h, nvm⟩
        have hs : ∃ e ro d, y.tcbState = .blockedOnReceive e ro d := by
          cases hts : y.tcbState <;> rw [hts] at hrb <;> first
            | exact ⟨_, _, _, rfl⟩
            | cases hrb
        obtain ⟨e, ro, d, hs⟩ := hs
        exact J.sigBoundRecv_stepA hA hCs h1 hmb hmax htu hp hk ho hb hy hs badge
  refine WP.spec_mono fin ?_
  rintro r ⟨ha, σ', hsp, -, -, w, hms, K⟩
  exact ⟨ha, σ', hsp, hms, fun sysl symL => K sysl symL (J.sys.ent.user.ksb w.1) (J.j57_stepNWA w _).2⟩

end

end

end Fl4ProofsA64.P3
