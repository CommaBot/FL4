/-
P3 (aarch64, A64-P3 Lift 3b labels): **the outcome shape of the TCB slot-delete labels**.

* **`TcbDelOutA`**: the outcome shape of the TCB labels that first delete a TCB slot (DelBodyA frozen clauses): the
  caller's restart, then `Ok` with the spec's invocation, `JStage3A` and `BodyEndA`, or `Preempted` with the spec's
  error, `JStage3A` and `BodyPreA`.
* **`ipcBufNone_ofNullA`**: an emptied buffer slot leaves no usable IPC buffer in the spec TCB.
* `JSyscallA.setIpcBufZeroA` is in `Stage3LiftTcbBufNzA`.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3TcbDelStepA
import Fl4ProofsA64.P3.Stage3TcbPreExitA
import Fl4ProofsA64.P3.Stage3TcbBufStepA
import Fl4ProofsA64.P3.Stage3TcbTlsA
import Fl4ProofsA64.P3.Stage3LiftMachA
import Fl4ProofsA64.P3.TcbInvokeBufferA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

variable (st) in
/-- **The outcome of a TCB label that deletes a TCB slot** (module docstring), for the invocation `Inv κs`
(`κs` the invoked slot). -/
def TcbDelOutA (AR : A → HwRootA → Prop) (Clock : A → Fl4SpecA64.MachineState → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (κ : U64 → U64)
    (n : Nat) (m : Fl4SpecA64.McState) (ar : machine.Arch A) (ipa : U64) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (Inv : CslotPtr → TcbInvocation) (r : core.result.Result Unit error.Exc) (s3 : S) (a3 : A) : Prop :=
  ∃ xc σ1 σ3, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
    setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
    ∃ (G' : MdbGhostA) (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac' : Set U64)
      (Bf' : Set (U64 × Fl4SpecA64.Word)) (stack' : U64 → List U64),
      JStage3A st AR { Z with G := G', Q := Q, R := R, hw := hw } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf' stack' κ n
        (J5A st) (J7A st (J7R2A st ar ipa)) s3 a3 σ3 m ∧
      ((r = .Ok () ∧ (∀ κs, (.ok [], σ3) ∈ ((fl4InvokeTcb (Inv κs)).run σ1).1) ∧ Sched.BodyEndA σ σ3 m) ∨
        (r = .Err .Preempted ∧ (∀ κs, (.error (), σ3) ∈ ((fl4InvokeTcb (Inv κs)).run σ1).1) ∧
          BodyPreA σ3 m ∧ σ3.curThread = σ.curThread ∧ PreExitA σ3 ∧ Clock a3 σ3.machineState))

/-- **An emptied buffer slot leaves no usable IPC buffer** (module docstring). -/
theorem ipcBufNone_ofNullA {th : TypedHeapA} {s : S} {σ : Fl4SpecA64.State Unit} (hR : StateRelA th (L.mem s) σ)
    {t : U64} (ht : th t = some .tcb) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hnull : capA st s (sbWordA t) = .Null) : ∀ b, ipcBufOfA b x = none := by
  intro b
  obtain ⟨x', hk', hs⟩ := hR.tcb t ht
  rw [hk] at hk'; cases hk'
  obtain ⟨ac, hac, hca⟩ := hs 2 (by decide)
  rw [tcbCnodeMap_twoA] at hac
  cases hac
  obtain ⟨-, hab⟩ := hca
  rw [capAtA_eq, bufSlot_eqA, hnull] at hab
  have e : x.tcbIpcframe = .nullCap := hab.symm
  unfold ipcBufOfA
  rw [e]

end

end

end Fl4ProofsA64.P3
