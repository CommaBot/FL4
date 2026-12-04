/-
P3 (AArch64, delete hooks W3, contract §72): **the Thread finaliser's first three calls** — `smp.remote_tcb_stall`
(a no-op under [S] `numNodes = 1`), `vcpu.detach` and `notification.unbind_notification` — refine
`fl4VcpuDetach t` followed by `unbindNotification t`, and `JStage3TA` holds again.

Premises: [S] `h1`; [P] `hCs`; [P] `hDet`, the conclusion of S4's frozen `vcpu_detach_stage3TA`
(`handoff/s4-detach-stmt.lean`) at `(s, a, σ, t)`, verbatim. That theorem's own premises (among them `SchedValidA σ`,
G1's F8, and `hClFlushState`) are the caller's.
-/
import Fl4ProofsA64.P3.DelThrUnbindA
import Fl4ProofsA64.P3.Stage3TA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3PreemptTA
import Fl4ProofsA64.P3.Stage3SchedValidA
import Fl4ProofsA64.P3.VcpuPremisesA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu
open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- **The Thread finaliser's front** (module docstring). -/
theorem thrFront_recA {Ag : Set Aeneas.Std.U64}
    {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    {t : U64} (ht : t ∈ Z.T)
    (hDet : vcpu.detach st ar s a t ⦃ res =>
      ∃ (Q' : U64 → U64 → List U64) (R' : U64 → List U64) (hw' : HwRootA) (σ' : Fl4SpecA64.State Unit),
        ((), σ') ∈ (fl4VcpuDetach (specPtr t) σ).1 ∧
        JStage3TA st AR { Z with Q := Q', R := R', hw := hw' } H OS U Ac Pp Tb Lv ia ie
          N E Rp Bf stack κ n (J5A st) J7 res.1 res.2 σ' m ∧
        SchedValidA σ' ∧
        VcSym1A st Z.T res.1 ∧ VcSym2A st Z.V res.1 ∧
        Clock res.2 σ'.machineState ∧
        -- Cleared VCPU / run-link words on `t` and any previously bound VCPU `v₀`
        L.mem res.1 (wa t 3664#u64) = 0#u64 ∧
        L.mem res.1 (runVcpuA t) = 0#u64 ∧
        (L.mem s (wa t 3664#u64) ≠ 0#u64 →
          L.mem res.1 (L.mem s (wa t 3664#u64)) = 0#u64 ∧
          L.mem res.1 (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64) ∧
        -- Concrete frame guarantees needed by the rest of `finalise_cap_object (.Thread t) true`
        L.ksb res.1 = L.ksb s ∧ L.cpu res.1 = L.cpu s ∧
        (∀ y ∈ OS, capA st res.1 y = capA st s y) ∧
        L.mem res.1 (boundA t) = L.mem s (boundA t) ∧
        L.mem res.1 (scA t) = L.mem s (scA t) ∧
        L.mem res.1 (stA t) = L.mem s (stA t) ∧
        -- Spec-side frame on `t` (other than `tcbVcpu` / `tcbRunVcpu`)
        (∀ x, σ.kheap (specPtr t) = some (.tcb x) →
          ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
            x'.tcbArch.tcbVcpu = none ∧ x'.tcbExt.tcbRunVcpu = none ∧
            x'.tcbBoundNotification = x.tcbBoundNotification ∧
            x'.tcbSchedContext = x.tcbSchedContext ∧
            x'.tcbState = x.tcbState) ∧
        Std6GA st Ag Z H OS Bf res.1 σ' ⦄) :
    (do
      let (s1, a1) ← smp.remote_tcb_stall st ar s a t
      let (s2, a2) ← vcpu.detach st ar s1 a1 t
      let s3 ← notification.unbind_notification st s2 t
      ok (s3, a2)) ⦃ r =>
      ∃ (Q' : U64 → U64 → List U64) (R' : U64 → List U64) (hw' : HwRootA) (σ1 σ2 : Fl4SpecA64.State Unit),
        ((), σ1) ∈ (fl4VcpuDetach (specPtr t) σ).1 ∧
        unbindNotification (Z := Unit) (specPtr t) σ1 = ({((), σ2)}, False) ∧
        JStage3TA st AR { Z with Q := Q', R := R', hw := hw' } H OS U Ac Pp Tb Lv ia ie
          N E Rp Bf stack κ n (J5A st) J7 r.1 r.2 σ2 m ∧
        SchedValidA σ1 ∧ Clock r.2 σ2.machineState ∧ σ2.machineState = σ1.machineState ∧
        L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧
        (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧
        L.mem r.1 (wa t 3664#u64) = 0#u64 ∧ L.mem r.1 (runVcpuA t) = 0#u64 ∧
        L.mem r.1 (scA t) = L.mem s (scA t) ∧ L.mem r.1 (stA t) = L.mem s (stA t) ∧
        (∀ R7 : Set U64 → JSlotA S, J7 = J7LA st R7 → (∀ y, IsSlotA Z.th y → y ∈ OS) → Std6GA st Ag Z H OS Bf r.1 σ2) ⦄ := by
  rw [J.stall_singleA hCs h1 ht, bind_ok]
  refine WP.spec_bind hDet ?_
  rintro ⟨s2, a2⟩ ⟨Q', R', hw', σ1, m1, J1, sv, -, -, cl, v0, rv0, -, kb, cpu, caps, -, sc, sta, -, h6⟩
  dsimp only at J1 cl v0 rv0 kb cpu caps sc sta ⊢
  refine WP.spec_bind (J1.thrUnbind_recA (t := t) ht) ?_
  rintro s3 ⟨σ2, sp, J2, w, -, osk, -, -, rk, tw, k6⟩
  rw [WP.spec_ok]
  have e3664 : L.mem s3 (wa t 3664#u64) = L.mem s2 (wa t 3664#u64) :=
    tw t ht _ (by simp) (by simp) (by simp)
  have erv : L.mem s3 (runVcpuA t) = L.mem s2 (runVcpuA t) := by
    unfold runVcpuA; exact tw t ht _ (by simp) (by simp) (by simp)
  have esc : L.mem s3 (scA t) = L.mem s2 (scA t) := by
    unfold Fl4ProofsA64.P1.scA; exact tw t ht _ (by simp) (by simp) (by simp)
  have est : L.mem s3 (stA t) = L.mem s2 (stA t) := by
    have h : stA t = wa t 3328#u64 := by rw [stA_eq]
    rw [h]; exact tw t ht _ (by simp) (by simp) (by simp)
  have em : σ2.machineState = σ1.machineState := by rw [rk.1]
  exact ⟨Q', R', hw', σ1, σ2, m1, sp, J2, sv, em ▸ cl, em, w.1.trans kb, w.2.1.trans cpu,
    fun y hy => (osk.capA hy).trans (caps y hy), e3664.trans v0, erv.trans rv0, esc.trans sc, est.trans sta,
    fun R7 e sub => (k6 R7 e sub (h6.ghostA Z.G Q' R' hw')).ghostA Z.G Z.Q Z.R Z.hw⟩

end

end Fl4ProofsA64.P3.Vcpu
