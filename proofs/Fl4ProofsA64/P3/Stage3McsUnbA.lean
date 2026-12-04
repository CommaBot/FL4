/-
P3 (aarch64, A64-P3 Stage 3, D8 step 3): the MCS Unbind label packaged as `PartFrA`
(`sc_decode_unbind_localA` + conditional write bound + `mcs_partA`). No premise; the notification / reply
membership of the (non-null) words is a statement-level hypothesis of the caller.
-/
import Fl4ProofsA64.P3.ScUnbTopA
import Fl4ProofsA64.P3.Stage3McsFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3
noncomputable section
open Fl4SpecA64

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
local notation "wa" => core.num.U64.wrapping_add

theorem sc_decode_unbind_partA (hA : P0.ArchTotal ar) {N E Rp : Set U64}
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S} {σ : State Unit}
    (hP : TcbPlaced Z.T) (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {a a1 : A} {sc t ct : U64} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64) (hni : scNameA m sc ≠ idleScPtr)
    (hct : ct ∈ Z.T) {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (htSc : obj.Sc.tcb st sc s = ok t)
    (he : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s1, a1))
    (hq : t != 0#u64 → smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hcur : sched.cur_thread st s1 = ok ct)
    (hne : L.mem s1 (scTcbA sc) ≠ ct)
    (hbind : ∀ u, L.mem s1 (scTcbA sc) = u → u ≠ 0#u64 → u ∈ Z.T ∧
      L.mem s1 (scA u) = sc ∧ L.mem s1 (affA u) = L.cpu s1 ∧ L.mem s1 (wa u 3664#u64) = 0#u64)
    (hn : let n := L.mem s1 (scWA sc 40#u64); n ≠ 0#u64 →
      (∃ x, σ.kheap (specPtr n) = some (.notification x)) ∧
        Aligned (nScSc n) ∧ ¬ SReadA st Z m s1 σ (nScSc n))
    (hkr : ∀ x k, σ.kheap (scNameA m sc) = some (.schedContext x k) → ∀ r,
      x.scReplies.head? = some r → ∃ xr, σ.kheap r = some (.reply xr))
    (hrr : let r := L.mem s1 (scReplyA sc); r ≠ 0#u64 →
      Aligned (rNextA r) ∧ ¬ SReadA st Z m s1 σ (rNextA r))
    (hNm : L.mem s1 (scWA sc 40#u64) ≠ 0#u64 → L.mem s1 (scWA sc 40#u64) ∈ N ∧
      (L.mem s1 (scWA sc 40#u64)).val + 64 ≤ 2 ^ 64)
    (hRm : L.mem s1 (scReplyA sc) ≠ 0#u64 → L.mem s1 (scReplyA sc) ∈ Rp ∧
      (L.mem s1 (scReplyA sc)).val + 32 ≤ 2 ^ 64)
    {call : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize} {label : Data}
    (hl : genInvocationType label = .schedContextUnbind) (caps : List Cap) :
    schedcontext.decode st ar s a fl4_abi.label.SchedContextUnbind sc call extra ⦃ r =>
      r.1 = .Ok () ∧ r.2.2 = a1 ∧ ∃ σ2 σ' Q' R',
        (decodeSchedContextInvocation (Z := Unit) label (scNameA m sc) caps).run σ =
          ({(.ok (.invokeSchedContextUnbind (scNameA m sc)), σ)}, False) ∧
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ2)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (scNameA m sc)) σ2 = ({([], σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ r.2.1 σ' ∧
        PartFrA (st := st) N E Rp Z m s r.2.1 σ σ' ⦄ := by
  refine WP.spec_mono (sc_decode_unbind_localA hA H hst hc h0 hni hct hkc hr htSc he hq hcur hne hbind hn hkr hrr hl caps) ?_
  rintro r ⟨h1, h2, σ2, σ', Q', R', hD, hR, hI, H', w⟩
  refine ⟨h1, h2, σ2, σ', Q', R', hD, hR, hI, H', mcs_partA (X := fun b => b = stA ct ∨
      (L.mem s1 (scWA sc 40#u64) ≠ 0#u64 ∧ b = nScSc (L.mem s1 (scWA sc 40#u64))) ∨
      (L.mem s1 (scReplyA sc) ≠ 0#u64 ∧ b = rNextA (L.mem s1 (scReplyA sc)))) ?_ w
    (mcs_restart_invoke_frameA hR hI)⟩
  rintro b (rfl | ⟨hn0, rfl⟩ | ⟨hr0, rfl⟩)
  · exact stA_stepNA hP hct
  · exact nScSc_stepNA (hNm hn0).1 (hNm hn0).2
  · exact rNextA_stepNA (hRm hr0).1 (hRm hr0).2

end
end
end Fl4ProofsA64.P3.Sched
