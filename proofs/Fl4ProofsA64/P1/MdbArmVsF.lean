/-
P1 (aarch64, A64-S1A gen 27, Architect 20:56Z ruling item S1A-b (i)): **MdbArmVs's clause for the first producer
batch — the cap-free decode frame `DF`** (MdbLiveX), shared by the six DF arms of `ArmQIAt.ofDFK` (MdbArmDf: Domain,
IRQ Ack, SetTLSBase, SetPACKeys, SetFlags, VCPU ReadReg).

* **`DfW.notPtW`**: no `DfW` word is a `Pt` word of any `VrOK` placement of the decode's state: a `Pt` word lies in
  `Ω` (`VrOK.om`), hence outside every TCB and node (`SchedQueuesInvX.omega`, QueueCallers' `out_ne_field` /
  `out_ne_node`), outside `Sg` (`VrOK.sg`) and off the low state-block words (`VrOK.ks`).
* (`DM`, the three DM arms of `ArmQIAt.ofDMK`: UnbindNotification, SC Unbind / UnbindObject, SC Consumed)
  **`omega_obj_frame`** (an `Ω` word inside a TCB / endpoint / notification object is a notification frame word),
  **`DmW.notPtW`** (also SC words by `VrOK.sc`, endpoint / notification head and tail words by `omega_obj_frame`).
* **`ArmVsK.ofDF`**, **`ArmVsK.ofDM`** (by MdbArmVs's `ArmVsK.ofWA`): the ASID-table half is the footprint's
  existing `¬ AsW` proof (`DfW.notAsW`, `K8.KW.notAsWE`), passed in, so this module sits upstream of MdbArmDf /
  MdbArmDm and gen 28 adds `(ArmVsK.ofDF … (fun b hd => DfW.notAsW …)).toVs` to `ArmQIAt.ofDFK` / `ofDMK` with the
  field (no producer statement or proof touched: the nine tops go through those two).

Named premises: none. Case facts: none (the hypotheses are `ofDFK` / `ofDMK`'s own: `DecPre`'s queues, `HeapOK`).
-/
import Fl4ProofsA64.P1.MdbArmVs
import Fl4ProofsA64.P1.MdbDfM
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64}

/-- **No `DfW` word is a placed `Pt` word** (module docstring). -/
theorem DfW.notPtW {Ko : Set Nat} {Vc' Ub Pt X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {s0 : S} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt) {b : U64}
    (h : DfW st H.tcbs Cs H.frame H.scBits Ko s0 b) : ¬ PtW Pt b := fun hp => by
  have hO := q.omega b (hvr.om b (Or.inl hp))
  rcases h with (⟨y, hy, K, -, hK, -, -, e⟩ | ⟨c, hc, o, ho, -, e⟩ | h | ⟨c, hc, -⟩ | ⟨e0, he, -⟩) |
    ⟨o, -, hl, -, e⟩
  · exact out_ne_field hO hy (q.tcbs y hy) hK (by rw [e])
  · exact out_ne_node hO hc (q.nodes c hc) ho (by rw [e])
  · exact hvr.sg b (Or.inl hp) h
  · exact absurd hc (Set.notMem_empty c)
  · exact absurd he (Set.notMem_empty e0)
  · exact hvr.ks b (Or.inl hp) o (by omega) e.symm

/-- **A `DF` step keeps every placed `VsR` word**, given its footprint's `¬ AsW` (module docstring). -/
theorem ArmVsK.ofDF {Ko : Set Nat} {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {c : U64}
    {s0 s : S} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (d : DF st H Cs c Ko s0 s)
    (hA : ∀ b, DfW st H.tcbs Cs H.frame H.scBits Ko s0 b → ¬ AsW (L.ksb s0) b) : ArmVsK st H OS Vc s0 s :=
  ArmVsK.ofWA d.w hA fun _ _ hvr _ _ hd => DfW.notPtW q hvr hd

/-! ## The `DM` footprint -/

/-- **An `Ω` word inside a TCB, endpoint or notification object is a frame word** (a notification's frame words;
`HeapOK.disj` for every other object). -/
theorem omega_obj_frame (hH : HeapOK H) {e b : U64} {k : HKind} (he : H e = some k)
    (hk : k = .tcb ∨ k = .ep ∨ k = .ntfn) (h1 : e.val ≤ b.val) (h2 : b.val < e.val + 2 ^ k.bits)
    (hb : b ∈ H.omega) : b ∈ H.frame := by
  obtain ⟨ha, p, k', hp, hk', hin⟩ := hb
  by_cases hpe : p = e
  · rw [hpe] at hp hin hk'
    rw [he] at hp
    obtain rfl := Option.some.inj hp
    rcases hk' with rfl | ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨rfl, hw⟩
    · rcases hk with h | h | h <;> cases h
    · rcases hk with h | h | h <;> cases h
    · rcases hk with h | h | h <;> cases h
    · exact ⟨ha, e, .ntfn, he, Or.inr (Or.inr ⟨rfl, hw⟩), hin⟩
  · exfalso
    have d := hH.disj p k' e k hp he hpe
    simp only [InObj] at hin
    omega

/-- (gen 28) **No `K8.KW` word with endpoints and notifications is a placed `Pt` word** (TCB / node words by
`out_ne_field` / `out_ne_node`, `Sg` and SC words by `VrOK.sg` / `.sc`, endpoint / notification head and tail words
by `omega_obj_frame`). -/
theorem K8.KW.notPtWE {Vc' Ub Pt X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {s0 : S} (hH : HeapOK H) (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt) {b : U64}
    (h : K8.KW st H.tcbs Cs H.frame H.scs H.scBits (EH H) s0 b) : ¬ PtW Pt b := by
  intro hp
  have hO := q.omega b (hvr.om b (Or.inl hp))
  rcases h with ⟨y, hy, K, -, hK, -, -, e⟩ | ⟨c, hc, o, ho, -, e⟩ | h | ⟨c, hc, h⟩ | ⟨e0, he, e⟩
  · exact out_ne_field hO hy (q.tcbs y hy) hK (by rw [e])
  · exact out_ne_node hO hc (q.nodes c hc) ho (by rw [e])
  · exact hvr.sg b (Or.inl hp) h
  · exact hvr.sc b (Or.inl hp) c hc h
  · obtain ⟨k, hk, hkk, h16⟩ : ∃ k, H e0 = some k ∧ (k = .tcb ∨ k = .ep ∨ k = .ntfn) ∧ 16 ≤ 2 ^ k.bits := by
      rcases he with g | g
      · exact ⟨_, g, Or.inr (Or.inl rfl), by simp [HKind.bits]⟩
      · exact ⟨_, g, Or.inr (Or.inr rfl), by simp [HKind.bits]⟩
    have hf := hH.fits e0 _ hk
    have hv : b.val = e0.val ∨ b.val = e0.val + 8 := by
      rcases e with e | e <;> rw [e] <;> simp only [epHeadA, epTSA, layout.ep.HEAD, layout.ep.TAIL_STATE] <;>
        rw [wadd_val (by simp; omega)] <;> simp
    exact hvr.sg b (Or.inl hp) (omega_obj_frame hH hk hkk (by omega) (by omega) (hvr.om b (Or.inl hp)))

/-- **No `DmW` word is a placed `Pt` word** (module docstring). -/
theorem DmW.notPtW {Vc' Ub Pt X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {s0 : S} (hH : HeapOK H) (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt) {b : U64}
    (h : DmW st H Cs s0 b) : ¬ PtW Pt b :=
  Or.elim h (DfW.notPtW q hvr) (K8.KW.notPtWE hH q hvr)

/-- **A `DmW` step keeps every placed `VsR` word**, given its footprint's `¬ AsW` (module docstring). -/
theorem ArmVsK.ofDM {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s0 s : S} (hH : HeapOK H)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq) (w : WritesIn st s0 s (DmW st H Cs s0))
    (hA : ∀ b, DmW st H Cs s0 b → ¬ AsW (L.ksb s0) b) : ArmVsK st H OS Vc s0 s :=
  ArmVsK.ofWA w hA fun _ _ hvr _ _ hd => DmW.notPtW hH q hvr hd

end ST
end R
end W7

end

end Fl4ProofsA64.P1
