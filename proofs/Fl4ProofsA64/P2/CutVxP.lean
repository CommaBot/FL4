/-
# P2 (AArch64 integration, P2-A64X gen 22): **the `ARMVCPURun` exit `vq` path reads no PTE word** (`vxa_avoidP`)

The Architect's ruling of 05:59Z, step 2, the last `vq` slot, by `P2/CutVtP.lean`'s route (no new walk):

* **`LocalPath.restrictT P Ex htab`**: a path with its entry states narrowed to `Pre ∧ TabNoEA Ex` (kept by user
  writes when its entry's ASID-table words are aligned and no user words, `tabNoEA_wrS`);
* `VxPre.kU`, **`VxPreR.kU`** (the exit's entry facts at `KUV K Ex`: `VxLay.kU`, the ASID words in `KUV K Ex`'s read
  set by `TabNoEA`, the run frame's user words kept), `VxPreR.kE` (PTE instance: `RegionOKP`, `KsNoEA`);
* **`vxa_localPathP`**: the `vq` slot's path (`vxSlotVA`'s, `vxa_localPathV`) narrowed to `VxPreV ∧ TabNoEA`;
* **`vxa_avoidP`**: `acc`: `vxa_accR` at `K` met with `vxa_accR` at `KUV K ptes` (`interp_guard_meet`); `dec`:
  `vxa_altR` at `KUV K ptes` from `Alt.kU`; `prog`: `IsProg.on`.

Premises: `VxPremVA`'s, `RegionOKP` [J], `KsNoEA` [J] (contract conjuncts), `TabNoEA` [J] at the entry (contract
conjunct, carried to the entry in step 3). No [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.CutVtP
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (KLayout region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV InVcpu vmapV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP)
open Fl4ProofsA64.P2.AvoidWA (exOKA_hu exOKA_pte KsNoEA TabNoEA tabNoEA_wrS)
open Fl4Proofs.P2.Serial (Owner ClsOwner)

noncomputable section

/-- **`P` with its entry states narrowed to `Pre ∧ TabNoEA Ex`** (module docstring). -/
def _root_.Fl4ProofsA64.P2.E2E.LocalPath.restrictT {own : (U64 → U64) → U64 → Owner U64 U64}
    {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}
    (P : E2E.LocalPath own cls ko User) (Ex : U64 → Prop)
    (htab : ∀ s, P.Pre s → ∀ hi : U64, hi.val < 128 →
      Aligned (atAF (P.L.ksb s) hi) ∧ ¬ User (atAF (P.L.ksb s) hi)) : E2E.LocalPath own cls ko User :=
  P.restrict (fun s => P.Pre s ∧ TabNoEA Ex (P.L.ksb s) (P.L.mem s)) (fun _ h => h.1) fun s b v E hb hba => by
    letI := P.L
    refine ⟨(P.side.user_free s b v E.1 hb hba).1, ?_⟩
    intro hi hhi
    have e : P.L.mem (P.L.wr s b v) (atAF (P.L.ksb s) hi) = P.L.mem s (atAF (P.L.ksb s) hi) := by
      rw [P.L.mem_wr _ _ _ _ hba (htab s E.1 hi hhi).1,
        if_neg (fun (h : b = atAF (P.L.ksb s) hi) => (htab s E.1 hi hhi).2 (h ▸ hb))]
    rw [P.L.ksb_wr, e]
    exact E.2 hi hhi

section kuv
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {U' : U64 → Prop} {s : S}
variable (hu : ∀ b, U' b → region K.toKLayout b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488))
  (hv : ∀ v b, InVcpu K v b → ¬ U' b)
include hu hv

theorem _root_.Fl4ProofsA64.P2.PathObl.VxPre.kU (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) :
    VxPre st (KUV K U') T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s :=
  { P with toVBase := P.toVBase.kU hu hv }

/-- **The exit's entry facts at `KUV K U'`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VxPreR.kU (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hT : TabNoEA U' (L.ksb s) (L.mem s)) : VxPreR st (KUV K U') T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s where
  toVxPre := P.toVxPre.kU hu hv
  tab hi hhi := ⟨vxRS_kU.2 ⟨(P.tab hi hhi).1, (hT hi hhi).1⟩,
    fun lo hlo hne => vxRS_kU.2 ⟨(P.tab hi hhi).2 lo hlo hne, (hT hi hhi).2 lo hlo hne⟩⟩
  asid := P.asid
  asidSep := P.asidSep
  hub := P.hub
  vfit := P.vfit
  gbind := P.gbind
  buf h0 :=
    let ⟨U, h1, h2, h3⟩ := P.buf h0
    ⟨U, fun b hb => kuv_user.2 (Or.inl (h1 b hb)), h2, h3⟩

end kuv

/-- **The exit's entry facts at `KUV K ptes`** (`RegionOKP`, `KsNoEA`, `TabNoEA` at the entry). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VxPreR.kE {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop} {vc : U64} {s : S}
    {Kp : KLayoutP} (hKp : RegionOKP Kp) (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout)
    (P : VxPreR st Kp.toKLayoutV T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hT : TabNoEA (· ∈ Kp.ptes) (L.ksb s) (L.mem s)) :
    VxPreR st (KUV Kp.toKLayoutV (· ∈ Kp.ptes)) T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s :=
  P.kU (exOKA_hu (exOKA_pte hKp hks) P.lay.base.ksf) (fun v b hb hp => hKp.novcpu b hp ⟨v, hb⟩) hT

section path
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

/-- **The `ARMVCPURun` exit at a PTE layout**: the `vq` slot's path narrowed to `VxPreV ∧ TabNoEA` (the ASID-table
words aligned and no user words, `VxPreR.tab`). -/
def vxa_localPathP {i : VxArgA S} {Kp : KLayoutP} {m : U64 → U64} (hK : vmapV.ROK Kp.toKLayoutV)
    (h : VxPremVA st ar i Kp.toKLayoutV m) :
    E2E.LocalPath (ownV Kp.toKLayoutV) (OwnMap.cls Kp.toKLayout) (OwnMap.ko Kp.toKLayout m) (· ∈ Kp.user) :=
  ((vxSlotVA st ar hA hm).path i Kp.toKLayoutV m hK h).restrictT (· ∈ Kp.ptes)
    (fun _ P hi hhi => ⟨(P.tab hi hhi).1.1, (P.tab hi hhi).1.2.1⟩)

/-- **`AvoidP` for the `ARMVCPURun` exit** (module docstring). Premises: `VxPremVA`'s, `RegionOKP` [J], `KsNoEA`
[J]; `TabNoEA` [J] at the entry (in `Pre`). No [W]. -/
theorem vxa_avoidP {i : VxArgA S} {Kp : KLayoutP} {m : U64 → U64} (hKp : RegionOKP Kp)
    (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout) (hK : vmapV.ROK Kp.toKLayoutV) (h : VxPremVA st ar i Kp.toKLayoutV m) :
    E2EPA.AvoidP Kp (vxa_localPathP st ar hA hm hK h) where
  acc := fun s a r Pr _ hr hb => by
    have P : VxPreR st Kp.toKLayoutV i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc s :=
      Pr.1.toVxPreR
    have P' := P.kE hKp hks Pr.2
    change localvm.handle_arm_vcpu_run_exit_local st ar s a i.vc i.stop i.w1 i.w2 i.w3 i.hvc = ok r at hr
    change localvm.handle_arm_vcpu_run_exit_local (guard st (rsE (· ∈ Kp.ptes)
      (VxRS (st := st) Kp.toKLayoutV i.Locks) s) (VxWS (st := st) Kp.toKLayoutV i.Locks s)) ar s a
      i.vc i.stop i.w1 i.w2 i.w3 i.hvc = ok r
    have g1 := vxa_accR (st := st) (Locks := i.Locks) hA h.hw hKp.base h.g0 s a r P hr hb
    have g2 := vxa_accR (st := st) (Locks := i.Locks) hA h.hw hKp.base.kU h.g0 s a r P' hr hb
    have hz := vexitA_noZero i.vc i.stop i.w1 i.w2 i.w3 i.hvc
    have g := interp_guard_meet _ hz s a _ ((vxa_eq (ar := ar) _ s a).symm.trans g1)
      ((vxa_eq (ar := ar) _ s a).symm.trans g2)
    exact (vxa_eq (ar := ar) _ s a).trans (interp_guard_of (st := st) _ hz s a _
      (Within.mono (fun x hx => ⟨hx.1, ((vxRS_kU (st := st)).1 hx.2).2⟩) (fun x hx => hx.1) _ s a
        (interp_guard (st := st) _ s a _ g).2) ((vxa_eq (ar := ar) _ s a).symm.trans hr))
  dec := fun s a r Pr _ _ _ s' r' Al h' => by
    have P : VxPreR st Kp.toKLayoutV i.T i.Cs i.Ω i.H i.Sg i.Rp i.Scs i.Nt i.Z i.Ac i.Locks i.vc s :=
      Pr.1.toVxPreR
    have P' := P.kE hKp hks Pr.2
    change localvm.handle_arm_vcpu_run_exit_local st ar s' a i.vc i.stop i.w1 i.w2 i.w3 i.hvc = ok r' at h'
    change localvm.handle_arm_vcpu_run_exit_local (guard st (fun b => ¬ b ∈ Kp.ptes) (fun _ => True)) ar s' a
      i.vc i.stop i.w1 i.w2 i.w3 i.hvc = ok r'
    have h1 := (vxa_eq (ar := ar) _ s' a).symm.trans h'
    have hz := vexitA_noZero i.vc i.stop i.w1 i.w2 i.w3 i.hvc
    refine (vxa_eq (ar := ar) _ s' a).trans ?_
    rcases vxa_altR (st := st) hm hA hKp.base.kU m P'
      (vxa_accR (st := st) (Locks := i.Locks) hA h.hw hKp.base.kU h.g0) (Alt.kU Al) h' with
      ⟨-, hW⟩ | ⟨-, hW⟩ <;>
      exact interp_guard_of (st := st) _ hz s' a r'
        (Within.mono (fun x hx => ((vxRS_kU (st := st)).1 hx).2) (fun _ _ => trivial) _ s' a hW) h1
  prog := IsProg.on (vexitA_isProg S i.vc i.stop i.w1 i.w2 i.w3 i.hvc) _ _ _

end path

end

end Fl4ProofsA64.P2.E2EVA
