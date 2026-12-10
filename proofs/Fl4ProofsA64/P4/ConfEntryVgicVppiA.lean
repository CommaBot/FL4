/-
P4 (DESIGN.md §9), AArch64 confidentiality **W13-S4: the guest VGIC / vPPI entries at the pair** (`ConfEntryVgicVppiA`, over `ConfWitVgicVppiHypsA`).

`.guest (.vgic eisr) (fl4VgicEntryBody eisr)` and `.guest (.vppi irq) (fl4VppiEntryBody irq)` at `witS … mt` / `witS … mt'` (the root task running, no
bound VCPU). The spec body is `fl4AcceptedIrqBody service`: `fl4UpdateTimestamp`, `fl4CheckBudget`, then the service, which is the identity here
(`fl4VgicMaint_noExt` / `fl4VppiEvent_noExt`: no extension object, a TCB at the current thread). So the body's one outcome is `tsS s`.

* `cev_noExt`, `cev_body`, `cev_vgic_body`, `cev_vppi_body`: the exact outcome of the body from any state of any extension with the abstract part of `witSA`.
* `cev_detEmb`, `cev_hEV`: `DetEmb` and the `DetExt` two-run relation of `Bd >>= fl4Finish` (`outs_fl4Finish` from `tsS`: `FinPreI` of `cere_finPre`).
* `witPair_vgic_closed`, `witPair_vppi_closed`: P3's `VgicEntryHyps.concl` / `VppiBoundEntryHyps.concl` at both Rust stores (`wv_vgicHyps`,
  `wv_vppiHyps`) and `conf2_spec`, at `aagW` / `Lb3.mid`.

Named premises: [P] `OpaqueWA`, and the witness clock / shape facts `hsl`, `hr`, `ha`, `ha'`. No [J], no [W], no oracle premise. New module.
-/
import Fl4ProofsA64.P4.ConfWitVgicVppiHypsA
import Fl4ProofsA64.P4.ConfEntryFaultClosedA
import Fl4ProofsA64.P3.ExtPresWit2A

set_option maxHeartbeats 4000000

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
  Fl4AcBase Fl4Spec Fl4SpecA64
open Classical
open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA WClock)

noncomputable section

section
variable {Z : Type} [StateExt Z] {sl : U64} {uw : U64 → U64}

/-- The timestamped state has no extension object (the heap and the arch state are `witSA`'s). -/
theorem cev_noExt {m : U64} {s : State Z} (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    NoExtObjects (tsS s) := by
  have hN : NoExtObjects (witSA wNow m sl uw) := ((NE_iff _).mpr epw_witSA_NE).1
  have hk : (tsS s).kheap = (witSA wNow m sl uw).kheap := (cere_tsFacts (sl := sl) (uw := uw) hW).2.1
  have ha : s.toAbstractState.archState = (witSA wNow m sl uw).toAbstractState.archState := congrArg AbstractState.archState hW
  exact
    { noExtObj := fun p o h => hN.noExtObj p o (by rw [← hk]; exact h)
      noVcpuObj := fun p v h => hN.noVcpuObj p v (by rw [← hk]; exact h)
      tcbNoVcpu := fun t tcb h => hN.tcbNoVcpu t tcb (by rw [← hk]; exact h)
      tcbNoRun := fun t tcb h => hN.tcbNoRun t tcb (by rw [← hk]; exact h)
      noRunningVM := fun t tcb h => hN.noRunningVM t tcb (by rw [← hk]; exact h)
      noCurVcpu := (congrArg (·.armCurrentVcpu) ha).trans hN.noCurVcpu }

/-- **`fl4AcceptedIrqBody service`** with the identity service: one outcome, `tsS s`. -/
theorem cev_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (service : SMonad Z Unit)
    (hS : service (tsS s) = ({((), tsS s)}, False)) :
    Outs (fl4AcceptedIrqBody service : SMonad Z Unit) s {((), tsS s)} := by
  obtain ⟨hcs, hkh, hcons⟩ := cere_tsFacts (sl := sl) (uw := uw) hW
  have hP := cere_finPre (sl := sl) (uw := uw) hW
  have hsc : (tsS s).kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := hP.sc
  have hsuf : fl4RefillSufficient 0 (refillHd (rootScA wNow sl)) = true := by
    simp [fl4RefillSufficient, refillCapacity, refillHd, rootScA, O.hag, hsl, Fl4SpecA64.the]
  unfold fl4AcceptedIrqBody
  refine Outs.bind1 (outs_fl4UpdateTimestamp s) ?_
  refine Outs.bind1 (outs_fl4CheckBudget (s := tsS s) hcs hsc hcons hsuf O.nd) ?_
  exact fun x => Iff.of_eq (congrArg (fun p => x ∈ p.1) hS)

theorem cev_ct {m : U64} {s : State Z} (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) :
    ∃ tcb, (tsS s).kheap (tsS s).curThread = some (.tcb tcb) :=
  ⟨_, by rw [(cere_finPre (sl := sl) (uw := uw) hW).ct]; exact (cere_finPre (sl := sl) (uw := uw) hW).tcb⟩

theorem cev_vgic_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (eisr : Word) :
    Outs (fl4VgicEntryBody eisr : SMonad Z Unit) s {((), tsS s)} :=
  cev_body O hsl hW _ (fl4VgicMaint_noExt (cev_noExt hW) eisr (cev_ct hW))

theorem cev_vppi_body (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) {m : U64} {s : State Z}
    (hW : s.toAbstractState = (witSA wNow m sl uw).toAbstractState) (irq : Word) :
    Outs (fl4VppiEntryBody irq : SMonad Z Unit) s {((), tsS s)} :=
  cev_body O hsl hW _ (fl4VppiEvent_noExt (cev_noExt hW) irq (cev_ct hW))
end

section
variable {L : Type} {mt mt' sl : U64} {uw : U64 → U64}

/-- **`DetEmb` of an entry whose body has the exact outcome `tsS s`**, for any extension. -/
theorem cev_detEmb (O : OpaqueWA) {m : U64} {Bd : ∀ {Z : Type} [StateExt Z], SMonad Z Unit}
    (hb : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), tsS s)}) (view : State Unit → Fl4TimerView) :
    DetEmb (Bd (Z := Unit) >>= fun _ => fl4Finish kLimitA view) (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)))
      (witSA wNow m sl uw) (fun _ => True) := by
  intro τ hτ _
  have eU : Outs (Bd (Z := Unit) >>= fun _ => fl4Finish kLimitA view : SMonad Unit Unit) (witSA wNow m sl uw)
      (FinOut view sl (tsS (witSA wNow m sl uw))) :=
    Outs.bind1 (hb (witSA wNow m sl uw) rfl) (outs_fl4Finish (cere_finPre (sl := sl) (uw := uw) rfl) O.nd kLimitA view)
  have eD : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)) : SMonad DetExt Unit)
      (emb (witSA wNow m sl uw)) (FinOut (fun s => view (trunc s)) sl (tsS (emb (witSA wNow m sl uw)))) :=
    Outs.bind1 (hb (Z := DetExt) (emb (witSA wNow m sl uw)) rfl)
      (outs_fl4Finish (cere_finPre (sl := sl) (uw := uw) (s := emb (witSA wNow m sl uw)) rfl) O.nd kLimitA _)
  obtain ⟨x, hx, hxe⟩ := (eU ((), τ)).1 hτ
  have hτe : τ = {x.2 with reprogramTimer := false} := (Prod.mk.inj hxe).2
  rcases hx with ⟨hk, hx⟩ | ⟨hk, ms', hms, hx⟩
  · refine ⟨{tsS (emb (witSA wNow m sl uw)) with reprogramTimer := false},
      (eD _).2 ⟨((), tsS (emb (witSA wNow m sl uw))), Or.inl ⟨hk, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl
  · refine ⟨{(({tsS (emb (witSA wNow m sl uw)) with machineState := ms'}) : State DetExt) with reprogramTimer := false},
      (eD _).2 ⟨((), {tsS (emb (witSA wNow m sl uw)) with machineState := ms'}), Or.inr ⟨hk, ms', hms, rfl⟩, rfl⟩, ?_⟩
    rw [hτe, hx]; rfl

/-- **The `DetExt` two-run relation of such an entry.** -/
theorem cev_hEV (O : OpaqueWA) {Bd : ∀ {Z : Type} [StateExt Z], SMonad Z Unit}
    (hb : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow mt sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), tsS s)})
    (hb' : ∀ {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow mt' sl uw).toAbstractState →
      Outs (Bd (Z := Z)) s {((), tsS s)})
    (aag : PASA L) (l : L) (hRE : ReadsEquiv aag (witSA wNow mt sl uw) (witSA wNow mt' sl uw))
    (hAE : AffectsEquiv aag l (witSA wNow mt sl uw) (witSA wNow mt' sl uw)) (view view' : State Unit → Fl4TimerView) :
    ∀ x ∈ ((Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s))) (emb (witSA wNow mt sl uw))).1,
      ∀ y ∈ ((Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view' (trunc s))) (emb (witSA wNow mt' sl uw))).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  intro x hx y hy
  have eD₁ : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view (trunc s)) : SMonad DetExt Unit)
      (emb (witSA wNow mt sl uw)) (FinOut (fun s => view (trunc s)) sl (tsS (emb (witSA wNow mt sl uw)))) :=
    Outs.bind1 (hb (Z := DetExt) (emb (witSA wNow mt sl uw)) rfl)
      (outs_fl4Finish (cere_finPre (sl := sl) (uw := uw) (s := emb (witSA wNow mt sl uw)) rfl) O.nd kLimitA _)
  have eD₂ : Outs (Bd (Z := DetExt) >>= fun _ => fl4Finish kLimitA (fun s => view' (trunc s)) : SMonad DetExt Unit)
      (emb (witSA wNow mt' sl uw)) (FinOut (fun s => view' (trunc s)) sl (tsS (emb (witSA wNow mt' sl uw)))) :=
    Outs.bind1 (hb' (Z := DetExt) (emb (witSA wNow mt' sl uw)) rfl)
      (outs_fl4Finish (cere_finPre (sl := sl) (uw := uw) (s := emb (witSA wNow mt' sl uw)) rfl) O.nd kLimitA _)
  obtain ⟨r₁, h₁⟩ := finOut_mr ((eD₁ x).1 hx)
  obtain ⟨r₂, h₂⟩ := finOut_mr ((eD₂ y).1 hy)
  have hb1 : ReadsEquiv aag (tsS (emb (witSA wNow mt sl uw))) (tsS (emb (witSA wNow mt' sl uw))) := cere_reads_ts hRE.emb
  have ha1 : AffectsEquiv aag l (tsS (emb (witSA wNow mt sl uw))) (tsS (emb (witSA wNow mt' sl uw))) := cere_affects_ts hAE.emb
  rw [h₁, h₂]
  exact ⟨(ReadsEquiv.of_mr aag _ r₁ false).symm.trans (hb1.trans (ReadsEquiv.of_mr aag _ r₂ false)),
    (AffectsEquiv.of_mr aag l _ r₁ false).symm.trans (ha1.trans (AffectsEquiv.of_mr aag l _ r₂ false))⟩

variable {r : U64}

/-- **The fourth closed AArch64 Rust-level two-run non-interference theorem family, `vgic`** (`eisr = 1`, no bound VCPU): P3's
`kernelEntry_vgicA` (`wv_vgicHyps.concl`) at both Rust stores `witS … mt` / `witS … mt'`, with `conf2_spec` at the three-label policy `aagW` and
label `mid`, `DetEmb` (`cev_detEmb`) and `hEV` (`cev_hEV`) discharged. Named premises: [P] `OpaqueWA`, the witness facts `hsl`, `hr`, `ha`, `ha'`.
No [J], no [W], no oracle premise. -/
theorem witPair_vgic_closed (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.guest (.vgic 1#u64) (fl4VgicEntryBody (1#u64).bv))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.guest (.vgic 1#u64) (fl4VgicEntryBody (1#u64).bv))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.guest (.vgic 1#u64) (fl4VgicEntryBody (1#u64).bv)) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kGuestBodyA bst AR1 (witS r wNow mt sl uw) a (.vgic 1#u64)))) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.guest (.vgic 1#u64) (fl4VgicEntryBody (1#u64).bv)) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kGuestBodyA bst AR1 (witS r wNow mt' sl uw) a' (.vgic 1#u64)))) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wv_vgicHyps (r := r) (mt := mt) (uw := uw) O hsl hr a ha).concl
  have H₂ := (wv_vgicHyps (r := r) (mt := mt') (uw := uw) O hsl hr a' ha').concl
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (fl4VgicEntryBody (1#u64).bv : SMonad Z Unit) s {((), tsS s)} := fun s hW => cev_vgic_body O hsl hW _
  exact conf2_spec aagW Lb3.mid (R₁ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (R₂ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cev_detEmb O (Bd := fun {Z : Type} [StateExt Z] => (fl4VgicEntryBody (1#u64).bv : SMonad Z Unit)) (hb (m := mt)) _)
    (cev_detEmb O (Bd := fun {Z : Type} [StateExt Z] => (fl4VgicEntryBody (1#u64).bv : SMonad Z Unit)) (hb (m := mt')) _)
    (cev_hEV O (Bd := fun {Z : Type} [StateExt Z] => (fl4VgicEntryBody (1#u64).bv : SMonad Z Unit)) (hb (m := mt)) (hb (m := mt'))
      aagW Lb3.mid hRE hAE _ _)

/-- **`vppi`** (`irq = 26`, a non-timer line, no bound VCPU): as `witPair_vgic_closed`, with `wv_vppiHyps`. -/
theorem witPair_vppi_closed (O : OpaqueWA) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (h : mt ≠ mt') (a a' : WA) (ha : WClock a (witSA wNow mt sl uw).machineState)
    (ha' : WClock a' (witSA wNow mt' sl uw).machineState) :
    witS r wNow mt sl uw ≠ witS r wNow mt' sl uw ∧ PasRefined aagW (witSA wNow mt sl uw) ∧ PasRefined aagW (witSA wNow mt' sl uw) ∧
      ReadsEquiv aagW (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧ AffectsEquiv aagW Lb3.mid (witSA wNow mt sl uw) (witSA wNow mt' sl uw) ∧
      WP.spec (kCodeA bst AR1 (witS r wNow mt sl uw) a (.guest (.vppi 26#u64) (fl4VppiEntryBody (26#u64).bv))) fun o₁ =>
      WP.spec (kCodeA bst AR1 (witS r wNow mt' sl uw) a' (.guest (.vppi 26#u64) (fl4VppiEntryBody (26#u64).bv))) fun o₂ =>
        ∃ τ₁ τ₂, ((), τ₁) ∈ ((kOpA (.guest (.vppi 26#u64) (fl4VppiEntryBody (26#u64).bv)) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kGuestBodyA bst AR1 (witS r wNow mt sl uw) a (.vppi 26#u64)))) (witSA wNow mt sl uw)).1 ∧
          ((), τ₂) ∈ ((kOpA (.guest (.vppi 26#u64) (fl4VppiEntryBody (26#u64).bv)) >>= fun _ => fl4Finish kLimitA
            (gapViewA bst AR1 (kGuestBodyA bst AR1 (witS r wNow mt' sl uw) a' (.vppi 26#u64)))) (witSA wNow mt' sl uw)).1 ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₁.1 o₁.2 τ₁ ∧
          KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) o₂.1 o₂.2 τ₂ ∧
          ReadsEquiv aagW τ₁ τ₂ ∧ AffectsEquiv aagW Lb3.mid τ₁ τ₂ := by
  obtain ⟨hne', hR₁, hR₂, hRE, hAE⟩ := cews_policy (sl := sl) (uw := uw) h
  refine ⟨witPair_rust_ne h, hR₁, hR₂, hRE, hAE, ?_⟩
  have H₁ := (wv_vppiHyps (r := r) (mt := mt) (uw := uw) O hsl hr a ha).concl
  have H₂ := (wv_vppiHyps (r := r) (mt := mt') (uw := uw) O hsl hr a' ha').concl
  have hb : ∀ {m : U64} {Z : Type} [StateExt Z] (s : State Z), s.toAbstractState = (witSA wNow m sl uw).toAbstractState →
      Outs (fl4VppiEntryBody (26#u64).bv : SMonad Z Unit) s {((), tsS s)} := fun s hW => cev_vppi_body O hsl hW _
  exact conf2_spec aagW Lb3.mid (R₁ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    (R₂ := fun s' a' τ => KExitA bst AR1 (fun _ _ => True) Wit2.ar1_plat.ipa (w1MA IB 1) s' a' τ)
    H₁ H₂ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (cev_detEmb O (Bd := fun {Z : Type} [StateExt Z] => (fl4VppiEntryBody (26#u64).bv : SMonad Z Unit)) (hb (m := mt)) _)
    (cev_detEmb O (Bd := fun {Z : Type} [StateExt Z] => (fl4VppiEntryBody (26#u64).bv : SMonad Z Unit)) (hb (m := mt')) _)
    (cev_hEV O (Bd := fun {Z : Type} [StateExt Z] => (fl4VppiEntryBody (26#u64).bv : SMonad Z Unit)) (hb (m := mt)) (hb (m := mt'))
      aagW Lb3.mid hRE hAE _ _)

end

end

end Fl4ProofsA64.P4
