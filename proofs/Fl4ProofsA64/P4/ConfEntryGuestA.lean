/-
P4 (DESIGN.md §9), AArch64 confidentiality **W12-S4, stage S5b-Guest: the guest entries `vcpuFault` / `vgic` / `vppi` at the Rust level**
(`ConfEntryGuestA`, prefix `cega_`; twin of `ConfEntryTopA`, over the frozen `KEventA.guest e op` with `op : SMonad Unit Unit`, 0 frozen edits).

The guest bodies (`fl4VcpuFaultBody`, `fl4VgicEntryBody`, `fl4VppiEntryBody`) are `Z`-uniform; `kOpA (.guest _ op) = op`, and `DetEmb` ties the
`Unit` form `op` to the `DetExt` form, exactly as for `conf_interrupt`.
* `cega_accepted_rr`: `fl4AcceptedIrqBody service` in two runs when `service` is a no-op at the post-`checkBudget` states (`cfb_irq_rr`'s template).
* `cega_hEV_vgic` / `cega_hEV_vppi`: under `NoExtObjects` at those states, `fl4VgicMaint_noExt` / `fl4VppiEvent_noExt` make the service the identity.
* `cega_ip_rr`, `cega_vcpuFault_rr`: the `FaultIP := NextIP` write (`fl4VcpuFaultIP`), then `handleFault` of the plain `VCPUFault`
  (`handleHypervisorFault_vcpu`, [S] `hsr₃₂ ≠ 0x2000000`; no `SyndromeAgree`) behind the budget gate.
* `cega_witSA_entry`: the entry-side half of the vgic / vppi premise `CegaNoExt` holds at `witSA` (non-vacuity).
* `conf_vgic`, `conf_vppi`, `conf_vcpuFault`: the entries through `conf2K_spec`. `vcpuExit` is skipped (no caller in `entry.rs`).
Named premises: [J-det] `DetEmb`; [S] `NoExtObjects` and a TCB at the current thread after the budget check (vgic / vppi), `hsr₃₂ ≠ 0x2000000`,
`CfFinPre`, `Fl4Cst`, `CbrPre` / `PostponePre` / `FhQ` as in `ConfFl4BodyA`. New module.
-/
import Fl4ProofsA64.P4.ConfEntryTopA
import Fl4ProofsA64.P3.ExtPresWit2A

namespace Fl4ProofsA64.P4

open Aeneas Aeneas.Std Result
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Fl4ProofsA64.P3.Sched
open Classical
open Fl4ProofsA64.P3.Wit

noncomputable section

variable {L : Type}

/-- **`fl4AcceptedIrqBody service` in two runs** when the service is the identity at the states after the budget check. -/
theorem cega_accepted_rr (K : Fl4Cst) (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t)
    (hA : AffectsEquiv aag l s t) (hC : CbrPre aag l (cfbF s))
    (hCT : ∀ u ∈ ((chargeMid (cfbF s).consumedTime : SMonad DetExt Unit) (cfbF t)).1, PostponePre aag l u.2)
    {service : SMonad DetExt Unit}
    (hS : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF s)).1, ∀ x ∈ (service r.2).1, x = ((), r.2))
    (hS' : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF t)).1, ∀ x ∈ (service r.2).1, x = ((), r.2))
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4AcceptedIrqBody service : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4AcceptedIrqBody service : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  unfold fl4AcceptedIrqBody at hx hy
  rw [fl4CheckBudget_eq_l4v K.1 K.2.1 K.2.2.1 K.2.2.2] at hx hy
  obtain ⟨u, hu, hx1⟩ := bind_mem hx
  obtain ⟨v, hv, hy1⟩ := bind_mem hy
  obtain ⟨hI1, hA1⟩ := cfb_uts_rr aag l hI hA hu hv
  have eu : u = ((), cfbF s) := cfb_uts_eval hu
  have ev : v = ((), cfbF t) := cfb_uts_eval hv
  subst eu ev
  obtain ⟨⟨r, S⟩, hr, hx2⟩ := bind_mem hx1
  obtain ⟨⟨r', S'⟩, hr', hy2⟩ := bind_mem hy1
  obtain ⟨-, hI2, hA2⟩ := checkBudget_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw
    hC.cur.hscr hC.pre hCT hr hr'
  have ex : x = ((), S) := hS _ hr x hx2
  have ey : y = ((), S') := hS' _ hr' y hy2
  rw [ex, ey]
  exact ⟨hI2, hA2⟩

/-- [S] The state after the budget check has no extension object and a TCB at the current thread. -/
def CegaNoExt (σ : State DetExt) : Prop := NoExtObjects σ ∧ ∃ tcb, σ.kheap σ.curThread = some (.tcb tcb)

/-- **`.guest (.vgic eisr)`**: body, then the finish. -/
theorem cega_hEV_vgic (K : Fl4Cst) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L) (eisr : Word)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hN : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₁))).1, CegaNoExt r.2)
    (hN' : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₂))).1, CegaNoExt r.2)
    (hF : ∀ x ∈ ((fl4VgicEntryBody eisr : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4VgicEntryBody eisr : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre limit (viewD view) aag l x.2 y.2) :
    ∀ x ∈ ((opD limit view (fl4VgicEntryBody eisr)) (emb σ₁)).1,
      ∀ y ∈ ((opD limit view (fl4VgicEntryBody eisr)) (emb σ₂)).1, KernOut aag l x.2 y.2 := by
  have hS : ∀ {w : State DetExt}, (∀ r ∈ ((checkBudget : SMonad DetExt Bool) w).1, CegaNoExt r.2) →
      ∀ r ∈ ((checkBudget : SMonad DetExt Bool) w).1, ∀ x ∈ ((fl4VgicMaint eisr : SMonad DetExt Unit) r.2).1, x = ((), r.2) :=
    fun h r hr x hx => by
      obtain ⟨hn, hc⟩ := h r hr
      rw [fl4VgicMaint_noExt hn eisr hc] at hx
      exact Set.mem_singleton_iff.mp hx
  exact cfe_seq limit (viewD view) K aag l hd hcls
    (fun x hx y hy => cega_accepted_rr K aag l hI hA hC hCT (hS hN) (hS hN') hx hy) hF

/-- **`.guest (.vppi irq)`**: body, then the finish. -/
theorem cega_hEV_vppi (K : Fl4Cst) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L) (irq : Word)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hN : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₁))).1, CegaNoExt r.2)
    (hN' : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₂))).1, CegaNoExt r.2)
    (hF : ∀ x ∈ ((fl4VppiEntryBody irq : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4VppiEntryBody irq : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre limit (viewD view) aag l x.2 y.2) :
    ∀ x ∈ ((opD limit view (fl4VppiEntryBody irq)) (emb σ₁)).1,
      ∀ y ∈ ((opD limit view (fl4VppiEntryBody irq)) (emb σ₂)).1, KernOut aag l x.2 y.2 := by
  have hS : ∀ {w : State DetExt}, (∀ r ∈ ((checkBudget : SMonad DetExt Bool) w).1, CegaNoExt r.2) →
      ∀ r ∈ ((checkBudget : SMonad DetExt Bool) w).1, ∀ x ∈ ((fl4VppiEvent irq : SMonad DetExt Unit) r.2).1, x = ((), r.2) :=
    fun h r hr x hx => by
      obtain ⟨hn, hc⟩ := h r hr
      rw [fl4VppiEvent_noExt hn irq hc] at hx
      exact Set.mem_singleton_iff.mp hx
  exact cfe_seq limit (viewD view) K aag l hd hcls
    (fun x hx y hy => cega_accepted_rr K aag l hI hA hC hCT (hS hN) (hS hN') hx hy) hF

/-- **The `FaultIP := NextIP` write** of the vCPU fault entry on a readable current thread, in two runs. -/
theorem cega_ip_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hr : aag.canRead s.curThread) {x0 : Tcb} (hk : s.kheap s.curThread = some (.tcb x0))
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4VcpuFaultIP s.curThread : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4VcpuFaultIP t.curThread : SMonad DetExt Unit) t).1) :
    (ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) ∧ x.2.curThread = s.curThread := by
  have hc : s.curThread = t.curThread := hI.curThread
  have hkt : t.kheap s.curThread = some (.tcb x0) := by rw [← kheap_eq_of_obs hI hA (Or.inl hr)]; exact hk
  rw [← hc] at hy
  let u : UserContext := ⟨(archTcbContextGet x0.tcbArch).userFpuState, Function.update (archTcbContextGet x0.tcbArch).userRegs .faultIP
    ((archTcbContextGet x0.tcbArch).userRegs .nextIP)⟩
  have hf : (NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n) : UserMonad Unit)
      (archTcbContextGet x0.tcbArch) = ({((), u)}, False) := by
    show ((getRegister nextInstructionRegister >>= fun n => setRegister faultRegister n : UserMonad Unit)
      (archTcbContextGet x0.tcbArch)) = _
    rw [nd_bind_det (getRegister nextInstructionRegister) _ _ ((archTcbContextGet x0.tcbArch).userRegs .nextIP) rfl]
    rfl
  have hs := asUser_writeD hk (f := NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n)) hf
  have ht := asUser_writeD hkt (f := NonDet.bind (getRegister nextInstructionRegister) (fun n => setRegister faultRegister n)) hf
  unfold fl4VcpuFaultIP at hx hy
  rw [hs] at hx
  rw [ht] at hy
  have ex : x = ((), updK s s.curThread (.tcb { x0 with tcbArch := archTcbContextSet u x0.tcbArch })) := hx
  have ey : y = ((), updK t s.curThread (.tcb { x0 with tcbArch := archTcbContextSet u x0.tcbArch })) := hy
  rw [ex, ey]
  exact ⟨⟨hI.write_same _ (NonArch.tcb _), hA.write_same _ (NonArch.tcb _)⟩, rfl⟩

/-- The fault `fl4VcpuFaultBody hsr` delivers under the [S] guard. -/
abbrev cegaF (hsr : Word) : Fault := .archFault (.vcpuFault (ucast 64 (ucast 32 hsr : Word32)))

/-- **`fl4VcpuFaultBody` in two runs**: budget gate, `FaultIP` write, `handleFault` of the plain `VCPUFault` ([S] `hsr₃₂ ≠ 0x2000000`). -/
theorem cega_vcpuFault_rr (K : Fl4Cst) (aag : PASA L) (l : L) (hsr : Word) (hne : (ucast 32 hsr : Word32) ≠ 0x2000000)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hC : CbrPre aag l (cfbF s))
    (hCT : ∀ u ∈ ((chargeMid (cfbF s).consumedTime : SMonad DetExt Unit) (cfbF t)).1, PostponePre aag l u.2)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1,
      r.1 = true → aag.canRead r.2.curThread ∧ (∃ x0, r.2.kheap r.2.curThread = some (.tcb x0)) ∧
        ∀ p ∈ ((fl4VcpuFaultIP r.2.curThread : SMonad DetExt Unit) r.2).1, ∀ q ∈ ((fl4VcpuFaultIP r'.2.curThread : SMonad DetExt Unit) r'.2).1,
          FhQ aag (cegaF hsr) p.2 q.2)
    {x y : Unit × State DetExt} (hx : x ∈ ((fl4VcpuFaultBody hsr : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((fl4VcpuFaultBody hsr : SMonad DetExt Unit) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  rw [fl4VcpuFaultBody_eq hsr hne] at hx hy
  unfold fl4BudgetVcpuFault fl4BudgetOk at hx hy
  rw [fl4CheckBudgetRestart_eq_l4v K.1 K.2.1 K.2.2.1 K.2.2.2] at hx hy
  obtain ⟨b1, hb1, hx1⟩ := bind_mem hx
  obtain ⟨c1, hc1, hy1⟩ := bind_mem hy
  obtain ⟨u, hu, hu1⟩ := bind_mem hb1
  obtain ⟨v, hv, hv1⟩ := bind_mem hc1
  obtain ⟨hI1, hA1⟩ := cfb_uts_rr aag l hI hA hu hv
  have eu : u = ((), cfbF s) := cfb_uts_eval hu
  have ev : v = ((), cfbF t) := cfb_uts_eval hv
  subst eu ev
  have hu1' : b1 ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1 := hu1
  have hv1' : c1 ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1 := hv1
  obtain ⟨hrr, hI2, hA2⟩ := checkBudgetRestart_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw
    hC.cur.hscr hC.pre hCT hC.post hu1' hv1'
  rcases when_memT hx1 with ⟨hc, hx3⟩ | ⟨hc, hx3⟩ <;> rcases when_memT hy1 with ⟨hc', hy3⟩ | ⟨hc', hy3⟩
  · obtain ⟨hr1, ⟨x0, hk⟩, hq⟩ := hQ _ hu1' _ hv1' hc
    obtain ⟨g, hg, hx4⟩ := bind_mem hx3
    obtain ⟨g', hg', hy4⟩ := bind_mem hy3
    have e : g = (b1.2.curThread, b1.2) := hg
    have e' : g' = (c1.2.curThread, c1.2) := hg'
    subst e e'
    obtain ⟨p, hp, hx5⟩ := bind_mem hx4
    obtain ⟨q, hq', hy5⟩ := bind_mem hy4
    obtain ⟨⟨hI3, hA3⟩, hcur⟩ := cega_ip_rr aag l hI2 hA2 hr1 hk hp (by rw [← hI2.curThread] at hq' ⊢; exact hq')
    exact hfq_rr aag l b1.2.curThread _ hI3 hA3 (hq p hp q hq') hcur x hx5 y (by rw [← hI2.curThread] at hy5; exact hy5)
  · exact absurd (hrr ▸ hc) hc'
  · exact absurd (hrr ▸ hc') hc
  · subst hx3 hy3; exact ⟨hI2, hA2⟩

/-- **`.guest (.vcpuFault hsr)`**: body, then the finish. -/
theorem cega_hEV_vcpuFault (K : Fl4Cst) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L) (hsr : Word)
    (hne : (ucast 32 hsr : Word32) ≠ 0x2000000) (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF (emb σ₁))).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF (emb σ₂))).1,
      r.1 = true → aag.canRead r.2.curThread ∧ (∃ x0, r.2.kheap r.2.curThread = some (.tcb x0)) ∧
        ∀ p ∈ ((fl4VcpuFaultIP r.2.curThread : SMonad DetExt Unit) r.2).1, ∀ q ∈ ((fl4VcpuFaultIP r'.2.curThread : SMonad DetExt Unit) r'.2).1,
          FhQ aag (cegaF hsr) p.2 q.2)
    (hF : ∀ x ∈ ((fl4VcpuFaultBody hsr : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4VcpuFaultBody hsr : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre limit (viewD view) aag l x.2 y.2) :
    ∀ x ∈ ((opD limit view (fl4VcpuFaultBody hsr)) (emb σ₁)).1,
      ∀ y ∈ ((opD limit view (fl4VcpuFaultBody hsr)) (emb σ₂)).1, KernOut aag l x.2 y.2 :=
  cfe_seq limit (viewD view) K aag l hd hcls (fun x hx y hy => cega_vcpuFault_rr K aag l hsr hne hI hA hC hCT hQ hx hy) hF

/-! ### The Rust-level statements -/

section Entries
variable {S A : Type} {R₁ R₂ : S → A → State Unit → Prop} {c₁ c₂ : Result (S × A)} {σ₁ σ₂ : State Unit} {P₁ P₂ : State Unit → Prop}
  (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L)

/-- **`.guest (.vgic eisr) op`** at two runs of the Rust entry. -/
theorem conf_vgic (K : Fl4Cst) (eisr : U64) (op : SMonad Unit Unit) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (h₁ : c₁ ⦃ out => StepPostA R₁ (opU view (.guest (.vgic eisr) op)) σ₁ out ⦄)
    (h₂ : c₂ ⦃ out => StepPostA R₂ (opU view (.guest (.vgic eisr) op)) σ₂ out ⦄)
    (hP₁ : ∀ (r : S × A) τ, R₁ r.1 r.2 τ → P₁ τ) (hP₂ : ∀ (r : S × A) τ, R₂ r.1 r.2 τ → P₂ τ)
    (d₁ : DetEmb (opU view (.guest (.vgic eisr) op)) (opD kLimitA view (fl4VgicEntryBody eisr.bv)) σ₁ P₁)
    (d₂ : DetEmb (opU view (.guest (.vgic eisr) op)) (opD kLimitA view (fl4VgicEntryBody eisr.bv)) σ₂ P₂)
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hN : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₁))).1, CegaNoExt r.2)
    (hN' : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₂))).1, CegaNoExt r.2)
    (hF : ∀ x ∈ ((fl4VgicEntryBody eisr.bv : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4VgicEntryBody eisr.bv : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre kLimitA (viewD view) aag l x.2 y.2) :
    Conf2K aag l R₁ R₂ (opU view (.guest (.vgic eisr) op)) (opU view (.guest (.vgic eisr) op)) (opD kLimitA view (fl4VgicEntryBody eisr.bv))
      (opD kLimitA view (fl4VgicEntryBody eisr.bv)) σ₁ σ₂ c₁ c₂ :=
  conf2K_spec aag l h₁ h₂ hP₁ hP₂ d₁ d₂ (cega_hEV_vgic K kLimitA view aag l _ hd hcls hI hA hC hCT hN hN' hF)

/-- **`.guest (.vppi irq) op`**. -/
theorem conf_vppi (K : Fl4Cst) (irq : U64) (op : SMonad Unit Unit) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (h₁ : c₁ ⦃ out => StepPostA R₁ (opU view (.guest (.vppi irq) op)) σ₁ out ⦄)
    (h₂ : c₂ ⦃ out => StepPostA R₂ (opU view (.guest (.vppi irq) op)) σ₂ out ⦄)
    (hP₁ : ∀ (r : S × A) τ, R₁ r.1 r.2 τ → P₁ τ) (hP₂ : ∀ (r : S × A) τ, R₂ r.1 r.2 τ → P₂ τ)
    (d₁ : DetEmb (opU view (.guest (.vppi irq) op)) (opD kLimitA view (fl4VppiEntryBody irq.bv)) σ₁ P₁)
    (d₂ : DetEmb (opU view (.guest (.vppi irq) op)) (opD kLimitA view (fl4VppiEntryBody irq.bv)) σ₂ P₂)
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hN : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₁))).1, CegaNoExt r.2)
    (hN' : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₂))).1, CegaNoExt r.2)
    (hF : ∀ x ∈ ((fl4VppiEntryBody irq.bv : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4VppiEntryBody irq.bv : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre kLimitA (viewD view) aag l x.2 y.2) :
    Conf2K aag l R₁ R₂ (opU view (.guest (.vppi irq) op)) (opU view (.guest (.vppi irq) op)) (opD kLimitA view (fl4VppiEntryBody irq.bv))
      (opD kLimitA view (fl4VppiEntryBody irq.bv)) σ₁ σ₂ c₁ c₂ :=
  conf2K_spec aag l h₁ h₂ hP₁ hP₂ d₁ d₂ (cega_hEV_vppi K kLimitA view aag l _ hd hcls hI hA hC hCT hN hN' hF)

/-- **`.guest (.vcpuFault hsr) op`** under the [S] guard `hsr₃₂ ≠ 0x2000000`. -/
theorem conf_vcpuFault (K : Fl4Cst) (hsr : U64) (op : SMonad Unit Unit) (hne : (ucast 32 hsr.bv : Word32) ≠ 0x2000000)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (h₁ : c₁ ⦃ out => StepPostA R₁ (opU view (.guest (.vcpuFault hsr) op)) σ₁ out ⦄)
    (h₂ : c₂ ⦃ out => StepPostA R₂ (opU view (.guest (.vcpuFault hsr) op)) σ₂ out ⦄)
    (hP₁ : ∀ (r : S × A) τ, R₁ r.1 r.2 τ → P₁ τ) (hP₂ : ∀ (r : S × A) τ, R₂ r.1 r.2 τ → P₂ τ)
    (d₁ : DetEmb (opU view (.guest (.vcpuFault hsr) op)) (opD kLimitA view (fl4VcpuFaultBody hsr.bv)) σ₁ P₁)
    (d₂ : DetEmb (opU view (.guest (.vcpuFault hsr) op)) (opD kLimitA view (fl4VcpuFaultBody hsr.bv)) σ₂ P₂)
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF (emb σ₁))).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF (emb σ₂))).1,
      r.1 = true → aag.canRead r.2.curThread ∧ (∃ x0, r.2.kheap r.2.curThread = some (.tcb x0)) ∧
        ∀ p ∈ ((fl4VcpuFaultIP r.2.curThread : SMonad DetExt Unit) r.2).1, ∀ q ∈ ((fl4VcpuFaultIP r'.2.curThread : SMonad DetExt Unit) r'.2).1,
          FhQ aag (cegaF hsr.bv) p.2 q.2)
    (hF : ∀ x ∈ ((fl4VcpuFaultBody hsr.bv : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4VcpuFaultBody hsr.bv : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre kLimitA (viewD view) aag l x.2 y.2) :
    Conf2K aag l R₁ R₂ (opU view (.guest (.vcpuFault hsr) op)) (opU view (.guest (.vcpuFault hsr) op)) (opD kLimitA view (fl4VcpuFaultBody hsr.bv))
      (opD kLimitA view (fl4VcpuFaultBody hsr.bv)) σ₁ σ₂ c₁ c₂ :=
  conf2K_spec aag l h₁ h₂ hP₁ hP₂ d₁ d₂ (cega_hEV_vcpuFault K kLimitA view aag l _ hne hd hcls hI hA hC hCT hQ hF)

end Entries

/-- **Non-vacuity of the entry-side half of `CegaNoExt` at the witness**: `witSA` (embedded) has no extension object and a TCB at its current
thread. (The post-`checkBudget` states of `hN` keep the heap's object kinds; carrying `CegaNoExt` across `fl4UpdateTimestamp` / `checkBudget`
at `DetExt` is not proved here: [S] on `hN`, as in `ConfFl4BodyA`'s `CbrPre`.) -/
theorem cega_witSA_entry {now mt sl : U64} {uw : U64 → U64} : CegaNoExt (emb (witSA now mt sl uw)) := by
  obtain ⟨x, hk, -⟩ := epw_witSA_mr0 (now := now) (mt := mt) (sl := sl) (uw := uw)
  have hN : NoExtObjects (witSA now mt sl uw) := ((NE_iff _).mpr epw_witSA_NE).1
  refine ⟨?_, x, hk⟩
  exact
    { noExtObj := hN.noExtObj
      noVcpuObj := hN.noVcpuObj
      tcbNoVcpu := hN.tcbNoVcpu
      tcbNoRun := hN.tcbNoRun
      noRunningVM := hN.noRunningVM
      noCurVcpu := hN.noCurVcpu }

end

end Fl4ProofsA64.P4
