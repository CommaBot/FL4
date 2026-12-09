/-
P4 (DESIGN.md §9), AArch64 confidentiality **W11-S5, stage S4: the Rust-level top for the kernel-step entries** (`ConfEntryTopA`; twin of
x86 `ConfEntryTopX` / `ConfEntrySysX`, over `ConfEntryBridgeA`).

Every slow-path entry's spec outcome is `kOpA e >>= fl4Finish kLimitA view` (`P3/Stage3KEntryTopA`). Here the four entries that run no invocation are wired:
`.userException`, `.vmFault` (`fl4BudgetFault`), `.unknownSyscall` (`fl4SyscallFaultIP; fl4BudgetFault`), `.interrupt` (`fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false)`).
* `CfFinPre`: the single-run facts `fl4Finish_rr` asks of the states after the body (a structure, nothing quantified over states).
* `cfe_finish_rr`, `cfe_seq`: `fl4Finish_rr` from `CfFinPre`; a body that respects the equivalence, then the finish, gives `KernOut`.
* `cfe_hEV_*`: the `DetExt` two-run relation `KernOut` of `opD e = body e >>= fl4Finish` from `emb σ₁`, `emb σ₂` (one theorem per entry).
* `conf2K_spec`: `conf2_spec` with `KernOut` in place of `ReadsEquiv ∧ AffectsEquiv` (the finish only gives `KernOut`): two Rust runs, `DetEmb` at both
  [J-det], the `DetExt` lifts of the two outcomes are `KernOut`-related.
* `conf_userException` .. `conf_interrupt`: the four entries, `opU = kOpA e >>= fl4Finish kLimitA view`, `opD` over the view `view ∘ trunc`.
Named premises: [J-det] `DetEmb` (pointwise, per entry, no `∀ σ` hook); [S] `CfFinPre`, `Fl4Cst`, `CbrPre` / `PostponePre` / `FhQ` / `MhiPre0` at the post-clock states, as in
`ConfFl4BodyA`; `DomainsDistinct`; `config_ARM_GIC_V3 = false` (interrupt). Not covered: syscall entries, guest entries (no frozen X theorem). New module.
-/
import Fl4ProofsA64.P4.ConfFl4BodyA
import Fl4ProofsA64.P4.ConfEntryBridgeA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry
open Classical

noncomputable section

variable {L : Type}

/-- [S] The single-run facts `fl4Finish_rr` asks of the two states after the body. -/
structure CfFinPre (limit : Nat) (timer : State DetExt → Fl4TimerView) (aag : PASA L) (l : L) (s t : State DetExt) : Prop where
  nbs : cfl4_NoBound s
  nbt : cfl4_NoBound t
  aw : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, AwInv aag l x.2
  awT : ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1, AwInv aag l y.2
  sev : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1, sev_Pre aag l x.2 y.2
  sc : ∀ x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1, ∀ y ∈ ((fl4Awaken : SMonad DetExt Unit) t).1,
      ∀ u ∈ ((awaken : SMonad DetExt Unit) x.2).1, ∀ v ∈ ((awaken : SMonad DetExt Unit) y.2).1,
      ∀ u' ∈ ((checkDomainTime : SMonad DetExt Unit) u.2).1, ∀ v' ∈ ((checkDomainTime : SMonad DetExt Unit) v.2).1,
      ∀ z ∈ ((fl4SelectThread limit : SMonad DetExt Unit) u'.2).1, ∀ z' ∈ ((fl4SelectThread limit : SMonad DetExt Unit) v'.2).1,
      ScPre aag l z.2 z'.2 ∧ (∃ sc n, z.2.kheap z.2.curSc = some (.schedContext sc n)) ∧
        (∃ sc n, z'.2.kheap z'.2.curSc = some (.schedContext sc n))
  act : ∀ x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) s).1, ActOne aag x.2
  actT : ∀ y ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) t).1, ActOne aag y.2
  n0 : ∀ x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) s).1, ∀ tcb, x.2.kheap x.2.curThread = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM
  n0T : ∀ y ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) t).1, ∀ tcb, y.2.kheap y.2.curThread = some (.tcb tcb) → tcb.tcbState ≠ .ext .runningVM

/-- **`fl4Finish` in two runs from `CfFinPre`**. -/
theorem cfe_finish_rr (limit : Nat) (timer : State DetExt → Fl4TimerView) (K : Fl4Cst) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (P : CfFinPre limit timer aag l s t) {a b : Unit × State DetExt} (ha : a ∈ ((fl4Finish limit timer : SMonad DetExt Unit) s).1)
    (hb : b ∈ ((fl4Finish limit timer : SMonad DetExt Unit) t).1) : KernOut aag l a.2 b.2 :=
  fl4Finish_rr limit timer K.1 K.2.1 aag l hI hA P.nbs P.nbt hd hcls P.aw P.awT P.sev P.sc P.act P.actT P.n0 P.n0T ha hb

/-- A body that respects the equivalence, then `fl4Finish`: the exit relation. -/
theorem cfe_seq (limit : Nat) (timer : State DetExt → Fl4TimerView) (K : Fl4Cst) (aag : PASA L) (l : L) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {B B' : SMonad DetExt Unit} {s t : State DetExt}
    (hB : ∀ x ∈ (B s).1, ∀ y ∈ (B' t).1, ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2)
    (hF : ∀ x ∈ (B s).1, ∀ y ∈ (B' t).1, CfFinPre limit timer aag l x.2 y.2) :
    ∀ a ∈ ((B >>= fun _ => fl4Finish limit timer : SMonad DetExt Unit) s).1,
      ∀ b ∈ ((B' >>= fun _ => fl4Finish limit timer : SMonad DetExt Unit) t).1, KernOut aag l a.2 b.2 := by
  intro a ha b hb
  obtain ⟨x, hx, ha1⟩ := bind_mem ha
  obtain ⟨y, hy, hb1⟩ := bind_mem hb
  obtain ⟨hI, hA⟩ := hB x hx y hy
  exact cfe_finish_rr limit timer K aag l hd hcls hI hA (hF x hx y hy) ha1 hb1

/-- The view of `State DetExt` induced by a view of `State Unit`. -/
abbrev viewD (view : State Unit → Fl4TimerView) : State DetExt → Fl4TimerView := fun s => view (trunc s)

/-- **`conf2_spec` with the exit relation `KernOut`**: two Rust runs, `DetEmb` at both [J-det]; the `DetExt` lifts of the two spec outcomes are `KernOut`-related. -/
theorem conf2K_spec {S A : Type} {R₁ R₂ : S → A → State Unit → Prop} {opU₁ opU₂ : NonDet (State Unit) Unit}
    {opD₁ opD₂ : NonDet (State DetExt) Unit} {σ₁ σ₂ : State Unit} {c₁ c₂ : Result (S × A)} {P₁ P₂ : State Unit → Prop} (aag : PASA L) (l : L)
    (h₁ : c₁ ⦃ out => StepPostA R₁ opU₁ σ₁ out ⦄) (h₂ : c₂ ⦃ out => StepPostA R₂ opU₂ σ₂ out ⦄)
    (hP₁ : ∀ (r : S × A) τ, R₁ r.1 r.2 τ → P₁ τ) (hP₂ : ∀ (r : S × A) τ, R₂ r.1 r.2 τ → P₂ τ)
    (d₁ : DetEmb opU₁ opD₁ σ₁ P₁) (d₂ : DetEmb opU₂ opD₂ σ₂ P₂)
    (hEV : ∀ x ∈ (opD₁ (emb σ₁)).1, ∀ y ∈ (opD₂ (emb σ₂)).1, KernOut aag l x.2 y.2) :
    WP.spec c₁ fun o₁ : S × A => WP.spec c₂ fun o₂ : S × A => ∃ τ₁ τ₂ δ₁ δ₂, ((), τ₁) ∈ (opU₁ σ₁).1 ∧ ((), τ₂) ∈ (opU₂ σ₂).1 ∧
      R₁ o₁.1 o₁.2 τ₁ ∧ R₂ o₂.1 o₂.2 τ₂ ∧ ((), δ₁) ∈ (opD₁ (emb σ₁)).1 ∧ ((), δ₂) ∈ (opD₂ (emb σ₂)).1 ∧ trunc δ₁ = τ₁ ∧ trunc δ₂ = τ₂ ∧
      KernOut aag l δ₁ δ₂ :=
  WP.spec_mono h₁ fun o₁ k₁ => WP.spec_mono h₂ fun o₂ k₂ => by
    obtain ⟨τ₁, m₁, r₁⟩ := k₁
    obtain ⟨τ₂, m₂, r₂⟩ := k₂
    obtain ⟨δ₁, e₁, t₁⟩ := d₁ τ₁ m₁ (hP₁ o₁ τ₁ r₁)
    obtain ⟨δ₂, e₂, t₂⟩ := d₂ τ₂ m₂ (hP₂ o₂ τ₂ r₂)
    exact ⟨τ₁, τ₂, δ₁, δ₂, m₁, m₂, r₁, r₂, e₁, e₂, t₁, t₂, hEV _ e₁ _ e₂⟩

/-! ### The four entries -/

/-- The `DetExt` form of `kOpA e >>= fl4Finish` for a Z-uniform body. -/
abbrev opD (limit : Nat) (view : State Unit → Fl4TimerView) (B : SMonad DetExt Unit) : SMonad DetExt Unit :=
  B >>= fun _ => fl4Finish limit (viewD view)

/-- **`.userException` / `.vmFault`**: `fl4BudgetFault f`, then the finish. -/
theorem cfe_hEV_budgetFault (K : Fl4Cst) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L) (f : Fault)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hQ : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF (emb σ₁))).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF (emb σ₂))).1,
      r.1 = true → FhQ aag f r.2 r'.2)
    (hF : ∀ x ∈ ((fl4BudgetFault f : SMonad DetExt Unit) (emb σ₁)).1, ∀ y ∈ ((fl4BudgetFault f : SMonad DetExt Unit) (emb σ₂)).1,
      CfFinPre limit (viewD view) aag l x.2 y.2) :
    ∀ x ∈ ((opD limit view (fl4BudgetFault f)) (emb σ₁)).1, ∀ y ∈ ((opD limit view (fl4BudgetFault f)) (emb σ₂)).1, KernOut aag l x.2 y.2 :=
  cfe_seq limit (viewD view) K aag l hd hcls (fun x hx y hy => cfb_budgetFault_rr K aag l f hI hA hC hCT hQ hx hy) hF

/-- **`.unknownSyscall`**: the `FaultIP` write, `fl4BudgetFault`, then the finish. -/
theorem cfe_hEV_unknown (K : Fl4Cst) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L) (f : Fault)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hr : aag.canRead σ₁.curThread)
    {x0 : Tcb} (hk : σ₁.kheap σ₁.curThread = some (.tcb x0))
    (hC : ∀ x ∈ ((fl4SyscallFaultIP σ₁.curThread : SMonad DetExt Unit) (emb σ₁)).1, ∀ y ∈ ((fl4SyscallFaultIP σ₂.curThread : SMonad DetExt Unit) (emb σ₂)).1,
      CbrPre aag l (cfbF x.2) ∧ (∀ u ∈ ((chargeMid (cfbF x.2).consumedTime : SMonad DetExt Unit) (cfbF y.2)).1, PostponePre aag l u.2) ∧
        (∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF x.2)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF y.2)).1,
          r.1 = true → FhQ aag f r.2 r'.2) ∧
        ∀ a ∈ ((fl4BudgetFault f : SMonad DetExt Unit) x.2).1, ∀ b ∈ ((fl4BudgetFault f : SMonad DetExt Unit) y.2).1,
          CfFinPre limit (viewD view) aag l a.2 b.2) :
    ∀ x ∈ ((opD limit view (fl4SyscallFaultIP σ₁.curThread >>= fun _ => fl4BudgetFault f)) (emb σ₁)).1,
      ∀ y ∈ ((opD limit view (fl4SyscallFaultIP σ₂.curThread >>= fun _ => fl4BudgetFault f)) (emb σ₂)).1, KernOut aag l x.2 y.2 := by
  have e1 : σ₁.curThread = (emb σ₁).curThread := rfl
  have hr' : aag.canRead (emb σ₁).curThread := hr
  have hk' : (emb σ₁).kheap (emb σ₁).curThread = some (.tcb x0) := hk
  refine cfe_seq limit (viewD view) K aag l hd hcls (B := fl4SyscallFaultIP σ₁.curThread >>= fun _ => fl4BudgetFault f) (B' := fl4SyscallFaultIP σ₂.curThread >>= fun _ => fl4BudgetFault f) ?_ ?_
  · intro x hx y hy
    obtain ⟨p, hp, hx1⟩ := bind_mem hx
    obtain ⟨q, hq, hy1⟩ := bind_mem hy
    obtain ⟨hI1, hA1⟩ := cfb_ip_rr aag l hI hA hr' hk' hp hq
    obtain ⟨c1, c2, c3, -⟩ := hC p hp q hq
    exact cfb_budgetFault_rr K aag l f hI1 hA1 c1 c2 c3 hx1 hy1
  · intro x hx y hy
    obtain ⟨p, hp, hx1⟩ := bind_mem hx
    obtain ⟨q, hq, hy1⟩ := bind_mem hy
    obtain ⟨-, -, -, c4⟩ := hC p hp q hq
    exact c4 x hx1 y hy1

/-- **`.interrupt`** with `service = fl4MaybeHandleInterrupt false`: `fl4AcceptedIrqBody`, then the finish. -/
theorem cfe_hEV_irq (K : Fl4Cst) (v2 : config_ARM_GIC_V3 = false) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hC : CbrPre aag l (cfbF (emb σ₁)))
    (hCT : ∀ u ∈ ((chargeMid (cfbF (emb σ₁)).consumedTime : SMonad DetExt Unit) (cfbF (emb σ₂))).1, PostponePre aag l u.2)
    (hM : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₁))).1, ∀ r' ∈ ((checkBudget : SMonad DetExt Bool) (cfbF (emb σ₂))).1, MhiPre0 aag r.2 r'.2)
    (hF : ∀ x ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false) : SMonad DetExt Unit) (emb σ₂)).1, CfFinPre limit (viewD view) aag l x.2 y.2) :
    ∀ x ∈ ((opD limit view (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false))) (emb σ₁)).1,
      ∀ y ∈ ((opD limit view (fl4AcceptedIrqBody (fl4MaybeHandleInterrupt false))) (emb σ₂)).1, KernOut aag l x.2 y.2 :=
  cfe_seq limit (viewD view) K aag l hd hcls (fun x hx y hy => cfb_irq_rr K v2 aag l hI hA hC hCT hM hx hy) hF

end

end Fl4ProofsA64.P4
