/-
P4 (DESIGN.md §9), AArch64 confidentiality **W12-S5 Phase 5b: the Rust-level top of the plain system-call entry** (`ConfEntrySysPlainA`; twin of x86
`ConfFl4EvX2` / `ConfEntrySysX`, over `ConfFl4InvPlainA` / `ConfFl4InvArmsA` and `ConfEntryTopA`).

`kOpA (.syscall number rep call)` is `fl4SyscallFaultIP ct; handleE (fl4HandleEvent rep (.syscallEvent call)) (fl4PreemptionPathIrq)`. FL4's clock (`fl4BudgetOk`) is not l4v's
`updateTimeStamp`, so the event is not rewritten to `handleEvent`; instead `syscallEvent_rrQ`'s proof is replayed over FL4's clock (`cfb_uts_rr`, `cfbF`), and only the call body
is rewritten (`cesp_sys_eq`: `fl4HandleSyscall rep call` has the outcomes of `sysBody call` under `CespCallPre`, by `cesp_inv_eq` at each invocation register).
* `cesp_budgetOk_rr` / `cesp_budgetOk_mem`: `fl4BudgetOk` in two runs (the same Boolean; `ReadsEquiv`, `AffectsEquiv`) and its outcomes are those of `checkBudgetRestart` at `cfbF`.
* `cesp_event_rr`: `ERun` of `fl4HandleEvent rep (.syscallEvent call)`.
* `cesp_front_rr`: `front_rr` for FL4's event stage (`fl4PreemptionPathIrq = preemptionPath`, no GICv3).
* `cesp_hEV_syscall`: the `DetExt` two-run relation `KernOut` of `opD kLimitA view (body)` (`cfe_seq`).
* **`conf_syscallPlain`**: `conf2K_spec` for `.syscall number rep call`.
* `cesp_nonvac_ep`: non-vacuity on the endpoint arm (`CespCapOk`, the decoder's `ok` outcome exists, no decoded request is in `PerformSubst`).
Named premises: [J-det] `DetEmb`, [S] `CespCallPre` (`CespPre` at each register), `CbrPre` / `PostponePre` / `SysPreQ` at the post-clock states, `PpPre` on preemption, `CfFinPre`,
`Fl4Cst`, `config_ARM_GIC_V3 = false`. Out of scope [S]: every `PerformSubst` request, FL4-only labels and caps. New module.
-/
import Fl4ProofsA64.P4.ConfFl4InvArmsA
import Fl4ProofsA64.P4.ConfEntryTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.OuterEntry
open Classical

noncomputable section

variable {L : Type}

/-- [S] An invocation through the register `reg`. -/
def CespRegPre (rep calling firstPhase : Bool) (reg : Register) (σ : State DetExt) : Prop :=
  ∀ cptr s, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 → CespPre rep calling firstPhase cptr s

/-- [S] Per system call. -/
def CespCallPre (rep : Bool) (σ : State DetExt) : Syscall → Prop
  | .sysSend => CespRegPre rep false false cap_register σ
  | .sysNBSend => CespRegPre rep false false cap_register σ
  | .sysCall => CespRegPre rep true false cap_register σ
  | .sysReplyRecv => CespRegPre rep false true replyRegister σ
  | .sysNBSendRecv => CespRegPre rep false true nbsendRecvDest σ
  | .sysNBSendWait => CespRegPre rep false true replyRegister σ
  | _ => True

theorem cesp_invReg {rep calling blocking canDonate firstPhase : Bool} {reg : Register} {σ : State DetExt}
    (h : CespRegPre rep calling firstPhase reg σ) (k k' : Unit → PMonad DetExt Unit)
    (hk : ∀ s, (k () s).1 = (k' () s).1) :
    ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr >>= k : PMonad DetExt Unit) σ).1 =
      ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        handleInvocation calling blocking canDonate firstPhase cptr >>= k' : PMonad DetExt Unit) σ).1 := by
  refine cesp_bindE rfl (fun cptr s hc => ?_)
  obtain ⟨w, hw, e⟩ := cesp_liftE_mem.mp hc
  have m : (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 := by
    rw [Except.ok.inj (Prod.mk.inj e).1, (Prod.mk.inj e).2]
    exact hw
  exact cesp_bindE (cesp_inv_eq (h cptr s m)) (fun _ s' _ => hk s')

theorem cesp_inv1 {rep calling blocking canDonate firstPhase : Bool} {reg : Register} {σ : State DetExt}
    (h : CespRegPre rep calling firstPhase reg σ) :
    ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 =
      ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 := by
  refine cesp_bindE rfl (fun cptr s hc => ?_)
  obtain ⟨w, hw, e⟩ := cesp_liftE_mem.mp hc
  have m : (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 := by
    rw [Except.ok.inj (Prod.mk.inj e).1, (Prod.mk.inj e).2]
    exact hw
  exact cesp_inv_eq (h cptr s m)

/-- **FL4's call body has the outcomes of l4v's.** -/
theorem cesp_sys_eq {rep : Bool} {call : Syscall} {σ : State DetExt} (h : CespCallPre rep σ call) :
    ((fl4HandleSyscall rep call : PMonad DetExt Unit) σ).1 = ((sysBody call) σ).1 := by
  cases call with
  | sysSend => exact cesp_inv1 h
  | sysNBSend => exact cesp_inv1 h
  | sysCall => exact cesp_inv1 h
  | sysReplyRecv => exact cesp_invReg h _ _ (fun _ => rfl)
  | sysNBSendRecv => exact cesp_invReg h _ _ (fun _ => rfl)
  | sysNBSendWait => exact cesp_invReg h _ _ (fun _ => rfl)
  | sysRecv => rfl
  | sysYield => rfl
  | sysWait => rfl
  | sysNBWait => rfl
  | sysNBRecv => rfl

theorem cesp_erun_congr {aag : PASA L} {l : L} {m m' : PMonad DetExt Unit} {s t : State DetExt}
    (hs : (m s).1 = (m' s).1) (ht : (m t).1 = (m' t).1) (h : ERun aag l m' s t) : ERun aag l m s t :=
  fun x hx y hy => h x (hs ▸ hx) y (ht ▸ hy)

/-! ### FL4's budget check and event -/

theorem cesp_budgetOk_mem (K : Fl4Cst) {σ : State DetExt} {x : Bool × State DetExt} (hx : x ∈ ((fl4BudgetOk : SMonad DetExt Bool) σ).1) :
    x ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF σ)).1 := by
  unfold fl4BudgetOk at hx
  rw [fl4CheckBudgetRestart_eq_l4v K.1 K.2.1 K.2.2.1 K.2.2.2] at hx
  obtain ⟨u, hu, hx1⟩ := bind_mem hx
  have eu : u = ((), cfbF σ) := cfb_uts_eval hu
  subst eu
  exact hx1

theorem cesp_budgetOk_rr (K : Fl4Cst) (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hC : CbrPre aag l (cfbF s))
    (hCT : ∀ u ∈ ((chargeMid (cfbF s).consumedTime : SMonad DetExt Unit) (cfbF t)).1, PostponePre aag l u.2)
    {x y : Bool × State DetExt} (hx : x ∈ ((fl4BudgetOk : SMonad DetExt Bool) s).1) (hy : y ∈ ((fl4BudgetOk : SMonad DetExt Bool) t).1) :
    x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have hx' := cesp_budgetOk_mem K hx
  have hy' := cesp_budgetOk_mem K hy
  obtain ⟨hI1, hA1⟩ : ReadsEquiv aag (cfbF s) (cfbF t) ∧ AffectsEquiv aag l (cfbF s) (cfbF t) := by
    unfold fl4BudgetOk at hx hy
    rw [fl4CheckBudgetRestart_eq_l4v K.1 K.2.1 K.2.2.1 K.2.2.2] at hx hy
    obtain ⟨u, hu, -⟩ := bind_mem hx
    obtain ⟨v, hv, -⟩ := bind_mem hy
    have := cfb_uts_rr aag l hI hA hu hv
    rwa [cfb_uts_eval hu, cfb_uts_eval hv] at this
  exact checkBudgetRestart_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw
    hC.cur.hscr hC.pre hCT hC.post hx' hy'

/-- **FL4's system-call event respects the equivalence** (`syscallEvent_rrQ` over FL4's clock, with the call body through `cesp_sys_eq`). -/
theorem cesp_event_rr (K : Fl4Cst) (aag : PASA L) (l : L) {Q : HiQ} (hInv : HInv aag l Q) (rep : Bool) (call : Syscall)
    {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hC : CbrPre aag l (cfbF s))
    (hCT : ∀ u ∈ ((chargeMid (cfbF s).consumedTime : SMonad DetExt Unit) (cfbF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1,
      r.1 = true → SysPreQ aag l Q call r.2 r'.2)
    (hs : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1, r.1 = true → CespCallPre rep r.2 call)
    (ht : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1, r.1 = true → CespCallPre rep r.2 call) :
    ERun aag l (fl4HandleEvent rep (.syscallEvent call) : PMonad DetExt Unit) s t := by
  unfold fl4HandleEvent
  refine err_bind aag l (ERun.liftE fun x hx y hy => cesp_budgetOk_rr K aag l hI hA hC hCT hx hy) (fun restart s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain ⟨r1, s1', h1', e1⟩ := liftE_mem h1
  obtain ⟨r2, t1', g1', e2⟩ := liftE_mem g1
  have mx := cesp_budgetOk_mem K h1'
  have my := cesp_budgetOk_mem K g1'
  have hr1 : restart = r1 := Except.ok.inj (Prod.mk.inj e1).1
  have hs1 : s1 = s1' := (Prod.mk.inj e1).2
  have ht1 : t1 = t1' := (Prod.mk.inj e2).2
  by_cases hr : restart = true
  · subst hs1 ht1
    unfold NonDetE.whenE
    rw [if_pos hr]
    have hr1' : r1 = true := hr1 ▸ hr
    have hr2 : r2 = true := by
      have := (cesp_budgetOk_rr K aag l hI hA hC hCT h1' g1').1
      exact (show r1 = r2 from this) ▸ hr1'
    exact cesp_erun_congr (cesp_sys_eq (hs _ mx hr1')) (cesp_sys_eq (ht _ my hr2))
      (sysBody_rr aag l hInv hI1 hA1 call (hB _ mx _ my hr1'))
  · unfold NonDetE.whenE
    rw [if_neg hr]
    exact ERun.pure () hI1 hA1

/-! ### The event stage and the entry -/

theorem cesp_front_rr (v2 : config_ARM_GIC_V3 = false) (aag : PASA L) (l : L) (rep : Bool) (ev : Event) {s t : State DetExt}
    (hE : ERun aag l (fl4HandleEvent rep ev : PMonad DetExt Unit) s t)
    (hP : ∀ s1 t1, (Except.error (), s1) ∈ ((fl4HandleEvent rep ev : PMonad DetExt Unit) s).1 →
      (Except.error (), t1) ∈ ((fl4HandleEvent rep ev : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1)
    {x y : Except Unit Unit × State DetExt}
    (hx : x ∈ ((ExceptT.run (NonDetE.handleE (fl4HandleEvent rep ev) (fun _ => withoutPreemption fl4PreemptionPathIrq)) :
      SMonad DetExt (Except Unit Unit)) s).1)
    (hy : y ∈ ((ExceptT.run (NonDetE.handleE (fl4HandleEvent rep ev) (fun _ => withoutPreemption fl4PreemptionPathIrq)) :
      SMonad DetExt (Except Unit Unit)) t).1) :
    ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  simp only [fl4PreemptionPathIrq_eq_l4v v2] at hx hy
  unfold NonDetE.handleE at hx hy
  obtain ⟨⟨r, S⟩, hr, hx1⟩ := hx
  obtain ⟨⟨r', S'⟩, hr', hy1⟩ := hy
  obtain ⟨hre, hI1, hA1⟩ := hE _ hr _ hr'
  dsimp only at hre hI1 hA1 hx1 hy1
  subst hre
  cases r with
  | ok a =>
    rw [pure_mem hx1, pure_mem hy1]
    exact ⟨hI1, hA1⟩
  | error e =>
    obtain ⟨a1, s1, h1, ex⟩ := liftE_mem hx1
    obtain ⟨b1, t1, g1, ey⟩ := liftE_mem hy1
    have hP' := hP S S' hr hr'
    rw [ex, ey]
    exact preemptionPath_rr aag l hI1 hA1 hP'.cur.hp hP'.cur.hct hP'.cur.hSc hP'.cur.hxt hP'.cur.hctsc hP'.cur.hsw hP'.cur.hscr hP'.pre
      hP'.preT hP'.hM h1 g1

/-- The spec body of `.syscall number rep call`, over `DetExt`. -/
abbrev cespBody (rep : Bool) (call : Syscall) : SMonad DetExt Unit :=
  NonDet.gets (fun s : State DetExt => s.curThread) >>= fun ct => fl4SyscallFaultIP ct >>= fun _ =>
    (ExceptT.run (NonDetE.handleE (fl4HandleEvent rep (.syscallEvent call)) (fun _ => withoutPreemption fl4PreemptionPathIrq)) :
      SMonad DetExt (Except Unit Unit)) >>= fun _ => pure ()

/-- [S] The single-run facts at the states after the `FaultIP` write, for the pair. -/
structure CespEvPre (K : Fl4Cst) (aag : PASA L) (l : L) (Q : HiQ) (rep : Bool) (call : Syscall) (s t : State DetExt) : Prop where
  hC : CbrPre aag l (cfbF s)
  hCT : ∀ u ∈ ((chargeMid (cfbF s).consumedTime : SMonad DetExt Unit) (cfbF t)).1, PostponePre aag l u.2
  hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1,
    r.1 = true → SysPreQ aag l Q call r.2 r'.2
  hs : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF s)).1, r.1 = true → CespCallPre rep r.2 call
  ht : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (cfbF t)).1, r.1 = true → CespCallPre rep r.2 call
  hP : ∀ s1 t1, (Except.error (), s1) ∈ ((fl4HandleEvent rep (.syscallEvent call) : PMonad DetExt Unit) s).1 →
    (Except.error (), t1) ∈ ((fl4HandleEvent rep (.syscallEvent call) : PMonad DetExt Unit) t).1 → PpPre aag l s1 t1

/-- **The body of the plain system-call entry respects the equivalence.** -/
theorem cesp_body_rr (K : Fl4Cst) (v2 : config_ARM_GIC_V3 = false) (aag : PASA L) (l : L) {Q : HiQ} (hInv : HInv aag l Q) (rep : Bool)
    (call : Syscall) {σ₁ σ₂ : State Unit} (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂))
    (hr : aag.canRead σ₁.curThread) {x0 : Tcb} (hk : σ₁.kheap σ₁.curThread = some (.tcb x0))
    (hC : ∀ x ∈ ((fl4SyscallFaultIP σ₁.curThread : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4SyscallFaultIP σ₂.curThread : SMonad DetExt Unit) (emb σ₂)).1, CespEvPre K aag l Q rep call x.2 y.2) :
    ∀ x ∈ ((cespBody rep call : SMonad DetExt Unit) (emb σ₁)).1, ∀ y ∈ ((cespBody rep call : SMonad DetExt Unit) (emb σ₂)).1,
      ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have hr' : aag.canRead (emb σ₁).curThread := hr
  have hk' : (emb σ₁).kheap (emb σ₁).curThread = some (.tcb x0) := hk
  intro x hx y hy
  obtain ⟨g, hg, hx0⟩ := bind_mem hx
  obtain ⟨g', hg', hy0⟩ := bind_mem hy
  have e : g = ((emb σ₁).curThread, emb σ₁) := hg
  have e' : g' = ((emb σ₂).curThread, emb σ₂) := hg'
  subst e e'
  obtain ⟨p, hp, hx1⟩ := bind_mem hx0
  obtain ⟨q, hq, hy1⟩ := bind_mem hy0
  obtain ⟨hI1, hA1⟩ := cfb_ip_rr aag l hI hA hr' hk' hp hq
  have P := hC p hp q hq
  obtain ⟨z, hz, hx2⟩ := bind_mem hx1
  obtain ⟨z', hz', hy2⟩ := bind_mem hy1
  have hE := cesp_event_rr K aag l hInv rep call hI1 hA1 P.hC P.hCT P.hB P.hs P.ht
  have hx3 := pure_mem hx2
  have hy3 := pure_mem hy2
  rw [hx3, hy3]
  exact cesp_front_rr v2 aag l rep _ hE P.hP hz hz'

/-- **The `DetExt` exit relation of the plain system-call entry**: `cesp_body_rr`, then the finish. -/
theorem cesp_hEV_syscall (K : Fl4Cst) (v2 : config_ARM_GIC_V3 = false) (limit : Nat) (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L)
    {Q : HiQ} (hInv : HInv aag l Q) (rep : Bool) (call : Syscall) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d) {σ₁ σ₂ : State Unit}
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hr : aag.canRead σ₁.curThread)
    {x0 : Tcb} (hk : σ₁.kheap σ₁.curThread = some (.tcb x0))
    (hC : ∀ x ∈ ((fl4SyscallFaultIP σ₁.curThread : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4SyscallFaultIP σ₂.curThread : SMonad DetExt Unit) (emb σ₂)).1, CespEvPre K aag l Q rep call x.2 y.2)
    (hF : ∀ x ∈ ((cespBody rep call : SMonad DetExt Unit) (emb σ₁)).1, ∀ y ∈ ((cespBody rep call : SMonad DetExt Unit) (emb σ₂)).1,
      CfFinPre limit (viewD view) aag l x.2 y.2) :
    ∀ x ∈ ((opD limit view (cespBody rep call)) (emb σ₁)).1, ∀ y ∈ ((opD limit view (cespBody rep call)) (emb σ₂)).1, KernOut aag l x.2 y.2 :=
  cfe_seq limit (viewD view) K aag l hd hcls (fun x hx y hy => cesp_body_rr K v2 aag l hInv rep call hI hA hr hk hC x hx y hy) hF

/-- **`.syscall number rep call`** (plain arms) at two runs of the Rust entry. -/
theorem conf_syscallPlain {S A : Type} {R₁ R₂ : S → A → State Unit → Prop} {c₁ c₂ : Result (S × A)} {σ₁ σ₂ : State Unit}
    {P₁ P₂ : State Unit → Prop} (view : State Unit → Fl4TimerView) (aag : PASA L) (l : L) (K : Fl4Cst) (v2 : config_ARM_GIC_V3 = false)
    {Q : HiQ} (hInv : HInv aag l Q) (number : I64) (rep : Bool) (call : Syscall) (hd : aag.DomainsDistinct)
    (hcls : ∀ d, aag.canReadDomain d ∨ DomSil aag l d)
    (h₁ : c₁ ⦃ out => StepPostA R₁ (opU view (.syscall number rep call)) σ₁ out ⦄)
    (h₂ : c₂ ⦃ out => StepPostA R₂ (opU view (.syscall number rep call)) σ₂ out ⦄)
    (hP₁ : ∀ (r : S × A) τ, R₁ r.1 r.2 τ → P₁ τ) (hP₂ : ∀ (r : S × A) τ, R₂ r.1 r.2 τ → P₂ τ)
    (d₁ : DetEmb (opU view (.syscall number rep call)) (opD kLimitA view (cespBody rep call)) σ₁ P₁)
    (d₂ : DetEmb (opU view (.syscall number rep call)) (opD kLimitA view (cespBody rep call)) σ₂ P₂)
    (hI : ReadsEquiv aag (emb σ₁) (emb σ₂)) (hA : AffectsEquiv aag l (emb σ₁) (emb σ₂)) (hr : aag.canRead σ₁.curThread)
    {x0 : Tcb} (hk : σ₁.kheap σ₁.curThread = some (.tcb x0))
    (hC : ∀ x ∈ ((fl4SyscallFaultIP σ₁.curThread : SMonad DetExt Unit) (emb σ₁)).1,
      ∀ y ∈ ((fl4SyscallFaultIP σ₂.curThread : SMonad DetExt Unit) (emb σ₂)).1, CespEvPre K aag l Q rep call x.2 y.2)
    (hF : ∀ x ∈ ((cespBody rep call : SMonad DetExt Unit) (emb σ₁)).1, ∀ y ∈ ((cespBody rep call : SMonad DetExt Unit) (emb σ₂)).1,
      CfFinPre kLimitA (viewD view) aag l x.2 y.2) :
    Conf2K aag l R₁ R₂ (opU view (.syscall number rep call)) (opU view (.syscall number rep call)) (opD kLimitA view (cespBody rep call))
      (opD kLimitA view (cespBody rep call)) σ₁ σ₂ c₁ c₂ :=
  conf2K_spec aag l h₁ h₂ hP₁ hP₂ d₁ d₂ (cesp_hEV_syscall K v2 kLimitA view aag l hInv rep call hd hcls hI hA hr hk hC hF)

/-- **Non-vacuity of `CespPre` on the endpoint arm**: for a send-capable endpoint cap, `CespCapOk` holds, l4v's decoder returns the `invokeEndpoint` request (so the `ok` path of
the pair exists) and every request it returns is outside `PerformSubst`. -/
theorem cesp_nonvac_ep (fp : Bool) (label : Data) (args : List Data) (cptr : CapRef) (slot : CslotPtr) (p : ObjRef) (b : Badge)
    (rights : CapRights) (excaps : List (Cap × CslotPtr)) (buffer : Option ObjRef) (σ : State DetExt) (hs : AllowSend ∈ rights) :
    CespCapOk σ label excaps (.endpointCap p b rights) ∧
    (Except.ok (Invocation.invokeEndpoint p b (decide (Rights.allowGrant ∈ rights)) (decide (Rights.allowGrantReply ∈ rights))), σ) ∈
      ((decodeInvocation fp label args cptr slot (.endpointCap p b rights) excaps buffer : SEMonad DetExt Invocation) σ).1 ∧
    ∀ i s3, (Except.ok i, s3) ∈ ((decodeInvocation fp label args cptr slot (.endpointCap p b rights) excaps buffer : SEMonad DetExt Invocation) σ).1 →
      ¬ PerformSubst i := by
  unfold decodeInvocation
  simp only [if_pos hs]
  refine ⟨trivial, rfl, fun i s3 h => ?_⟩
  have e : (Except.ok i, s3) = (Except.ok (Invocation.invokeEndpoint p b (decide (Rights.allowGrant ∈ rights))
    (decide (Rights.allowGrantReply ∈ rights))), σ) := h
  obtain ⟨hi, -⟩ := Prod.mk.inj e
  rw [Except.ok.inj hi]
  exact fun hp => hp

end

end Fl4ProofsA64.P4
