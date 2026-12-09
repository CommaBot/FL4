/-
P4 (DESIGN.md §9), x86_64 confidentiality **W10 S3b: the Rust-level top, kernel-step entries** (`ConfEntryTopX`; twin of
`P4/AcBridge`'s per-entry integrity composition).

`ConfEntryBaseX` (S1) gives the lift `liftX`, the pointwise embedding `DetEmb`, the pair `fl4Conf_pair`, `fl4Conf_all` and
`out_plain_ev`. This module wires the **entries that run `fl4CallKernel`** through them, against the frozen X-C4 theorem
`xc4w_callKernel_rr2`:

* `ConfKernPre aag l rep ev tr s t` [S]: exactly `xc4w_callKernel_rr2`'s premises for one firing sequence `tr` (a structure,
  so nothing is quantified over states: every field is about the runs of `xflEv` from the two entry states, guarded by
  `XflFires`); `ConfKernPre.flConf` is the frozen theorem; `CommonTrig` [S] is `fl4Conf_all`'s `hSame`.
* `conf_kernel_all`: every pair of `fl4CallKernel` runs from two `DetExt` states is `KernOutX`-related.
* `fl4IpEntry rep ev` (the `FaultIP` write, then `fl4CallKernel rep ev`; `fl4KernelEntrySyscall rep c` is the instance
  `ev = .syscallEvent c`), `xflev_ipEntry_split`, `conf_ipEntry_all`: the same for the entries that write `FaultIP` first
  (frozen `xflev_ip_rr` on the written states).
* `out_plain_ip`: `FaultIpOutVF` (P3's `VF` outcome after the write) is a plain `fl4IpEntry` outcome on `NR` states under
  `virtKind = .none`; a system-call event also asks the route scope [S] `ScopeE8` (P3/VirtScope8).
* **`conf_out_ev`** (user exception, VM fault, interrupt) and **`conf_out_ip`** (trap, unknown syscall, VMEnter, system call):
  from the `VF` spec outcome `σ'` of each of two Rust runs (`S3Ev.Out`, what `VEAnyX.outerS3` gives), `DetEmb` [J-det] of
  the Rust-chosen outcome for both runs, `CommonTrig` and `ConfKernPre`, the `DetExt` lifts of the two outcomes are
  `KernOutX`-related (`fl4Conf_pair`).

Named premises: [J-det] `DetEmb` (pointwise, on the Rust-chosen outcome only); [S] `ConfKernPre`, `CommonTrig`,
`virtKind = .none`, `NR σ` at both entries, `ScopeE8` for system calls; [P] `X86HwP` (as the frozen theorems). No [W], no
free `∀ σ` hook. New file only: `ConfEntryBaseX`, P3 and the frozen `Conf*X*` are not edited.
-/
import Fl4Proofs.P4.ConfEntryBaseX
import Fl4Proofs.P4.ConfFl4EntryX
import Fl4Proofs.P3.VirtScope8

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P4

open Classical Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ## `fl4CallKernel` from two entry states -/

/-- **[S] The premises of `xc4w_callKernel_rr2` for one firing sequence** (module docstring). -/
structure ConfKernPre [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) (tr : List (Option (ObjRef × Badge)))
    (s t : State DetExt) : Prop where
  hE : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2
  hOk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, XflOk aag l tr x.2 y.2
  hAw : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → AwInvX aag l u
  hAwT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → AwInvX aag l v
  hd : aag.DomainsDistinct
  hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d
  hSev : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
    sev_PreX aag l u v
  hSc : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
    ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
    ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
    ∀ z ∈ (armK (fun _ => pure ()) a'.2.curThread (schedulable a'.2.curThread a'.2) a'.2.schedulerAction a'.2).1,
    ∀ z' ∈ (armK (fun _ => pure ()) b'.2.curThread (schedulable b'.2.curThread b'.2) b'.2.schedulerAction b'.2).1,
    ScPreX aag l z.2 z'.2
  hAct : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → ∀ z ∈ ((schedule : SMonad DetExt Unit) u).1, ActOneX aag z.2
  hActT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → ∀ z ∈ ((schedule : SMonad DetExt Unit) v).1, ActOneX aag z.2

/-- The frozen `xc4w_callKernel_rr2`, from the record. -/
theorem ConfKernPre.flConf [X86HwP] {aag : PASX L} {l : L} {rep : Bool} {ev : Event} {tr : List (Option (ObjRef × Badge))}
    {s t : State DetExt} (P : ConfKernPre aag l rep ev tr s t) : FlConfTr aag l rep ev tr s t :=
  xc4w_callKernel_rr2 aag l rep ev tr P.hE P.hOk P.hAw P.hAwT P.hd P.hcls P.hSev P.hSc P.hAct P.hActT

/-- **[S] `hSame`**: both runs' event stages fire the same timer sequence. -/
def CommonTrig (rep : Bool) (ev : Event) (s t : State DetExt) : Prop :=
  ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ tr₁ u, XflFires tr₁ x.2 u → ∀ tr₂ v, XflFires tr₂ y.2 v → tr₁ = tr₂

/-- **Every pair of `fl4CallKernel` runs** from two `DetExt` states is `KernOutX`-related. -/
theorem conf_kernel_all [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) {s t : State DetExt}
    (hSame : CommonTrig rep ev s t) (P : ∀ tr, ConfKernPre aag l rep ev tr s t) :
    ∀ a ∈ ((fl4CallKernel rep ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((fl4CallKernel rep ev : SMonad DetExt Unit) t).1,
      KernOutX aag l a.2 b.2 :=
  fl4Conf_all aag l rep ev hSame fun tr => (P tr).flConf

/-! ## The entries that write `FaultIP` first -/

/-- The `FaultIP` write on the current thread, then `fl4CallKernel` (`fl4KernelEntrySyscall` at `ev = .syscallEvent c`). -/
def fl4IpEntry {Z : Type} [StateExt Z] (rep : Bool) (ev : Event) : SMonad Z Unit := do
  let ct ← NonDet.gets fun s : State Z => s.curThread
  fl4SyscallFaultIP ct
  fl4CallKernel rep ev

theorem fl4KernelEntrySyscall_eq_ip {Z : Type} [StateExt Z] (rep : Bool) (c : Syscall) :
    (fl4KernelEntrySyscall rep c : SMonad Z Unit) = fl4IpEntry rep (.syscallEvent c) := rfl

theorem xflev_ipEntry_split (rep : Bool) (ev : Event) {σ : State DetExt} {x : Tcb}
    (hk : σ.kheap σ.curThread = some (.tcb x)) :
    ((fl4IpEntry rep ev : SMonad DetExt Unit) σ).1 = ((fl4CallKernel rep ev : SMonad DetExt Unit) (xflevIP σ x)).1 := by
  have e : (fl4IpEntry rep ev : SMonad DetExt Unit) σ = (fl4CallKernel rep ev : SMonad DetExt Unit) (xflevIP σ x) := by
    unfold fl4IpEntry
    rw [nd_gets_bind, nd_bind_one (xflev_ip_out hk)]
    rfl
  rw [e]

/-- **Every pair of `fl4IpEntry` runs** is `KernOutX`-related: the write respects the equivalence for a readable current
thread (`xflev_ip_rr`), then `conf_kernel_all` on the written states. -/
theorem conf_ipEntry_all [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) {s t : State DetExt}
    (hc : aag.canRead s.curThread) (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {tc : Tcb}
    (ks : s.kheap s.curThread = some (.tcb tc)) (hSame : CommonTrig rep ev (xflevIP s tc) (xflevIP t tc))
    (P : ∀ tr, ConfKernPre aag l rep ev tr (xflevIP s tc) (xflevIP t tc)) :
    ∀ a ∈ ((fl4IpEntry rep ev : SMonad DetExt Unit) s).1, ∀ b ∈ ((fl4IpEntry rep ev : SMonad DetExt Unit) t).1,
      KernOutX aag l a.2 b.2 := by
  intro a ha b hb
  obtain ⟨kt, -, -⟩ := xflev_ip_rr aag l hI hA hc ks
  rw [xflev_ipEntry_split rep ev ks] at ha
  rw [xflev_ipEntry_split rep ev kt] at hb
  exact conf_kernel_all aag l rep ev hSame P a ha b hb

/-! ## From the `VF` outcomes of the Rust runs -/

/-- `FaultIpOutVF` is a plain `fl4IpEntry` outcome on `NR` states (module docstring). -/
theorem out_plain_ip (hvk : Fl4Spec.virtKind = .none) (ev : Event) (on rc : ObjRef → Bool) {σ σ' : State Unit}
    (hs : Fl4Proofs.P3.VirtR7e.NR σ) (hsc : ∀ c, ev = .syscallEvent c → Fl4Proofs.P3.VirtScope8.ScopeE8 c σ)
    (h : Fl4Proofs.P3.FaultIpOutVF on rc ev σ σ') : ((), σ') ∈ ((fl4IpEntry true ev : SMonad Unit Unit) σ).1 := by
  obtain ⟨x, hx, hh⟩ := h
  have nx := Fl4Proofs.P3.VirtExtTop.nr_fl4SyscallFaultIP _ σ hs x hx
  rw [Fl4Proofs.P3.VirtF13.fl4CallKernelVF_eqNR8 hvk on rc true ev nx fun c e t ht => hsc c e x hx t ht] at hh
  unfold fl4IpEntry
  rw [nd_gets_bind]
  exact ⟨x, hx, hh⟩

/-- **Conf for the event entries** (user exception, VM fault, interrupt), from the `VF` outcomes of two runs. -/
theorem conf_out_ev [X86HwP] (hvk : Fl4Spec.virtKind = .none) (aag : PASX L) (l : L) (ev : Event)
    (hne : ∀ c, ev ≠ .syscallEvent c) (on₁ rc₁ on₂ rc₂ : ObjRef → Bool) {σ₁ σ₂ σ₁' σ₂' : State Unit} {x₁ x₂ : DetExt}
    (hs₁ : Fl4Proofs.P3.VirtR7e.NR σ₁) (hs₂ : Fl4Proofs.P3.VirtR7e.NR σ₂)
    (o₁ : ((), σ₁') ∈ (fl4CallKernelVF (Z := Unit) on₁ rc₁ true ev σ₁).1)
    (o₂ : ((), σ₂') ∈ (fl4CallKernelVF (Z := Unit) on₂ rc₂ true ev σ₂).1)
    (e₁ : DetEmb (fl4CallKernel true ev : SMonad Unit Unit) (fl4CallKernel true ev : SMonad DetExt Unit) σ₁ x₁ ((), σ₁'))
    (e₂ : DetEmb (fl4CallKernel true ev : SMonad Unit Unit) (fl4CallKernel true ev : SMonad DetExt Unit) σ₂ x₂ ((), σ₂'))
    (hSame : CommonTrig true ev (liftX σ₁ x₁) (liftX σ₂ x₂))
    (P : ∀ tr, ConfKernPre aag l true ev tr (liftX σ₁ x₁) (liftX σ₂ x₂)) :
    ∃ y₁ y₂ : DetExt, truncX (liftX σ₁' y₁) = σ₁' ∧ truncX (liftX σ₂' y₂) = σ₂' ∧
      KernOutX aag l (liftX σ₁' y₁) (liftX σ₂' y₂) :=
  fl4Conf_pair (KernOutX aag l) ((out_plain_ev hvk ev hne on₁ rc₁ hs₁).1 o₁) ((out_plain_ev hvk ev hne on₂ rc₂ hs₂).1 o₂)
    e₁ e₂ (conf_kernel_all aag l true ev hSame P)

/-- **Conf for the entries that write `FaultIP` first** (trap, unknown syscall, VMEnter, system call), from the `VF` outcomes
of two runs (module docstring). -/
theorem conf_out_ip [X86HwP] (hvk : Fl4Spec.virtKind = .none) (aag : PASX L) (l : L) (ev : Event)
    (on₁ rc₁ on₂ rc₂ : ObjRef → Bool) {σ₁ σ₂ σ₁' σ₂' : State Unit} {x₁ x₂ : DetExt} {tc : Tcb}
    (hs₁ : Fl4Proofs.P3.VirtR7e.NR σ₁) (hs₂ : Fl4Proofs.P3.VirtR7e.NR σ₂)
    (hsc₁ : ∀ c, ev = .syscallEvent c → Fl4Proofs.P3.VirtScope8.ScopeE8 c σ₁)
    (hsc₂ : ∀ c, ev = .syscallEvent c → Fl4Proofs.P3.VirtScope8.ScopeE8 c σ₂)
    (o₁ : Fl4Proofs.P3.FaultIpOutVF on₁ rc₁ ev σ₁ σ₁') (o₂ : Fl4Proofs.P3.FaultIpOutVF on₂ rc₂ ev σ₂ σ₂')
    (e₁ : DetEmb (fl4IpEntry true ev : SMonad Unit Unit) (fl4IpEntry true ev : SMonad DetExt Unit) σ₁ x₁ ((), σ₁'))
    (e₂ : DetEmb (fl4IpEntry true ev : SMonad Unit Unit) (fl4IpEntry true ev : SMonad DetExt Unit) σ₂ x₂ ((), σ₂'))
    (hc : aag.canRead (liftX σ₁ x₁).curThread) (hI : ReadsEquivX aag (liftX σ₁ x₁) (liftX σ₂ x₂))
    (hA : AffectsEquivX aag l (liftX σ₁ x₁) (liftX σ₂ x₂))
    (ks : (liftX σ₁ x₁).kheap (liftX σ₁ x₁).curThread = some (.tcb tc))
    (hSame : CommonTrig true ev (xflevIP (liftX σ₁ x₁) tc) (xflevIP (liftX σ₂ x₂) tc))
    (P : ∀ tr, ConfKernPre aag l true ev tr (xflevIP (liftX σ₁ x₁) tc) (xflevIP (liftX σ₂ x₂) tc)) :
    ∃ y₁ y₂ : DetExt, truncX (liftX σ₁' y₁) = σ₁' ∧ truncX (liftX σ₂' y₂) = σ₂' ∧
      KernOutX aag l (liftX σ₁' y₁) (liftX σ₂' y₂) :=
  fl4Conf_pair (KernOutX aag l) (out_plain_ip hvk ev on₁ rc₁ hs₁ hsc₁ o₁) (out_plain_ip hvk ev on₂ rc₂ hs₂ hsc₂ o₂) e₁ e₂
    (conf_ipEntry_all aag l true ev hc hI hA ks hSame P)

end

end Fl4Proofs.P4
