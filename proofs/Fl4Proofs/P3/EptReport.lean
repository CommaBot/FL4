/-
P3 (line mmuAD, gen 42b42, the Architect's ruling (B)): **the report chain at `VmEptState`** — FL4's `vcpu::report`
and `vcpu::detach` (both branches, the `TS_RUNNING_VM` one included) at `VmEptState`, without routing through
`JAtZV3` (whose `IoOwnV` fails after a stale IO-port owner).

The chain (P3/JAtZV3 … P3/JAtZV3ReportJ3) is stated over `VmBaseF sA σA` (P3/JAtZV3: the shared record `VmBase` with
the footprint `VmFoot` of the run from `(sA, σA)`): the slots kept, FL4's writes in `VFoot` (the other subsystems'
words at the start, `OObj`, and the images of `V`), the spec heap up to `VmKStep` (TCBs, SCs of the same size,
notifications, replies and VCPUs replaced in place). Here:

* **`VmEptState.toB`** / **`toF`**: a `VmEptState` gives `VmBase` (its `JAtZB` and `VcpuCore` fields) and the start
  of a run.
* **`JAtZB.asidFoot`**: the ASID table is kept by a run: both states' `VsRel.table` read it from FL4's ASID words
  (`atA`), which lie in `VObj`, so outside `OObj` (`TopPlaced.disj`) and outside every VCPU (`JVm.ks`).
* **`EptCore.ofFoot`**: `EptCore` at the end of a run (`EptCore.frame` with `VFoot` outside every table of `X`:
  `JAtZB.oobjX`, `EptCore.apartV`; the spec's tables, pools and guest tables kept: `VmKStep` replaces no arch object
  other than a VCPU; `EptNamed.frameA`).
* **`VmEptState.ofF`**: `VmEptState` at the end of a run, given that no bound VCPU's `TCB` word changed (`TCappedM`);
  `RngOne`, `VCappedM` by the slots kept (gen 42b51: no `NoIoTcb` field any more).
* **`VmEptState.reportJ3`**, **`VmEptState.detachF2`**: P3/JAtZV3ReportJ3's `VmBaseF.reportJ3` / `detachF2` at
  `VmEptState` (the `TCB` words kept: the report keeps every `JW` word; the detach zeroes the detached VCPU's and
  keeps the others, `DetMem`).

No named premise (`ZvVirtAgree` [P] and `P0.ArchTotal` as at `JAtZV3.reportJ3`). No existing statement changed.

(gen 42b46, the ruling's item 4, the `tcb_finalise` top's state rebuild) **`VmEptState.ofNat`**: `VmEptState` after a
native step (P3/NatFoot's `NatFoot`, whose words now miss the VCPU-list head) to any `Z.mv Z.G V'`: `VcpuCore` by
P3/VmState's `VcpuCore.ofBSS` (the slots kept, the words off every VCPU image: **`JAtZB.natV`**, `OObj` by
`JAtZB.oobjV`, a timer head by `JVm.ks`), `EptCore` by **`EptCore.ofNat`** (`EptCore.frame`: the words off every table
of `X` by `JAtZB.oobjX` / `EptCore.ks`, the tables kept and no arch object new or changed by `NatK`, the ASID table
kept: **`JAtZB.asidW`**, `JAtZB.asidFoot`'s proof for any footprint missing the ASID-table words, `asidFoot` its
corollary).

(gen 42b56) **`VmEptState.detachF2S`**: `detachF2` with the slots and the kernel-state base kept (`VmBaseF`'s
`VmFoot`); `detachF2` is its corollary, statement unchanged.
-/
import Fl4Proofs.P3.EptCore
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
open Classical Fl4Proofs.P3.Vs
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

/-- A `VmEptState` gives the shared record (its base and `VcpuCore` fields). -/
theorem VmEptState.toB (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) :
    VmBase (L := L) arI V AR Z H Cs Ac Lst D s a σ :=
  ⟨J.1.1, J.1.2.extv, J.1.2.rvm, J.1.2.vm, J.1.2.vl, J.1.2.vb, J.1.2.vo, J.1.2.vr⟩

/-- A `VmEptState` as the start of a run. -/
theorem VmEptState.toF (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) :
    VmBaseF (L := L) arI s σ V AR Z H Cs Ac Lst D s a σ :=
  J.toB.toF

/-- **A step whose writes miss the ASID-table words keeps the ASID table** (gen 42b46: `JAtZB.asidFoot`'s proof for
any footprint `W`, the end state at any `Z.mv Z.G V'`; `asidFoot` its corollary). -/
theorem JAtZB.asidW (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {V' : XVs}
    (B' : JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' s' a' σ') {W : U64 → Prop} (hw : P1.WritesIn st s s' W)
    (hn : ∀ hi : U64, hi.val < 2048 → ¬ W (atA (L.ksb s) hi)) :
    σ'.archState.x64AsidTable = σ.archState.x64AsidTable := by
  have hR := B.xtop.fin.2.1
  have hR' := B'.xtop.fin.2.1
  have hVP := B.xtop.fin.1.2.vs
  have hk : L.ksb s' = L.ksb s := hw.1
  funext x
  obtain ⟨hi, hh, hx⟩ : ∃ hi : U64, hi.val < 2048 ∧ Fl4Spec.ucast 11 hi.bv = x := by
    have hlt : x.toNat < 2048 := x.isLt
    refine ⟨⟨BitVec.ofNat 64 x.toNat⟩, ?_, ?_⟩
    · show (BitVec.ofNat 64 x.toNat).toNat < 2048
      rw [BitVec.toNat_ofNat]; omega
    · rw [ucast_ofNat]
      apply BitVec.eq_of_toNat_eq
      show (BitVec.ofNat 11 (BitVec.ofNat 64 x.toNat).toNat).toNat = x.toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hv := atA_val hVP.ksb_fit hh
  have hm : L.mem s' (atA (L.ksb s) hi) = L.mem s (atA (L.ksb s) hi) :=
    hw.mem_eq (by unfold P1.Aligned; have := hVP.ksb_al; rw [hv]; omega) (hn hi hh)
  rw [← hx, hR'.table hi hh, hk, hm, ← hR.table hi hh]

/-- **A run keeps the ASID table** (module docstring; gen 42b46: `JAtZB.asidW`'s corollary). -/
theorem JAtZB.asidFoot (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (Jv : JVm (L := L) V H s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ') (F : VmFoot (L := L) V Z s σ s' σ') :
    σ'.archState.x64AsidTable = σ.archState.x64AsidTable :=
  B.asidW (V' := Z.vs) B' F.fw fun hi hh h => by
    have hv := atA_val B.xtop.fin.1.2.vs.ksb_fit hh
    rcases h with hO | ⟨v, hvV, g1, g2⟩
    · exact B.xtop.fin.1.2.disj _ hO (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    · rcases Jv.ks v hvV with e | e <;> omega

/-- **`EptCore` at the end of a run** (module docstring). -/
theorem EptCore.ofFoot (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (Jv : JVm (L := L) V H s σ)
    (C : EptCore (L := L) X XL Z.th s σ) {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A}
    {σ' : Fl4Spec.State Unit} (B' : JAtZB (L := L) arI AR Z H Cs Ac' Lst' D' s' a' σ')
    (F : VmFoot (L := L) V Z s σ s' σ') : EptCore (L := L) X XL Z.th s' σ' := by
  have hS := F.ss
  have hat := B.asidFoot Jv B' F
  have hAo : ∀ p ao, σ'.kheap p = some (.archObj ao) → (∀ vs, ao ≠ .vcpu vs) →
      σ.kheap p = some (.archObj ao) := by
    intro p ao hp hn
    rcases F.fk p with e | ⟨ko, ko', h1, h2, hc⟩
    · rw [← e]; exact hp
    · rw [hp] at h2
      cases h2
      rcases hc with ⟨_, _, -, e⟩ | ⟨_, _, _, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, _, -, e⟩ | ⟨_, y, -, e⟩ <;> cases e
      exact absurd rfl (hn y)
  refine C.frame F.fw (fun b hb t ht => ?_) (fun y hy p l a v mm hc => ⟨hy, by rw [← hS.capV hy]; exact hc⟩)
    (C.exte.of_eq fun y hy => hS.capV hy) (fun t ht => ?_)
    (fun r l es hk => ⟨l, es, hAo _ _ hk (fun _ h => by cases h)⟩)
    (fun e ⟨hi, p, f, lo, g1, g2, g3⟩ => ⟨hi, p, f, lo, by rw [← hat]; exact g1, hAo _ _ g2 (fun _ h => by cases h), g3⟩)
    F.fk.sz (EptSlotStep.ofSS hS) ?_
  · rcases hb with hO | ⟨v, hv, g1, g2⟩
    · exact B.oobjX C ht hO
    · rcases C.apartV Jv t ht v hv with h | h <;> omega
  · obtain ⟨es, hk, -⟩ := C.rel.obj t ht
    rcases F.fk t.bv with e | ⟨ko, ko', h1, h2, hc⟩
    · exact e
    · rw [hk] at h1
      cases h1
      rcases hc with ⟨_, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ <;> cases e
  · exact C.named.frameA hat
      (fun _ _ _ ⟨p, f, h1, h2, h3⟩ _ => ⟨p, f, by rw [← hat]; exact h1, hAo _ _ h2 (fun _ h => by cases h), h3⟩)
      (fun r l es h => hAo _ _ h fun _ h => by cases h)
      (fun y p lv a v hy hc _ => ⟨y, hy, by rw [hS.capV hy]; exact hc⟩)
      (fun y p lv mm a v hy hc => ⟨y, hy, by rw [← hS.capV hy]; exact hc⟩)
      (fun _ _ _ _ _ _ y _ _ _ _ hy _ hl hc => ⟨y, _, _, _, hy, hl, by rw [hS.capV hy]; exact hc⟩)

/-- Rebuild the VM relation after a run with a witness for each bound TCB. -/
theorem VmEptState.ofFTCap (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {Ac' : Set U64}
    {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (J' : VmBaseF (L := L) arI s σ V AR Z H Cs Ac' Lst' D' s' a' σ')
    (htc : TCappedM V Z.th (L.mem s')) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' s' a' σ' := by
  have hS := J'.ss
  obtain ⟨-, ⟨-, -, hM, -, -⟩, -⟩ := J.1.1.xtop.rel
  have hsl : ∀ x ∈ Z.G.chains.flatten, IsSlot Z.th x := fun x h => ((hM.members x).1 h).1
  exact ⟨⟨J'.base, J'.extv, J'.vo, J'.vr,
    VirtRngOne.rngOne_congr J.1.2.rngOne fun z hz _ => by rw [hS.capV (hsl z hz)]; exact NoA.refl _,
    J'.rvm, J'.vm, J'.vl, J'.vb, fun v hv => by
      obtain ⟨y, hy, hc⟩ := J.1.2.vcap v hv
      exact ⟨y, hy, (hS.capV hy).trans hc⟩,
    htc⟩,
    J.2.ofFoot J.1.1 J.1.2.vm J'.base J'.toVmFoot⟩

/-- **`VmEptState` at the end of a run from a `VmEptState` state** (module docstring): `htc`, no bound VCPU's `TCB`
word changed. -/
theorem VmEptState.ofF (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {Ac' : Set U64}
    {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (J' : VmBaseF (L := L) arI s σ V AR Z H Cs Ac' Lst' D' s' a' σ')
    (htc : ∀ v ∈ V, L.mem s' (vTcbA v) ≠ 0#u64 → L.mem s' (vTcbA v) = L.mem s (vTcbA v)) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' s' a' σ' :=
  J.ofFTCap J' (J.1.2.tcap.of_caps (fun v hv h => ⟨hv, htc v hv h⟩) fun y hy _ hc =>
    ⟨y, hy, (J'.ss.capV hy).trans hc⟩)

/-- Matching spec bindings determine the concrete bound-thread words. -/
theorem VBind.word_eq {σ' : Fl4Spec.State Unit} {m m' : U64 → U64}
    (h : VBind V σ m) (h' : VBind V σ' m') {v : U64} (hv : v ∈ V)
    (ht : ∀ old new, σ.kheap v.bv = some (.archObj (.vcpu old)) →
      σ'.kheap v.bv = some (.archObj (.vcpu new)) → old.tcb = new.tcb) :
    m' (vTcbA v) = m (vTcbA v) := by
  obtain ⟨old, ho, hb⟩ := h v hv
  obtain ⟨new, hn, hb'⟩ := h' v hv
  have ht := ht old new ho hn
  rcases hb with ⟨e, hm⟩ | ⟨t, -, e, hm⟩ <;>
    rcases hb' with ⟨e', hm'⟩ | ⟨t', -, e', hm'⟩
  · exact hm'.trans hm.symm
  · rw [e, e'] at ht
    cases ht
  · rw [e, e'] at ht
    cases ht
  · rw [e, e', Option.some.injEq] at ht
    rw [hm', hm, P1.eq_of_bv ht]

/-- Rebuild the VM relation when only the contents of VCPUs change. -/
theorem VmEptState.ofFBind (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {Ac' : Set U64}
    {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit}
    (J' : VmBaseF (L := L) arI s σ V AR Z H Cs Ac' Lst' D' s' a' σ')
    (ht : ∀ v ∈ V, ∀ old new, σ.kheap v.bv = some (.archObj (.vcpu old)) →
      σ'.kheap v.bv = some (.archObj (.vcpu new)) → old.tcb = new.tcb) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D' s' a' σ' :=
  J.ofF J' fun v hv _ => J.1.2.vb.word_eq J'.vb hv (ht v hv)

/-- **A native step's words miss every VCPU image of `V`** (module docstring): an `OObj` word by `JAtZB.oobjV`, a
timer head (below `ksb + 288000`) by `JVm.ks`. -/
theorem JAtZB.natV (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (Jv : JVm (L := L) V H s σ) {b : U64}
    (h : NatW (L := L) Z s σ b) : ∀ u ∈ V, b.val < u.val ∨ u.val + 32768 ≤ b.val := by
  intro u hu
  rcases h.1 with hO | ⟨c, hc, hb⟩
  · exact B.oobjV Jv hu hO
  · have hnb : L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 := rfl
    rcases Jv.ks u hu with e | e <;> omega

/-- **A native step keeps the ASID table** (`JAtZB.asidW`: an `OObj` word is no ASID-table word, `TopPlaced.disj`; a
timer head lies below `ksb + 288000`). -/
theorem JAtZB.asidNat (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {V' : XVs}
    (B' : JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' s' a' σ') (F : NatFoot (L := L) Z s σ s' σ') :
    σ'.archState.x64AsidTable = σ.archState.x64AsidTable :=
  B.asidW B' F.fw fun hi hh h => by
    have hv := atA_val B.xtop.fin.1.2.vs.ksb_fit hh
    rcases h.1 with hO | ⟨c, hc, hb⟩
    · exact B.xtop.fin.1.2.disj _ hO (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    · have hnb : L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 := rfl
      omega

/-- **`EptCore` after a native step** (module docstring). -/
theorem EptCore.ofNat (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {V' : XVs}
    (B' : JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' s' a' σ') (F : NatFoot (L := L) Z s σ s' σ') :
    EptCore (L := L) X XL Z.th s' σ' := by
  have hS := F.ss
  have hat := B.asidNat B' F
  have hAo : ∀ p ao, σ'.kheap p = some (.archObj ao) → σ.kheap p = some (.archObj ao) := F.fk.2
  refine C.frame F.fw (fun b hb t ht => ?_) (fun y hy p l a v mm hc => ⟨hy, by rw [← hS.capV hy]; exact hc⟩)
    (C.exte.of_eq fun y hy => hS.capV hy) (fun t ht => ?_)
    (fun r l es hk => ⟨l, es, hAo _ _ hk⟩)
    (fun e ⟨hi, p, f, lo, g1, g2, g3⟩ => ⟨hi, p, f, lo, by rw [← hat]; exact g1, hAo _ _ g2, g3⟩)
    F.fk.1.2.1 (EptSlotStep.ofSS hS) ?_
  · rcases hb.1 with hO | ⟨c, hc, hb'⟩
    · exact B.oobjX C ht hO
    · have hnb : L.nodeBase s c = (L.ksb s).val + 13568 + c.val * 4288 := rfl
      rcases C.ks t ht with e | e <;> omega
  · obtain ⟨es, hk, -⟩ := C.rel.obj t ht
    exact F.fk.1.1 _ _ hk
  · exact C.named.frameA hat
      (fun _ _ _ ⟨p, f, h1, h2, h3⟩ _ => ⟨p, f, by rw [← hat]; exact h1, hAo _ _ h2, h3⟩)
      (fun r l es h => hAo _ _ h)
      (fun y p lv a v hy hc _ => ⟨y, hy, by rw [hS.capV hy]; exact hc⟩)
      (fun y p lv mm a v hy hc => ⟨y, hy, by rw [← hS.capV hy]; exact hc⟩)
      (fun _ _ _ _ _ _ y _ _ _ _ hy _ hl hc => ⟨y, _, _, _, hy, hl, by rw [hS.capV hy]; exact hc⟩)

/-- **`VmEptState` after a native step** (module docstring; P3/NatFoot's `NatFoot` from a `VmEptState` state to a
`JAtZB` state at any `Z.mv Z.G V'`). -/
theorem VmEptState.ofNat (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64} {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {V' : XVs}
    (B' : JAtZB (L := L) arI AR (Z.mv Z.G V') H Cs Ac' Lst' D' s' a' σ') (F : NatFoot (L := L) Z s σ s' σ') :
    VmEptState (L := L) arI V X XL AR (Z.mv Z.G V') H Cs Ac' Lst' D' s' a' σ' :=
  ⟨⟨B', J.1.2.ofBSS J.1.1 B' F.fw F.ss (fun u hu b hb => J.1.1.natV J.1.2.vm hb u hu) (fun b hb => hb.2.2)
      (J.1.1.vkeep_of F.fw fun _ h => h.2.1)
      (fun u hu => by obtain ⟨y, hy⟩ := J.1.2.vm.spec u hu; exact F.fk.1.1 _ _ hy)
      F.fk.1.2.1 F.fk.1.2.2.1 F.fk.1.2.2.2⟩,
    J.2.ofNat J.1.1 B' F⟩

/-- **FL4's `vcpu.report` at `VmEptState`, for a `runningVM` thread** (`VmBaseF.reportJ3`; module docstring). -/
theorem VmEptState.reportJ3 (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t : U64} (ht : Z.th t = some .tcb)
    (hrun : ∃ x, σ.kheap t.bv = some (.tcb x) ∧ x.tcbState = .runningVM) (badge : U64) :
    vcpu.report st arI s a t badge ⦃ s' => ∃ (σr : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.vmReportF (Z := Unit) t.bv badge.bv σ = ({((), σr)}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D s' a σr ∧ L.mem s' (P1.stA t) ≠ 8#u64 ∧
      ∀ b, JW V Z.th b → L.mem s' b = L.mem s b ⦄ :=
  WP.spec_mono (J.toF.reportJ3 hA hVA ht hrun badge) fun _ ⟨σr, Ac', Lst', h1, J', h2, h3⟩ =>
    ⟨σr, Ac', Lst', h1, J.ofF J' fun v hv _ => h3 _ (Or.inr (Or.inr ⟨v, hv, rfl⟩)), h2, h3⟩

/-- **FL4's `vcpu.detach` at `VmEptState`, both branches, paired with `vcpuDetachF`** (`VmBaseF.detachF2`; module
docstring; gen 42b56: with the slots and the kernel-state base kept, `VmFoot`). -/
theorem VmEptState.detachF2S (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hK : ARKeep arI AR) {t : U64}
    (ht : Z.th t = some .tcb) :
    vcpu.detach st arI s a t ⦃ r => ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.vcpuDetachF (Z := Unit) t.bv σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧ DetMem st V Z.th t s r.1 ∧
      SlotsSame Z.th (L.mem s) (L.mem r.1) ∧ L.ksb r.1 = L.ksb s ⦄ :=
  WP.spec_mono (J.toF.detachF2 hA hVA hK ht) fun _ ⟨σ', Ac', Lst', h1, J', DM⟩ =>
    ⟨σ', Ac', Lst', h1, J.ofF J' fun v hv hn => by
      by_cases e : L.mem s (tVcpuA t) = v
      · exact absurd (DM.b0 v hv e) hn
      · exact DM.keep _ (Or.inr (Or.inr ⟨v, hv, rfl⟩)) (fun h => (J.1.1.jwPl J.1.2.vm).vb t ht v hv h.symm)
          fun w _ ew h => e (by rw [ew]; exact (vTcbA_inj h).symm), DM, J'.ss, J'.fw.1⟩

/-- `VmEptState.detachF2S` without the slots and the base (statement unchanged). -/
theorem VmEptState.detachF2 (hA : P0.ArchTotal arI) (hVA : ZvVirtAgree arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hK : ARKeep arI AR) {t : U64}
    (ht : Z.th t = some .tcb) :
    vcpu.detach st arI s a t ⦃ r => ∃ (σ' : Fl4Spec.State Unit) (Ac' : Set U64) (Lst' : U64 → List U64),
      Fl4Spec.vcpuDetachF (Z := Unit) t.bv σ = ({((), σ')}, False) ∧
      VmEptState (L := L) arI V X XL AR Z H Cs Ac' Lst' D r.1 r.2 σ' ∧ DetMem st V Z.th t s r.1 ⦄ :=
  WP.spec_mono (J.detachF2S hA hVA hK ht) fun _ ⟨σ', Ac', Lst', h1, J', DM, _, _⟩ => ⟨σ', Ac', Lst', h1, J', DM⟩


/-- The two binding writes preserve the VM relation when the extra slot names the target thread. -/
theorem VmEptState.bind (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) {t v x : U64}
    (ht : Z.th t = some .tcb) (hv : v ∈ V) (hw0 : L.mem s (tVcpuA t) = 0#u64)
    (hb0 : L.mem s (vTcbA v) = 0#u64) {vs : Fl4Spec.VcpuState}
    (hk : σ.kheap v.bv = some (.archObj (.vcpu vs))) (hx : IsSlot Z.th x)
    (hc : capV (L.mem s) x = .Thread t) :
    VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D (L.wr (L.wr s (vTcbA v) t) (tVcpuA t) v) a
      (Notif.updK σ v.bv (.archObj (.vcpu { vs with tcb := some t.bv }))) := by
  have J' := J.toF.bind ht hv hw0 hb0 hk { vs with tcb := some t.bv } rfl
  have P := J.1.1.jwPl J.1.2.vm
  have halv := P.jw _ (Or.inr (Or.inr ⟨v, hv, rfl⟩))
  have halt := P.jw _ (Or.inr (Or.inl ⟨t, ht, rfl⟩))
  refine J.ofFTCap J' ?_
  intro u hu h0
  have halu := P.jw _ (Or.inr (Or.inr ⟨u, hu, rfl⟩))
  have hne := P.vb t ht u hu
  rw [L.mem_wr_ne halt halu (fun e => hne (UScalar.eq_of_val_eq e))] at h0 ⊢
  by_cases e : v = u
  · subst u
    rw [L.mem_wr_same halv]
    exact ⟨x, hx, (J'.ss.capV hx).trans hc⟩
  · have hvu : (vTcbA v).val ≠ (vTcbA u).val := fun he => e (vTcbA_inj (UScalar.eq_of_val_eq he))
    rw [L.mem_wr_ne halv halu hvu] at h0 ⊢
    obtain ⟨y, hy, he⟩ := J.1.2.tcap u hu h0
    exact ⟨y, hy, (J'.ss.capV hy).trans he⟩

end

end

end Fl4Proofs.P3
