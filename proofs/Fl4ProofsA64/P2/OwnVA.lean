/-
# P2 (AArch64 top, stage 2): **the shape of the rule-7/8 ownership map**, and what it gives

P2-A64V's `P2/OwnMapVcpu.lean` (`OwnMapV.ownV`, rules 7 and 8, over `KLayoutV` with the VCPU set `vcpus` and the
gate-only record `vcpuOf`) is on `par/p2-a64v`, not on this branch. The stage-2 lift (`P2/E2EVCutA.lean`), the
hardware step (`P2/E2EVA.lean`) and the top use of that map only the facts listed in **`OwnVSpec`**, stated here
for any map `ow` over `own K`'s layout, the VCPU set `Vc` and `vcpuOf` (the sets of `AvoidWA`):

* `off`: off the rule-7 / rule-8 words (`SpecA`: a VCPU word, `InVcA`, or a rule-8 word of a bound TCB,
  `GuestWA`) `ow` is `own` (`OwnMapV.ownV_off`);
* `mem`: on them the owner reads no memory (`OwnMapV.ownV_on_mem`);
* `vbase` / `v7`: a VCPU's binding word (its base, offset 0) is the gate's, every other word `lock v`'s
  (`ownV_vtcb` / `ownV_data`);
* `gstate` / `greg`: a bound guest's `STATE` is the gate's, its registers and FP/SIMD image (`RegOffA`) are
  `lock (vcpuOf t)`'s (`ownV_guest`);
* `mh` / `od`: `MoveHeld` and `OwnDep` (`moveHeldV` / `ownDepV`).

**Integration**: every field is a theorem of `OwnMapVcpu.lean` for `ow := OwnMapV.ownV K`, `Vc := K.vcpus`,
`vcpuOf := K.vcpuOf`, under `RegionOKV` / `UserOKV`, **once rule 8 is widened by the FP/SIMD image** (`GuestOff o :=
RegOff o ∨ FpOff o ∨ o = 3328`, the Architect's ruling of 21:29Z, a ruled integration item): `gstate` / `greg` are
`ownV_guest` with `guestOwner`, and `off` / `mem` hold for `SpecA = Special` exactly when `GuestW = GuestWA`. Not a
premise about the kernel: the instance is the integrator's (≈ 40 lines, `E2EVA.VMapA`).

Proved here from it, over `own`'s layout (`RegionOK`, `UserOK`, `VcNone` [J]):
* the supplement lemmas of x86_64's `OwnMapVcpu` the lift and the hardware step use: **`own_vcpuA`** (a VCPU word is
  `own`'s gate's), `vc_nondec` / `greg_nondecA` / `vdata_nondec` (rule-7 / rule-8 lock words decide no `own`
  owner), **`ko_vcpuA`** / `ko_vdataA` (their class is untracked), `ownVA_congr`, `ownVA_upd_nondec`,
  **`ownV_upd_vcpuA`** (a write of a VCPU or guest-register word moves no `ow` owner), `ko_upd_nondec`, `ko_updVA`;
* the per-write check and permissions: **`stepOKV_of_stepOKA`** (`own`'s check is `ow`'s, every write),
  `rpermV_cut` (a read `own` permits is one `ow` permits off the rule-7 / rule-8 lock words), `wpermV_ncW` (a
  write `own` permits is one `ow` permits on an `NcW` word);
* **the five `VmRunFrameA` lemmas** (x86_64 `VmRunFrame.kernel` / `ownV_eq` / `gate` / `held` / `foreign`):
  `VmRunFrameA.kernelV` (a changed kernel word is a rule-7 / rule-8 lock word owned by `lock v`),
  `VmRunFrameA.ownV_eq` (the hardware changes no owner), `VmRunFrameA.gateV`, `VmRunFrameA.heldV`,
  `VmRunFrameA.foreignV` (each hardware write of a kernel word is `Foreign` to every core not holding `lock v`).

Premises: `RegionOK` / `UserOK` / `VcNone` [J] (as in `AvoidWA`), `OwnVSpec` (the map instance, above).
-/
import Fl4ProofsA64.P2.VmRunFrameA
import Fl4ProofsA64.P2.AvDecA
import Fl4ProofsA64.P2.E2EFamA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner PO MoveHeld Foreign)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-- The words rules 7 and 8 decide (P2-A64V's `Special`, rule 8 with the FP/SIMD image). -/
def SpecA (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (b : U64) : Prop :=
  InVcA Vc b ∨ GuestWA K vcpuOf b

/-- **The shape of the rule-7/8 ownership map** (module docstring; each field a theorem of P2-A64V's
`OwnMapVcpu` for `OwnMapV.ownV`, rule 8 widened by `FpOffA`). -/
structure OwnVSpec (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64)
    (ow : (U64 → U64) → U64 → Owner U64 U64) : Prop where
  off : ∀ m b, ¬ SpecA K Vc vcpuOf b → ow m b = own K m b
  mem : ∀ m m' b, SpecA K Vc vcpuOf b → ow m b = ow m' b
  vbase : ∀ m v, v ∈ Vc → ow m v = .gate
  v7 : ∀ m v b, v ∈ Vc → InW v 4096 b → b.val - v.val ≠ 0 → ow m b = .lock v
  gstate : ∀ m t b, region K b = .tcb t → vcpuOf t ≠ 0#u64 → b.val - t.val = 3328 → ow m b = .gate
  greg : ∀ m t b, region K b = .tcb t → vcpuOf t ≠ 0#u64 → RegOffA (b.val - t.val) →
    ow m b = .lock (vcpuOf t)
  mh : MoveHeld ow
  od : E2E.OwnDep ow (· ∈ K.user)

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

/-- **Under `own` a VCPU word is the gate's** (region `.none`, `VcNone`). -/
theorem own_vcpuA (hVn : VcNone K Vc) {m : U64 → U64} {b : U64} (h : InVcA Vc b) : own K m b = .gate := by
  obtain ⟨v, hv, hb⟩ := h
  unfold own; rw [hVn v hv b hb]

/-- A VCPU word decides no `own` owner. -/
theorem vc_nondec (hK : RegionOK K) (hVn : VcNone K Vc) {b : U64} (h : InVcA Vc b) : ¬ DecW K b := by
  obtain ⟨v, hv, hb⟩ := h
  exact OwnMap.nondec_of_region hK (Or.inr (Or.inr (Or.inr (Or.inl (hVn v hv b hb)))))

/-- A register or FP/SIMD word of a TCB decides no `own` owner. -/
theorem reg_nondecA (hK : RegionOK K) {b t : U64} (hr : region K b = .tcb t) (ho : RegOffA (b.val - t.val)) :
    ¬ DecW K b := by
  unfold RegOffA FpOffA at ho
  exact OwnMap.nondec_of_region hK (Or.inl ⟨t, hr, by omega, by omega, by omega, by omega, by omega⟩)

/-- A rule-8 lock word decides no `own` owner. -/
theorem greg_nondecA (hK : RegionOK K) {b : U64} (h : GRegA K vcpuOf b) : ¬ DecW K b := by
  obtain ⟨t, hr, -, ho⟩ := h
  exact reg_nondecA hK hr ho

/-- A rule-7 or rule-8 lock word decides no `own` owner. -/
theorem vdata_nondec (hK : RegionOK K) (hVn : VcNone K Vc) {b : U64} (h : VDataA K Vc vcpuOf b) :
    ¬ DecW K b := by
  rcases h with ⟨v, hv, hb, -⟩ | h
  · exact vc_nondec hK hVn ⟨v, hv, hb⟩
  · exact greg_nondecA hK h

/-- **A VCPU word's class is untracked.** -/
theorem ko_vcpuA (hK : RegionOK K) (hVn : VcNone K Vc) {b : U64} (h : InVcA Vc b) (m0 : U64 → U64) :
    ko K m0 b = .free :=
  OwnMap.ko_free_of_nondec hK (vc_nondec hK hVn h) m0

/-- A rule-7 or rule-8 lock word's class is untracked. -/
theorem ko_vdataA (hK : RegionOK K) (hVn : VcNone K Vc) {b : U64} (h : VDataA K Vc vcpuOf b)
    (m0 : U64 → U64) : ko K m0 b = .free :=
  OwnMap.ko_free_of_nondec hK (vdata_nondec hK hVn h) m0

/-- `ko` reads only deciding words (the `AFFINITY` words). -/
theorem ko_upd_nondec (hK : RegionOK K) {a : U64} (ha : ¬ DecW K a) (m : U64 → U64) (v : U64) :
    ko K (Function.update m a v) = ko K m := by
  funext b
  unfold ko
  cases hr : region K b with
  | tcb t =>
    have hne : fld t oAFFINITY ≠ a := fun e => ha (e ▸ decW_tcb (hK.tcbOf t b hr) (Or.inl rfl))
    simp only [Function.update_of_ne hne]
  | _ => rfl

end words

section spec
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {ow : (U64 → U64) → U64 → Owner U64 U64}

/-- `ow` reads only `own`'s deciding words. -/
theorem ownVA_congr (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) {m m' : U64 → U64}
    (h : ∀ d, DecW K d → m d = m' d) : ow m = ow m' := by
  funext b
  by_cases hb : SpecA K Vc vcpuOf b
  · exact hS.mem m m' b hb
  · rw [hS.off m b hb, hS.off m' b hb, OwnMap.own_congr hK h]

theorem ownVA_upd_nondec (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) {a : U64} (ha : ¬ DecW K a)
    (m : U64 → U64) (v : U64) : ow (Function.update m a v) = ow m :=
  ownVA_congr hS hK fun d hd => Function.update_of_ne (fun e : d = a => ha (e ▸ hd)) _ _

/-- **A write of a VCPU word or a bound guest's register moves no `ow` owner.** -/
theorem ownV_upd_vcpuA (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hVn : VcNone K Vc) {a : U64}
    (ha : InVcA Vc a ∨ GRegA K vcpuOf a) (m : U64 → U64) (v : U64) : ow (Function.update m a v) = ow m :=
  ownVA_upd_nondec hS hK (ha.elim (vc_nondec hK hVn) (greg_nondecA hK)) m v

/-- A write by a core (its word not the gate's under `ow`) keeps `ko`. -/
theorem ko_updVA (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hVn : VcNone K Vc) {m : U64 → U64}
    {a v : U64} (ha : ow m a ≠ .gate) : ko K (Function.update m a v) = ko K m := by
  by_cases hs : SpecA K Vc vcpuOf a
  · rcases hs with hs | ⟨t, hr, h0, ho⟩
    · exact ko_upd_nondec hK (vc_nondec hK hVn hs) m v
    · rcases ho with ho | ho
      · exact ko_upd_nondec hK (reg_nondecA hK hr ho) m v
      · exact absurd (hS.gstate m t a hr h0 ho) ha
  · rw [hS.off m a hs] at ha
    exact E2E.ko_upd hK ha

/-- **`own`'s per-write check is `ow`'s**, for every write: rule-7 / rule-8 words never change owner, and off them
the two maps agree. -/
theorem stepOKV_of_stepOKA (hS : OwnVSpec K Vc vcpuOf ow) {m m' : U64 → U64}
    {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop} {c : U64} {lk : U64 → Prop}
    (hs : StepOK (own K) cls ko User c lk m m') : StepOK ow cls ko User c lk m m' := by
  refine ⟨fun x hx => ?_, hs.2⟩
  by_cases hxs : SpecA K Vc vcpuOf x
  · exact absurd (hS.mem m' m x hxs) hx
  · rw [hS.off m' x hxs, hS.off m x hxs] at hx ⊢
    exact hs.1 x hx

/-- **A read `own` permits is one `ow` permits**, off the rule-7 and rule-8 lock words: a VCPU word that is no
rule-7 lock word is a binding word, and a rule-8 word that is no rule-8 lock word is a `STATE`, both the gate's. -/
theorem rpermV_cut (hS : OwnVSpec K Vc vcpuOf ow) {m : U64 → U64} {x c : U64} {lk : U64 → Prop}
    (h : RPerm (own K) c lk m x) (h8 : ¬ GRegA K vcpuOf x) (h7 : ¬ V7A Vc x) : RPerm ow c lk m x := by
  by_cases hxs : SpecA K Vc vcpuOf x
  · right
    unfold GateOnly
    rcases hxs with ⟨v, hv, hb⟩ | ⟨t, hr, h0, ho⟩
    · have e : x.val - v.val = 0 := Classical.byContradiction fun hn => h7 ⟨v, hv, hb, hn⟩
      have ex : x = v := UScalar.eq_of_val_eq (by unfold InW at hb; omega)
      rw [ex]; exact hS.vbase m v hv
    · rcases ho with ho | ho
      · exact absurd ⟨t, hr, h0, ho⟩ h8
      · exact hS.gstate m t x hr h0 ho
  · unfold RPerm GateOnly at *
    rw [hS.off m x hxs]; exact h

/-- **A write `own` permits is one `ow` permits** on a word no rule 7 / 8 decides. -/
theorem wpermV_ncW (hS : OwnVSpec K Vc vcpuOf ow) {m : U64 → U64} {x c : U64} {lk : U64 → Prop}
    (h : WPerm (own K) c lk m x) (hn : NcW K Vc vcpuOf x) : WPerm ow c lk m x := by
  have hxs : ¬ SpecA K Vc vcpuOf x := fun hs => hs.elim hn.2 hn.1
  unfold WPerm at *
  rw [hS.off m x hxs]; exact h

/-! ## The hardware-write premise, over `ow` -/

/-- **A changed kernel word is a rule-7 / rule-8 lock word, `lock v`'s** (x86_64 `VmRunFrame.kernel`). -/
theorem VmRunFrameA.kernelV (hS : OwnVSpec K Vc vcpuOf ow) {v : U64} {m m' : U64 → U64}
    (h : VmRunFrameA K Vc vcpuOf v m m') {b : U64} (hb : m' b ≠ m b) (hu : b ∉ K.user) :
    (InVcA Vc b ∨ GRegA K vcpuOf b) ∧ ow m b = .lock v := by
  rcases h b hb with h1 | ⟨h1, h2, h3⟩ | ⟨t, hr, h0, ht, ho⟩
  · exact absurd h1 hu
  · exact ⟨Or.inl ⟨v, h1, h2⟩, hS.v7 m v b h1 h2 h3⟩
  · have h0' : vcpuOf t ≠ 0#u64 := by rw [ht]; exact h0
    refine ⟨Or.inr ⟨t, hr, h0', ho⟩, ?_⟩
    rw [hS.greg m t b hr h0' ho, ht]

/-- **The hardware changes no owner.** -/
theorem VmRunFrameA.ownV_eq (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hU : E2E.UserOK K)
    (hVn : VcNone K Vc) {v : U64} {m m' : U64 → U64} (h : VmRunFrameA K Vc vcpuOf v m m') : ow m' = ow m :=
  ownVA_congr hS hK fun d hd => by
    by_contra hne
    obtain ⟨hw, -⟩ := h.kernelV hS hne (OwnMap.decW_ok hU hd).2
    exact hw.elim (vc_nondec hK hVn) (greg_nondecA hK) hd

/-- **The hardware changes no gate-owned kernel word.** -/
theorem VmRunFrameA.gateV (hS : OwnVSpec K Vc vcpuOf ow) {v : U64} {m m' : U64 → U64}
    (h : VmRunFrameA K Vc vcpuOf v m m') {x : U64} (hu : x ∉ K.user) (hg : ow m x = .gate) : m' x = m x := by
  by_contra hne
  have := (h.kernelV hS hne hu).2
  rw [hg] at this; cases this

/-- **The hardware changes no kernel word a core may read without `lock v`.** -/
theorem VmRunFrameA.heldV (hS : OwnVSpec K Vc vcpuOf ow) {v : U64} {m m' : U64 → U64}
    (h : VmRunFrameA K Vc vcpuOf v m m') {d : U64} {hs : U64 → Prop} (hv : ¬ hs v) {x : U64} (hu : x ∉ K.user)
    (hx : PO d hs (ow m x)) : m' x = m x := by
  by_contra hne
  have e := (h.kernelV hS hne hu).2
  rw [e] at hx
  rcases hx with hx | hx
  · exact hv hx
  · cases hx

/-- **Each hardware write of a kernel word is `Foreign` to every core not holding `lock v`.** -/
theorem VmRunFrameA.foreignV (hS : OwnVSpec K Vc vcpuOf ow) (hK : RegionOK K) (hVn : VcNone K Vc) {v : U64}
    {m m' : U64 → U64} (h : VmRunFrameA K Vc vcpuOf v m m') {d : U64} {hs : U64 → Prop} (hv : ¬ hs v) {b : U64}
    (hb : m' b ≠ m b) (hu : b ∉ K.user) (m0 : U64 → U64) (x : U64) :
    Foreign ow (cls K) (ko K m0) d hs m b x := by
  obtain ⟨hw, he⟩ := h.kernelV hS hb hu
  refine ⟨?_, fun y hy => absurd (by rw [ownV_upd_vcpuA hS hK hVn hw]) hy, ?_⟩
  · rw [he]; rintro (h1 | h1)
    · exact hv h1
    · cases h1
  · rw [OwnMap.ko_free_of_nondec hK (hw.elim (vc_nondec hK hVn) (greg_nondecA hK)) m0]
    exact Or.inr ⟨(fun e => by cases e), (fun e => by cases e)⟩

end spec

end

end Fl4ProofsA64.P2.AvoidWA
