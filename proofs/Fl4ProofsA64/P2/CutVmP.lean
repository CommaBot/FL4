/-
# P2 (AArch64 integration, P2-A64X gen 19): **the VM-fault local path at the joint cut** (`vm_cutOKG`, `vm_cutOKP`)

The Architect's ruling of 05:59Z, step 2, the VM-fault slot: `CutOKG Ex` (`P2/E2EPCutVA.lean`) for `vm_localPath`,
with no new walk.

* **`TabNoEA Ex ksb m`** [J] (x86_64 `E2EPSl.TabNoE`, at AArch64's 128-entry ASID table `ks + 772352` and the 512 pool
  words of a nonzero entry): no ASID word `set_vm_root` may read is an `Ex` word. Stated at a kernel-state base and a
  memory, as `VcOut`: the VM paths' lifted entry condition is **`VQT`** = `VQ ∧ TabNoEA` at the entry state
  (`tabNoEA_wr`: kept by aligned user writes, the ASID-table words being no user words, `VmPre.tab`). For the top it
  comes from the epoch contract at `KLayoutP` (`TabNoEA` at the epoch memory, carried to the entry by the epoch
  agreement on the ASID-table words: step 3).
* the accepted run, `vm_acc_cutE`: `vm_acc_cut` at `KU K (V7A Vc ∨ Ex)` (the rule-7 lock words and the `Ex` words
  made user words, `P2/AvoidW7AVm.lean`'s `KU` / `VmPre.kU`, of which `K7` / `VmPre.k7` are the `V7A` instance):
  `VmPre.kE` (an `Ex` word is region `.none` and outside the kernel-state block by `ExOKA`, `exOKA_hu`; no ASID word is
  one by `TabNoEA`), `vRS_kE` (that layout's cut read set is `rsE (VEx K Vc vcpuOf Ex) VmRS`);
* the decline: `vm_decR` (`P2/AvDecA.lean`, the decline walk stated once over a read cut) at `NvP Ex`
  (`exOKA_rdCut`);
* **`vm_cutOKG`** (`CutOKG Ex` at `VQT`); **`vm_cutOKP`** (its PTE instance: `RegionOKP`, `KsNoEA`).

Premises: `vm_avoidW7`'s (`VcNone` [J], `hTT` [J], `VcEnt` / `VcOut` at the entry) and `vm_localPath`'s own, `VcUF`
[J] (as `VmFPremVA.vc.vqU`), `ExOKA Ex` [J] (PTE instance: `RegionOKP` [J], `KsNoEA` [J]) and, at the entry,
`TabNoEA` [J] (the epoch contract's, step 3). No [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.AvoidPA
open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.E2EPA (VEx CutOKG)

noncomputable section
open Classical

/-- **`TabNoEA`** [J] (module docstring; x86_64 `E2EPSl.TabNoE`; the epoch contract at `KLayoutP`, step 3, for
A64-S1A + A64-Boot): at kernel-state base `ksb` and memory `m`, no ASID-table word, and no pool word of a nonzero
table entry, is an `Ex` word. -/
def TabNoEA (Ex : U64 → Prop) (ksb : U64) (m : U64 → U64) : Prop :=
  ∀ hi : U64, hi.val < 128 → ¬ Ex (atAF ksb hi) ∧
    ∀ lo : U64, lo.val < 512 → m (atAF ksb hi) ≠ 0#u64 → ¬ Ex (peAF (m (atAF ksb hi)) lo)

theorem tabNoEA_bot (ksb : U64) (m : U64 → U64) : TabNoEA (fun _ => False) ksb m :=
  fun _ _ => ⟨id, fun _ _ _ => id⟩

/-- **The VM paths' entry condition at the joint cut**: `VcEnt`, `VcOut` and `TabNoEA` at the entry state. -/
def VQT (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (Ex : U64 → Prop) {cls : U64 → U64 → U64}
    {ko : U64 → ClsOwner U64} {User : U64 → Prop} (P : E2E.LocalPath (own K) cls ko User) (s : P.S) : Prop :=
  E2EVA.VQ K Vc vcpuOf P s ∧ TabNoEA Ex (P.L.ksb s) (P.L.mem s)

/-- An `Ex` word is a region-`.none` word outside the kernel-state block (`ExOKA`). -/
theorem exOKA_hu {K : KLayout} {Ex : U64 → Prop} (hX : ExOKA Ex K)
    (hf : K.ksb.val % 8 = 0 ∧ K.ksb.val + 223488 ≤ 2 ^ 64) :
    ∀ b, Ex b → region K b = .none ∧ ¬ (K.ksb.val ≤ b.val ∧ b.val < K.ksb.val + 223488) := by
  intro b hb
  refine ⟨by by_contra h; exact hX.reg b h hb, fun ⟨h1, h2⟩ => hX.ks (core.num.U64.wrapping_sub b K.ksb) ?_ ?_⟩
  · simp [core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]; omega
  · have e : core.num.U64.wrapping_add K.ksb (core.num.U64.wrapping_sub b K.ksb) = b := by
      apply UScalar.eq_of_val_eq
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_sub_val_eq, U64.size_def, U64.numBits]
      omega
    rw [e]; exact hb

section vm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {A : Type} {ar : machine.Arch A} {s : S}

/-- **`VmPre` at `KU K (V7A Vc ∨ Ex)`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.VmPre.kE (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hVn : VcNone K Vc) (hO : VcOut Vc (L.ksb s) (L.mem s)) (hX : ExOKA Ex K)
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) :
    VmPre st ar (KU K (fun b => V7A Vc b ∨ Ex b)) T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s :=
  P.kU (fun b hb => hb.elim (P.k7_hu hVn hO b) (exOKA_hu hX P.lay.ksf b)) fun hi hhi =>
    ⟨fun h => h.elim (hO.n7at hhi) (hT hi hhi).1,
      fun lo hlo hne h => h.elim (hO.n7pool hhi hne hlo) ((hT hi hhi).2 lo hlo hne)⟩

/-- `KU K (V7A Vc ∨ Ex)`'s cut read set is `K`'s cut by `VEx`. -/
theorem vRS_kE : vRS st (KU K (fun b => V7A Vc b ∨ Ex b)) vcpuOf Locks s =
    E2EVA.rsE (VEx K Vc vcpuOf Ex) (VmRS (st := st) K Locks) s := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨h1, fun h => h2 (ku_user.2 (Or.inl h)), h3⟩, fun h => ?_⟩
    rcases h with (h | h) | h
    · exact h2 (ku_user.2 (Or.inr (Or.inl h)))
    · exact h4 h
    · exact h2 (ku_user.2 (Or.inr (Or.inr h)))
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨h1, fun h => ?_, h3⟩, fun h => h4 (Or.inl (Or.inr h))⟩
    rcases ku_user.1 h with h | h | h
    · exact h2 h
    · exact h4 (Or.inl (Or.inl h))
    · exact h4 (Or.inr h)

/-- **The accepted VM-fault local path at the joint cut** (`vm_acc_cut` at `KU K (V7A Vc ∨ Ex)`). -/
theorem vm_acc_cutE (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hQ : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hO : VcOut Vc (L.ksb s) (L.mem s)) (hVn : VcNone K Vc)
    (hTT : ∀ t, K.heap t = some .tcb → t ∈ T) (hX : ExOKA Ex K) (hT : TabNoEA Ex (L.ksb s) (L.mem s))
    {a : A} {addr code : U64} {r : Bool × S × A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local (guard st (E2EVA.rsE (VEx K Vc vcpuOf Ex) (VmRS (st := st) K Locks) s)
      (wsW K Vc vcpuOf (VmWS (st := st) K Locks s))) ar s a addr code = ok r := by
  have k := vm_acc_cut (K := KU K (fun b => V7A Vc b ∨ Ex b)) (Vc := Vc) (vcpuOf := vcpuOf) hA
    (P.kE hVn hO hX hT) ⟨hQ.vof, hQ.ctub⟩ hVn hTT h hr
  rw [vRS_kE] at k
  exact k

/-- `TabNoEA` at the entry is kept by an aligned user write (the ASID-table words are no user words). -/
theorem tabNoEA_wr (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hT : TabNoEA Ex (L.ksb s) (L.mem s)) {b v : U64} (hb : b ∈ K.user) (ha : Aligned b) :
    TabNoEA Ex (L.ksb (L.wr s b v)) (L.mem (L.wr s b v)) := by
  intro hi hhi
  have t1 := (P.tab hi hhi).1
  have e : L.mem (L.wr s b v) (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
    rw [L.mem_wr _ _ _ _ ha t1.1, if_neg (fun (h : b = atAF (L.ksb s) hi) => t1.2.1 (h ▸ hb))]
  rw [L.ksb_wr, e]
  exact hT hi hhi

end vm

/-! ## The path at the joint cut -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64} {Vc : Set U64} {vcpuOf : U64 → U64} {Ex : U64 → Prop}
variable {A : Type} (ar : machine.Arch A)

/-- **`CutOKG Ex` for the VM-fault local path at `VQT`** (module docstring). Premises: `vm_avoidW7`'s, `VcUF` [J],
`ExOKA Ex` [J]; `TabNoEA` [J] at the entry (in `VQT`). No [W]. -/
theorem vm_cutOKG (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLay : VmLayA K)
    {addr code : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s)
    (hVn : VcNone K Vc) (hTT : ∀ t, K.heap t = some .tcb → t ∈ T)
    (hvq : E2EVA.VcUF st K Vc vcpuOf (VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks)) (hXe : ExOKA Ex K) :
    CutOKG Ex K Vc vcpuOf (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
      (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
      ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf)
      (VQT K Vc vcpuOf Ex (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
        (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
        ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf)) where
  ds := fun s x hp hq hx => (vm_avoidW7 (Vc := Vc) (vcpuOf := vcpuOf) ar hA hK hU hLay hm hmA huf hVn hTT).ds
    s x hp hq.1.1 hx
  acc := fun s a r hp hq h hr =>
    vm_acc_cutE hA (hp : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
      (hq.1.1 : VcEnt K vcpuOf (L.mem s) (L.curW s)) (hq.1.2 : VcOut Vc (L.ksb s) (L.mem s)) hVn hTT hXe hq.2 h hr
  dec := by
    intro s a r hE hQ h hr s' r' hAlt h'
    have P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s := hE
    have hO' : VcOut Vc (L.ksb s) (L.mem s) := hQ.1.2
    change syscall.handle_vm_fault_local st ar s a addr code = ok r at h
    change syscall.handle_vm_fault_local st ar s' a addr code = ok r' at h'
    change syscall.handle_vm_fault_local (guard st (fun b => ¬ VEx K Vc vcpuOf Ex b) (fun _ => True)) ar s' a
      addr code = ok r'
    rw [nvP_eq]
    have hAlt' : Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' := hAlt
    have hr' : r.1 ≠ true := hr
    exact vm_decR hm hA (exOKA_rdCut hXe) P hVn hO' ⟨hAlt'.cpu, hAlt'.ksb, hAlt'.masks, hAlt'.read⟩ h hr' h'
  prog := IsProg.on (vm_isProg S addr code) _ _ _
  vqU := fun s b v hp hq hb ha =>
    ⟨hvq s b v hp hq.1.1 hq.1.2 hb ha,
      tabNoEA_wr (hp : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) hq.2 hb ha⟩

/-- **`vm_cutOKG` at the PTE words** of a rule-9 layout (`exOKA_pte`). Premises: `vm_cutOKG`'s, `RegionOKP` [J],
`KsNoEA` [J]. -/
theorem vm_cutOKP {Kp : OwnMapP.KLayoutP} (hKp : OwnMapP.RegionOKP Kp) (hks : KsNoEA (· ∈ Kp.ptes) Kp.toKLayout)
    (hA : P0.ArchTotal ar) (hK : RegionOK Kp.toKLayout) (hU : E2E.UserOK Kp.toKLayout) (hLay : VmLayA Kp.toKLayout)
    {addr code : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar Kp.toKLayout T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, Kp.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmPre st ar Kp.toKLayout T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ Kp.user → Aligned b →
      VmPre st ar Kp.toKLayout T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) Kp.toKLayout Locks (L.wr s b v) = VmRS (st := st) Kp.toKLayout Locks s ∧
        VmWS (st := st) Kp.toKLayout Locks (L.wr s b v) = VmWS (st := st) Kp.toKLayout Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s)
    (hTT : ∀ t, Kp.heap t = some .tcb → t ∈ T)
    (hvq : E2EVA.VcUF st Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (VmPre st ar Kp.toKLayout T Cs Ω U H Sg Rp Scs Nt Z Ac Locks))
    (hVn : VcNone Kp.toKLayout Kp.vcpus) :
    CutOKG (· ∈ Kp.ptes) Kp.toKLayout Kp.vcpus Kp.vcpuOf
      (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
        (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
        ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf)
      (VQT Kp.toKLayout Kp.vcpus Kp.vcpuOf (· ∈ Kp.ptes)
        (vm_localPath (T := T) (Cs := Cs) (Ω := Ω) (U := U) (H := H) (Sg := Sg) (Rp := Rp)
          (Scs := Scs) (Nt := Nt) (Z := Z) (Ac := Ac) (Locks := Locks) (m0 := m0)
          ar hA hK hU hLay (addr := addr) (code := code) hm hmA huf)) :=
  vm_cutOKG ar hA hK hU hLay hm hmA huf hVn hTT hvq (exOKA_pte hKp hks)

end path

end
end Fl4ProofsA64.P2.AvoidWA
