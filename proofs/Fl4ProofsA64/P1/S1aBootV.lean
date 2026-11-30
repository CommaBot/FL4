/-
P1 (aarch64, A64-S1A gen 7): **`VcOK` / `VcTy` of the boot column at a nonempty `Ub`** (Architect ruling for gen 7,
item 3: S1aBootU's column completed for A64-Boot gen 3's `w1`; `Vc = ∅` at boot).

S1aBootU's `BootItemsU.column` still gave `VcOK` / `VcTy` at `Vc = Ub = ∅`. At the root task's `Ub` the only
non-vacuous fields are `VcOK.ubos` (no user word in an `OS` slot) and `VcTy.usr` (`UsrW` at each user word); the
`Vc` fields stay vacuous, `bnd` / `run` are the boot zero words (item 8), `buf` is vacuous since every `RUN_VCPU` word
is zero. Both come from where a user word lies (`UbFr`: in a non-device frame cap's object, an `other` object of `H`
by `FrameOK`) and from MdbFrOff's `FrOff` (that object is off every `OS` slot, off the nodes of `Cs` and off the
globals):

* **`UbFr.offOS`**: `VcOK.ubos`, from `UbFr` and `FrOff`.
* **`UbFr.usrW`**: `UsrW` at every `Ub` word, from `HeapOK`, `FrameOK`, `UbFr`, `FrOff`, aligned `Ub` and the block
  not wrapping (`hkw`, as `VrOK.bootU`): off the TCBs, endpoints, notifications and SCs by heap disjointness with the
  frame object, off the nodes and the globals by `FrOff`'s `RegOffK`, off `H.frame` by `UbFr.omega`.
* **`VcOK.bootU`**, **`VcTy.bootU`** (the `Ub` versions of S1aBoot's `VcOK.boot` / `VcTy.boot`) and
  **`BootItemsU.columnV`**: both at `Vc = ∅` and `Ub`, from a `BootItemsU` list.

Boot hypotheses (column style, as `HeapOK` / `FrameOK` in `BootItemsU.column`): `FrOff st Cs OS (L.ksb s) s` (the
`SysL.fo` field at the boot state), aligned `Ub`, `hkw`. S1aBoot's, S1aBootG's and S1aBootU's statements are unchanged.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aBootU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Ub : Set U64} {s : S}

/-- **`VcOK.ubos` at boot**: a user word lies in a frame object, which `FrOff` puts off every `OS` slot. -/
theorem UbFr.offOS (hU : UbFr st OS Ub s) (hfo : FrOff st Cs OS (L.ksb s) s) : ∀ b ∈ Ub, ¬ InOS OS b := by
  rintro b hb ⟨y', hy', g1, g2⟩
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hU b hb
  rcases (hfo y hy ptr size rights x1 x2 x3 x4 hc bits hbits).1 y' hy' with g | g <;> omega

/-- **`UsrW` at every user word at boot** (module docstring). -/
theorem UbFr.usrW (hH : HeapOK H) (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s)
    (hfo : FrOff st Cs OS (L.ksb s) s) (hal : ∀ b ∈ Ub, Aligned b) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    ∀ b ∈ Ub, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := by
  intro b hb
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hU b hb
  have hq : H ptr = some (.other bits.val) := hF y hy ptr size rights x1 x2 x3 x4 hc bits hbits
  have hrk := (hfo y hy ptr size rights x1 x2 x3 x4 hc bits hbits).2
  have off : ∀ q k, H q = some k → (∀ z, k ≠ .other z) →
      q.val + 2 ^ k.bits ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ q.val := fun q k hk hn => by
    have e : q ≠ ptr := by
      rintro rfl
      rw [hq] at hk
      exact hn _ (Option.some.inj hk).symm
    have g := hH.disj q k ptr _ hk hq e
    rwa [show (HKind.other bits.val).bits = bits.val from rfl] at g
  have hb8 : b.val % 8 = 0 := hal b hb
  refine ⟨⟨hal b hb, fun t ht => ?_, fun c hc => ?_⟩, fun e he => ?_, (UbFr.omega hH hF hU hal b hb).2,
    fun o ho _ => ?_, fun c hc => ?_⟩
  · have g := off t .tcb ht (fun z h => by cases h)
    rw [show HKind.tcb.bits = 12 from rfl] at g
    rw [show (2 : Nat) ^ 12 = 4096 by norm_num] at g ⊢
    omega
  · have g := hrk.1 c hc
    simp only [LawfulStore.nodeBase]
    omega
  · rcases he with he | he
    · have g := off e _ he (fun z h => by cases h)
      have al := hH.align e _ he
      rw [show HKind.ep.bits = 4 from rfl, show (2 : Nat) ^ 4 = 16 by norm_num] at g al
      omega
    · have g := off e _ he (fun z h => by cases h)
      have al := hH.align e _ he
      rw [show HKind.ntfn.bits = 6 from rfl, show (2 : Nat) ^ 6 = 64 by norm_num] at g al
      omega
  · intro e
    have hv : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := wadd_val (by omega)
    rw [e] at hv
    rcases hrk.2 with g | g <;> omega
  · obtain ⟨z, hz⟩ := hc
    rintro ⟨g1, g2⟩
    rw [Heap.scBits_eq hz] at g2
    have g := off c _ hz (fun z' h => by cases h)
    rw [show (HKind.sc z).bits = z from rfl] at g
    omega

/-- **Boot: `VcOK`** with no VCPUs at the root task's `Ub` (`ubos` the only non-vacuous new field). -/
theorem VcOK.bootU {T Scs : Set U64} {Z : U64 → Nat} (hb : ∀ t ∈ T, sbWordA t ∈ OS)
    (hos : ∀ b ∈ Ub, ¬ InOS OS b) : VcOK T Scs Z OS ∅ Ub :=
  ⟨fun _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim, fun _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim, hos,
    fun _ _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim, hb, fun _ h => h.elim, fun _ h => h.elim⟩

/-- **Boot: `VcTy`** with no VCPUs at the root task's `Ub` (`usr` the only non-vacuous new field). -/
theorem VcTy.bootU {T Ω Sg Scs : Set U64} {Z : U64 → Nat}
    (hbnd : ∀ t ∈ T, L.mem s (wa t 3664#u64) = 0#u64) (hrun : ∀ t ∈ T, L.mem s (runVcpuA t) = 0#u64)
    (husr : ∀ b ∈ Ub, UsrW st T Cs H Sg Scs Z s b) : VcTy st T Cs Ω H Sg Scs Z ∅ Ub s :=
  ⟨fun _ h => h.elim, fun t ht => Or.inl (hbnd t ht), fun t ht => Or.inl (hrun t ht), husr,
    fun t ht hne => absurd (hrun t ht) hne, fun _ hw => by obtain ⟨_, h, _⟩ := hw; exact h.elim⟩

/-- **The boot column's `VcOK` / `VcTy` at `Ub`** (module docstring). -/
theorem BootItemsU.columnV {Tb Pt : Set U64} {Lv : U64 → Nat} {P : capability.Cap → Prop}
    (B : BootItemsU st H Cs OS Ub Tb Pt Lv P s) (hH : HeapOK H) (hF : FrameOK st H OS s)
    (hfo : FrOff st Cs OS (L.ksb s) s) (hal : ∀ b ∈ Ub, Aligned b) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    VcOK H.tcbs H.scs H.scBits OS ∅ Ub ∧ VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits ∅ Ub s :=
  ⟨VcOK.bootU B.sb (UbFr.offOS B.uf hfo),
    VcTy.bootU (fun t ht => (B.vw t ht).1) (fun t ht => (B.vw t ht).2) (UbFr.usrW hH hF B.uf hfo hal hkw)⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
