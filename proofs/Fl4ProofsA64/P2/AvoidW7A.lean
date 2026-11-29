/-
# P2 (AArch64 top, stage-2 prep): **the rule-7 read cut `rs7`, `VcOut`, and `AvoidW7`**

`AvoidW` (`P2/AvoidWA.lean`) cuts rule 8's lock words (`GRegA`) out of a path's read set and rule-7 / rule-8
words (`NcW`) out of its write set. A lift to P2-A64V's `ownV` (P2-A64E gen 3's integration note, x86_64's
`E2EVCutP.LocalPath.cutV` / `rsV`) also needs the **rule-7 lock words** cut out of the read set: every VCPU word
other than its binding word `TCB` (offset 0, the gate's), `V7A` (= `OwnMapV.InVcpu` ∧ `¬ VcpuGate`). Here:

* `V7A`, **`rs7`** (x86_64 `rsV`): the read set without rule-7 lock words; a lift uses `rs7 Vc (rsW K vcpuOf RS)`
  reads (`rs7_rsW`: no rule-7 and no rule-8 lock word) and `wsW K Vc vcpuOf WS` writes;
* **`VcOut`** [J] (the Architect's ruling of 21:47Z): no VCPU word is a kernel-state word or an ASID-pool word.
  Every region-`.none` word a local path reads is one of these: the kernel globals below 256, the IRQ state words
  (`ks + 224 + 8 irq`), the kernel root (`ks + 48`), the ASID table (`ks + 772352 ..< ks + 773376`), and the pool
  words of a nonzero table entry; all other read words lie in a region (node / tcb / slot / ntfn / obj / sc) and
  are no VCPU word by `VcNone`. Stated at a state (its `ksb` and memory), as an entry fact of each run (as
  `VcEnt`). Why it holds: P1's typed heap, a VCPU an object of it, disjoint from the kernel-state block and from
  every other object (an ASID pool). **Finding**: the form "no VCPU word is an `Ω` word" (gen-3 note) is false at
  P3's instantiation `Ω = H.omega`: `Heap.omega` holds the words of every `.other` object (`P1/QueueHeap.lean`),
  VCPUs among them; `VcOut` names the two classes of `Ω` words a path reads instead;
* **`AvoidW7`**: `AvoidW` with the read cut `rs7 ∘ rsW`, its `acc` taking `VcOut` at the entry too.

Premises: `VcOut` [J] (an entry fact), with `AvoidWA`'s `VcNone` [J] / `VcEnt`.
-/
import Fl4ProofsA64.P2.AvoidWA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.AvoidWA
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2
open Fl4Proofs.P2.Serial (Owner ClsOwner)
open Fl4ProofsA64.P2.OwnMap
open Fl4ProofsA64.P2.PathObl

noncomputable section
open Classical

/-! ## Rule 7's lock words and the read cut -/

/-- A rule-7 lock word: a word of a VCPU object other than its binding word `TCB` (offset 0), owned by
`lock v` under `ownV` (P2-A64V's `InVcpu K v b ∧ ¬ VcpuGate (b.val - v.val)`). -/
def V7A (Vc : Set U64) (b : U64) : Prop := ∃ v ∈ Vc, InW v 4096 b ∧ b.val - v.val ≠ 0

/-- **The rule-7 read cut** (x86_64 `E2EVTop.rsV`): `R` without rule-7 lock words. -/
def rs7 (Vc : Set U64) (R : U64 → Prop) (x : U64) : Prop := R x ∧ ¬ V7A Vc x

/-- A word of the cut read set `rs7 Vc (rsW K vcpuOf R)` is `R`'s, no rule-8 lock word and no rule-7 lock word. -/
theorem rs7_rsW {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64} {R : U64 → Prop} {x : U64} :
    rs7 Vc (rsW K vcpuOf R) x ↔ R x ∧ ¬ GRegA K vcpuOf x ∧ ¬ V7A Vc x :=
  ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **`VcOut`** [J] (module docstring; the Architect's ruling of 21:47Z): at a state with kernel-state base `ksb`
and memory `m`, no VCPU word is a word of the kernel-state block below the ASID table's end (`ks + 773376`), nor a
pool word of a nonzero ASID-table entry. -/
structure VcOut (Vc : Set U64) (ksb : U64) (m : U64 → U64) : Prop where
  /-- [J] the kernel-state block's words (globals, IRQ state, kernel root, ASID table). -/
  ks : ∀ o : U64, o.val < 773376 → ¬ InVcA Vc (core.num.U64.wrapping_add ksb o)
  /-- [J] the pool words `set_vm_root` may read. -/
  pool : ∀ hi : U64, hi.val < 128 → m (atAF ksb hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
    ¬ InVcA Vc (peAF (m (atAF ksb hi)) lo)

section path
variable {cls : U64 → U64 → U64} {ko : U64 → ClsOwner U64} {User : U64 → Prop}

/-- `VcOut` at an entry state of the path `P`. -/
def VcOutQ (Vc : Set U64) {own : (U64 → U64) → U64 → Owner U64 U64} (P : E2E.LocalPath own cls ko User)
    (s : P.S) : Prop :=
  VcOut Vc (P.L.ksb s) (P.L.mem s)

/-- **`AvoidW7`**: `AvoidW` with the rule-7 read cut. From an entry state satisfying `Pre`, `VcEnt` and `VcOut`, an
accepted run of the path is the same run on the store guarded to `rs7 Vc (rsW K vcpuOf RS)` /
`wsW K Vc vcpuOf WS` (it reads no rule-7 / rule-8 lock word and writes no rule-7 / rule-8 word), and a declined
run's `DecSet` holds no rule-7 / rule-8 word. -/
structure AvoidW7 (K : KLayout) (Vc : Set U64) (vcpuOf : U64 → U64) (P : E2E.LocalPath (own K) cls ko User) :
    Prop where
  acc : ∀ s a r, P.Pre s → VcQ K vcpuOf P s → VcOutQ Vc P s → P.F P.ar P.st s a = ok r → P.Acc r.1 →
    P.F P.ar (guard P.st (rs7 Vc (rsW K vcpuOf (P.RS s))) (wsW K Vc vcpuOf (P.WS s))) s a = ok r
  ds : ∀ s x, P.Pre s → VcQ K vcpuOf P s → P.DS s x → NcW K Vc vcpuOf x

end path

/-! ## Words that are no rule-7 lock word -/

section words
variable {K : KLayout} {Vc : Set U64} {vcpuOf : U64 → U64}

theorem n7_of_nvc {b : U64} (h : ¬ InVcA Vc b) : ¬ V7A Vc b := fun ⟨v, hv, hb, _⟩ => h ⟨v, hv, hb⟩

theorem nvc_of_ne (hVn : VcNone K Vc) {b : U64} (h : region K b ≠ .none) : ¬ InVcA Vc b :=
  fun ⟨v, hv, hb⟩ => h (hVn v hv b hb)

/-- A word of a region other than `.none` is no rule-7 lock word (`VcNone`). -/
theorem n7_of_ne (hVn : VcNone K Vc) {b : U64} (h : region K b ≠ .none) : ¬ V7A Vc b :=
  n7_of_nvc (nvc_of_ne hVn h)

theorem n7_of_ncW {b : U64} (h : NcW K Vc vcpuOf b) : ¬ V7A Vc b := n7_of_nvc h.2

theorem atAF_off {hi : U64} (h : hi.val < 128) :
    (core.num.U64.wrapping_add 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val < 773376 := by
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  omega

/-- A kernel-state word is no rule-7 lock word. -/
theorem VcOut.n7 {ksb : U64} {m : U64 → U64} (h : VcOut Vc ksb m) {o : U64} (ho : o.val < 773376) :
    ¬ V7A Vc (core.num.U64.wrapping_add ksb o) :=
  n7_of_nvc (h.ks o ho)

/-- An ASID-table word is no rule-7 lock word. -/
theorem VcOut.n7at {ksb : U64} {m : U64 → U64} (h : VcOut Vc ksb m) {hi : U64} (hhi : hi.val < 128) :
    ¬ V7A Vc (atAF ksb hi) :=
  h.n7 (atAF_off hhi)

/-- An ASID-pool word is no rule-7 lock word. -/
theorem VcOut.n7pool {ksb : U64} {m : U64 → U64} (h : VcOut Vc ksb m) {hi : U64} (hhi : hi.val < 128)
    (hne : m (atAF ksb hi) ≠ 0#u64) {lo : U64} (hlo : lo.val < 512) :
    ¬ V7A Vc (peAF (m (atAF ksb hi)) lo) :=
  n7_of_nvc (h.pool hi hhi hne lo hlo)

/-- The IRQ state word of an interrupt below `irqn::MAX + 1` is a kernel-state word below `ks + 773376`. -/
theorem state_off_lt {irq i : U64} (hb : irq.val < 5376) (h : interrupt.state_off irq = ok i) :
    i.val < 773376 := by
  obtain ⟨i', hi', hiv⟩ : ∃ i, interrupt.state_off irq = ok i ∧ i.val = 224 + 8 * irq.val := by
    unfold interrupt.state_off
    simp only [lift, bind_ok]
    rw [eq_of_spec_fd layout.ks.IRQ_STATE.spec]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits,
      UScalar.size]
    try omega
  obtain rfl := ok_inj_ff (h.symm.trans hi')
  omega

end words

end
end Fl4ProofsA64.P2.AvoidWA
