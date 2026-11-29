/-
P1 (aarch64, gen 61): **`ValidUntypedA ∧ UtZeroA` through `empty_slot` and the deletion tops**, and **the kernel
state block off the RAM untypeds** (`KsOffA`, the fact the node-word case hypotheses come from).

* **`KsOffA st Cs OS s`**: every RAM `Untyped p b _ false` cap of `OS` has its region `[p, p + 2^b)` off the kernel
  state block and every core's node (`RegionOffNodes`, P3's "kernel memory is never untyped memory"; l4v
  Invariants_AI `valid_global_refs` / `kernel_window`: no cap's range covers the kernel's global data; FL4: the
  boot hands out RAM untypeds only outside the kernel image, whose statics hold `KS` and the nodes —
  fl4-kernel-aarch64/src/lib.rs, boot.rs; device untypeds may cover the image since FL4#34, hence RAM only, as
  `ValidUntypedA`). Boot `KsOffA.empty`; transfer **`KsOffA.of_ub`** (any step whose cap map is `UBm` and which keeps
  `ksb`: a RAM untyped after comes from a RAM untyped of the same region). Uses: **`KsOffA.ks`** (a word of the state
  block, offset `< 223488`) and **`KsOffA.node`** (a node word) are `NodeOffA` (off every RAM free part).
* **`cdt.empty_slot.uz`**: `empty_slot` keeps `UtZeroA` — its writes are cap-slot words (`cdt.empty_slot.gw`, off the
  free parts by `capw_off`) and `post_cap_deletion`'s, given off the free parts (`hPf`; the IRQ state words are
  `KsOffA.ks` words), its cap map `cdt.empty_slot.ubm` (MdbVUZ).
* **The deletion tops.** `finalise_cap` has no write frame of its own here. Gen 61 used the cumulative frame `JV`
  carries from the decode start (`Cur0W s0` words) with the case hypothesis "every `Cur0W s0` word is `NodeOffA`",
  whose `UserW` part is unsatisfiable when a RAM untyped has free space (MdbFw's `UserW.free`). **Gen 63**: the loop
  carries, besides the cap map from the deletion's start (`Q := UBm st OS s`), MdbNH's `NHK s` field (only heap and
  kernel words `HW` written since the start, `LoopMZ.nhQ`), and at the end `ValidUntypedA` follows by `of_ub` and
  `UtZeroA` by MdbNH's `UtZeroA.ofNH`, given **`hFw`: every `HW` word at the start's `ks` base is `NodeOffA` at the
  start** (no `UserW` part; discharged from the carried heap facts by MdbNHO's `HW.off`). (Gen 94, Rule-3 cleanup:
  the six tops `…VZ` — `(MdbST ∧ UtRev) ∧ ValidUntypedA Hv ∧ UtZeroA` before ⇒ after — removed, superseded by the
  `SysZ` / `SysL` deletion tops, no users; `UtZeroA.ofJV` kept.)

No named premise. New case hypotheses: `hFw` (above), `hPf` (`empty_slot.uz`).
-/
import Fl4ProofsA64.P1.MdbNH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## The kernel state block off the RAM untypeds -/

/-- **Every RAM untyped region misses the kernel state block and the nodes** (module docstring). -/
def KsOffA (st : machine.Store S) [L : LawfulStore st] (Cs OS : Set U64) (s : S) : Prop :=
  ∀ u ∈ OS, ∀ p b i, capA st s u = .Untyped p b i false → RegionOffNodes st Cs s p.val (p.val + 2 ^ b.val)

/-- **Boot**: null `OS` slots. -/
theorem KsOffA.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : KsOffA st Cs OS s :=
  fun u hu p b i hc => by rw [h u hu] at hc; cases hc

/-- **Transfer** along a cap map keeping the state block. -/
theorem KsOffA.of_ub {s s' : S} (h : KsOffA st Cs OS s) (hk : L.ksb s' = L.ksb s) (hc : UBm st OS s s') :
    KsOffA st Cs OS s' := by
  intro u hu p b i hcu
  obtain ⟨y0, hy0, hb⟩ := hc u hu
  obtain ⟨i0, hc0, -⟩ := hb p b i hcu
  have g := h y0 hy0 p b i0 hc0
  unfold RegionOffNodes LawfulStore.nodeBase at g ⊢
  rw [hk]; exact g

/-- **A word of the kernel state block lies off every RAM free part.** -/
theorem KsOffA.ks {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (h : KsOffA st Cs OS s) (q : SchedQueuesInvX st T Cs Ω H X s Q Rq) {o : U64} (ho : o.val < 223488) :
    NodeOffA st OS s (wa (L.ksb s) o) := by
  intro u hu p b i hc
  have g := (h u hu p b i hc).2
  rw [ks_val q ho]
  rcases g with g | g
  · left; omega
  · right; omega

/-- **A node word lies off every RAM free part.** -/
theorem KsOffA.node {s : S} (h : KsOffA st Cs OS s) {c off : U64} (hc : c ∈ Cs) (hN : NodePlaced st T s c)
    (ho : off.val < 4288) : NodeOffA st OS s (L.nodeAt s c off) := by
  intro u hu p b i hcu
  have g := (h u hu p b i hcu).1 c hc
  rw [nodeAt_val hN ho]
  rcases g with g | g
  · left; omega
  · right; omega

/-! ## `empty_slot` -/

section emp
variable {A : Type _} {ar : machine.Arch A}

/-- **`empty_slot` keeps `UtZeroA`** (module docstring). -/
theorem cdt.empty_slot.uz (hH : HeapOK H) (hO : OSOK H.tcbs H.omega Sg OS) {s : S}
    (hT : SlotTy st H.tcbs H.omega Sg H Rp Nt OS s) (hS : MdbS st OS s) (h : UtZeroA st OS s)
    (hV : ValidUntypedA st H OS s) {a : A} {x : U64} (hx : x ∈ OS) {cl : capability.Cap} {Pw : U64 → Prop}
    (hpw : ∀ b, Pw b → ¬ InOS OS b)
    (hpcd : ∀ (s1 : S) (a1 : A), L.ksb s1 = L.ksb s →
      objects.post_cap_deletion st ar s1 a1 cl ⦃ r => WritesIn st s1 r.1 Pw ⦄)
    (hPf : ∀ b, Pw b → NodeOffA st OS s b) :
    cdt.empty_slot st ar s a x cl ⦃ r => UtZeroA st OS r.1 ⦄ :=
  WP.spec_mono (WP.spec_and (cdt.empty_slot.gw hO hT hx hpcd fun y hy b h1 h2 hb => hpw b hb ⟨y, hy, h1, h2⟩)
    (cdt.empty_slot.ubm hO hS hx hpw hpcd)) fun _ ⟨⟨w, _, _⟩, u⟩ =>
    h.writes w (fun y0 hy0 p b i hc w' hw' =>
      hw'.elim (fun e => capw_off hH hV hy0 hc e) (fun e => hPf w' e y0 hy0 p b i hc)) u

end emp

/-! ## The deletion tops -/

/-- Two frames from one base state give the frame between the two states. -/
theorem WritesIn.base {s0 s s' : S} {F : U64 → Prop} (h1 : WritesIn st s0 s F) (h2 : WritesIn st s0 s' F) :
    WritesIn st s s' F :=
  ⟨h2.1.trans h1.1.symm, h2.2.1.trans h1.2.1.symm, fun b ha hb => (h2.2.2 b ha hb).trans (h1.2.2 b ha hb).symm⟩

/-- **`UtZeroA` from one `JV` state to a later one**: the cumulative frame and the cap map (module docstring). -/
theorem UtZeroA.ofJV {Vc Ub : Set U64} {s0 s s' : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (h' : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s') (hz : UtZeroA st OS s)
    (hFw : ∀ b, Cur0W st T Cs Ω H Sg Scs Z s0 b → NodeOffA st OS s b) (u : UBm st OS s s') : UtZeroA st OS s' :=
  hz.writes (WritesIn.base (Cur0R.fr h.1.1) (Cur0R.fr h'.1.1))
    (fun y0 hy0 p b i hc w hw => hFw w hw y0 hy0 p b i hc) u

end ST
end R
end W7

end

end Fl4ProofsA64.P1
