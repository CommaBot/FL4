/-
P1 (aarch64, gen 140): **the ASID-table words across an arm's exact footprint** (gen-140 ruling, item 1; shared by
every DF-family `ArmQ` top).

* **`tab_of_w`**: a step writing only words of a set `W` with no `AsW` word keeps the state block's base and
  every ASID-table entry word (the table words are aligned by `VrOK.al`).
* **`PoolOff.ofTab`**, **`PoolNamed.ofTab`**, **`PoolIdx.ofTab`**: the three pool facts across a step that keeps the
  base and the table words (and, for the last two, every `OS` word: `OSKeep`). `PoolW`'s fields are heap / slot-set
  facts except `ks`, which reads only the base (`RegionOffNodes.ksb`).
* **`DfW.notAsW`**: no word of MdbLiveX's cap-free decode frame `DfW` is an ASID-table word — TCB words and node
  words by `TabF`, `Sg` words by `VrOK.sg`, the low state-block words (`o < 224`) by `VrOK.ks` (the table sits at
  offsets `≥ 772352`); `DfW` has no SC and no endpoint words.
* **`ArmQI.ofW`** (the generic wrapper's core): `SysL ∧ SymL ∧ BlkOK` at the arm's end, a `W` footprint with no table
  word and `OSKeep` give `ArmQI` at the decode's own heap and slots (`VcCap` by `CapInv.keepO`).
* (gen 143) **`TabKeep.ofW`** (the shared MdbTabKeep frame from such a footprint; S1A gen 7's statement, moved here)
  and **`ArmQI.ofWK`** (`ArmQI ∧ TabKeep` from `ofW`'s hypotheses).

(gen 147, Architect 09:13Z, ruling (a)) **Same-heap export**: **`ArmQIAt.ofW`**, **`ArmQIAt.ofWK`** post MdbPoolA's
`ArmQIAt` (the same facts at the decode's own `(H, OS)`); each is the body of the name without `At`, moved, and that
name is now its `ArmQIAt.toQI` projection (statement unchanged).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbArmQR
import Fl4ProofsA64.P1.MdbLiveX
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64} {ia ie : Nat}

/-- **The table words across a footprint with no `AsW` word** (module docstring). -/
theorem tab_of_w {Ω Sg Scs Vc' Ub Pt : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub (L.ksb s) Pt) (w : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) (j : U64) :
    L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) := by
  rw [w.1]
  exact w.2.2 _ (hvr.al _ (Or.inr (asW_at _ j))) fun h => hW _ h (asW_at _ j)

section keep
variable {s s' : S} (hk : L.ksb s' = L.ksb s)
  (ht : ∀ j, L.mem s' (wa (L.ksb s') (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)))
include hk ht

/-- **`PoolOff` across kept table words** (module docstring). -/
theorem PoolOff.ofTab (h : PoolOff st H Cs OS s) : PoolOff st H Cs OS s' := fun j => by
  have h0 := h j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [ht j]
  refine (WP.spec_ok _).2 fun hne asid => ?_
  have w := (WP.spec_ok _).1 h0 hne asid
  exact ⟨w.al, w.om, w.sg, w.os, RegionOffNodes.ksb hk w.ks⟩

/-- **`PoolNamed` across kept table words and `OS` words.** -/
theorem PoolNamed.ofTab (k : OSKeep st OS s s') (h : PoolNamed st OS s) : PoolNamed st OS s' := fun j => by
  have h0 := h j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [ht j]
  refine (WP.spec_ok _).2 fun hne => ?_
  obtain ⟨y, hy, b, hcy⟩ := (WP.spec_ok _).1 h0 hne
  exact ⟨y, hy, b, by rw [k.capA hy]; exact hcy⟩

/-- **`PoolIdx` across kept table words and `OS` words** (`PoolIdx.of_frame`). -/
theorem PoolIdx.ofTab (k : OSKeep st OS s s') (h : PoolIdx st OS s) : PoolIdx st OS s' :=
  PoolIdx.of_frame hk (fun j => Or.inl (by have e := ht j; rw [hk] at e; exact e))
    (fun y hy p b hc => ⟨y, hy, by rw [← k.capA hy]; exact hc⟩) h

end keep

/-- **No `DfW` word is an ASID-table word** (module docstring). -/
theorem DfW.notAsW {Ko : Set Nat} {Vc' Ub Pt : Set U64} {s0 : S} (hH : HeapOK H) (F : TabF st H Cs OS s0)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub (L.ksb s0) Pt)
    (hN : ∀ c ∈ Cs, NodePlaced st H.tcbs s0 c) {b : U64}
    (h : DfW st H.tcbs Cs H.frame H.scBits Ko s0 b) : ¬ AsW (L.ksb s0) b := fun hb => by
  rcases h with (⟨y, hy, K, -, hK, -, -, e⟩ | ⟨c, hc, o, ho, -, e⟩ | h | ⟨c, hc, -⟩ | ⟨e0, he, -⟩) |
    ⟨o, -, hl, -, e⟩
  · exact F.tcb hH hy hK hb e.symm
  · exact F.node rfl hc (hN c hc) ho hb e.symm
  · exact hvr.sg b (Or.inr hb) h
  · exact absurd hc (Set.notMem_empty c)
  · exact absurd he (Set.notMem_empty e0)
  · exact hvr.ks b (Or.inr hb) o (by omega) e.symm

/-- (gen 147, ruling (a)) **`ArmQI.ofW` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here, `ArmQI.ofW`
its projection). -/
theorem ArmQIAt.ofW {Ω Sg Scs Vc' Ub Pt : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub (L.ksb s) Pt) (w : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) (k : OSKeep st OS s s')
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (hV : ArmVs st H OS Vc s s') : ArmQIAt st H Cs OS Vc ia ie s s' :=
  have ht := tab_of_w hvr w hW
  ⟨hS.1, hS.2, ⟨Ac', hb⟩, fun h => CapInv.keepO h k, PoolOff.ofTab w.1 ht, PoolNamed.ofTab w.1 ht k,
    fun _ => PoolIdx.ofTab w.1 ht k, fun _ _ h => CapInv.keepO h k, hV⟩

/-- **The generic wrapper's core** (module docstring): `ArmQI` at the decode's own heap and slots from the arm's
`SysL ∧ SymL`, its end `BlkOK`, and a footprint with no table word that keeps every `OS` word. -/
theorem ArmQI.ofW {Ω Sg Scs Vc' Ub Pt : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub (L.ksb s) Pt) (w : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) (k : OSKeep st OS s s')
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' :=
  have ht := tab_of_w hvr w hW
  ⟨H, OS, hS.1, hS.2, ⟨Ac', hb⟩, fun h => CapInv.keepO h k, PoolOff.ofTab w.1 ht, PoolNamed.ofTab w.1 ht k,
    fun _ => PoolIdx.ofTab w.1 ht k⟩

/-- **`TabKeep` from a footprint with no table word** (MdbArmTab's `tab_of_w`). -/
theorem TabKeep.ofW {Ω Sg Scs Vc' Ub' Pt' : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub' (L.ksb s) Pt') (w : WritesIn st s s' W) (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) :
    TabKeep st s s' :=
  ⟨w.1, tab_of_w hvr w hW⟩

/-- (gen 147, ruling (a)) **`ArmQI.ofWK` at the decode's own `(H, OS)`** (`ArmQIAt`; the body moved here, `ArmQI.ofWK`
its projection). -/
theorem ArmQIAt.ofWK {Ω Sg Scs Vc' Ub Pt : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub (L.ksb s) Pt) (w : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) (k : OSKeep st OS s s')
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (hV : ArmVs st H OS Vc s s') : ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' :=
  ⟨ArmQIAt.ofW hvr w hW k hS hb hV, TabKeep.ofW hvr w hW⟩

/-- (gen 143) **`ArmQI.ofW` with the table frame exported**: the same hypotheses give `ArmQI ∧ TabKeep`. -/
theorem ArmQI.ofWK {Ω Sg Scs Vc' Ub Pt : Set U64} {Z : U64 → Nat} {W : U64 → Prop} {Ac' : Set U64} {s s' : S}
    (hvr : VrOK Ω Sg Scs Z OS Vc' Ub (L.ksb s) Pt) (w : WritesIn st s s' W)
    (hW : ∀ b, W b → ¬ AsW (L.ksb s) b) (k : OSKeep st OS s s')
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQI st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' :=
  ⟨ArmQI.ofW hvr w hW k hS hb, TabKeep.ofW hvr w hW⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
