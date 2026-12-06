/-
P3 (aarch64, A64 Stage 7, line S1-C, E3): **`unmap_page_table` zeroes the slot that a walk slot names** — the Rust-side
fact the S1 arm needs to derive `hno` (no reachable valid descriptor names the unmapped table afterwards) from
`VsUniqA.s1` + `inj1`, with no [J] premise (the T2 arm's `PtUniqT2A`).

* `ActiveAsidRootA.functional`: an ASID has one root word.
* **`unmap_page_table_hitA`**: at a Stage-1 root whose walk of `va` reaches a reachable valid descriptor `w` naming `pt`
  (`WalkSlotA`, `S1EntryA`), FL4's `unmap_page_table` is exactly `ok (L.wr s w 0, ·)`: the walk finds `w` first (a `none`
  run is excluded by `lf_hitA`, the completeness of l4v's lookup) and the forest property `inj1` identifies the found
  slot with `w`. The prologue is `unmap_page_tableA`'s.

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsWalkHitS1A
import Fl4ProofsA64.P3.VsUnmapA
import Fl4ProofsA64.P3.VsUniqA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section vs
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y : Set U64} {σ : Fl4SpecA64.State Unit}

/-- **An active tag-0 root word is l4v's `vspace_for_asid`** (the converse of `activeAsidRootA_of_vspaceForAsid`). -/
theorem vspaceForAsid_of_activeA {mem : U64 → U64} {ksb : U64} (R : VsRelA Pp Tb Lv X Y mem ksb σ)
    {asid raw : U64} (h16 : asid.val < 65536) (hact : ActiveAsidRootA mem ksb Pp asid raw) :
    Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some (specPtr (untagA raw)) := by
  obtain ⟨hi, lo, hhi, hlo, ha, pool, hP, hpne, htab, hw, hrne⟩ := hact
  have hdiv : asid.val / 512 = hi.val := by omega
  have hmod : asid.val % 512 = lo.val := by omega
  have hne : asid.val ≠ 0 := by
    intro h0
    have hi0 : hi = 0#u64 := UScalar.eq_of_val_eq (by show hi.val = 0; omega)
    have lo0 : lo = 0#u64 := UScalar.eq_of_val_eq (by show lo.val = 0; omega)
    subst hi0 lo0
    apply hrne
    rw [← hw, ← htab]
    exact R.asid0 (by rw [htab]; exact hpne)
  have hpos : 0 < BitVec.ofNat 16 asid.val := by
    rw [BitVec.lt_def]
    simp [BitVec.toNat_ofNat]
    omega
  rw [vspaceForAsid_posA hpos]
  have htabR := R.table hi hhi
  rw [htab, optPtrA_ne hpne] at htabR
  obtain ⟨f0, hkh0, hf0⟩ := R.pool pool hP
  have hloR := hf0 ⟨hpne, hi, hhi, htab⟩ lo hlo
  rw [hw, poolEntA_ne hrne] at hloR
  have ht : σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 asid.val)) =
      some (specPtr pool) := by
    rw [asidHi_eqA h16, hdiv]; exact htabR
  rw [specVsA_eqA ht hkh0, asidLo_eqA h16, hmod, hloR]
  rfl

end vs

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

set_option maxHeartbeats 8000000 in
/-- **`unmap_page_table` zeroes the walk slot that names the table** (module docstring). -/
theorem unmap_page_table_hitA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (F : VsForestA Pp Tb X Y T2 Sh2 (L.mem s) (L.ksb s) σ)
    (hK : Aligned (L.ksb s))
    (hT : ∀ p ∈ Tb, ∀ i : U64, i.val < 512 → ¬ AsW (L.ksb s) (peAF p i))
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hS1 : ∀ r, Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = some r →
      Fl4SpecA64.rootKindAt σ r = .stage1)
    (vaddr pt : U64) {raw w : U64} (hact : ActiveAsidRootA (L.mem s) (L.ksb s) Pp asid raw) (htag : tagA raw = 0)
    (W : WalkSlotA (S1TabA Tb Y) (L.mem s) vaddr raw 39 512 w) (hS : S1EntryA Pp Tb Y (L.mem s) (L.ksb s) w)
    (hv : (L.mem s w &&& 3#u64) = 3#u64) (hd : dTabA (L.mem s w) = pt) :
    vspace.unmap_page_table st ar s a asid vaddr pt = (do
      let a1 ← ar.invalidate_asid a asid
      ok (L.wr s w 0#u64, a1)) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  have hvr := vspaceForAsid_of_activeA R h16 hact
  rw [untagA_of htag] at hvr
  unfold vspace.unmap_page_table
  rw [hr, bind_ok]
  rcases r with w0 | e
  · obtain ⟨ht0, hwT, hw0, hvs⟩ := raw_s1A R hX hS1 hrel
    have hreachW := vsReachA_of_vspaceForAsid R hX hwT hvs
    have hww : w0 = raw := specPtr_inj (Option.some.inj (hvs.symm.trans hvr))
    subst hww
    have hu : w0 &&& 3#u64 = 0#u64 := (tag_iffA w0).2 ht0
    have hn : (~~~ (3#u64 : U64)) = 18446744073709551612#u64 := by decide
    have hroot : (w0 &&& 18446744073709551612#u64) = w0 := untagA_of ht0
    have h01 : ¬ (0#u64 : U64) = 1#u64 := by decide
    have h02 : ¬ (0#u64 : U64) = 2#u64 := by decide
    simp only [lift, bind_ok, rtag, rs2, rhigh, hu, hn, hroot, h01, h02, ↓reduceIte]
    obtain ⟨fd, hfd, hpost⟩ := spec_ex_fd (pt_lookup_from_levelA R hwT hw0 hreachW vaddr pt)
    show Std.bind (vspace.unmap_page_table_loop st s vaddr pt w0 vspace.TOP_LEVEL_SHIFT 0#u64) _ = _
    rw [hfd, bind_ok]
    cases fd with
    | none =>
      exfalso
      obtain ⟨x, hx⟩ := lf_hitA R vaddr pt W rfl hwT hreachW (by rw [hw0]) hS hv hd
      rw [hw0] at hx
      have hlk : (Fl4SpecA64.ptLookupFromLevel (Z := Unit) Fl4SpecA64.maxPtLevel (specPtr w0) vaddr.bv
          (specPtr pt)).run σ = (Fl4SpecA64.ptLookupFromLevelN (Z := Unit) (3 - 0) (lvA (3 - 0)) (specPtr w0)
            vaddr.bv (specPtr pt)).run σ := by
        unfold Fl4SpecA64.ptLookupFromLevel; rw [maxPtLevel_eqA]; rfl
      unfold LfPostA at hpost
      rw [hlk, hx] at hpost
      have hset : ({(Except.ok x, σ)} :
            Set (Except Fl4SpecA64.LookupFailure (Fl4SpecA64.Word × Fl4SpecA64.VmLevel) × Fl4SpecA64.State Unit)) =
          {(Except.error Fl4SpecA64.LookupFailure.invalidRoot, σ)} := congrArg Prod.fst hpost
      have hm : ((Except.ok x : Except Fl4SpecA64.LookupFailure (Fl4SpecA64.Word × Fl4SpecA64.VmLevel)), σ) ∈
          ({(Except.error Fl4SpecA64.LookupFailure.invalidRoot, σ)} :
            Set (Except Fl4SpecA64.LookupFailure (Fl4SpecA64.Word × Fl4SpecA64.VmLevel) × Fl4SpecA64.State Unit)) := by
        rw [← hset]; exact Set.mem_singleton _
      simp at hm
    | some slot =>
      obtain ⟨p, hp, l, hl0, hl3, hlv, ⟨sh, hshv, hsl⟩, hdslot, -, hreachp, hvslot⟩ := hpost
      have hidx := idxA_lt vaddr sh
      have hsl' : slot = peAF p (idxA vaddr sh) := hsl
      have hwslot : w = slot := by
        obtain ⟨tag, sh0, htg, hpath⟩ := hreachp
        have hsh0 : sh0 = 39 - 9 * Lv p := by
          rcases (R.path_props hpath).2 with ⟨-, -, h⟩ | ⟨-, -, y, hy, -, hq⟩
          · exact h
          · exact absurd (hq ▸ hp) (R.ytb y hy)
        have hlt : Lv p < 3 := by omega
        have hv' : (L.mem s (peAF p (idxA vaddr sh)) &&& 3#u64) = 3#u64 := by rw [← hsl']; exact hvslot
        have hdS : dTabA (L.mem s (peAF p (idxA vaddr sh))) ∈ Tb := R.child_tb hpath (Or.inl hp) (by omega) hidx hv'
        obtain ⟨tag', sh', τ, i', hp', hτ, h12', hi', hwe⟩ := hS
        have heq := F.inj1 tag tag' sh0 sh' p τ (idxA vaddr sh) i' hpath (Or.inl hp) (by omega) hidx hv' hp' hτ h12' hi'
          (by rw [hwe] at hv; exact hv)
          (by rw [← hsl', hdslot, ← hd, hwe]) hdS
        rw [hsl', heq, ← hwe]
      subst hwslot
      have hwr := (write_clearPteA R hp hidx (hT p hp _ hidx) hK).1
      rw [← hsl] at hwr
      try dsimp only
      rw [hwr, bind_ok]
  · exfalso
    change Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none at hrel
    rw [hvr] at hrel
    cases hrel

end

end

end Fl4ProofsA64.P3
