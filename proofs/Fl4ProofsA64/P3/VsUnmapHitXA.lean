/-
P3 (aarch64, A64 Stage 7, line S1-C, E5): **`unmap_page_table` at a high-window root zeroes the walk slot that names
the table** — the high-window twin of `P3/VsUnmapHitS1A`, the fact the FL4-root arm (`ptUnmapXA`) needs to shrink
`S1` before the cap write with no [J] premise.

* **`unmap_pt_loop_hitA`**: FL4's `unmap_page_table_loop`, started at a reachable table of the Stage-1 / window
  forest on the walk of `va` that reaches a reachable valid descriptor `w` naming `pt`, returns `some w` (the forest
  property `inj1` identifies the first table descriptor the loop meets with `w`; the walk excludes a `none` run).
* **`unmap_page_table_hitXA`**: at an active `ROOT_HIGH` window, `unmap_page_table` is exactly
  `ok (L.wr s w 0, ·)` after `invalidate_high_vspace`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.ExtVsTopA
import Fl4ProofsA64.P3.VsUnmapHitS1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb : Set U64} {Lv : U64 → Nat} {X Y T2 : Set U64} {Sh2 : U64 → Nat} {σ : Fl4SpecA64.State Unit}

/-- A reachable table whose entry is a reachable descriptor `peAF t i` is at a shift above 12. -/
theorem vsPath_here_gtA {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) {tag : U64} {sh : Nat} {t i : U64}
    (hpath : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag sh t) (ht : S1TabA Tb Y t) (hi : i.val < 512)
    (hS : S1EntryA Pp Tb Y (L.mem s) (L.ksb s) (peAF t i)) : 12 < sh := by
  obtain ⟨tag', sh', τ, i', hp', hτ, h12', hi', hwe⟩ := hS
  have hτt := (peAF_injA_s (S1TabA.mod4k R hτ) (S1TabA.mod4k R ht) hi' hi hwe.symm).1
  subst hτt
  have p1 := (R.path_props hpath).2
  have p2 := (R.path_props hp').2
  rcases p1 with ⟨ht1, -, e1⟩ | ⟨-, e1, y1, hy1, -, hq1⟩ <;>
    rcases p2 with ⟨ht2, -, e2⟩ | ⟨-, e2, y2, hy2, -, hq2⟩
  · omega
  · exact absurd (hq2 ▸ ht1) (R.ytb y2 hy2)
  · exact absurd (hq1 ▸ ht2) (R.ytb y1 hy1)
  · omega

set_option maxHeartbeats 8000000 in
/-- **`unmap_page_table_loop` finds the walk slot that names the table** (module docstring). -/
theorem unmap_pt_loop_hitA {s : S} (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (F : VsForestA Pp Tb X Y T2 Sh2 (L.mem s) (L.ksb s) σ) (va pt : U64) (hpt : pt ∈ Tb) {w : U64}
    (hS : S1EntryA Pp Tb Y (L.mem s) (L.ksb s) w) (hv : (L.mem s w &&& 3#u64) = 3#u64)
    (hd : dTabA (L.mem s w) = pt) (table shift level : U64) {tag : U64}
    (hl3 : level.val ≤ 3) (hsh : shift.val = 12 + 9 * (3 - level.val))
    (hpath : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag shift.val table) (htb : S1TabA Tb Y table)
    (W : WalkSlotA (S1TabA Tb Y) (L.mem s) va table shift.val 512 w) :
    vspace.unmap_page_table_loop st s va pt table shift level ⦃ r => r = some w ⦄ := by
  unfold vspace.unmap_page_table_loop
  apply loop.spec_decr_nat (measure := fun x => 3 - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ 3 ∧ x.2.1.val = 12 + 9 * (3 - x.2.2.val) ∧
      ∃ tag : U64, VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag x.2.1.val x.1 ∧ S1TabA Tb Y x.1 ∧
        WalkSlotA (S1TabA Tb Y) (L.mem s) va x.1 x.2.1.val 512 w)
  · rintro ⟨tb, sh, lv⟩ ⟨hl3, hsh, tag, hpath, htb, W⟩
    simp only at hl3 hsh hpath htb W
    dsimp only
    unfold vspace.unmap_page_table_loop.body
    split
    · rename_i hlt
      have hlt' : lv.val < 3 := by scalar_tac
      have h9 := wsub9E (sh := sh) (by omega)
      have hidx : walkIdx va sh.val 512 = idxA va sh := walkIdx_eq_idxA va rfl
      have hi512 := idxA_lt va sh
      have h12 : 12 < sh.val := by omega
      rw [entry_addr_eqA _ _ _ (by omega), bind_ok, L.read_eq, bind_ok, vs_is_tableE, bind_ok]
      cases W with
      | here _ _ _ =>
        rw [hidx] at hv hd
        have hc : 12 < sh.val ∧ (L.mem s (peAF tb (idxA va sh)) &&& 3#u64) = 3#u64 := ⟨h12, hv⟩
        rw [if_pos (decide_eq_true hc), table_of_eqA, bind_ok, if_pos hd]
        refine (WP.spec_ok _).2 ?_
        rw [hidx]
      | down _ _ _ w' h3 _ hP W' =>
        rw [hidx] at h3 hP W'
        have hc : 12 < sh.val ∧ (L.mem s (peAF tb (idxA va sh)) &&& 3#u64) = 3#u64 := ⟨h12, h3⟩
        rw [if_pos (decide_eq_true hc), table_of_eqA, bind_ok]
        by_cases hq : dTabA (L.mem s (peAF tb (idxA va sh))) = pt
        · rw [if_pos hq]
          refine (WP.spec_ok _).2 ?_
          obtain ⟨tag', sh', τ, i', hp', hτ, h12', hi', hwe⟩ := hS
          have heq := F.inj1 tag tag' sh.val sh' tb τ (idxA va sh) i' hpath htb h12 hi512 h3 hp' hτ h12' hi'
            (by rw [← hwe]; exact hv) (by rw [← hwe, hd]; exact hq) (by rw [hq]; exact hpt)
          rw [heq, ← hwe]
        · rw [if_neg hq]
          simp only [lift, bind_ok]
          obtain ⟨lv1, hle, hlv1⟩ := spec_ex_fd (U64.add_spec (x := lv) (y := 1#u64) (by scalar_tac))
          rw [hle, bind_ok]
          have hl1 : lv1.val = lv.val + 1 := by scalar_tac
          have hpath' : VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag (core.num.U64.wrapping_sub sh 9#u64).val
              (dTabA (L.mem s (peAF tb (idxA va sh)))) := by
            rw [h9]; exact .child hpath htb h12 hi512 h3
          have hinv : lv1.val ≤ 3 ∧ (core.num.U64.wrapping_sub sh 9#u64).val = 12 + 9 * (3 - lv1.val) ∧
              ∃ tag : U64, VsPathA Pp Tb Y (L.mem s) (L.ksb s) tag (core.num.U64.wrapping_sub sh 9#u64).val
                (dTabA (L.mem s (peAF tb (idxA va sh)))) ∧
              S1TabA Tb Y (dTabA (L.mem s (peAF tb (idxA va sh)))) ∧
              WalkSlotA (S1TabA Tb Y) (L.mem s) va (dTabA (L.mem s (peAF tb (idxA va sh))))
                (core.num.U64.wrapping_sub sh 9#u64).val 512 w :=
            ⟨by omega, by rw [h9]; omega, tag, hpath', hP, by rw [h9]; exact W'⟩
          have hmeas : 3 - lv1.val < 3 - lv.val := by omega
          exact (WP.spec_ok _).2 ⟨hinv, hmeas⟩
    · rename_i hge
      exfalso
      have h3 : lv.val = 3 := by scalar_tac
      have h12 : sh.val = 12 := by rw [hsh, h3]
      cases W with
      | here _ _ _ =>
        have := vsPath_here_gtA R hpath htb (walkIdx_lt va sh.val 512 (by norm_num) (by norm_num))
          hS
        omega
      | down _ _ _ w' h3' hP W' => omega
  · exact ⟨hl3, hsh, tag, hpath, htb, W⟩

set_option maxHeartbeats 4000000 in
/-- **`unmap_page_table` at an active `ROOT_HIGH` window zeroes the walk slot that names the table** (module docstring). -/
theorem unmap_page_table_hitXA {A : Type} {ar : machine.Arch A} {s : S} {a : A}
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ) (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ)
    (F : VsForestA Pp Tb X Y T2 Sh2 (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536)
    (hk : Fl4SpecA64.asidRootKind σ (BitVec.ofNat 16 asid.val) = some .high) (va pt : U64) (hpt : pt ∈ Tb)
    {raw w : U64} (hact : ActiveAsidRootA (L.mem s) (L.ksb s) Pp asid raw) (htag : tagA raw = 2)
    (hy : untagA raw ∈ Y)
    (W : WalkSlotA (S1TabA Tb Y) (L.mem s) va (wa (untagA raw) 4096#u64) 30 512 w)
    (hS : S1EntryA Pp Tb Y (L.mem s) (L.ksb s) w)
    (hv : (L.mem s w &&& 3#u64) = 3#u64) (hd : dTabA (L.mem s w) = pt) :
    vspace.unmap_page_table st ar s a asid va pt = (do
      let a1 ← ar.invalidate_high_vspace a (untagA raw)
      ok (L.wr s w 0#u64, a1)) := by
  obtain ⟨r, hr, hrel⟩ := spec_ex_fd (find_asid_rawA (st := st) R h16)
  obtain ⟨y0, hv0, hk0⟩ := asidRootKind_someX hk
  rcases r with w0 | e
  swap
  · have hn : Fl4SpecA64.vspaceForAsid (BitVec.ofNat 16 asid.val) σ = none := hrel
    rw [hn] at hv0; cases hv0
  obtain ⟨hv', hkind⟩ := rawKindE R hX hrel
  have hvr := vspaceForAsid_of_activeA R h16 hact
  have hun : untagA w0 = untagA raw := specPtr_inj (Option.some.inj (hv'.symm.trans hvr))
  rw [hv'] at hv0
  cases hv0
  rcases hkind with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ht2, hy', -⟩
  · rw [h] at hk0; cases hk0
  · rw [h] at hk0; cases hk0
  have h2 : (w0 &&& 3#u64) = 2#u64 := (tagNE w0 2 2#u64 rfl).2 ht2
  have hn21 : ¬ (2#u64 : U64) = 1#u64 := by decide
  have h511 : vspace.HIGH_L0_INDEX.val = 511 := by simp [vspace.HIGH_L0_INDEX]
  obtain ⟨i8, hie, hiv⟩ := spec_ex_fd (U64.mul_spec (x := vspace.HIGH_L0_INDEX) (y := 8#u64) (by
    rw [h511]; scalar_tac))
  have e8 : i8 = 4088#u64 := UScalar.eq_of_val_eq (by have := hiv; simp only [h511] at this; simpa using this)
  subst e8
  have hw8 : wa (untagA w0) 4088#u64 = peAF (untagA w0) 511#u64 := by
    unfold peAF; rw [show core.num.U64.wrapping_mul 511#u64 8#u64 = 4088#u64 by decide]
  obtain ⟨hb0, hb1, htab⟩ := E.wl0 _ hy'
  have hprog : vspace.unmap_page_table st ar s a asid va pt =
      Std.bind (vspace.unmap_page_table_loop st s va pt (wa (untagA w0) 4096#u64) 30#u64 1#u64) (fun found =>
        match found with
        | none => ok (s, a)
        | some slot => do
          let s1 ← st.write s slot 0#u64
          let a1 ← ar.invalidate_high_vspace a (untagA w0)
          ok (s1, a1)) := by
    unfold vspace.unmap_page_table
    rw [hr, bind_ok]
    simp only [lift, bind_ok, rtag, rs2, rhigh, h2, hn21, untagE, ↓reduceIte]
    rw [hie, bind_ok]
    simp only [bind_ok, hw8, L.read_eq, table_of_eqA, htab]
    rfl
  rw [hun] at hprog
  rw [hprog]
  obtain ⟨fd, hfd, hres⟩ := spec_ex_fd (unmap_pt_loop_hitA (st := st) R F va pt hpt hS hv hd
    (wa (untagA raw) 4096#u64) 30#u64 1#u64 (tag := 2#u64)
    (by show (1#u64 : U64).val ≤ 3; decide) (by show (30 : Nat) = 12 + 9 * (3 - 1); decide)
    (.high hact htag hy) (Or.inr ⟨untagA raw, hy, rfl⟩) W)
  rw [hfd, bind_ok]
  subst hres
  simp only [L.write_eq, bind_ok]
  try rfl

end

end

end Fl4ProofsA64.P3
