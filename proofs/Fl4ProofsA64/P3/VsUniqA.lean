/-
P3 (aarch64, A64-P3 Stage 5, line `vsinv`, S0a): **the VSpace contract-tightening record `VsUniqA`** (a field of
`JAtZA`, next to `pml`; handoff `a64p5-vsinv-step0.md`).

* `WalkSlotA`: the slots on the walk of an address `va` from a root table, through valid table descriptors of the
  tracked tables (`P`).
* `S2EntryA` (moved here from `Stage3ArmPtUnmT2A`): the entry words of the reachable Stage-2 tables.
* `VsUniqA` (cap-universal, conditional on a *reachable* reference):
  `t2` — a mapped page-table cap `(ptr, asid, va)` of a Stage-2 table: every reachable valid table descriptor naming
  `ptr` lies on the walk of `va` from the Stage-2 root installed at `asid` (so the unmap of the cap clears it; replaces
  the former case premises `PtUniqT2A` and "root kind ≠ stage1");
  `s1` — the same for a Stage-1 / high-window table (S1 shrink);
  `out` — an unmapped page-table cap names an untracked table (`ptr ∉ S1 ∪ T2`).
* Generic frames `VsUniqA.ofNoPt`, `of_frame` (same ghosts; words kept on the footprint, ASID table and pools kept, caps
  unchanged or no page-table cap).

No named premise. New module.
-/
import Fl4ProofsA64.P3.StateRelA
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P3.ExtVsDefA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The index of `va` at shift `sh` in a table of `n` entries. -/
def walkIdx (va : U64) (sh n : Nat) : U64 := ⟨BitVec.ofNat 64 (va.val / 2 ^ sh % n)⟩

/-- **The slots on the walk of `va`** from the table `t` (shift `sh`, `n` entries): the slot of `va` in `t`, and the
walk's slots in the child tables reached through valid table descriptors of the tracked tables `P`. -/
inductive WalkSlotA (P : U64 → Prop) (mem : U64 → U64) (va : U64) : U64 → Nat → Nat → U64 → Prop
  | here (t : U64) (sh n : Nat) : WalkSlotA P mem va t sh n (peAF t (walkIdx va sh n))
  | down (t : U64) (sh n : Nat) (w : U64) :
      (mem (peAF t (walkIdx va sh n)) &&& 3#u64) = 3#u64 → 12 < sh →
      P (dTabA (mem (peAF t (walkIdx va sh n)))) →
      WalkSlotA P mem va (dTabA (mem (peAF t (walkIdx va sh n)))) (sh - 9) 512 w →
      WalkSlotA P mem va t sh n w

/-- A walk reads only the words `hq` keeps (the start table at its size, the tracked tables at 512 entries). -/
theorem WalkSlotA.of_mem {P : U64 → Prop} {mem mem' : U64 → U64} {va t w : U64} {sh n : Nat}
    (h : WalkSlotA P mem' va t sh n w)
    (hq : ∀ t' sh' n', ((t' = t ∧ n' = n) ∨ (P t' ∧ n' = 512)) →
      mem' (peAF t' (walkIdx va sh' n')) = mem (peAF t' (walkIdx va sh' n'))) :
    WalkSlotA P mem va t sh n w := by
  induction h with
  | here t sh n => exact .here t sh n
  | @down t sh n w h3 h12 hP hw ih =>
    have e := hq t sh n (Or.inl ⟨rfl, rfl⟩)
    have ih' := ih (fun t' sh' n' hh => by
      rcases hh with ⟨rfl, rfl⟩ | hh
      · exact hq _ _ _ (Or.inr ⟨hP, rfl⟩)
      · exact hq _ _ _ (Or.inr hh))
    refine .down t sh n w ?_ h12 ?_ ?_
    · rw [← e]; exact h3
    · rw [← e]; exact hP
    · rw [← e]; exact ih'

/-- The reverse direction (`mem'` and `mem` swapped). -/
theorem WalkSlotA.of_mem' {P : U64 → Prop} {mem mem' : U64 → U64} {va t w : U64} {sh n : Nat}
    (h : WalkSlotA P mem va t sh n w)
    (hq : ∀ t' sh' n', ((t' = t ∧ n' = n) ∨ (P t' ∧ n' = 512)) →
      mem' (peAF t' (walkIdx va sh' n')) = mem (peAF t' (walkIdx va sh' n'))) :
    WalkSlotA P mem' va t sh n w :=
  WalkSlotA.of_mem (mem := mem') (mem' := mem) h fun t' sh' n' hh => (hq t' sh' n' hh).symm

/-- **The entry words of the reachable Stage-2 tables** (root entries of an active root, entries of a reachable
table `t ∈ T2` above the leaf level). -/
def S2EntryA (Pp X T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (w : U64) : Prop :=
  (∃ r i : U64, ActiveS2RootA Pp X σ r ∧ i.val < Fl4SpecA64.s2Geom.topMask + 1 ∧ w = peAF r i) ∨
  (∃ t i : U64, S2ReachA Pp X T2 Sh2 mem σ t ∧ t ∈ T2 ∧ 12 < Sh2 t ∧ i.val < 512 ∧ w = peAF t i)

/-- The Stage-2 root installed at `asid` (`ActiveS2RootA` at a given ASID). -/
def S2RootOfAsidA (Pp X : Set U64) (σ : Fl4SpecA64.State Unit) (asid : U64) (r : U64) : Prop :=
  r ∈ X ∧ ∃ (p : U64) (f : Fl4SpecA64.AsidPool),
    0 < BitVec.ofNat 16 asid.val ∧ p ∈ Pp ∧
    σ.archState.armAsidTable (Fl4SpecA64.asidHighBitsOf (BitVec.ofNat 16 asid.val)) = some (specPtr p) ∧
    σ.kheap (specPtr p) = some (.archObj (.asidPool f)) ∧
    f (Fl4SpecA64.asidLowBitsOf (BitVec.ofNat 16 asid.val)) = some (.asidPoolVSpace (specPtr r))

section rel
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit}

/-- **The tracked Stage-1 / high-window tables** (a walk's tables). -/
abbrev S1TabA (S1 Y : Set U64) (t : U64) : Prop := t ∈ S1 ∨ ∃ y ∈ Y, t = wa y 4096#u64

/-- **The VSpace contract record** (module docstring). -/
structure VsUniqA (th : TypedHeapA) (Pp S1 X Y T2 : Set U64) (Sh2 : U64 → Nat) (mem : U64 → U64) (ksb : U64)
    (σ : Fl4SpecA64.State Unit) : Prop where
  /-- A mapped page-table cap of a Stage-2 table: every reachable valid table descriptor naming it is on the walk of
  its address from the Stage-2 root installed at its ASID. -/
  t2 : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr true asid va → ptr ∈ T2 →
    ∀ w, S2EntryA Pp X T2 Sh2 mem σ w → (mem w &&& 3#u64) = 3#u64 → dTabA (mem w) = ptr →
      ∃ r, S2RootOfAsidA Pp X σ asid r ∧
        WalkSlotA (· ∈ T2) mem va r Fl4SpecA64.s2Geom.topShift (Fl4SpecA64.s2Geom.topMask + 1) w
  /-- The same for a Stage-1 / high-window table. -/
  s1 : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr true asid va → ptr ∈ S1 →
    ∀ (tag : U64) (sh : Nat) (t i : U64), VsPathA Pp S1 Y mem ksb tag sh t → S1TabA S1 Y t → 12 < sh →
      i.val < 512 → (mem (peAF t i) &&& 3#u64) = 3#u64 → dTabA (mem (peAF t i)) = ptr →
      ∃ raw, ActiveAsidRootA mem ksb Pp asid raw ∧
        ((tagA raw = 0 ∧ raw ∈ S1 ∧ WalkSlotA (S1TabA S1 Y) mem va raw 39 512 (peAF t i)) ∨
         (tagA raw = 2 ∧ untagA raw ∈ Y ∧ WalkSlotA (S1TabA S1 Y) mem va (wa (untagA raw) 4096#u64) 30 512 (peAF t i)))
  /-- An unmapped page-table cap names an untracked table. -/
  out : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, capAtA mem y = .PageTable ptr false asid va →
    ptr ∉ S1 ∧ ptr ∉ T2

/-- No slot holds a page-table cap (the boot witnesses). -/
theorem VsUniqA.ofNoPt (h : ∀ y, IsSlotA th y → ∀ ptr asid va : U64, ∀ mp : Bool,
    capAtA mem y ≠ .PageTable ptr mp asid va) : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ where
  t2 y hy ptr asid va hc := (h y hy ptr asid va true hc).elim
  s1 y hy ptr asid va hc := (h y hy ptr asid va true hc).elim
  out y hy ptr asid va hc := (h y hy ptr asid va false hc).elim

theorem S2EntryA.foot {w : U64} (hxal : ∀ r ∈ X, 8192 ∣ r.val) (h : S2EntryA Pp X T2 Sh2 mem σ w) :
    ExtFootE X Y T2 w := by
  rcases h with ⟨r, i, hr, hi, rfl⟩ | ⟨t, i, -, ht, -, hi, rfl⟩
  · have hi1k : i.val < 1024 := by
      unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf at hi
      split_ifs at hi <;> dsimp only at hi <;> omega
    exact rootFootE hr.1 (hxal r hr.1) hi1k
  · exact .s2pt t i ht hi

theorem S2EntryA.of_frame {mem' : U64 → U64} {σ' : Fl4SpecA64.State Unit} {w : U64}
    (hxal : ∀ r ∈ X, 8192 ∣ r.val) (h : ∀ b, ExtFootE X Y T2 b → mem' b = mem b)
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hkP : ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p))
    (hw : S2EntryA Pp X T2 Sh2 mem' σ' w) : S2EntryA Pp X T2 Sh2 mem σ w := by
  rcases hw with ⟨r, i, hr, hi, e⟩ | ⟨t, i, hr, ht2, h12, hi, e⟩
  · exact Or.inl ⟨r, i, hr.of_spec ht hkP, hi, e⟩
  · exact Or.inr ⟨t, i, (hr.of_mem hxal h).of_spec ht hkP, ht2, h12, hi, e⟩

end rel

theorem walkIdx_val (va : U64) (sh n : Nat) (hn : 0 < n) (hn2 : n ≤ 2 ^ 64) :
    (walkIdx va sh n).val = va.val / 2 ^ sh % n := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) hn2)

theorem walkIdx_lt (va : U64) (sh n : Nat) (hn : 0 < n) (hn2 : n ≤ 2 ^ 64) : (walkIdx va sh n).val < n := by
  rw [walkIdx_val va sh n hn hn2]; exact Nat.mod_lt _ hn

theorem s2Top1k : Fl4SpecA64.s2Geom.topMask + 1 ≤ 1024 := by
  unfold Fl4SpecA64.s2Geom Fl4SpecA64.s2GeomOf
  split_ifs <;> dsimp only <;> omega

/-- **The page-table caps after a slot step were page-table caps before, or name untracked tables** (same content at
some slot, or `ptr ∉ S1 ∪ T2`: a freshly mapped table, an unmapped cap): every step that only copies, moves or deletes
caps satisfies it; so does a page-table map's cap write before the ghosts grow. -/
def PtClosedA (th : TypedHeapA) (S1 T2 : Set U64) (mem mem' : U64 → U64) : Prop :=
  ∀ y, IsSlotA th y → ∀ ptr asid va : U64, ∀ mp : Bool, capAtA mem' y = .PageTable ptr mp asid va →
    (∃ y0, IsSlotA th y0 ∧ capAtA mem y0 = .PageTable ptr mp asid va) ∨ (ptr ∉ S1 ∧ ptr ∉ T2)

theorem PtClosedA.refl (th : TypedHeapA) (S1 T2 : Set U64) (mem : U64 → U64) : PtClosedA th S1 T2 mem mem :=
  fun y hy _ _ _ _ h => Or.inl ⟨y, hy, h⟩

/-- Caps unchanged or no page-table cap. -/
theorem PtClosedA.of_cap {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64}
    (hc : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨
      ∀ ptr asid va : U64, ∀ mp : Bool, capAtA mem' y ≠ .PageTable ptr mp asid va) : PtClosedA th S1 T2 mem mem' :=
  fun y hy ptr asid va mp h => by
    rcases hc y hy with e | e
    · exact Or.inl ⟨y, hy, e ▸ h⟩
    · exact (e ptr asid va mp h).elim

/-- **A cap about to be written is a page-table cap only if it already sits in a slot, or names an untracked table**
(a copy / move of a cap of the record; a derived cap of a kind derivation does not change; a table about to be
mapped). -/
def PtSrcA (th : TypedHeapA) (S1 T2 : Set U64) (mem : U64 → U64) (c : capability.Cap) : Prop :=
  ∀ ptr asid va : U64, ∀ mp : Bool, c = .PageTable ptr mp asid va →
    (∃ y0, IsSlotA th y0 ∧ capAtA mem y0 = c) ∨ (ptr ∉ S1 ∧ ptr ∉ T2)

/-- A source at another memory whose slot caps agree. -/
theorem PtSrcA.congr {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {c : capability.Cap}
    (h : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y) (hp : PtSrcA th S1 T2 mem c) :
    PtSrcA th S1 T2 mem' c := fun ptr asid va mp e =>
  (hp ptr asid va mp e).imp (fun ⟨y0, hy0, hc⟩ => ⟨y0, hy0, (h y0 hy0).trans hc⟩) id

/-- A cap that is no page-table cap is a source. -/
theorem PtSrcA.nopt {th : TypedHeapA} {S1 T2 : Set U64} {mem : U64 → U64} {c : capability.Cap}
    (h : ∀ ptr asid va : U64, ∀ mp : Bool, c ≠ .PageTable ptr mp asid va) : PtSrcA th S1 T2 mem c :=
  fun ptr asid va mp e => (h ptr asid va mp e).elim

/-- The cap at a slot rewritten to `c`, the others kept. -/
theorem PtClosedA.of_set {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {x : U64} {c : capability.Cap}
    (hc : PtSrcA th S1 T2 mem c) (hcx : capAtA mem' x = c)
    (hco : ∀ y, IsSlotA th y → y ≠ x → capAtA mem' y = capAtA mem y) : PtClosedA th S1 T2 mem mem' :=
  fun y hy ptr asid va mp h => by
    by_cases hne : y = x
    · subst hne
      rw [hcx] at h
      rcases hc ptr asid va mp h with ⟨y0, hy0, e⟩ | hu
      · exact Or.inl ⟨y0, hy0, e.trans h⟩
      · exact Or.inr hu
    · exact Or.inl ⟨y, hy, by rw [← hco y hy hne]; exact h⟩

/-- A slot after the step holds `Null`, its old cap, or `nc` (move, insert, swap): closed when `nc` is a source. -/
theorem PtClosedA.of_three {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {nc : capability.Cap}
    (hn : PtSrcA th S1 T2 mem nc)
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = .Null ∨ capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc) :
    PtClosedA th S1 T2 mem mem' := fun y hy ptr asid va mp h => by
  rcases hcs y hy with e | e | e
  · rw [e] at h; cases h
  · exact Or.inl ⟨y, hy, by rw [← e]; exact h⟩
  · rw [e] at h
    rcases hn ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu

/-- Insert: a slot after the step holds its old cap, `nc`, or an Untyped cap. -/
theorem PtClosedA.of_ins {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {nc : capability.Cap}
    (hn : PtSrcA th S1 T2 mem nc)
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = nc ∨
      ∃ p b i e, capAtA mem' y = .Untyped p b i e) :
    PtClosedA th S1 T2 mem mem' := fun y hy ptr asid va mp h => by
  rcases hcs y hy with e | e | ⟨p, b, i, e', e⟩
  · exact Or.inl ⟨y, hy, by rw [← e]; exact h⟩
  · rw [e] at h
    rcases hn ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu
  · rw [e] at h; cases h

/-- Swap: a slot after the step holds its old cap, `c1` or `c2`. -/
theorem PtClosedA.of_swap {th : TypedHeapA} {S1 T2 : Set U64} {mem mem' : U64 → U64} {c1 c2 : capability.Cap}
    (h1 : PtSrcA th S1 T2 mem c1) (h2 : PtSrcA th S1 T2 mem c2)
    (hcs : ∀ y, IsSlotA th y → capAtA mem' y = capAtA mem y ∨ capAtA mem' y = c1 ∨ capAtA mem' y = c2) :
    PtClosedA th S1 T2 mem mem' := fun y hy ptr asid va mp h => by
  rcases hcs y hy with e | e | e
  · exact Or.inl ⟨y, hy, by rw [← e]; exact h⟩
  · rw [e] at h
    rcases h1 ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu
  · rw [e] at h
    rcases h2 ptr asid va mp h with ⟨y0, hy0, hc⟩ | hu
    · exact Or.inl ⟨y0, hy0, hc.trans h⟩
    · exact Or.inr hu

/-- The pools and the ASID table kept. -/
def PoolKeepA (Pp : Set U64) (σ σ' : Fl4SpecA64.State Unit) : Prop :=
  σ'.archState.armAsidTable = σ.archState.armAsidTable ∧ ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p)

section frame
variable {th : TypedHeapA} {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64} {ksb : U64}
  {σ σ' : Fl4SpecA64.State Unit}

theorem S2RootOfAsidA.of_spec {asid r : U64}
    (ht : σ'.archState.armAsidTable = σ.archState.armAsidTable)
    (hkP : ∀ p ∈ Pp, σ'.kheap (specPtr p) = σ.kheap (specPtr p)) (h : S2RootOfAsidA Pp X σ asid r) :
    S2RootOfAsidA Pp X σ' asid r := by
  obtain ⟨hr, p, f, h0, hp, htab, hk, hf⟩ := h
  exact ⟨hr, p, f, h0, hp, by rw [ht]; exact htab, by rw [hkP p hp]; exact hk, hf⟩

/-- **`VsUniqA` across a step that keeps the ghosts**: words kept on the footprints, the ASID table and the pools kept,
every slot's cap unchanged or no page-table cap. -/
theorem VsUniqA.of_frame (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ) (hxal : ∀ r ∈ X, 8192 ∣ r.val)
    (hm : ∀ b, ExtFootE X Y T2 b ∨ VsFootA Pp S1 Y ksb b → mem' b = mem b)
    (hP : PoolKeepA Pp σ σ') (hc : PtClosedA th S1 T2 mem mem') :
    VsUniqA th Pp S1 X Y T2 Sh2 mem' ksb σ' where
  t2 y hy ptr asid va hcap hT w hw h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc y hy ptr asid va true hcap).resolve_right (fun h => h.2 hT)
    have hw0 := S2EntryA.of_frame hxal (fun b hb => hm b (Or.inl hb)) hP.1 hP.2 hw
    have hf : mem' w = mem w := hm w (Or.inl (hw0.foot hxal))
    rw [hf] at h3 hd
    obtain ⟨r, hr, hws⟩ := U.t2 yc hyc ptr asid va hcap0 hT w hw0 h3 hd
    refine ⟨r, hr.of_spec hP.1 hP.2, hws.of_mem' ?_⟩
    intro t' sh' n' hh
    apply hm _ (Or.inl _)
    rcases hh with ⟨rfl, rfl⟩ | ⟨ht', rfl⟩
    · exact rootFootE hr.1 (hxal _ hr.1)
        (Nat.lt_of_lt_of_le (walkIdx_lt va sh' _ (Nat.succ_pos _) (Nat.le_trans s2Top1k (by norm_num))) s2Top1k)
    · exact .s2pt t' _ ht' (walkIdx_lt va sh' 512 (by norm_num) (by norm_num))
  s1 y hy ptr asid va hcap hS tag sh t i hpath htab h12 hi h3 hd := by
    obtain ⟨yc, hyc, hcap0⟩ := (hc y hy ptr asid va true hcap).resolve_right (fun h => h.1 hS)
    have hv : ∀ b, VsFootA Pp S1 Y ksb b → mem' b = mem b := fun b hb => hm b (Or.inr hb)
    have path0 := hpath.of_mem hv
    have hf : mem' (peAF t i) = mem (peAF t i) := by
      rcases htab with ht | ⟨y0, hy0, rfl⟩
      · exact hv _ (.pt t i ht hi)
      · exact hv _ (.high y0 i hy0 hi)
    rw [hf] at h3 hd
    obtain ⟨raw, hact, hw⟩ := U.s1 yc hyc ptr asid va hcap0 hS tag sh t i path0 htab h12 hi h3 hd
    have hact' : ActiveAsidRootA mem' ksb Pp asid raw :=
      ActiveAsidRootA.of_mem (mem := mem') (mem' := mem) (Tb := S1) (Y := Y)
        (fun b hb => (hv b hb).symm) hact
    have hS1f : ∀ t' sh', S1TabA S1 Y t' →
        mem' (peAF t' (walkIdx va sh' 512)) = mem (peAF t' (walkIdx va sh' 512)) := by
      intro t' sh' h
      have hl := walkIdx_lt va sh' 512 (by norm_num) (by norm_num)
      rcases h with ht | ⟨y0, hy0, rfl⟩
      · exact hv _ (.pt t' _ ht hl)
      · exact hv _ (.high y0 _ hy0 hl)
    refine ⟨raw, hact', ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · refine Or.inl ⟨h0, hr, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inl hr)
      · exact hS1f _ _ h
    · refine Or.inr ⟨h2, hy2, hws.of_mem' ?_⟩
      rintro t' sh' n' (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
      · exact hS1f _ _ (Or.inr ⟨untagA raw, hy2, rfl⟩)
      · exact hS1f _ _ h
  out y hy ptr asid va hcap := by
    rcases hc y hy ptr asid va false hcap with ⟨yc, hyc, hcap0⟩ | hu
    · exact U.out yc hyc ptr asid va hcap0
    · exact hu

end frame

end

end Fl4ProofsA64.P3
