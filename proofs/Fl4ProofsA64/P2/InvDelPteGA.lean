/-
# P2 (line P2-A64I, generation 9): the Delete PTE arm's walk and leaf from the VSpace layout (AArch64)

AArch64 only (hand-written), the counterpart without P3 of x86_64's `P2/InvDelPteR.lean` (`ptesR_of_spe`),
`P2/InvDelPteG.lean`'s `SlJAtZ.vsRdX`, `P2/InvDelPteFinOK.lean`'s `SlJAtZ.leafVsW` and `P2/InvDelPteP.lean`'s
`SlJAtZ.vsJX` (invj gens 5-6): x86_64 reads these off its P3 bundle; here they come from the AArch64 VSpace layout
`VsLayA` at the entry state (`P2/PteReachV.lean`; the [J] start fact `PmVs`, with no table at address 0) and the
convention `K.ptes = ptesR K m1` with the entry state equal to `m1` on the gate words (`GateAg`, from `GateEp`).
AArch64's `small_page_entry` is `unmap_root` (`ROOT_S1` or `ROOT_HIGH`) then `lookup_pt_slot` with shift
`PAGE_BITS` (x86_64: `find_vspace_for_asid`, a user address, the pml4 / pdpt / pd / pt chain).

* `spe_run`: a found small-page entry is a level-3 leaf of the walk from a root `unmap_root` names;
* **`ptesR_of_speA`** (x86_64 `ptesR_of_spe`): it is in the convention `ptesR K m1`; `leafVsWA` (x86_64
  `SlJAtZ.leafVsW`): it is a `VsW` word; `spe_ne0A`: it is not address 0;
* **`del_walkTr`**: on any store reading every `VsW` word off `K.ptes` as `st` at `s` (with `s`'s kernel base),
  `unmap_root` answers as at `s`, and `lookup_pt_slot` from a root it names too (every word read is an ASID-table,
  pool or table word of `VsLayA`, no convention word: `WalkW`);
* **`vsRdXA`** (x86_64 `SlJAtZ.vsRdX`): `VsRdG st (VsW ∧ ∉ K.ptes) s asid va` for every `asid`, `va` — the walk reads
  no leaf entry; **`vsJXA`** (x86_64 `SlJAtZ.vsJX`): `InvVsJ`'s facts with that read set.

No named premise. New module; no existing statement changes.

Gen 11: `ptesR_of_speT`, `leafVsWT`, `spe_ne0T`, **`del_walkTrQ`** (over `GateAgT`, for the walk words of a set
`Q`; the gen-9 lemmas are instances), `VsX` (leaves and VCPU `VsW` words), `vsRdT`, **`vsRdXV`** / **`vsJXV`** (the
walk reads no leaf and no VCPU word, no `K.vcpus = ∅`, given the ASID table in no VCPU).
-/
import Fl4ProofsA64.P2.InvDelPteAcc
import Fl4ProofsA64.P2.InvDelPteRunA
import Fl4ProofsA64.P2.InvPmWalkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

local notation "wa" => core.num.U64.wrapping_add

section spe
variable {S' : Type} {m : machine.Store S'} {x : S'}

/-- A found small-page entry is the level-3 leaf of the walk from a root `unmap_root` names. -/
theorem spe_run {asid va e : U64} (hc : localinv.small_page_entry m x asid va = ok (some e)) :
    ∃ r hi, vspace.unmap_root m x asid = ok (some (r, hi)) ∧
      vspace.lookup_pt_slot m x r va = ok { slot := e, shift := vspace.PAGE_BITS } := by
  unfold localinv.small_page_entry at hc
  obtain ⟨o, eo, hc⟩ := bind_eq_ok hc
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at hc
    exact absurd (ok_inj_ff hc) (by simp)
  | some y =>
    obtain ⟨r, hi⟩ := y
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at hc
    unfold vspace.small_page_entry at hc
    obtain ⟨lu, elu, hc⟩ := bind_eq_ok hc
    by_cases hs : lu.shift = vspace.PAGE_BITS
    · rw [if_pos hs] at hc
      have e1 : lu.slot = e := by simpa using ok_inj_ff hc
      refine ⟨r, hi, eo, ?_⟩
      rw [elu]
      obtain ⟨sl, sh⟩ := lu
      simp only at hs e1
      subst hs e1
      rfl
    · rw [if_neg hs] at hc
      exact absurd (ok_inj_ff hc) (by simp)

end spe

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutP} {Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} {m1 : U64 → U64}

/-- (gen 11) `ptesR_of_speA` over the walk-word agreement `GateAgT`. -/
theorem ptesR_of_speT (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) {asid va e : U64}
    (hc : localinv.small_page_entry st s asid va = ok (some e)) : e ∈ ptesR K m1 := by
  obtain ⟨r, hi, hf, hl⟩ := spe_run hc
  exact ptesR_of_runT hV hag hf hl

/-- (P2-A64I gen 9) **A found small-page entry is in the convention** (x86_64 `ptesR_of_spe`). -/
theorem ptesR_of_speA (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) {asid va e : U64}
    (hc : localinv.small_page_entry st s asid va = ok (some e)) : e ∈ ptesR K m1 :=
  ptesR_of_speT hV (GateAgT.of hV hag) hc

/-- (gen 11) `leafVsWA` over `GateAgT`. -/
theorem leafVsWT (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) {asid va e : U64}
    (hc : localinv.small_page_entry st s asid va = ok (some e)) : VsW K.toKLayout e := by
  have hR := ptesR_of_speT hV hag hc
  exact ⟨hR.2.2.2.1, hR.2.2.1, hR.2.2.2.2.1⟩

/-- A found small-page entry is a `VsW` word (x86_64 `SlJAtZ.leafVsW`). -/
theorem leafVsWA (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) {asid va e : U64}
    (hc : localinv.small_page_entry st s asid va = ok (some e)) : VsW K.toKLayout e :=
  leafVsWT hV (GateAgT.of hV hag) hc

/-- (gen 11) `spe_ne0A` over `GateAgT`. -/
theorem spe_ne0T (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (h0T : 0#u64 ∉ Tb) (asid va : U64) :
    localinv.small_page_entry st s asid va ≠ ok (some 0#u64) := by
  intro hc
  obtain ⟨q, hqT, -, o, ho, -, eq⟩ := ptesR_subT hV hag _ (ptesR_of_speT hV hag hc)
  have hv := ptw_val hV (Or.inr hqT) ho
  rw [← eq] at hv
  have hq0 : q = 0#u64 := UScalar.eq_of_val_eq (by simp at hv ⊢; omega)
  exact h0T (hq0 ▸ hqT)

/-- With no table at address 0, a found small-page entry is not address 0. -/
theorem spe_ne0A (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) (h0T : 0#u64 ∉ Tb) (asid va : U64) :
    localinv.small_page_entry st s asid va ≠ ok (some 0#u64) :=
  spe_ne0T hV (GateAgT.of hV hag) h0T asid va

/-- (gen 11) **`del_walkTr` for the walk words of a set `Q`** holding every pool / table word and every ASID-table
word, over `GateAgT` (`del_walkTr` at `Q = True`; at `Q = ¬ InVcpu` the walk reads no VCPU word). -/
theorem del_walkTrQ (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (he : K.ptes = ptesR K m1)
    {Q : U64 → Prop} (hQp : ∀ b, PtW (Pp ∪ Tb) b → Q b) (hQa : ∀ i, Q (atW K.ksb i))
    {m' : machine.Store S} {x' : S}
    (hr : ∀ a, VsW K.toKLayout a → a ∉ K.ptes → Q a → m'.read x' a = st.read s a)
    (hk : m'.ks_base x' = st.ks_base s) :
    (∀ asid, vspace.unmap_root m' x' asid = vspace.unmap_root st s asid) ∧
    ∀ asid root hi va, vspace.unmap_root st s asid = ok (some (root, hi)) →
      vspace.lookup_pt_slot m' x' root va = vspace.lookup_pt_slot st s root va := by
  have kb : st.ks_base s = ok K.ksb := by rw [L.ks_base_eq, hV.ksb]
  constructor
  · intro asid
    have tab : ∀ i, m'.read x' (atW K.ksb i) = st.read s (atW K.ksb i) := fun i =>
      hr _ (vsW_atW (m1 := m1) hV i).1 (by rw [he]; exact (vsW_atW hV i).2) (hQa i)
    have pool : ∀ i1 w, asid >>> vspace.ASID_LOW_BITS = ok i1 → st.read s (atW K.ksb i1) = ok w → w ≠ 0#u64 →
        m'.read x' (wa w (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) =
          st.read s (wa w (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
      intro i1 w hsh hw hw0
      rw [L.read_eq, hag.atw] at hw
      obtain rfl := ok_inj_ff hw
      have hPp := (gate_poolT hV hag hsh hw0).1
      have h511 := and511 asid
      have hb : PtW (Pp ∪ Tb) (wa (m1 (atW K.ksb i1)) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) :=
        ⟨_, Or.inl hPp, _, by rw [mul8_val h511]; omega, by rw [mul8_val h511]; omega, rfl⟩
      refine hr _ (vsW_ptw hV hb) ?_ (hQp _ hb)
      rw [he]
      exact fun hx => hx.2.1 (Or.inr (Or.inl ⟨asid, i1, _, hsh, asid_table_mem m1 K.ksb i1, hw0, rfl⟩))
    unfold vspace.unmap_root
    rw [find_asid_raw_congrS (m1 := m') (x1 := x') (m2 := st) (x2 := s) (hk.trans kb) kb tab pool]
  · intro asid root hi va hf
    have hN : NamedM m1 K.ksb root :=
      ⟨asid, hi, by rw [← (named_tbT hV hag (r := root) (hi := hi)).1]; exact hf⟩
    refine lookup_congrS (LoopReach m1 K.ksb root va) (fun sl hsl => ⟨_, hsl, rfl, rfl, Relation.ReflTransGen.refl⟩)
      (fun y hy hl => ?_) (fun y z hy hc => ?_)
    · obtain ⟨-, -, q, hq, -, o, ho, h8, ey⟩ := reach_lkIT hV hag hN hy
      refine hr _ (vsW_ptw hV ⟨q, Or.inr hq, o, ho, h8, ey⟩) ?_ (hQp _ ⟨q, Or.inr hq, o, ho, h8, ey⟩)
      rw [he]
      exact fun hx => hx.2.1 (Or.inr (Or.inr ⟨root, va, y.1, y.2.2, hN, hy, fun h0 => by rw [h0] at hl; simp at hl⟩))
    · have eb : vspace.lookup_pt_slot_loop.body st s va y.1 y.2.1 y.2.2 =
          vspace.lookup_pt_slot_loop.body memSt (L.mem s, K.ksb) va y.1 y.2.1 y.2.2 := by
        simp only [vspace.lookup_pt_slot_loop.body, L.read_eq, memSt_read]
      have rs := reach_stepT hV hag hN hy
      rw [eb, rs.1] at hc
      refine ⟨?_, ((post_of_ok rs.2 hc).1 z rfl).2⟩
      obtain ⟨y0, hy0, e1, e2, hR⟩ := hy
      exact ⟨y0, hy0, e1, e2, hR.tail hc⟩

/-- (P2-A64I gen 9) **`unmap_root` and the leaf walk on another store** reading the `VsW` words off `K.ptes` as `st`
at `s` (module docstring). -/
theorem del_walkTr (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) (he : K.ptes = ptesR K m1)
    {m' : machine.Store S} {x' : S}
    (hr : ∀ a, VsW K.toKLayout a → a ∉ K.ptes → m'.read x' a = st.read s a)
    (hk : m'.ks_base x' = st.ks_base s) :
    (∀ asid, vspace.unmap_root m' x' asid = vspace.unmap_root st s asid) ∧
    ∀ asid root hi va, vspace.unmap_root st s asid = ok (some (root, hi)) →
      vspace.lookup_pt_slot m' x' root va = vspace.lookup_pt_slot st s root va :=
  del_walkTrQ hV (GateAgT.of hV hag) he (Q := fun _ => True) (fun _ _ => trivial) (fun _ => trivial)
    (fun a h1 h2 _ => hr a h1 h2) hk

/-- (P2-A64I gen 9) **The walk at the entry reads only `VsW` words off `K.ptes`** (x86_64 `SlJAtZ.vsRdX`). -/
theorem vsRdXA (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) (he : K.ptes = ptesR K m1) (asid va : U64) :
    VsRdG st (fun b => VsW K.toKLayout b ∧ b ∉ K.ptes) s asid va := by
  obtain ⟨h1, h2⟩ := del_walkTr (m' := PathObl.guard st (fun b => VsW K.toKLayout b ∧ b ∉ K.ptes) (fun _ => False))
    (x' := s) hV hag he (fun a h1 h2 => gst_read ⟨h1, h2⟩) (congrFun gst_ks_base s)
  exact ⟨h1 asid, fun root hi hf => h2 asid root hi va hf⟩

/-- (P2-A64I gen 9) **`InvVsJ`'s facts with the walk read set off `K.ptes`** (x86_64 `SlJAtZ.vsJX`, without the
`USER_TOP` conjunct, as AArch64's `InvVsJ`). -/
theorem vsJXA (hV : VsLayA st K Pp Tb Lv s) (hag : GateAg st K m1 s) (he : K.ptes = ptesR K m1) (h0T : 0#u64 ∉ Tb) :
    ∀ sl fp rt asid va, sl ∈ K.slots →
      obj.Slot.cap st sl s = ok (.Frame fp .Small rt false true false asid va) → asid ≠ 0#u64 →
      localinv.small_page_entry st s asid va ≠ ok (some 0#u64) ∧
        VsRdG st (fun b => VsW K.toKLayout b ∧ b ∉ K.ptes) s asid va :=
  fun _ _ _ asid va _ _ _ => ⟨spe_ne0A hV hag h0T asid va, vsRdXA hV hag he asid va⟩

/-- (gen 11) **The words the narrowed walk read set leaves out**: the leaf entries, and the `VsW` words of a VCPU. -/
def VsX (K : KLayoutP) (b : U64) : Prop := b ∈ K.ptes ∨ (VsW K.toKLayout b ∧ ∃ v, InVcpu K.toKLayoutV v b)

/-- (gen 11) **The entry walk reads only `VsW` words** (`VsRd`), over `GateAgT`. -/
theorem vsRdT (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (he : K.ptes = ptesR K m1)
    (asid va : U64) : VsRd st K.toKLayout s asid va := by
  have T := del_walkTrQ (m' := PathObl.guard st (VsW K.toKLayout) (fun _ => False)) (x' := s) hV hag he
    (Q := fun _ => True) (fun _ _ => trivial) (fun _ => trivial) (fun _ hv _ _ => gst_read hv) (congrFun gst_ks_base s)
  exact ⟨T.1 asid, fun root hi hf => T.2 asid root hi va hf⟩

/-- (gen 11) **The walk at the entry reads only `VsW` words off `VsX`** (no leaf, no VCPU word; no
`K.vcpus = ∅`): the pools' and tables' words are in no VCPU (`VsLayA.gate`), the ASID-table words by `hvt`. -/
theorem vsRdXV (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (he : K.ptes = ptesR K m1)
    (hvt : ∀ i, ¬ ∃ v, InVcpu K.toKLayoutV v (atW K.ksb i)) (asid va : U64) :
    VsRdG st (fun b => VsW K.toKLayout b ∧ ¬ VsX K b) s asid va := by
  obtain ⟨h1, h2⟩ := del_walkTrQ (m' := PathObl.guard st (fun b => VsW K.toKLayout b ∧ ¬ VsX K b) (fun _ => False))
    (x' := s) hV hag he (Q := fun b => ¬ ∃ v, InVcpu K.toKLayoutV v b) (fun b hb => (hV.gate b hb).2.2) hvt
    (fun _ h1 h2 h3 => gst_read ⟨h1, fun h => h.elim h2 fun h' => h3 h'.2⟩) (congrFun gst_ks_base s)
  exact ⟨h1 asid, fun root hi hf => h2 asid root hi va hf⟩

/-- (gen 11) **`InvVsJ`'s facts with the walk read set off `VsX`** (`vsJXA` narrowed, over `GateAgT`). -/
theorem vsJXV (hV : VsLayA st K Pp Tb Lv s) (hag : GateAgT st K Pp Tb m1 s) (he : K.ptes = ptesR K m1)
    (h0T : 0#u64 ∉ Tb) (hvt : ∀ i, ¬ ∃ v, InVcpu K.toKLayoutV v (atW K.ksb i)) :
    ∀ sl fp rt asid va, sl ∈ K.slots →
      obj.Slot.cap st sl s = ok (.Frame fp .Small rt false true false asid va) → asid ≠ 0#u64 →
      localinv.small_page_entry st s asid va ≠ ok (some 0#u64) ∧
        VsRdG st (fun b => VsW K.toKLayout b ∧ ¬ VsX K b) s asid va :=
  fun _ _ _ asid va _ _ _ => ⟨spe_ne0T hV hag h0T asid va, vsRdXV hV hag he hvt asid va⟩

end walk

end Fl4ProofsA64.P2.E2EP
