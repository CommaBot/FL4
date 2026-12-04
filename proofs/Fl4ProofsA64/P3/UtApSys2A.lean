/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the entry-invariant bundle `UtAsmSysInA` of a RAM
creation without a reset**, with only A64 P1's creation top left as input (`arm`, `ko`, `j7at`: the post of
`utRt_j7TopA`). The bundle stays at the decode's state (`ArmQIVAt` is P1's statement there); what `utRt_sysInA` left
open comes from the record at the creation start (after the caller's restart write) and the scheduler bundle there.

* `utArgs_noChA`: a decode without a reset has a source with children, so every member is off-region (`UtOffRgA`).
* `utRt_tcbsNewA`, `utRt_scsNewA`: the grown heap's TCBs and SCs are the old ones and the new objects of type 1 / 5.
* `utRt_vsCrtKeptA`: a creation keeps every reachable VSpace word (they lie in `omega` objects, off the window).
* `utRt_vsRestartA`: the same across the caller's restart write, then both steps: `VsZ` and the pool set.
* `utRt_coreKeptA`: the old queue core at the creation end (`SchedSRA` at the start, the kept words).
* **`utRt_sysAllA`**: the bundle.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtApSysA
import Fl4ProofsA64.P3.UtApHeap2A
import Fl4ProofsA64.P3.UtFullJ7A
import Fl4ProofsA64.P3.DelVsKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- A decode's arguments without a reset: `ensure_no_children` did not succeed. -/
theorem utArgs_noChA {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {aligned nt us dest off win : U64}
    (h : UtArgs st s0 extra slot p sb fi dev false aligned nt us dest off win) :
    ¬ ∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v) := fun ch => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, iff, -⟩ := h
  exact absurd (iff.mpr ch) (by simp)

/-- Without a successful `ensure_no_children`, everything is off the source's region. -/
theorem utOffRg_noChA {s0 : S} {slot p sb : U64} (h : ¬ ∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v))
    (x : U64) : UtOffRgA st s0 slot p sb x := fun ch => absurd ch h

/-- The kind a creation gives a TCB. -/
theorem utNewKind_tcbA {n us : Nat} (h : newKind n us = some .tcb) : n = 1 := by
  unfold newKind at h
  split_ifs at h <;> simp_all

/-- The kind a creation gives an SC. -/
theorem utNewKind_scA {n us z : Nat} (h : newKind n us = some (.sc z)) : n = 5 ∧ z = us := by
  unfold newKind at h
  split_ifs at h <;> simp_all

/-- **The grown heap's TCBs.** -/
theorem utRt_tcbsNewA {H H' : Heap} {T : Set U64} {nt us aligned : U64} {win : Nat} (eT : H.tcbs = T)
    (hgrow : ∀ q k, H q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (hnew : ∀ j < win, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    H'.tcbs = T ∪ UtOfTyA 1 nt us aligned win := by
  ext t
  constructor
  · intro ht
    change H' t = some .tcb at ht
    rcases hex t _ ht with o | ⟨j, hj, e, hk⟩
    · exact Or.inl (eT ▸ o)
    · exact Or.inr ⟨utNewKind_tcbA hk, j, hj, e⟩
  · rintro (ht | ⟨e1, j, hj, rfl⟩)
    · rw [← eT] at ht
      exact hgrow t _ ht
    · exact hnew j hj _ (by unfold newKind; simp [e1])

/-- **The grown heap's SCs.** -/
theorem utRt_scsNewA {H H' : Heap} {C : Set U64} {nt us aligned : U64} {win : Nat} (eC : H.scs = C)
    (hgrow : ∀ q k, H q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (hnew : ∀ j < win, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k) :
    H'.scs = C ∪ UtOfTyA 5 nt us aligned win := by
  ext t
  constructor
  · rintro ⟨z, hz⟩
    rcases hex t _ hz with o | ⟨j, hj, e, hk⟩
    · exact Or.inl (eC ▸ ⟨z, o⟩)
    · exact Or.inr ⟨(utNewKind_scA hk).1, j, hj, e⟩
  · rintro (ht | ⟨e5, j, hj, rfl⟩)
    · rw [← eC] at ht
      obtain ⟨z, hz⟩ := ht
      exact ⟨z, hgrow t _ hz⟩
    · exact ⟨us.val, hnew j hj _ (by unfold newKind; simp [e5])⟩

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi : U64}
  {nt us aligned : U64} {win : Nat}

/-- **A RAM creation keeps the reachable VSpace words** (module docstring). -/
theorem utRt_vsCrtKeptA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win)) :
    ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := by
  intro b hb
  have vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s) := J.vsOk
  have Cl : UtClrA st Z H s aligned.val (aligned.val + win * 2 ^ (zA nt.val us).val) :=
    utRt_winClrA J hx hc h1 h2
  refine w.mem_eq (vr.al b hb) fun h => ?_
  rcases h with h | ⟨-, g1, g2⟩ | h | ⟨t, ht, h⟩
  · exact vr.os b hb h
  · obtain ⟨-, q, k, hq, -, i1, i2⟩ := vr.om b hb
    rcases Cl.obj q (2 ^ k.bits) (Or.inr (Or.inr (Or.inr ⟨k, hq, rfl⟩))) with g | g <;> omega
  · exact (utRt_omegaNeA J (vr.om b hb)).1 h
  · exact (utRt_omegaNeA J (vr.om b hb)).2 t ht h

/-- A reachable VSpace word is a word of `Pp ∪ Tb`. -/
theorem utVsR_subA {kb : U64} {s0 : S} {b : U64} (h : VsR kb (utVsPtA st Pp Tb Lv s0) b) : VsR kb (Pp ∪ Tb) b :=
  h.imp (fun ⟨q, hq, o, ho⟩ => ⟨q, utVsPtA_sub hq, o, ho⟩) id

/-- **The reachable VSpace words across the restart write and the creation** (module docstring): every reachable word
of the decode's state is kept, the typing holds at the creation start and the reachable set is unchanged there. -/
theorem utRt_vsRestartA {s0 s2 q : S}
    (ty : VsTyR st (L.ksb s0) (PoolSet st Pp s0) ∅ Tb Lv s0)
    (hvs : ∀ b, VsR (L.ksb s0) (utVsPtA st Pp Tb Lv s0) b → Aligned b ∧ b ≠ stA (L.curW s0))
    (hks2 : L.ksb s2 = L.ksb s0) (hr : ∀ b, Aligned b → b ≠ stA (L.curW s0) → L.mem s2 b = L.mem s0 b)
    (k2 : ∀ b, VsR (L.ksb s2) (utVsPtA st Pp Tb Lv s2) b → L.mem q b = L.mem s2 b)
    (hksq : L.ksb q = L.ksb s0) :
    VsZ st (L.ksb s0) (utVsPtA st Pp Tb Lv s0) s0 q ∧ PoolSet st Pp q = PoolSet st Pp s0 := by
  have k1 : ∀ b, VsR (L.ksb s0) (utVsPtA st Pp Tb Lv s0) b → L.mem s2 b = L.mem s0 b := fun b hb => by
    obtain ⟨al, ne⟩ := hvs b hb
    exact hr b al ne
  obtain ⟨-, ept⟩ := utVsPt_keepA ty hks2 k1
  have k : ∀ b, VsR (L.ksb s0) (utVsPtA st Pp Tb Lv s0) b → L.mem q b = L.mem s0 b := fun b hb => by
    have hb2 : VsR (L.ksb s2) (utVsPtA st Pp Tb Lv s2) b := by rw [hks2, ept]; exact hb
    rw [k2 b hb2]; exact k1 b hb
  exact ⟨VsZ.of_keep k, poolSet_keepA hksq k⟩

/-- **The old queue core at the creation end** (`utRt_fullSchedSRA`'s first step, on its own). -/
theorem utRt_coreKeptA {κ : U64 → U64} {s s' : S} (Hs : SchedSRA st Z m κ s σ) (hks : L.ksb s' = L.ksb s)
    (hm : ∀ a, Aligned a → SReadA st Z m s σ a → a ≠ nwA st s → L.mem s' a = L.mem s a)
    (hnode : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → o.val ≠ 88 →
      L.mem s' (L.nodeAt s c o) = L.mem s (L.nodeAt s c o)) :
    SchedCoreA st Z.T Z.Cs s' Z.Q Z.R := by
  have hT := Hs.core.tcbs
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k0, hk, -, h⟩ := Hs.csN
    exact (h 0#u64).2 (by simpa using hk)
  have tK : ∀ t ∈ Z.T, ∀ k : U64, (k = 3520#u64 ∨ k = 3448#u64 ∨ k = 3432#u64 ∨ k = 3464#u64 ∨ k = 3592#u64 ∨
      k = 3480#u64 ∨ k = 3488#u64) → L.mem s' (wa t k) = L.mem s (wa t k) := by
    intro t ht k hk
    have al : Aligned (wa t k) := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact field_aligned (hT t ht) (by simp) (by simp)
    have hr : SReadA st Z m s σ (wa t k) := Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, k, hk, rfl⟩)))
    refine hm _ al hr (fun e => ?_)
    have nd := Hs.core.nodes 0#u64 h0
    have f := (hT t ht).fits
    have kv : k.val < 4096 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have v : (wa t k).val = t.val + k.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    have w := congrArg UScalar.val e
    rw [v, nodeAt_val nd (by rw [debug_val]; omega), debug_val] at w
    rcases nd.disj t ht with g | g <;> omega
  exact Hs.core.agree hks (fun y hy => ⟨tK y hy 3480#u64 (by simp), tK y hy 3488#u64 (by simp)⟩)
    (fun c hc o h1 h2 h3 => hnode c hc o h1 h2 (by omega)) (fun y hy => tK y hy 3592#u64 (by simp))
    (fun y hy => tK y hy 3520#u64 (by simp)) (fun y hy => tK y hy 3448#u64 (by simp))

end

section all
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS OS1 U0 Ac0 Vn U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {N E0 Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n n' : Nat} {nA : U64} {J5 J5' J7' : JSlotA S} {s s2 q : S} {a a2 : A} {σ σ2 σ' : Fl4SpecA64.State Unit}
  {m m' : Fl4SpecA64.McState} {ia ie lo hi : Nat} {slot p sb fi aligned nt us dest off win : U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {G' : MdbGhostA} {P : ObjRef → Prop} {d : KernelObject}

/-- (record edit #8) A creation that keeps or zeroes the reachable VSpace words and grows `Tb` shrinks the reachable
set. -/
theorem utVsPtA_retypeA {Pp Tb Tb' : Set U64} {Lv : U64 → Nat} {s q : S}
    (h : VsTyR st (L.ksb s) (PoolSet st Pp s) ∅ Tb Lv s) (hk : L.ksb q = L.ksb s)
    (k : VsZ st (L.ksb s) (utVsPtA st Pp Tb Lv s) s q) (sub : Tb ⊆ Tb') :
    utVsPtA st Pp Tb' Lv q ⊆ utVsPtA st Pp Tb Lv s := by
  obtain ⟨ty, le⟩ := utVsZero_keepA h hk k
  rw [utVsPtA_growA ty sub]
  exact le

set_option maxHeartbeats 2000000 in
/-- **The entry-invariant bundle of a RAM creation without a reset** (module docstring). -/
theorem utRt_sysAllA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E0 Rp Bf stack κ n J5 (J7A st (J7R2A st ar nA)) s a σ m)
    (E : S1aRtIn st H Z.Cs OS U0 Ac0 s ia ie slot p sb fi false extra H H' OS1 s2 q lo hi aligned nt us dest off
      win)
    (noch : ¬ ∃ v, cdt.ensure_no_children st s slot = ok (.Ok v)) (hp : 0 < aligned.val)
    -- A64 P1's creation top (`utRt_j7TopA`)
    (arm : ArmQIVAt st H Z.Cs OS ia ie s H' (s1aRtSlots OS1 false nt us aligned win) Vn q)
    (ko : HeapKsOff H' (L.ksb s))
    (j7at : ∀ (Z'' : XSetsA) (σ'' : Fl4SpecA64.State Unit) (m'' : Fl4SpecA64.McState),
      UtJ7SplitA st Z Z'' (s1aRtSlots OS1 false nt us aligned win) s q slot p sb nt us aligned win.val →
        J7A st (J7R2A st ar nA) Z'' H' (s1aRtSlots OS1 false nt us aligned win) q σ'' m'')
    -- the caller's restart write
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hr : ∀ b, Aligned b → b ≠ stA (L.curW s) → L.mem s2 b = L.mem s b)
    -- the record and the creation at its start
    (J2 : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E0 Rp Bf stack κ n J5' J7' s2 a2 σ2 m)
    (hx : slot ∈ OS) (hc : capA st s2 slot = .Untyped p sb fi false)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s2 q (UtCrtWA st H OS s2 nt aligned (zA nt.val us) win.val))
    -- the grown heap
    (hgrow : ∀ q k, H q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (hnew : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    -- the scheduler bundle at the creation start
    (Sch : UtAsmSchedInA st Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) s2 q σ2 σ' m m'
      (UtOfTyA 1 nt us aligned win.val) (UtOfTyA 5 nt us aligned win.val) P d n') :
    (UtAsmSysInA st ar nA Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
        (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val)) H H' OS
      (s1aRtSlots OS1 false nt us aligned win) Vn (utUserA H' U) Pp
      (Tb ∪ UtSchedNewA nt us aligned win.val) Lv ia ie s q σ' m' slot p sb nt us aligned win.val
      (Tb := Tb)) ∧
    utVsPtA st Pp (Tb ∪ UtSchedNewA nt us aligned win.val) Lv q ⊆ utVsPtA st Pp Tb Lv s := by
  have ksq : L.ksb q = L.ksb s := E.ksb
  have ks2 : L.ksb s2 = L.ksb s := by rw [← Sch.hks]; exact ksq
  -- the split
  obtain ⟨-, -, -, -, -, -, vc0, -⟩ := J.j7
  have split : UtJ7SplitA st Z (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val)
      (UtOfTyA 5 nt us aligned win.val) (UtOfTyA 12 nt us aligned win.val))
      (s1aRtSlots OS1 false nt us aligned win) s q slot p sb nt us aligned win.val :=
    utRt_j7SplitA E rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl
      (fun r _ => utOffRg_noChA noch r) (fun r _ => ⟨utOffRg_noChA noch r, utOffRg_noChA noch _⟩) vc0
      (fun r h => h) (fun e r h => ⟨e, h⟩)
  -- the reachable VSpace words
  obtain ⟨vsk, hps⟩ := utRt_vsRestartA J.sys.ent.vs hvs ks2 hr (utRt_vsCrtKeptA J2 hx hc h1 h2 w) ksq
  refine ⟨?_, utVsPtA_retypeA J.sys.ent.vs ksq vsk Set.subset_union_left⟩
  -- the grown heap's TCBs
  have eT : H'.tcbs = Z.T ∪ UtOfTyA 1 nt us aligned win.val := utRt_tcbsNewA J.tcbs hgrow hex hnew
  have eC : H'.scs = Z.C ∪ UtOfTyA 5 nt us aligned win.val := utRt_scsNewA J.scs hgrow hex hnew
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k, hk, -, h⟩ := J.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  have core : SchedCoreA st Z.T Z.Cs q Z.Q Z.R := utRt_coreKeptA J2.sr Sch.hks Sch.hm Sch.hnode
  exact utRt_sysInA J E rfl hp (fun _ _ => rfl) arm ko j7at split rfl eT eC rfl rfl rfl eT h0 Sch.hTd Sch.hTa
    Sch.hTnode Sch.hTw core vsk hps

end all

end

end Fl4ProofsA64.P3
