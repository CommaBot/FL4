/-
P3 (aarch64, A64 Stage 7, line S1-A, E2): **`VsUniqA` at `S1 \ {p}`** (the S1 twin of `VsUniqT2ShrinkA`) and the joint
record `JAtZAX` at the shrunk ghost.

* `walk_shrinkS1`: the walk of an address to a still-reachable entry of the shrunk walk stays inside `S1 \ {p}` (the
  forest property `inj1` identifies the shrunk path with the walk; `VsRelA` at `S1 \ {p}` supplies the tables'
  membership). The S1 twin of `walk_shrink1`, with the set shrunk instead of the memory changed.
* **`VsUniqA.shrinkS1`**: `VsUniqA th Pp (S1 \ {p}) …` from `VsUniqA th Pp S1 …`, `VsRelA` at `S1`, `Lv p ≠ 0` and
  "no reachable valid table descriptor of the shrunk walk names `p`" (`hno`, the hypothesis of `VsRelA.shrinkS1`). No new
  record field: the reachable-only `s1` suffices (`handoff/a64p7-r2-step0.md`). The caps are unchanged: the cap of `p`
  itself (still mapped at the shrink) is vacuous in `s1` at `ptr ∈ S1 \ {p}`; `out` is untouched here (its `ptr ∉ S1`
  strengthening is S1-C's TIGHTEN).
* **`JAtZAX.shrinkS1A`**: `JAtZAX` at `{ Z with S1 := Z.S1 \ {p} }` (only `pml`, `vs`, `ext`, `vsu` read `S1`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.VsShrinkS1A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section s1
variable {Pp S1 X Y T2 : Set U64} {Sh2 : U64 → Nat} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
  {σ : Fl4SpecA64.State Unit} {p : U64}

/-- **A Stage-1 walk survives the shrink of `S1` to `S1 \ {p}`** (module docstring). -/
theorem walk_shrinkS1 (R : VsRelA Pp S1 Lv X Y mem ksb σ) (R' : VsRelA Pp (S1 \ {p}) Lv X Y mem ksb σ)
    (F : VsForestA Pp S1 X Y T2 Sh2 mem ksb σ)
    {va t w : U64} {sh n : Nat} (W : WalkSlotA (S1TabA S1 Y) mem va t sh n w) (hn : n = 512)
    (ht : ∃ tag, VsPathA Pp S1 Y mem ksb tag sh t) (htb : S1TabA S1 Y t)
    (hw : S1EntryA Pp (S1 \ {p}) Y mem ksb w) :
    (∃ tag sh', VsPathA Pp (S1 \ {p}) Y mem ksb tag sh' t) ∧ WalkSlotA (S1TabA (S1 \ {p}) Y) mem va t sh n w := by
  have hT : S1 \ {p} ⊆ S1 := fun _ h => h.1
  revert ht htb hw hn
  induction W with
  | here t sh n =>
    intro hn ht htb hw
    refine ⟨?_, .here t sh n⟩
    obtain ⟨tag', sh', τ, i', hp', hτ, h12', hi', hwe⟩ := hw
    subst hn
    have := (peAF_injA_s (S1TabA.mod4k R (hτ.monoS1 hT)) (S1TabA.mod4k R htb) hi'
      (walkIdx_lt va sh 512 (by norm_num) (by norm_num)) hwe.symm).1
    subst this
    exact ⟨tag', sh', hp'⟩
  | @down t sh n w h3 h12 hc W' ih =>
    intro hn ht htb hw
    subst hn
    have hi := walkIdx_lt va sh 512 (by norm_num) (by norm_num)
    obtain ⟨tag, hpt⟩ := ht
    have hcTb := R.child_tb hpt htb h12 hi h3
    obtain ⟨⟨tag1, sh1, hp1⟩, hW'⟩ := ih rfl ⟨tag, .child hpt htb h12 hi h3⟩ hc hw
    have hold := R.path_props (.child hpt htb h12 hi h3)
    have hsh := (R.path_props hpt).2
    rcases hp1.inv with ⟨asid, h0, h39, hact, htg, hc1⟩ | ⟨asid, raw, h0, h30, hact, htg, hy, hq⟩ |
        ⟨tag0, sh0, t1, i1, h0, hp0, htb1, h121, hi1, hv1, hsh1, hq⟩
    · -- a native root cannot be the child of the walk
      have hnew := R'.path_props hp1
      rcases hold with ⟨-, ⟨-, -, hs'⟩ | ⟨-, hs30', y, hy, -, hyc⟩⟩
      · rcases hnew with ⟨-, ⟨-, -, hs⟩ | ⟨-, hs30, -⟩⟩ <;> rcases hsh with ⟨-, -, hs''⟩ | ⟨-, hs30'', -⟩ <;> omega
      · exact absurd hcTb (by rw [hyc]; exact R.ytb y hy)
    · -- a window's level-1 table is not in `S1`
      obtain ⟨y, hy, hyc⟩ : ∃ y ∈ Y, dTabA (mem (peAF t (walkIdx va sh 512))) = wa y 4096#u64 :=
        ⟨untagA raw, hy, hq⟩
      exact absurd hcTb (by rw [hyc]; exact R.ytb y hy)
    · have hcS : dTabA (mem (peAF t1 i1)) ∈ S1 := by rw [← hq]; exact hcTb
      have heq := F.inj1 tag0 tag sh0 sh t1 t i1 (walkIdx va sh 512) (hp0.monoS1 hT) (htb1.monoS1 hT) h121 hi1 hv1
        hpt htb h12 hi h3 hq.symm hcS
      have e1 := (peAF_injA_s (S1TabA.mod4k R (htb1.monoS1 hT)) (S1TabA.mod4k R htb) hi1 hi heq).1
      have hcS' : dTabA (mem (peAF t1 i1)) ∈ S1 \ {p} := R'.child_tb hp0 htb1 h121 hi1 hv1
      subst e1
      refine ⟨⟨tag0, sh0, hp0⟩, ?_⟩
      refine .down _ sh 512 w h3 h12 ?_ hW'
      rw [← heq]; exact Or.inl hcS'

/-- **`VsUniqA` at `S1 \ {p}`** (module docstring). -/
theorem VsUniqA.shrinkS1 {th : TypedHeapA} (U : VsUniqA th Pp S1 X Y T2 Sh2 mem ksb σ)
    (R : VsRelA Pp S1 Lv X Y mem ksb σ) (hlv : Lv p ≠ 0)
    (hno : ∀ w, S1EntryA Pp (S1 \ {p}) Y mem ksb w → (mem w &&& 3#u64) = 3#u64 → dTabA (mem w) ≠ p) :
    VsUniqA th Pp (S1 \ {p}) X Y T2 Sh2 mem ksb σ where
  t2 := U.t2
  s1 y hy ptr asid va hcap hP tag sh t i hpath htab h12 hi h3 hd := by
    have hT : S1 \ {p} ⊆ S1 := fun _ h => h.1
    have R' := R.shrinkS1 hlv hno
    obtain ⟨raw, hact, hw⟩ := U.s1 y hy ptr asid va hcap hP.1 tag sh t i (hpath.monoS1 hT) (htab.monoS1 hT) h12 hi h3 hd
    have hent : S1EntryA Pp (S1 \ {p}) Y mem ksb (peAF t i) := ⟨tag, sh, t, i, hpath, htab, h12, hi, rfl⟩
    refine ⟨raw, hact, ?_⟩
    rcases hw with ⟨h0, hr, hws⟩ | ⟨h2, hy2, hws⟩
    · have hrp : raw ≠ p := by
        have hpp := R.path_props (VsPathA.native hact h0 hr)
        rcases hpp.2 with ⟨-, -, hsh⟩ | ⟨h02, -⟩
        · intro e
          apply hlv
          rw [← e]
          omega
        · exact absurd h02 (by decide)
      exact Or.inl ⟨h0, ⟨hr, fun e => hrp (Set.mem_singleton_iff.1 e)⟩,
        (walk_shrinkS1 R R' U.forest hws rfl ⟨0#u64, .native hact h0 hr⟩ (Or.inl hr) hent).2⟩
    · exact Or.inr ⟨h2, hy2, (walk_shrinkS1 R R' U.forest hws rfl ⟨2#u64, .high hact h2 hy2⟩
        (Or.inr ⟨untagA raw, hy2, rfl⟩) hent).2⟩
  out y hy ptr asid va hcap := ⟨fun h => (U.out y hy ptr asid va hcap).1 h.1, (U.out y hy ptr asid va hcap).2⟩
  inj2 := U.inj2
  rootInj2 := U.rootInj2
  inj1 tag tag' sh sh' t t' i i' p1 tb1 h12 hi v1 p2 tb2 h12' hi' v2 hd hS :=
    let hT : S1 \ {p} ⊆ S1 := fun _ h => h.1
    U.inj1 tag tag' sh sh' t t' i i' (p1.monoS1 hT) (tb1.monoS1 hT) h12 hi v1
      (p2.monoS1 hT) (tb2.monoS1 hT) h12' hi' v2 hd hS.1
  rootInj1 := U.rootInj1
  rootOnce := U.rootOnce
  ptOnce := U.ptOnce

end s1

section joint
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **`JAtZAX` at `{ Z with S1 := Z.S1 \ {p} }`** (module docstring): `p` a non-root table (`hlv`), no reachable valid
table descriptor of the shrunk walk names it (`hno`). Only `pml`, `vs`, `ext`, `vsu` read `S1`. -/
theorem JAtZAX.shrinkS1A {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} (J : JAtZAX (L := L) AR Z s a σ m) {p : U64} (hlv : Z.Lv p ≠ 0)
    (hno : ∀ w, S1EntryA Z.Pp (Z.S1 \ {p}) Z.Y (L.mem s) (L.ksb s) w → (L.mem s w &&& 3#u64) = 3#u64 →
      dTabA (L.mem s w) ≠ p) :
    JAtZAX (L := L) AR { Z with S1 := Z.S1 \ {p} } s a σ m :=
  ⟨({ J.1 with
      pml := fun y hy p' mp asid hc =>
        ⟨⟨(J.1.pml y hy p' mp asid hc).1, fun e => hlv (by
          rw [← Set.mem_singleton_iff.1 e]; exact (J.1.pml y hy p' mp asid hc).2)⟩,
          (J.1.pml y hy p' mp asid hc).2⟩,
      vs := J.1.vs.shrinkS1 hlv hno,
      ext := J.1.ext.shrinkS1E (Tb' := Z.S1 \ {p}) (fun _ h => h.1),
      vsu := J.1.vsu.shrinkS1 J.1.vs hlv hno,
      rest := ⟨J.1.rest.rq, J.1.rest.rqDom, J.1.rest.rel, J.1.rest.consumed, J.1.rest.repr,
        J.1.rest.curDom, J.1.rest.domTime, J.1.rest.prio, J.1.rest.scMem, J.1.rest.refillMax⟩ } :
      JAtZA (L := L) AR { Z with S1 := Z.S1 \ {p} } s a σ m),
    ⟨J.2.1.obj, J.2.1.back, J.2.1.tcb, J.2.1.cap⟩, ⟨J.2.2.1.obj, J.2.2.1.back, J.2.2.1.cap⟩,
    ⟨J.2.2.2.obj, J.2.2.2.back, J.2.2.2.cap⟩⟩

end joint

end

end Fl4ProofsA64.P3
