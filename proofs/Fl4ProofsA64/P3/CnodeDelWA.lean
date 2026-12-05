/-
P3 (AArch64, A64-P3 CNode wave 2): **the deletion's `swap` / `empty` / `zomb` hypotheses at the relation**.

**`DelJWA AR Z s0 X`** is the loop invariant at the S3 relation: the kernel-state base and CPU of the entry state `s0`,
`JAtZAX` at the loop's ghost, and an extra invariant `X`. A zombie write, a zombie swap and an emptied slot keep it
as soon as they keep `X` (**`swapHyp_jA`**, **`emptyHyp_jA`**, **`zombieHyp_jA`**), so `DelHypsA` at the relation asks
only for the finaliser, preemption and cleanup hooks (**`delHypsA_jA`**).

`X` is where a Stage-3 producer's own invariant goes; the leaves of the deletion need nothing in it.

No named premise: the hooks and `X`'s steps are the Stage-3 hypotheses of `DelHypsA`.
-/
import Fl4ProofsA64.P3.CnodeDelFootA
import Fl4ProofsA64.P3.CnodeDelHookA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The loop invariant at the relation** (module docstring). -/
def DelJWA (AR : A → HwRootA → Prop) (Z : XSetsA) (s0 : S) (X : DelWA S A) : DelWA S A := fun s a σ G =>
  SameCoreA st s0 s ∧ (∃ m, JAtZAX (L := L) AR { Z with G := G } s a σ m) ∧ X s a σ G

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {T Ω Sg OS : Set U64} {s0 : S}

theorem swapHyp_jA (F : DelFootA st Z T Ω Sg OS s0) {X : DelWA S A} (hX : SwapHypA st T Z.th OS X) :
    SwapHypA st T Z.th OS (DelJWA (st := st) AR Z s0 X) := by
  intro s s' a σ σ' G sl p zt n hW h1 D D' hw hSS hm hA hz hne hcap hM
  obtain ⟨hk, ⟨m, J⟩, hx⟩ := hW
  have hxs : IsSlotA Z.th (cslotAddrA sl) := hA.isSlot D.place
  have hps : IsSlotA Z.th p := by
    have hzok := D.zw _ hxs p zt n hz
    have h := hzok.absSlot.isSlot D.place
    rwa [hzok.addr] at h
  refine ⟨hk.writes hw, ⟨m, F.slotWrites hk J hw hSS D'.rel D'.cdt (fun y hy => ?_) ?_⟩,
    hX s s' a σ σ' G sl p zt n hx h1 D D' hw hSS hm hA hz hne hcap hM⟩
  show CapObjOkA Z (capA st s' y)
  rw [hcap y (D.sub y hy)]
  split_ifs
  · exact J.capObj hps
  · exact J.capObj hxs
  · exact J.capObj hy
  · have tc : TabClosedA Z.th (L.mem s) (L.mem s') := TabClosedA.of_exch hxs hps
      (by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hxs), if_pos rfl])
      (by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hps), if_neg hne, if_pos rfl])
      (by intro y hy h1 h2
          rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hy), if_neg h1, if_neg h2])
    refine ⟨fun y hy ptr asid va mp h => ?_, tc.root, tc.pts.toE⟩
    rw [capAtA_eq, hcap y (D.sub y hy)] at h
    split_ifs at h
    · exact Or.inl ⟨_, hps, by rw [capAtA_eq]; exact h⟩
    · exact Or.inl ⟨_, hxs, by rw [capAtA_eq]; exact h⟩
    · exact Or.inl ⟨y, hy, by rw [capAtA_eq]; exact h⟩

theorem emptyHyp_jA (F : DelFootA st Z T Ω Sg OS s0) {X Xx : DelWA S A}
    {Rd : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop} (hX : EmptyHypA st T Z.th OS X Xx Rd) :
    EmptyHypA st T Z.th OS (DelJWA (st := st) AR Z s0 X) (DelJWA (st := st) AR Z s0 Xx) Rd := by
  intro s s' a σ σ' G sl hW hRd D D' hw hSS hm hA hn h0 hcap hM
  obtain ⟨hk, ⟨m, J⟩, hx⟩ := hW
  refine ⟨hk.writes hw, ⟨m, F.slotWrites hk J hw hSS D'.rel D'.cdt (fun y hy => ?_) ?_⟩,
    hX s s' a σ σ' G sl hx hRd D D' hw hSS hm hA hn h0 hcap hM⟩
  show CapObjOkA Z (capA st s' y)
  by_cases e : y = cslotAddrA sl
  · rw [e, h0]; exact CapObjOkA.null Z
  · rw [hcap y (D.sub y hy) e]; exact J.capObj hy
  · refine PtClosedA.of_cap fun y hy => ?_
    by_cases e : y = cslotAddrA sl
    · right
      rw [capAtA_eq, e, h0]
      exact NoVsCapA.null
    · left
      rw [capAtA_eq, capAtA_eq]
      exact hcap y (D.sub y hy) e

theorem zombieHyp_jA (F : DelFootA st Z T Ω Sg OS s0) {X : DelWA S A}
    {Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop} (hX : ZombieHypA st T Z.th OS X Rz) :
    ZombieHypA st T Z.th OS (DelJWA (st := st) AR Z s0 X) Rz := by
  intro s s' a σ σ' G sl p zt n hW hRz hz hnz D D' hw hSS hset hA hn hc hcap hM
  obtain ⟨hk, ⟨m, J⟩, hx⟩ := hW
  refine ⟨hk.writes hw, ⟨m, F.slotWrites hk J hw hSS D'.rel D'.cdt (fun y hy => ?_) ?_⟩,
    hX s s' a σ σ' G sl p zt n hx hRz hz hnz D D' hw hSS hset hA hn hc hcap hM⟩
  show CapObjOkA Z (capA st s' y)
  by_cases e : y = cslotAddrA sl
  · rw [e, hc]
    exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), trivial⟩
  · rw [hcap y (D.sub y hy) e]; exact J.capObj hy
  · refine PtClosedA.of_cap fun y hy => ?_
    by_cases e : y = cslotAddrA sl
    · right
      rw [capAtA_eq, e, hc]
      exact NoVsCapA.zombie _ _ _
    · left
      rw [capAtA_eq, capAtA_eq]
      exact hcap y (D.sub y hy) e

/-- **`DelHypsA` at the relation**: the hooks at `DelJWA`, and the extra invariant `X` kept by the loop's own slot
steps. -/
theorem delHypsA_jA {ar : machine.Arch A} (F : DelFootA st Z T Ω Sg OS s0) {Fn : FinFnA} {X Xx Xp : DelWA S A}
    {Rd Rz : S → A → Fl4SpecA64.State Unit → MdbGhostA → U64 → Prop}
    (agree : FinAgreeA Fn)
    (fin : FinHookA st ar Z.th OS Fn (DelJWA (st := st) AR Z s0 X) (DelJWA (st := st) AR Z s0 Xx) Rd Rz)
    (triv : RdTrivHypA st Z.th OS (DelJWA (st := st) AR Z s0 X) Rd)
    (pp : PPHypDA st ar Z.th OS (DelJWA (st := st) AR Z s0 X) (DelJWA (st := st) AR Z s0 Xp))
    (post : PostDelHypA st ar Z.th OS (DelJWA (st := st) AR Z s0 X))
    (zomb : ZombieHypA st T Z.th OS X Rz) (swap : SwapHypA st T Z.th OS X)
    (empty : EmptyHypA st T Z.th OS X Xx Rd) (wx : ∀ s a σ G, X s a σ G → Xx s a σ G) :
    DelHypsA st ar T Z.th OS Fn (DelJWA (st := st) AR Z s0 X) (DelJWA (st := st) AR Z s0 Xx)
      (DelJWA (st := st) AR Z s0 Xp) Rd Rz :=
  { agree := agree, fin := fin, triv := triv, pp := pp, post := post, zomb := zombieHyp_jA F zomb,
    swap := swapHyp_jA F swap, empty := emptyHyp_jA F empty,
    wx := fun s a σ G h => ⟨h.1, h.2.1, wx s a σ G h.2.2⟩ }

end

end

end Fl4ProofsA64.P3
