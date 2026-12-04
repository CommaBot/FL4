/-
P3 (AArch64, delete hooks, contract §87): **the lift to `DelWTopA` / `DelWxTopA`** (`DelXA6` loop hooks carrying
`SchedValidA`).

* **`FinHookKA.topA`**: a finaliser hook at `DelJWQA (DelXA6 …) ∧ DelPpTimeA` is one at `DelWTopA` / `DelWxTopA`,
  given that the spec finaliser keeps `SchedValidA` on that kind.
* **`delWx_topA`** (`wx`), **`swapHyp_topA`**, **`zombieHyp_topA`**, **`emptyHyp_topA`**, **`delPp_topA`**, **`postDel_topA`**: the other fields of `DelHypsA` (`triv` is `rdTrivHyp_delRdA` at any `W`).
* **`finHookFrameSvA`** … **`finHookPoolSvA`**: the six VSpace hooks at `DelWTopA` (`SchedValidA` by
  `fl4FinaliseCap_akA`).

No named premise of its own. New module.
-/
import Fl4ProofsA64.P3.Stage3DelTopA
import Fl4ProofsA64.P3.Stage3DelSvAkA
import Fl4ProofsA64.P3.DelClockA
import Fl4ProofsA64.P3.DelIrqPostA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {ipa : U64}
  {Clock : A → MachineState → Prop} {s0 : S} {Rd Rz : S → A → State Unit → MdbGhostA → U64 → Prop}

/-- **A finaliser hook lifted to `DelWTopA`** (module docstring). -/
theorem FinHookKA.topA {k : FinKindA}
    (H' : FinHookKA st k ar Z.th OS fl4FinaliseCap
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st J7R2tA)) s a σ G ∧ DelPpTimeA Clock a σ) Rd Rz)
    (hS : ∀ (s : S) (a : A) (σ : State Unit) (G : MdbGhostA) (sl : CslotPtr) (c : capability.Cap) (ac : Cap),
      DStateA st Z.th OS s σ G → DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G →
      AbsSlotA Z.th sl → capA st s (cslotAddrA sl) = c → finKindA c = some k → CapEqA c ac →
      ∀ (d : Bool) (x : Cap × Cap) (σ' : State Unit), (d = true ↔ isFinalCap' ac σ) →
        (x, σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1 → SchedValidA σ') :
    FinHookKA st k ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) Rd Rz := by
  intro s a σ G sl c ac f D hW hsl hc hk hg hac hf
  have hW0 := hW
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW0
  refine WP.spec_mono (H' s a σ G sl c ac f D ⟨⟨sc, X⟩, T⟩ hsl hc hk hg hac hf) ?_
  rintro r ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨hWn, hWx⟩, hRd, hRz⟩
  have sv' := hS s a σ G sl c ac D hW hsl hc hk hac d _ σ' hd hmem
  refine ⟨h1, h2, h3, σ', G', ⟨d, hd, hmem⟩, D', hc', hoth, ⟨fun h => ?_, fun h => ?_⟩, hRd, hRz⟩
  · obtain ⟨⟨sc', X'⟩, T'⟩ := hWn h
    exact ⟨⟨sc', X', sv'⟩, T'⟩
  · obtain ⟨⟨sc', X'⟩, T'⟩ := hWx h
    exact ⟨⟨sc', X', sv'⟩, T'⟩

/-- **`wx`**: the loop's invariant gives the window's. -/
theorem delWx_topA (s : S) (a : A) (σ : State Unit) (G : MdbGhostA)
    (h : DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0 s a σ G) :
    DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0 s a σ G := by
  obtain ⟨⟨sc, ⟨⟨Q, R, hw, Ac, Bf, stack, J, X⟩, rest⟩, sv⟩, T⟩ := h
  exact ⟨⟨sc, ⟨⟨Q, R, hw, Ac, Bf, stack, J.mapJ7A fun _ _ => trivial, X⟩, rest⟩, sv⟩, T⟩

/-- **`SwapHypA` at `DelWTopA`**. -/
theorem swapHyp_topA (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    SwapHypA st H.tcbs Z.th OS (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0) := by
  intro s s' a σ σ' G sl p zt k hW h1 D D' w HS hm hA hz hne hcap M
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW
  have r := swapHyp_timeA (Clock := Clock) (swapHyp_delA (ipa := ipa) F) s s' a σ σ' G sl p zt k ⟨⟨sc, X⟩, T⟩ h1 D
    D' w HS hm hA hz hne hcap M
  exact ⟨⟨r.1.1, r.1.2, sv.ofSlot HS⟩, r.2⟩

/-- **`ZombieHypA` at `DelWTopA`**. -/
theorem zombieHyp_topA (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    ZombieHypA st H.tcbs Z.th OS (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelRzA st) := by
  intro s s' a σ σ' G sl p zt k hW hRz hZ hNZ D D' w HS hset hA hne hz hcap M
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW
  have r := zombieHyp_timeA (Clock := Clock) (zombieHyp_delA (ipa := ipa) F) s s' a σ σ' G sl p zt k ⟨⟨sc, X⟩, T⟩
    hRz hZ hNZ D D' w HS hset hA hne hz hcap M
  exact ⟨⟨r.1.1, r.1.2, sv.ofSlot HS⟩, r.2⟩

/-- **`EmptyHypA` at `DelWTopA` / `DelWxTopA`**. -/
theorem emptyHyp_topA {Rv : S → A → State Unit → MdbGhostA → U64 → Prop}
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    EmptyHypA st H.tcbs Z.th OS (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS ipa (RvVcA st OS Rv)) := by
  intro s s' a σ σ' G sl hW hRd D D' w HS hm hA hne h0 hcap M
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW
  have r := emptyHyp_timeA (Clock := Clock) (emptyHyp_delA (ipa := ipa) (Rv := Rv) F) s s' a σ σ' G sl ⟨⟨sc, X⟩, T⟩
    hRd D D' w HS hm hA hne h0 hcap M
  exact ⟨⟨r.1.1, r.1.2, sv.ofSlot HS⟩, r.2⟩

/-- **`PPHypDA` at `DelWTopA`**, from the one at `DelXA6` (`delPp_hookA`). -/
theorem delPp_topA
    (h : PPHypDA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ)
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ)) :
    PPHypDA st ar Z.th OS (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0) := by
  intro s a σ G D hW
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW
  refine WP.spec_mono (h s a σ G D ⟨⟨sc, X⟩, T⟩) ?_
  rintro r ⟨hc, σ', D', hr⟩
  refine ⟨hc, σ', D', ?_⟩
  rcases hr with ⟨e, hm, ⟨sc', X'⟩, T'⟩ | ⟨e, hm, ⟨sc', X'⟩, T'⟩
  · exact Or.inl ⟨e, hm, ⟨sc', X', sv.ofAk (preemptionPoint_akA σ _ hm)⟩, T'⟩
  · exact Or.inr ⟨e, hm, ⟨sc', X', sv.ofAk (preemptionPoint_akA σ _ hm)⟩, T'⟩

/-- **`PostDelHypA` at `DelWTopA`**, from the one at `DelXA6` (`postDelHookA`). -/
theorem postDel_topA
    (h : PostDelHypA st ar Z.th OS
      (fun s a σ G => DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st)
        (J7LA st (J7R2A st ar ipa))) s a σ G ∧ DelPpTimeA Clock a σ)) :
    PostDelHypA st ar Z.th OS (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0) := by
  intro s a σ G cl D hW hcl hne hwf hno
  obtain ⟨⟨sc, X, sv⟩, T⟩ := hW
  refine WP.spec_mono (h s a σ G cl D ⟨⟨sc, X⟩, T⟩ hcl hne hwf hno) ?_
  rintro r ⟨hc, σ', hm, D', ⟨sc', X'⟩, T'⟩
  obtain ⟨i, rfl⟩ : ∃ i, cl = .IrqHandler i := by
    cases cl <;> simp [CleanCapA] at hcl hne
    exact ⟨_, rfl⟩
  exact ⟨hc, σ', hm, D', ⟨sc', X', sv.ofAk (postCapDeletionIrq_akA _ σ _ hm)⟩, T'⟩

/-! ## The VSpace hooks -/

/-- The spec finaliser keeps `SchedValidA` on the six VSpace kinds. -/
theorem finSv_vsA {k : FinKindA}
    (hk : k = .frame ∨ k = .pageTable ∨ k = .pml4 ∨ k = .highVSpace ∨ k = .ept ∨ k = .asidPool)
    {c : capability.Cap} {ac : Cap} {d : Bool} {σ σ' : State Unit} {x : Cap × Cap} (hck : finKindA c = some k)
    (hac : CapEqA c ac) (sv : SchedValidA σ) (hmem : (x, σ') ∈ (fl4FinaliseCap (Z := Unit) ac d σ).1) :
    SchedValidA σ' := by
  have hA : ∃ y, ac = .archObjectCap y ∧ ∀ v, y ≠ .vcpuCap v := by
    rcases hac.eq_or_pt with e | ⟨p', a', v', e⟩
    · subst e
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> simp [finKindA] at hck <;>
        first
          | exact ⟨_, rfl, fun v h => by cases h⟩
          | exact ⟨_, rfl, fun v h => by unfold absFrameE at h; split at h <;> cases h⟩
    · exact ⟨_, e, fun v h => by cases h⟩
  obtain ⟨y, rfl, hy⟩ := hA
  exact sv.ofAk (fl4FinaliseCap_akA y hy d σ (x, σ') hmem)

/-- **The frame hook at `DelWTopA`**. -/
theorem finHookFrameSvA [PlainStore st] (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (hIpa : ∀ a, S2IpaE ar a) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .frame ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) :=
  FinHookKA.topA (finHookFrameTA hA hPl K Da hIpa s0 hT hbf Rv)
    fun _ _ _ _ _ _ _ _ W _ _ hck hac _ _ _ _ hm => finSv_vsA (by simp) hck hac W.1.2.2 hm

/-- **The pageTable hook at `DelWTopA`**. -/
theorem finHookPtSvA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (hIpa : ∀ a, S2IpaE ar a) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .pageTable ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) :=
  FinHookKA.topA (finHookPtTA hA hPl K Da hIpa s0 hT hbf Rv)
    fun _ _ _ _ _ _ _ _ W _ _ hck hac _ _ _ _ hm => finSv_vsA (by simp) hck hac W.1.2.2 hm

/-- **The pml4 hook at `DelWTopA`**. -/
theorem finHookPml4SvA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .pml4 ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) :=
  FinHookKA.topA (finHookPml4TA hA hPl K Da s0 hT hbf Rv)
    fun _ _ _ _ _ _ _ _ W _ _ hck hac _ _ _ _ hm => finSv_vsA (by simp) hck hac W.1.2.2 hm

/-- **The highVSpace hook at `DelWTopA`**. -/
theorem finHookHighSvA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .highVSpace ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) :=
  FinHookKA.topA (finHookHighTA hA hPl K Da s0 hT hbf Rv)
    fun _ _ _ _ _ _ _ _ W _ _ hck hac _ _ _ _ hm => finSv_vsA (by simp) hck hac W.1.2.2 hm

/-- **The ept hook at `DelWTopA`**. -/
theorem finHookEptSvA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S)
    (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hbf : DelBufOffA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (J5A st) (J7LA st (J7R2A st ar hPl.ipa)))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .ept ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) :=
  FinHookKA.topA (finHookEptTA hA hPl K Da s0 hT hbf Rv)
    fun _ _ _ _ _ _ _ _ W _ _ hck hac _ _ _ _ hm => finSv_vsA (by simp) hck hac W.1.2.2 hm

/-- **The asidPool hook at `DelWTopA`**. -/
theorem finHookPoolSvA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (K : ArchKeepsA ar AR)
    (Da : DelArchA st ar AR Clock) (s0 : S) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s0))
    (hYAs : ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s0) (peAF y j))
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    FinHookKA st .asidPool ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar hPl.ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS hPl.ipa Rv) (DelRzA st) :=
  FinHookKA.topA (finHookPoolTA hA hPl K Da s0 hT hYAs Rv)
    fun _ _ _ _ _ _ _ _ W _ _ hck hac _ _ _ _ hm => finSv_vsA (by simp) hck hac W.1.2.2 hm

end

end

end Fl4ProofsA64.P3
