/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2b, `archFinaliseCap`** (l4v `arch_finalise_cap_reads_respects`, `delete_asid_reads_respects`,
`delete_asid_pool_reads_respects`, `fpu_release_reads_respects`).

`deleteAsidPool`: the table entry agrees (an ASID of the subject in the pool's range); the invalidation loop changes no observed state, so it
need not run in step; the entry is cleared; `setVmRoot` writes only CR3. `deleteAsid`: the table and pool entries of the subject's ASID agree
(`EquivAsidX`). The unmaps are `ConfVsUnmapAX`/`BX`. Premises: `[S] FinArchPre` (label facts of the cap), `PasRefined`, `RootAlignedA`,
`VsAligned`, `[P] X86HwP`. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfVsUnmapAX
import Fl4Proofs.P4.ConfVsUnmapBX
import Fl4Proofs.P4.ConfAsidPoolX
import Fl4Proofs.P4.ConfArchSwBaseX
import Fl4Proofs.P4.ConfFpuRRX
import Fl4Proofs.P4.AcVsDel
import Fl4Proofs.P4.AcIpcPush

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- `m` changes only the unobserved part of the machine state. -/
def XfaSil {α : Type} (m : SMonad DetExt α) : Prop := ∀ s y, y ∈ (m s).1 → ∃ ms, y.2 = { s with machineState := ms } ∧
  XcbMKeep s.machineState ms ∧ readFpuStateVal ms.machineStateRest = readFpuStateVal s.machineState.machineStateRest ∧
  ms.fpuEnabled = s.machineState.fpuEnabled

theorem XfaSil.ro {α : Type} {m : SMonad DetExt α} (h : ∀ s y, y ∈ (m s).1 → y.2 = s) : XfaSil m :=
  fun s y hy => ⟨s.machineState, by rw [h s y hy], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem XfaSil.bind {α β : Type} {m : SMonad DetExt α} {f : α → SMonad DetExt β} (hm : XfaSil m) (hf : ∀ a, XfaSil (f a)) :
    XfaSil (m >>= f : SMonad DetExt β) := fun s y hy => by
  obtain ⟨z, hz, hy'⟩ := bind_mem hy
  obtain ⟨a, e1, k1, r1, n1⟩ := hm s z hz
  obtain ⟨b, e2, k2, r2, n2⟩ := hf z.1 z.2 y hy'
  rw [e1] at e2 k2 r2 n2
  exact ⟨b, e2, ⟨k2.mem.trans k1.mem, k2.dev.trans k1.dev, k2.masks.trans k1.masks, k2.irqState.trans k1.irqState,
    k2.timeState.trans k1.timeState, k2.lastTime.trans k1.lastTime⟩, r2.trans r1, n2.trans n1⟩

theorem xfa_invalidate [X86HwP] (a : Asid) (p : ObjRef) : XfaSil (hwAsidInvalidate a p : SMonad DetExt Unit) := fun s y hy => by
  obtain ⟨m, hm, e⟩ := xcb_mop_mem hy
  obtain ⟨k, r, n⟩ := xcb_lift (X86HwP.laws.asid _ _) (y := (y.1, m)) hm
  exact ⟨m, e, k, r, n⟩

theorem xfa_mapM {α β : Type} {f : α → SMonad DetExt β} (hf : ∀ a, XfaSil (f a)) : ∀ xs : List α, XfaSil (NonDet.mapM f xs)
  | [] => XfaSil.ro fun _ _ hy => by rw [show _ = _ from hy]
  | a :: xs => XfaSil.bind (hf a) fun _ => XfaSil.bind (xfa_mapM hf xs) fun _ => XfaSil.ro fun _ _ hy => by rw [show _ = _ from hy]

/-- Silent steps on both sides keep the equivalences, whether or not they are the same step. -/
theorem XfaSil.pair {α β : Type} {m : SMonad DetExt α} {n : SMonad DetExt β} (hm : XfaSil m) (hn : XfaSil n) {aag : PASX L} {l : L}
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {x : α × State DetExt} (hx : x ∈ (m s).1)
    {y : β × State DetExt} (hy : y ∈ (n t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨a, e, k, r, en⟩ := hm s x hx
  obtain ⟨b, e', k', r', en'⟩ := hn t y hy
  have hF : XcbFpuStep s.machineState t.machineState a b := fun h1 h2 => by rw [r, r', en, en']; exact ⟨h1, h2⟩
  rw [e, e']
  exact ⟨xcb_reads_machine hI k k' hF, fun hc => xcb_states_machine (hA hc) k k' hF⟩

/-- A run of a silent loop, with the loop's function read off the membership. -/
theorem xfa_loop {α β : Type} {f : α → SMonad DetExt β} {xs : List α} {s : State DetExt} {y : List β × State DetExt}
    (hy : y ∈ (NonDet.mapM f xs s).1) (hf : ∀ a, XfaSil (f a)) : XfaSil (NonDet.mapM f xs) ∧ ∃ ms, y.2 = { s with machineState := ms } :=
  ⟨xfa_mapM hf xs, (xfa_mapM hf xs s y hy).imp fun _ h => h.1⟩

/-- `setVmRoot` of any threads in the two runs. -/
theorem xfa_setVmRoot_pair {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (a b : ObjRef) {x y : Unit × State DetExt} (hx : x ∈ ((setVmRoot a : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setVmRoot b : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨c, ex⟩ := xas_setVmRoot a s x hx
  obtain ⟨d, ey⟩ := xas_setVmRoot b t y hy
  rw [ex, ey]
  exact ⟨xcb_reads_cr3 hI c d, xcb_affects_cr3 hA c d⟩

/-- The state with the ASID-table entry `h` cleared. -/
def xfaTab (s : State DetExt) (h : AsidHighIndex) : State DetExt :=
  { s with archState := { s.archState with x64AsidTable := Function.update s.archState.x64AsidTable h none } }

theorem xfa_states_tab {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (i : AsidHighIndex) :
    StatesEquivForX P Q R S T (xfaTab s i) (xfaTab t i) := by
  refine { h with asids := fun a hne hr => ?_ }
  obtain ⟨h1, h2⟩ := h.asids a hne hr
  by_cases e : asidHighBitsOf a = i
  · have z : ∀ u : State DetExt, (xfaTab u i).archState.x64AsidTable (asidHighBitsOf a) = none := fun u => by
      simp [xfaTab, e]
    exact ⟨by rw [z, z], fun p hp => by rw [z] at hp; cases hp⟩
  · have z : ∀ u : State DetExt, (xfaTab u i).archState.x64AsidTable (asidHighBitsOf a) =
        u.archState.x64AsidTable (asidHighBitsOf a) := fun u => by simp [xfaTab, Function.update_of_ne e]
    exact ⟨by rw [z, z]; exact h1, fun p hp => h2 p (by rw [z] at hp; exact hp)⟩

theorem XfaSil.when {c : Prop} [Decidable c] {m : SMonad DetExt Unit} (hm : XfaSil m) : XfaSil (NonDet.when c m) := by
  unfold NonDet.when
  split
  · exact hm
  · exact XfaSil.ro fun _ _ hy => by rw [show _ = _ from hy]

/-- `delete_asid_pool`: the pool's range holds an ASID of the subject. -/
theorem deleteAsidPool_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {base : Asid} (ptr : ObjRef)
    (ha : ∃ a, a ≠ 0 ∧ asidHighBitsOf a = asidHighBitsOf base ∧ aag.asidAbs a = aag.subject) :
    ERun aag l (deleteAsidPool base ptr : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  obtain ⟨a, hne, hhi, hs⟩ := ha
  have htab : s.archState.x64AsidTable (asidHighBitsOf base) = t.archState.x64AsidTable (asidHighBitsOf base) := by
    rw [← hhi]; exact ((hI.states _ SubjectReads.lrefl).asids a hne hs).1
  unfold deleteAsidPool at hx hy
  obtain ⟨y1, h1, hx1⟩ := bind_mem hx
  obtain ⟨z1, g1, hy1⟩ := bind_mem hy
  have e1 : y1 = ((), s) := h1.2
  have e1' : z1 = ((), t) := g1.2
  subst e1 e1'
  obtain ⟨y2, h2, hx2⟩ := bind_mem hx1
  obtain ⟨z2, g2, hy2⟩ := bind_mem hy1
  have e2 : y2 = (s.archState.x64AsidTable, s) := h2
  have e2' : z2 = (t.archState.x64AsidTable, t) := g2
  subst e2 e2'
  rcases when_memS hx2 with ⟨hc, hx3⟩ | ⟨hc, ex⟩ <;> rcases when_memS hy2 with ⟨hc', hy3⟩ | ⟨hc', ey⟩
  rotate_left
  · exact absurd (htab.symm.trans hc) hc'
  · exact absurd (htab.trans hc') hc
  · rw [ex, ey]; exact ⟨hI, hA⟩
  obtain ⟨y4, h4, hx4⟩ := bind_mem hx3
  obtain ⟨z4, g4, hy4⟩ := bind_mem hy3
  have s4 : y4.2 = s := (getAsidPool_mem h4).2
  have t4 : z4.2 = t := (getAsidPool_mem g4).2
  obtain ⟨y5, h5, hx5⟩ := bind_mem hx4
  obtain ⟨z5, g5, hy5⟩ := bind_mem hy4
  rw [s4] at h5
  rw [t4] at g5
  obtain ⟨sx, m, em⟩ := xfa_loop h5 (fun _ => XfaSil.when (xfa_invalidate _ _))
  obtain ⟨sy, n, en⟩ := xfa_loop g5 (fun _ => XfaSil.when (xfa_invalidate _ _))
  obtain ⟨hI5, hA5⟩ := XfaSil.pair sx sy hI hA h5 g5
  obtain ⟨y6, h6, hx6⟩ := bind_mem hx5
  obtain ⟨z6, g6, hy6⟩ := bind_mem hy5
  have e6 := pure_mem h6
  have e6' := pure_mem g6
  subst e6 e6'
  obtain ⟨y7, h7, hx7⟩ := bind_mem hx6
  obtain ⟨z7, g7, hy7⟩ := bind_mem hy6
  have s7 : y7.2 = xfaTab y5.2 (asidHighBitsOf base) := by rw [show y7 = _ from h7, em]; rfl
  have t7 : z7.2 = xfaTab z5.2 (asidHighBitsOf base) := by rw [show z7 = _ from g7, en]; rfl
  obtain ⟨y8, h8, hx8⟩ := bind_mem hx7
  obtain ⟨z8, g8, hy8⟩ := bind_mem hy7
  have s8 : y8.2 = y7.2 := by rw [show y8 = _ from h8]
  have t8 : z8.2 = z7.2 := by rw [show z8 = _ from g8]
  rw [s8, s7] at hx8
  rw [t8, t7] at hy8
  exact xfa_setVmRoot_pair (s := xfaTab y5.2 _) (t := xfaTab z5.2 _) { hI5 with states := fun d hd => xfa_states_tab (hI5.states d hd) _ }
    (fun hc => xfa_states_tab (hA5 hc) _) _ _ hx8 hy8

/-- Both runs clear one entry of the pool at `p`. -/
theorem xfa_poolWrite {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} {q q' : AsidLowIndex → Option ObjRef} (hk : s.kheap p = some (.archObj (.asidPool q)))
    (hk' : t.kheap p = some (.archObj (.asidPool q'))) {i : AsidLowIndex} {x y : Unit × State DetExt}
    (hx : x ∈ ((setAsidPool p (Function.update q i none) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setAsidPool p (Function.update q' i none) : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold setAsidPool at hx hy
  obtain ⟨o, -, ex⟩ := setObject_memC hx
  obtain ⟨o', -, ey⟩ := setObject_memC hy
  rw [ex, ey]
  exact ⟨{ hI with states := fun d hd => xca_states (hI.states d hd) hk hk' _ _ }, fun hc => xca_states (hA hc) hk hk' _ _⟩

/-- The branch of `delete_asid` that removes the entry: invalidate, rewrite the pool, reload CR3. -/
theorem xfa_asidTail [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (asid : Asid) (pml4 p entry : ObjRef) {q q' : AsidLowIndex → Option ObjRef}
    (hk : s.kheap p = some (.archObj (.asidPool q))) (hk' : t.kheap p = some (.archObj (.asidPool q')))
    {x y : Unit × State DetExt}
    (hx : x ∈ ((do
      if entry &&& 1 = 0 then hwAsidInvalidate asid pml4 else pure ()
      let pool' ← pure (Function.update q (asidLowBitsOf asid) none)
      setAsidPool p pool'
      if entry &&& 1 = 0 then do
        let tcb ← NonDet.gets fun s : State DetExt => s.curThread
        setVmRoot tcb
      else pure () : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((do
      if entry &&& 1 = 0 then hwAsidInvalidate asid pml4 else pure ()
      let pool' ← pure (Function.update q' (asidLowBitsOf asid) none)
      setAsidPool p pool'
      if entry &&& 1 = 0 then do
        let tcb ← NonDet.gets fun s : State DetExt => s.curThread
        setVmRoot tcb
      else pure () : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  by_cases h0 : entry &&& 1 = 0
  · simp only [h0, if_true] at hx hy
    obtain ⟨y4, h4, hx4⟩ := bind_mem hx
    obtain ⟨z4, g4, hy4⟩ := bind_mem hy
    obtain ⟨hI4, hA4⟩ := XfaSil.pair (xfa_invalidate asid pml4) (xfa_invalidate asid pml4) hI hA h4 g4
    obtain ⟨m, em, -⟩ := xfa_invalidate asid pml4 s y4 h4
    obtain ⟨n, en, -⟩ := xfa_invalidate asid pml4 t z4 g4
    obtain ⟨y5, h5, hx5⟩ := bind_mem hx4
    obtain ⟨z5, g5, hy5⟩ := bind_mem hy4
    rw [pure_mem h5] at hx5
    rw [pure_mem g5] at hy5
    obtain ⟨y6, h6, hx6⟩ := bind_mem hx5
    obtain ⟨z6, g6, hy6⟩ := bind_mem hy5
    obtain ⟨hI6, hA6⟩ := xfa_poolWrite hI4 hA4 (show y4.2.kheap p = _ by rw [em]; exact hk)
      (show z4.2.kheap p = _ by rw [en]; exact hk') h6 g6
    obtain ⟨y7, h7, hx7⟩ := bind_mem hx6
    obtain ⟨z7, g7, hy7⟩ := bind_mem hy6
    have s7 : y7.2 = y6.2 := by rw [show y7 = _ from h7]
    have t7 : z7.2 = z6.2 := by rw [show z7 = _ from g7]
    rw [s7] at hx7
    rw [t7] at hy7
    exact xfa_setVmRoot_pair hI6 hA6 _ _ hx7 hy7
  · simp only [h0, if_false] at hx hy
    obtain ⟨y5, h5, hx5⟩ := bind_mem hx
    obtain ⟨z5, g5, hy5⟩ := bind_mem hy
    rw [pure_mem h5] at hx5
    rw [pure_mem g5] at hy5
    obtain ⟨y6, h6, hx6⟩ := bind_mem hx5
    obtain ⟨z6, g6, hy6⟩ := bind_mem hy5
    obtain ⟨hI6, hA6⟩ := xfa_poolWrite hI hA hk hk' h6 g6
    rw [pure_mem hx6, pure_mem hy6]; exact ⟨hI6, hA6⟩

/-- `delete_asid` of a non-zero ASID of the subject. -/
theorem deleteAsid_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {asid : Asid} (pml4 : ObjRef) (hne : asid ≠ 0) (hs : aag.asidAbs asid = aag.subject) :
    ERun aag l (deleteAsid asid pml4 : SMonad DetExt Unit) s t := by
  intro x hx y hy
  refine ⟨Subsingleton.elim _ _, ?_⟩
  have hE : EquivAsidX asid s t := (hI.states _ SubjectReads.lrefl).asids asid hne hs
  unfold deleteAsid at hx hy
  obtain ⟨y1, h1, hx1⟩ := bind_mem hx
  obtain ⟨z1, g1, hy1⟩ := bind_mem hy
  have e1 : y1 = (s.archState.x64AsidTable, s) := h1
  have e1' : z1 = (t.archState.x64AsidTable, t) := g1
  subst e1 e1'
  dsimp only at hx1 hy1
  rw [← hE.1] at hy1
  cases htab : s.archState.x64AsidTable (asidHighBitsOf asid) with
  | none =>
    rw [htab] at hx1 hy1
    rw [pure_mem hx1, pure_mem hy1]; exact ⟨hI, hA⟩
  | some p =>
    rw [htab] at hx1 hy1
    obtain ⟨y2, h2, hx2⟩ := bind_mem hx1
    obtain ⟨z2, g2, hy2⟩ := bind_mem hy1
    obtain ⟨hk, e2⟩ := getAsidPool_mem h2
    obtain ⟨hk', e2'⟩ := getAsidPool_mem g2
    have hq : y2.1 (asidLowBitsOf asid) = z2.1 (asidLowBitsOf asid) :=
      (hE.2 p htab).2 _ _ (by simp [asidPoolOfX, hk]) (by simp [asidPoolOfX, hk'])
    rw [e2] at hx2
    rw [e2'] at hy2
    rw [← hq] at hy2
    cases hent : y2.1 (asidLowBitsOf asid) with
    | none =>
      rw [hent] at hx2 hy2
      rw [pure_mem hx2, pure_mem hy2]; exact ⟨hI, hA⟩
    | some entry =>
      rw [hent] at hx2 hy2
      rcases when_memS hx2 with ⟨hc, hx3⟩ | ⟨hc, ex⟩ <;> rcases when_memS hy2 with ⟨hc', hy3⟩ | ⟨hc', ey⟩
      rotate_left
      · exact absurd hc hc'
      · exact absurd hc' hc
      · rw [ex, ey]; exact ⟨hI, hA⟩
      exact xfa_asidTail hI hA asid pml4 p entry hk hk' hx3 hy3

end

end Fl4Proofs.P4
