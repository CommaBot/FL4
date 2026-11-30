/-
P3 (line mmuAD, gen 42b63, the Architect's ruling 08:57Z item 1, option (A)): **the VM record across a CNode-only
step** (Copy / Mint / Move / Mutate / Rotate), from the slot fact **`CnVtx`** — one generic preservation lemma for the
VCPU and EPT records, no cap kind excluded.

* **`vkeyF`**: the VT-x / thread view of an FL4 cap — a `Thread` / `Vcpu` cap's object, an `Ept` cap's table, level
  and (when mapped) ASID and guest address, an EPT-mapped frame cap's ASID and guest address; `none` for every other
  cap. It is what the spec's `absCap` keeps of these caps (P3/VmCnodeVtxSpec's `vkey_abs`), so it can be read off a
  spec run through `CRel`.
* **`CnVtx th m m'`**: an injective, onto relabelling `g` of the slots such that each slot `y` after has the view of
  `g y` before, or `g y` was empty before and `y` holds a copy: no VT-x view, or the view of some slot before and
  neither an unmapped `Ept` cap nor an EPT-mapped frame cap (`NewOK`; FL4's `derive_cap`, objects.rs l. 208-239: an
  unmapped table cap is rejected, a frame comes out unmapped and non-EPT). A move / rotate carries every cap to its
  image along `g` (so every `Vcpu`, `Thread`, mapped `Ept` cap before is still in a slot after: `CnVtx.surv`).
* **`VcpuCore.ofCn`** (P3/EptDelRoot's `VcpuCore.ofSlots`: `JExtVcpu`, `VCappedM`, `TCappedM` from the views and
  their survival; `RngOne` by `mdbStep_rngOne`), **`EptCore.ofCn`** (P3/EptCore's `EptCore.frameGA` along `g`:
  `EptCapL`, `JExtEpt` (`cap`, `EptVTop`, `EptANz`), `UnmappedEmpty`; `EptNamed` by `EptNamed.keep` / `rootK`, an
  unmapped cap's table being no tagged root by `UnmappedEmpty` before), **`VmEptState.ofCn`** (with the base after).

No named premise. New file.
-/
import Fl4Proofs.P3.VmCnodeRD
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-- **The VT-x / thread view of an FL4 cap** (module docstring). -/
def vkeyF : capability.Cap → Option (Nat × U64 × U64 × Option (U64 × U64))
  | .Thread t => some (0, t, 0#u64, none)
  | .Vcpu w => some (1, w, 0#u64, none)
  | .Ept p l m a v => some (2, p, l, if m then some (a, v) else none)
  | .Frame _ _ _ _ true true a v => some (3, 0#u64, 0#u64, some (a, v))
  | _ => none

theorem vkeyF_some {c : capability.Cap} {k : Nat × U64 × U64 × Option (U64 × U64)} (h : vkeyF c = some k) :
    (∃ t, c = .Thread t ∧ k = (0, t, 0#u64, none)) ∨ (∃ w, c = .Vcpu w ∧ k = (1, w, 0#u64, none)) ∨
    (∃ p l m a v, c = .Ept p l m a v ∧ k = (2, p, l, if m then some (a, v) else none)) ∨
    (∃ p sz r d a v, c = .Frame p sz r d true true a v ∧ k = (3, 0#u64, 0#u64, some (a, v))) := by
  cases c with
  | Thread t => exact Or.inl ⟨t, rfl, (Option.some.inj h).symm⟩
  | Vcpu w => exact Or.inr (Or.inl ⟨w, rfl, (Option.some.inj h).symm⟩)
  | Ept p l m a v => exact Or.inr (Or.inr (Or.inl ⟨p, l, m, a, v, rfl, (Option.some.inj h).symm⟩))
  | Frame p sz r d m e a v =>
    cases m <;> cases e <;> simp only [vkeyF, reduceCtorEq] at h
    exact Or.inr (Or.inr (Or.inr ⟨p, sz, r, d, a, v, rfl, (Option.some.inj h).symm⟩))
  | _ => simp only [vkeyF, reduceCtorEq] at h

theorem vkeyF_thread {c : capability.Cap} {t : U64} (h : vkeyF c = some (0, t, 0#u64, none)) : c = .Thread t := by
  rcases vkeyF_some h with ⟨t', rfl, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  all_goals first | omega | rw [e.2.1]

theorem vkeyF_vcpu {c : capability.Cap} {w : U64} (h : vkeyF c = some (1, w, 0#u64, none)) : c = .Vcpu w := by
  rcases vkeyF_some h with ⟨_, _, e⟩ | ⟨w', rfl, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  all_goals first | omega | rw [e.2.1]

theorem vkeyF_ept {c : capability.Cap} {p l : U64} {md : Option (U64 × U64)} (h : vkeyF c = some (2, p, l, md)) :
    ∃ mm a v, c = .Ept p l mm a v ∧ md = if mm then some (a, v) else none := by
  rcases vkeyF_some h with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨p', l', m', a', v', rfl, e⟩ | ⟨_, _, _, _, _, _, _, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  all_goals first | omega | (obtain ⟨_, rfl, rfl, rfl⟩ := e; exact ⟨_, _, _, rfl, rfl⟩)

theorem vkeyF_frame {c : capability.Cap} {q r : U64} {md : Option (U64 × U64)} (h : vkeyF c = some (3, q, r, md)) :
    ∃ p sz rr d a v, c = .Frame p sz rr d true true a v ∧ md = some (a, v) := by
  rcases vkeyF_some h with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ | ⟨p, sz, rr, d, a, v, rfl, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  all_goals first | omega | exact ⟨_, _, _, _, _, _, rfl, e.2.2.2⟩

theorem md_eq {m m' : Bool} {a v a' v' : U64}
    (h : (if m then some (a, v) else none) = (if m' then some (a', v') else none)) :
    m = m' ∧ (m = true → a = a' ∧ v = v') := by
  cases m <;> cases m' <;> simp_all

/-- **A slot's cap made by a copy** (module docstring): neither an unmapped `Ept` cap nor an EPT-mapped frame cap. -/
def NewOK (c : capability.Cap) : Prop :=
  (∀ p l a v, c ≠ .Ept p l false a v) ∧ ∀ p sz r d a v, c ≠ .Frame p sz r d true true a v

/-- **The slot fact of a CNode-only step** (module docstring). -/
def CnVtx (th : TypedHeap) (m m' : U64 → U64) : Prop :=
  ∃ g : U64 → U64, (∀ y, IsSlot th y → IsSlot th (g y)) ∧
    (∀ y y', IsSlot th y → IsSlot th y' → g y = g y' → y = y') ∧ (∀ y, IsSlot th y → ∃ y', IsSlot th y' ∧ g y' = y) ∧
    ∀ y, IsSlot th y → vkeyF (capV m' y) = vkeyF (capV m (g y)) ∨
      (capV m (g y) = .Null ∧ ∃ y0, IsSlot th y0 ∧ (vkeyF (capV m' y) = none ∨
        (vkeyF (capV m' y) = vkeyF (capV m y0) ∧ NewOK (capV m' y))))

section
variable {th : TypedHeap} {m m' : U64 → U64}

/-- **A cap with a VT-x view before survives at some slot**, when the view fixes the cap (`Thread`, `Vcpu`, a mapped
`Ept` cap). -/
theorem CnVtx.surv (h : CnVtx th m m') {c : capability.Cap} (hn : vkeyF c ≠ none)
    (hx : ∀ c', vkeyF c' = vkeyF c → c' = c) {y0 : U64} (hy0 : IsSlot th y0) (hc : capV m y0 = c) :
    ∃ y, IsSlot th y ∧ capV m' y = c := by
  obtain ⟨g, -, -, hsur, hr⟩ := h
  obtain ⟨y, hy, rfl⟩ := hsur y0 hy0
  refine ⟨y, hy, ?_⟩
  rcases hr y hy with e | ⟨e, -⟩
  · exact hx _ (e.trans (by rw [hc]))
  · rw [e] at hc; subst hc; exact absurd rfl hn

/-- **A cap with a VT-x view after has its view at some slot before.** -/
theorem CnVtx.back (h : CnVtx th m m') {y : U64} (hy : IsSlot th y) (hn : vkeyF (capV m' y) ≠ none) :
    ∃ y0, IsSlot th y0 ∧ vkeyF (capV m y0) = vkeyF (capV m' y) := by
  obtain ⟨g, hS, -, -, hr⟩ := h
  rcases hr y hy with e | ⟨-, y0, hy0, e | ⟨e, -⟩⟩
  · exact ⟨g y, hS y hy, e.symm⟩
  · exact absurd e hn
  · exact ⟨y0, hy0, e.symm⟩

theorem CnVtx.vcpu (h : CnVtx th m m') {y : U64} (hy : IsSlot th y) {w : U64} (hc : capV m' y = .Vcpu w) :
    ∃ y0, IsSlot th y0 ∧ capV m y0 = .Vcpu w := by
  obtain ⟨y0, hy0, e⟩ := h.back hy (by rw [hc]; simp [vkeyF])
  exact ⟨y0, hy0, vkeyF_vcpu (by rw [e, hc]; rfl)⟩

theorem CnVtx.frame (h : CnVtx th m m') {y : U64} (hy : IsSlot th y) {p sz r d a v}
    (hc : capV m' y = .Frame p sz r d true true a v) :
    ∃ y0 p' sz' r' d', IsSlot th y0 ∧ capV m y0 = .Frame p' sz' r' d' true true a v := by
  obtain ⟨y0, hy0, e⟩ := h.back hy (by rw [hc]; simp [vkeyF])
  obtain ⟨p', sz', r', d', a', v', h0, hmd⟩ := vkeyF_frame (q := 0#u64) (r := 0#u64) (by rw [e, hc]; rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmd)
  exact ⟨y0, p', sz', r', d', hy0, h0⟩

/-- **The `Ept` caps after along `g`** (`EptCore.frameGA`'s `hcap`). -/
theorem CnVtx.ept {g : U64 → U64} (hS : ∀ y, IsSlot th y → IsSlot th (g y))
    (hr : ∀ y, IsSlot th y → vkeyF (capV m' y) = vkeyF (capV m (g y)) ∨
      (capV m (g y) = .Null ∧ ∃ y0, IsSlot th y0 ∧ (vkeyF (capV m' y) = none ∨
        (vkeyF (capV m' y) = vkeyF (capV m y0) ∧ NewOK (capV m' y))))) :
    ∀ y, IsSlot th y → ∀ p l a v (mm : Bool), capV m' y = .Ept p l mm a v →
      ∃ y0, IsSlot th y0 ∧ (∃ a0 v0, capV m y0 = .Ept p l mm a0 v0 ∧ (mm = true → a0 = a ∧ v0 = v)) ∧
        (mm = false → y0 = g y) := by
  intro y hy p l a v mm hc
  rcases hr y hy with e | ⟨-, y0, hy0, e | ⟨e, hN⟩⟩
  · rw [hc] at e
    obtain ⟨mm', a0, v0, h0, hmd⟩ := vkeyF_ept e.symm
    obtain ⟨rfl, hav⟩ := md_eq hmd
    exact ⟨g y, hS y hy, ⟨a0, v0, h0, fun h1 => let ⟨e1, e2⟩ := hav h1; ⟨e1.symm, e2.symm⟩⟩, fun _ => rfl⟩
  · rw [hc] at e; simp [vkeyF] at e
  · rw [hc] at e hN
    cases mm
    · exact absurd rfl (hN.1 p l a v)
    · obtain ⟨mm', a0, v0, h0, hmd⟩ := vkeyF_ept e.symm
      obtain ⟨rfl, hav⟩ := md_eq hmd
      exact ⟨y0, hy0, ⟨a0, v0, h0, fun h1 => let ⟨e1, e2⟩ := hav h1; ⟨e1.symm, e2.symm⟩⟩, fun h => by cases h⟩

theorem vkeyF_thread_fix (t : U64) : ∀ c', vkeyF c' = vkeyF (.Thread t) → c' = .Thread t :=
  fun _ h => vkeyF_thread h

theorem vkeyF_vcpu_fix (w : U64) : ∀ c', vkeyF c' = vkeyF (.Vcpu w) → c' = .Vcpu w :=
  fun _ h => vkeyF_vcpu h

theorem vkeyF_eptM_fix (p l a v : U64) : ∀ c', vkeyF c' = vkeyF (.Ept p l true a v) → c' = .Ept p l true a v := by
  intro c' h
  obtain ⟨mm, a0, v0, rfl, hmd⟩ := vkeyF_ept h
  obtain ⟨rfl, hav⟩ := md_eq hmd.symm
  obtain ⟨rfl, rfl⟩ := hav rfl
  rfl

end

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

set_option maxHeartbeats 4000000 in
/-- **`VcpuCore` across a CNode-only step** (module docstring). -/
theorem VcpuCore.ofCn (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : VcpuCore (L := L) V Z H s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hV : CnVtx Z.th (L.mem s) (L.mem s')) (hmS : MdbStep (L.mem s) Z.G (L.mem s') G') (hcn : Ipc.CnK σ σ') :
    VcpuCore (L := L) V (Z.mv G' Z.vs) H s' σ' := by
  have Ly := B.jvLay C.vm
  have nV : ∀ u ∈ V, ∀ b, SlotWd Z.th b → b.val < u.val ∨ u.val + 32768 ≤ b.val :=
    fun u hu b hb => B.slotWd_vcpu C.vm hb u hu
  refine C.ofSlots B subset_rfl (U := fun _ => False) (hw.mono fun b h => Or.inl h) (fun b h => h.elim)
    (fun y hy => ?_) (fun w hw' => ?_) (fun v hv hn => ?_) (fun w hw' hn => (hn hw').elim)
    (VirtRngOne.mdbStep_rngOne hmS B.ut C.rngOne).2 (B.vlSlot C.vm subset_rfl C.vl hw)
    (C.vr.frame (fun u _ vs hu => (cnK_arch hcn).1 hu) (v3_agreeW (L := L) hw (fun u hu => (Ly.vfit u hu).2) nV)) hcn
  · generalize hcy : capV (L.mem s') y = c
    cases c <;> try trivial
    rename_i w
    obtain ⟨y0, hy0, h0⟩ := hV.vcpu hy hcy
    have h1 := C.extv.cap y0 hy0
    rw [h0] at h1
    exact h1
  · obtain ⟨y0, hy0, h0⟩ := C.vcap w hw'
    exact hV.surv (by simp [vkeyF]) (vkeyF_vcpu_fix w) hy0 h0
  · obtain ⟨y0, hy0, h0⟩ := C.tcap v hv hn
    exact hV.surv (by simp [vkeyF]) (vkeyF_thread_fix _) hy0 h0

set_option maxHeartbeats 4000000 in
/-- **`EptCore` across a CNode-only step** (module docstring). -/
theorem EptCore.ofCn (B : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ) (C : EptCore (L := L) X XL Z.th s σ)
    {s' : S} {σ' : Fl4Spec.State Unit} (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hV : CnVtx Z.th (L.mem s) (L.mem s')) (h5 : EptSlotStep Z.th Z.th (L.mem s) (L.mem s')) (hcn : Ipc.CnK σ σ') :
    EptCore (L := L) X XL Z.th s' σ' := by
  obtain ⟨g, hS, hgi, hsur, hr⟩ := id hV
  have hcap := CnVtx.ept hS hr
  have hEb : ∀ y, IsSlot Z.th y → ∀ p l a v, capV (L.mem s) y = .Ept p l true a v →
      ∃ y', IsSlot Z.th y' ∧ capV (L.mem s') y' = .Ept p l true a v :=
    fun y hy p l a v hc => hV.surv (by simp [vkeyF]) (vkeyF_eptM_fix p l a v) hy hc
  have hpool : ∀ hi lo e, PoolAt σ' hi lo e → e &&& 1 = 1 → PoolAt σ hi lo e :=
    fun _ _ _ ⟨q, f, h1, h2, h3⟩ _ => ⟨q, f, by rw [← cnK_asid hcn]; exact h1, (cnK_arch hcn).1 h2, h3⟩
  refine C.frameGA g hgi hw (B.slotWd_ept C) hcap
    ⟨fun y hy => ?_, ⟨fun y hy p l a v hc => ?_, fun y hy p sz r d a v hc => ?_⟩, fun y hy p l a v hc => ?_⟩
    (fun t ht => ?_) (fun r l es hk => ⟨l, es, (cnK_arch hcn).1 hk⟩) (cnK_entry hcn) (cnK_size hcn) h5
    (C.named.keep (GPath.mono' (fun hi lo e h1 h2 => Or.inl (hpool hi lo e h1 h2))
        (fun r l es h => Or.inl ((cnK_arch hcn).1 h)))
      (C.named.inj.monoT (fun _ _ e => by rw [← cnK_asid hcn]; exact e) hpool)
      (fun y p lv a v hy hc _ => hEb y hy p lv a v hc) (fun y p lv mm a v hy hc => ?_)
      (C.named.rootK hpool (fun _ _ _ _ _ _ y p lv a v hy _ hl hc =>
        let ⟨y', hy', hc'⟩ := hEb y hy p lv a v hc; ⟨y', lv, a, v, hy', hl, hc'⟩)
        (fun hi lo e _ hp0 h1 y p lv mm a v hy hpe hc => ?_)))
  · by_cases hx : ∃ p l mm a v, capV (L.mem s') y = .Ept p l mm a v
    · obtain ⟨p, l, mm, a, v, hc⟩ := hx
      obtain ⟨y0, hy0, ⟨a0, v0, h0, -⟩, -⟩ := hcap y hy p l a v mm hc
      have h := C.exte.cap y0 hy0
      rw [h0] at h
      rw [hc]; exact h
    · cases hc : capV (L.mem s') y <;> first | trivial | exact absurd ⟨_, _, _, _, _, hc⟩ hx
  · obtain ⟨y0, hy0, ⟨a0, v0, h0, he⟩, -⟩ := hcap y hy p l a v true hc
    obtain ⟨rfl, rfl⟩ := he rfl
    exact C.exte.vtop.1 y0 hy0 p l a0 v0 h0
  · obtain ⟨y0, p', sz', r', d', hy0, h0⟩ := hV.frame hy hc
    exact C.exte.vtop.2 y0 hy0 p' sz' r' d' a v h0
  · obtain ⟨y0, hy0, ⟨a0, v0, h0, he⟩, -⟩ := hcap y hy p l a v true hc
    obtain ⟨rfl, rfl⟩ := he rfl
    exact C.exte.anz y0 hy0 p l a0 v0 h0
  · obtain ⟨es, hxe, -⟩ := C.rel.obj t ht
    rw [hxe]; exact (cnK_arch hcn).2 hxe
  · obtain ⟨y0, hy0, ⟨a0, v0, h0, he⟩, -⟩ := hcap y hy p lv a v mm hc
    cases mm
    · exact Or.inr ⟨y0, lv, a0, v0, hy0, h0⟩
    · obtain ⟨rfl, rfl⟩ := he rfl
      exact Or.inl ⟨y0, hy0, h0⟩
  · obtain ⟨y0, hy0, ⟨a0, v0, h0, he⟩, -⟩ := hcap y hy p lv a v mm hc
    cases mm
    · exact absurd hpe ((C.ue y0 hy0 p lv a0 v0 h0).2.2.2 e hp0.guest h1).symm
    · obtain ⟨rfl, rfl⟩ := he rfl
      exact ⟨y0, hy0, h0⟩

/-- **`VmEptState` across a CNode-only step** (module docstring): the base after given (P3/XTopJointStep's
`JAtZB.cslotB`). -/
theorem VmEptState.ofCn (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {Ac' : Set U64} {Lst' : U64 → List U64} {D' : Set U64}
    (B' : JAtZB (L := L) arI AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' s' a σ') (hw : P1.WritesIn st s s' (SlotWd Z.th))
    (hV : CnVtx Z.th (L.mem s) (L.mem s')) (hmS : MdbStep (L.mem s) Z.G (L.mem s') G')
    (h5 : EptSlotStep Z.th Z.th (L.mem s) (L.mem s')) (hcn : Ipc.CnK σ σ') :
    VmEptState (L := L) arI V X XL AR (Z.mv G' Z.vs) H Cs Ac' Lst' D' s' a σ' :=
  ⟨⟨B', J.1.2.ofCn J.1.1 hw hV hmS hcn⟩, J.2.ofCn J.1.1 hw hV h5 hcn⟩

end

end

end Fl4Proofs.P3
