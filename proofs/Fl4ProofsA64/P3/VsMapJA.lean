/-
P3 (aarch64, A64-P3 S3 gen 21, ruling on gen 20's items (a)–(d)): **the `JAtZAX` frame of the Stage-1 maps** — the
pieces the `JAtZAX` lifts of `ARMPageTableMap` (`P3/VsMapA`, `pt_map_refinesA`) and `ARMPageMap` (`P3/VsMapPageA`,
`page_map_refinesA`) are built from. The x86 counterparts are `XTopJointVsMap`'s `JAtZ.vsStepJ` and `VsArch`'s
`ArchRefines`.

* **`ArchKeepsA ar AR`** **[P]** (ruling (d); x86 `ArchRefines`' flush half): FL4's AArch64 backend's
  `invalidate_page`, `invalidate_asid` and `cache_op` never fail and keep the arch relation `AR` at the same hardware
  root (they flush TLBs and caches only; the root is changed only by `set_vspace`). A trusted-backend obligation, a
  property of `(ar, AR)` alone: it reads no kernel state, so the boot witnesses `w0` / `w1` need nothing for it beyond
  the boot arch relation `hAR` they already take. **`FlA.arA`**: under it, a page map's flush chain (`FlA`,
  `P3/VsMapPageA`) ends in an arch state related at the same root.
* **`TabOffA Z m s p`** (decode-site hypothesis, ruling (b)): the 512 words of the table `p` are no word of the relation's
  footprint outside the Stage-1 tables (`FootA` at `{Z with S1 := ∅}`: slots, nodes, TCB / SC / VCPU fields, IRQ and
  global words, ASID table, pools, windows, Stage-2 pages), and the spec name `specPtr p` is no related object's
  name outside the Stage-1 tables (`RelPA` at the same ghosts). Not derivable from `JEntA` today: A64 P1's
  `HeapKsOff` allows the `other` objects holding the tables (`PtHA`) inside the kernel-state block's static region
  that holds the IRQ-state and node words, and `th`'s `other` objects have no spec object. **At `w0`** it is vacuous
  for every Stage-1 table (`tabOff_w0A`: `bootZA`'s `S1` is empty).
* **`ExtVsRelA.of_tabWriteA`**: the Stage-2 / window relation across a write of one word of a table `p` outside the
  Stage-2 pages, with the spec changing only `specPtr p`, at new Stage-1 tables `S1'` whose new members are neither
  Stage-2 pages nor windows (ruling (c): taken here, `UnmPtA` unchanged).
* **`JAtZAX.of_tabWriteA`**: `JAtZAX` across such a write at the new ghosts `{Z with S1 := S1', Lv := Lv'}`, given
  `VsRelA` and `ExtVsRelA` there: every other component is carried by `SameA` / `SpecSameA` at `{Z with S1 := ∅}`.

Named premise: `ArchKeepsA` **[P]**. Decode-site hypothesis: `TabOffA`. No existing statement changed.
-/
import Fl4ProofsA64.P3.VsMapPageA
import Fl4ProofsA64.P3.JBootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The arch backend -/

/-- **[P] FL4's AArch64 flushes keep the arch relation** (module docstring; x86 `ArchRefines`). -/
structure ArchKeepsA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  invPage : ∀ a h (asid va : U64), AR a h → ar.invalidate_page a asid va ⦃ a' => AR a' h ⦄
  invAsid : ∀ a h (asid : U64), AR a h → ar.invalidate_asid a asid ⦃ a' => AR a' h ⦄
  cacheOp : ∀ a h (op root asid va n pa : U64), AR a h → ar.cache_op a op root asid va n pa ⦃ a' => AR a' h ⦄

/-- **A flush chain keeps the arch relation** (module docstring). -/
theorem FlA.arA {A B : Type} {ar : machine.Arch A} {AR : A → HwRootA → Prop} (K : ArchKeepsA ar AR)
    {P : A → B} {a : A} {r : Result B} (h : FlA ar P a r) {hw : HwRootA} (ha : AR a hw) :
    r ⦃ x => ∃ a', x = P a' ∧ AR a' hw ⦄ := by
  induction h with
  | ret a => exact (WP.spec_ok _).2 ⟨a, rfl, ha⟩
  | inv a asid va k _ ih => exact WP.spec_bind (K.invPage a hw asid va ha) fun a' h' => ih a' h'
  | cache a op root asid va n pa k _ ih => exact WP.spec_bind (K.cacheOp a hw op root asid va n pa ha) fun a' h' => ih a' h'

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## The table's words and name -/

/-- **A table off the non-Stage-1 footprint** (decode-site hypothesis, module docstring). -/
structure TabOffA (Z : XSetsA) (m : Fl4SpecA64.McState) (s : S) (p : U64) : Prop where
  mem : ∀ i : U64, i.val < 512 → ¬ FootA (L := L) { Z with S1 := ∅ } s (peAF p i)
  obj : ∀ q, RelPA { Z with S1 := ∅ } m q → q ≠ specPtr p

/-- At `w0` every Stage-1 table is off the footprint: there is none. -/
theorem tabOff_w0A (kb ib : U64) (nc : Nat) (m : Fl4SpecA64.McState) (s : S) :
    ∀ p ∈ (bootZA kb ib nc).S1, TabOffA (L := L) (bootZA kb ib nc) m s p := fun _ h => absurd h (Set.notMem_empty _)

/-! ## The Stage-2 relation across a table write -/

/-- **`ExtVsRelA` across a write into a table outside the Stage-2 pages** (module docstring). -/
theorem ExtVsRelA.of_tabWriteA {Pp Tb Tb' X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem mem' : U64 → U64}
    {σ σ' : Fl4SpecA64.State Unit} (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hm : ∀ b, ExtFootE X Y T2 b → mem' b = mem b) {p : U64} (hp : p ∉ S2PgE X T2)
    (hk : ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q)
    (hT : ∀ q ∈ Tb', q ∈ Tb ∨ (q ∉ S2PgE X T2 ∧ q ∉ Y)) : ExtVsRelA Pp Tb' X Y T2 Sh2 mem' σ' := by
  have E1 := (E.of_mem hm).of_spec fun q hq => hk _ fun e => hp (by
    rw [specPtr_inj e] at hq
    rcases hq with h | h
    · exact Or.inr ⟨p, h, Or.inl rfl⟩
    · exact Or.inl h)
  refine { E1 with pgd := fun q hq => ⟨fun hv => ?_, (E.pgd q hq).2⟩, ypg := fun y hy hv => ?_ }
  · rcases hv with h | h | h
    · exact (E.pgd q hq).1 (Or.inl h)
    · rcases hT q h with h' | ⟨h', -⟩
      · exact (E.pgd q hq).1 (Or.inr (Or.inl h'))
      · exact h' hq
    · exact (E.pgd q hq).1 (Or.inr (Or.inr h))
  · rcases hv with h | h | h
    · exact E.ypg y hy (Or.inl h)
    · rcases hT y h with h' | ⟨-, h'⟩
      · exact E.ypg y hy (Or.inr (Or.inl h'))
      · exact h' hy
    · exact E.ypg y hy (Or.inr (Or.inr h))

/-! ## `JAtZAX` across a table write -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 1000000 in
/-- **`JAtZAX` across a write of one word of a table off the non-Stage-1 footprint** (module docstring). -/
theorem JAtZAX.of_tabWriteA (J : JAtZAX (L := L) AR Z s a σ m) {p i : U64} (T : TabOffA (L := L) Z m s p)
    (hi : i.val < 512) (hfa : ∀ w, FootA (L := L) { Z with S1 := ∅ } s w → Aligned w)
    (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (hm : ∀ w, Aligned w → w ≠ peAF p i → L.mem s' w = L.mem s w)
    (HG : SpecGlobA σ σ') (hcdt : σ'.cdt = σ.cdt) (horig : σ'.isOriginalCap = σ.isOriginalCap)
    (hk : ∀ q, q ≠ specPtr p → σ'.kheap q = σ.kheap q)
    (hpx : ∀ ko, σ'.kheap (specPtr p) = some ko → ¬ ExtObjA ko)
    {S1' : Set U64} {Lv' : U64 → Nat}
    (VR : VsRelA Z.Pp S1' Lv' Z.X Z.Y (L.mem s') (L.ksb s') σ')
    (ER : ExtVsRelA Z.Pp S1' Z.X Z.Y Z.T2 Z.Sh2 (L.mem s') σ') :
    JAtZAX (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m := by
  obtain ⟨J, V, X, Y⟩ := J
  have H : SameA (L := L) { Z with S1 := ∅ } s s' :=
    ⟨hks, hcpu, fun w hw => hm w (hfa w hw) fun e => T.mem i hi (e ▸ hw)⟩
  have HS : SpecSameA { Z with S1 := ∅ } m σ σ' :=
    { toSpecGlobA := HG
      kh := fun q hq => hk q (T.obj q hq)
      ext := fun q ko e hx => by
        by_cases hq : q = specPtr p
        · subst hq; exact absurd hx (hpx ko e)
        · rwa [hk q hq] at e
      cdt := hcdt
      orig := horig }
  have hT : TcbKeepA Z.T σ σ' := TcbKeepA.of_eq fun t ht => HS.t ht
  have hC : ∀ c ∈ Z.C, σ'.kheap (scRenA m c) = σ.kheap (scRenA m c) := fun c hc => HS.c hc
  have R0 : SchedRestA (L := L) { Z with S1 := ∅ } s σ m :=
    ⟨J.rest.rq, J.rest.rqDom, J.rest.rel, J.rest.consumed, J.rest.repr, J.rest.curDom, J.rest.domTime, J.rest.prio,
      J.rest.scMem, J.rest.refillMax⟩
  have hR := (R0.of_mem H.toN).of_spec hT hC HG
  have J' : JAtZA (L := L) AR { Z with S1 := S1', Lv := Lv' } s' a σ' m :=
    { st := (StateRelA.of_mem (Z := { Z with S1 := ∅ }) J.st H).of_spec HS
      cdt := (CdtRelA.of_mem (Z := { Z with S1 := ∅ }) J.cdt H).of_spec HS
      sch := (SchedRelA.of_mem (Z := { Z with S1 := ∅ }) J.sch H.toN).of_spec hT hC HG
      ar := J.ar
      place := by rw [hks]; exact J.place
      irq := (IrqRelA.of_mem (Z := { Z with S1 := ∅ }) J.irq H.toN).of_spec HG
      rest := ⟨hR.rq, hR.rqDom, hR.rel, hR.consumed, hR.repr, hR.curDom, hR.domTime, hR.prio, hR.scMem,
        hR.refillMax⟩
      thT := J.thT
      csN := J.csN
      idleT := fun c hc => by rw [(H.toN.node hc).2.1]; exact J.idleT c hc
      idleC := fun c hc => by rw [(H.toN.node hc).2.2.2]; exact J.idleC c hc
      curT := fun c hc => by rw [(H.toN.node hc).1]; exact J.curT c hc
      cscC := fun c hc => by rw [(H.toN.node hc).2.2.1]; exact J.cscC c hc
      ksFit := by rw [hks]; exact J.ksFit
      scOffD := J.scOffD
      cv := fun y hy => by rw [H.cap (Or.inl hy)]; exact J.cv y hy
      vs := VR
      ext := ER }
  refine ⟨J', ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun q x e => V.back q x (HS.ext q _ e (Or.inl ⟨x, rfl⟩)), fun t ht => ?_,
      fun y hy q e => V.cap y hy q (by rw [← H.cap (Or.inl hy)]; exact e)⟩
    · obtain ⟨x, e, h2⟩ := V.obj v hv
      rw [(H.toN.vcW hv).1, (H.toN.vcW hv).2,
        HS.kh _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))))]
      exact ⟨x, e, h2⟩
    · obtain ⟨x, e, h1, h2⟩ := V.tcb t ht
      rw [(H.toN.tcbW ht).2.2.2.1, (H.toN.tcbW ht).2.2.2.2, HS.t ht]
      exact ⟨x, e, h1, h2⟩
  · refine ⟨fun r hr => ?_, fun q es e => X.back q es (HS.ext q _ e (Or.inr (Or.inl ⟨es, rfl⟩))),
      fun y hy q l mp asid va e => X.cap y hy q l mp asid va (by rw [← H.cap (Or.inl hy)]; exact e)⟩
    rw [HS.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))))]
    exact X.obj r hr
  · refine ⟨fun r hr => ?_, fun q l1 e => Y.back q l1 (HS.ext q _ e (Or.inr (Or.inr ⟨l1, rfl⟩))),
      fun y hy q mp asid e => Y.cap y hy q mp asid (by rw [← H.cap (Or.inl hy)]; exact e)⟩
    rw [HS.kh _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))))]
    exact Y.obj r hr

end

end

end Fl4ProofsA64.P3
