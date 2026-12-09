/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the VSpace walk** (l4v `find_vspace_for_asid_reads_respects`,
`lookup_pt_slot_reads_respects`, `lookup_pd_slot_reads_respects`, `lookup_pdpt_slot_reads_respects`).

`findVspaceForAsid` of an ASID of the subject: the ASID table entry and the pool's entry for the ASID are equal (`EquivAsidX`), hence
the same root (`findVspaceForAsid_rr`). `lookupPdptSlot/PdSlot/PtSlot` from a root the subject owns: every table of the walk is the
subject's (`WalkAt`), readable and equal, so the two runs read the same entries (`NdSimE`, then `ERun`).
Hypotheses: `PasRefined`, `VsAligned` (the integrity line), `UserPml4` of the index. No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfLookupX
import Fl4Proofs.P4.AcVsWalk
import Fl4Proofs.P4.AcVsAsid

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

theorem nd_pure_bind {σ α β : Type} (a : α) (f : α → NonDet σ β) : (Pure.pure a : NonDet σ α) >>= f = f a := by
  funext s
  apply Prod.ext
  · ext r; simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]
  · simp [Bind.bind, NonDet.bind, Pure.pure, NonDet.pure]

theorem NdSimE.retBind {S ε α β : Type} {a : α} {f : α → NonDetE S ε β} {s s' : S} (h : NdSimE (f a) s s') :
    NdSimE (NonDetE.returnOk a >>= f : NonDetE S ε β) s s' :=
  NdSimE.bind (NdSimE.returnOk a s s') (fun a' ha' => by
    have e : (Except.ok a', s) = (Except.ok a, s) := ha'
    obtain rfl : a' = a := Except.ok.inj (Prod.mk.inj e).1
    exact h)

/-! ### Reads of the four table kinds -/

section
variable {s t : State DetExt}

theorem NdSim.getPml4 (p : ObjRef) (h : s.kheap p = t.kheap p) :
    NdSim (Fl4Spec.getPml4 p : SMonad DetExt (BitVec 9 → PML4E)) s t := by
  unfold Fl4Spec.getPml4
  refine NdSim.bind (NdSim.ofGetObject p h) (fun obj _ => ?_)
  cases obj <;> first | exact NdSim.fail s t | skip
  rename_i a _
  cases a <;> first | exact NdSim.pure _ s t | exact NdSim.fail s t

theorem NdSim.getPdpt (p : ObjRef) (h : s.kheap p = t.kheap p) :
    NdSim (Fl4Spec.getPdpt p : SMonad DetExt (BitVec 9 → PDPTE)) s t := by
  unfold Fl4Spec.getPdpt
  refine NdSim.bind (NdSim.ofGetObject p h) (fun obj _ => ?_)
  cases obj <;> first | exact NdSim.fail s t | skip
  rename_i a _
  cases a <;> first | exact NdSim.pure _ s t | exact NdSim.fail s t

theorem NdSim.getPd (p : ObjRef) (h : s.kheap p = t.kheap p) :
    NdSim (Fl4Spec.getPd p : SMonad DetExt (BitVec 9 → PDE)) s t := by
  unfold Fl4Spec.getPd
  refine NdSim.bind (NdSim.ofGetObject p h) (fun obj _ => ?_)
  cases obj <;> first | exact NdSim.fail s t | skip
  rename_i a _
  cases a <;> first | exact NdSim.pure _ s t | exact NdSim.fail s t

theorem NdSim.getPt (p : ObjRef) (h : s.kheap p = t.kheap p) :
    NdSim (Fl4Spec.getPt p : SMonad DetExt (BitVec 9 → PTE)) s t := by
  unfold Fl4Spec.getPt
  refine NdSim.bind (NdSim.ofGetObject p h) (fun obj _ => ?_)
  cases obj <;> first | exact NdSim.fail s t | skip
  rename_i a _
  cases a <;> first | exact NdSim.pure _ s t | exact NdSim.fail s t

/-- The entry at slot `v + i·8` of a table `v` whose two copies are equal: the same entry. -/
theorem NdSim.getPml4e_at {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512) (h : s.kheap v = t.kheap v) :
    NdSim (Fl4Spec.getPml4e (v + (i <<< wordSizeBits)) : SMonad DetExt PML4E) s t := by
  unfold Fl4Spec.getPml4e
  simp only [nd_pure_bind]
  rw [slot_base (b := pml4Bits) rfl hv hi]
  exact NdSim.bind (NdSim.getPml4 _ h) (fun _ _ => NdSim.pure _ s t)

theorem NdSim.getPdpte_at {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512) (h : s.kheap v = t.kheap v) :
    NdSim (Fl4Spec.getPdpte (v + (i <<< wordSizeBits)) : SMonad DetExt PDPTE) s t := by
  unfold Fl4Spec.getPdpte
  simp only [nd_pure_bind]
  rw [slot_base (b := pdptBits) rfl hv hi]
  exact NdSim.bind (NdSim.getPdpt _ h) (fun _ _ => NdSim.pure _ s t)

theorem NdSim.getPde_at {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512) (h : s.kheap v = t.kheap v) :
    NdSim (Fl4Spec.getPde (v + (i <<< wordSizeBits)) : SMonad DetExt PDE) s t := by
  unfold Fl4Spec.getPde
  simp only [nd_pure_bind]
  rw [slot_base (b := pdBits) rfl hv hi]
  exact NdSim.bind (NdSim.getPd _ h) (fun _ _ => NdSim.pure _ s t)

theorem NdSim.getPte_at {v i : ObjRef} (hv : v.toNat % 4096 = 0) (hi : i.toNat < 512) (h : s.kheap v = t.kheap v) :
    NdSim (Fl4Spec.getPte (v + (i <<< wordSizeBits)) : SMonad DetExt PTE) s t := by
  unfold Fl4Spec.getPte
  simp only [nd_pure_bind]
  rw [slot_base (b := ptBits) rfl hv hi]
  exact NdSim.bind (NdSim.getPt _ h) (fun _ _ => NdSim.pure _ s t)

end

/-! ### The lookups from a walked root -/

section
variable {L : Type} [HasIoAbs L]

theorem lookupPdptSlot_sim (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {v : ObjRef} (hv : WalkAt aag s v) (vptr : ObjRef) :
    NdSimE (lookupPdptSlot v vptr : LFMonad DetExt ObjRef) s t := by
  have hk : s.kheap v = t.kheap v := xcl_kheap hI hA (Or.inl (canRead_of_owned hv.own))
  unfold lookupPdptSlot
  refine NdSimE.retBind ?_
  refine NdSimE.bind (NdSimE.liftE (NdSim.getPml4e_at hv.al (idx_lt vptr _) hk)) (fun pe _ => ?_)
  cases pe <;> first
    | exact NdSimE.retBind (NdSimE.retBind (NdSimE.retBind (NdSimE.returnOk _ s t)))
    | exact NdSimE.throwError _ s t

theorem lookupPdSlot_sim (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hal : VsAligned s) {v : ObjRef} (hv : WalkAt aag s v) (vptr : ObjRef)
    (hu : UserPml4 (ucast 9 (getPml4Index vptr))) :
    NdSimE (lookupPdSlot v vptr : LFMonad DetExt ObjRef) s t := by
  unfold lookupPdSlot
  refine NdSimE.bind (lookupPdptSlot_sim aag l hI hA hv vptr) (fun slot hslot => ?_)
  obtain ⟨-, hw⟩ := lookupPdptSlot_walk hp hal hv hu
    (show (Except.ok slot, s) ∈ ((lookupPdptSlot v vptr : LFMonad DetExt ObjRef) s).1 from hslot)
  obtain ⟨tt, hse, hwt⟩ := hw slot rfl
  subst hse
  have hk : s.kheap tt = t.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
  refine NdSimE.bind (NdSimE.liftE (NdSim.getPdpte_at hwt.al (idx_lt vptr _) hk)) (fun pe _ => ?_)
  cases pe <;> first
    | exact NdSimE.retBind (NdSimE.retBind (NdSimE.retBind (NdSimE.returnOk _ s t)))
    | exact NdSimE.throwError _ s t

theorem lookupPtSlot_sim (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hal : VsAligned s) {v : ObjRef} (hv : WalkAt aag s v) (vptr : ObjRef)
    (hu : UserPml4 (ucast 9 (getPml4Index vptr))) :
    NdSimE (lookupPtSlot v vptr : LFMonad DetExt ObjRef) s t := by
  unfold lookupPtSlot
  refine NdSimE.bind (lookupPdSlot_sim aag l hp hI hA hal hv vptr hu) (fun slot hslot => ?_)
  obtain ⟨-, hw⟩ := lookupPdSlot_walk hp hal hv hu
    (show (Except.ok slot, s) ∈ ((lookupPdSlot v vptr : LFMonad DetExt ObjRef) s).1 from hslot)
  obtain ⟨tt, hse, hwt⟩ := hw slot rfl
  subst hse
  have hk : s.kheap tt = t.kheap tt := xcl_kheap hI hA (Or.inl (canRead_of_owned hwt.own))
  refine NdSimE.bind (NdSimE.liftE (NdSim.getPde_at hwt.al (idx_lt vptr _) hk)) (fun pe _ => ?_)
  cases pe <;> first
    | exact NdSimE.retBind (NdSimE.retBind (NdSimE.retBind (NdSimE.returnOk _ s t)))
    | exact NdSimE.throwError _ s t

theorem lookupPdptSlot_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {v : ObjRef} (hv : WalkAt aag s v) (vptr : ObjRef) :
    ERun aag l (lookupPdptSlot v vptr : LFMonad DetExt ObjRef) s t := by
  intro x hx y hy
  obtain ⟨e, e1, e2⟩ := ndsim_unique (lookupPdptSlot_sim aag l hI hA hv vptr) hx hy
  rw [e1, e2]
  exact ⟨e, hI, hA⟩

theorem lookupPdSlot_rr (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hal : VsAligned s) {v : ObjRef} (hv : WalkAt aag s v) (vptr : ObjRef)
    (hu : UserPml4 (ucast 9 (getPml4Index vptr))) :
    ERun aag l (lookupPdSlot v vptr : LFMonad DetExt ObjRef) s t := by
  intro x hx y hy
  obtain ⟨e, e1, e2⟩ := ndsim_unique (lookupPdSlot_sim aag l hp hI hA hal hv vptr hu) hx hy
  rw [e1, e2]
  exact ⟨e, hI, hA⟩

theorem lookupPtSlot_rr (aag : PASX L) (l : L) {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hal : VsAligned s) {v : ObjRef} (hv : WalkAt aag s v) (vptr : ObjRef)
    (hu : UserPml4 (ucast 9 (getPml4Index vptr))) :
    ERun aag l (lookupPtSlot v vptr : LFMonad DetExt ObjRef) s t := by
  intro x hx y hy
  obtain ⟨e, e1, e2⟩ := ndsim_unique (lookupPtSlot_sim aag l hp hI hA hal hv vptr hu) hx hy
  rw [e1, e2]
  exact ⟨e, hI, hA⟩

/-! ### `findVspaceForAsid` -/

/-- The root a pool's entry names, as `findVspaceForAsid` returns it. -/
def fvaRes (o : Option ObjRef) : Except LookupFailure ObjRef :=
  match o with
  | some r => .ok r
  | none => .error .invalidRoot

/-- Every result of `findVspaceForAsid`: the state is unchanged, the ASID is nonzero, and the result is read off the ASID table and the
pool it names. -/
theorem fva_char {σ : State DetExt} {asid : Asid} {y : Except LookupFailure ObjRef × State DetExt}
    (h : y ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) σ).1) :
    y.2 = σ ∧ asid ≠ 0 ∧ ((σ.archState.x64AsidTable (asidHighBitsOf asid) = none ∧ y.1 = .error .invalidRoot) ∨
      ∃ ptr pool, σ.archState.x64AsidTable (asidHighBitsOf asid) = some ptr ∧
        σ.kheap ptr = some (.archObj (.asidPool pool)) ∧ y.1 = fvaRes (nativeAsidRoot (pool (asidLowBitsOf asid)))) := by
  unfold findVspaceForAsid at h
  dsimp only at h
  rcases bindE_mem h with ⟨a0, s0, h0, h0'⟩ | ⟨e, s0, h0, rfl⟩
  · obtain ⟨u, s', hu1, e1⟩ := liftE_mem h0
    have hs' : s' = σ := (Prod.mk.inj hu1.2).2
    have hs0 : s0 = σ := (Prod.mk.inj e1).2.trans hs'
    have hne : asid ≠ 0 := fun h0 => by rw [h0] at hu1; exact absurd hu1.1 (by decide)
    rw [hs0] at h0'
    rcases bindE_mem h0' with ⟨a1, s1, h1, h1'⟩ | ⟨e, s1, h1, rfl⟩
    · obtain ⟨t, s2, hg, e2⟩ := liftE_mem h1
      have hs1 : s1 = σ := (Prod.mk.inj e2).2.trans (Prod.mk.inj hg).2
      have ha1 : a1 = σ.archState.x64AsidTable := (Except.ok.inj (Prod.mk.inj e2).1).trans (Prod.mk.inj hg).1
      rw [hs1] at h1'
      rcases bindE_mem h1' with ⟨a2, s3, h2, h3⟩ | ⟨e, s3, h2, rfl⟩
      · obtain ⟨hae, hs3⟩ := Prod.mk.inj (returnOkE_mem h2)
        have ha2 : a2 = a1 (asidHighBitsOf asid) := Except.ok.inj hae
        rw [hs3] at h3
        cases a2 with
        | none =>
          dsimp only at h3
          rcases bindE_mem h3 with ⟨a4, s4, h4, h4'⟩ | ⟨e, s4, h4, rfl⟩
          · exact absurd (throwE_mem h4) (by intro e; cases e)
          · obtain ⟨he, hs⟩ := Prod.mk.inj (throwE_mem h4)
            exact ⟨hs, hne, Or.inl ⟨by rw [← ha1, ← ha2], by show Except.error _ = _; rw [Except.error.inj he]⟩⟩
        | some ptr =>
          dsimp only at h3
          rcases bindE_mem h3 with ⟨a4, s4, h4, h4'⟩ | ⟨e, s4, h4, rfl⟩
          · obtain ⟨pool, s5, h5, e5⟩ := liftE_mem h4
            obtain ⟨hk, hs5⟩ := getAsidPool_mem h5
            have hs4 : s4 = σ := (Prod.mk.inj e5).2.trans hs5
            rw [hs4] at h4'
            rcases bindE_mem h4' with ⟨a6, s6, h6, h7⟩ | ⟨e, s6, h6, rfl⟩
            · obtain ⟨hae6, hs6⟩ := Prod.mk.inj (returnOkE_mem h6)
              have ha6 : a6 = nativeAsidRoot (a4 (asidLowBitsOf asid)) := Except.ok.inj hae6
              have ha4 : a4 = pool := Except.ok.inj (Prod.mk.inj e5).1
              rw [hs6] at h7
              have htab : σ.archState.x64AsidTable (asidHighBitsOf asid) = some ptr := by rw [← ha1, ← ha2]
              have hres : a6 = nativeAsidRoot (pool (asidLowBitsOf asid)) := by rw [ha6, ha4]
              cases a6 with
              | none =>
                obtain ⟨he, hs⟩ := Prod.mk.inj (throwE_mem h7)
                refine ⟨hs, hne, Or.inr ⟨ptr, pool, htab, hk, ?_⟩⟩
                rw [← hres] at *
                exact he.trans rfl
              | some r =>
                obtain ⟨he, hs⟩ := Prod.mk.inj (returnOkE_mem h7)
                refine ⟨hs, hne, Or.inr ⟨ptr, pool, htab, hk, ?_⟩⟩
                rw [he, ← hres]
                rfl
            · exact absurd (returnOkE_mem h6) (by intro e; cases e)
          · obtain ⟨a, s', -, e'⟩ := liftE_mem h4
            cases e'
      · exact absurd (Prod.mk.inj (returnOkE_mem h2)).1 (by intro e; cases e)
    · obtain ⟨a, s', -, e'⟩ := liftE_mem h1
      cases e'
  · obtain ⟨a, s', -, e'⟩ := liftE_mem h0
    cases e'

theorem fva_state {σ : State DetExt} {asid : Asid} {y : Except LookupFailure ObjRef × State DetExt}
    (h : y ∈ ((findVspaceForAsid asid : LFMonad DetExt ObjRef) σ).1) : y.2 = σ := (fva_char h).1

/-- **`find_vspace_for_asid_reads_respects`**: for an ASID of the subject, the same root in both states. -/
theorem findVspaceForAsid_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {asid : Asid} (ha : aag.asidAbs asid = aag.subject) :
    ERun aag l (findVspaceForAsid asid : LFMonad DetExt ObjRef) s t := by
  intro x hx y hy
  obtain ⟨hxs, hne, hxc⟩ := fva_char hx
  obtain ⟨hys, -, hyc⟩ := fva_char hy
  have hE : EquivAsidX asid s t := (hI.states _ SubjectReads.lrefl).asids asid hne ha
  have hres : x.1 = y.1 := by
    rcases hxc with ⟨hn, hx1⟩ | ⟨ptr, pool, htab, hk, hx1⟩
    · rcases hyc with ⟨hn', hy1⟩ | ⟨ptr', pool', htab', hk', hy1⟩
      · rw [hx1, hy1]
      · exfalso
        rw [← hE.1, hn] at htab'
        cases htab'
    · rcases hyc with ⟨hn', -⟩ | ⟨ptr', pool', htab', hk', hy1⟩
      · exfalso
        rw [← hE.1, htab] at hn'
        cases hn'
      · rw [← hE.1, htab] at htab'
        obtain rfl : ptr = ptr' := Option.some.inj htab'
        obtain ⟨-, h4⟩ := hE.2 ptr htab
        have hq := h4 pool pool' (by simp [asidPoolOfX, hk]) (by simp [asidPoolOfX, hk'])
        rw [hx1, hy1, hq]
  exact ⟨hres, by rw [hxs, hys]; exact hI, by rw [hxs, hys]; exact hA⟩

end

end

end Fl4Proofs.P4
