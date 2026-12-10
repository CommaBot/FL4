/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2e decode, the VSpace reads** the frame and table decoders make: `NdSim` forms of
`findVspaceForAsid` and of building and checking mapping entries.

`findVspaceForAsid` of an ASID of the subject reads one entry of the ASID table and one entry of the pool it names. The pool **object** need
not be the subject's (the policy gives only `asidPoolMapsAsid`), so the runs are compared entry by entry through `EquivAsidX` (`xda_pool`).
`xda_entries`: `createMappingEntries` walks the subject's tables (`ConfVsLkX`), reads `x64Plat.hugePages` for a huge page, and
`ensureSafeMapping` reads the entry to be replaced for large and huge pages. Premises: `PasRefined`, `VsAligned`. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfDecodeArchX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xda_failE {ε α β : Type} {m : SMonad DetExt α} {σ : State DetExt} (h : m σ = (∅, True))
    (f : α → NonDetE (State DetExt) ε β) : ExceptT.run (NonDetE.liftE m >>= f) σ = (∅, True) := by
  have bf : ∀ {γ δ : Type} (m : SMonad DetExt γ) (g : γ → SMonad DetExt δ), m σ = (∅, True) → NonDet.bind m g σ = (∅, True) :=
    fun m g h => by
      unfold NonDet.bind
      rw [h]
      refine Prod.ext (Set.ext fun x => ?_) (eq_true (Or.inl trivial))
      exact ⟨fun ⟨_, hy, _⟩ => hy.elim, fun hx => hx.elim⟩
  exact bf (NonDet.bind m (fun a => NonDet.pure (Except.ok a))) _ (bf m _ h)

theorem xda_poolRun {σ : State DetExt} {ptr : ObjRef} :
    (∀ q, asidPoolOfX σ ptr = some q → (getAsidPool ptr : SMonad DetExt _) σ = ({(q, σ)}, False)) ∧
    (asidPoolOfX σ ptr = none → (getAsidPool ptr : SMonad DetExt (AsidLowIndex → Option ObjRef)) σ = (∅, True)) := by
  have g : ∀ ko, σ.kheap ptr = some ko → (getObject ptr : SMonad DetExt KernelObject) σ = ({(ko, σ)}, False) := fun ko h => by
    unfold getObject NonDet.getsThe readObject
    rw [h]; rfl
  have bf : ∀ {γ δ : Type} (m : SMonad DetExt γ) (g : γ → SMonad DetExt δ), m σ = (∅, True) → NonDet.bind m g σ = (∅, True) :=
    fun m g h => by
      unfold NonDet.bind
      rw [h]
      refine Prod.ext (Set.ext fun x => ?_) (eq_true (Or.inl trivial))
      exact ⟨fun ⟨_, hy, _⟩ => hy.elim, fun hx => hx.elim⟩
  unfold getAsidPool asidPoolOfX
  cases hk : σ.kheap ptr with
  | none =>
    refine ⟨fun q h => (by cases h), fun _ => bf _ _ ?_⟩
    unfold getObject NonDet.getsThe readObject
    rw [hk]; rfl
  | some ko =>
    have e : ∀ (f : KernelObject → SMonad DetExt (AsidLowIndex → Option ObjRef)),
        ((getObject ptr : SMonad DetExt KernelObject) >>= f) σ = f ko σ := fun f => nd_bind_one' (g ko hk) f
    rw [e]
    cases ko with
    | archObj a =>
      cases a with
      | asidPool p => exact ⟨fun q h => (Option.some.inj h) ▸ rfl, fun h => (by cases h)⟩
      | _ => exact ⟨fun q h => (by cases h), fun _ => rfl⟩
    | _ => exact ⟨fun q h => (by cases h), fun _ => rfl⟩

/-- Reading one entry of a pool that the two runs agree on (`EquivAsidX`): the pool objects need not be equal. -/
theorem xda_pool {s t : State DetExt} {ptr : ObjRef} {i : AsidLowIndex}
    (ex : (∃ q, asidPoolOfX s ptr = some q) ↔ (∃ q, asidPoolOfX t ptr = some q))
    (eq : ∀ q q', asidPoolOfX s ptr = some q → asidPoolOfX t ptr = some q' → q i = q' i) {β : Type}
    (k : Option ObjRef → LFMonad DetExt β) (hk : ∀ o, NdSimE (k o) s t) :
    NdSimE (NonDetE.liftE (getAsidPool ptr) >>= fun pool => k (pool i) : LFMonad DetExt β) s t := by
  cases hs : asidPoolOfX s ptr with
  | some q =>
    obtain ⟨q', ht⟩ := ex.mp ⟨q, hs⟩
    refine xda_congr (Fl4Proofs.P3.Endp.runE_liftE_bind (xda_poolRun.1 q hs)) ?_ (hk (q i))
    rw [eq q q' hs ht]
    exact Fl4Proofs.P3.Endp.runE_liftE_bind (xda_poolRun.1 q' ht)
  | none =>
    have ht : asidPoolOfX t ptr = none := by
      cases ht : asidPoolOfX t ptr with
      | none => rfl
      | some q' =>
        obtain ⟨q, h⟩ := ex.mpr ⟨q', ht⟩
        rw [hs] at h; cases h
    exact xda_congr (m' := NonDet.fail) (xda_failE (xda_poolRun.2 hs) _) (xda_failE (xda_poolRun.2 ht) _) (NdSim.fail s t)

theorem findVspaceForAsid_sim (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {asid : Asid} (ha : aag.asidAbs asid = aag.subject) :
    NdSimE (findVspaceForAsid asid : LFMonad DetExt ObjRef) s t := by
  unfold findVspaceForAsid
  refine NdSimE.bind (NdSimE.liftE (NdSim.assert _ s t)) (fun _ hm => ?_)
  have ne : asid ≠ 0 := by
    obtain ⟨u, s', hu, -⟩ := liftE_mem hm
    intro h
    have := hu.1
    rw [h] at this
    exact absurd this (by decide)
  have rd : SubjectReads aag.policy aag.subject (aag.asidAbs asid) := by rw [ha]; exact SubjectReads.lrefl
  have htbl : s.archState.x64AsidTable (asidHighBitsOf asid) = t.archState.x64AsidTable (asidHighBitsOf asid) :=
    ((hI.states _ rd).asids asid ne rfl).1
  have run : ∀ (k : (AsidHighIndex → Option ObjRef) → LFMonad DetExt ObjRef) (k' : Option ObjRef → LFMonad DetExt ObjRef),
      (∀ f, k f = k' (f (asidHighBitsOf asid))) → NdSimE (k' (s.archState.x64AsidTable (asidHighBitsOf asid))) s t →
      NdSimE (NonDetE.liftE (NonDet.gets fun σ : State DetExt => σ.archState.x64AsidTable) >>= k) s t := by
    intro k k' hk h
    have r : ∀ σ : State DetExt, σ.archState.x64AsidTable (asidHighBitsOf asid) = s.archState.x64AsidTable (asidHighBitsOf asid) →
        ExceptT.run (NonDetE.liftE (NonDet.gets fun σ : State DetExt => σ.archState.x64AsidTable) >>= k) σ =
          ExceptT.run (k' (s.archState.x64AsidTable (asidHighBitsOf asid))) σ := fun σ hσ => by
      rw [Fl4Proofs.P3.Endp.runE_liftE_bind (show (NonDet.gets fun σ : State DetExt => σ.archState.x64AsidTable) σ =
        ({(σ.archState.x64AsidTable, σ)}, False) from rfl), hk, hσ]
    exact xda_congr (r s rfl) (r t htbl.symm) h
  refine run _ (fun o => do
    let poolPtr ← NonDetE.returnOk o
    let pool ← match poolPtr with
      | some ptr => NonDetE.liftE (getAsidPool ptr)
      | none => NonDetE.throwError .invalidRoot
    let pml4 ← NonDetE.returnOk (nativeAsidRoot (pool (asidLowBitsOf asid)))
    match pml4 with
    | some ptr => NonDetE.returnOk ptr
    | none => NonDetE.throwError .invalidRoot) (fun _ => rfl) ?_
  xnd_sub
  cases ho : s.archState.x64AsidTable (asidHighBitsOf asid) with
  | none => exact xda_throwBind _ _
  | some ptr =>
    have hE := ((hI.states _ rd).asids asid ne rfl).2 ptr ho
    dsimp only
    exact xda_pool hE.1 hE.2 (fun o => do
      let pml4 ← NonDetE.returnOk (nativeAsidRoot o)
      match pml4 with
      | some ptr => NonDetE.returnOk ptr
      | none => NonDetE.throwError .invalidRoot) (fun o => by xnd_sub; split <;> xnd_fin)

theorem xda_lef {α : Type} {s t : State DetExt} (b : Bool) {m : LFMonad DetExt α} (h : NdSimE m s t) :
    NdSimE (lookupErrorOnFailure b m : SEMonad DetExt α) s t :=
  NdSimE.handleE h (fun _ _ => NdSimE.throwError _ s t)

/-- A successful `lookupErrorOnFailure` is a successful lookup. -/
theorem xda_lef_ok {α : Type} {b : Bool} {m : LFMonad DetExt α} {σ σ' : State DetExt} {a : α}
    (h : (Except.ok a, σ') ∈ ((lookupErrorOnFailure b m : SEMonad DetExt α) σ).1) : (Except.ok a, σ') ∈ (m σ).1 := by
  unfold lookupErrorOnFailure NonDetE.handleE at h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := h
  cases r with
  | ok a' =>
    have e := pure_mem h2
    have e1 : a = a' := Except.ok.inj (Prod.mk.inj e).1
    have e2 : σ' = s1 := (Prod.mk.inj e).2
    rw [e1, e2]; exact h1
  | error e =>
    have := throwE_mem h2
    simp at this

/-- Building the entries of a mapping and checking that they may be written. -/
theorem xda_entries (aag : PASX L) {l : L} {s t : State DetExt} (hp : PasRefined aag s) (hal : VsAligned s) (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (base : Paddr) {vptr : VSpaceRef} (sz : VMPageSize) (R : VMRights)
    (attr : VMAttributes) {v : ObjRef} (hv : WalkAt aag s v) (hu : UserPml4 (ucast 9 (getPml4Index vptr))) {β : Type}
    {k : VMPageEntry × ObjRef → SEMonad DetExt β} (hk : ∀ e, NdSimE (k e) s t) :
    NdSimE (do
      let entries ← createMappingEntries base vptr sz R attr v
      ensureSafeMapping entries
      k entries : SEMonad DetExt β) s t := by
  have rd : ∀ {x : ObjRef}, WalkAt aag s x → s.kheap x = t.kheap x := fun h => xcl_kheap hI hA (Or.inl (canRead_of_owned h.own))
  cases sz with
  | x64SmallPage =>
    refine NdSimE.bind ?_ (fun e he => ?_)
    · exact NdSimE.bind (xda_lef _ (lookupPtSlot_sim aag _ hp hI hA hal hv vptr hu)) (fun _ _ => NdSimE.returnOk _ s t)
    unfold createMappingEntries at he
    rcases bindE_mem he with ⟨p, s1, -, h2⟩ | ⟨_, _, -, h2⟩
    · have ee := Except.ok.inj (Prod.mk.inj (returnOkE_mem h2)).1
      subst ee
      exact NdSimE.bind (NdSimE.returnOk _ s t) (fun _ _ => hk _)
    · simp at h2
  | x64LargePage =>
    refine NdSimE.bind ?_ (fun e he => ?_)
    · exact NdSimE.bind (xda_lef _ (lookupPdSlot_sim aag _ hp hI hA hal hv vptr hu)) (fun _ _ => NdSimE.returnOk _ s t)
    unfold createMappingEntries at he
    rcases bindE_mem he with ⟨p, s1, h1, h2⟩ | ⟨_, _, -, h2⟩
    · have ee := Except.ok.inj (Prod.mk.inj (returnOkE_mem h2)).1
      subst ee
      obtain ⟨-, hw⟩ := lookupPdSlot_walk hp hal hv hu (xda_lef_ok h1)
      obtain ⟨tt, hse, hwt⟩ := hw p rfl
      subst hse
      refine NdSimE.bind ?_ (fun _ _ => hk _)
      refine NdSimE.bind (NdSimE.liftE (NdSim.getPde_at hwt.al (idx_lt vptr _) (rd hwt))) (fun pde _ => ?_)
      cases pde <;> xnd_fin
    · simp at h2
  | x64HugePage =>
    have huge : NdSim (NonDet.gets fun σ : State DetExt => σ.archState.x64Plat.hugePages) s t :=
      xdb_gets (congrArg (fun p => p.hugePages) hI.x64Plat)
    refine NdSimE.bind ?_ (fun e he => ?_)
    · refine NdSimE.bind (NdSimE.liftE huge) (fun _ _ => ?_)
      xnd_unless
      exact NdSimE.bind (xda_lef _ (lookupPdptSlot_sim aag _ hI hA hv vptr)) (fun _ _ => NdSimE.returnOk _ s t)
    unfold createMappingEntries at he
    rcases bindE_mem he with ⟨_, s0, h0, he'⟩ | ⟨_, _, -, h2⟩
    swap
    · simp at h2
    have es0 : s0 = s := by
      obtain ⟨_, _, hg, e0⟩ := liftE_mem h0
      exact (Prod.mk.inj e0).2.trans (Prod.mk.inj hg).2
    rcases bindE_mem he' with ⟨_, s1, h1, he''⟩ | ⟨_, _, -, h2⟩
    swap
    · simp at h2
    have es1 : s1 = s0 := by
      unfold NonDetE.unlessE at h1
      split_ifs at h1
      · exact (Prod.mk.inj (returnOkE_mem h1)).2
      · have := throwE_mem h1; simp at this
    rw [es1, es0] at he''
    rcases bindE_mem he'' with ⟨p, s2, h3, h4⟩ | ⟨_, _, -, h2⟩
    swap
    · simp at h2
    have ee := Except.ok.inj (Prod.mk.inj (returnOkE_mem h4)).1
    subst ee
    obtain ⟨-, hw⟩ := lookupPdptSlot_walk hp hal hv hu (xda_lef_ok h3)
    obtain ⟨tt, hse, hwt⟩ := hw p rfl
    subst hse
    refine NdSimE.bind ?_ (fun _ _ => hk _)
    refine NdSimE.bind (NdSimE.liftE (NdSim.getPdpte_at hwt.al (idx_lt vptr _) (rd hwt))) (fun pdpte _ => ?_)
    cases pdpte <;> xnd_fin

end

end Fl4Proofs.P4
