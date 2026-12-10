/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2a-2w: the witness of `makePool`** (policy `gD`, `PolicyWfNI`).

`performAsidControlInvocation_rr` (`ConfArchAsidCtl`) on the pair `acS o` of states that differ in the hidden notification `0`: the witness
family with the untyped cap over the page at `8192` in slot `(4, [false])` (the parent) and the null slot `(4, [true])` (the destination).
Both states are `PasRefined`, the outcomes exist, stay `ReadsEquiv`/`AffectsEquiv` and still differ. No premises. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfArchAsidCtl
import Fl4ProofsA64.P4.ConfWitUntyped
import Fl4ProofsA64.P4.ConfWitDeleteOut
import Fl4ProofsA64.P4.ConfWitIrqCtl

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

theorem mapMx_ex {ι : Type} (f : ι → MachineMonad Unit) :
    ∀ l : List ι, (∀ i ∈ l, ∀ ms, ∃ ms', ((), ms') ∈ (f i ms).1) → ∀ ms, ∃ ms', ((), ms') ∈ (NonDet.mapMx f l ms).1
  | [], _, ms => ⟨ms, Set.mem_singleton _⟩
  | i :: l, h, ms => by
    obtain ⟨m1, h1⟩ := h i List.mem_cons_self ms
    obtain ⟨m2, h2⟩ := mapMx_ex f l (fun j hj => h j (List.mem_cons_of_mem _ hj)) m1
    have e : (NonDet.mapMx f (i :: l) : MachineMonad Unit) = (f i >>= fun _ => NonDet.mapMx f l) := rfl
    exact ⟨m2, by rw [e]; exact ⟨((), m1), h1, h2⟩⟩

theorem page_word_aligned (x : Word) : ((8192 : Word) + x * (8192 + BitVec.ofNat 64 wordSize - 8192)) &&& mask 3 = 0 := by
  have e : ((8192 : Word) + BitVec.ofNat 64 wordSize - 8192) = 8 := by decide
  have m : (mask 3 : Word).toNat = 2 ^ 3 - 1 := by decide
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.toNat_add, BitVec.toNat_mul]

/-- Freeing the page at `8192` has an outcome. -/
theorem freePage_ex (ms : MachineState) : ∃ ms', ((), ms') ∈ (freeMemory 8192 pageBits ms).1 := by
  unfold freeMemory
  refine mapMx_ex _ _ (fun p hp ms => ?_) ms
  have hal : p &&& mask 3 = 0 := by
    unfold uptoEnumStep at hp
    split_ifs at hp
    · simp at hp
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
      exact page_word_aligned x
  unfold storeWord
  exact ⟨_, ((), ms), ⟨hal, rfl⟩, rfl⟩

def aCap : Cap := .untypedCap false 8192 pageBits 0
def aCs : CnodeContents := Function.update csF [false] (some aCap)
def acK (o : Notification) : State Unit := updK (jS (fBase o)) 4 (.cnode 1 aCs)
def acS (o : Notification) : State DetExt := emb (acK o)

theorem aCs_wf : wellFormedCnodeN 1 aCs := wf_updA _ csF_wf rfl

theorem aCs_h : ∀ l c, aCs l = some c → c = .nullCap ∨ (∃ e b R, c = .endpointCap e b R ∧ e ≠ 0) ∨ ExtCap c := fun l c hc => by
  simp only [aCs, aCap, Function.update_apply, csF] at hc
  split_ifs at hc
  all_goals first
    | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by decide))))
    | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
    | (cases hc; exact Or.inl rfl)
    | (cases hc)

theorem acS_refined {o : Notification} (ho : o = nIdle ∨ o = nAct) : PasRefined (wAag gD ExL.lo) (acS o) :=
  pasRefined_emb.2 (wit_refinedD ((jS_witSt (fBase_ok o (ntfn_ok ho))).upd 4 (cnode_wo aCs_h)))

theorem acS_k4 (o : Notification) : (acS o).kheap 4 = some (.cnode 1 aCs) := by simp [acS, acK, emb, updK_kheap]

theorem acS_k0 (o : Notification) : (acS o).kheap 0 = some (.notification o) := by
  simp only [acS, acK, emb, updK_kheap]
  rw [Function.update_of_ne (by decide)]
  simp [jS_kheap, jK, fBase]

theorem NEatP.doExt_bind_at {eop : NonDet DetState Unit} {g : Unit → NonDet (State DetExt) Unit} {s : State DetExt}
    {P : Unit × State DetExt → Prop} (hne : NEat eop s) (hg : ∀ e, NEatP (g ()) { s with exst := e } P) :
    NEatP (doExtendedOp eop >>= g) s P := by
  obtain ⟨⟨u, σ''⟩, h⟩ := hne
  exact NEatP.bind_of () _ (doExtendedOp_memD h) (hg _)

def fCs : CnodeContents := Function.update aCs [false] (some (maxFreeIndexUpdate aCap))
def poolCap : Cap := .archObjectCap (.asidPoolCap 8192 0)

/-- The cap insertion has an outcome that leaves the hidden object `0` alone. -/
theorem ciPool_ex (σ : State DetExt) (hk : σ.kheap 4 = some (.cnode 1 fCs)) :
    NEatP (capInsert poolCap (4, [false]) (4, [true]) : SMonad DetExt Unit) σ (fun x => x.2.kheap 0 = σ.kheap 0) := by
  have wf : wellFormedCnodeN 1 fCs := wf_updA _ aCs_wf rfl
  have g1 : (maxFreeIndexUpdate aCap, σ) ∈ ((getCap (4, [false]) : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk wf (by simp [fCs])
  have g2 : (Cap.nullCap, σ) ∈ ((getCap (4, [true]) : SMonad DetExt Cap) σ).1 := getCap_cn_memD hk wf (by simp [fCs, aCs, csF])
  have h5 : ((), σ) ∈ ((setUntypedCapAsFull (maxFreeIndexUpdate aCap) poolCap (4, [false]) : SMonad DetExt Unit) σ).1 := by
    unfold setUntypedCapAsFull
    rw [if_neg (by simp [isUntypedCap, poolCap])]
    exact Set.mem_singleton _
  have h6 := setCap_cnode_memD (σ := σ) (p := 4) (idx := [true]) poolCap hk wf rfl
  unfold capInsert
  refine NEatP.bind_of _ σ g1 (NEatP.bind_of _ σ (Set.mem_singleton _) (NEatP.bind_of _ σ g2 (NEatP.bind_of () σ ⟨rfl, rfl⟩
    (NEatP.bind_of () σ h5 (NEatP.bind_of () _ h6 ?_)))))
  refine NEatP.bind_of _ _ (Set.mem_singleton _) (NEatP.bind_of _ _ (Set.mem_singleton _) (NEatP.bind_of _ _ (Set.mem_singleton _)
    (NEatP.bind_of _ _ (Set.mem_singleton _) ?_)))
  refine NEatP.bind_of () _ ⟨(_, _), Set.mem_singleton _, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩⟩ ?_
  refine NEatP.doExt_bind_at (capInsertExt_ne _ _ _ _ _ _) fun e => ?_
  refine ⟨_, ⟨(_, _), Set.mem_singleton _, Set.mem_singleton _⟩, ?_⟩
  exact Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide) (some (.cnode 1 (Function.update fCs [true] (some poolCap)))) σ.kheap

theorem rr1_ex (σ : State DetExt) : NEat (retypeRegion 8192 1 0 (.archObject .asidPoolObj) false : SMonad DetExt (List ObjRef)) σ := by
  unfold retypeRegion
  refine NEat.bind_of _ σ (Set.mem_singleton _) (NEat.bind_of _ σ (Set.mem_singleton _) ?_)
  refine NEat.bind_of () (rgSt σ (List.map (fun p => ptrAdd 8192 (p * 2 ^ objBitsApi (.archObject .asidPoolObj) 0)) (List.range 1))
    (defaultObject (.archObject .asidPoolObj) false 0 σ.curDomain)) ?h ?k
  case h =>
    unfold NonDet.when
    rw [if_pos (by intro h; cases h)]
    exact mem_bind_ndD (x := (σ.kheap, σ)) (Set.mem_singleton _) (mem_bind_ndD (x := (σ.curDomain, σ)) (Set.mem_singleton _)
      (mem_bind_ndD (x := (_, σ)) (Set.mem_singleton _) rfl))
  case k => exact ⟨_, Set.mem_singleton _⟩

/-- Deleting the page at `8192` has an outcome that keeps every object below it. -/
theorem delPage_ex (σ : State DetExt) : ∃ s1, ((), s1) ∈ ((deleteObjects 8192 pageBits : SMonad DetExt Unit) σ).1 ∧
    ∀ y : ObjRef, y.toNat < 8192 → s1.kheap y = σ.kheap y := by
  obtain ⟨ms, hms⟩ := freePage_ex σ.machineState
  refine ⟨detype {x | (8192 : Word) ≤ x ∧ x ≤ 8192 + 2 ^ pageBits - 1} { σ with machineState := ms }, ?_, fun y hy => ?_⟩
  · unfold deleteObjects
    exact ⟨((), { σ with machineState := ms }), doMachineOp_mem_rev hms, rfl⟩
  · unfold detype
    dsimp only
    rw [if_neg]
    intro h
    have : (8192 : Word).toNat ≤ y.toNat := BitVec.le_def.1 h.1
    have e : (8192 : Word).toNat = 8192 := by decide
    omega

/-- `makePool` has an outcome on `acS o` that leaves the hidden object `0` alone. -/
theorem makePool_ex (o : Notification) :
    NEatP (performAsidControlInvocation (.makePool 8192 (4, [true]) (4, [false]) 0) : SMonad DetExt Unit) (acS o)
      (fun x => x.2.kheap 0 = (acS o).kheap 0) := by
  obtain ⟨s1, hd, out⟩ := delPage_ex (acS o)
  have k4 : s1.kheap 4 = some (.cnode 1 aCs) := (out 4 (by decide)).trans (acS_k4 o)
  unfold performAsidControlInvocation
  dsimp only
  refine NEatP.bind_of (m := deleteObjects 8192 pageBits) () s1 hd ?_
  refine NEatP.bind_of aCap s1 (getCap_cn_memD k4 aCs_wf (by simp [aCs])) ?_
  refine NEatP.bind_of () _ (setCap_cnode_memD (σ := s1) (p := 4) (idx := [false]) (maxFreeIndexUpdate aCap) k4 aCs_wf rfl) ?_
  let s3 : State DetExt := { s1 with kheap := Function.update s1.kheap 4 (some (.cnode 1 fCs)) }
  obtain ⟨⟨r, s4⟩, h4⟩ := rr1_ex s3
  have hpt : ptrsOf 8192 1 0 (.archObject .asidPoolObj) = [8192] := by simp [ptrsOf, ptrAdd, List.range_succ]
  have e4 : s4.kheap = Function.update s3.kheap 8192 (some (defaultObject (.archObject .asidPoolObj) false 0 s3.curDomain)) := by
    obtain ⟨-, hr⟩ := retypeRegion_mem h4
    rcases hr with ⟨hu, -⟩ | ⟨-, e⟩
    · cases hu
    · dsimp only at e; rw [e, hpt]; rfl
  refine NEatP.bind_of r s4 h4 ?_
  have k44 : s4.kheap 4 = some (.cnode 1 fCs) := by
    rw [e4, Function.update_of_ne (show (4 : ObjRef) ≠ 8192 by decide)]
    show Function.update s1.kheap 4 (some (.cnode 1 fCs)) 4 = _
    simp
  have k40 : s4.kheap 0 = (acS o).kheap 0 := by
    rw [e4, Function.update_of_ne (show (0 : ObjRef) ≠ 8192 by decide)]
    show Function.update s1.kheap 4 (some (.cnode 1 fCs)) 0 = _
    rw [Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide)]
    exact out 0 (by decide)
  obtain ⟨⟨u, s5⟩, h5, k5⟩ := ciPool_ex s4 k44
  refine NEatP.bind_of () s5 h5 (NEatP.bind_of () s5 ⟨by decide, rfl⟩ ?_)
  refine NEatP.bind_of _ s5 (Set.mem_singleton _) (NEatP.bind_of _ s5 (Set.mem_singleton _) ?_)
  exact ⟨_, Set.mem_singleton _, k5.trans k40⟩

/-- **`performAsidControlInvocation_rr` at `DetExt`** (policy `gD`): the pair `acS nIdle`/`acS nAct`, both `PasRefined`, the outcomes exist,
stay `ReadsEquiv`/`AffectsEquiv`, and still differ in the hidden notification `0`. -/
theorem makePool_witness :
    PasRefined (wAag gD ExL.lo) (acS nIdle) ∧ PasRefined (wAag gD ExL.lo) (acS nAct) ∧
    ReadsEquiv (wAag gD ExL.lo) (acS nIdle) (acS nAct) ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo (acS nIdle) (acS nAct) ∧
    ∃ x y : Unit × State DetExt,
      x ∈ ((performAsidControlInvocation (.makePool 8192 (4, [true]) (4, [false]) 0) : SMonad DetExt Unit) (acS nIdle)).1 ∧
      y ∈ ((performAsidControlInvocation (.makePool 8192 (4, [true]) (4, [false]) 0) : SMonad DetExt Unit) (acS nAct)).1 ∧
      ReadsEquiv (wAag gD ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gD ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen (wAag gD ExL.lo) ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hRp, hAp⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 aCs) [4]
  replace hRp : ReadsEquiv (wAag gD ExL.lo) (acS nIdle) (acS nAct) := hRp
  replace hAp : AffectsEquiv (wAag gD ExL.lo) ExL.lo (acS nIdle) (acS nAct) := hAp
  have pI := acS_refined (o := nIdle) (Or.inl rfl)
  have pA := acS_refined (o := nAct) (Or.inr rfl)
  obtain ⟨x, hx, kx⟩ := makePool_ex nIdle
  obtain ⟨y, hy, ky⟩ := makePool_ex nAct
  have c4 : (wAag gD ExL.lo).canRead 4 := canRead_of_owned (by simp [wAag])
  have cf : (wAag gD ExL.lo).canRead 8192 := canRead_of_owned (by simp [wAag])
  have rr := performAsidControlInvocation_rr (wAag gD ExL.lo) ExL.lo 8192 (4, [true]) (4, [false]) 0 _ _ hRp hAp
    ⟨c4, c4, cf, rfl, CdtLab.ofPas pI gD_policyWfNI⟩ ⟨c4, c4, cf, rfl, CdtLab.ofPas pA gD_policyWfNI⟩ x hx y hy
  refine ⟨pI, pA, hRp, hAp, x, y, hx, hy, rr.2.1, rr.2.2, fun e => pair_ne ?_⟩
  have := congrArg (fun σ : State DetExt => σ.kheap 0) e
  simp only [kx, ky, acS_k0] at this
  simpa using this

end

end Fl4ProofsA64.P4
