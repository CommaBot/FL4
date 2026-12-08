/-
P4 (DESIGN.md §9), confidentiality **C9 chunk 2a**: `resetUntypedCap` on the real two-chunk path (policy `gD`, `PolicyWfNI`).
The untyped cap covers `4096..8191` (`sz = 12`, free index `512`); with `resetChunkBits = 8` the chunk list is `[1, 0]`, so the run clears two blocks,
rewrites the cap twice and passes the preemption point twice (work units `1`, `2`), then `archPostResetUntyped` runs its cache maintenance.
Premise: `hrc` [P] (`resetChunkBits = 8`; `kernelConfig` is opaque). No [J]/[W].
-/
import Fl4ProofsA64.P4.ConfWitUntypedResetTop
import Fl4ProofsA64.P4.ConfWitArchWalk

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

def ckCu : CnodeContents := Function.update csF [false] (some (.untypedCap false 4096 12 512))
def ckK (o : Notification) : State Unit := updK (jS (fBase o)) 4 (.cnode 1 ckCu)
abbrev ckD (σ : State DetExt) : State DetExt := { memUpd σ (fun _ => True) (fun a => if a = 4096 ∨ a = 4352 then 1 else 0) with curSc := 6 }
def ckS (o : Notification) : State DetExt := ckD (emb (ckK o))
theorem ckCu_wf : wellFormedCnodeN 1 ckCu := wf_updA _ csF_wf rfl
theorem ckK_wit (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (ckK o) :=
  (jS_witSt (fBase_ok o (ntfn_ok ho))).upd 4 (cnode_wo (fun l c hc => by
    simp only [ckCu, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by norm_num))))
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc; exact Or.inl rfl)
      | (cases hc)))

theorem ckS_k4 (o : Notification) : (ckS o).kheap 4 = some (.cnode 1 ckCu) := by
  show (ckK o).kheap 4 = _
  simp [ckK, updK_kheap]

theorem ckS_pair : ReadsEquiv aagC (ckS nIdle) (ckS nAct) ∧ AffectsEquiv aagC ExL.lo (ckS nIdle) (ckS nAct) := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hRp, hAp⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 ckCu) [4]
  have hI := hRp.memUpd_same (fun _ => True) (fun a => if a = 4096 ∨ a = 4352 then 1 else 0)
  have hJ := hAp.memUpd_same (fun _ => True) (fun a => if a = 4096 ∨ a = 4352 then 1 else 0)
  refine ⟨{ hI with states := fun d hd => ?_, curSc := fun _ => rfl }, fun hc => ?_⟩
  · have h := hI.states d hd
    unfold StatesEquivForLabels at h ⊢
    exact { h with }
  · have h := hJ hc
    unfold StatesEquivForLabels at h ⊢
    exact { h with }

/-! ### Machine steps with explicit outcomes -/

theorem ck_mapMx : ∀ (l : List Word), (∀ p ∈ l, p &&& mask 3 = 0) → ∀ ms : MachineState,
    ((), { ms with underlyingMemory := l.foldl (fun m p => storeB p 0 m) ms.underlyingMemory }) ∈
      ((NonDet.mapMx (fun p => storeWord p 0) l : NonDet MachineState Unit) ms).1
  | [], _, _ => rfl
  | p :: l, h, ms => by
    show _ ∈ ((storeWord p 0 >>= fun _ => NonDet.mapMx (fun p => storeWord p 0) l) ms).1
    refine mem_bind_ndD (x := ((), { ms with underlyingMemory := storeB p 0 ms.underlyingMemory })) ?_ (ck_mapMx l (fun q hq => h q (List.mem_cons_of_mem _ hq)) _)
    unfold storeWord
    exact mem_bind_ndD (x := ((), ms)) ⟨h p List.mem_cons_self, rfl⟩ rfl

/-- The memory after zeroing the words `b, b+8 .. c`. -/
def ckC (b c : Word) (σ : State DetExt) : State DetExt :=
  { σ with machineState := { σ.machineState with underlyingMemory :=
    (uptoEnumStep b (b + BitVec.ofNat 64 wordSize) c).foldl (fun m p => storeB p 0 m) σ.machineState.underlyingMemory } }

/-- Every word of `uptoEnumStep ptr (ptr + 8) hi` is 8-aligned when `ptr` is (proved structurally: no kernel evaluation of the list). -/
theorem ck_al {ptr hi : Word} (hal : ptr.toNat % 8 = 0) :
    ∀ p ∈ uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) hi, p &&& mask 3 = 0 := by
  intro p hp
  unfold uptoEnumStep at hp
  split_ifs at hp with hlt
  · cases hp
  · rw [List.mem_map] at hp
    obtain ⟨x, _, rfl⟩ := hp
    have hws : BitVec.ofNat 64 wordSize = 8#64 := by decide
    have hm3 : (mask 3 : BitVec 64) = 7#64 := by decide
    rw [hws, hm3]
    have hsub : ptr + 8#64 - ptr = 8#64 := by bv_omega
    rw [hsub]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 3,
      BitVec.toNat_add, BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      show (0 : BitVec 64).toNat = 0 from rfl]
    omega

theorem ck_dm (σ : State DetExt) (b c : Word) (h : ∀ p ∈ uptoEnumStep b (b + BitVec.ofNat 64 wordSize) c, p &&& mask 3 = 0) :
    ((), ckC b c σ) ∈ ((doMachineOp (NonDet.mapMx (fun p => storeWord p 0) (uptoEnumStep b (b + BitVec.ofNat 64 wordSize) c)) : SMonad DetExt Unit) σ).1 :=
  doMachineOp_mem_rev (ck_mapMx _ h _)

theorem ck_pp (σ : State DetExt) (w : Word) (hw : σ.exst.workUnitsCompletedInternal = w) (hl : decide (workUnitsLimit ≤ w + 1) = false) :
    ((Except.ok () : Except Unit Unit), wuSet σ (w + 1)) ∈ ((preemptionPoint : PMonad DetExt Unit) σ).1 := by
  subst hw
  let τ := wuSet σ (σ.exst.workUnitsCompletedInternal + 1)
  unfold preemptionPoint
  refine mem_bindE_okD (a := ()) (s' := τ) (mem_liftED (doExtendedOp_memD (σ'' := τ) rfl)) ?_
  unfold Fl4SpecA64.orChoiceE
  refine mem_bindE_okD (a := τ) (s' := τ) (mem_liftED rfl) (mem_bindE_okD (a := (false, τ)) (s' := τ) (mem_liftED ⟨?_, rfl⟩) rfl)
  show (false, τ) ∈ (workUnitsLimitReached τ).1
  exact ⟨(σ.exst.workUnitsCompletedInternal + 1, τ), rfl, Prod.ext hl.symm rfl⟩

theorem ck_post (σ : State DetExt) : ∃ s', ((), s') ∈ ((archPostResetUntyped false 12 : SMonad DetExt Unit) σ).1 ∧ s'.kheap = σ.kheap ∧ s'.archState = σ.archState := by
  unfold archPostResetUntyped NonDet.when
  rw [if_pos (by simp [pageBits])]
  obtain ⟨⟨u1, m1⟩, h1⟩ := ml_ex dsbImpl σ.machineState
  obtain ⟨⟨u2, m2⟩, h2⟩ := ml_ex invalidate_I_PoUImpl m1
  obtain ⟨⟨u3, m3⟩, h3⟩ := ml_ex dsbImpl m2
  obtain ⟨⟨u4, m4⟩, h4⟩ := ml_ex isbImpl m3
  exact ⟨_, doMachineOp_mem_rev (mem_bind_ndD (x := (u1, m1)) h1 (mem_bind_ndD (x := (u2, m2)) h2 (mem_bind_ndD (x := (u3, m3)) h3 h4))), rfl, rfl⟩

/-! ### One chunk of the loop -/

abbrev ckB (i : Nat) : Word := 4096 + (BitVec.ofNat 64 i <<< 8)

abbrev ckF (i : Nat) : PMonad DetExt Unit := do
  NonDetE.liftE (doMachineOp (clearMemory (ckB i) (2 ^ 8)))
  NonDetE.liftE (setCap (.untypedCap false 4096 12 (i * 2 ^ 8)) csSlot)
  preemptionPoint

/-- The state after chunk `i`: block zeroed, cap rewritten to free index `i * 256`, one more work unit. -/
def ckU (i : Nat) (σ : State DetExt) (cu : CnodeContents) (w : Word) : State DetExt :=
  wuSet { ckC (ckB i) (ckB i + BitVec.ofNat 64 (2 ^ 8) - 1) σ with
    kheap := Function.update σ.kheap 4 (some (.cnode 1 (Function.update cu [false] (some (.untypedCap false 4096 12 (i * 2 ^ 8)))))) } (w + 1)

theorem ck_chunk (i : Nat) (σ : State DetExt) (cu : CnodeContents) (hk : σ.kheap 4 = some (.cnode 1 cu)) (hwf : wellFormedCnodeN 1 cu) (w : Word)
    (hw : σ.exst.workUnitsCompletedInternal = w) (hl : decide (workUnitsLimit ≤ w + 1) = false)
    (hal : ∀ p ∈ uptoEnumStep (ckB i) (ckB i + BitVec.ofNat 64 wordSize)
      (ckB i + BitVec.ofNat 64 (2 ^ 8) - 1), p &&& mask 3 = 0) :
    ((Except.ok () : Except Unit Unit), ckU i σ cu w) ∈ ((ckF i : PMonad DetExt Unit).run σ).1 :=
  mem_bindE_okD (a := ()) (s' := ckC _ _ σ) (mem_liftED (ck_dm σ _ _ hal))
    (mem_bindE_okD (a := ()) (mem_liftED (setCap_cnode_memD (σ := ckC _ _ σ) (p := 4) (idx := [false]) _ hk hwf rfl)) (ck_pp _ w hw hl))

theorem ckU_kheap (i : Nat) (σ : State DetExt) (cu : CnodeContents) (w : Word) :
    (ckU i σ cu w).kheap = Function.update σ.kheap 4 (some (.cnode 1 (Function.update cu [false] (some (.untypedCap false 4096 12 (i * 2 ^ 8)))))) := rfl

/-- The chunk list of `resetUntypedCap` at `resetChunkBits = 8` for free index `512` in a `2^12` region: two chunks, highest first. -/
theorem ck_list : ((List.range (2 ^ (12 - 8))).filter (fun i => decide (i * 2 ^ 8 < freeIndexOf (Cap.untypedCap false 4096 12 512)))).reverse = [1, 0] := by decide

set_option maxRecDepth 8000 in
/-- **The real run**: `deleteObjects`, chunk `1`, chunk `0` (each: `clearMemory`, `setCap`, `preemptionPoint`), then `archPostResetUntyped`. -/
theorem ck_run (hrc : resetChunkBits = 8) (o : Notification) :
    ∃ s', ((Except.ok () : Except Unit Unit), s') ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ckS o)).1 ∧ s'.kheap 0 = (ckS o).kheap 0 ∧ s'.archState = (ckS o).archState ∧
      s'.kheap 4 = some (.cnode 1 (Function.update (Function.update ckCu [false] (some (.untypedCap false 4096 12 256))) [false] (some (.untypedCap false 4096 12 0)))) := by
  have g := getCap_cn_memD (σ := ckS o) (ckS_k4 o) ckCu_wf (show ckCu [false] = some (.untypedCap false 4096 12 512) by simp [ckCu])
  let σ1 : State DetExt := detype {x : Word | 4096 ≤ x ∧ x ≤ 4096 + 2 ^ 12 - 1} (ckC 4096 (4096 + 2 ^ 12 - 1) (ckS o))
  have del : ((), σ1) ∈ ((deleteObjects 4096 12 : SMonad DetExt Unit) (ckS o)).1 := by
    unfold deleteObjects freeMemory
    have e := ck_dm (ckS o) 4096 (4096 + 2 ^ 12 - 1) (ck_al (by decide))
    exact mem_bind_ndD (x := ((), ckC 4096 (4096 + 2 ^ 12 - 1) (ckS o))) e rfl
  have k1 : ∀ x : ObjRef, x < 4096 → σ1.kheap x = (ckS o).kheap x := fun x hx =>
    if_neg (fun h => by have h1 : (4096 : Word) ≤ x := h.1; bv_omega)
  have c1 := ck_chunk 1 σ1 ckCu (by rw [k1 4 (by decide)]; exact ckS_k4 o) ckCu_wf 0 rfl (by decide) (ck_al (by decide))
  have k2 : (ckU 1 σ1 ckCu 0).kheap 4 = some (.cnode 1 (Function.update ckCu [false] (some (.untypedCap false 4096 12 256)))) := by simp [ckU_kheap]
  have c2 := ck_chunk 0 (ckU 1 σ1 ckCu 0) _ k2 (wf_updA _ ckCu_wf rfl) 1 rfl (by decide) (ck_al (by decide))
  obtain ⟨s3, h3, k3, a3⟩ := ck_post (ckU 0 (ckU 1 σ1 ckCu 0) _ 1)
  refine ⟨s3, ?_, ?_, ?_, ?_⟩
  · rw [resetUntypedCap_eq]
    refine mem_bindE_okD (mem_liftED g) ?_
    unfold resetCont
    refine mem_bindE_okD (s' := ckS o) (a := 12) (mem_of_runD (run_returnOkD _ _)) (mem_bindE_okD (s' := ckS o) (a := 4096) (mem_of_runD (run_returnOkD _ _)) ?_)
    rw [if_neg (show freeIndexOf (Cap.untypedCap false 4096 12 512) ≠ 0 by decide)]
    refine mem_bindE_okD (a := ()) (s' := σ1) (mem_liftED del) (mem_bindE_okD (s' := σ1) (a := false) (mem_of_runD (run_returnOkD _ _)) ?_)
    dsimp only [isDeviceUntypedCap]
    rw [if_neg (show ¬ (false = true ∨ 12 < resetChunkBits) by simp [hrc]), hrc, ck_list]
    refine mem_bindE_okD (a := ()) (s' := ckU 0 (ckU 1 σ1 ckCu 0) _ 1) ?_ (mem_liftED h3)
    unfold NonDetE.mapMEx
    refine mem_bindE_okD (a := ()) (s' := ckU 1 σ1 ckCu 0) c1 ?_
    unfold NonDetE.mapMEx
    exact mem_bindE_okD (a := ()) (s' := ckU 0 (ckU 1 σ1 ckCu 0) _ 1) c2 rfl
  · rw [k3, ckU_kheap, Function.update_of_ne (by decide), ckU_kheap, Function.update_of_ne (by decide), k1 0 (by decide)]
  · rw [a3]; rfl
  · rw [k3, ckU_kheap]
    simp

/-- **The witness** (premise `hrc` [P]): both runs pass two chunks, are related, keep `PasRefined`, and end different, with the cap at free index `0`. -/
theorem ck_witness (hrc : resetChunkBits = 8) :
    PolicyWfNI aagC ∧ PasRefined aagC (ckS nIdle) ∧ PasRefined aagC (ckS nAct) ∧ ckS nIdle ≠ ckS nAct ∧
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ckS nIdle)).1 ∧ y ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ckS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 := by
  have own : aagC.objAbs 4 = aagC.subject := by simp [aagC, wAag]
  have rc : aagC.canRead 6 := canRead_of_owned (by simp [aagC, wAag])
  have ref : ∀ n, (n = nIdle ∨ n = nAct) → PasRefined aagC (ckS n) := fun n h => pasRefined_trunc.1 (wit_refinedD ((ckK_wit n h).of_eq rfl rfl rfl rfl))
  have cap : ∀ n, capsOfState (ckS n) csSlot = some (.untypedCap false 4096 12 512) := fun n =>
    (getCap_memC (getCap_cn_memD (ckS_k4 n) ckCu_wf (by simp [ckCu]) : (Cap.untypedCap false 4096 12 512, ckS n) ∈ ((getCap csSlot : SMonad DetExt Cap) (ckS n)).1)).1
  have hg : UtGeom (4096 : Word) 12 := ⟨by decide, by decide, by decide⟩
  have hcb : 3 ≤ resetChunkBits := by rw [hrc]; decide
  have k0 : ∀ n, (ckS n).kheap 0 = some (.notification n) := fun n => by show (ckK n).kheap 0 = _; simp [ckK, updK_kheap, jS_kheap, jK, fBase]
  obtain ⟨x, hx, xk0, -, -⟩ := ck_run hrc nIdle
  obtain ⟨y, hy, yk0, -, -⟩ := ck_run hrc nAct
  have rr := resetUntypedCap_rr aagC ExL.lo ckS_pair.1 ckS_pair.2 (p := 4) (cref := [false]) (canRead_of_owned own) rc _ hx _ hy
  have ne : ∀ a b : State DetExt, a.kheap 0 = (ckS nIdle).kheap 0 → b.kheap 0 = (ckS nAct).kheap 0 → a ≠ b := fun a b ha hb h =>
    pair_ne (KernelObject.notification.inj (Option.some.inj ((k0 _).symm.trans (ha.symm.trans ((congrArg (fun s : State DetExt => s.kheap 0) h).trans (hb.trans (k0 _)))))))
  exact ⟨gD_policyWfNI, ref _ (Or.inl rfl), ref _ (Or.inr rfl), ne _ _ rfl rfl, (.ok (), x), (.ok (), y), hx, hy, rfl, rr.2.1, rr.2.2, ne _ _ xk0 yk0,
    (resetUntypedCap_step (ref _ (Or.inl rfl)) own (cap _) hg hcb hx).2, (resetUntypedCap_step (ref _ (Or.inr rfl)) own (cap _) hg hcb hy).2⟩


end

end Fl4ProofsA64.P4
