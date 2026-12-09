/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 2c**: `rstPre_of_decode` (decode → `RstPre`) and witnesses for `RstPre`, `resetUntypedCap_rr` and `invokeUntyped` with `reset = true` (policy `gD`, `PolicyWfNI`).
Premises: `hg` [P] (`UtGeom` of the held untyped cap, l4v `valid_cap`); in the witness `hrc` [P] (`4 < resetChunkBits`; the kernel configuration is opaque).
-/
import Fl4ProofsA64.P4.ConfInvUntypedResetTop
import Fl4ProofsA64.P4.ConfWitC6

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- A decoded untyped invocation names the invoked slot. -/
theorem decodeUntyped_src {σ s' : State DetExt} {label : Data} {args : List Data} {slot src : CslotPtr} {cap : Cap} {excaps : List Cap} {r dev : Bool} {b rb : ObjRef}
    {nt : ApiObjectType} {sz : Nat} {slots : List CslotPtr}
    (h : (Except.ok (.retype src r b rb nt sz slots dev), s') ∈ ((decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) σ).1) : src = slot := by
  unfold decodeUntypedInvocation at h
  repeat' (first | (obtain ⟨_, _, -, h⟩ := bindE_ok h) | split at h | (dsimp only at h))
  all_goals first
    | exact (UntypedInvocation.retype.inj (returnOkE_ok h).1).1
    | (thr h)

/-- **`RstPre` from the decode**: the invoked slot is the subject's and holds an untyped cap of valid geometry. -/
theorem rstPre_of_decode {L : Type} (aag : PASA L) {K : State DetExt → Prop} {σ s' : State DetExt} (hp : PasRefined aag σ) (hK : K σ) {label : Data} {args : List Data}
    {slot src : CslotPtr} {cap : Cap} {excaps : List Cap} (hslot : aag.objAbs slot.1 = aag.subject) (hex : ∀ c ∈ excaps, ∃ ptr, aag.objAbs ptr.1 = aag.subject ∧ capsOfState σ ptr = some c)
    {d dev r : Bool} {base b rb : ObjRef} {z f sz : Nat} {nt : ApiObjectType} {slots : List CslotPtr} (hc : capsOfState σ slot = some (.untypedCap d base z f)) (hg : UtGeom base z)
    (h : (Except.ok (.retype src r b rb nt sz slots dev), s') ∈ ((decodeUntypedInvocation label args slot cap excaps : SEMonad DetExt UntypedInvocation) σ).1) :
    RstPre aag K (.invokeUntyped (.retype src r b rb nt sz slots dev)) σ := by
  have e := decodeUntyped_src h
  exact ⟨utOk_of_decode aag hp hslot hex h, e ▸ hslot, hp, hK, d, base, z, f, e ▸ hc, hg⟩

/-- The witness state `ursS`: free index `8` in the untyped cap, a non-zero byte in its region `16..31`, a readable `curSc`. -/
def ursCu : CnodeContents := Function.update csF [false] (some (.untypedCap false 16 4 8))

def ursK (o : Notification) : State Unit := updK (jS (fBase o)) 4 (.cnode 1 ursCu)
abbrev ursD (σ : State DetExt) : State DetExt := { memUpd σ (fun _ => True) (fun a => if a = 16 then 1 else 0) with curSc := 6 }

def ursS (o : Notification) : State DetExt := ursD (emb (ursK o))
theorem ursCu_wf : wellFormedCnodeN 1 ursCu := wf_updA _ csF_wf rfl
theorem ursK_wit (o : Notification) (ho : o = nIdle ∨ o = nAct) : WitSt (ursK o) :=
  (jS_witSt (fBase_ok o (ntfn_ok ho))).upd 4 (cnode_wo (fun l c hc => by
    simp only [ursCu, Function.update_apply, csF] at hc
    split_ifs at hc
    all_goals first
      | (cases hc; exact Or.inr (Or.inr (ExtCap.untyped _ _ _ _ (by decide) (by norm_num))))
      | (cases hc; exact Or.inr (Or.inl ⟨2, 0, rwF, rfl, by decide⟩))
      | (cases hc; exact Or.inl rfl)
      | (cases hc)))

theorem ursS_k4 (o : Notification) : (ursS o).kheap 4 = some (.cnode 1 ursCu) := by
  show (ursK o).kheap 4 = _
  simp [ursK, updK_kheap]

theorem ursS_pair : ReadsEquiv aagC (ursS nIdle) (ursS nAct) ∧ AffectsEquiv aagC ExL.lo (ursS nIdle) (ursS nAct) := by
  obtain ⟨hR, hA, -⟩ := jS_pair_gen aagC ExL.lo rfl gD_hidden (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  obtain ⟨hRp, hAp⟩ := rgSt_equiv (ReadsEquiv.emb hR) (AffectsEquiv.emb hA) (NonArch.cnode 1 ursCu) [4]
  have hI := hRp.memUpd_same (fun _ => True) (fun a => if a = 16 then 1 else 0)
  have hJ := hAp.memUpd_same (fun _ => True) (fun a => if a = 16 then 1 else 0)
  refine ⟨{ hI with states := fun d hd => ?_, curSc := fun _ => rfl }, fun hc => ?_⟩
  · have h := hI.states d hd
    unfold StatesEquivForLabels at h ⊢
    exact { h with }
  · have h := hJ hc
    unfold StatesEquivForLabels at h ⊢
    exact { h with }

abbrev ursZ (σ : State DetExt) : State DetExt := { σ with machineState := { σ.machineState with underlyingMemory := storeB 24 0 (storeB 16 0 σ.machineState.underlyingMemory) } }

theorem ursZ_mem (σ : State DetExt) : ((), ursZ σ) ∈ ((doMachineOp (NonDet.mapMx (fun p => storeWord p 0) [16, 24]) : SMonad DetExt Unit) σ).1 := by
  have sw : ∀ (p : Word) (ms : MachineState), p &&& mask 3 = 0 → ((), { ms with underlyingMemory := storeB p 0 ms.underlyingMemory }) ∈ (storeWord p 0 ms).1 :=
    fun p ms h => by
      unfold storeWord
      exact mem_bind_ndD (x := ((), ms)) ⟨h, rfl⟩ rfl
  refine doMachineOp_mem_rev ?_
  unfold NonDet.mapMx
  refine mem_bind_ndD (x := ((), _)) (sw 16 _ (by decide)) ?_
  unfold NonDet.mapMx
  exact mem_bind_ndD (x := ((), _)) (sw 24 _ (by decide)) rfl

/-- The state after the reset: both words zeroed (twice), the cap's free index `0` (`cuN`). -/
def ursF (o : Notification) : State DetExt := { ursZ (ursZ (ursS o)) with kheap := Function.update (ursS o).kheap 4 (some (.cnode 1 cuN)) }

theorem urs_reset (o : Notification) (hrc : 4 < resetChunkBits) : ((Except.ok () : Except Unit Unit), ursF o) ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ursS o)).1 := by
  have g : (Cap.untypedCap false 16 4 8, ursS o) ∈ ((getCap csSlot : SMonad DetExt Cap) (ursS o)).1 := getCap_cn_memD (ursS_k4 o) ursCu_wf (by simp [ursCu])
  have del : ((), ursZ (ursS o)) ∈ ((deleteObjects 16 4 : SMonad DetExt Unit) (ursS o)).1 := by
    have e : uptoEnumStep (16 : Word) (16 + BitVec.ofNat 64 wordSize) (16 + 2 ^ 4 - 1) = [16, 24] := by decide
    have hk : detype {x : Word | 16 ≤ x ∧ x ≤ 16 + 2 ^ 4 - 1} (ursZ (ursS o)) = ursZ (ursS o) := by
      have k : (detype {x : Word | 16 ≤ x ∧ x ≤ 16 + 2 ^ 4 - 1} (ursZ (ursS o))).kheap = (ursZ (ursS o)).kheap := by
        funext x
        unfold detype
        dsimp only
        split_ifs with h
        · have ne : ∀ n : Word, n < 16 → x ≠ n := fun n hn e => by
            have h1 : (16 : Word) ≤ x := h.1
            bv_omega
          show none = (ursK o).kheap x
          simp only [ursK, updK_kheap, Function.update_apply, jS_kheap, jK]
          split_ifs
          all_goals first | rfl | exact absurd ‹x = _› (ne _ (by decide))
        · rfl
      exact congrArg (fun f => { ursZ (ursS o) with kheap := f }) k
    unfold deleteObjects freeMemory
    rw [e]
    exact mem_bind_ndD (x := ((), ursZ (ursS o))) (ursZ_mem _) (Prod.ext rfl hk.symm)
  have cl : ((), ursF o) ∈ ((do NonDet.unless false (doMachineOp (clearMemory 16 (2 ^ 4))); setCap (.untypedCap false 16 4 0) csSlot : SMonad DetExt Unit) (ursZ (ursS o))).1 := by
    have e : uptoEnumStep (16 : Word) (16 + BitVec.ofNat 64 wordSize) (16 + BitVec.ofNat 64 (2 ^ 4) - 1) = [16, 24] := by decide
    refine mem_bind_ndD (x := ((), ursZ (ursZ (ursS o)))) ?_ ?_
    · unfold NonDet.unless clearMemory
      rw [if_neg (by decide), e]
      exact ursZ_mem _
    · have h := setCap_cnode_memD (σ := ursZ (ursZ (ursS o))) (p := 4) (idx := [false]) (.untypedCap false 16 4 0) (ursS_k4 o) ursCu_wf rfl
      have eu : Function.update ursCu [false] (some (.untypedCap false 16 4 0)) = cuN := by simp [ursCu, cuN, uCap]
      rw [eu] at h
      exact h
  have ap : ((), ursF o) ∈ ((archPostResetUntyped false 4 : SMonad DetExt Unit) (ursF o)).1 := by
    unfold archPostResetUntyped NonDet.when
    rw [if_neg (by simp [pageBits])]
    rfl
  rw [resetUntypedCap_eq]
  refine mem_bindE_okD (mem_liftED g) ?_
  unfold resetCont
  refine mem_bindE_okD (s' := ursS o) (a := 4) (mem_of_runD (run_returnOkD _ _)) (mem_bindE_okD (s' := ursS o) (a := 16) (mem_of_runD (run_returnOkD _ _)) ?_)
  rw [if_neg (show freeIndexOf (Cap.untypedCap false 16 4 8) ≠ 0 by decide)]
  refine mem_bindE_okD (mem_liftED del) (mem_bindE_okD (s' := ursZ (ursS o)) (a := false) (mem_of_runD (run_returnOkD _ _)) ?_)
  dsimp only [isDeviceUntypedCap]
  rw [if_pos (Or.inr hrc)]
  exact mem_bindE_okD (mem_liftED cl) (mem_liftED ap)

/-- The witness premise `4 < resetChunkBits` (its region of `2^4` bytes is reset in one step) gives the `hcb3` that `resetUntypedCap_step`, `perf_reset` and `handleInvocation_rr5` take.
`kernelConfig` is opaque, so neither bound is provable; the build configuration has `resetChunkBits = 8`. -/
theorem urs_hcb3 (hrc : 4 < resetChunkBits) : 3 ≤ resetChunkBits := Nat.le_of_lt (Nat.lt_of_succ_lt hrc)

/-- **The witness**: `RstPre` holds in two different states, `resetUntypedCap` runs in both (the byte at `16` is cleared), `resetUntypedCap_rr` relates the outcomes, and they differ. -/
theorem urs_witness (hrc : 4 < resetChunkBits) :
    let P := fun σ : State DetExt => RstPre aagC (fun σ => aagC.canRead σ.curSc) (.invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [] false)) σ
    let R := fun n => ((Except.ok () : Except Unit Unit), ursF n) ∈ ((resetUntypedCap csSlot : PMonad DetExt Unit) (ursS n)).1
    PolicyWfNI aagC ∧ P (ursS nIdle) ∧ P (ursS nAct) ∧ ursS nIdle ≠ ursS nAct ∧ R nIdle ∧ R nAct ∧ ReadsEquiv aagC (ursF nIdle) (ursF nAct) ∧ AffectsEquiv aagC ExL.lo (ursF nIdle) (ursF nAct) ∧
    PasRefined aagC (ursF nIdle) ∧ PasRefined aagC (ursF nAct) ∧ (ursS nIdle).machineState.underlyingMemory 16 = 1 ∧ (ursF nIdle).machineState.underlyingMemory 16 = 0 ∧ ursF nIdle ≠ ursF nAct := by
  intro P R
  have own : aagC.objAbs 4 = aagC.subject := by simp [aagC, wAag]
  have rc : aagC.canRead 6 := canRead_of_owned (by simp [aagC, wAag])
  have cap : ∀ n, capsOfState (ursS n) csSlot = some (.untypedCap false 16 4 8) := fun n =>
    (getCap_memC (getCap_cn_memD (ursS_k4 n) ursCu_wf (by simp [ursCu]) : (Cap.untypedCap false 16 4 8, ursS n) ∈ ((getCap csSlot : SMonad DetExt Cap) (ursS n)).1)).1
  have hg : UtGeom (16 : Word) 4 := ⟨by decide, by decide, by decide⟩
  have pre : ∀ n, (n = nIdle ∨ n = nAct) → P (ursS n) := fun n h => ⟨⟨canRead_of_owned own, fun d hd => by simp at hd⟩, own,
    pasRefined_trunc.1 (wit_refinedD ((ursK_wit n h).of_eq rfl rfl rfl rfl)), rc, false, 16, 4, 8, cap n, hg⟩
  have post : ∀ n, (n = nIdle ∨ n = nAct) → PasRefined aagC (ursF n) := fun n h =>
    (resetUntypedCap_step (pre n h).2.2.1 own (cap n) hg (urs_hcb3 hrc) (urs_reset n hrc)).2
  have rr := resetUntypedCap_rr aagC ExL.lo ursS_pair.1 ursS_pair.2 (p := 4) (cref := [false]) (canRead_of_owned own) rc _ (urs_reset nIdle hrc) _ (urs_reset nAct hrc)
  have ne : ∀ f : Notification → State DetExt, (∀ n, (f n).kheap 0 = some (.notification n)) → f nIdle ≠ f nAct := fun f hf h =>
    pair_ne (KernelObject.notification.inj (Option.some.inj ((hf _).symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans (hf _)))))
  have k0 : ∀ n, (ursS n).kheap 0 = some (.notification n) := fun n => by show (ursK n).kheap 0 = _; simp [ursK, updK_kheap, jS_kheap, jK, fBase]
  refine ⟨gD_policyWfNI, pre _ (Or.inl rfl), pre _ (Or.inr rfl), ne _ k0, urs_reset _ hrc, urs_reset _ hrc, rr.2.1, rr.2.2, post _ (Or.inl rfl), post _ (Or.inr rfl), (by simp [ursS, ursD, memUpd]), ?_,
    ne _ (fun n => (Function.update_of_ne (show (0 : ObjRef) ≠ 4 by decide) (some (KernelObject.cnode 1 cuN)) (ursS n).kheap).trans (k0 n))⟩
  show storeB 24 0 (storeB 16 0 (storeB 24 0 (storeB 16 0 (ursS nIdle).machineState.underlyingMemory))) 16 = 0
  simp [storeB, intUpto, List.range_succ] <;> decide

/-- **The `invokeUntyped` witness with `reset = true`**: the reset, then the retype body (`retypeBody_rr`), in both runs: related, `PasRefined`, different outcomes. -/
theorem urs_invoke_witness (hrc : 4 < resetChunkBits) :
    ∃ x y : Except Unit Unit × State DetExt, x ∈ ((invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [] false) : PMonad DetExt Unit) (ursS nIdle)).1 ∧
      y ∈ ((invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [] false) : PMonad DetExt Unit) (ursS nAct)).1 ∧
      x.1 = y.1 ∧ ReadsEquiv aagC x.2 y.2 ∧ AffectsEquiv aagC ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 ∧ PasRefined aagC x.2 ∧ PasRefined aagC y.2 := by
  obtain ⟨-, p0, -, -, -, -, rI, rA, q0, q1, -⟩ := urs_witness hrc
  obtain ⟨c, hs⟩ := rbS_mem (σ := ursF nIdle) (by simp [ursF])
  obtain ⟨c', ht⟩ := rbS_mem (σ := ursF nAct) (by simp [ursF])
  have inv : ∀ n s', ((), s') ∈ (rbS (ursF n)).1 → ((Except.ok () : Except Unit Unit), s') ∈ ((invokeUntyped (.retype csSlot true 16 16 .endpointObject 0 [] false) : PMonad DetExt Unit) (ursS n)).1 := fun n s' hb => by
    unfold invokeUntyped
    refine mem_bindE_okD (s' := ursF n) (a := ()) ?_ (mem_liftED hb)
    unfold NonDetE.whenE
    rw [if_pos rfl]
    exact urs_reset n hrc
  have rr := retypeBody_rr aagC ExL.lo rI rA p0.1.1 p0.1.2 (CdtLab.ofPas q0 gD_policyWfNI) (CdtLab.ofPas q1 gD_policyWfNI) (fun a h => by cases h) hs ht
  let G := fun (n : Notification) (c : Nat) => ({ ursF n with kheap := Function.update (ursF n).kheap 4 (some (.cnode 1 (cuF c))) } : State DetExt)
  have k0 : ∀ n c, (G n c).kheap 0 = some (.notification n) := fun n c => by
    show Function.update (Function.update (ursK n).kheap 4 (some (.cnode 1 cuN))) 4 (some (.cnode 1 (cuF c))) 0 = _
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    simp [ursK, updK_kheap, jS_kheap, jK, fBase]
  have ref : ∀ n, (n = nIdle ∨ n = nAct) → ∀ c, PasRefined aagC (G n c) := fun n h c => by
    refine pasRefined_trunc.1 (wit_refinedD (((pK_wit n h).upd 4 (cnode_wo (cuF_h c))).of_eq ?_ rfl rfl rfl))
    show Function.update (Function.update (ursK n).kheap 4 (some (.cnode 1 cuN))) 4 (some (.cnode 1 (cuF c))) = (updK (pK n) 4 (.cnode 1 (cuF c))).kheap
    simp [ursK, pK, updK, Function.update_idem]
  have ne : G nIdle c ≠ G nAct c' := fun h => pair_ne (KernelObject.notification.inj (Option.some.inj ((k0 _ c).symm.trans ((congrArg (fun σ : State DetExt => σ.kheap 0) h).trans (k0 _ c')))))
  exact ⟨(.ok (), G nIdle c), (.ok (), G nAct c'), inv _ _ hs, inv _ _ ht, rfl, rr.1, rr.2, ne, ref _ (Or.inl rfl) _, ref _ (Or.inr rfl) _⟩

end

end Fl4ProofsA64.P4
