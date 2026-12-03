/-
P3 (AArch64, merge line, D8 step 5 `of_capFrame`, part (i)): **`JStage3A` across an in-place single-slot cap write**
(frame map / unmap, page-table map / unmap, ASID assign, frame-cap update).

`JStage3A.of_capFrame` composes `JAtZAX.of_setcapA` (`P3/SetCapJA`: the cap word write at one slot, with the spec's
`setCap`) with `JStage3A.of_slotWA` (`P3/Stage3CapSlotA`) and the generic keep lemmas of `P3/Stage3MapAlikeA`
(`MapAlikeA`: the new cap is the old one up to its mapping data). From the call-site facts of `of_setcapA` and the
cap-kind fact `MapAlikeA c (capA s x)` it proves, for the post state, the record's `sinv`, `objAlloc`, `idleAnchor`,
`deadExt`, `specFree`, `utBlk`, `specZero`, `origLive`, `frBase`, `devFr`, `finCov`, `zombieNoVcpu`, `zombieTcb`,
`zombieBnd`, `devUtOff` and `jx` (the joint relation). What the arm still supplies, as the one bundle
`CapFrameArmA` at the post state (each field is the arm's own fact; P1's `ArmQIAt` / `CapSrc` producers give `j7`
and `sysl`, the page-table words give `unmPt` / `bufOff`):

* `sysl`: A64 P1's `SysL`; `j5`, `j7`: the modular slots (MDB / VSpace invariants read the mapped flags);
* `unmPt`, `bufOff`: the fields that read the mapped flag (`SchedPageA` grows when a table is unmapped);
* `bufCover`, `bufNative`: the TCB buffer slot may be the written slot;
* `nullOrig`: the spec cap written is not null (`specCapAtA` elsewhere is kept).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3MapAlikeA
import Fl4ProofsA64.P3.SetCapJA
import Fl4ProofsA64.P3.CnodeDelStepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The caps after a one-slot `set_cap`**: the written slot holds the new cap, every other `OS` slot is kept. -/
theorem capA_setCapA {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS) {x : U64} (hos : x ∈ OS) {c : capability.Cap}
    (hEnc : CapRt.EncWf c) {s s2 : S} (h : obj.Slot.set_cap st x s c = ok s2) :
    capA st s2 x = c ∧ ∀ y ∈ OS, y ≠ x → capA st s2 y = capA st s y := by
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have e := set_cap_eq (st := st) (s := s) (x := x) hen
  rw [e] at h
  have hs2 : L.wr (L.wr s x w0) (wa x 8#u64) w1 = s2 := (okinj h)
  have a0x := hO.al0 hos
  have a8x := hO.al hos (k := 8#u64) (by simp) (by simp)
  obtain ⟨v8, -, -⟩ := vals hO hos
  refine ⟨?_, fun y hy hne => ?_⟩
  · have hcx : capAtA (L.mem s2) x = c := by
      have hd' := hd
      unfold capAtA
      rw [← hs2, L.mem_wr_ne a8x a0x (by omega), L.mem_wr_same a0x, L.mem_wr_same a8x]
      rw [CapRt.decode_eq] at hd'
      exact okinj hd'
    rw [← capAtA_eq]; exact hcx
  · rw [← hs2]; exact capA_wr2_other hO hos hy hne

/-- `FinCovA` across a slot-only spec step that keeps the well-formed CNodes. -/
theorem FinCovA.ofWfA {th : TypedHeapA} {σ σ' : Fl4SpecA64.State Unit} (h : FinCovA th σ) (HS : SpecSlotA σ σ')
    (W : WfKeepA σ σ') : FinCovA th σ' :=
  ⟨fun q r cs hk hw => by
      obtain ⟨cs0, hk0, hw0⟩ := (W q r).1 ⟨cs, hk, hw⟩
      exact h.cnode q r cs0 hk0 hw0,
    fun q x hk => by
      rcases HS.kh q with e | ⟨r, cs, cs', e1, e2⟩ | ⟨y, y', e1, e2, -⟩
      · rw [e] at hk; exact h.tcb q x hk
      · rw [hk] at e2; cases e2
      · exact h.tcb q y e1⟩

variable (st) in
/-- **What an in-place arm supplies at the post state** (module docstring). -/
structure CapFrameArmA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Ac Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (Bf : Set (U64 × Fl4SpecA64.Word)) (T : Set U64) (J5 J7 : JSlotA S) (s2 : S)
    (σ2 : Fl4SpecA64.State Unit) (m : Fl4SpecA64.McState) : Prop where
  sysl : SysL st H Z.Cs OS ia ie s2
  unmPt : UnmPtSpecA st Z m OS s2 σ2
  bufOff : BufOffA st Z OS s2 Bf
  bufCover : BufCover st T Bf s2 σ2
  bufNative : BufNativeA T (L.mem s2)
  nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false
  j5 : J5 Z H OS s2 σ2 m
  j7 : J7 Z H OS s2 σ2 m

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across an in-place single-slot cap write** (module docstring). -/
theorem JStage3A.of_capFrame {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c : capability.Cap} {sc : Fl4SpecA64.Cap}
    (hEnc : CapRt.EncWf c) (hca : CapRelA c sc) (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null) (hcn : c ≠ .Null)
    (hc0 : capA st s (cslotAddrA cte) ≠ .Null) (hM : MapAlikeA c (capA st s (cslotAddrA cte)))
    (hok : CapObjOkA Z c) (hirq : CapOkA σ.interruptIrqNode cte sc)
    (arm : ∀ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 → ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1 →
      JAtZAX (L := L) AR Z s2 a σ2 m → capA st s2 (cslotAddrA cte) = c →
      CapFrameArmA st AR Z H OS U Ac Pp Tb Lv ia ie Bf Z.T J5 (J7A st Rj) s2 σ2 m) :
    ∃ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 ∧ ((), σ2) ∈ (setCap (Z := Unit) sc cte σ).1 ∧
      SpecSlotA σ σ2 ∧ WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s2 a σ2 m := by
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  obtain ⟨s2, σ2, hs2, hσ2, HS, w, jx, T2⟩ :=
    J.j.of_setcapA hO hsub hoff hal cte hab hEnc hca hT hnul hcn hc0 hM.ua hok
  have hx : cslotAddrA cte ∈ OS := hsub _ (hab.isSlot J.j.1.place)
  obtain ⟨hcx, hco⟩ := capA_setCapA hO hx hEnc hs2
  have hMs : ∀ u ∈ OS, MapAlikeA (capA st s2 u) (capA st s u) := fun u hu => by
    by_cases e : u = cslotAddrA cte
    · subst e; rw [hcx]; exact hM
    · rw [hco u hu e]; exact .refl _
  obtain ⟨hcdt, horig, hms⟩ := setCap_keepsA hσ2
  have ar := arm s2 σ2 hs2 hσ2 jx hcx
  have hH := J.sys.ent.heap
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) :=
    ⟨w.1, w.2.1, fun b hb hn => w.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨blk, -, -, -, -, fld, nod, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have twH : ∀ t ∈ H.tcbs, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    fld t ht 3664#u64 (by simp) (by simp) (by simp)
  have tw : ∀ t ∈ Z.T, L.mem s2 (wa t 3664#u64) = L.mem s (wa t 3664#u64) := fun t ht =>
    twH t (by rw [J.tcbs]; exact ht)
  have sinv : SInvXA σ2 m n :=
    J.sinv.of_fr (setCap_ndr sc cte σ ((), σ2) hσ2) (setCap_irq hirq σ rfl J.sinv.irqN ((), σ2) hσ2).2
  have um : σ2.machineState.underlyingMemory = σ.machineState.underlyingMemory := by rw [hms]
  have W := setCap_wfA sc cte σ ((), σ2) hσ2
  refine ⟨s2, σ2, hs2, hσ2, HS, w, ?_⟩
  exact JStage3A.of_slotWA (G' := Z.G) J w HS hms hoff ar.sysl jx sinv
    (ObjAllocA.mapA hMs (fun _ _ h => h) J.objAlloc) (IdleAnchorOffA.mapA hMs J.idleAnchor)
    ar.bufCover ar.bufNative
    (DeadExtA.mapA (Z := Z) (Z' := { Z with G := Z.G }) hMs HS rfl rfl rfl tw J.deadExt)
    (SpecFreeA.mapA hMs HS hcdt horig J.specFree) (UtBlk39A.mapA hMs J.utBlk) ar.unmPt
    (SpecZeroFreeA.mapA hMs um J.specZero) (fun sl h => J.origLive sl (by rw [← horig]; exact h)) ar.nullOrig
    (FrBaseApartA.mapA hMs J.frBase)
    (DevFrDisjA.mapA hMs (fun p dev pg h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)) J.devFr)
    (FinCovA.ofWfA J.finCov HS W) (ZombieTcbNoVcpuA.mapA hMs J.zombieTcb twH J.zombieNoVcpu)
    (ZombieTcbTA.mapA hMs J.zombieTcb) ar.bufOff (UtZombieA.mapA hMs J.zombieBnd)
    (DevUtOffA.mapA (Z := Z) (Z' := { Z with G := Z.G }) hMs w.1 (fun _ _ h => h)
      rfl J.devUtOff)
    ar.j5 ar.j7

end

end

end Fl4ProofsA64.P3
