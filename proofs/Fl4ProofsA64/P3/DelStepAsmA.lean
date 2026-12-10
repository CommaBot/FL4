/-
P3 (AArch64, delete hooks E4): **the deletion loop's three slot-step hooks for the loop record `DelXA6`**.

* **`swapHyp_delA`**: `SwapHypA` at `DelJWQA s0 (DelXA6 … (J5A) (J7LA (J7R2A ipa)))`.
* **`zombieHyp_delA`**: `ZombieHypA` at the same invariant, with `Rz := DelRzA`.
* **`emptyHyp_delA`**: `EmptyHypA`, from `Wx` (`J7LA J7R2tA`) and `Rd := DelRdXA … (RvVcA OS Rv)`
  (**`emptyDead_delA`**: the dead-object clauses after the emptying, typed namers; `RvVcA` is the VCPU clause S4's
  `Rv` carries).

Each is `JStage3TA.of_slotW` with the step lemmas of the `Del*KeepA` / `DelJ?StepA` / `DelStepSpecA` files.

The VSpace words are off the slot words by the narrowed `ent.vs` / `vsOk` (D1b), inside `of_slotW`: no temporary
hypothesis. The step's untyped and zombie caps keep `devUtOff` / `zombieBnd`. No named premise. New module.
-/
import Fl4ProofsA64.P3.DelSidleStepA
import Fl4ProofsA64.P3.DelBufKeepA
import Fl4ProofsA64.P3.DelCtOffA
import Fl4ProofsA64.P3.DelStepSpecA
import Fl4ProofsA64.P3.DelJ5StepA
import Fl4ProofsA64.P3.DelRecA
import Fl4ProofsA64.P3.DelRec6A
import Fl4ProofsA64.P3.IpcXferLoopA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec steps keep the machine state -/

theorem capSwapForDelete_msA (s1 s2 : CslotPtr) : NdMsA (capSwapForDelete (Z := Unit) s1 s2) := by
  have hG : ∀ sl, NdMsA (getCap (Z := Unit) sl) := getCap_msA
  unfold capSwapForDelete NonDet.when capSwap setCdt setOriginal doExtendedOp
  repeat' first
    | exact NdMsA.pure _ | exact hG _ | exact setCap_msA _ _ | exact NdMsA.gets _ | exact NdMsA.get
    | exact NdMsA.assert _ | exact NdMsA.selectF _ | exact NdMsA.modify (fun _ => rfl)
    | exact NdMsA.getPut (fun _ => rfl)
    | refine NdMsA.bind ?_ (fun _ => ?_)
    | split

theorem emptySlot_msA (sl : CslotPtr) : NdMsA (emptySlot (Z := Unit) sl .nullCap) := by
  have hG : ∀ sl, NdMsA (getCap (Z := Unit) sl) := getCap_msA
  unfold emptySlot postCapDeletion setCdt setOriginal doExtendedOp
  repeat' first
    | exact NdMsA.pure _ | exact hG _ | exact setCap_msA _ _ | exact NdMsA.gets _ | exact NdMsA.get
    | exact NdMsA.assert _ | exact NdMsA.selectF _ | exact NdMsA.modify (fun _ => rfl)
    | exact NdMsA.getPut (fun _ => rfl)
    | refine NdMsA.bind ?_ (fun _ => ?_)
    | split

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {ipa : U64} {s0 : S}

/-- The record's footprint facts at a ghost, queues and hardware root. -/
theorem delFoot_loopA {T Ω Sg : Set U64} (F : DelFootA st Z T Ω Sg OS s0) (G : MdbGhostA)
    (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) :
    DelFootA st { Z with G := G, Q := Q, R := R, hw := hw } T Ω Sg OS s0 :=
  ⟨F.os, fun b h => F.off b (footNA_loopA h), fun b h => F.al b (footNA_loopA h)⟩

/-- The `HighVSpace` roots of the `OS` caps are in `Z.Y`. -/
theorem hiY_ofA {a : A} {s : S} {σ : State Unit} {m : McState} {G : List (List U64)} {Z' : XSetsA}
    (D : FinStA st Z'.th OS G s σ) (J : JAtZAX (L := L) AR Z' s a σ m) :
    ∀ y ∈ OS, ∀ q mp ad, capA st s y = .HighVSpace q mp ad → q ∈ Z'.Y := by
  intro y hy q mp ad e
  by_cases h : IsSlotA Z'.th y
  · exact (J.capObj h).2.2.1 q mp ad e
  · rw [D.nul y hy h] at e; cases e

/-- A TCB's buffer slot is an `OS` slot. -/
theorem sbWord_osA {T : Set U64} (ts : TcbSlotsOS T OS) {t : U64} (ht : t ∈ T) : sbWordA t ∈ OS := by
  have e : sbWordA t = slotIdx t 2#u64 := by
    first
      | rfl
      | (unfold sbWordA slotIdx layout.tcb.SLOT_BUFFER layout.cte.SIZE; rfl)
  rw [e]
  exact ts t ht _ (by decide)

/-- The TCB fields the buffer and dead-object clauses read. -/
theorem ibW_keptA {s r : S} {a : A} {σ : State Unit} {m : McState} {Z' : XSetsA} {Ac : Set U64}
    (J : JEntTA st AR Z' H OS U Ac Pp Tb Lv ia ie s a σ m)
    (w : WritesIn st s r (W7.CapW H.tcbs {b | InOS OS b} ∅)) :
    (∀ t ∈ Z'.T, L.mem r (ibWordA t) = L.mem s (ibWordA t)) ∧
      (∀ t ∈ Z'.T, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
      (∀ t ∈ H.tcbs, L.mem r (wa t 3664#u64) = L.mem s (wa t 3664#u64)) := by
  have k := tcbFld_keptA J w
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => k t ht _ (by simp) (by simp) (by simp)⟩
  · exact k t (by rw [J.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  · exact k t (by rw [J.tcbs]; exact ht) _ (by simp) (by simp) (by simp)

variable (st) in
/-- **What a slot-word step of the loop must keep of a further clause `Φ`** of the loop record (`DelXPA`). -/
def SlotKeepPA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop) : Prop :=
  ∀ {G : MdbGhostA} {Q : U64 → U64 → List U64} {R : U64 → List U64} {hw : HwRootA} {Ac : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {m : McState} {R7 : Set U64 → JSlotA S} {s s' : S}
    {a : A} {σ σ' : State Unit},
    JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) (J7LA st R7) s a σ m → Φ Bf s σ → WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
    SpecSlotA σ σ' →
    (∀ y ∈ OS, capA st s' y = .Null ∨ (∃ p t c, capA st s' y = .Zombie p t c) ∨
      ∃ z ∈ OS, capA st s' y = capA st s z) →
    DelInvA st Z.th s' → σ'.machineState = σ.machineState → Φ Bf s' σ'

/-- `Std6A` is kept by the loop's slot-word steps. -/
theorem slotKeep_std6A : SlotKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n (Std6GA st Ag Z H OS) :=
  fun J h w HS caps zwf ms =>
    have h' := Std6GA.slotStepA J (h.ghostA _ _ _ _) w HS caps zwf (by rw [ms])
    ⟨h'.utWin, h'.devWin, h'.vcBack, h'.runBack, h'.vcSnap, h'.vcOS, h'.userFr, h'.frTh, h'.bfSpec, h'.vcSym1, h'.vcSym2, h'.heapWin,
      h'.coresAll, h'.zwf, h'.frOff, h'.frAg⟩

set_option maxHeartbeats 1000000 in
/-- `Std6A` is kept when tracked buffers are dropped. -/
theorem std6A_monoA : ∀ (Bf Bf' : Set (U64 × Fl4SpecA64.Word)) (s : S) (σ : State Unit), Bf' ⊆ Bf →
    Std6GA st Ag Z H OS Bf s σ → Std6GA st Ag Z H OS Bf' s σ :=
  fun _ _ _ _ sub h => { h with bfSpec := fun bp hbp => h.bfSpec bp (sub hbp) }

/-- **A zombie swapped into its first slot keeps the loop invariant** (with `Φ`). -/
theorem swapHyp_delPA {Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop}
    (hΦ : SlotKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n Φ) (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    SwapHypA st H.tcbs Z.th OS
      (DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)))) := by
  intro s s' a σ σ' G sl p zt k hW h1 D D' w HS hm hA hz hne hcap M
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, -, hZT, hBH, hCT, hFx⟩ := hW
  have hx : cslotAddrA sl ∈ OS := D.mem_slot hA
  have hzok := D.zw _ (hA.isSlot D.place) p zt k hz
  have hAp : AbsSlotA Z.th (homeSlA p zt) := hzok.absSlot
  have hpa : cslotAddrA (homeSlA p zt) = p := hzok.addr
  have hp : p ∈ OS := by rw [← hpa]; exact D.mem_slot hAp
  have kb : L.ksb s = L.ksb s0 := hcore.1
  have hpS : IsSlotA Z.th p := by have := hAp.isSlot D.place; rwa [hpa] at this
  have jx : JAtZAX (L := L) AR { Z with G := swGA G p (cslotAddrA sl), Q := Q, R := R, hw := hw } s' a σ' m := by
    refine (delFoot_loopA F G Q R hw).slotWrites hcore J.j w HS D'.rel D'.cdt (fun y hy => ?_)
      ⟨(fun y hy ptr asid va mp h => by
      change capA st s' y = _ at h
      rw [hcap y (D.sub y hy)] at h
      split_ifs at h
      · exact Or.inl ⟨p, by rw [← hpa]; exact hAp.isSlot D.place, h⟩
      · exact Or.inl ⟨_, hA.isSlot D.place, h⟩
      · exact Or.inl ⟨y, hy, h⟩),
        (TabClosedA.of_exch (a := cslotAddrA sl) (b := p) (hA.isSlot D.place) hpS
          (by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ (hA.isSlot D.place)), if_pos rfl])
          (by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hpS), if_neg hne, if_pos rfl])
          (fun y hy h1 h2 => by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hy), if_neg h1, if_neg h2])).root,
        (TabClosedA.of_exch (a := cslotAddrA sl) (b := p) (hA.isSlot D.place) hpS
          (by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ (hA.isSlot D.place)), if_pos rfl])
          (by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hpS), if_neg hne, if_pos rfl])
          (fun y hy h1 h2 => by rw [capAtA_eq, capAtA_eq, hcap _ (D.sub _ hy), if_neg h1, if_neg h2])).pts.toE⟩
    show CapObjOkA _ (capA st s' y)
    rw [hcap y (D.sub y hy)]
    split_ifs
    · have h := hAp.isSlot D.place
      rw [hpa] at h
      exact J.j.capObj h
    · exact J.j.capObj (hA.isSlot D.place)
    · exact J.j.capObj hy
  have hms : σ'.machineState = σ.machineState := capSwapForDelete_msA _ _ σ _ hm
  have fr := CapFromA.of_swap (st := st) (s := s) (s' := s') hx hp hcap
  have tc := CapToA.of_swap (st := st) (s := s) (s' := s') hx hp hcap
  obtain ⟨ibk, tw, twH⟩ := ibW_keptA J.toJEntTA w
  have hT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (J.j.1.thT t).2 ht
  have hxB : cslotAddrA sl ∉ BufS H.tcbs := not_bufS_of_capA hBH hx (by rw [hz]; exact not_bufCap_zombieA)
  have hpB : p ∉ BufS H.tcbs := by
    rcases hzok with ⟨-, hq, -⟩ | ⟨-, hq, -⟩
    · exact base_not_bufSA D.place (fun t ht => hT t (by rw [← J.tcbs]; exact ht)) hq
    · exact base_not_bufSA D.place (fun t ht => hT t (by rw [← J.tcbs]; exact ht)) hq
  obtain ⟨Pt, Ub, vr, -, arm, -, -, -, -, link, -, -⟩ := id J.j7
  have ts : TcbSlotsOS H.tcbs OS := arm.case.ts
  have bufkE : ∀ t ∈ Z.T, capA st s' (sbWordA t) = capA st s (sbWordA t) := by
    intro t ht
    have ht' : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hb : sbWordA t ∈ BufS H.tcbs := ⟨t, ht', rfl⟩
    rw [hcap _ (sbWord_osA ts ht'), if_neg (fun e => hxB (by rw [← e]; exact hb)),
      if_neg (fun e => hpB (by rw [← e]; exact hb))]
  have bufk : ∀ t ∈ Z.T, capA st s' (sbWordA t) = capA st s (sbWordA t) ∨ capA st s' (sbWordA t) = .Null :=
    fun t ht => Or.inl (bufkE t ht)
  have mem : VsKeep st (L.ksb s) Pt s s' := vsKeep_capwA J.ent.heap ts vr w
  have hQ : ∀ x, x = homeSlA p zt ∨ x = sl → AbsSlotA Z.th x := by
    rintro x (rfl | rfl)
    · exact hAp
    · exact hA
  have P := capSwapForDelete_provA hm
  have live : ∀ x, σ'.isOriginalCap x = true → AbsSlotA Z.th x := origLive_stepA P hQ J.origLive
  have hne' : homeSlA p zt ≠ sl := fun e => hne (by rw [← hpa, e])
  have hcapS : ∀ y ∈ OS, capA st s' y = if y = cslotAddrA (homeSlA p zt) then capA st s (cslotAddrA sl)
      else if y = cslotAddrA sl then capA st s (cslotAddrA (homeSlA p zt)) else capA st s y := by
    intro y hy
    rw [hcap y hy, hpa]
    by_cases e1 : y = cslotAddrA sl
    · rw [if_pos e1, if_neg (fun e => hne (e.symm.trans e1)), if_pos e1]
    · rw [if_neg e1]
      by_cases e2 : y = p
      · rw [if_pos e2, if_pos e2]
      · rw [if_neg e2, if_neg e2, if_neg e1]
  have hcapP : ∀ y ∈ OS, capA st s' y = if y = p then capA st s (cslotAddrA sl)
      else if y = cslotAddrA sl then capA st s p else capA st s y := by
    intro y hy
    have := hcapS y hy
    rwa [hpa] at this
  have j5' := J5A.delSwapA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) (m' := m) J.j5 D D' hp hx hcapP M w.1
    (irqSt_keptA J.ent.heap ts arm.kb D.place J.ent.ksw w)
  have J' := JStage3TA.of_slotW J (Set.Subset.refl _) w HS hms
    (fun b h => F.off b (footNA_coreA (G := Z.G) hcore (footNA_loopA h)))
    (G' := swGA G p (cslotAddrA sl)) jx
    (J.sinv.capSwapForDelete (by
        have h := offNode_homeA (σ := σ) J.j.1.irq (by have := hCT _ hx; rwa [hz] at this) h1
        exact h)
      (offNode_slotA D.place D.rel J.j.1.irq J.sinv.irqN hA hz) hm)
    (J.sidle.swapForDeleteA HS (s1 := homeSlA p zt) (s2 := sl)
      (fun c _ => replicate_ne_idx1A (specPtr p) (m.idleThreadOf c) _)
      (J.sidle.neIdleSlotCapA (st := st) J.j.1.st hA (by rw [hz]; exact fun e => by cases e)) hm)
    (J.objAlloc.fromA fr (fun _ _ h => h))
    (J.idleAnchor.fromA fr)
    (BufCover.stepA J.bufCover D.rel D'.rel hT HS ibk bufk)
    (BufNativeA.stepA J.bufNative bufk)
    (J.deadExt.stepA HS tw (vcRunW_keptA J.toJEntTA w) (DeadBackA.of_capTo tc))
    (specFree_stepA J.specFree P D.rel hQ fr HS)
    (J.utBlk.fromA fr)
    (J.unmPt.stepA fr w.1 w.2.1 mem link HS)
    (J.specZero.fromA fr (by rw [hms]))
    live
    (nullOrig_swapA hAp hA hne' hm D.rel D'.rel D.place D.sub hcapS live J.nullOrig)
    D'.fr
    (J.devFr.fromA fr (fun _ _ _ h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)))
    D'.cov
    (zombieNoVcpu_keepA J.zombieNoVcpu J.zombieTcb twH (fun u hu q j e => by
      rw [hcap u hu] at e
      split_ifs at e
      · exact ⟨p, hp, e⟩
      · exact ⟨_, hx, e⟩
      · exact ⟨u, hu, e⟩))
    (fun u hu q j e => by
      rw [hcap u hu] at e
      split_ifs at e
      · exact J.zombieTcb p hp q j e
      · exact J.zombieTcb _ hx q j e
      · exact J.zombieTcb u hu q j e)
    (BufOffA.fromA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) fr w.1 rfl rfl rfl rfl rfl rfl J.bufOff
      (fun bp h => (J.bufOff.pin bp h).keepC rfl rfl fun t ht _ => bufkE t ht))
    (J.zombieBnd.ofSrcA (fun u hu q j z e => by
      rw [hcap u hu] at e
      split_ifs at e
      · exact ⟨p, hp, e⟩
      · exact ⟨_, hx, e⟩
      · exact ⟨u, hu, e⟩))
    (J.devUtOff.fromA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) fr w.1 (fun _ _ h => h) rfl)
    (fun u hu => by
      rw [hcap u hu]
      split_ifs
      · exact J.capTy p hp
      · exact J.capTy _ hx
      · exact J.capTy u hu)
    (fun u hu q b e => by
      rw [hcap u hu] at e
      split_ifs at e
      · exact J.ciSc p hp q b e
      · exact J.ciSc _ hx q b e
      · exact J.ciSc u hu q b e)
    j5'
    (J.j7.swapA J.ent.heap w hx hp hcap (hiY_ofA D.toFinStA J.j))
  have X' : Φ Bf s' σ' := hΦ J X w HS (fun y hy => Or.inr (Or.inr (by
      rw [hcap y hy]
      split_ifs
      exacts [⟨p, hp, rfl⟩, ⟨_, hx, rfl⟩, ⟨y, hy, rfl⟩]))) D'.zw hms
  exact ⟨hcore.writes w, ⟨Q, R, hw, Ac, Bf, stack, J', X'⟩, j5'.1.1.parentAdj,
    zombieNoVcpu_keepA hZT J.zombieTcb twH (fun u hu q j e => by
      rw [hcap u hu] at e
      split_ifs at e
      · exact ⟨p, hp, e⟩
      · exact ⟨_, hx, e⟩
      · exact ⟨u, hu, e⟩),
    bufHold_swapA hBH hxB hpB hcap, ctOff_swapA hCT w.1 hx hp hcap, by
      have sx := hA.isSlot D.place
      have sp : IsSlotA Z.th p := hpa ▸ hAp.isSlot D.place
      have nx : ∀ t ∈ Z.T, cslotAddrA sl ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧
          cslotAddrA sl ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER :=
        hFx.ne_hA st (by
          rw [hz]
          intro hv
          rcases hv.shape with e | ⟨_, _, _, _, _, _, e⟩ <;> cases e)
      have np : ∀ t ∈ Z.T, p ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧ p ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER :=
        fun t ht => by
        rcases hzok with ⟨-, hq, -⟩ | ⟨-, hq, -⟩
        · exact base_ne_hA D.place (hT t ht) hq
        · exact base_ne_hA D.place (hT t ht) hq
      refine hFx.stepA st fun y hy => ?_
      have e := hcap y (D.sub y hy)
      by_cases e1 : y = cslotAddrA sl
      · rw [if_pos e1] at e
        exact Or.inr (Or.inr ⟨e1 ▸ nx, Or.inl ⟨p, sp, e⟩⟩)
      · rw [if_neg e1] at e
        by_cases e2 : y = p
        · rw [if_pos e2] at e
          exact Or.inr (Or.inr ⟨e2 ▸ np, Or.inl ⟨_, sx, e⟩⟩)
        · rw [if_neg e2] at e
          exact Or.inl e⟩

set_option maxHeartbeats 1000000 in
/-- **A zombie swapped into its first slot keeps the loop invariant.** -/
theorem swapHyp_delA (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    SwapHypA st H.tcbs Z.th OS
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa)))) :=
  swapHyp_delPA slotKeep_std6A F

/-- **A zombie written over the slot keeps the loop invariant** (with `Φ`). -/
theorem zombieHyp_delPA {Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop}
    (hΦ : SlotKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n Φ) (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    ZombieHypA st H.tcbs Z.th OS
      (DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelRzA st) := by
  intro s s' a σ σ' G sl p zt k hW hRz hzz hnz D D' w HS hset hA hn hc hcap M
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, -, hZT, hBH, hCT, hFx⟩ := hW
  have hx : cslotAddrA sl ∈ OS := D.mem_slot hA
  have hxs := hA.isSlot D.place
  have kb : L.ksb s = L.ksb s0 := hcore.1
  have jx : JAtZAX (L := L) AR { Z with G := G, Q := Q, R := R, hw := hw } s' a σ' m := by
    refine (delFoot_loopA F G Q R hw).slotWrites hcore J.j w HS D'.rel D'.cdt (fun y hy => ?_)
      (PtClosedA.of_cap fun y hy => by
      by_cases e : y = cslotAddrA sl
      · refine Or.inr ?_
        rw [e]
        change NoVsCapA (capA st s' (cslotAddrA sl))
        rw [hc]
        first | exact NoVsCapA.null | exact NoVsCapA.zombie _ _ _
      · exact Or.inl (hcap y (D.sub y hy) e))
    show CapObjOkA _ (capA st s' y)
    by_cases e : y = cslotAddrA sl
    · rw [e, hc]
      exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), trivial⟩
    · rw [hcap y (D.sub y hy) e]; exact J.j.capObj hy
  have hr : ((), σ') ∈ (setCap (Z := Unit) (absCapA (.Zombie p zt k)) sl σ).1 := by rw [hset]; rfl
  have hms : σ'.machineState = σ.machineState := setCap_msA _ _ σ _ hr
  have fr := CapFromA.of_zombie (st := st) (OS := OS) (s := s) (s' := s') hc hcap
  obtain ⟨ibk, tw, twH⟩ := ibW_keptA J.toJEntTA w
  have hT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (J.j.1.thT t).2 ht
  have cont : ContCapA (capA st s (cslotAddrA sl)) := by
    by_cases h : IsZombieA (capA st s (cslotAddrA sl))
    · exact Or.inl h
    · exact Or.inr (hnz h)
  have hxB : cslotAddrA sl ∉ BufS H.tcbs := not_bufS_of_capA hBH hx (by
    rcases cont with ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩
    · rw [e]; exact not_bufCap_zombieA
    · exact not_bufCap_tcbCnA (Or.inl ⟨_, e⟩)
    · exact not_bufCap_tcbCnA (Or.inr ⟨_, _, _, _, e⟩))
  obtain ⟨Pt, Ub, vr, -, arm, -, -, -, -, link, -, -⟩ := id J.j7
  have ts : TcbSlotsOS H.tcbs OS := arm.case.ts
  have bufkE : ∀ t ∈ Z.T, capA st s' (sbWordA t) = capA st s (sbWordA t) := by
    intro t ht
    have ht' : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hb : sbWordA t ∈ BufS H.tcbs := ⟨t, ht', rfl⟩
    exact hcap _ (sbWord_osA ts ht') (fun e => hxB (by rw [← e]; exact hb))
  have bufk : ∀ t ∈ Z.T, capA st s' (sbWordA t) = capA st s (sbWordA t) ∨ capA st s' (sbWordA t) = .Null :=
    fun t ht => Or.inl (bufkE t ht)
  have mem : VsKeep st (L.ksb s) Pt s s' := vsKeep_capwA J.ent.heap ts vr w
  have zok : ZOKA Z.th p zt k := D'.zw _ hxs p zt k hc
  have cv : CapValidA Z.th (capA st s (cslotAddrA sl)) := D.cv _ hx
  have same : ∀ p' zt' n', capA st s (cslotAddrA sl) = .Zombie p' zt' n' → p' = p ∧ zt' = zt ∧ k.val ≤ n'.val := by
    intro p' zt' n' e
    obtain ⟨a1, a2, a3⟩ := hzz p' zt' n' e
    exact ⟨a1, a2, by rcases a3 with h | ⟨h, -⟩ <;> omega⟩
  have ptr : ¬ IsZombieA (capA st s (cslotAddrA sl)) →
      ptrA (capA st s' (cslotAddrA sl)) = ptrA (capA st s (cslotAddrA sl)) := fun h => (M.cover h).ptr
  have cov : ∀ kd q, NamesDA kd q (capA st s (cslotAddrA sl)) → NamesDA kd q (capA st s' (cslotAddrA sl)) := by
    intro kd q hn
    rw [hc]
    cases kd
    · have e : capA st s (cslotAddrA sl) = .Vcpu q := hn
      rcases cont with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> (rw [e] at h; cases h)
    · obtain ⟨g, e⟩ := hn
      rcases cont with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> (rw [e] at h; cases h)
    · obtain ⟨b, e⟩ := hn
      rcases cont with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> (rw [e] at h; cases h)
    · rcases hn with e | ⟨n', e⟩
      · have nz : ¬ IsZombieA (capA st s (cslotAddrA sl)) := by
          rintro ⟨_, _, _, h⟩; rw [e] at h; cases h
        have ep : p = q := by
          have := ptr nz
          rwa [hc, ptrA_zombie, e, ptrA_thA] at this
        have hq : Z.th p = some .tcb := by
          have := cv
          rw [e] at this
          rw [ep]; exact this
        have ez : zt = capability.ZOMBIE_TCB := by
          rcases zok with ⟨h65, -, -⟩ | ⟨-, h, -⟩
          · apply UScalar.eq_of_val_eq
            rw [h65]; first | rfl | decide | (unfold capability.ZOMBIE_TCB; rfl)
          · rw [hq] at h; cases h
        exact Or.inr ⟨k, by rw [ep, ez]⟩
      · obtain ⟨rfl, rfl, -⟩ := same _ _ _ e
        exact Or.inr ⟨k, rfl⟩
  have eqp : ¬ IsZombieA (capA st s (cslotAddrA sl)) → p = ptrA (capA st s (cslotAddrA sl)) := by
    intro h
    have := ptr h
    rwa [hc, ptrA_zombie] at this
  have vc : zt = capability.ZOMBIE_TCB → L.mem s (wa p 3664#u64) = 0#u64 := by
    intro hzt
    by_cases h : IsZombieA (capA st s (cslotAddrA sl))
    · obtain ⟨p', zt', n', e⟩ := h
      obtain ⟨rfl, rfl, -⟩ := same p' zt' n' e
      exact hZT _ hx p' n' (by rw [e, hzt])
    · rcases hnz h with ⟨q, e⟩ | ⟨q, rb, gs, g, e⟩
      · have ep : p = q := by rw [eqp h, e, ptrA_thA]
        rw [ep]
        exact hRz q e q e
      · have ep : p = q := by rw [eqp h, e, ptrA_cnA]
        rw [e] at cv
        exact absurd hzt (cnode_not_tcbZombieA zok cv.1 ep)
  have ztb : ZombieTcbTA st H OS s' := by
    intro u hu q j e
    by_cases eu : u = cslotAddrA sl
    · rw [eu, hc] at e
      injection e with e1 e2 e3
      rw [e1, e2, e3] at zok
      rcases zok with ⟨-, hq, -⟩ | ⟨le, -, -⟩
      · rw [J.tcbs]; exact (J.j.1.thT q).1 hq
      · have h65 : (capability.ZOMBIE_TCB : U64).val = 65 := by
          first | rfl | decide | (unfold capability.ZOMBIE_TCB; rfl)
        omega
    · rw [hcap u hu eu] at e; exact J.zombieTcb u hu q j e
  have old5 : IsTcbCnA (capA st s (cslotAddrA sl)) ∨ ∃ n', capA st s (cslotAddrA sl) = .Zombie p zt n' := by
    by_cases h : IsZombieA (capA st s (cslotAddrA sl))
    · obtain ⟨p', zt', n', e⟩ := h
      obtain ⟨rfl, rfl, -⟩ := same p' zt' n' e
      exact Or.inr ⟨n', e⟩
    · exact Or.inl (hnz h)
  have old7 : (∃ t, capA st s (cslotAddrA sl) = .Thread t) ∨ (∃ c rb gs g, capA st s (cslotAddrA sl) = .CNode c rb gs g) ∨
      IsZombieA (capA st s (cslotAddrA sl)) := by
    rcases cont with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have P : CdtProvA σ σ' (fun _ => False) :=
    CdtProvA.of_eq (setCap_cdtA _ _ σ _ hr).1 (setCap_cdtA _ _ σ _ hr).2
  have hQ : ∀ x : CslotPtr, False → AbsSlotA Z.th x := fun _ h => h.elim
  have live : ∀ x, σ'.isOriginalCap x = true → AbsSlotA Z.th x := origLive_stepA P hQ J.origLive
  have j5' := J5A.zombieA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) (m' := m) J.j5 D D' hx hn hc hcap old5 M
    w.1 (irqSt_keptA J.ent.heap ts arm.kb D.place J.ent.ksw w)
  have zv : ZombieTcbNoVcpuA st OS s' := zombieNoVcpu_zombieA J.zombieNoVcpu ztb twH hx hc hcap vc
  have zbnd : UtZombieA st OS s' := by
    intro u hu q j z e
    by_cases eu : u = cslotAddrA sl
    · rw [eu, hc] at e
      injection e with e1 e2 e3
      subst e1 e2 e3
      have h65 : (capability.ZOMBIE_TCB : U64).val = 65 := by
        first | rfl | decide | (unfold capability.ZOMBIE_TCB; rfl)
      rcases zok with ⟨h65', -, h7⟩ | ⟨le, hq, hn⟩
      · refine ⟨fun _ => ?_, fun hne => absurd (UScalar.eq_of_val_eq (by rw [h65', h65])) hne⟩
        unfold tcbSlotsA at h7; omega
      · refine ⟨fun hT => ?_, fun hne => ?_⟩
        · rw [hT] at le; omega
        · refine ⟨?_, hn⟩
          by_cases hz' : IsZombieA (capA st s (cslotAddrA sl))
          · obtain ⟨p', zt', n', e⟩ := hz'
            obtain ⟨a1, a2, -⟩ := same p' zt' n' e
            have := (J.zombieBnd _ hx p' zt' n' e).2 (by rw [a2]; exact hne)
            rw [a2] at this; exact this.1
          · rcases hnz hz' with ⟨q0, e⟩ | ⟨q0, rb, gs, g, e⟩
            · have ep : p = q0 := by rw [eqp hz', e, ptrA_thA]
              have hqT : Z.th p = some .tcb := by
                have := cv; rw [e] at this; rw [ep]; exact this
              rw [hqT] at hq; cases hq
            · have ep : p = q0 := by rw [eqp hz', e, ptrA_cnA]
              have wf : CapWfA (.CNode q0 rb gs g) := e ▸ D.toFinStA.wf hx
              obtain ⟨hrb, -, -⟩ := wf
              rw [e] at cv
              have h1 : Z.th q0 = some (.cnode rb.val) := cv.1
              rw [← ep, hq] at h1
              have h2 : zt.val = rb.val := ObjKindA.cnode.inj (Option.some.inj h1)
              omega
    · rw [hcap u hu eu] at e; exact J.zombieBnd u hu q j z e
  have J' := JStage3TA.of_slotW J (Set.Subset.refl _) w HS hms
    (fun b h => F.off b (footNA_coreA (G := Z.G) hcore (footNA_loopA h)))
    (G' := G) jx
    (sinv_zombieA J.sinv D.place D.rel J.j.1.irq hA cont hr)
    (J.sidle.setCapZombieA HS ⟨fun _ _ e => (by simp [absCapA] at e), fun _ e => (by simp [absCapA] at e), fun _ _ _ e => (by simp [absCapA] at e)⟩
      (J.sidle.neIdleSlotCapA (st := st) J.j.1.st hA (by
        rcases cont with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> (rw [h]; exact fun e => by cases e))) hr)
    (J.objAlloc.fromA fr (fun _ _ h => h))
    (J.idleAnchor.fromA fr)
    (BufCover.stepA J.bufCover D.rel D'.rel hT HS ibk bufk)
    (BufNativeA.stepA J.bufNative bufk)
    (J.deadExt.stepA HS tw (vcRunW_keptA J.toJEntTA w) (DeadBackA.of_zombie cov hcap))
    (specFree_stepA J.specFree P D.rel hQ fr HS)
    (J.utBlk.fromA fr)
    (J.unmPt.stepA fr w.1 w.2.1 mem link HS)
    (J.specZero.fromA fr (by rw [hms]))
    live
    (nullOrig_zombieA hA hset D.rel D'.rel D.place D.sub (by rw [hc]; intro h; cases h) hcap live J.nullOrig)
    D'.fr
    (J.devFr.fromA fr (fun _ _ _ h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)))
    D'.cov
    zv
    ztb
    (BufOffA.fromA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) fr w.1 rfl rfl rfl rfl rfl rfl J.bufOff
      (fun bp h => (J.bufOff.pin bp h).keepC rfl rfl fun t ht _ => bufkE t ht))
    zbnd
    (J.devUtOff.fromA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) fr w.1 (fun _ _ h => h) rfl)
    (fun u hu => by
      by_cases eu : u = cslotAddrA sl
      · rw [eu, hc]
        exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
          fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [hcap u hu eu]; exact J.capTy u hu)
    (fun u hu q b e => by
      by_cases eu : u = cslotAddrA sl
      · rw [eu, hc] at e; cases e
      · rw [hcap u hu eu] at e; exact J.ciSc u hu q b e)
    j5'
    (J.j7.zombieA J.ent.heap w hx hc hcap old7 (hiY_ofA D.toFinStA J.j))
  have X' : Φ Bf s' σ' := hΦ J X w HS (fun y hy => by
    by_cases e : y = cslotAddrA sl
    · exact Or.inr (Or.inl ⟨p, zt, k, by rw [e]; exact hc⟩)
    · exact Or.inr (Or.inr ⟨y, hy, hcap y hy e⟩)) D'.zw hms
  exact ⟨hcore.writes w, ⟨Q, R, hw, Ac, Bf, stack, J', X'⟩, j5'.1.1.parentAdj, zv,
    bufHold_zombieA hBH hxB hcap,
    ctOff_zombieA hCT w.1 D.place hx hc zok cv same hnz ptr hcap, by
      have nx : ∀ t ∈ Z.T, cslotAddrA sl ≠ slotIdx t layout.tcb.SLOT_FAULT_HANDLER ∧
          cslotAddrA sl ≠ slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER :=
        hFx.ne_hA st (by
          intro hv
          rcases hv.shape with e | ⟨_, _, _, _, _, _, e⟩ <;>
            rcases cont with ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> (rw [e] at h; cases h))
      refine hFx.stepA st fun y hy => ?_
      by_cases e1 : y = cslotAddrA sl
      · refine Or.inr (Or.inr ⟨e1 ▸ nx, Or.inr fun ptr asid va h => ?_⟩)
        rw [e1, hc] at h
        cases h
      · exact Or.inl (hcap y (D.sub y hy) e1)⟩

/-- **A zombie written over the slot keeps the loop invariant.** -/
theorem zombieHyp_delA (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    ZombieHypA st H.tcbs Z.th OS
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelRzA st) :=
  zombieHyp_delPA slotKeep_std6A F

/-! ## The emptying -/

/-- **A capability that is not the last** leaves another `OS` slot with a range key cap of the same base and kind
(`isFinalCap_iffA`, `KindA`, `FrBaseApartA`). -/
theorem other_of_nonfinalA {th : TypedHeapA} {G : List (List U64)} {s : S} {σ : State Unit} {sl : CslotPtr}
    {c : capability.Cap} (F : FinStA st th OS G s σ) (hsl : AbsSlotA th sl) (hc : capA st s (cslotAddrA sl) = c)
    (hk : RngKeyA c) (hn : ¬ isFinalCap' (absCapA c) σ) :
    ∃ w ∈ OS, w ≠ cslotAddrA sl ∧ RngKeyA (capA st s w) ∧ ptrA (capA st s w) = ptrA c ∧
      kindA (capA st s w) = kindA c := by
  have hx : cslotAddrA sl ∈ OS := F.sub _ (hsl.isSlot F.place)
  have hwf : CapWfA c := hc ▸ F.wf hx
  have habs : isFinalCap' (absCapA c) σ ↔
      ∀ w ∈ OS, w ≠ cslotAddrA sl → ¬ (RngKeyA (capA st s w) ∧ ptrA (capA st s w) = ptrA c) := by
    refine isFinalCap_iffA F hsl hc (fun d => RngKeyA d ∧ ptrA d = ptrA c) (fun y hy => ?_) ⟨hk, rfl⟩
      (fun h => RngKeyA.not_null h.1)
    rw [genRefs_keyA hk hwf, overlap_objA (F.wf hy), specPtr_iff]
    refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ⟨Or.inl h, e⟩⟩
    rcases h with h | h
    · exact ⟨h, e⟩
    · exact absurd (hc.symm ▸ e.symm : ptrA (capA st s (cslotAddrA sl)) = ptrA (capA st s y))
        (F.fr.1 y hy _ hx h (hc.symm ▸ hk))
  rw [habs] at hn
  simp only [not_forall, not_not] at hn
  obtain ⟨w, hw, ne, kw, pw⟩ := hn
  refine ⟨w, hw, ne, kw, pw, ?_⟩
  have := F.kind.kind w hw _ hx kw (hc.symm ▸ hk) (by rw [hc]; exact pw)
  rwa [hc] at this

theorem rngKey_asidPoolA (p b : U64) : RngKeyA (.AsidPool p b) := by
  have h := physA_eq (.AsidPool p b)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_asidPoolA (p b : U64) : ptrA (.AsidPool p b) = p := by
  have h := ptrA_eq (.AsidPool p b)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

theorem of_kindA_asidPoolA {c : capability.Cap} (h : kindA c = 21) : ∃ p b, c = .AsidPool p b := by
  cases c <;> simp only [kindA] at h <;> first | exact ⟨_, _, rfl⟩ | omega

/-- **A01 P1's `PoolEm` at the emptied slot**, from `Rd`'s ASID-table clause (a final pool) or another holder. -/
theorem poolEm_ofA {a : A} {th : TypedHeapA} {G : List (List U64)} {s : S} {σ : State Unit} {sl : CslotPtr}
    {Z' : XSetsA} {m : McState} {Rv : S → A → State Unit → MdbGhostA → U64 → Prop} {G' : MdbGhostA}
    (F : FinStA st th OS G s σ) (hsl : AbsSlotA th sl) (J : JAtZAX (L := L) AR Z' s a σ m)
    (R : DelRdA st Rv s a σ G' (cslotAddrA sl)) : PoolEm st OS s (cslotAddrA sl) := by
  classical
  intro p b e
  by_cases hf : isFinalCap' (absCapA (capA st s (cslotAddrA sl))) σ
  · refine Or.inl fun j hj => ?_
    by_contra h0
    have hi : (j &&& 127#u64).val < 128 := by
      have : (j &&& 127#u64).val = j.val % 128 := by
        exact and_maskA j 7 _ rfl
      omega
    have ht := J.1.vs.table _ hi
    have ea : atAF (L.ksb s) (j &&& 127#u64) = wa (L.ksb s) (AtOff j) := rfl
    rw [ea, hj] at ht
    have : optPtrA p = some (specPtr p) := by
      unfold optPtrA; rw [if_neg h0]
    rw [this] at ht
    exact R.2.1 p b e hf _ ht
  · obtain ⟨w, hw, ne, -, pw, kw⟩ := other_of_nonfinalA F hsl e (rngKey_asidPoolA p b) (e ▸ hf)
    obtain ⟨q, b', eq⟩ := of_kindA_asidPoolA (kw.trans rfl)
    rw [eq, ptrA_asidPoolA, ptrA_asidPoolA] at pw
    exact Or.inr ⟨w, hw, ne, b', by rw [eq, pw]⟩

variable (st) in
/-- **The VCPU clause of `Rd`** (Architect ruling 2026-12-03, contract §35; producer S4, as part of its `Rv`): at a
VCPU slot the spec VCPU has no TCB, or another `OS` slot holds a cap naming it. -/
def RvVcA (OS : Set U64) (Rv : S → A → State Unit → MdbGhostA → U64 → Prop) :
    S → A → State Unit → MdbGhostA → U64 → Prop := fun s a σ G x =>
  (∀ v, capA st s x = .Vcpu v →
    ((∀ y, σ.kheap (specPtr v) = some (.archObj (.vcpu y)) → y.vcpuTcb = none) ∧
      L.mem s (wa v 24#u64) = 0#u64) ∨
      ∃ w ∈ OS, w ≠ x ∧ capA st s w = .Vcpu v) ∧ Rv s a σ G x

theorem rngKey_replyA (p : U64) (g : Bool) : RngKeyA (.Reply p g) := by
  have h := physA_eq (.Reply p g)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_replyA (p : U64) (g : Bool) : ptrA (.Reply p g) = p := by
  have h := ptrA_eq (.Reply p g)
  simp only [capability.Cap.ptr] at h
  exact (okinj h).symm

theorem of_kindA_replyA {c : capability.Cap} (h : kindA c = 4) : ∃ p g, c = .Reply p g := by
  cases c <;> simp only [kindA] at h <;> first | exact ⟨_, _, rfl⟩ | omega

set_option maxHeartbeats 1000000 in
/-- **`deadExt` after the emptying** (module docstring): an object the removed cap names is dead afterwards only if
that cap was its last typed namer, and then `Rd` / `ZombieTcbNoVcpuA` give the clause. -/
theorem emptyDead_delA {Rv : S → A → State Unit → MdbGhostA → U64 → Prop} {s s' : S} {a : A} {σ σ' : State Unit}
    {G : MdbGhostA} {sl : CslotPtr} {Q : U64 → U64 → List U64} {R : U64 → List U64} {hw : HwRootA} {Ac : Set U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {m : McState}
    (J : JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) (J7LA st J7R2tA) s a σ m)
    (hRd : DelRdA st (RvVcA st OS Rv) s a σ G (cslotAddrA sl)) (hTh : RdThA st OS s (cslotAddrA sl))
    (D : DStateA st Z.th OS s σ G) (hZT : ZombieTcbNoVcpuA st OS s) (hA : AbsSlotA Z.th sl)
    (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅)) (HS : SpecSlotA σ σ')
    (hcap : ∀ y ∈ OS, y ≠ cslotAddrA sl → capA st s' y = capA st s y) :
    DeadExtA st { Z with G := remGA G (cslotAddrA sl), Q := Q, R := R, hw := hw } OS Rp stack s' σ' := by
  classical
  obtain ⟨-, tw, -⟩ := ibW_keptA J.toJEntTA w
  have hx : cslotAddrA sl ∈ OS := D.mem_slot hA
  have surv : ∀ (k : DKindA) (p y : U64), y ∈ OS → y ≠ cslotAddrA sl → NamesDA k p (capA st s y) →
      DeadA st OS k s' p → False := fun k p y hy ne n d => d y hy (by rw [hcap y hy ne]; exact n)
  refine J.deadExt.emptyA (G' := remGA G (cslotAddrA sl)) HS tw (vcRunW_keptA J.toJEntTA w) hcap
    (fun v _ n d y e => ?_) (fun q _ n d c hc => ?_)
    (fun i p e n d => ?_) (fun t ht n d => ?_) (fun v _ n d => ?_) (fun q hq n d y e => ?_)
  · have n' : capA st s (cslotAddrA sl) = .Vcpu v := n
    rcases (hRd.2.2 v n').1 v n' with h | ⟨z, hz, ne, ez⟩
    · exact h.1 y e
    · exact (surv .vcpu v z hz ne ez d).elim
  · obtain ⟨g, n⟩ := n
    by_cases hf : isFinalCap' (absCapA (capA st s (cslotAddrA sl))) σ
    · have clean := (hRd.1 q g n hf).1
      intro hq
      obtain ⟨⟨x, k, hk, er⟩, -⟩ := J.reply.stackRel c hc
      exact clean _ x k hk (by rw [er]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
    · obtain ⟨z, hz, ne, -, pz, kz⟩ := other_of_nonfinalA D.toFinStA hA n (rngKey_replyA q g) (n ▸ hf)
      obtain ⟨q', g', ez⟩ := of_kindA_replyA (kz.trans rfl)
      rw [ez, ptrA_replyA, ptrA_replyA] at pz
      exact (surv .reply q z hz ne ⟨g', by rw [ez, pz]⟩ d).elim
  · obtain ⟨b, n⟩ := n
    by_cases hf : isFinalCap' (absCapA (capA st s (cslotAddrA sl))) σ
    · exact hRd.2.1 p b n hf i e
    · obtain ⟨z, hz, ne, -, pz, kz⟩ := other_of_nonfinalA D.toFinStA hA n (rngKey_asidPoolA p b) (n ▸ hf)
      obtain ⟨q', b', ez⟩ := of_kindA_asidPoolA (kz.trans rfl)
      rw [ez, ptrA_asidPoolA, ptrA_asidPoolA] at pz
      exact surv .pool p z hz ne ⟨b', by rw [ez, pz]⟩ d
  · rcases n with n | ⟨j, n⟩
    · obtain ⟨z, hz, ne, nz⟩ := hTh t n
      exact (surv .tcb t z hz ne nz d).elim
    · exact hZT _ hx t j n
  · have n' : capA st s (cslotAddrA sl) = .Vcpu v := n
    rcases (hRd.2.2 v n').1 v n' with h | ⟨z, hz, ne, ez⟩
    · exact h.2
    · exact (surv .vcpu v z hz ne ez d).elim
  · obtain ⟨g, n⟩ := n
    by_cases hf : isFinalCap' (absCapA (capA st s (cslotAddrA sl))) σ
    · have clean := (hRd.1 q g n hf).2
      obtain ⟨x, hk, er⟩ := J.ep.reply q hq
      rw [e] at hk
      cases hk
      rw [er, clean]
      rfl
    · obtain ⟨z, hz, ne, -, pz, kz⟩ := other_of_nonfinalA D.toFinStA hA n (rngKey_replyA q g) (n ▸ hf)
      obtain ⟨q', g', ez⟩ := of_kindA_replyA (kz.trans rfl)
      rw [ez, ptrA_replyA, ptrA_replyA] at pz
      exact (surv .reply q z hz ne ⟨g', by rw [ez, pz]⟩ d).elim

set_option maxHeartbeats 1000000 in
/-- **A ready non-null slot emptied keeps the loop invariant** and restores R2 over every slot (with `Φ`). -/
theorem emptyHyp_delPA {Rv : S → A → State Unit → MdbGhostA → U64 → Prop}
    {Φ : Set (U64 × Fl4SpecA64.Word) → S → State Unit → Prop}
    (hΦ : SlotKeepPA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n Φ)
    (hmono : ∀ (Bf Bf' : Set (U64 × Fl4SpecA64.Word)) (s : S) (σ : State Unit), Bf' ⊆ Bf → Φ Bf s σ → Φ Bf' s σ)
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    EmptyHypA st H.tcbs Z.th OS
      (DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXPA st Φ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa (RvVcA st OS Rv)) := by
  intro s s' a σ σ' G sl hW hRd D D' w HS hm hA hn h0 hcap M
  obtain ⟨hcore, ⟨Q, R, hw, Ac, Bf, stack, J, X⟩, -, hZT, hBH, hCT, hFx⟩ := hW
  obtain ⟨⟨hRdA, hTh⟩, m', j7x⟩ := hRd
  have dead := emptyDead_delA J hRdA hTh D hZT hA w HS hcap
  have hx : cslotAddrA sl ∈ OS := D.mem_slot hA
  have kb : L.ksb s = L.ksb s0 := hcore.1
  have jx : JAtZAX (L := L) AR { Z with G := remGA G (cslotAddrA sl), Q := Q, R := R, hw := hw } s' a σ' m := by
    refine (delFoot_loopA F G Q R hw).slotWrites hcore J.j w HS D'.rel D'.cdt (fun y hy => ?_)
      (PtClosedA.of_cap fun y hy => by
      by_cases e : y = cslotAddrA sl
      · refine Or.inr ?_
        rw [e]
        change NoVsCapA (capA st s' (cslotAddrA sl))
        rw [h0]
        first | exact NoVsCapA.null | exact NoVsCapA.zombie _ _ _
      · exact Or.inl (hcap y (D.sub y hy) e))
    show CapObjOkA _ (capA st s' y)
    by_cases e : y = cslotAddrA sl
    · rw [e, h0]; exact CapObjOkA.null _
    · rw [hcap y (D.sub y hy) e]; exact J.j.capObj hy
  have hms : σ'.machineState = σ.machineState := emptySlot_msA _ σ _ hm
  have fr := CapFromA.of_empty (st := st) (OS := OS) (s := s) (s' := s') h0 hcap
  obtain ⟨ibk, -, twH⟩ := ibW_keptA J.toJEntTA w
  have hT : ∀ t ∈ Z.T, Z.th t = some .tcb := fun t ht => (J.j.1.thT t).2 ht
  have j7x' : J7LA st (J7R2xA st ar ipa (cslotAddrA sl)) { Z with G := G, Q := Q, R := R, hw := hw } H OS s σ m := j7x
  obtain ⟨Pt, Ub, vr, -, arm, capc, -, -, -, link, -, -⟩ := id j7x'
  have ts : TcbSlotsOS H.tcbs OS := arm.case.ts
  have bufk : ∀ t ∈ Z.T, capA st s' (sbWordA t) = capA st s (sbWordA t) ∨ capA st s' (sbWordA t) = .Null := by
    intro t ht
    have ht' : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    by_cases e : sbWordA t = cslotAddrA sl
    · exact Or.inr (by rw [e]; exact h0)
    · exact Or.inl (hcap _ (sbWord_osA ts ht') e)
  have mem : VsKeep st (L.ksb s) Pt s s' := vsKeep_capwA J.ent.heap ts vr w
  have P : CdtProvA σ σ' (fun _ => False) := emptySlot_provA hm
  have hQ : ∀ x : CslotPtr, False → AbsSlotA Z.th x := fun _ h => h.elim
  have live : ∀ x, σ'.isOriginalCap x = true → AbsSlotA Z.th x := origLive_stepA P hQ J.origLive
  have src : ∀ u ∈ OS, ∀ q j, capA st s' u = .Zombie q capability.ZOMBIE_TCB j →
      ∃ z ∈ OS, capA st s z = .Zombie q capability.ZOMBIE_TCB j := by
    intro u hu q j e
    by_cases eu : u = cslotAddrA sl
    · rw [eu, h0] at e; cases e
    · exact ⟨u, hu, by rw [← hcap u hu eu]; exact e⟩
  have zv : ZombieTcbNoVcpuA st OS s' := zombieNoVcpu_keepA J.zombieNoVcpu J.zombieTcb twH src
  have j5' := J5A.emptyA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) (m' := m) J.j5 D D' hx hn hcap M w.1
    (irqSt_keptA J.ent.heap ts arm.kb D.place J.ent.ksw w)
  have pe : PoolEm st OS s (cslotAddrA sl) := poolEm_ofA D.toFinStA hA J.j hRdA
  have j7' := j7x'.emptyA (G' := remGA G (cslotAddrA sl)) (σ' := σ') (m' := m) J.ent.heap w h0 hcap pe
    (hiY_ofA D.toFinStA J.j)
  -- (12′) a nulled buffer slot unpins its buffer: the tracked set shrinks to the pinned buffers
  have sbO : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht => sbWord_osA ts (by rw [J.tcbs]; exact ht)
  have cov' := BufCover.pinA J.ent.heap capc.2 (BufCover.stepA J.bufCover D.rel D'.rel hT HS ibk bufk) sbO bufk
    J.bufOff.pin
  have sub' : {bp | bp ∈ Bf ∧ BufPinA st Z.T OS s' bp.1} ⊆ Bf := fun _ h => h.1
  have bufOff0 : BufOffA st { Z with G := remGA G (cslotAddrA sl), Q := Q, R := R, hw := hw } OS s'
      {bp | bp ∈ Bf ∧ BufPinA st Z.T OS s' bp.1} := by
    have bw : ∀ b, BufW {bp | bp ∈ Bf ∧ BufPinA st Z.T OS s' bp.1} b → BufW Bf b :=
      fun b ⟨bp, h, r⟩ => ⟨bp, h.1, r⟩
    exact ⟨fun b h => J.bufOff.os b (bw b h), fun b h => by rw [w.1]; exact J.bufOff.vs b (bw b h),
      fun b h p hp => J.bufOff.page b (bw b h) p (SchedPageA.fromA fr rfl rfl rfl rfl rfl hp),
      fun b h => J.bufOff.vcw b (bw b h), fun bp h => h.2⟩
  have J' := JStage3TA.of_slotW (Rj := J7R2tA) J sub' w HS hms
    (fun b h => F.off b (footNA_coreA (G := Z.G) hcore (footNA_loopA h)))
    (G' := remGA G (cslotAddrA sl)) jx
    (J.sinv.emptySlot (r := ((), σ')) hm)
    (J.sidle.emptySlotA HS hm)
    (J.objAlloc.fromA fr (fun _ _ h => h))
    (J.idleAnchor.fromA fr)
    cov'
    (BufNativeA.stepA J.bufNative bufk)
    dead
    (specFree_stepA J.specFree P D.rel hQ fr HS)
    (J.utBlk.fromA fr)
    (J.unmPt.stepA fr w.1 w.2.1 mem link HS)
    (J.specZero.fromA fr (by rw [hms]))
    live
    (nullOrig_emptyA hA hm D.rel D'.rel D.place D.sub hn hcap live J.nullOrig)
    D'.fr
    (J.devFr.fromA fr (fun _ _ _ h => HS.keep h (fun _ _ e => by cases e) (fun _ e => by cases e)))
    D'.cov
    zv
    (fun u hu q j e => by
      obtain ⟨z, hz, ez⟩ := src u hu q j e
      exact J.zombieTcb z hz q j ez)
    bufOff0
    (J.zombieBnd.ofSrcA (fun u hu q j z e => by
      by_cases eu : u = cslotAddrA sl
      · rw [eu, h0] at e; cases e
      · exact ⟨u, hu, (hcap u hu eu).symm.trans e⟩))
    (J.devUtOff.fromA (Z := { Z with G := G, Q := Q, R := R, hw := hw }) fr w.1 (fun _ _ h => h) rfl)
    (fun u hu => by
      by_cases eu : u = cslotAddrA sl
      · rw [eu, h0]
        exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
          fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [hcap u hu eu]; exact J.capTy u hu)
    (fun u hu q b e => by
      by_cases eu : u = cslotAddrA sl
      · rw [eu, h0] at e; cases e
      · rw [hcap u hu eu] at e; exact J.ciSc u hu q b e)
    j5'
    (j7'.mapR fun _ _ => trivial)
  have X' : Φ Bf s' σ' := hΦ J X w HS (fun y hy => by
    by_cases e : y = cslotAddrA sl
    · exact Or.inl (by rw [e]; exact h0)
    · exact Or.inr (Or.inr ⟨y, hy, hcap y hy e⟩)) D'.zw hms
  exact ⟨hcore.writes w, ⟨Q, R, hw, Ac, _, stack, { J' with j7 := j7' }, hmono _ _ _ _ sub' X'⟩, j5'.1.1.parentAdj,
    zombieNoVcpu_keepA hZT J.zombieTcb twH src, bufHold_emptyA hBH h0 hcap, ctOff_emptyA hCT w.1 h0 hcap,
    hFx.stepA st fun y hy => by
      by_cases e1 : y = cslotAddrA sl
      · exact Or.inr (Or.inl (by rw [e1]; exact h0))
      · exact Or.inl (hcap y (D.sub y hy) e1)⟩

/-- **A ready non-null slot emptied keeps the loop invariant** and restores R2 over every slot. -/
theorem emptyHyp_delA {Rv : S → A → State Unit → MdbGhostA → U64 → Prop}
    (F : DelFootA st Z H.tcbs H.omega H.frame OS s0) :
    EmptyHypA st H.tcbs Z.th OS
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st (J7R2A st ar ipa))))
      (DelJWQA st s0 (DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st J7R2tA)))
      (DelRdXA st ar Z H OS ipa (RvVcA st OS Rv)) :=
  emptyHyp_delPA slotKeep_std6A std6A_monoA F

end

end

end Fl4ProofsA64.P3
