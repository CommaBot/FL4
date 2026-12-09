/-
P3 (AArch64, delete hooks, contract §81; Architect option A, 2026-12-04): **`DelXA6`**, the deletion loop's record with
the facts `JStage3TA` does not state.

* **`Std6A`**: the record edit #6 facts (`utWin`, `vcBack`, `runBack`, `vcSnap`, `vcOS`, `userFr`, `bfSpec`), the VCPU
  symmetries, the static `heapWin` / `coresAll`, `zwf`, and A64 P1's `FrOff` (the detach reads it at hook states).
* **`DelXA6`**: `DelXA` with `Std6A` at the same buffer pairs `Bf` inside the existential; `DelXA6G.toDelXA`.
* **`Std6A.ofJA`** (entry), **`Std6GA.keepA`** (a step keeping the `OS` caps, the VCPU objects and the TCBs' VCPU words).
* **`Std6GA.stepA`**: as `keepA` for a step that moves caps (each `OS` slot gets `Null`, a `Zombie`, or a cap an `OS`
  slot held), the new `zwf` given; **`Std6GA.slotStepA`**: its instance for the loop's slot-word steps (swap, zombie
  reduction, emptying).
* **`Std6GA.vsZeroA`**: `Std6A` across a page-table / ASID-table word zero (the VSpace finalisers' writes);
  `Std6GA.unghostA` drops the loop's ghost updates from the sets.
* **`JStage3TA.vcw_offStepNA`** (every VCPU word is off the scheduler / IPC-object footprint) and
  **`Std6GA.schedStepA`**: `Std6A` across a scheduler or IPC-object step.
* **`DelXA6G.toStage3A`**: a loop state recovers `JStage3A`, given A64 P1's `SysL` / `SymL` at the state and
  `SchedValidA` (neither is part of the loop record), at the loop's `McState` `m`.

The loop records (`DelXA` / `DelXPA` / `DelXA6`) take the entry's `McState` `m` as a parameter (contract §91): deletion
keeps it, so the record comes back at the same `m`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.DelRecA
import Fl4ProofsA64.P3.FrAgDefA
import Fl4ProofsA64.P3.DelJ7LA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.DelStepKeepA
import Fl4ProofsA64.P3.Stage3SchedWrNTA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] {A : Type}

/-- **[J] The facts of a loop state beyond `JStage3TA`** (module docstring), with the frame-word agreement on the
guard set `Ag` (`∅` for the callers without an entry agreement). -/
structure Std6GA (Ag : Set U64) (Z : XSetsA) (H : Heap) (OS : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (s : S)
    (σ : Fl4SpecA64.State Unit) : Prop where
  utWin : UtWinCapA st OS s
  devWin : DevWinCapA st OS s
  vcBack : ∀ v ∈ Z.V, L.mem s v ≠ 0#u64 → L.mem s (wa (L.mem s v) 3664#u64) = v
  runBack : ∀ t ∈ Z.T, L.mem s (runVcpuA t) ≠ 0#u64 → L.mem s (wa (L.mem s (runVcpuA t)) 24#u64) = t
  vcSnap : VcpuStateSnapA Z.V (L.mem s) σ
  vcOS : ∀ b, VcW Z.V b → ¬ InOS OS b
  userFr : UserFrSpecA st H OS s σ
  frTh : FrThA st Z.th OS s
  bfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1
  vcSym1 : VcSym1A st Z.T s
  vcSym2 : VcSym2A st Z.V s
  heapWin : ∀ p k, H p = some k →
    layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44
  coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z.Cs, c.val = k
  zwf : DelInvA st Z.th s
  frOff : FrOff st Z.Cs OS (L.ksb s) s
  frAg : FrAgA st OS Ag s σ

/-- `Std6GA` at `Ag = ∅`: the record of the callers without an entry agreement. -/
abbrev Std6A (Z : XSetsA) (H : Heap) (OS : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (s : S)
    (σ : Fl4SpecA64.State Unit) : Prop :=
  Std6GA st ∅ Z H OS Bf s σ

/-- **`DelXA` with a further clause `Φ`** on the buffer pairs, the store and the spec state, inside the existential. -/
def DelXPA (Φ : Set (U64 × Fl4SpecA64.Word) → S → Fl4SpecA64.State Unit → Prop)
    (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (J5 J7 : JSlotA S) : DelWA S A :=
    fun s a σ G =>
  (∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64),
    JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7
      s a σ m ∧ Φ Bf s σ) ∧
  ParentAdjA st G.chains G.par s ∧ ZombieTcbNoVcpuA st OS s ∧
  Fl4ProofsA64.P1.W7.R.ST.BufHold st H OS s ∧ Fl4ProofsA64.P1.W7.R.ST.CtOff st (L.ksb s) OS s ∧
  DelCapFxA st Z H s

/-- **The deletion loop's record with `Std6GA`** (module docstring). -/
def DelXA6G (Ag : Set U64) (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat)
    (ia ie : Nat) (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (J5 J7 : JSlotA S) : DelWA S A :=
  DelXPA st (Std6GA st Ag Z H OS) AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7

/-- `DelXA6G` at `Ag = ∅`. -/
abbrev DelXA6 (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS U Pp Tb : Set U64) (Lv : U64 → Nat) (ia ie : Nat)
    (N E Rp : Set U64) (κ : U64 → U64) (n : Nat) (m : Fl4SpecA64.McState) (J5 J7 : JSlotA S) : DelWA S A :=
  DelXA6G st ∅ AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7

variable {st} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
  {G : MdbGhostA} {Ag : Set U64}

/-- **A live frame word's object**: a non-device frame object `.other z` of `H` holds it; it is off the `OS` slots and
below the kernel-state block or above its first `223488` bytes. -/
theorem JStage3TA.frwA {R7 : Set U64 → JSlotA S}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    {Cs : Set U64} (fo : FrOff st Cs OS (L.ksb s) s) {b : U64} (lv : FrameWordLive st OS s b) :
    ∃ p z, H p = some (.other z) ∧ InObj p (.other z) b ∧ ¬ InOS OS b ∧
      ((L.ksb s).val + 223488 ≤ b.val ∨ b.val < (L.ksb s).val) := by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := lv
  obtain ⟨-, -, -, -, -, ⟨-, frOK⟩, -⟩ := J.j7
  have hH : FrAt H ptr bits := frOK u hu ptr size rights x1 x2 x3 x4 hc bits hbits
  obtain ⟨hos, -, hreg⟩ := fo u hu ptr size rights x1 x2 x3 x4 hc bits hbits
  obtain ⟨q, z, hq, hbz, hq1, hq2⟩ := hH.obj
  refine ⟨q, z, hq, ⟨by omega, by simp only [HKind.bits]; omega⟩, ?_, ?_⟩
  · rintro ⟨y, hy, y1, y2⟩
    rcases hos y hy with e | e <;> omega
  · rcases hreg with e | e <;> omega

/-- **No live frame word is a scheduler or IPC-object word** (`JStage3TA.vcw_offStepNA`'s twin). -/
theorem JStage3TA.frw_offStepNA {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    {Cs : Set U64} (fo : FrOff st Cs OS (L.ksb s) s) {b : U64} (al : Aligned b) (lv : FrameWordLive st OS s b) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s b := by
  obtain ⟨p, z, hH, inObj, -, hk⟩ := J.frwA fo lv
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
  have hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) b := by
    rintro c ⟨z', hz⟩ ⟨c1, c2⟩
    have e : H.scBits c = z' := by unfold Heap.scBits; rw [hz]
    have ne : p ≠ c := fun h => by rw [h, hz] at hH; cases hH
    have := J.ent.heap.disj p _ c _ hH hz ne
    unfold InObj at inObj
    simp only [HKind.bits] at this inObj
    rw [e] at c2
    omega
  have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ b := by
    intro g hg e
    have ev : (wa (L.ksb s) g).val = (L.ksb s).val + g.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rw [← e, ev] at hk
    omega
  exact fun hw => hw.elim
    (J.omega_offStepA ⟨al, p, _, hH, Or.inr (Or.inr (Or.inl ⟨z, rfl⟩)), inObj⟩ hsc hg)
    (J.ipc_off_hobjA hH (by simp) inObj)

/-- **No live frame word is a cap-slot word** (the loop's slot steps). -/
theorem JStage3TA.frw_offCapWA {R7 : Set U64 → JSlotA S}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    {Cs : Set U64} (fo : FrOff st Cs OS (L.ksb s) s) {b : U64} (lv : FrameWordLive st OS s b) :
    ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b := by
  obtain ⟨p, z, hH, inObj, hos, -⟩ := J.frwA fo lv
  rintro (⟨t, ht, K, hK, e⟩ | ⟨h, -⟩)
  · have htH : H t = some .tcb := ht
    have ne : p ≠ t := fun h => by rw [h, htH] at hH; cases hH
    have hd := J.ent.heap.disj p _ t _ hH htH ne
    have hft := J.ent.heap.fits t _ htH
    unfold InObj at inObj
    simp only [HKind.bits] at hd hft inObj
    have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rw [e, ev] at inObj
    omega
  · exact hos h

/-- **No live frame word is in the kernel-state block below the ASID table** (the preemption point, IRQ cleanup). -/
theorem JStage3TA.frw_offKsA {R7 : Set U64 → JSlotA S}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    {Cs : Set U64} (fo : FrOff st Cs OS (L.ksb s) s) {b : U64} (lv : FrameWordLive st OS s b) :
    ¬ ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + 772352) := by
  obtain ⟨p, z, hH, inObj, -, hk⟩ := J.frwA fo lv
  rintro ⟨g1, g2⟩
  by_cases c : b.val < (L.ksb s).val + 223488
  · omega
  · exact J.heap_offNodesPA hH inObj.1 inObj.2 ⟨by omega, g2⟩

theorem DelXA6G.toDelXA (h : DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G) :
    DelXA st AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m J5 J7 s a σ G := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, rest⟩ := h
  exact ⟨⟨Q, R, hw, Ac, Bf, stack, J⟩, rest⟩

/-- **Entry**: `JStage3A` has them all. -/
theorem Std6GA.ofJA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (fa : FrAgA st OS Ag s σ) : Std6GA st Ag Z H OS Bf s σ where
  utWin := J.utWin
  devWin := J.devWin
  vcBack := J.vcBack
  runBack := J.runBack
  vcSnap := J.vcSnap
  vcOS := J.vcOS
  userFr := J.userFr
  frTh := J.frTh
  bfSpec := J.bfSpec
  vcSym1 := J.vcSym1
  vcSym2 := J.vcSym2
  heapWin := J.heapWin
  coresAll := J.coresAll
  zwf := J.zwf
  frOff := J.sys.sysl.fo
  frAg := fa

/-- **Entry** without an agreement (`Ag = ∅`). -/
theorem Std6A.ofJA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    Std6A st Z H OS Bf s σ :=
  Std6GA.ofJA J FrAgA.nilA

/-- `Std6A` reads only the sets `T`, `V`, `Cs` and the typed heap. -/
theorem Std6GA.ghostA (h : Std6GA st Ag Z H OS Bf s σ) (G : MdbGhostA) (Q : U64 → U64 → List U64) (R : U64 → List U64)
    (hw : HwRootA) : Std6GA st Ag { Z with G := G, Q := Q, R := R, hw := hw } H OS Bf s σ :=
  ⟨h.utWin, h.devWin, h.vcBack, h.runBack, h.vcSnap, h.vcOS, h.userFr, h.frTh, h.bfSpec, h.vcSym1, h.vcSym2, h.heapWin, h.coresAll,
    h.zwf, h.frOff, h.frAg⟩

/-- **`Std6A` across a step** keeping the `OS` slots, the state-block base, the VCPUs' words, the TCBs' `VCPU` /
`RUN_VCPU` words, the spec's VCPU objects (backward) and data pages (forward). -/
theorem Std6GA.keepA (h : Std6GA st Ag Z H OS Bf s σ) (R : VcRunA st Z.T Z.V s)
    (sub : ∀ y, IsSlotA Z.th y → y ∈ OS) (k : OSKeep st OS s s') (kb : L.ksb s' = L.ksb s)
    (hv : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o))
    (ht : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hr : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t))
    (hk : ∀ v ∈ Z.V, ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      σ.kheap (specPtr v) = some (.archObj (.vcpu x)))
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (ag : FrAgA st OS Ag s σ → FrAgA st OS Ag s' σ') :
    Std6GA st Ag Z H OS Bf s' σ' := by
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => k.capA hu
  have h0 : ∀ v ∈ Z.V, L.mem s' v = L.mem s v := fun v m => by
    have := hv v m 0#u64 (by simp) (by simp)
    rwa [wa_zeroVcA] at this
  have h24 : ∀ v ∈ Z.V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64) :=
    fun v m => hv v m 24#u64 (by simp) (by simp)
  exact
    { utWin := h.utWin.keepA capE
      devWin := h.devWin.keepA capE
      vcBack := vcBack_keepA R.vtcb h0 ht h.vcBack
      runBack := runBack_keepA R.run hr h24 h.runBack
      vcSnap := h.vcSnap.keepA hv hk
      vcOS := h.vcOS
      userFr := UserFrSpecA.keepA capE (fun _ _ e => e) dp h.userFr
      frTh := h.frTh.keepA capE fun _ _ e => e
      bfSpec := h.bfSpec
      vcSym1 := h.vcSym1.keepA R ht h0
      vcSym2 := h.vcSym2.keepA R h24 hr
      heapWin := h.heapWin
      coresAll := h.coresAll
      zwf := fun y hy p zt c e => h.zwf y hy p zt c ((capE y (sub y hy)).symm.trans e)
      frOff := FrOff.ks kb (CapInv.keepO h.frOff k)
      frAg := ag h.frAg }

/-- **`Std6A` across a step moving caps** (module docstring). -/
theorem Std6GA.stepA (h : Std6GA st Ag Z H OS Bf s σ) (R : VcRunA st Z.T Z.V s)
    (caps : ∀ y ∈ OS, capA st s' y = .Null ∨ (∃ p t c, capA st s' y = .Zombie p t c) ∨
      ∃ z ∈ OS, capA st s' y = capA st s z)
    (zwf : DelInvA st Z.th s') (kb : L.ksb s' = L.ksb s)
    (hv : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o))
    (ht : ∀ t ∈ Z.T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64))
    (hr : ∀ t ∈ Z.T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t))
    (hk : ∀ v ∈ Z.V, ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
      σ.kheap (specPtr v) = some (.archObj (.vcpu x)))
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg)))
    (ag : FrAgA st OS Ag s σ → FrAgA st OS Ag s' σ') :
    Std6GA st Ag Z H OS Bf s' σ' := by
  have h0 : ∀ v ∈ Z.V, L.mem s' v = L.mem s v := fun v m => by
    have := hv v m 0#u64 (by simp) (by simp)
    rwa [wa_zeroVcA] at this
  have h24 : ∀ v ∈ Z.V, L.mem s' (wa v 24#u64) = L.mem s (wa v 24#u64) :=
    fun v m => hv v m 24#u64 (by simp) (by simp)
  exact
    { utWin := fun u hu p sb fi e => by
        rcases caps u hu with c | ⟨_, _, _, c⟩ | ⟨z, hz, c⟩
        · rw [c] at e; cases e
        · rw [c] at e; cases e
        · exact h.utWin z hz p sb fi (c.symm.trans e)
      devWin := fun u hu => by
        rcases caps u hu with c | ⟨_, _, _, c⟩ | ⟨z, hz, c⟩
        · exact ⟨fun p sb fi e => (by rw [c] at e; cases e), fun p sz r m e a v e' => (by rw [c] at e'; cases e')⟩
        · exact ⟨fun p sb fi e => (by rw [c] at e; cases e), fun p sz r m e a v e' => (by rw [c] at e'; cases e')⟩
        · exact ⟨fun p sb fi e => (h.devWin z hz).1 p sb fi (c.symm.trans e),
            fun p sz r m e a v e' => (h.devWin z hz).2 p sz r m e a v (c.symm.trans e')⟩
      vcBack := vcBack_keepA R.vtcb h0 ht h.vcBack
      runBack := runBack_keepA R.run hr h24 h.runBack
      vcSnap := h.vcSnap.keepA hv hk
      vcOS := h.vcOS
      userFr := fun y hy p size rights mapped ept asid va e => by
        rcases caps y hy with c | ⟨_, _, _, c⟩ | ⟨z, hz, c⟩
        · rw [c] at e; cases e
        · rw [c] at e; cases e
        · obtain ⟨b, pg, hb, hk, h1, h2⟩ := h.userFr z hz p size rights mapped ept asid va (c.symm.trans e)
          exact ⟨b, pg, hb, dp _ _ _ hk, h1, h2⟩
      frTh := fun y hy p size rights x1 x2 x3 x4 bits e hb => by
        rcases caps y hy with c | ⟨_, _, _, c⟩ | ⟨z, hz, c⟩
        · rw [c] at e; cases e
        · rw [c] at e; cases e
        · exact h.frTh z hz p size rights x1 x2 x3 x4 bits (c.symm.trans e) hb
      bfSpec := h.bfSpec
      vcSym1 := h.vcSym1.keepA R ht h0
      vcSym2 := h.vcSym2.keepA R h24 hr
      heapWin := h.heapWin
      coresAll := h.coresAll
      zwf := zwf
      frOff := fun y hy => by
        rw [kb]
        rcases caps y hy with c | ⟨_, _, _, c⟩ | ⟨z, hz, c⟩
        · rw [c]; exact FrOffP.null _ _ _
        · rw [c]; exact FrOffP.zombie _ _ _ _ _ _
        · rw [c]; exact h.frOff z hz
      frAg := ag h.frAg }

/-- **`Std6A` across a slot-word step of the loop** (swap, zombie reduction, emptying). -/
theorem Std6GA.slotStepA {J5 : JSlotA S} {R7 : Set U64 → JSlotA S}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    (h : Std6GA st Ag Z H OS Bf s σ)
    (w : WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅)) (HS : SpecSlotA σ σ')
    (caps : ∀ y ∈ OS, capA st s' y = .Null ∨ (∃ p t c, capA st s' y = .Zombie p t c) ∨
      ∃ z ∈ OS, capA st s' y = capA st s z)
    (zwf : DelInvA st Z.th s') (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    Std6GA st Ag Z H OS Bf s' σ' := by
  obtain ⟨Pt, Ub, -, -, armc, -⟩ := J.j7
  have vw : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) :=
    fun v hv o ho h8 => by
      obtain ⟨al, off⟩ := vcw_notCapWA J.ent.heap armc.vh h.vcOS hv ho h8
      exact w.mem_eq al off
  have tw : ∀ t ∈ Z.T, ∀ K : U64, 224 ≤ K.val → K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht =>
    tcbFld_keptA J.toJEntTA w t (J.tcbs ▸ ht)
  exact h.stepA J.vcRun caps zwf w.1 vw (fun t ht => tw t ht _ (by simp) (by simp) (by simp))
    (fun t ht => tw t ht 3672#u64 (by simp) (by simp) (by simp))
    (fun v _ x e => HS.back e (fun _ _ c => by cases c) (fun _ c => by cases c))
    (fun p dev pg e => HS.keep e (fun _ _ c => by cases c) (fun _ c => by cases c))
    (fun ag => ag.stepA (fun _ lv => lv.fromA caps)
      (fun b al lv => w.mem_eq al (J.frw_offCapWA h.frOff lv)) um)

/-- **No VCPU word is a scheduler or IPC-object word** (module docstring). -/
theorem JStage3TA.vcw_offStepNA {J5 : JSlotA S} {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    {v o : U64} (hv : v ∈ Z.V) (ho : o.val < 4096) (h8 : o.val % 8 = 0) :
    Aligned (wa v o) ∧ ¬ SchedStepNWA (st := st) N E Rp Z m σ s (wa v o) := by
  obtain ⟨Pt, Ub, -, -, arm, -, -, -, -, -, apart, -⟩ := J.j7
  have hH := arm.vh v hv
  have hfit := J.ent.heap.fits v _ hH
  have hal := J.ent.heap.align v _ hH
  simp only [HKind.bits] at hfit hal
  have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have al : Aligned (wa v o) := by show _ % 8 = 0; rw [ev]; omega
  have inObj : InObj v (.other 12) (wa v o) := by
    unfold InObj; simp only [HKind.bits]; omega
  have hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) (wa v o) := by
    rintro c ⟨z, hz⟩ ⟨c1, c2⟩
    have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
    have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
    have := J.ent.heap.disj v _ c _ hH hz ne
    simp only [HKind.bits] at this
    rw [e] at c2
    omega
  have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v o := by
    intro g hg e
    exact apart _ ⟨v, hv, o, ho, h8, rfl⟩ g hg e
  exact ⟨al, fun hw => hw.elim
    (J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ hsc hg)
    (J.ipc_off_hobjA hH (by simp) inObj)⟩

/-- **`Std6A` across a scheduler or IPC-object step** (module docstring). -/
theorem Std6GA.schedStepA {J5 : JSlotA S} {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    (h : Std6GA st Ag Z H OS Bf s σ) (sub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (k : OSKeep st OS s s') (HF : SchedFrameA σ σ') :
    Std6GA st Ag Z H OS Bf s' σ' := by
  have HS : SpecSchedA σ σ' := HF.1
  have link : ∀ t ∈ Z.T, ∀ K : U64, K = 3664#u64 ∨ K = 3672#u64 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K hK => by
      have hfit := (J.sr.core.tcbs t ht).fits
      have hKv : K.val = 3664 ∨ K.val = 3672 := by rcases hK with rfl | rfl <;> simp
      have al : Aligned (wa t K) := field_aligned (J.sr.core.tcbs t ht) (by omega) (by omega)
      exact w.mem_eq al (J.link_offStepNA ht hK)
  exact h.keepA J.vcRun sub k w.1
    (fun v hv o ho h8 => by
      obtain ⟨al, off⟩ := J.vcw_offStepNA hv ho h8
      exact w.mem_eq al off)
    (fun t ht => link t ht _ (Or.inl rfl)) (fun t ht => link t ht _ (Or.inr rfl))
    (fun v _ x e => HS.back e (fun _ c => by cases c)
      (fun c => by rcases c with ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> cases c))
    (fun p dev pg e => HS.keep e (fun _ c => by cases c)
      (fun c => by rcases c with ⟨_, _, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> cases c))
    (fun ag => ag.stepA (fun _ lv => lv.keepA fun u hu => k.capA hu)
      (fun b al lv => w.mem_eq al (J.frw_offStepNA h.frOff al lv)) HF.2.2)

/-- **`Std6A` across a step writing only the state block below the ASID table** (the loop's preemption point and IRQ
cleanup) and keeping the spec kernel heap. -/
theorem Std6GA.ksStepA {J5 : JSlotA S} {R7 : Set U64 → JSlotA S} [J7PpA st (J7LA st R7)]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    (h : Std6GA st Ag Z H OS Bf s σ) (sub : ∀ y, IsSlotA Z.th y → y ∈ OS) (k : OSKeep st OS s s')
    (kb : L.ksb s' = L.ksb s)
    (mem : ∀ b : U64, Aligned b → ¬ ((L.ksb s).val ≤ b.val ∧ b.val < (L.ksb s).val + 772352) →
      L.mem s' b = L.mem s b)
    (kh : σ'.kheap = σ.kheap) (um : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) :
    Std6GA st Ag Z H OS Bf s' σ' := by
  obtain ⟨Pt, Ub, -, -, arm, -, -, -, -, -, apart, -⟩ := J.j7
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val + 8 ≤ 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K h1 h2 => by
      have f := (J.sr.core.tcbs t ht).fits
      have ev : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have htH : H t = some .tcb := by
        have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
        exact this
      refine mem _ (field_aligned (J.sr.core.tcbs t ht) (by omega) h2) (fun g => ?_)
      have := J.ko.1 t .tcb htH (fun _ c => by cases c)
      simp only [HKind.bits] at this
      omega
  have vw : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) :=
    fun v hv o ho h8 => by
      have hH := arm.vh v hv
      have hfit := J.ent.heap.fits v _ hH
      have hal := J.ent.heap.align v _ hH
      simp only [HKind.bits] at hfit hal
      have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine mem _ (show _ % 8 = 0 by rw [ev]; omega) (fun g => ?_)
      by_cases c : (wa v o).val < (L.ksb s).val + 223488
      · obtain ⟨d, hd⟩ : ∃ d : U64, d.val = (wa v o).val - (L.ksb s).val :=
          ⟨⟨BitVec.ofNat 64 ((wa v o).val - (L.ksb s).val)⟩, by
            show (BitVec.ofNat 64 _).toNat = _
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
        have e : wa (L.ksb s) d = wa v o := by
          apply UScalar.eq_of_val_eq
          rw [wa_valm, hd, Nat.mod_eq_of_lt (by omega)]
          omega
        exact apart _ ⟨v, hv, o, ho, h8, rfl⟩ d (by omega) e
      · exact J.heap_offNodesPA (b := wa v o) hH (by omega) (by simp only [HKind.bits]; omega) ⟨by omega, g.2⟩
  exact h.keepA J.vcRun sub k kb vw (fun t ht => tw t ht _ (by simp) (by simp))
    (fun t ht => tw t ht 3672#u64 (by simp) (by simp))
    (fun v _ x e => by rwa [kh] at e) (fun p dev pg e => by rw [kh]; exact e)
    (fun ag => ag.stepA (fun _ lv => lv.keepA fun u hu => k.capA hu)
      (fun b al lv => mem b al (J.frw_offKsA h.frOff lv)) um)

/-- `Std6A` at the loop's ghost-updated sets is `Std6A` at the base sets. -/
theorem Std6GA.unghostA {G : MdbGhostA} {Q : U64 → U64 → List U64} {R : U64 → List U64} {hw : HwRootA}
    (h : Std6GA st Ag { Z with G := G, Q := Q, R := R, hw := hw } H OS Bf s σ) : Std6GA st Ag Z H OS Bf s σ :=
  ⟨h.utWin, h.devWin, h.vcBack, h.runBack, h.vcSnap, h.vcOS, h.userFr, h.frTh, h.bfSpec, h.vcSym1, h.vcSym2, h.heapWin, h.coresAll,
    h.zwf, h.frOff, h.frAg⟩

/-- **`Std6A` across a VSpace-word zero** (a page-table word or an ASID-table word: the arch finalisers' writes), with
a `VsSpecA` spec step keeping the data pages. -/
theorem Std6GA.vsZeroA {R7 : Set U64 → JSlotA S}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7LA st R7) s a σ m)
    (h : Std6GA st Ag Z H OS Bf s σ) (sub : ∀ y, IsSlotA Z.th y → y ∈ OS) {b : U64}
    (hb : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      (∀ q, SchedPageA st Z OS s q → q ∈ Pt) → VsR (L.ksb s) Pt b)
    (HS : VsSpecA σ σ')
    (dp : ∀ p dev pg, σ.kheap p = some (.archObj (.dataPage dev pg)) →
      σ'.kheap p = some (.archObj (.dataPage dev pg))) :
    Std6GA st Ag Z H OS Bf (L.wr s b 0#u64) σ' := by
  obtain ⟨Pt, Ub, vr, -, arm, -, -, -, -, link, -, frub, -⟩ := J.j7
  have vsr := hb Pt Ub vr link
  have hal : Aligned b := vr.al _ vsr
  have om : b ∈ H.omega := vr.om _ vsr
  have osk : OSKeep st OS s (L.wr s b 0#u64) :=
    OSKeep.of_in J.ent.os (writesIn_wr hal) fun x hx b' _ h1 h2 hF => vr.os b' (hF ▸ vsr) ⟨x, hx, h1, h2⟩
  have tw : ∀ t ∈ Z.T, ∀ K : U64, 3664 ≤ K.val → K.val + 8 ≤ 4096 → K.val % 8 = 0 →
      L.mem (L.wr s b 0#u64) (wa t K) = L.mem s (wa t K) := fun t ht K k1 k2 k3 => by
    have hta := J.sr.core.tcbs t ht
    have hv : (wa t K).val = t.val + K.val := field_val hta (K := K) (by omega)
    have hH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    obtain ⟨Qb, Rb, qq⟩ := J.ent.bxi.1
    have off := (qq.omega _ om).2.1 t hH
    exact L.mem_wr_ne hal (field_aligned (K := K) hta (by omega) k3) (by omega)
  refine h.keepA J.vcRun sub osk (L.ksb_wr _ _ _) ?_ (fun t ht => tw t ht _ (by simp) (by simp) (by simp))
    (fun t ht => tw t ht 3672#u64 (by simp) (by simp) (by simp)) ?_ dp ?_
  · intro v hv o ho h8
    have hH := arm.vh v hv
    have hfit := J.ent.heap.fits v _ hH
    have hal' := J.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal'
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    exact L.mem_wr_ne hal (show _ % 8 = 0 by rw [ev]; omega)
      (fun e => vr.vc b vsr ⟨v, hv, o, ho, h8, UScalar.eq_of_val_eq e⟩)
  · intro v _ x e
    rcases HS.kh (specPtr v) with e' | ⟨_, a2, -, e2, -, n2⟩
    · rw [← e']; exact e
    · rw [e] at e2
      have e3 := Option.some.inj e2
      injection e3 with e4
      exact absurd e4.symm (n2 x)
  · intro ag
    refine ag.stepA (fun _ lv => lv.keepA fun u hu => osk.capA hu) (fun b' al lv => ?_)
      (by rw [HS.eq])
    obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := lv
    have hub : b' ∈ Ub := frub u hu ptr size rights x1 x2 x3 x4 hc bits hbits b' al h1 h2
    exact L.mem_wr_ne hal al (fun e => vr.ub b vsr (by rw [UScalar.eq_of_val_eq e]; exact hub))

/-- **`Std6A` carried across a step**, given the typed slots are `OS` slots (the finalisers' export). -/
@[reducible] def Std6KeepA (st : machine.Store S) [LawfulStore st] (Z : XSetsA) (H : Heap) (OS : Set U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (s : S) (σ : Fl4SpecA64.State Unit) (s' : S) (σ' : Fl4SpecA64.State Unit) :
    Prop :=
  ∀ {Ag : Set U64}, (∀ y, IsSlotA Z.th y → y ∈ OS) → Std6GA st Ag Z H OS Bf s σ → Std6GA st Ag Z H OS Bf s' σ'

/-- **A loop state back at `JStage3A`** (module docstring). -/
theorem DelXA6G.toStage3A {R7 : Set U64 → JSlotA S}
    (h : DelXA6G st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m (J5A st) (J7LA st R7) s a σ G)
    (sysl : SysL st H Z.Cs OS ia ie s) (symL : SymL st H Z.Cs s) (sv : SchedValidA σ) :
    ∃ (Q : U64 → U64 → List U64) (R : U64 → List U64) (hw : HwRootA) (Ac : Set U64)
      (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64),
      JStage3A st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
        (J5A st) (J7A st R7) s a σ m := by
  obtain ⟨⟨Q, R, hw, Ac, Bf, stack, J, X⟩, -, -, -, -, fx⟩ := h
  have J' : JStage3TA st AR { Z with G := G, Q := Q, R := R, hw := hw } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n
      (J5A st) (J7A st R7) s a σ m := { J with j7 := J7LA.toA J.j7 sysl.userOffFr }
  exact ⟨Q, R, hw, Ac, Bf, stack, J'.toJA sysl X.vcSym1 X.vcSym2 X.heapWin X.coresAll fx.ptCapIn symL fx.fhOK fx.vfh
    X.zwf sv X.utWin X.devWin X.vcBack X.runBack X.vcSnap X.vcOS X.userFr X.frTh X.bfSpec⟩

end

end

end Fl4ProofsA64.P3
