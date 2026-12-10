/-
P4 (DESIGN.md §9), confidentiality **C7-A3, stage S2a-2: `makePool`** (l4v `perform_asid_control_invocation_reads_respects`).

Reusable interface for E2b: `MemRw` (a machine operation that only rewrites the memory by a function that respects agreement on any set of
addresses), `freeMemory_memRw`, `doMachineOp_memRw_rr`; `detype_same` (both runs delete the same set of objects), `deleteObjects_rr`. These need no premises.
`performAsidControlInvocation_rr` needs the parent slot, destination slot and frame readable, one label for the two slots, and `CdtLab` (from
`CdtLab.ofPas`); no premise on the ASID range or the old table. No [J]/[P]/[W]. No concrete witness in this file.
-/
import Fl4ProofsA64.P4.ConfArchPgMap
import Fl4ProofsA64.P4.AcUtMach
import Fl4ProofsA64.P4.AcUtReset1
import Fl4ProofsA64.P4.AcVsMake
import Fl4ProofsA64.P4.ConfArchAsidPool
import Fl4ProofsA64.P4.ConfInvUntyped
import Fl4ProofsA64.P4.ConfInvCapInsert

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif
open Classical

noncomputable section

variable {L : Type}

/-- A machine operation that only rewrites the memory, by a function `F` that respects agreement on any set of addresses. -/
def MemRw (m : MachineMonad Unit) : Prop := ∃ F : (Word → Word8) → (Word → Word8),
  (∀ (P : Word → Prop) (m1 m2 : Word → Word8), (∀ a, P a → m1 a = m2 a) → ∀ a, P a → F m1 a = F m2 a) ∧
  ∀ (ms : MachineState) (x : Unit × MachineState), x ∈ (m ms).1 → x.2 = { ms with underlyingMemory := F ms.underlyingMemory }

theorem MemRw.bind {m n : MachineMonad Unit} (hm : MemRw m) (hn : MemRw n) : MemRw (m >>= fun _ => n) := by
  obtain ⟨F, cF, eF⟩ := hm
  obtain ⟨G, cG, eG⟩ := hn
  refine ⟨fun mem => G (F mem), fun P m1 m2 h a ha => cG P _ _ (fun b hb => cF P m1 m2 h b hb) a ha, fun ms x hx => ?_⟩
  obtain ⟨y, hy, h2⟩ := nbind_mem hx
  rw [eG y.2 x h2, eF ms y hy]

theorem MemRw.pure : MemRw (NonDet.pure () : MachineMonad Unit) :=
  ⟨id, fun _ _ _ h a ha => h a ha, fun ms x hx => by
    have e : x = ((), ms) := hx
    rw [e]; rfl⟩

theorem foldl_agree (P : Word → Prop) (g : Int → Word) (v : Int → Word8) :
    ∀ (l : List Int) (m1 m2 : Word → Word8), (∀ a, P a → m1 a = m2 a) →
      ∀ a, P a → l.foldl (fun m i => Function.update m (g i) (v i)) m1 a = l.foldl (fun m i => Function.update m (g i) (v i)) m2 a := by
  intro l
  induction l with
  | nil => intro m1 m2 h a ha; exact h a ha
  | cons i l ih =>
    intro m1 m2 h a ha
    refine ih _ _ (fun b hb => ?_) a ha
    by_cases e : b = g i
    · subst e; simp
    · simp [Function.update_of_ne e, h b hb]

theorem storeWord_memRw (p w : Word) : MemRw (storeWord p w) := by
  refine ⟨fun m => (intUpto 0 7).foldl (fun m i => Function.update m (p + BitVec.ofInt 64 i) ((wordRsplit w : List Word8).getD (7 - i.toNat) 0)) m,
    fun P m1 m2 h a ha => foldl_agree P (fun i => p + BitVec.ofInt 64 i) (fun i => (wordRsplit w : List Word8).getD (7 - i.toNat) 0) _ m1 m2 h a ha,
    fun ms x hx => ?_⟩
  unfold storeWord at hx
  obtain ⟨y, hy, h2⟩ := nbind_mem hx
  have e1 : y = ((), ms) := hy.2
  subst e1
  have e : x = _ := h2
  rw [e]

theorem mapMx_memRw {ι : Type} (f : ι → MachineMonad Unit) (h : ∀ i, MemRw (f i)) : ∀ l : List ι, MemRw (NonDet.mapMx f l)
  | [] => by
    have e : (NonDet.mapMx f ([] : List ι) : MachineMonad Unit) = NonDet.pure () := rfl
    rw [e]; exact MemRw.pure
  | i :: l => by
    have e : (NonDet.mapMx f (i :: l) : MachineMonad Unit) = (f i >>= fun _ => NonDet.mapMx f l) := rfl
    rw [e]; exact MemRw.bind (h i) (mapMx_memRw f h l)

theorem freeMemory_memRw (ptr : Word) (bits : Nat) : MemRw (freeMemory ptr bits) :=
  mapMx_memRw _ (fun p => storeWord_memRw p 0) _

/-- The state with its memory rewritten by `F`. -/
abbrev memSet (F : (Word → Word8) → (Word → Word8)) (s : State DetExt) : State DetExt :=
  { s with machineState := { s.machineState with underlyingMemory := F s.machineState.underlyingMemory } }

theorem StatesEquivFor.memRw {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) {F : (Word → Word8) → (Word → Word8)}
    (cF : ∀ (P : Word → Prop) (m1 m2 : Word → Word8), (∀ a, P a → m1 a = m2 a) → ∀ a, P a → F m1 a = F m2 a) :
    StatesEquivFor P Q R S (memSet F s) (memSet F t) :=
  { h with
    kheap := h.kheap
    machine := ⟨fun a ha => cF P _ _ h.machine.1 a ha, h.machine.2⟩
    asids := h.asids
    hyp := h.hyp
    fpu := h.fpu }

/-- A machine operation that only rewrites the memory respects the equivalences. -/
theorem doMachineOp_memRw_rr (aag : PASA L) (l : L) {m : MachineMonad Unit} (hm : MemRw m) :
    ReadsRespects aag l (fun _ : State DetExt => True) (doMachineOp m : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  obtain ⟨F, cF, eF⟩ := hm
  obtain ⟨ms, hs, hz⟩ := doMachineOp_mem hx
  obtain ⟨ms', hs', hz'⟩ := doMachineOp_mem hy
  have e1 : ms = { s.machineState with underlyingMemory := F s.machineState.underlyingMemory } := eF _ _ hz
  have e2 : ms' = { t.machineState with underlyingMemory := F t.machineState.underlyingMemory } := eF _ _ hz'
  refine ⟨rfl, ?_⟩
  rw [hs, hs', e1, e2]
  exact ⟨{ hI with states := fun d hd => StatesEquivFor.memRw (hI.states d hd) cF },
    fun hc => StatesEquivFor.memRw (hA hc) cF⟩

/-- Both runs delete the same set of objects: every equivalence is kept, whatever the set. -/
theorem detype_same {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (D : Set ObjRef) : StatesEquivFor P Q R S (detype D s) (detype D t) :=
  { h with
    kheap := fun x hx => by
      show (if x ∈ D then none else s.kheap x) = (if x ∈ D then none else t.kheap x)
      by_cases e : x ∈ D
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]; exact h.kheap x hx
    machine := h.machine
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q ∈ D
      · have hn : ∀ σ : State DetExt, asidPoolOf (detype D σ) q = none := fun σ => by simp [asidPoolOf, detype, e]
        rw [hn, hn]
        exact ⟨Iff.rfl, fun _ _ hx _ => by cases hx⟩
      · have hn : ∀ σ : State DetExt, asidPoolOf (detype D σ) q = asidPoolOf σ q := fun σ => by simp [asidPoolOf, detype, e]
        rw [hn, hn]; exact ⟨h3, h4⟩
    hyp := fun x hx => by
      obtain ⟨a, b, c⟩ := h.hyp x hx
      refine ⟨a, b, ?_⟩
      by_cases e : x ∈ D
      · have hn : ∀ σ : State DetExt, vcpuAt (detype D σ) x = none := fun σ => by simp [vcpuAt, detype, e]
        unfold hwVcpuOf
        rw [hn, hn]
        rfl
      · have hn : ∀ σ : State DetExt, hwVcpuOf (detype D σ) x = hwVcpuOf σ x := fun σ => by simp [hwVcpuOf, vcpuAt, detype, e]
        rw [hn, hn]; exact c
    fpu := h.fpu }

/-- **`deleteObjects`** (l4v `delete_objects_reads_respects`): no premise on the region. -/
theorem deleteObjects_rr (aag : PASA L) (l : L) (ptr : Word) (bits : Nat) :
    ReadsRespects aag l (fun _ : State DetExt => True) (deleteObjects ptr bits : SMonad DetExt Unit) := by
  intro s t hI hA _ _ x hx y hy
  unfold deleteObjects at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨-, a, b⟩ := doMachineOp_memRw_rr aag l (freeMemory_memRw ptr bits) s t hI hA trivial trivial y1 hy1 z1 hz1
  have e : x = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} y1.2) := h1
  have f : y = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} z1.2) := g1
  refine ⟨by rw [e, f], ?_⟩
  rw [e, f]
  exact ⟨{ a with states := fun d hd => detype_same (a.states d hd) _ }, fun hc => detype_same (b hc) _⟩

/-- The state after linking the pool at `p` into slot `hb` of the global ASID table. -/
abbrev tblSet (hb : AsidHighIndex) (p : ObjRef) (s : State DetExt) : State DetExt :=
  { s with archState := { s.archState with armAsidTable := Function.update s.archState.armAsidTable hb (some p) } }

/-- Both runs link the same pool object at the same table slot: every equivalence is kept. -/
theorem StatesEquivFor.tblSet {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {s t : State DetExt}
    (h : StatesEquivFor P Q R S s t) (hb : AsidHighIndex) {p : ObjRef} (hk : s.kheap p = t.kheap p) :
    StatesEquivFor P Q R S (tblSet hb p s) (tblSet hb p t) :=
  { h with
    kheap := h.kheap
    machine := h.machine
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      show Function.update s.archState.armAsidTable hb (some p) (asidHighBitsOf a) =
          Function.update t.archState.armAsidTable hb (some p) (asidHighBitsOf a) ∧
        ∀ q, Function.update s.archState.armAsidTable hb (some p) (asidHighBitsOf a) = some q →
          ((∃ f, asidPoolOf s q = some f) ↔ (∃ f, asidPoolOf t q = some f)) ∧
          ∀ f f', asidPoolOf s q = some f → asidPoolOf t q = some f' → f (asidLowBitsOf a) = f' (asidLowBitsOf a)
      by_cases e : asidHighBitsOf a = hb
      · rw [e, Function.update_self, Function.update_self]
        refine ⟨rfl, fun q hq => ?_⟩
        obtain rfl := Option.some.inj hq
        have ep : asidPoolOf s p = asidPoolOf t p := by unfold asidPoolOf; rw [hk]
        rw [ep]
        exact ⟨Iff.rfl, fun f f' hf hf' => by rw [hf] at hf'; cases hf'; rfl⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e]; exact ⟨h1, h2⟩
    hyp := h.hyp
    fpu := h.fpu }

/-- **`performAsidControlInvocation`** (`makePool`) respects `ReadsEquiv`: the parent slot, the destination slot and the new frame are
readable, the two slots carry one label and CDT edges join one label (`CdtLab`). No premise on the old ASID table. -/
theorem performAsidControlInvocation_rr (aag : PASA L) (l : L) (frame : ObjRef) (slot parent : CslotPtr) (base : Asid) :
    ReadsRespects aag l (fun σ : State DetExt => aag.canRead parent.1 ∧ aag.canRead slot.1 ∧ aag.canRead frame ∧
        aag.objAbs parent.1 = aag.objAbs slot.1 ∧ CdtLab aag σ)
      (performAsidControlInvocation (.makePool frame slot parent base) : SMonad DetExt Unit) := by
  obtain ⟨pp, pc⟩ := parent
  intro s t hI hA hs ht x hx y hy
  obtain ⟨hp, hsl, hfr, hlab, cs⟩ := hs
  have ct : CdtLab aag t := ht.2.2.2.2
  unfold performAsidControlInvocation at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨-, I1, A1⟩ := deleteObjects_rr aag l frame pageBits s t hI hA trivial trivial y1 hy1 z1 hz1
  obtain ⟨ms, e1⟩ := deleteObjects_mem hy1
  obtain ⟨ms', f1⟩ := deleteObjects_mem hz1
  have c1 : y1.2.cdt = s.cdt := by rw [e1]; rfl
  have d1 : z1.2.cdt = t.cdt := by rw [f1]; rfl
  obtain ⟨⟨pcap, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨⟨pcap', t2⟩, hz2, g2⟩ := bind_mem g1
  obtain ⟨hc, es2, et2⟩ := getCap_pair I1 A1 (slot := (pp, pc)) hp hy2 hz2
  dsimp only at hc es2 et2
  subst hc es2 et2
  obtain ⟨⟨u3, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨⟨v3, t3⟩, hz3, g3⟩ := bind_mem g2
  obtain ⟨I3, A3⟩ := setCap_rr aag l I1 A1 hp hy3 hz3
  obtain ⟨c3, -⟩ := setCap_cdt hy3
  obtain ⟨d3, -⟩ := setCap_cdt hz3
  obtain ⟨⟨r4, s4⟩, hy4, h4⟩ := bind_mem h3
  obtain ⟨⟨r4', t4⟩, hz4, g4⟩ := bind_mem g3
  have hty : (ApiObjectType.archObject .asidPoolObj) ≠ .untyped := by intro h; cases h
  have hpt : ptrsOf frame 1 0 (.archObject .asidPoolObj) = [frame] := by simp [ptrsOf, ptrAdd, List.range_succ]
  have e4 : s4 = updK s3 frame (.archObj (.asidPool fun _ => none)) := by
    obtain ⟨-, hr⟩ := retypeRegion_mem hy4
    rcases hr with ⟨hu, -⟩ | ⟨-, e⟩
    · exact absurd hu hty
    · dsimp only at e; rw [e, hpt]; rfl
  have f4 : t4 = updK t3 frame (.archObj (.asidPool fun _ => none)) := by
    obtain ⟨-, hr⟩ := retypeRegion_mem hz4
    rcases hr with ⟨hu, -⟩ | ⟨-, e⟩
    · exact absurd hu hty
    · dsimp only at e; rw [e, hpt]; rfl
  have I4 : ReadsEquiv aag s4 t4 := by rw [e4, f4]; exact I3.write_same_pool _ _
  have A4 : AffectsEquiv aag l s4 t4 := by rw [e4, f4]; exact A3.write_same_pool _ _
  have c4 : s4.cdt = s.cdt := by rw [e4]; exact c3.trans c1
  have d4 : t4.cdt = t.cdt := by rw [f4]; exact d3.trans d1
  have cs4 : CdtLab aag s4 := fun a p h => cs a p (by rw [← c4]; exact h)
  have ct4 : CdtLab aag t4 := fun a p h => ct a p (by rw [← d4]; exact h)
  obtain ⟨⟨u5, s5⟩, hy5, h5⟩ := bind_mem h4
  obtain ⟨⟨v5, t5⟩, hz5, g5⟩ := bind_mem g4
  obtain ⟨I5, A5⟩ := capInsert_rrD aag l I4 A4 (src := (pp, pc)) (dest := slot) hp hsl hlab
    (fun p h => cs4 _ p h) (fun p h => cs4 _ p h) (fun p h => ct4 _ p h) (fun p h => ct4 _ p h) hy5 hz5
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  obtain ⟨z6, hz6, g6⟩ := bind_mem g5
  obtain ⟨-, e6⟩ := vsAssert_mem hy6
  obtain ⟨-, f6⟩ := vsAssert_mem hz6
  subst e6 f6
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  obtain ⟨z7, hz7, g7⟩ := bind_mem g6
  have e7 : y7 = (asidTable s5, s5) := hy7
  have f7 : z7 = (asidTable t5, t5) := hz7
  subst e7 f7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  obtain ⟨z8, hz8, g8⟩ := bind_mem g7
  have e8 := pure_mem hy8
  have f8 := pure_mem hz8
  subst e8 f8
  have ex : x = ((), tblSet (asidHighBitsOf base) frame s5) := h8
  have ey : y = ((), tblSet (asidHighBitsOf base) frame t5) := g8
  have hk : s5.kheap frame = t5.kheap frame := kheap_eq_of_obs I5 A5 (Or.inl hfr)
  refine ⟨by rw [ex, ey], ?_⟩
  rw [ex, ey]
  exact ⟨{ I5 with states := fun d hd => StatesEquivFor.tblSet (I5.states d hd) _ hk },
    fun hc => StatesEquivFor.tblSet (A5 hc) _ hk⟩
