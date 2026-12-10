/-
P4 (DESIGN.md §9), confidentiality **C7-A2 Stage 2a: the memory and chunk steps of `resetUntypedCap`** (l4v `reset_untyped_cap_reads_respects`), without `deleteObjects`.

* `clearMemory_rr`: both runs zero the same addresses: no premise.
* `archPostResetUntyped_rr`: the barriers write only `machineStateRest`: no premise.
* `resetChunks_rr`: the chunk loop (clear, `setCap`, preemption point), both runs preempted at the same chunk; premises: the untyped cap's slot and the current scheduling context are readable.

`deleteObjects` and the assembly of `resetUntypedCap` are not here. No [J]/[P]/[W].
-/
import Fl4ProofsA64.P4.ConfMem
import Fl4ProofsA64.P4.ConfSchedArch
import Fl4ProofsA64.P4.ConfInvPreempt
import Fl4ProofsA64.P4.AcUtMem
import Fl4ProofsA64.P4.AcUtKeep
import Fl4ProofsA64.P4.ConfCapInsert
import Fl4ProofsA64.P4.ConfHandleInv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3
open Classical

noncomputable section

variable {L : Type}

/-- A memory transformer that writes fixed bytes at fixed addresses. -/
def Ovw (F : (Word → Word8) → (Word → Word8)) : Prop := ∃ (W : Word → Prop) (v : Word → Word8), ∀ m a, F m a = if W a then v a else m a

theorem Ovw.foldl {ι : Type} (g : (Word → Word8) → ι → (Word → Word8)) (hg : ∀ i, Ovw (fun m => g m i)) : ∀ l : List ι, Ovw (fun m => l.foldl g m)
  | [] => ⟨fun _ => False, fun _ => 0, fun m a => by simp⟩
  | i :: l => by
    obtain ⟨W1, v1, h1⟩ := hg i
    obtain ⟨W2, v2, h2⟩ := Ovw.foldl g hg l
    refine ⟨fun a => W1 a ∨ W2 a, fun a => if W2 a then v2 a else v1 a, fun m a => ?_⟩
    show l.foldl g (g m i) a = _
    have e2 : l.foldl g (g m i) a = if W2 a then v2 a else g m i a := h2 (g m i) a
    have e1 : g m i a = if W1 a then v1 a else m a := h1 m a
    rw [e2, e1]
    by_cases c2 : W2 a <;> by_cases c1 : W1 a <;> simp [c1, c2]

/-- The bytes `storeWord p w` writes. -/
def storeB (p w : Word) (m : Word → Word8) : Word → Word8 :=
  (intUpto 0 7).foldl (fun m i => Function.update m (p + BitVec.ofInt 64 i) ((wordRsplit w : List Word8).getD (7 - i.toNat) 0)) m

theorem Ovw.storeB (p w : Word) : Ovw (storeB p w) :=
  Ovw.foldl _ (fun i => ⟨fun a => a = p + BitVec.ofInt 64 i, fun _ => (wordRsplit w : List Word8).getD (7 - i.toNat) 0, fun m a => by
    by_cases h : a = p + BitVec.ofInt 64 i <;> simp [Function.update_apply, h]⟩) _

theorem mapMx_storeWord_eq : ∀ (l : List Word) {ms ms' : MachineState} {a : Unit},
    (a, ms') ∈ ((NonDet.mapMx (fun p => storeWord p 0) l : NonDet MachineState Unit) ms).1 →
    ms' = { ms with underlyingMemory := l.foldl (fun m p => storeB p 0 m) ms.underlyingMemory }
  | [], ms, ms', a, h => (Prod.mk.inj (show (a, ms') = ((), ms) from h)).2
  | p :: l, ms, ms', a, h => by
    obtain ⟨⟨u1, ms1⟩, hy1, h1⟩ := nbind_mem (m := storeWord p 0) (f := fun _ => NonDet.mapMx (fun p => storeWord p 0) l) h
    unfold storeWord at hy1
    obtain ⟨y1, hy2, h2⟩ := nbind_mem hy1
    have e1 : y1 = ((), ms) := hy2.2
    subst e1
    have e2 : ms1 = { ms with underlyingMemory := storeB p 0 ms.underlyingMemory } := (Prod.mk.inj (show (u1, ms1) = _ from h2)).2
    rw [mapMx_storeWord_eq l h1, e2]
    rfl

/-- **`clearMemory`** in two runs: the same bytes at the same addresses. -/
theorem clearMemory_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (ptr : Word) (n : Nat)
    {x y : Unit × State DetExt} (hx : x ∈ ((doMachineOp (clearMemory ptr n) : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((doMachineOp (clearMemory ptr n) : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  obtain ⟨ms, hs, hz⟩ := doMachineOp_mem hx
  obtain ⟨ms', hs', hz'⟩ := doMachineOp_mem hy
  unfold clearMemory at hz hz'
  obtain ⟨W, v, hF⟩ := Ovw.foldl (fun m p => storeB p 0 m) (fun p => Ovw.storeB p 0) (uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + BitVec.ofNat 64 n - 1))
  have key : ∀ (σ : State DetExt) (m : MachineState),
      m = { σ.machineState with underlyingMemory := (uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + BitVec.ofNat 64 n - 1)).foldl (fun m p => storeB p 0 m) σ.machineState.underlyingMemory } →
      { σ with machineState := m } = memUpd σ W v := fun σ m e => by
    have h' : (uptoEnumStep ptr (ptr + BitVec.ofNat 64 wordSize) (ptr + BitVec.ofNat 64 n - 1)).foldl (fun m p => storeB p 0 m) σ.machineState.underlyingMemory =
        fun a => if W a then v a else σ.machineState.underlyingMemory a := funext (hF σ.machineState.underlyingMemory)
    rw [e, h']
    rfl
  rw [hs, hs', key s ms (mapMx_storeWord_eq _ hz), key t ms' (mapMx_storeWord_eq _ hz')]
  exact ⟨hI.memUpd_same W v, hA.memUpd_same W v⟩

theorem lift_seq_rest {m n : MachineMonad Unit} (hm : ∀ ms a ms', (a, ms') ∈ (m ms).1 → ∃ r, ms' = { ms with machineStateRest := r })
    (hn : ∀ ms a ms', (a, ms') ∈ (n ms).1 → ∃ r, ms' = { ms with machineStateRest := r }) :
    ∀ ms a ms', (a, ms') ∈ ((m >>= fun _ => n) ms).1 → ∃ r, ms' = { ms with machineStateRest := r } := fun ms a ms' h => by
  obtain ⟨y, hy, h2⟩ := nbind_mem h
  obtain ⟨r1, e1⟩ := hm ms y.1 y.2 hy
  obtain ⟨r2, e2⟩ := hn y.2 a ms' h2
  exact ⟨r2, by rw [e2, e1]⟩

/-- **`archPostResetUntyped`** in two runs: only the unobserved rest of the machine state changes. -/
theorem archPostResetUntyped_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (dev : Bool) (sz : Nat)
    {x y : Unit × State DetExt} (hx : x ∈ ((archPostResetUntyped dev sz : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((archPostResetUntyped dev sz : SMonad DetExt Unit) t).1) : ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2 := by
  have L1 : ∀ f ms a ms', (a, ms') ∈ (machineOpLift f ms).1 → ∃ r, ms' = { ms with machineStateRest := r } := fun f _ _ _ h => machineOpLift_rest f h
  have hr : ∀ ms a ms', (a, ms') ∈ ((do dsb; invalidate_I_PoU; dsb; isb : MachineMonad Unit) ms).1 → ∃ r, ms' = { ms with machineStateRest := r } :=
    lift_seq_rest (L1 _) (lift_seq_rest (L1 _) (lift_seq_rest (L1 _) (L1 _)))
  unfold archPostResetUntyped NonDet.when at hx hy
  split at hx
  · rw [if_pos ‹_›] at hy
    obtain ⟨ms, hs, hz⟩ := doMachineOp_mem hx
    obtain ⟨ms', hs', hz'⟩ := doMachineOp_mem hy
    obtain ⟨r, er⟩ := hr _ _ _ hz
    obtain ⟨r', er'⟩ := hr _ _ _ hz'
    rw [hs, hs', er, er']
    exact ⟨hI.restSet r r', hA.restSet r r'⟩
  · rw [if_neg ‹_›] at hy
    obtain rfl := pure_mem hx
    obtain rfl := pure_mem hy
    exact ⟨hI, hA⟩

theorem preemptionPoint_curSc (sc : ObjRef) : KVE (fun σ : State DetExt => σ.curSc = sc) (preemptionPoint : PMonad DetExt Unit) := by
  have ext : ∀ eop, KV (fun σ : State DetExt => σ.curSc = sc) (doExtendedOp eop : SMonad DetExt Unit) := fun eop s hs x hx => by
    obtain ⟨e, rfl⟩ := doExtendedOp_mem hx
    exact hs
  have mop : ∀ {α : Type} (m : NonDet MachineState α), KV (fun σ : State DetExt => σ.curSc = sc) (doMachineOp m : SMonad DetExt α) := fun m s hs x hx => by
    obtain ⟨ms, e, -⟩ := doMachineOp_mem hx
    rw [e]; exact hs
  have uts : KV (fun σ : State DetExt => σ.curSc = sc) (updateTimeStamp : SMonad DetExt Unit) := fun s hs x hx => by
    rw [uts_mem hx]; exact hs
  unfold preemptionPoint
  refine KVE.bind (KVE.liftE (ext _)) fun _ => ?_
  unfold Fl4SpecA64.orChoiceE
  refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
  exact KVE.bind (KVE.liftE (ext _)) fun _ => KVE.bind (KVE.liftE uts) fun _ => KVE.bind (KVE.liftE (mop _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.whenE _ fun _ => KVE.throwError _

/-- **The chunk loop of `resetUntypedCap`** (any chunk list, any per-chunk address and free index). -/
theorem resetChunks_rr (aag : PASA L) (l : L) {slot : CslotPtr} (hslot : aag.canRead slot.1) (addr : Nat → Word) (len : Nat) (cap : Nat → Cap) :
    ∀ (is : List Nat) {s t : State DetExt}, ReadsEquiv aag s t → AffectsEquiv aag l s t → aag.canRead s.curSc →
    ∀ x ∈ ((NonDetE.mapMEx (fun i => do
        NonDetE.liftE (doMachineOp (clearMemory (addr i) len))
        NonDetE.liftE (setCap (cap i) slot)
        preemptionPoint) is : PMonad DetExt Unit) s).1,
    ∀ y ∈ ((NonDetE.mapMEx (fun i => do
        NonDetE.liftE (doMachineOp (clearMemory (addr i) len))
        NonDetE.liftE (setCap (cap i) slot)
        preemptionPoint) is : PMonad DetExt Unit) t).1,
      x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2
  | [], s, t, hI, hA, _, x, hx, y, hy => by
    unfold NonDetE.mapMEx at hx hy
    obtain rfl := returnOkE_mem hx
    obtain rfl := returnOkE_mem hy
    exact ⟨rfl, hI, hA⟩
  | i :: is, s, t, hI, hA, hc, x, hx, y, hy => by
    unfold NonDetE.mapMEx at hx hy
    refine err_bind aag l (fun x hx y hy => ?_) (fun _ s1 t1 h1 _ hI1 hA1 x hx y hy =>
      resetChunks_rr aag l hslot addr len cap is hI1 hA1 ?_ x hx y hy) x hx y hy
    · refine err_bind aag l (fun x hx y hy => ?_) (fun _ s1 t1 h1 _ hI1 hA1 x hx y hy => ?_) x hx y hy
      · obtain ⟨a, s', h, rfl⟩ := liftE_mem hx
        obtain ⟨b, t', h', rfl⟩ := liftE_mem hy
        exact ⟨rfl, clearMemory_rr aag l hI hA _ _ h h'⟩
      · refine err_bind aag l (fun x hx y hy => ?_) (fun _ s2 t2 h2 _ hI2 hA2 x hx y hy => ?_) x hx y hy
        · obtain ⟨a, s', h, rfl⟩ := liftE_mem hx
          obtain ⟨b, t', h', rfl⟩ := liftE_mem hy
          exact ⟨rfl, setCap_rr aag l hI1 hA1 hslot h h'⟩
        · refine preemptionPoint_rr aag l hI2 hA2 ?_ hx hy
          obtain ⟨ms, e1, -⟩ := doMachineOp_mem (liftE_okD h1)
          obtain ⟨_, _, -, -, e2⟩ := setCap_mem (liftE_okD h2)
          refine (congrArg (fun z => aag.canRead z.2.curSc) e2).mpr ?_
          exact (congrArg (fun z : State DetExt => aag.canRead z.curSc) e1).mpr hc
    · rcases bindE_mem h1 with ⟨_, s2, g1, h2⟩ | ⟨e, s2, -, g⟩
      swap
      · cases (Prod.mk.inj g).1
      rcases bindE_mem h2 with ⟨_, s3, g2, g3⟩ | ⟨e, s3, -, g⟩
      swap
      · cases (Prod.mk.inj g).1
      obtain ⟨ms, e1, -⟩ := doMachineOp_mem (liftE_okD g1)
      obtain ⟨_, _, -, -, e2⟩ := setCap_mem (liftE_okD g2)
      have c3 : s3.curSc = s.curSc := (congrArg (fun z => z.2.curSc) e2).trans (congrArg (fun z : State DetExt => z.curSc) e1)
      rw [show s1.curSc = s.curSc from preemptionPoint_curSc s.curSc s3 c3 _ g3]
      exact hc

end

end Fl4ProofsA64.P4
