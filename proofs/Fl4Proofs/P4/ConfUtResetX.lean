/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, `resetUntypedCap`** (l4v `reset_untyped_cap_reads_respects`; port of the AArch64
`ConfInvUntypedReset` and `ConfInvUntypedResetTop`, the `resetUntypedCap_rr` part).

* `detype_same`, `deleteObjects_rr`: both runs delete the same set of objects, no premise on the region.
* `archPostResetUntyped_rr`: nothing to do on x86.
* `resetChunks_rr`: the chunk loop (clear, `setCap`, preemption point), both runs preempted at the same chunk.
* `resetUntypedCap_rr`: the assembly.
Premises: the untyped cap's slot and the current scheduling context are readable (`canRead`). No [J]/[W].
-/
import Fl4Proofs.P4.ConfUtRetypeX
import Fl4Proofs.P4.ConfUtMemX
import Fl4Proofs.P4.ConfPreemptX2
import Fl4Proofs.P4.ConfHoareX
import Fl4Proofs.P4.AcUtReset2
import Fl4Proofs.P4.AcUtKeep

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem StatesEquivForX.detype_same {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (D : Set ObjRef) :
    StatesEquivForX P Q R S T (detype D s) (detype D t) :=
  { h with
    kheap := fun x hx => by
      show (if x ∈ D then none else s.kheap x) = (if x ∈ D then none else t.kheap x)
      by_cases e : x ∈ D
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e]; exact h.kheap x hx
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun p hp => ?_⟩
      obtain ⟨h3, h4⟩ := h2 p hp
      by_cases e : p ∈ D
      · have hn : ∀ σ : State DetExt, asidPoolOfX (detype D σ) p = none := fun σ => by simp [asidPoolOfX, detype, e]
        rw [hn, hn]
        exact ⟨Iff.rfl, fun _ _ hx _ => by cases hx⟩
      · have hn : ∀ σ : State DetExt, asidPoolOfX (detype D σ) p = asidPoolOfX σ p := fun σ => by simp [asidPoolOfX, detype, e]
        rw [hn, hn]; exact ⟨h3, h4⟩ }

/-- **`deleteObjects`** (l4v `delete_objects_reads_respects`): no premise on the region. -/
theorem deleteObjects_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (ptr : Word) (bits : Nat) {x y : Unit × State DetExt} (hx : x ∈ ((deleteObjects ptr bits : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((deleteObjects ptr bits : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold deleteObjects at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  obtain ⟨z1, hz1, g1⟩ := bind_mem hy
  obtain ⟨a, b⟩ := freeMemory_rr hI hA ptr bits hy1 hz1
  have e : x = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} y1.2) := h1
  have f : y = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} z1.2) := g1
  rw [e, f]
  exact ⟨{ a with states := fun d hd => (a.states d hd).detype_same _ }, fun hc => (b hc).detype_same _⟩

theorem deleteObjects_curSc {ptr : Word} {bits : Nat} {σ : State DetExt} {x : Unit × State DetExt}
    (h : x ∈ ((deleteObjects ptr bits : SMonad DetExt Unit) σ).1) : x.2.curSc = σ.curSc := by
  unfold deleteObjects at h
  obtain ⟨y, hy, h1⟩ := bind_mem h
  obtain ⟨ms, e1, -⟩ := doMachineOp_mem hy
  have e : x = ((), detype {x | ptr ≤ x ∧ x ≤ ptr + 2 ^ bits - 1} y.2) := h1
  have e2 : y.2.curSc = σ.curSc := by rw [e1]
  rw [e]
  exact e2

/-- **`archPostResetUntyped`** on x86 is `return ()`. -/
theorem archPostResetUntyped_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (dev : Bool) (sz : Nat) {x y : Unit × State DetExt} (hx : x ∈ ((archPostResetUntyped dev sz : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((archPostResetUntyped dev sz : SMonad DetExt Unit) t).1) : ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold archPostResetUntyped at hx hy
  obtain rfl := pure_mem hx
  obtain rfl := pure_mem hy
  exact ⟨hI, hA⟩

theorem preemptionPoint_curSc (sc : ObjRef) : KVE (fun σ : State DetExt => σ.curSc = sc) (preemptionPoint : PMonad DetExt Unit) := by
  have ext : ∀ eop, KV (fun σ : State DetExt => σ.curSc = sc) (doExtendedOp eop : SMonad DetExt Unit) := fun eop s hs x hx => by
    obtain ⟨e, rfl⟩ := doExtendedOp_mem hx
    exact hs
  have mop : ∀ {α : Type} (m : NonDet MachineState α), KV (fun σ : State DetExt => σ.curSc = sc) (doMachineOp m : SMonad DetExt α) :=
    fun m s hs x hx => by
      obtain ⟨ms, e, -⟩ := doMachineOp_mem hx
      rw [e]; exact hs
  have uts : KV (fun σ : State DetExt => σ.curSc = sc) (updateTimeStamp : SMonad DetExt Unit) := fun s hs x hx => by
    rw [uts_mem hx]; exact hs
  unfold preemptionPoint
  refine KVE.bind (KVE.liftE (ext _)) fun _ => ?_
  unfold Fl4Spec.orChoiceE
  refine KVE.bind (KVE.liftE (KV.gets' id)) fun _ => KVE.bind (KVE.liftE (KV.selectF' _)) fun p => ?_
  obtain ⟨rv, _⟩ := p
  refine KVE.ite rv (fun _ => ?_) (fun _ => KVE.returnOk _)
  exact KVE.bind (KVE.liftE (ext _)) fun _ => KVE.bind (KVE.liftE uts) fun _ => KVE.bind (KVE.liftE (mop _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.gets' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.bind (KVE.liftE (KV.getsThe' _)) fun _ =>
    KVE.bind (KVE.liftE (KV.gets' _)) fun _ => KVE.whenE _ fun _ => KVE.throwError _

/-- **The chunk loop of `resetUntypedCap`** (any chunk list, any per-chunk address and free index). -/
theorem resetChunks_rr (aag : PASX L) (l : L) {slot : CslotPtr} (hslot : aag.canRead slot.1) (addr : Nat → Word) (len : Nat)
    (cap : Nat → Cap) :
    ∀ (is : List Nat) {s t : State DetExt}, ReadsEquivX aag s t → AffectsEquivX aag l s t → aag.canRead s.curSc →
    ∀ x ∈ ((NonDetE.mapMEx (fun i => do
        NonDetE.liftE (doMachineOp (clearMemory (addr i) len))
        NonDetE.liftE (setCap (cap i) slot)
        preemptionPoint) is : PMonad DetExt Unit) s).1,
    ∀ y ∈ ((NonDetE.mapMEx (fun i => do
        NonDetE.liftE (doMachineOp (clearMemory (addr i) len))
        NonDetE.liftE (setCap (cap i) slot)
        preemptionPoint) is : PMonad DetExt Unit) t).1,
      x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2
  | [], s, t, hI, hA, _, x, hx, y, hy => by
    unfold NonDetE.mapMEx at hx hy
    obtain rfl := returnOkE_mem hx
    obtain rfl := returnOkE_mem hy
    exact ⟨rfl, hI, hA⟩
  | i :: is, s, t, hI, hA, hc, x, hx, y, hy => by
    unfold NonDetE.mapMEx at hx hy
    refine err_bind (fun x hx y hy => ?_) (fun _ s1 t1 h1 _ hI1 hA1 x hx y hy =>
      resetChunks_rr aag l hslot addr len cap is hI1 hA1 ?_ x hx y hy) x hx y hy
    · refine err_bind (fun x hx y hy => ?_) (fun _ s1 t1 h1 _ hI1 hA1 x hx y hy => ?_) x hx y hy
      · obtain ⟨a, s', h, rfl⟩ := liftE_mem hx
        obtain ⟨b, t', h', rfl⟩ := liftE_mem hy
        exact ⟨rfl, clearMemory_rr hI hA _ _ h h'⟩
      · refine err_bind (fun x hx y hy => ?_) (fun _ s2 t2 h2 _ hI2 hA2 x hx y hy => ?_) x hx y hy
        · obtain ⟨a, s', h, rfl⟩ := liftE_mem hx
          obtain ⟨b, t', h', rfl⟩ := liftE_mem hy
          exact ⟨rfl, xci_setCap hI1 hA1 hslot h h'⟩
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

/-- **`resetUntypedCap`** in two runs. -/
theorem resetUntypedCap_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {p : ObjRef} {cref : CnodeIndex} (hp : aag.canRead p) (hc : aag.canRead s.curSc) :
    ∀ x ∈ ((resetUntypedCap (p, cref) : PMonad DetExt Unit) s).1, ∀ y ∈ ((resetUntypedCap (p, cref) : PMonad DetExt Unit) t).1,
      x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  intro x hx y hy
  rw [resetUntypedCap_eq] at hx hy
  refine err_bind (liftE_rr (fun a ha b hb => ?_)) (fun cap s1 t1 h1 g1 hI1 hA1 x hx y hy => ?_) x hx y hy
  · obtain ⟨e, e1, e2⟩ := getCap_pair hI hA (slot := (p, cref)) hp ha hb
    rw [e1, e2]
    exact ⟨e, hI, hA⟩
  have es : s1 = s := (getCap_memC (liftE_okD h1)).2
  have hc1 : aag.canRead s1.curSc := es ▸ hc
  unfold resetCont at hx hy
  have hx := bindE_ret hx
  have hy := bindE_ret hy
  have hx := bindE_ret hx
  have hy := bindE_ret hy
  by_cases hfi : freeIndexOf cap = 0
  · rw [if_pos hfi] at hx hy
    obtain rfl := returnOkE_mem hx
    obtain rfl := returnOkE_mem hy
    exact ⟨rfl, hI1, hA1⟩
  rw [if_neg hfi] at hx hy
  refine err_bind (liftE_rr (fun a ha b hb => ⟨rfl, deleteObjects_rr hI1 hA1 _ _ ha hb⟩))
    (fun _ s2 t2 h2 _ hI2 hA2 x hx y hy => ?_) x hx y hy
  have hc2 : aag.canRead s2.curSc := (deleteObjects_curSc (liftE_okD h2)).symm ▸ hc1
  have hx := bindE_ret hx
  have hy := bindE_ret hy
  have post : ∀ (u v : State DetExt), ReadsEquivX aag u v → AffectsEquivX aag l u v → ∀ (dev : Bool) (sz : Nat),
      ∀ x ∈ ((NonDetE.liftE (archPostResetUntyped dev sz) : PMonad DetExt Unit) u).1,
      ∀ y ∈ ((NonDetE.liftE (archPostResetUntyped dev sz) : PMonad DetExt Unit) v).1,
        x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := fun u v hu hv dev sz =>
    liftE_rr (fun a ha b hb => ⟨rfl, archPostResetUntyped_rr hu hv dev sz ha hb⟩)
  by_cases hb : isDeviceUntypedCap cap = true ∨ bitsOf cap < resetChunkBits
  · simp only [if_pos hb] at hx hy
    refine err_bind (liftE_rr (fun a ha b hb' => ?_)) (fun _ s3 t3 _ _ hI3 hA3 => post s3 t3 hI3 hA3 _ _) x hx y hy
    obtain ⟨a1, ha1, ha2⟩ := bind_mem ha
    obtain ⟨b1, hb1, hb2⟩ := bind_mem hb'
    have k : ReadsEquivX aag a1.2 b1.2 ∧ AffectsEquivX aag l a1.2 b1.2 := by
      unfold NonDet.unless at ha1 hb1
      split at ha1
      · rw [if_pos ‹_›] at hb1
        obtain rfl := pure_mem ha1
        obtain rfl := pure_mem hb1
        exact ⟨hI2, hA2⟩
      · rw [if_neg ‹_›] at hb1
        exact clearMemory_rr hI2 hA2 _ _ ha1 hb1
    exact ⟨rfl, xci_setCap k.1 k.2 hp ha2 hb2⟩
  · simp only [if_neg hb] at hx hy
    exact err_bind (resetChunks_rr aag l (slot := (p, cref)) hp _ _ _ _ hI2 hA2 hc2)
      (fun _ s3 t3 _ _ hI3 hA3 => post s3 t3 hI3 hA3 _ _) x hx y hy

end

end Fl4Proofs.P4
