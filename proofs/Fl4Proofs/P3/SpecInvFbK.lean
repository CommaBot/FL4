/-
P3 (issue #16, fb-spec-2): **the FL4 extension `X86PML4FrameBatch` in the
spec-invariant families** (spec side only; KENTRY-PLAN fb-spec). The batch's
perform is a loop (`fbRun`, structural recursion on the entries), which the
families' `*_auto` cannot unfold; these combinators reduce `IK P` of the loop
and of `performFrameBatch` to `IK P` of one entry (`fbEntry`, no recursion:
each family proves it with its own `*_auto`) and of the final `flushAll`.
-/
import Fl4Proofs.P3.SpecInvNativeScopeK
open Classical

namespace Fl4Proofs.P3.SInv
open Fl4Spec

noncomputable section

variable {P : State Unit → Prop}

/-- The preparatory action preserves an invariant if the native writes do. -/
theorem ik_fbDeferDelete (b : Fl4FrameBatchInvocation) (sl : CslotPtr) (dev : Bool)
    (p : ObjRef) (R : CapRights) (mt : VMMapType) (sz : VMPageSize) (m : Option (Asid × VSpaceRef))
    (hun : ∀ va, IK P (unmapPageUnflushed (Z := Unit) sz b.vspace va p))
    (hset : IK P (setCap (Z := Unit) (.archObjectCap (.pageCap dev p R .vmNoMap sz none)) sl)) :
    IKE P (fbDeferDelete b sl dev p R mt sz m) := by
  cases m with
  | none => exact ike_returnOk _
  | some pair =>
    obtain ⟨asid, va⟩ := pair
    by_cases h : b.deferDelete ∧ mt = .vmVSpaceMap ∧ dev = false ∧ asid = b.asid
    · simpa only [fbDeferDelete, if_pos h] using
        (ike_liftE (ε := Data) (ik_bind (hun va) fun d => ik_bind hset fun _ => ik_pure d))
    · simpa only [fbDeferDelete, if_neg h] using
        (ike_returnOk (P := P) (ε := Data) false)

/-- An entry keeps the invariant when the native prefix and the selected deletion keep it. -/
theorem ik_fbEntryWith {del : CslotPtr → PMonad Unit Unit} (b : Fl4FrameBatchInvocation)
    (w : Data × Data × Data) (hbase : b.op ≠ .delete → IKE P (fbEntry b w))
    (hlookup : IKE P (lookupTargetSlot (Z := Unit) b.cnode (dataToCptr w.1) b.depth))
    (hget : ∀ sl, IK P (getCap (Z := Unit) sl))
    (hprep : ∀ sl dev p R mt sz m, IKE P (fbDeferDelete b sl dev p R mt sz m))
    (hdel : ∀ sl, IKE P (del sl)) : IKE P (fbEntryWith del b w) := by
  cases hop : b.op <;> simp only [fbEntryWith, hop]
  · simpa only [fbEntry, fbEntryWith, hop] using hbase (by rw [hop]; decide)
  · simpa only [fbEntry, fbEntryWith, hop] using hbase (by rw [hop]; decide)
  · refine ike_bind (ike_handleE hlookup fun _ => ike_throw _) fun sl => ?_
    refine ike_bind (ike_liftE (hget sl)) fun cap => ?_
    split
    · exact ike_returnOk _
    · refine ike_bind (hprep sl _ _ _ _ _ _) fun d => ?_
      exact ike_bind (ike_handleE (hdel sl) fun _ => ike_throw _) fun _ => ike_returnOk d
    · exact ike_throw _

/-- The loop keeps the invariant when each entry does. -/
theorem ik_fbRunWith {del : CslotPtr → PMonad Unit Unit} {b : Fl4FrameBatchInvocation}
    (h : ∀ w, IKE P (fbEntryWith del b w)) :
    ∀ ws n d, IK P (fbRunWith del b ws n d)
  | [], _, _ => ik_pure _
  | w :: ws, n, d => by
    unfold fbRunWith
    refine ik_bind (h w) fun r => ?_
    cases r with
    | ok d' => exact ik_fbRunWith h ws (n + 1) (d || d')
    | error _ => exact ik_pure _

/-- The loop keeps `P` when every entry does. -/
theorem ik_fbRun {b : Fl4FrameBatchInvocation} (h : ∀ w, IKE P (fbEntry (Z := Unit) b w)) :
    ∀ (ws : List (Data × Data × Data)) (n : Nat) (d : Bool), IK P (fbRun (Z := Unit) b ws n d) :=
  ik_fbRunWith h

/-- The batch keeps the invariant when each entry and the final flush do. -/
theorem ik_performFrameBatchWith {del : CslotPtr → PMonad Unit Unit} {b : Fl4FrameBatchInvocation}
    (h : ∀ w, IKE P (fbEntryWith del b w)) (hf : IK P (flushAll (Z := Unit) b.vspace b.asid)) :
    IK P (performFrameBatchWith del b) := by
  unfold performFrameBatchWith
  refine ik_bind (ik_fbRunWith h _ _ _) fun r => ?_
  obtain ⟨done, err, d⟩ := r
  exact ik_bind (ik_when _ hf) fun _ => ik_pure _

/-- **The batch keeps `P`** when every entry and the final flush do. -/
theorem ik_performFrameBatch {b : Fl4FrameBatchInvocation} (h : ∀ w, IKE P (fbEntry (Z := Unit) b w))
    (hf : IK P (flushAll (Z := Unit) b.vspace b.asid)) : IK P (performFrameBatch (Z := Unit) b) :=
  ik_performFrameBatchWith h hf

end

end Fl4Proofs.P3.SInv
