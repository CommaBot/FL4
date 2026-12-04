import Fl4Proofs.P3.VirtR7b
import Fl4Proofs.P3.SpecFbX
import Fl4Proofs.P3.SpecInvFbK

/-!
FrameBatch agreement at the delete calls an entry actually reaches.
The loop advances only after successful entries; equality includes
exceptional outcomes and the nondeterministic failure flag.
-/

namespace Fl4Proofs.P3
open Classical Fl4Spec SInv VirtR7b VirtR7d SInvV SInvL SInvTY

noncomputable section

/-- The slot and state at which a DELETE entry calls the chosen finaliser. -/
def FbDeleteReady (b : Fl4FrameBatchInvocation) (w : Data × Data × Data)
    (s : State Unit) (sl : CslotPtr) (t : State Unit) : Prop :=
  b.op = .delete ∧ ∃ u v dev p R mt sz m d,
    (.ok sl, u) ∈ ((fbCode (Z := Unit) (lookupTargetSlot b.cnode (dataToCptr w.1) b.depth)).run s).1 ∧
    (.ok (.archObjectCap (.pageCap dev p R mt sz m)), v) ∈
      ((NonDetE.liftE (ε := Data) (getCap (Z := Unit) sl)).run u).1 ∧
    (.ok d, t) ∈ ((fbDeferDelete b sl dev p R mt sz m).run v).1

theorem fbEntryWith_congr {del₁ del₂ : CslotPtr → PMonad Unit Unit}
    {b : Fl4FrameBatchInvocation} {w : Data × Data × Data} {s : State Unit}
    (hdel : ∀ sl t, FbDeleteReady b w s sl t → (del₁ sl).run t = (del₂ sl).run t) :
    (fbEntryWith del₁ b w).run s = (fbEntryWith del₂ b w).run s := by
  cases hop : b.op with
  | copyMap => simp only [fbEntryWith, hop]
  | remap => simp only [fbEntryWith, hop]
  | delete =>
    simp only [fbEntryWith, hop]
    refine nde_bind_congr rfl fun sl u hlu => ?_
    refine nde_bind_congr rfl fun c v hget => ?_
    cases c with
    | archObjectCap a =>
      cases a with
      | pageCap dev p R mt sz m =>
        refine nde_bind_congr rfl fun d t hprep => ?_
        refine nde_bind_congr ?_ fun _ _ _ => rfl
        unfold fbDeleteWith NonDetE.handleE
        exact nd_bind_eq_of (hdel sl t ⟨hop, u, v, dev, p, R, mt, sz, m, d, hlu, hget, hprep⟩) _
      | _ => rfl
    | _ => rfl

/-- Agreement on a list prefix, carried through each successful matching entry. -/
theorem performFrameBatchWith_congr {del₁ del₂ : CslotPtr → PMonad Unit Unit}
    {b : Fl4FrameBatchInvocation} {s : State Unit}
    {P : List (Data × Data × Data) → State Unit → Prop}
    (h₀ : P b.entries s)
    (hdel : ∀ w ws u sl t, P (w :: ws) u → FbDeleteReady b w u sl t →
      (del₁ sl).run t = (del₂ sl).run t)
    (hstep : ∀ w ws u d t, P (w :: ws) u →
      (.ok d, t) ∈ ((fbEntryWith del₂ b w).run u).1 → P ws t) :
    performFrameBatchWith del₁ b s = performFrameBatchWith del₂ b s := by
  have loop : ∀ ws n d u, P ws u → fbRunWith del₁ b ws n d u = fbRunWith del₂ b ws n d u := by
    intro ws
    induction ws with
    | nil => intro n d u _; rfl
    | cons w ws ih =>
      intro n d u hu
      unfold fbRunWith
      rw [nd_bind_eq_of (fbEntryWith_congr (fun sl t hr => hdel w ws u sl t hu hr))]
      refine nd_bind_congr_on _ _ _ _ fun x hx => ?_
      obtain ⟨r, t⟩ := x
      cases r with
      | ok d' => exact ih (n + 1) (d || d') t (hstep w ws u d' t hu hx)
      | error _ => rfl
  unfold performFrameBatchWith
  exact nd_bind_eq_of (loop _ _ _ _ h₀) _

/-- Agreement where the chosen entry invariant holds at each delete call. -/
theorem performFrameBatchWith_agree {del₁ del₂ : CslotPtr → PMonad Unit Unit}
    {b : Fl4FrameBatchInvocation} {s : State Unit} {P : State Unit → Prop}
    (h₀ : P s) (hentry : ∀ w, SInv.IKE P (fbEntryWith del₂ b w))
    (hprep : ∀ sl dev p R mt sz m, SInv.IKE P (fbDeferDelete b sl dev p R mt sz m))
    (hdel : ∀ sl t, P t → (del₁ sl).run t = (del₂ sl).run t) :
    performFrameBatchWith del₁ b s = performFrameBatchWith del₂ b s := by
  refine performFrameBatchWith_congr (P := fun _ => P) h₀ ?_ ?_
  · intro w ws u sl t hu hr
    obtain ⟨_, v, v', dev, p, R, mt, sz, m, d, hlu, hg, hpre⟩ := hr
    have hv : P v := (SInv.ike_handleE (fbx_lookupTargetSlot _ _ _) fun _ => SInv.ike_throw _) u hu _ hlu
    have hv' : P v' := (SInv.ike_liftE (fbx_ik_getCap _)) v hv _ hg
    exact hdel sl t (hprep sl dev p R mt sz m v' hv' _ hpre)
  · intro w ws u d t hu h
    exact hentry w u hu _ h

set_option maxHeartbeats 1000000 in
/-- Both VM-aware deleters can use the native batch proof on an NV state. -/
theorem performFrameBatchWith_eqNV {del : CslotPtr → PMonad Unit Unit}
    (b : Fl4FrameBatchInvocation) {s : State Unit} (hs : NV s)
    (hdel : ∀ sl t, NV t → (del sl).run t = (capDelete sl).run t) :
    performFrameBatchWith del b s = performFrameBatch b s := by
  by_cases hop : b.op = .delete
  · have hprep (sl dev p R mt sz m) : SInv.IKE NV (fbDeferDelete b sl dev p R mt sz m) := by
      intro u hu y hy
      have hn : SInv.IKE NVC (fbDeferDelete b sl dev p R mt sz m) :=
        ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun _ => by unfold unmapPageUnflushed; hv_auto)
          (nvc_setCap _ (fun h => h))
      have hv : SInv.IKE NVV (fbDeferDelete b sl dev p R mt sz m) :=
        ik_fbDeferDelete _ _ _ _ _ _ _ _ (fun _ => by unfold unmapPageUnflushed; ty_auto) (ty_setCap _ _)
      exact ⟨hn u hu.1 y hy, hv u hu.2 y hy⟩
    refine performFrameBatchWith_agree (P := NV) hs ?_ hprep hdel
    intro w
    exact ik_fbEntryWith b w (fun h => (h hop).elim) (fbx_lookupTargetSlot _ _ _)
      fbx_ik_getCap hprep nv_capDelete
  · exact performFrameBatchWith_congr (P := fun _ _ => True) trivial
      (fun _ _ _ _ _ _ hr => False.elim (hop hr.1)) (fun _ _ _ _ _ _ _ => trivial)

end
end Fl4Proofs.P3
