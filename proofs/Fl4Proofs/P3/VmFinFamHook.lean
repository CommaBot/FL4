/-
P3 (line mmuAD, Wave 3 finish-fact families): the shape of `finaliseCapVF` for the families generalised over the
finaliser (spec only). Every outcome of `finaliseCapVF c b` is, after at most one hook step (`HookStep`), either an
outcome of the native `finaliseCap c b` or `(nullCap, nullCap)` at the hooked state with `c` a cap of no object
(`DirectNull`). The hooks keep the caps (`CKeep`) and the untyped view (`uV`). No named premise.
-/
import Fl4Proofs.P3.VmDelFinSpec
import Fl4Proofs.P3.SpecInvUtF2
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 1000000

/-! ## `CKeep` across the two remaining hooks -/

theorem nkc_of_keepSt {α : Type} {m : NonDet (State Unit) α} (h : KeepSt m) : NKC m :=
  fun σ x hx => by rw [h σ x hx]; exact CKeep.refl σ

theorem nkc_guestUnmap (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    NKC (guestUnmap (Z := Unit) asid gpa ptr level table) := by
  unfold guestUnmap
  refine nkc_bind (nkc_of_keepSt (keepSt_findGuestRoot _)) fun r => ?_
  rcases r with _ | root
  · exact nkc_pure _
  refine nkc_bind (nkc_of_keepSt (keepSt_guestLookupSlot _ _ _)) fun t => ?_
  rcases t with _ | tbl
  · exact nkc_pure _
  refine nkc_bind (nkc_of_keepSt (keepSt_getEpt _)) fun e => ?_
  obtain ⟨_, es⟩ := e
  dsimp only
  refine nkc_unless ?_
  unfold storeGuestEntry
  exact nkc_bind (nkc_of_keepSt (keepSt_getEpt _)) fun ⟨_, _⟩ =>
    nkc_setObject (fun _ _ h => by cases h) (fun _ h => by cases h)

theorem nkc_ioPortRevoke (c : ArchCap) : NKC (ioPortRevoke (Z := Unit) c) := by
  unfold ioPortRevoke
  split
  · exact nkc_bind (nkc_gets _) fun _ => nkc_when (nkc_vcpuUpdateV _ _)
  · exact nkc_pure _

/-! ## The untyped view across the hooks -/

theorem uk_getVcpuV {v : UView} (p : ObjRef) : UK v (getVcpu (Z := Unit) p) := ik_of_keepSt (keepSt_getVcpu p) _

theorem uk_setArch {v : UView} (p : ObjRef) (a : ArchKernelObj) :
    UK v (setObject (Z := Unit) p (.archObj a)) := by
  refine uk_setObject _ _ fun old h => ?_
  cases old <;> first
    | rfl
    | (cases h; done)
    | (simp only [aType] at h; (split at h) <;> cases h)

theorem uk_vcpuUpdateV {v : UView} (p : ObjRef) (g : VcpuState → VcpuState) :
    UK v (vcpuUpdate (Z := Unit) p g) := by
  unfold vcpuUpdate setVcpu
  exact ik_bind (uk_getVcpuV p) fun _ => uk_setArch _ _

theorem uk_vmReportF {v : UView} (t : ObjRef) (badge : Word) : UK v (vmReportF (Z := Unit) t badge) := by
  unfold vmReportF getTcbVcpu vmFullReply vmFaultIpNext
  repeat' (first
    | (with_reducible exact uk_vcpuUpdateV _ _) | (with_reducible exact uk_getVcpuV _)
    | (with_reducible exact uk_setThreadState _ _) | (with_reducible exact uk_setMrs _ _ _)
    | (with_reducible exact uk_asUser _ _) | uk_leaf | ik_step0 | ik_unfold | (unfold NonDet.when)
    | (unfold NonDet.unless))

theorem uk_vcpuDetachF {v : UView} (t : ObjRef) : UK v (vcpuDetachF (Z := Unit) t) := by
  unfold vcpuDetachF getTcbVcpu
  repeat' (first
    | (with_reducible exact uk_vmReportF _ _) | (with_reducible exact uk_vcpuUpdateV _ _)
    | uk_leaf | ik_step0 | ik_unfold | (unfold NonDet.when) | (unfold NonDet.unless))

theorem ik_unlessV {P : State Unit → Prop} (c : Prop) [Decidable c] {m : NonDet (State Unit) Unit} (h : IK P m) :
    IK P (NonDet.unless c m) := by
  unfold NonDet.unless
  split
  · intro σ hσ x hx
    obtain rfl : x = ((), σ) := hx
    exact hσ
  · exact h

theorem uk_guestUnmap {v : UView} (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    UK v (guestUnmap (Z := Unit) asid gpa ptr level table) := by
  unfold guestUnmap
  refine ik_bind (ik_of_keepSt (keepSt_findGuestRoot _) _) fun r => ?_
  rcases r with _ | root
  · exact ik_pure _
  refine ik_bind (ik_of_keepSt (keepSt_guestLookupSlot _ _ _) _) fun t => ?_
  rcases t with _ | tbl
  · exact ik_pure _
  refine ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun e => ?_
  obtain ⟨_, es⟩ := e
  dsimp only
  have hs : UK v (storeGuestEntry (Z := Unit) tbl (guestIndex gpa level) 0) := by
    unfold storeGuestEntry
    refine ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun e => ?_
    obtain ⟨_, _⟩ := e
    exact uk_setArch _ _
  exact ik_unlessV _ hs

theorem uk_ioPortRevoke {v : UView} (c : ArchCap) : UK v (ioPortRevoke (Z := Unit) c) := by
  unfold ioPortRevoke
  split
  · refine ik_bind (ik_of_keepSt (fun σ x hx => by rw [Set.mem_singleton_iff.1 hx]) _) fun _ => ?_
    unfold NonDet.when
    split
    · exact uk_vcpuUpdateV _ _
    · exact ik_pure _
  · exact ik_pure _

/-! ## The case split -/

/-- At most one hook of `finaliseCapVF`. -/
def HookStep (σ σ' : State Unit) : Prop :=
  σ' = σ ∨ (∃ t, ((), σ') ∈ (vcpuDetachF (Z := Unit) t σ).1) ∨
    (∃ a g p l tb, ((), σ') ∈ (guestUnmap (Z := Unit) a g p l tb σ).1) ∨
    (∃ c, ((), σ') ∈ (ioPortRevoke (Z := Unit) c σ).1)

/-- A predicate kept by the three hooks is kept by a `HookStep`. -/
theorem HookStep.keep {P : State Unit → Prop} (hd : ∀ t, IK P (vcpuDetachF (Z := Unit) t))
    (hg : ∀ a g p l tb, IK P (guestUnmap (Z := Unit) a g p l tb)) (hi : ∀ c, IK P (ioPortRevoke (Z := Unit) c))
    {σ σ' : State Unit} (h : HookStep σ σ') (hP : P σ) : P σ' := by
  rcases h with rfl | ⟨t, h⟩ | ⟨a, g, p, l, tb, h⟩ | ⟨c, h⟩
  · exact hP
  · exact hd t σ hP _ h
  · exact hg a g p l tb σ hP _ h
  · exact hi c σ hP _ h

theorem HookStep.ckeep {σ σ' : State Unit} (h : HookStep σ σ') : CKeep σ σ' := by
  rcases h with rfl | ⟨t, h⟩ | ⟨a, g, p, l, tb, h⟩ | ⟨c, h⟩
  · exact CKeep.refl _
  · exact nkc_vcpuDetachF t σ _ h
  · exact nkc_guestUnmap a g p l tb σ _ h
  · exact nkc_ioPortRevoke c σ _ h

theorem HookStep.uv {σ σ' : State Unit} (h : HookStep σ σ') : uV σ' = uV σ :=
  h.keep (P := fun s => uV s = uV σ) (fun t => uk_vcpuDetachF t) (fun _ _ _ _ _ => uk_guestUnmap _ _ _ _ _)
    (fun c => uk_ioPortRevoke c) rfl

theorem HookStep.capAt {σ σ' : State Unit} (h : HookStep σ σ') : SInvU.capAt σ' = SInvU.capAt σ :=
  congrArg (fun w : UView => w.2.1) h.uv

/-- The caps `finaliseCapVF` answers with `nullCap` itself: they reference no object. -/
def DirectNull (c : Cap) : Prop :=
  (∃ v, c = .archObjectCap (.vcpuCap v)) ∨ (∃ p l a g, c = .archObjectCap (.eptCap p l (some (a, g)))) ∨
    (∃ d p r sz a g, c = .archObjectCap (.pageCap d p r .vmEptMap sz (some (a, g))))

/-- The shape of a finaliser's outcomes (module docstring). -/
def FinShape (Fn : Cap → Bool → NonDet (State Unit) (Cap × Cap)) : Prop :=
  ∀ c b σ x, x ∈ (Fn c b σ).1 → ∃ σ1, HookStep σ σ1 ∧
    (x ∈ (finaliseCap (Z := Unit) c b σ1).1 ∨ (x = ((.nullCap, .nullCap), σ1) ∧ DirectNull c))

theorem finShape_native : FinShape (finaliseCap (Z := Unit)) :=
  fun _ _ σ _ hx => ⟨σ, Or.inl rfl, Or.inl hx⟩

theorem mem_pure_eq {α : Type} {a : α} {σ : State Unit} {x : α × State Unit}
    (h : x ∈ ((pure a : NonDet (State Unit) α) σ).1) : x = (a, σ) := Set.mem_singleton_iff.1 h

/-- **`finaliseCapVF`'s outcomes** (module docstring). -/
theorem finaliseCapVF_cases : FinShape (finaliseCapVF (Z := Unit)) := by
  intro c b σ x hx
  by_cases hh : FinaliseHooked c
  swap
  · rw [VirtF13.finaliseCapVF_eq c b hh] at hx
    exact ⟨σ, Or.inl rfl, Or.inl hx⟩
  cases c with
  | threadCap t =>
    change x ∈ ((NonDet.when b (vcpuDetachF t) >>= fun _ => finaliseCap (.threadCap t) b) σ).1 at hx
    obtain ⟨y, hy, hx⟩ := hx
    refine ⟨y.2, ?_, Or.inl hx⟩
    unfold NonDet.when at hy
    split at hy
    · exact Or.inr (Or.inl ⟨t, hy⟩)
    · rw [mem_pure_eq hy]; exact Or.inl rfl
  | archObjectCap a =>
    cases a with
    | vcpuCap v =>
      change x ∈ ((if b then (do
          let st ← getVcpu v
          match st.tcb with
          | some t => vcpuDetachF t
          | none => pure ()
          return (Cap.nullCap, Cap.nullCap)) else return (Cap.nullCap, Cap.nullCap)) σ).1 at hx
      have hd : DirectNull (.archObjectCap (.vcpuCap v)) := Or.inl ⟨v, rfl⟩
      split at hx
      · obtain ⟨y, hy, hx⟩ := hx
        have e := keepSt_getVcpu v σ y hy
        cases htcb : y.1.tcb with
        | none =>
          simp only [htcb] at hx
          exact ⟨y.2, Or.inl e, Or.inr ⟨mem_pure_eq hx, hd⟩⟩
        | some t =>
          simp only [htcb] at hx
          obtain ⟨z, hz, hx⟩ := hx
          rw [e] at hz
          exact ⟨z.2, Or.inr (Or.inl ⟨t, hz⟩), Or.inr ⟨mem_pure_eq hx, hd⟩⟩
      · exact ⟨σ, Or.inl rfl, Or.inr ⟨mem_pure_eq hx, hd⟩⟩
    | eptCap p l m =>
      rcases m with _ | ⟨a, g⟩
      · cases hh
      · change x ∈ ((if b ∧ l ≠ 0 then (do
            guestUnmap a g p l true
            return (Cap.nullCap, Cap.nullCap)) else finaliseCap (.archObjectCap (.eptCap p l (some (a, g)))) b) σ).1
            at hx
        split at hx
        · obtain ⟨y, hy, hx⟩ := hx
          exact ⟨y.2, Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, hy⟩)),
            Or.inr ⟨mem_pure_eq hx, Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)⟩⟩
        · exact ⟨σ, Or.inl rfl, Or.inl hx⟩
    | pageCap d p ri mt sz m =>
      rcases m with _ | ⟨a, g⟩ <;> cases mt <;> try cases hh
      change x ∈ ((do
        NonDet.when (a ≠ 0) <| guestUnmap a g p (pageBitsForSize sz) false
        return (Cap.nullCap, Cap.nullCap)) σ).1 at hx
      obtain ⟨y, hy, hx⟩ := hx
      refine ⟨y.2, ?_, Or.inr ⟨mem_pure_eq hx, Or.inr (Or.inr ⟨_, _, _, _, _, _, rfl⟩)⟩⟩
      unfold NonDet.when at hy
      split at hy
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, hy⟩))
      · rw [mem_pure_eq hy]; exact Or.inl rfl
    | ioPortCap f l o =>
      change x ∈ ((ioPortRevoke (.ioPortCap f l o) >>= fun _ => finaliseCap (.archObjectCap (.ioPortCap f l o)) b)
        σ).1 at hx
      obtain ⟨y, hy, hx⟩ := hx
      exact ⟨y.2, Or.inr (Or.inr (Or.inr ⟨_, hy⟩)), Or.inl hx⟩
    | _ => cases hh
  | _ => cases hh

end

end Fl4Proofs.P3.VmFin
