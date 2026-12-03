/-
P3 (line mmuAD, Wave 3 step (c)): `IL K` (IfLiveT) across the VCPU and EPT arms of the extended dispatcher (spec
only). The caps these arms overwrite by `set_cap` sit in slots holding no thread cap (`NT`), a fact their decoders
give (`VmFinDecode`) about the slots the invocation was looked up in. No named premise.
-/
import Fl4Proofs.P3.VmFinVF
import Fl4Proofs.P3.VmFinFamA
import Fl4Proofs.P3.VmFinFamHook
import Fl4Proofs.P3.VmFinDecode
open Classical

namespace Fl4Proofs.P3.VmFin
open Fl4Spec Fl4Proofs.P3 Fl4Proofs.P3.SInv Fl4Proofs.P3.SInvU

noncomputable section

set_option maxHeartbeats 2000000

variable {K : List ObjRef}

/-- The slot holds no thread cap. -/
def NT (sl : CslotPtr) (σ : State Unit) : Prop := ∀ t, SInvU.capAt σ sl ≠ some (.threadCap t)

theorem nt_of_uV {sl : CslotPtr} {σ σ' : State Unit} (h : NT sl σ) (e : uV σ' = uV σ) : NT sl σ' := by
  intro t
  have e' : SInvU.capAt σ' = SInvU.capAt σ := congrArg (fun v => v.2.1) e
  rw [e']; exact h t

/-- `IL K` with a slot that holds no thread cap. -/
def ILT (K : List ObjRef) (sl : CslotPtr) (σ : State Unit) : Prop := IL K σ ∧ NT sl σ

theorem ik_ilt {α : Type} {sl : CslotPtr} {m : NonDet (State Unit) α} (hi : ILK K m) (hu : ∀ v, UK v m) :
    IK (ILT K sl) m :=
  fun σ h y hy => ⟨hi σ h.1 y hy, nt_of_uV h.2 (hu (uV σ) σ rfl y hy)⟩

theorem uk_storeGuestEntry {v : UView} (p : ObjRef) (i : BitVec 9) (e : Word) :
    UK v (storeGuestEntry (Z := Unit) p i e) := by
  unfold storeGuestEntry
  exact ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun ⟨_, _⟩ => uk_setArch _ _

theorem il_storeGuestEntry (p : ObjRef) (i : BitVec 9) (e : Word) : ILK K (storeGuestEntry (Z := Unit) p i e) := by
  unfold storeGuestEntry
  exact ik_bind (ik_of_keepSt (keepSt_getEpt _) _) fun ⟨_, _⟩ => il_setArchV _ _ _

theorem il_guestUnmapV (asid : Asid) (gpa : Word) (ptr : ObjRef) (level : Nat) (table : Bool) :
    ILK K (guestUnmap (Z := Unit) asid gpa ptr level table) :=
  ik_guestUnmapV (fun p a => il_setArchV _ p a) _ _ _ _ _

theorem il_ioPortRevokeV (c : ArchCap) : ILK K (ioPortRevoke (Z := Unit) c) :=
  ik_ioPortRevokeV (fun v g => il_vcpuUpdateV v g) _

/-- The slot a guest page-table invocation rewrites. -/
def eptInvSlot : EptInvocation → CslotPtr
  | .tableMap _ _ sl _ _ _ _ => sl
  | .tableUnmap _ _ _ sl => sl
  | .frameMap _ sl _ _ _ => sl
  | .frameUnmap _ sl => sl
  | .poolAssign _ _ sl => sl

theorem il_performEptInvocation (i : EptInvocation) (σ : State Unit) (h : NT (eptInvSlot i) σ) :
    IKp (IL K) σ (performEptInvocation (Z := Unit) i) := by
  intro hσ y hy
  have h0 : ILT K (eptInvSlot i) σ := ⟨hσ, h⟩
  cases i with
  | tableMap ptr level slot tbl i asid gpa =>
    unfold performEptInvocation at hy
    obtain ⟨a, ha, hy⟩ := hy
    have h1 := ik_ilt (K := K) (sl := slot) (il_storeGuestEntry _ _ _) (fun _ => uk_storeGuestEntry _ _ _) σ h0 a ha
    exact il_setCap_nt _ _ a.2 h1.2 h1.1 y hy
  | tableUnmap ptr level mapped slot =>
    unfold performEptInvocation at hy
    dsimp only at hy
    cases mapped with
    | none => exact ik_pure () σ hσ y hy
    | some p =>
      obtain ⟨asid, gpa⟩ := p
      dsimp only at hy
      -- the unmap and the clearing, then `set_cap`
      obtain ⟨a, ha, hy⟩ := hy
      have h1 := ik_ilt (K := K) (sl := slot) (il_guestUnmapV _ _ _ _ _) (fun _ => uk_guestUnmap _ _ _ _ _) σ h0 a ha
      obtain ⟨b, hb, hy⟩ := hy
      have h2 := (ik_of_keepSt (keepSt_getEpt ptr) (ILT K slot)) a.2 h1 b hb
      obtain ⟨c, hc, hy⟩ := hy
      have h3 := ik_ilt (K := K) (sl := slot) (il_setArchV _ _ _) (fun _ => uk_setArch _ _) b.2 h2 c hc
      exact il_setCap_nt _ _ c.2 h3.2 h3.1 y hy
  | frameMap newCap slot tbl i entry =>
    unfold performEptInvocation at hy
    obtain ⟨a, ha, hy⟩ := hy
    exact il_storeGuestEntry _ _ _ a.2 (il_setCap_nt _ _ σ h hσ a ha) y hy
  | frameUnmap cap slot =>
    unfold performEptInvocation at hy
    cases cap with
    | pageCap dev p R mt sz m =>
      dsimp only at hy
      cases m with
      | none => exact ik_pure () σ hσ y hy
      | some q =>
        obtain ⟨asid, gpa⟩ := q
        dsimp only at hy
        obtain ⟨a, ha, hy⟩ := hy
        have pre : IK (ILT K slot) (NonDet.when (asid ≠ 0)
            (guestUnmap (Z := Unit) asid gpa p (pageBitsForSize sz) false)) := by
          unfold NonDet.when
          split
          · exact ik_ilt (il_guestUnmapV _ _ _ _ _) fun _ => uk_guestUnmap _ _ _ _ _
          · exact ik_pure _
        have h1 := pre σ h0 a ha
        exact il_setCap_nt _ _ a.2 h1.2 h1.1 y hy
    | _ => exact hy.elim
  | poolAssign asid pool slot =>
    unfold performEptInvocation at hy
    obtain ⟨a, ha, hy⟩ := hy
    have e : a.2 = σ := (getCap_capAt ha).1
    rw [e] at hy
    obtain ⟨c, s1⟩ := a
    cases c with
    | archObjectCap ac =>
      cases ac with
      | eptCap r level mapped =>
        cases level with
        | zero =>
          obtain ⟨b, hb, hy⟩ := hy
          exact il_storeAsidPoolEntry _ _ _ b.2 (il_setCap_nt _ _ σ h hσ b hb) y hy
        | succ n => exact hy.elim
      | _ => exact hy.elim
    | _ => exact hy.elim

theorem il_performVcpuInvocationF (i : VcpuInvocation) (σ : State Unit)
    (h : ∀ v lo hi c sl, i = .enableIoPort v lo hi c sl → NT sl σ) :
    IKp (IL K) σ (performVcpuInvocationF (Z := Unit) i) := by
  intro hσ y hy
  cases i with
  | enableIoPort v lo hi c slot =>
    have h0 : ILT K slot σ := ⟨hσ, h _ _ _ _ _ rfl⟩
    unfold performVcpuInvocationF at hy
    dsimp only at hy
    obtain ⟨a, ha, hy⟩ := hy
    have h1 := ik_ilt (K := K) (sl := slot) (il_ioPortRevokeV c)
      (fun _ => ik_ioPortRevokeV (fun w g => uk_vcpuUpdateV w g) _) σ h0 a ha
    obtain ⟨b, hb, hy⟩ := hy
    have h2 : IL K b.2 := by
      unfold ioPortSetOwner at hb
      split at hb
      · exact il_setCap_nt _ _ a.2 h1.2 h1.1 b hb
      · exact ik_pure () a.2 h1.1 b hb
    refine (?_ : ILK K _) b.2 h2 y hy
    exact ik_bind (il_vcpuUpdateV _ _) fun _ => ik_pure _
  | setTcb v t =>
    refine (?_ : ILK K _) σ hσ y hy
    unfold performVcpuInvocationF associateVcpuTcbF
    dsimp only
    refine ik_bind ?_ fun _ => ik_pure _
    refine ik_bind (il_vcpuDetachF _) fun _ => ?_
    refine ik_bind (ik_of_keepSt (keepSt_getVcpu _) _) fun st => ?_
    cases st.tcb with
    | none => exact il_vcpuUpdateV _ _
    | some old => exact ik_bind (il_vcpuDetachF _) fun _ => il_vcpuUpdateV _ _
  | _ =>
    refine (?_ : ILK K _) σ hσ y hy
    unfold performVcpuInvocationF
    dsimp only
    repeat' (first
      | exact ik_pure _
      | exact il_vcpuUpdateV _ _
      | exact ik_of_keepSt (keepSt_getVcpu _) _
      | refine ik_bind ?_ fun _ => ?_)

/-! ## From the decode facts -/

theorem nt_of_arch {sl : CslotPtr} {σ : State Unit} {c : ArchCap} (h : SInvU.capAt σ sl = some (.archObjectCap c)) :
    NT sl σ := fun t e => by rw [h] at e; cases e

theorem nt_eptInvSlot {cap : Cap} {slot : CslotPtr} {ex : List (Cap × CslotPtr)} {i : EptInvocation} {σ : State Unit}
    (hd : EptDec cap slot ex i) (hl : ∀ p ∈ (cap, slot) :: ex, SInvU.capAt σ p.2 = some p.1) :
    NT (eptInvSlot i) σ := by
  have h0 := hl (cap, slot) (List.mem_cons_self ..)
  cases i with
  | tableMap => obtain ⟨rfl, rfl, -⟩ := hd; exact nt_of_arch h0
  | tableUnmap => obtain ⟨rfl, rfl, -⟩ := hd; exact nt_of_arch h0
  | frameMap => obtain ⟨rfl, _, _, _, _, _, _, _, rfl, -⟩ := hd; exact nt_of_arch h0
  | frameUnmap => obtain ⟨rfl, rfl, -⟩ := hd; exact nt_of_arch h0
  | poolAssign =>
    obtain ⟨-, r, rest, e⟩ := hd
    exact nt_of_arch (hl (_, _) (List.mem_cons_of_mem _ (by rw [e]; exact List.mem_cons_self ..)))

theorem nt_vcpuInv {v : ObjRef} {slot : CslotPtr} {cap : Cap} {ex : List (Cap × CslotPtr)} {i : VcpuInvocation}
    {σ : State Unit} (hd : VcpuDec v ex i) (hl : ∀ p ∈ (cap, slot) :: ex, SInvU.capAt σ p.2 = some p.1) :
    ∀ w lo hi c sl, i = .enableIoPort w lo hi c sl → NT sl σ := by
  rintro w lo hi c sl rfl
  obtain ⟨-, -, rest, e⟩ := hd
  exact nt_of_arch (hl (_, _) (List.mem_cons_of_mem _ (by rw [e]; exact List.mem_cons_self ..)))

end

end Fl4Proofs.P3.VmFin
