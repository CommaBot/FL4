/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A): **the selector's root premises from the record**.

* `JStage3A.vsRootOK`: `VsRootOKA` at a record state (root caps from `JointA.pml` and the VSpace relation, the
  VCPU links from `VcpuCoreA` and the record's VCPU symmetry words).
* `JStage3A.idleVt`: `IdleVtA` from the record and the two facts it does not give: the idle thread's vtable
  slot 1 is null and it has no bound VCPU (record edit #8b `SIdleA`).

No new premise; new module.
-/
import Fl4ProofsA64.P3.Stage3KEntryFiredA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

theorem JStage3A.vsRootOK {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A}
    {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) : VsRootOKA σ := by
  have jz : JAtZA (L := L) AR Z s a σ m := J.j.1
  have vc : VcpuCoreA (L := L) Z s σ := J.j.2.1
  -- every spec TCB is a related FL4 one
  have cover : ∀ t x, σ.kheap t = some (.tcb x) →
      ∃ u ∈ Z.T, specPtr u = t ∧ Z.th u = some .tcb ∧ u ≠ 0#u64 := by
    intro t x hx
    have th := J.finCov.tcb t x hx
    have mem := (jz.thT _).1 th
    refine ⟨fl4Ptr t, mem, specPtr_fl4Ptr t, th, fun z => ?_⟩
    have hm : fl4Ptr t ∈ H.tcbs := by rw [J.tcbs]; exact mem
    have w := (J.heapWin _ _ hm).1
    rw [z] at w
    exact absurd w (by simp [layout.PPTR_BASE])
  have words : ∀ u ∈ Z.T, ∀ x, σ.kheap (specPtr u) = some (.tcb x) →
      x.tcbArch.tcbVcpu = optRefA (L.mem s (wa u 3664#u64)) ∧
        x.tcbExt.tcbRunVcpu = optRefA (L.mem s (runVcpuA u)) := by
    intro u hu x hx
    obtain ⟨y, hy, h1, h2⟩ := vc.tcb u hu
    rw [hx] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    exact ⟨h1, h2⟩
  have opt : ∀ (w : U64) p, optRefA w = some p → w ≠ 0#u64 ∧ p = specPtr w := by
    intro w p h
    unfold optRefA at h
    split at h
    · cases h
    · rename_i ne
      exact ⟨ne, (Option.some.inj h).symm⟩
  have some' : ∀ w : U64, w ≠ 0#u64 → optRefA w = some (specPtr w) := fun w ne => by
    unfold optRefA
    rw [if_neg ne]
  have vobj : ∀ w ∈ Z.V, ∃ y, vcpusOf σ (specPtr w) = some y ∧ y.vcpuTcb = optRefA (L.mem s w) ∧
      y.vcpuExt.runCaller = optRefA (L.mem s (wa w 24#u64)) := by
    intro w hw
    obtain ⟨y, hy, h1, h2⟩ := vc.obj w hw
    refine ⟨y, ?_, h1, h2⟩
    simp [vcpusOf, aobjsOf, optMap, hy, aobjOf, vcpuOf]
  refine ⟨fun t root asid va h1 h2 => ?_, fun t asid h => ?_, fun t v h => ?_, fun t v g _ h2 => ?_⟩
  · have tcb : ∃ x, σ.kheap t = some (.tcb x) := by
      unfold vtCapA at h1
      split at h1
      · rename_i x e
        exact ⟨x, e⟩
      · cases h1
    obtain ⟨x, hx⟩ := tcb
    obtain ⟨u, -, eu, th, -⟩ := cover t x hx
    obtain ⟨y, hy, slots⟩ := jz.st.tcb u th
    rw [eu, hx] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    obtain ⟨ac, e, rel⟩ := slots 1 (by decide)
    rw [vtCapA_of hx] at h1
    rw [h1] at e
    obtain rfl := Option.some.inj e
    have slot : IsSlotA Z.th (slotAddrA (specPtr u) (BitVec.ofNat 64 1)) :=
      ⟨u, Or.inr ⟨th, 1, by decide, rfl⟩⟩
    rcases rel.2.eq_or_pt with eq | ⟨p', asid', va', bad⟩
    swap
    · injection bad with bad
      injection bad with _ bad
      cases bad
    have pml4 : ∃ p mp asid', capAtA (L.mem s) (slotAddrA (specPtr u) (BitVec.ofNat 64 1)) =
        .Pml4 p mp asid' ∧ root = specPtr p := by
      revert eq
      generalize capAtA (L.mem s) (slotAddrA (specPtr u) (BitVec.ofNat 64 1)) = c
      intro eq
      cases c <;> simp [absCapA] at eq
      case Pml4 p mp asid' => exact ⟨p, mp, asid', rfl, eq.1⟩
      case Frame =>
        unfold absFrameE at eq
        split at eq <;> cases eq
    obtain ⟨p, mp, asid', hc, er⟩ := pml4
    obtain ⟨s1, -⟩ := jz.pml _ slot p mp asid' hc
    obtain ⟨table, ht, -⟩ := jz.vs.pt p s1
    unfold rootKindAt extObjAt
    rw [er, ht]
  · intro z
    subst z
    unfold vmRootA at h
    split at h
    · split at h
      · rename_i found
        injection h with e
        subst e
        rw [show (0 : Asid) = BitVec.ofNat 16 0 from rfl, vspaceForAsid_zeroA] at found
        cases found
      · cases h
    · cases h
  · have tcb : ∃ x, σ.kheap t = some (.tcb x) ∧ x.tcbArch.tcbVcpu = some v := by
      unfold vcpuOfA at h
      split at h
      · rename_i x e
        exact ⟨x, e, h⟩
      · cases h
    obtain ⟨x, hx, hv⟩ := tcb
    obtain ⟨u, hu, eu, -, u0⟩ := cover t x hx
    rw [(words u hu x (by rw [eu]; exact hx)).1] at hv
    obtain ⟨ne, ev⟩ := opt _ _ hv
    have mem : L.mem s (wa u 3664#u64) ∈ Z.V := (J.vcRun.tcb u hu).resolve_left ne
    obtain ⟨y, hy, ytcb, -⟩ := vobj _ mem
    have back : L.mem s (L.mem s (wa u 3664#u64)) = u := J.vcSym1 u hu ne
    refine ⟨y, by rw [ev]; exact hy, ?_⟩
    rw [ytcb, back, some' u u0, eu]
  · unfold runGuestA at h2
    cases hk : σ.kheap t with
    | none => rw [hk] at h2; cases h2
    | some o =>
      rw [hk] at h2
      cases o with
      | tcb x =>
        obtain ⟨u, hu, eu, -, u0⟩ := cover t x hk
        have wd := words u hu x (by rw [eu]; exact hk)
        cases hr : x.tcbExt.tcbRunVcpu with
        | none => simp [hr] at h2
        | some v' =>
          rw [wd.2] at hr
          obtain ⟨ne, ev⟩ := opt _ _ hr
          have mem : L.mem s (runVcpuA u) ∈ Z.V := (J.vcRun.run u hu).resolve_left ne
          obtain ⟨y, hy, ytcb, ycall⟩ := vobj _ mem
          have hr' : x.tcbExt.tcbRunVcpu = some (specPtr (L.mem s (runVcpuA u))) := by
            rw [wd.2]; exact some' _ ne
          simp only [Option.bind_eq_bind, Option.bind_some, hr', hy] at h2
          cases hg : y.vcpuTcb with
          | none => simp [hg] at h2
          | some g' =>
            simp only [hg, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            rw [ytcb] at hg
            obtain ⟨gne, eg⟩ := opt _ _ hg
            have gT : L.mem s (L.mem s (runVcpuA u)) ∈ Z.T := (J.vcRun.vtcb _ mem).resolve_left gne
            have caller : L.mem s (wa (L.mem s (runVcpuA u)) 24#u64) = u := J.runBack u hu ne
            refine ⟨y, hy, ?_, ?_⟩
            · rw [ycall, caller, some' u u0, eu]
            · obtain ⟨z, hz, -, -⟩ := vc.tcb _ gT
              have back : L.mem s (wa (L.mem s (L.mem s (runVcpuA u))) 3664#u64) = L.mem s (runVcpuA u) :=
                J.vcBack _ mem gne
              rw [eg, vcpuOfA_of hz, (words _ gT z hz).1, back, some' _ ne]
      | _ => cases h2

/-- `IdleVtA` from the record and the two facts it does not give. -/
theorem JStage3A.idleVtOf {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A}
    {σ : State Unit} {m : McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (slot : vtCapA σ σ.idleThread = some .nullCap) (bound : vcpuOfA σ σ.idleThread = none) : IdleVtA σ := by
  obtain ⟨x, hx, hs⟩ := J.sinv.idleTcb
  refine ⟨⟨x, hx, hs⟩, slot, bound, ?_⟩
  have th := J.finCov.tcb _ x hx
  have mem := (J.j.1.thT _).1 th
  obtain ⟨y, hy, -, hr⟩ := (J.j.2.1 : VcpuCoreA (L := L) Z s σ).tcb _ mem
  rw [specPtr_fl4Ptr, hx] at hy
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
  have nr : x.tcbExt.tcbRunVcpu = none := by
    rw [hr]
    have zero : L.mem s (runVcpuA (fl4Ptr σ.idleThread)) = 0#u64 := by
      refine J.runVcpu.zero mem fun running => ?_
      obtain ⟨z, hz, code, -⟩ := (J.j.1 : JAtZA (L := L) AR Z s a σ m).sch.tcb _ mem
      rw [specPtr_fl4Ptr, hx] at hz
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
      rw [running, hs] at code
      simp [sched.TS_RUNNING_VM, tsCodeA] at code
    unfold optRefA
    rw [if_pos zero]
  unfold runGuestA
  rw [hx]
  simp [nr]

end
end
end Fl4ProofsA64.P3.Sched
