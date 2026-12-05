/-
P3 (aarch64, A64-P3 non-vacuity witness 2, line archsw, part 2): **`set_vm_root` on the model arch, arm by arm.**

What FL4's `vspace.set_vm_root` does to the model's root log (`P3/A64ArchSwA`), from the code alone
(`P1/VmRootRd` names its pieces: `set_vm_root_split`, `vmHead`, `vmTail`, `s2Arm`), and the facts of the joint record
`JAtZAX` that tie the words it reads to the spec:

* code level: `s2Arm_nonEpt` (a non-`Ept` VTABLE cap clears Stage 2), `vmHead_nonRoot` (a cap that is not a mapped `Pml4`
  is the kernel root), `vmTail_notRun` (the tail is a no-op off `TS_RUNNING_VM`), `svr_bound` (a bound VCPU: kernel root,
  then Stage 2), `svr_global` (no bound VCPU, a non-root VTABLE cap, not running: the kernel root);
* record level: `J_vtcap` (the VTABLE slot's cap is related to the spec's `vtCapA`), `J_vcpu` (the bound-VCPU word is zero
  iff the spec's `vcpuOfA` is `none`), `J_state` (the STATE word is the spec's `tsCodeA`), `tsCodeA_eq8`;
* spec level: `nonRoot_vmRoot`, `nonEpt_s2Root` (a related cap that is no mapped `Pml4` / no `Ept` gives the global root /
  no Stage-2 root).

Named premises: none new (the kernel-root tie `hk` of `P3/A64ArchSwA` stays a parameter). New module.
-/
import Fl4ProofsA64.P3.A64ArchSwA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit2
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## Code level -/

/-- A VTABLE cap that is no `Ept` clears Stage 2. -/
theorem s2Arm_nonEpt (s : S) (a : WA) (c : capability.Cap) (h : ∀ p i b asid x, c ≠ .Ept p i b asid x) :
    s2Arm (st := st) AR1 s a c = ok (s, { a with s2 := (0#u64, 0#u64) }) := by
  cases c <;> first | (simp only [s2Arm, ar1_setStage2, bind_ok]; done) | exact absurd rfl (h _ _ _ _ _)

/-- A VTABLE cap that is no mapped `Pml4` installs the kernel root. -/
theorem vmHead_nonRoot (s : S) (a : WA) (t : U64) (c : capability.Cap) (h : ∀ p asid, c ≠ .Pml4 p true asid) :
    vmHead (st := st) AR1 s a t c = vspace.set_kernel_vm_root st AR1 s a := by
  cases c <;> first | rfl | (rename_i p b asid; cases b <;> first | rfl | exact absurd rfl (h _ _))

theorem ts_running_eq : sched.TS_RUNNING_VM = 8#u64 := by unfold sched.TS_RUNNING_VM; rfl

theorem tcb_state_eq (s : S) (t : U64) : obj.Tcb.state st t s = ok (L.mem s (stA t)) := by
  unfold obj.Tcb.state stA
  simp only [lift, bind_ok, L.read_eq]

/-- Off `TS_RUNNING_VM` the tail of `set_vm_root` does nothing. -/
theorem vmTail_notRun (s : S) (a : WA) (t : U64) (h : L.mem s (stA t) ≠ 8#u64) :
    vmTail (st := st) AR1 s a t = ok (s, a) := by
  unfold vmTail
  rw [tcb_state_eq, bind_ok, if_neg (by rw [ts_running_eq]; exact h)]

/-- **A bound VCPU**: kernel root, then Stage 2 (a non-`Ept` VTABLE cap clears it). -/
theorem svr_bound (s : S) (a : WA) (t : U64) (hb : L.mem s (vcA t) ≠ 0#u64)
    (hne : ∀ p i b asid x, capA st s (vtA t) ≠ .Ept p i b asid x) :
    vspace.set_vm_root st AR1 s a t =
      ok (s, { a with hi := (0#u64, 0#u64), s1 := (L.mem s (krA (st := st) s), 0#u64), s2 := (0#u64, 0#u64) }) := by
  rw [set_vm_root_split, eq_of_spec_fd (vcpu.bound.spec (L := L) s t)]
  simp only [bind_ok]
  rw [if_pos (by simpa [vcA] using hb), skvr_res]
  simp only [bind_ok]
  show vspace.set_stage2_root st AR1 s _ t = _
  rw [set_stage2_root_unf (st := st) AR1, capA_eq, bind_ok, s2Arm_nonEpt _ _ _ hne]

/-- **No bound VCPU, a non-root VTABLE cap, not running**: the kernel root. -/
theorem svr_global (s : S) (a : WA) (t : U64) (hb : L.mem s (vcA t) = 0#u64)
    (hnr : ∀ p asid, capA st s (vtA t) ≠ .Pml4 p true asid) (hrun : L.mem s (stA t) ≠ 8#u64) :
    vspace.set_vm_root st AR1 s a t =
      ok (s, { a with hi := (0#u64, 0#u64), s1 := (L.mem s (krA (st := st) s), 0#u64) }) := by
  rw [set_vm_root_split, eq_of_spec_fd (vcpu.bound.spec (L := L) s t)]
  simp only [bind_ok]
  rw [if_neg (by unfold vcA at hb; simp [hb]), capA_eq, bind_ok, vmHead_nonRoot _ _ _ _ hnr, skvr_res]
  simp only [bind_ok]
  exact vmTail_notRun s _ t hrun

/-! ## Record level -/

variable {AR : WA → HwRootA → Prop} {Z : XSetsA} {s : S} {a : WA} {σ : State Unit} {m : McState}

/-- The VTABLE slot's cap, related to the spec's. -/
theorem J_vtcap (J : JAtZAX (L := L) AR Z s a σ m) {t : U64} (ht : t ∈ Z.T) :
    ∃ ac, vtCapA σ (specPtr t) = some ac ∧ CapEqA (capA st s (vtA t)) ac := by
  obtain ⟨x, hk, hs⟩ := J.1.st.tcb t ((J.1.thT t).2 ht)
  obtain ⟨ac, e, hrel⟩ := hs 1 (by unfold tcbSlotsA; omega)
  have h1 : layout.tcb.SLOT_VTABLE.val = 1 := by unfold layout.tcb.SLOT_VTABLE; rfl
  have ev : vtA t = slotAddrA (specPtr t) (BitVec.ofNat 64 1) := by
    have h2 := okinj ((slot_vt t).symm.trans (tcb_slot_val t layout.tcb.SLOT_VTABLE))
    rw [h2, slotIdx_addrA, h1]
  refine ⟨ac, ?_, ?_⟩
  · unfold vtCapA; rw [hk]; exact e
  · rw [ev]; exact hrel.2

/-- The bound-VCPU word is zero iff the spec thread has no VCPU. -/
theorem J_vcpu (J : JAtZAX (L := L) AR Z s a σ m) {t : U64} (ht : t ∈ Z.T) :
    vcpuOfA σ (specPtr t) = none ↔ L.mem s (vcA t) = 0#u64 := by
  obtain ⟨x, hk, hv, -⟩ := J.2.1.tcb t ht
  unfold vcpuOfA; rw [hk]
  show x.tcbArch.tcbVcpu = none ↔ _
  rw [hv]
  unfold optRefA vcA
  split_ifs with h <;> simp [h]

theorem tsCodeA_eq8 (x : ThreadState) : tsCodeA x = 8 ↔ x = .ext .runningVM := by
  cases x with
  | ext e => cases e; simp [tsCodeA]
  | _ => simp [tsCodeA]

/-- The STATE word is the spec's state code: `TS_RUNNING_VM` iff the spec thread is running a guest. -/
theorem J_state (J : JAtZAX (L := L) AR Z s a σ m) {t : U64} (ht : t ∈ Z.T) :
    runningVmA σ (specPtr t) ↔ L.mem s (stA t) = 8#u64 := by
  obtain ⟨x, hk, hv, -⟩ := J.1.sch.tcb t ht
  unfold runningVmA
  constructor
  · rintro ⟨y, hy, hys⟩
    rw [hk] at hy
    obtain rfl : x = y := by cases hy; rfl
    apply UScalar.eq_of_val_eq
    rw [hv, hys]; rfl
  · intro h
    refine ⟨x, hk, (tsCodeA_eq8 _).1 ?_⟩
    rw [← hv, h]; rfl

/-! ## Spec level -/

/-- A cap that is no mapped `Pml4` gives the global root. -/
theorem nonRoot_vmRoot {ac : Cap} {c : capability.Cap} (h : CapEqA c ac) (hnr : ∀ p asid, c ≠ .Pml4 p true asid)
    (σ' : State Unit) (t : ObjRef) (hv : vtCapA σ' t = some ac) :
    vmRootA σ' t = ⟨σ'.archState.armUsGlobalVspace, none⟩ := by
  unfold vmRootA; rw [hv]
  rcases h.eq_or_pt with e | ⟨p', asid', va', e⟩
  · subst e
    cases c with
    | Pml4 p b asid => cases b; rfl; exact absurd rfl (hnr _ _)
    | Frame p sz r dev m ept asid va => cases ept <;> rfl
    | _ => rfl
  · subst e; rfl

/-- A cap that is no `Ept` gives no Stage-2 root. -/
theorem nonEpt_s2Root {ac : Cap} {c : capability.Cap} (h : CapEqA c ac) (hne : ∀ p i b asid x, c ≠ .Ept p i b asid x)
    (σ' : State Unit) (t : ObjRef) (hv : vtCapA σ' t = some ac) :
    vmS2RootA σ' t = none := by
  unfold vmS2RootA; rw [hv]
  rcases h.eq_or_pt with e | ⟨p', asid', va', e⟩
  · subst e
    cases c with
    | Ept p i b asid x => exact absurd rfl (hne _ _ _ _ _)
    | Frame p sz r dev m ept asid va => cases ept <;> rfl
    | _ => rfl
  · subst e; rfl

end

end

end Fl4ProofsA64.P3.Wit2
