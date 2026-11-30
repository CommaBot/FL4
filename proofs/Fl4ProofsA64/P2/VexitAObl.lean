/-
# P2 (AArch64 vcpu run, line P2-A64V gen 2): the `ARMVCPURun` exit path's obligations under rules 7 and 8

`localvm.handle_arm_vcpu_run_exit_local` (`vexitABody`, `P2/VcpuRunProg.lean`) for the map `OwnMapV.ownV K`, the
value classes `OwnMap.cls` / `OwnMap.ko` of the base layout, user memory `K.user`, `ReadSet = VxRS`,
`WriteSet = VxWS`, `DecSet = VmDS` and `Pre = VxPre` (`P2/VexitAPre.lean`):

* `vxa_within`: every run from an entry state is the same run on `guard st VxRS VxWS` (accepted: `hacc`) or on
  `guard st VxRS VmDS` (declined: `vexitA_dec_gs` with `vxa_rd0` / `vxa_rd1`), so it reads only `VxRS` words;
* `vxa_alt`: a run from an alternative (`PathObl.Alt` for `VxRS`) answers as the entry's (`interp_agr`), with the
  same accesses: the exit makes **no racy read** (it never calls `remote_tcb_stall`);
* **`vxa_dec_alt`**: `PathObl.dec_alt`; **`vxa_readOnce`**: `E2E.ReadOnce`; **`vxa_pathObl`**,
  **`vxa_pathSide`**, **`vxa_localPath`** (an `E2E.LocalPath` for `ownV`).

Premises of `vxa_localPath`: `hacc` [W] (the accepted run is the same on `guard st VxRS VxWS`: `PathObl.acc`) and
`hmove` [W] (the accepted run is the same on `mguard` for `StepOK`: `PathObl.move`'s accepted half), the accepted
half of the path (module docstring of the handoff: `complete_run` / `check_budget` / `finish`'s guards at the
post-`update_timestamp` state); `huf` [J] (`VxPre` and the sets survive a user write, `PathSide.user_free`);
`MasksWr` [P], `RegionOKV` / `UserOKV` / `VxLay` [J], `P0.ArchTotal`; `VxPre`'s fields. The decline half,
`read_own` / `write_own` / `aligned` and the read-once property of declined runs need nothing beyond `VxPre`.

Gen 7 (dedupe, statements unchanged): the assembly is proved once for any `Pre` with `hP : Pre s → VxPre … s`
(`vxa_withinG`, `vxa_altG`, `vxa_dec_altG`, `vxa_readOnceG`, `vxa_pathOblG`, `vxa_pathSideG`, `vxa_localPathG`);
gen 2's theorems above are its `Pre = VxPre` instances, gen 6's `…R` (`P2/VexitALP.lean`) its `Pre = VxPreR` ones.
-/
import Fl4ProofsA64.P2.VexitAPre
import Fl4ProofsA64.P2.VcpuRunProg
import Fl4ProofsA64.P2.OnceWithin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV stepOKV_of_stepOK)

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {ar : machine.Arch A}
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc stop w1 w2 w3 : U64} {hvc : Option (obj.Tcb × U64)}

/-- The exit body as a function of the store (`PathObl`'s `f`). -/
abbrev vxaF (ar : machine.Arch A) (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) :
    machine.Store S → S → A → Result (Bool × S × A) :=
  fun m s a => localvm.handle_arm_vcpu_run_exit_local m ar s a vc stop w1 w2 w3 hvc

/-- The exit tree. -/
abbrev vxaP (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) : SProg (Bool) :=
  R.localvm.handle_arm_vcpu_run_exit_local vc stop w1 w2 w3 hvc

theorem vxa_eq (m : machine.Store S) (x : S) (a : A) :
    localvm.handle_arm_vcpu_run_exit_local m ar x a vc stop w1 w2 w3 hvc = interp m ar (vxaP vc stop w1 w2 w3 hvc) x a :=
  congrFun (congrFun (vexitA_isProg S vc stop w1 w2 w3 hvc A ar m) x) a

variable (st K Locks) in
/-- `PathObl.acc` for the exit (the premise `hacc`). -/
def VxAcc (ar : machine.Arch A) (Pre : S → Prop) (vc stop w1 w2 w3 : U64) (hvc : Option (obj.Tcb × U64)) : Prop :=
  ∀ s a r, Pre s → localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r → r.1 = true →
    localvm.handle_arm_vcpu_run_exit_local (guard st (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s)) ar s a
      vc stop w1 w2 w3 hvc = ok r

/-- A write of this core's timestamp word passes `ownV`'s per-write check. -/
theorem vxa_stepOK (hK : RegionOKV K) (hU : UserOKV K) {s : S} (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (m0 : U64 → U64) {x : S} {b v : U64} (hb : VmDS (st := st) s b) :
    StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s)
      (L.mem x) (L.mem (L.wr x b v)) := by
  have ha : Aligned b := vxa_aligned s b P (Or.inr hb)
  have hr : region K.toKLayout b = .node (L.cpu s) := by
    rcases hb with rfl | rfl
    · exact P.toVBase.nodeReg _ (by simp [layout.node.CUR_TIME])
    · exact P.toVBase.nodeReg _ (by simp [layout.node.CONSUMED])
  exact stepOKV_of_stepOK hK (stepOK_node hK.base hU.base P.lay.base ha hr)

/-! ### The assembly for any `Pre` implying `VxPre` (gen 7: gen 2's `Pre = VxPre` and gen 6's `Pre = VxPreR` are
its instances) -/

/-- `vxa_within` for any `Pre` with `hP : Pre s → VxPre … s`. -/
theorem vxa_withinG {Pre : S → Prop} (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) {s : S} (P : Pre s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc)
    {a : A} {r : Bool × S × A} (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r) :
    (r.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vxaP vc stop w1 w2 w3 hvc) s a) ∨
    (r.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vxaP vc stop w1 w2 w3 hvc) s a) := by
  by_cases hb : r.1 = true
  · have hg := hacc s a r P h hb
    rw [vxa_eq] at hg
    exact Or.inl ⟨hb, (interp_guard _ s a r hg).2⟩
  · have B := (hP s P).toVBase
    have hg : localvm.handle_arm_vcpu_run_exit_local (guard st (VxRS (st := st) K Locks s) (VmDS (st := st) s)) ar
        s a vc stop w1 w2 w3 hvc = ok r :=
      vexitA_dec_gs ar (vxa_rd0 hK B (hP s P).vcK) (Or.inl rfl) (Or.inr rfl) (fun X1 a1 eu => vxa_rd1 hK B hA eu) h hb
    rw [vxa_eq] at hg
    exact Or.inr ⟨hb, (interp_guard _ s a r hg).2⟩

/-- `vxa_alt` for any `Pre` implying `VxPre`. -/
theorem vxa_altG {Pre : S → Prop} (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (m0 : U64 → U64) (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) {s s' : S} (P : Pre s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc)
    (Al : Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) s s')
    {a : A} {r' : Bool × S × A}
    (h' : localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r') :
    (r'.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vxaP vc stop w1 w2 w3 hvc) s' a) ∨
    (r'.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vxaP vc stop w1 w2 w3 hvc) s' a) := by
  have G : Agr st (VxRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  have hz := vexitA_noZero vc stop w1 w2 w3 hvc
  obtain ⟨r0, h0, -⟩ := spec_ex_fd (P0.localvm.handle_arm_vcpu_run_exit_local.p0 st ar s a vc stop w1 w2 w3 hvc L.total hA)
  have e0 := h0
  rw [vxa_eq] at h0 h'
  have same : ∀ {W : U64 → Prop}, (∀ b, W b → Aligned b) →
      Within st ar (VxRS (st := st) K Locks s) W (vxaP vc stop w1 w2 w3 hvc) s a →
      r'.1 = r0.1 ∧ Within st ar (VxRS (st := st) K Locks s) W (vxaP vc stop w1 w2 w3 hvc) s' a := by
    intro W hWa hW
    obtain ⟨y', hy, -, hW'⟩ := interp_agr hmk (fun _ hq => hq.1) hWa _ hz s s' a r0 G hW h0
    rw [hy] at h'
    exact ⟨by rw [← ok_inj_ff h'], hW'⟩
  rcases vxa_withinG hA hK hP P hacc e0 with ⟨hb, hW⟩ | ⟨hb, hW⟩
  · obtain ⟨e, hW'⟩ := same (fun _ hq => hq.1) hW
    exact Or.inl ⟨e.trans hb, hW'⟩
  · obtain ⟨e, hW'⟩ := same (fun b hq => vxa_aligned s b (hP s P) (Or.inr hq)) hW
    exact Or.inr ⟨fun h1 => hb (e ▸ h1), hW'⟩

/-- `vxa_dec_alt` for any `Pre` implying `VxPre`. -/
theorem vxa_dec_altG {Pre : S → Prop} (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hU : UserOKV K) (m0 : U64 → U64) (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc) :
    ∀ s a r, Pre s →
      localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r → ¬ (r.1 = true) →
      ∀ s' r', Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
          s s' →
        localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r' →
        ¬ (r'.1 = true) ∧
        localvm.handle_arm_vcpu_run_exit_local (guard st (fun _ => True) (VmDS (st := st) s)) ar s' a
          vc stop w1 w2 w3 hvc = ok r' ∧
        localvm.handle_arm_vcpu_run_exit_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
          (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a
          vc stop w1 w2 w3 hvc = ok r' := by
  intro s a r P h hr s' r' Al h'
  have hz := vexitA_noZero vc stop w1 w2 w3 hvc
  have G : Agr st (VxRS (st := st) K Locks s) s s' := ⟨Al.cpu, Al.ksb, Al.masks, Al.read⟩
  -- the alternative declines too: the entry's run is matched from `s'`
  rcases vxa_withinG hA hK hP P hacc h with ⟨hb, -⟩ | ⟨-, hW⟩
  · exact absurd hb hr
  have h0 := h
  rw [vxa_eq] at h0
  obtain ⟨y', hy, -, hW'⟩ := interp_agr hmk (fun _ hq => hq.1) (fun b hq => vxa_aligned s b (hP s P) (Or.inr hq))
    _ hz s s' a r G hW h0
  have h'' := h'
  rw [vxa_eq, hy] at h''
  have hna : ¬ (r'.1 = true) := by rw [(ok_inj_ff h'').symm]; exact hr
  rw [vxa_eq] at h'
  refine ⟨hna, ?_, ?_⟩
  · rw [vxa_eq]
    exact interp_guard_of _ hz s' a r' (Within.mono (fun _ _ => trivial) (fun _ h => h) _ s' a hW') h'
  · rw [vxa_eq]
    exact interp_mguard_of (W := VmDS (st := st) s) (fun x b v hb => vxa_stepOK hK hU (hP s P) m0 hb) _ hz s' a r'
      hW' h'

/-- `vxa_readOnce` for any `Pre` implying `VxPre`. -/
theorem vxa_readOnceG {Pre : S → Prop} (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (m0 : U64 → U64) (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc) :
    E2E.ReadOnce st ar (vxaP vc stop w1 w2 w3 hvc) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      Pre (VxRS (st := st) K Locks) := by
  intro s s' a r P Al h
  have hz := vexitA_noZero vc stop w1 w2 w3 hvc
  have h' : localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r := by rw [vxa_eq]; exact h
  rcases vxa_altG hmk hA hK m0 hP P hacc Al h' with ⟨-, hW⟩ | ⟨-, hW⟩ <;>
    exact once_of_within (User := (· ∈ K.user)) (fun q hq => hq.2.1) _ hz ∅ ∅ s' a r hW h

/-- **Every entry run reads only `VxRS` words**: accepted by `hacc`, declined by `vexitA_dec_gs`. -/
theorem vxa_within (hA : P0.ArchTotal ar) (hK : RegionOKV K) {s : S}
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    {a : A} {r : Bool × S × A} (h : localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r) :
    (r.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vxaP vc stop w1 w2 w3 hvc) s a) ∨
    (r.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vxaP vc stop w1 w2 w3 hvc) s a) :=
  vxa_withinG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hA hK (fun _ h => h) P hacc h

/-- **An alternative's run answers as the entry's, with the same accesses** (`interp_agr`). -/
theorem vxa_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (m0 : U64 → U64) {s s' : S}
    (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (Al : Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) s s')
    {a : A} {r' : Bool × S × A}
    (h' : localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r') :
    (r'.1 = true ∧ Within st ar (VxRS (st := st) K Locks s) (VxWS (st := st) K Locks s) (vxaP vc stop w1 w2 w3 hvc) s' a) ∨
    (r'.1 ≠ true ∧ Within st ar (VxRS (st := st) K Locks s) (VmDS (st := st) s) (vxaP vc stop w1 w2 w3 hvc) s' a) :=
  vxa_altG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK m0 (fun _ h => h) P hacc Al h'

/-- **`PathObl.dec_alt` for the exit.** -/
theorem vxa_dec_alt (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc) :
    ∀ s a r, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s →
      localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r → ¬ (r.1 = true) →
      ∀ s' r', Alt st (VxRS (st := st) K Locks s) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
          s s' →
        localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r' →
        ¬ (r'.1 = true) ∧
        localvm.handle_arm_vcpu_run_exit_local (guard st (fun _ => True) (VmDS (st := st) s)) ar s' a
          vc stop w1 w2 w3 hvc = ok r' ∧
        localvm.handle_arm_vcpu_run_exit_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
          (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s' a
          vc stop w1 w2 w3 hvc = ok r' :=
  vxa_dec_altG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hU m0 (fun _ h => h) hacc

/-- **`ReadOnce` for the exit**: every run from an alternative reads only `VxRS` words (`vxa_alt`), none racy. -/
theorem vxa_readOnce (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc) :
    E2E.ReadOnce st ar (vxaP vc stop w1 w2 w3 hvc) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) (VxRS (st := st) K Locks) :=
  vxa_readOnceG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK m0 (fun _ h => h) hacc

variable (st K Locks) in
/-- `PathObl.move`'s accepted half for the exit (the premise `hmove`). -/
def VxMove (ar : machine.Arch A) (Pre : S → Prop) (m0 : U64 → U64) (vc stop w1 w2 w3 : U64)
    (hvc : Option (obj.Tcb × U64)) : Prop :=
  ∀ s a r, Pre s → localvm.handle_arm_vcpu_run_exit_local st ar s a vc stop w1 w2 w3 hvc = ok r → r.1 = true →
    localvm.handle_arm_vcpu_run_exit_local (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s a
      vc stop w1 w2 w3 hvc = ok r

/-- `vxa_pathObl` for any `Pre` implying `VxPre`. -/
theorem vxa_pathOblG {Pre : S → Prop} (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hU : UserOKV K) (m0 : U64 → U64) (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc) (hmove : VxMove st K Locks ar Pre m0 vc stop w1 w2 w3 hvc) :
    PathObl st (vxaF ar vc stop w1 w2 w3 hvc) (fun b => b = true) (ownV K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) Locks Pre
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) where
  acc := hacc
  dec_alt := vxa_dec_altG hmk hA hK hU m0 hP hacc
  read_own := fun s x P => vxa_read_own s x (hP s P)
  write_own := fun s x P => vxa_write_own hK s x (hP s P)
  aligned := fun s x P => vxa_aligned s x (hP s P)
  move := by
    intro s a r P h
    by_cases hb : r.1 = true
    · exact hmove s a r P h hb
    · exact (vxa_dec_altG hmk hA hK hU m0 hP hacc s a r P h hb s r (Alt.refl s) h).2.2

/-- `vxa_pathSide` for any `Pre` implying `VxPre`. -/
theorem vxa_pathSideG {Pre : S → Prop} (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hLay : VxLay K) (m0 : U64 → U64) (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc)
    (huf : ∀ s b v, Pre s → b ∈ K.user → Aligned b → Pre (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    PathSide st (vxaF ar vc stop w1 w2 w3 hvc) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      Locks Pre (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) where
  read_aligned := by
    intro s s' a r P Al h'
    change localvm.handle_arm_vcpu_run_exit_local st ar s' a vc stop w1 w2 w3 hvc = ok r at h'
    show localvm.handle_arm_vcpu_run_exit_local _ ar s' a vc stop w1 w2 w3 hvc = ok r
    have hz := vexitA_noZero vc stop w1 w2 w3 hvc
    have h1 := h'
    rw [vxa_eq] at h1 ⊢
    rcases vxa_altG hmk hA hK m0 hP P hacc Al h' with ⟨-, hW⟩ | ⟨-, hW⟩ <;>
      exact interp_guard_of _ hz s' a r (Within.mono (fun _ hq => hq.1) (fun _ _ => trivial) _ s' a hW) h1
  rs_aligned := fun _ _ _ h => h.1
  ko_aligned := fun x hx => vm_ko_aligned hK.base hLay.base m0 x hx
  user_free := huf

/-- `vxa_localPath` for any `Pre` implying `VxPre`. -/
def vxa_localPathG {Pre : S → Prop} (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (hU : UserOKV K) (hLay : VxLay K) (m0 : U64 → U64)
    (hP : ∀ s, Pre s → VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    (hacc : VxAcc st K Locks ar Pre vc stop w1 w2 w3 hvc) (hmove : VxMove st K Locks ar Pre m0 vc stop w1 w2 w3 hvc)
    (huf : ∀ s b v, Pre s → b ∈ K.user → Aligned b → Pre (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := vexitABody S vc stop w1 w2 w3 hvc
  p := vxaP vc stop w1 w2 w3 hvc
  Acc := fun b => b = true
  Locks := Locks
  Pre := Pre
  RS := VxRS (st := st) K Locks
  WS := VxWS (st := st) K Locks
  DS := VmDS (st := st)
  isProg := IsProg.on (vexitA_isProg S vc stop w1 w2 w3 hvc) ar st _
  obl := vxa_pathOblG hmk hA hK hU m0 hP hacc hmove
  side := vxa_pathSideG hmk hA hK hLay m0 hP hacc huf
  once := vxa_readOnceG hmk hA hK m0 hP hacc
  total := fun s a => by
    obtain ⟨r, e, -⟩ := spec_ex_fd
      (P0.localvm.handle_arm_vcpu_run_exit_local.p0 st ar s a vc stop w1 w2 w3 hvc L.total hA)
    exact ⟨r, e⟩
  masks := hmk

/-- **`PathObl` for the exit**, its accepted half the premises `hacc` / `hmove` [W]. -/
theorem vxa_pathObl (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (hmove : VxMove st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) m0 vc stop w1 w2 w3 hvc) :
    PathObl st (vxaF ar vc stop w1 w2 w3 hvc) (fun b => b = true) (ownV K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) Locks (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc)
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) :=
  vxa_pathOblG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hU m0 (fun _ h => h) hacc hmove

/-- **`PathSide` for the exit**, `user_free` the premise `huf` [J]. -/
theorem vxa_pathSide (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hLay : VxLay K)
    (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (huf : ∀ s b v, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    PathSide st (vxaF ar vc stop w1 w2 w3 hvc) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)
      Locks (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc)
      (VxRS (st := st) K Locks) (VxWS (st := st) K Locks) (VmDS (st := st)) :=
  vxa_pathSideG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hLay m0 (fun _ h => h) hacc huf

/-- **The `ARMVCPURun` exit as an `E2E.LocalPath` for `ownV`** (module docstring: premises `hacc` / `hmove` [W],
`huf` [J]). -/
def vxa_localPath (hmk : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hLay : VxLay K) (m0 : U64 → U64)
    (hacc : VxAcc st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) vc stop w1 w2 w3 hvc)
    (hmove : VxMove st K Locks ar (VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) m0 vc stop w1 w2 w3 hvc)
    (huf : ∀ s b v, VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s → b ∈ K.user → Aligned b →
      VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
      VxRS (st := st) K Locks (L.wr s b v) = VxRS (st := st) K Locks s ∧
      VxWS (st := st) K Locks (L.wr s b v) = VxWS (st := st) K Locks s ∧
      VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) :=
  vxa_localPathG (Pre := VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc) hmk hA hK hU hLay m0
    (fun _ h => h) hacc hmove huf

end

end Fl4ProofsA64.P2.PathObl
