/-
# P2 (AArch64 vcpu run, line P2-A64V gen 5): the HVC exit's `ELR_EL1` fix-up on a guarded store

An HVC exit (`hvc = some (g, elr)`) checks `g = vcpu_guest(vc)` and, after `update_timestamp`, reads and
conditionally rewrites the guest's `ELR_EL1` (`vxTailH`, `vxa_tailH_of`'s `hrd` / `hwr`). The guest's registers
are rule 8's `lock vc` words:

* `VxPre.gregW`: a register of `vc`'s bound guest is written under `lock vc` (`OwnMapV.wpermV_greg`; the read
  side is gen 3's `VxPre.gregR`);
* `vxa_vcpu_guest`: `vcpu_guest(vc)` is `vc`'s `TCB` word (offset 0);
* **`vxa_elr`**: `hrd` and `hwr` of `vxa_tailH_of`, at any state, for the exit's guest, given gen 3's `gbind`
  (`gbind_of`: the bound guest is a TCB whose `VCPU` names `vc`) and a non-null guest (`hg0`: fl4-sync's
  `local_arm_vcpu_run_exit` reports the HVC of the guest that exited, which is bound to `vc`).

No named premises (hypotheses only; `hg0` becomes a [P] of the exit's assembly).
-/
import Fl4ProofsA64.P2.VexitASplit
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}

/-- A register of `vc`'s bound guest: written under `lock vc`, held (rule 8). -/
theorem VxPre.gregW (hK : RegionOKV K) (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) {g : U64}
    (hv0 : vc ≠ 0#u64) (hgt : K.heap g = some .tcb) (hgv : K.vcpuOf g = vc) {j : U64} (hj : j.val < 37) :
    VxWS (st := st) K Locks s (regA g j) := by
  have hgta := P.lay.base.tcbA _ hgt
  obtain ⟨o, ho, e⟩ := regA_eq hgta (r := j) (by omega)
  rw [e]
  refine ⟨field_aligned hgta (by omega) (by omega), Or.inr ?_⟩
  have hl : Locks s (K.vcpuOf g) := by rw [hgv]; exact P.lkv hv0
  exact OwnMapV.wpermV_greg hK hgt (by rw [hgv]; exact hv0) ⟨by omega, by omega⟩ hl

/-- `vcpu_guest(vc)` of a non-null VCPU is its `TCB` word. -/
theorem vxa_vcpu_guest {X : S} {v g : U64} (hv0 : v ≠ 0#u64) (h : localvm.vcpu_guest st X v = ok g) :
    g = L.mem X v := by
  unfold localvm.vcpu_guest at h
  rw [if_neg hv0] at h
  simp only [lift, bind_ok, L.read_eq, vtcb_self] at h
  exact (ok_inj_ff h).symm

/-- **The HVC exit's `ELR_EL1` read and write run the same on the guarded store** (module docstring). -/
theorem vxa_elr (hK : RegionOKV K) (P : VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st (VxWS (st := st) K Locks s)]
    (hv0 : vc ≠ 0#u64)
    (hgb : L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb ∧ K.vcpuOf (L.mem s vc) = vc)
    {g : U64} (hg : localvm.vcpu_guest st s vc = ok g) (hg0 : g ≠ 0#u64) (X1 : S) (elr : U64) :
    obj.Tcb.reg gS g X1 layout.reg.ELR_EL1 = obj.Tcb.reg st g X1 layout.reg.ELR_EL1 ∧
      obj.Tcb.set_reg gS g X1 layout.reg.ELR_EL1 elr = obj.Tcb.set_reg st g X1 layout.reg.ELR_EL1 elr := by
  have eg := vxa_vcpu_guest hv0 hg
  subst eg
  obtain ⟨hgt, hgv⟩ := hgb hg0
  exact ⟨obj.Tcb.reg.guard _ X1 _ (P.gregR hK hv0 hgt hgv (by simp [layout.reg.ELR_EL1])),
    obj.Tcb.set_reg.guard _ X1 _ elr (P.gregW hK hv0 hgt hgv (by simp [layout.reg.ELR_EL1]))⟩

end

end Fl4ProofsA64.P2.PathObl
