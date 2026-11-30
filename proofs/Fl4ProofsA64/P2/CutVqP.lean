/-
# P2 (AArch64 integration, P2-A64X gen 21): **the `vq` slots' paths read no PTE word** (`AvoidP`), first slot

The Architect's ruling of 05:59Z, step 2, the `vq` slots: their paths are stated for `ownV` directly (maximal
read set `VxRS`, which holds the gate's PTE words), so each gets `AvoidP` (`P2/E2EPCutA.lean`: its runs read no
PTE word) and is lifted by `cutLiftP`.

* `vxRS_nPte`: a word of a region other than `.none` is no PTE word (`RegionOKP.none`);
* `vre_nPte`: the five words `arm_vm_entry_ready` reads (this core's `CUR_THREAD`, the current thread's `STATE`,
  `RUN_VCPU` and `BOUND_NTFN`, the bound notification's `TAIL_STATE`) lie in a node, TCB or notification region;
* **`vre_avoidP`**: `AvoidP` for `vre_localPathX` (`acc` by `localvm.arm_vm_entry_ready.guard` at the cut read set;
  no declining run, `Acc = True`; `prog` by `IsProg.on`).

Premises: `RegionOKP` [J] (the layout's). No [W]. New module; no existing statement changes.
-/
import Fl4ProofsA64.P2.CutVtA
import Fl4ProofsA64.P2.E2EPCutA
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.E2EVA
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2.PathObl
open Fl4ProofsA64.P2.OwnMap (KLayout region fld)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV)
open Fl4ProofsA64.P2.OwnMapP (KLayoutP RegionOKP)

noncomputable section

/-- A word of a region other than `.none` is no PTE word. -/
theorem vxRS_nPte {Kp : KLayoutP} (hKp : RegionOKP Kp) {b : U64} (h : region Kp.toKLayout b ≠ .none) :
    b ∉ Kp.ptes :=
  fun hp => h (hKp.none b hp)

section vre
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}

/-- **The words `arm_vm_entry_ready` reads lie in a region** (module docstring). -/
theorem vre_nPte {Kp : KLayoutP} (hKp : RegionOKP Kp) {s : S}
    (P : VrePre st Kp.toKLayoutV T Cs Ω H Sg Rp Scs Nt Z Ac s) (n : U64) :
    L.nodeAt s (L.cpu s) layout.node.CUR_THREAD ∉ Kp.ptes ∧ stA (L.curW s) ∉ Kp.ptes ∧
      runVcpuA (L.curW s) ∉ Kp.ptes ∧ boundA (L.curW s) ∉ Kp.ptes ∧
      (L.mem s (boundA (L.curW s)) = n → n ≠ 0#u64 →
        core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE ∉ Kp.ptes) := by
  have B := P.toVBase
  have hcT : L.curW s ∈ T := B.cT
  have ht := B.hT _ hcT
  have tw : ∀ k : U64, 224 ≤ k.val → k.val < 4096 → fld (L.curW s) k ∉ Kp.ptes := fun k h1 h2 =>
    vxRS_nPte hKp (by rw [B.lay.base.tcbw _ ht k h1 h2]; intro e; cases e)
  refine ⟨vxRS_nPte hKp (by rw [B.nodeReg _ (by rw [curth_val]; omega)]; intro e; cases e),
    by rw [stA_eq]; exact tw 3328#u64 (by simp) (by simp), tw 3672#u64 (by simp) (by simp),
    tw 3368#u64 (by simp) (by simp), fun hb hn => ?_⟩
  subst hb
  have hNt := P.bxi.2.2.1.2.2.bnd _ hcT hn
  have hv : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]
  exact vxRS_nPte hKp (by rw [P.ntw _ hNt _ (by rw [hv]; omega)]; intro e; cases e)

variable {A : Type} (ar : machine.Arch A) (hm : E2E.MasksWr st)

/-- **`AvoidP` for `arm_vm_entry_ready`** (module docstring). Premises: `RegionOKP` [J]. No [W]. -/
theorem vre_avoidP {Kp : KLayoutP} (hKp : RegionOKP Kp) {j : VreArgA S} {m : U64 → U64}
    (hK : RegionOKV Kp.toKLayoutV) (hU : UserOKV Kp.toKLayoutV) (h : VrePremVB st j Kp.toKLayoutV m) :
    E2EPA.AvoidP Kp (vre_localPathX ar hm hK hU h) where
  acc := fun s a r B _ hr _ => by
    have P : VrePre st Kp.toKLayoutV j.x.T j.x.Cs j.x.Ω j.x.H j.x.Sg j.x.Rp j.x.Scs j.x.Nt j.x.Z j.x.Ac s :=
      ⟨B, h.lv.ntw⟩
    change vreBody S j.n ar st s a = ok r at hr
    change vreBody S j.n ar (guard st (rsE (· ∈ Kp.ptes) (VxRS (st := st) Kp.toKLayoutV j.x.Locks) s)
      (fun _ => False)) s a = ok r
    obtain ⟨h1, h2, h3, h4, h5⟩ := vre_altR (Locks := j.x.Locks) (cls := OwnMap.cls Kp.toKLayout)
      (ko := OwnMap.ko Kp.toKLayout m) (User := (· ∈ Kp.user)) hK P (Alt.refl (st := st) s) j.n
    obtain ⟨n1, n2, n3, n4, n5⟩ := vre_nPte hKp P j.n
    simp only [vreBody] at hr ⊢
    rw [localvm.arm_vm_entry_ready.guard (R := rsE (· ∈ Kp.ptes) (VxRS (st := st) Kp.toKLayoutV j.x.Locks) s)
      (gS := guard st (rsE (· ∈ Kp.ptes) (VxRS (st := st) Kp.toKLayoutV j.x.Locks) s) (fun _ => False)) s j.n
      ⟨h1, n1⟩ ⟨h2, n2⟩ ⟨h3, n3⟩ ⟨h4, n4⟩ (fun hb hn => ⟨h5 hb hn, n5 hb hn⟩)]
    exact hr
  dec := fun _ _ _ _ _ _ hn => absurd trivial hn
  prog := IsProg.on (vre_isProg S j.n) _ _ _

end vre

end

end Fl4ProofsA64.P2.E2EVA
