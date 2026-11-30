/-
# P2 (AArch64 vm timer, line P2-A64VT gen 1): `arm_vm_entry_ready` as an `E2E.LocalPath` under `ownV`

* `vre_isProg` / `vre_noZero`: the body `vreBody` (`P2/VreA.lean`) is the generated tree
  `R.localvm.arm_vm_entry_ready n` (`P2/ProgGenVt0.lean`);
* `vre_readOnce`: `ReadOnce` (every read of a run from an alternative state is a `VxRS` word of the entry, none a
  user word: `once_of_guardG`);
* **`vre_localPathG`**: `E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user)`
  with `Pre = VrePre`, `RS = VxRS`, `WS = DS = ∅`, `Acc = True`.

Premises: `VrePre`'s fields (`VBase`'s [J] / [P], `ntw` [J]); `RegionOKV` / `UserOKV` / `VxLay` [J]; [P]
`MasksWr`; [J] `hEU` (`VrePre` survives an aligned user write); [P] `hlk` (the locks survive it). No [W].
-/
import Fl4ProofsA64.P2.VreA
import Fl4ProofsA64.P2.ProgGenVtTop
import Fl4ProofsA64.P2.OnceGuard
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV)

noncomputable section

theorem vre_isProg (S : Type) (n : U64) : IsProg (vreBody S n) (R.localvm.arm_vm_entry_ready n) := by
  intro A ar m
  funext s a
  rw [R.localvm.arm_vm_entry_ready_eq]
  rfl

theorem vre_noZero (n : U64) : NoZero (R.localvm.arm_vm_entry_ready n) := R.localvm.arm_vm_entry_ready_nz n

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) (n : U64)

/-- **`ReadOnce` of `arm_vm_entry_ready`** (module docstring). -/
theorem vre_readOnce (hK : RegionOKV K) (m0 : U64 → U64) :
    E2E.ReadOnce st ar (R.localvm.arm_vm_entry_ready n) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0)
      (· ∈ K.user) (VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac) (VxRS (st := st) K Locks) := by
  intro s s' a r P Al h
  have hp := vre_isProg S n
  have hg : interp (guard st (VxRS (st := st) K Locks s) (fun _ => False)) ar (R.localvm.arm_vm_entry_ready n)
      s' a = ok r := by
    have e1 : interp (guard st (VxRS (st := st) K Locks s) (fun _ => False)) ar (R.localvm.arm_vm_entry_ready n)
        s' a = vreBody S n ar (guard st (VxRS (st := st) K Locks s) (fun _ => False)) s' a :=
      (congrFun (congrFun (hp A ar _) s') a).symm
    have e2 : interp st ar (R.localvm.arm_vm_entry_ready n) s' a = vreBody S n ar st s' a :=
      (congrFun (congrFun (hp A ar st) s') a).symm
    rw [e1, vre_guard_at (R := VxRS (st := st) K Locks s)
      (gS := guard st (VxRS (st := st) K Locks s) (fun _ => False)) ar n hK P (vre_altR hK P Al n)
      (fun _ h => h) a, ← e2]
    exact h
  exact once_of_guardG (fun _ h => h.2.1) _ (vre_noZero n) ∅ ∅ s' a r hg

/-- **`arm_vm_entry_ready` is a local path under `ownV`** (module docstring). -/
def vre_localPathG (hK : RegionOKV K) (hU : UserOKV K) (hLay : VxLay K)
    (hm : E2E.MasksWr st) (m0 : U64 → U64)
    (hEU : ∀ s b v, VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s → b ∈ K.user → Aligned b →
      VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := vreBody S n
  p := R.localvm.arm_vm_entry_ready n
  Acc := fun _ => True
  Locks := Locks
  Pre := VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac
  RS := VxRS (st := st) K Locks
  WS := fun _ _ => False
  DS := fun _ _ => False
  isProg := IsProg.on (vre_isProg S n) ar st _
  obl := vre_pathObl ar n hK m0
  side := vre_pathSide ar n hK hU hLay m0 hEU hlk
  once := vre_readOnce ar n hK m0
  total := fun s a => by
    obtain ⟨b, e, -⟩ := spec_ex_fd (P0.localvm.arm_vm_entry_ready.p0 st s n L.total)
    exact ⟨(b, s, a), by simp only [vreBody, e, bind_ok]⟩
  masks := hm

end

end

end Fl4ProofsA64.P2.PathObl
