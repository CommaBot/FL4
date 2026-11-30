/-
# P2 (AArch64): the VM-fault local path as `E2E.LocalPath` (#110, step 3)

AArch64's own text over AArch64's `VmPre` / `VmRS` / `VmWS` / `VmDS` (x86_64's twins: `P2/AccessVmMv.lean`,
`P2/AccessVmObl.lean`, `P2/AccessVmLP.lean`):

* `vm_acc_gd`: the accepted run on p2sl's checked store `gd st (VmRS K Locks s) (PW …)` (`P2/MoveSl.lean`, generated)
  ends as the real run (`vm_accG`: the `VmWd` words decide no owner, `vmWd_notDecW` of the generated
  `P2/AccessVmMv.lean`; the `STATE` writes are `PW`-writes, `gd_write_state`);
* `vm_move`: an accepted run passes `StepOK` at every write (`run_gd_mguard`);
* `vm_pathObl`: `PathObl` of the path (`acc` = `vm_acc`, `dec_alt` = `vm_dec_alt`, `read_own` / `write_own` /
  `aligned` from `P2/VmPre.lean`, `move` = `vm_move` or the decline's third conjunct);
* `vm_localPath`: the path as `E2E.LocalPath` (`isProg` = `vm_isProg` of `P2/ProgVmF.lean`, `side` = `vm_pathSide`
  and `once` = `vm_readOnce` with `hacc := vm_acc`, `total` = `vm_total`). No program premise: AArch64's tree is
  proved to be the body (`vm_isProg`, `vm_noZero`) and `vm_readOnce` needs no `hro`.

Premises: `hm` [P] (`MasksWr`), `hK` [J] (`RegionOK`), `hU` [J] (`UserOK`), `hLay` [J] (`VmLayA`), `hmA` [J]
(`ko`'s memory `m0` agrees with the entry on every TCB's `AFFINITY`, as x86_64's), `huf` [J]
(`PathSide.user_free`, as x86_64's), and `VmPre`'s fields (`P2/VmPre.lean`).
-/
import Fl4ProofsA64.P2.AccessVmMv
import Fl4ProofsA64.P2.VmOnce
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK fld oAFFINITY)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **The accepted VM-fault local path on the checked store `gd` ends as the real run.** -/
theorem vm_acc_gd (hA : P0.ArchTotal ar) (hK : RegionOK K) {s : S}
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s) {a : A} {addr code : U64} {r : Bool × S × A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local
      (gd st (VmRS (st := st) K Locks s) (OwnMap.PW (L := L) K (L.cpu s) (Locks s) (L.mem s))) ar s a addr code =
      ok r := by
  have nv : ∀ v : U64, (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING ∨ v = sched.TS_BLOCKED_ON_REPLY) →
      ¬ OwnMap.QueuedState v := by
    rintro v (rfl | rfl | rfl) <;> unfold OwnMap.QueuedState <;>
      simp [sched.TS_INACTIVE, sched.TS_RUNNING, sched.TS_BLOCKED_ON_REPLY]
  refine vm_accG (gS := gd st (VmRS (st := st) K Locks s) (OwnMap.PW (L := L) K (L.cpu s) (Locks s) (L.mem s)))
    hA P (fun b hw hb => OwnMap.wall_nondec hb.1 (vmWd_notDecW hK hw)) ?_ h hr
  intro d v hd haff hq hv X
  exact OwnMap.gd_write_state (P.hT d hd) ⟨by exact haff, by rw [← OwnMap.stA_fld]; exact hq⟩
    (fun h' => absurd h' (nv v hv))

/-- **`PathObl.move` of an accepted VM-fault run**: it passes `StepOK` at every write. -/
theorem vm_move (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {s : S}
    (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    (hmA : ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    {a : A} {addr code : U64} {r : Bool × S × A}
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local (mguard st (fun x y => StepOK (own K) (OwnMap.cls K) (OwnMap.ko K m0)
      (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) ar s a addr code = ok r := by
  have hp : ∀ (m : machine.Store S) (y : S), syscall.handle_vm_fault_local m ar y a addr code =
      interp m ar (R.syscall.handle_vm_fault_local addr code) y a :=
    fun m y => congrFun (congrFun (vm_isProg S addr code A ar m) y) a
  have hg := vm_acc_gd hA hK P h hr
  rw [hp] at hg ⊢
  exact OwnMap.run_gd_mguard hK hU hmA _ hg

/-- **`PathObl` for the VM-fault local path** (module docstring). -/
theorem vm_pathObl (hm : E2E.MasksWr st) (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K)
    {addr code : U64}
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY)) :
    PathObl st (fun m s a => syscall.handle_vm_fault_local m ar s a addr code) (fun b => b = true)
      (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) Locks
      (VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks)
      (VmRS (st := st) K Locks) (VmWS (st := st) K Locks) (VmDS (st := st)) where
  acc := fun _ _ _ P h hr => vm_acc hA P h hr
  dec_alt := vm_dec_alt hm hA hK hU m0 addr code
  read_own := vm_read_own
  write_own := vm_write_own
  aligned := vm_aligned
  move := fun s a r P h => by
    by_cases hb : r.1 = true
    · exact vm_move hA hK hU P (hmA s P) h hb
    · exact (vm_dec_alt hm hA hK hU m0 addr code s a r P h hb s r (Alt.refl s) h).2.2

variable (ar) in
/-- **The VM-fault local path** as `E2E.LocalPath` (module docstring). -/
noncomputable def vm_localPath (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) (hLay : VmLayA K)
    {addr code : U64} (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s → b ∈ K.user → Aligned b →
      VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        VmDS (st := st) (L.wr s b v) = VmDS (st := st) s) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := vmBody S addr code
  p := R.syscall.handle_vm_fault_local addr code
  Acc := fun b => b = true
  Locks := Locks
  Pre := VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks
  RS := VmRS (st := st) K Locks
  WS := VmWS (st := st) K Locks
  DS := VmDS (st := st)
  isProg := IsProg.on (vm_isProg S addr code) _ _ _
  obl := vm_pathObl hm hA hK hU hmA
  side := vm_pathSide hm hA hK hU hLay m0 addr code (fun _ _ _ P h hr => vm_acc hA P h hr) huf
  once := vm_readOnce hm hA hK hU m0 addr code (fun _ _ _ P h hr => vm_acc hA P h hr)
  total := fun s a => vm_total L.total hA addr code s a
  masks := hm

end

end Fl4ProofsA64.P2.PathObl
