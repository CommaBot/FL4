/-
# P2 (AArch64): the VM ReplyRecv local path as `E2E.LocalPath` (P2-A64S)

`rr_localPathG`: `syscall.handle_reply_recv_vm_local` (`found = (rptr, ep)`) as an `E2E.LocalPath` for
`OwnMap.own K`, over AArch64's `VmRRPre` and the maximal sets `VmRS` / `VmWS` with the decline set `RrDS`, at the
generated tree `R.syscall.handle_reply_recv_vm_local (rptr, ep)` (`P2/ProgRvF.lean`: `rr_isProg`, `rr_noZero`), the
counterpart of x86_64 `P2/ProgGenLvLP.lean`'s `rr_localPathG` (x86_64 `P2/AccessVmLP.lean`'s `rr_localPath` at its
generated tree). Assembled as AArch64's `vm_localPath` (`P2/AccessVmObl.lean`): `obl` = `rr_pathObl`, `side` =
`rr_pathSide`, `once` = `rr_readOnce`, `total` = `rr_total` (the generated `P2/AccessVmRRO.lean` / `AccessVmRRM.lean`).

Premises: `hA` (Arch totality), `hK` [J] (`RegionOK`), `hU` [J] (`UserOK`), `hm` [P] (`MasksWr`), `hmA` [J] (`ko`'s
memory `m0` agrees with the entry on every TCB's `AFFINITY`), `huf` [J] (`PathSide.user_free`), `VmRRPre`'s fields
(`P2/AccessVmRRA.lean`'s `VmRPre`: `base` = `VmBase`'s, `mid` [J], `lk` [P], `nb` [P], `hEp` [P], `hRp` / `hNt` /
`nbt` [J], (a64) `rv` [J]; `P2/AccessVmRRD.lean`: `hrR` / `hpE` [P], `TabRd` [J]), and
* `hro` [W]: `ReadOnce` at an entry whose receiver is homed on another core (`RrRep`), a fact about the tree (x86_64
  discharges it by walking the tree, `P2/RrOnce.lean`'s `rr_hro`; the AArch64 walk is not ported yet).
-/
import Fl4ProofsA64.P2.AccessVmRRO
import Fl4ProofsA64.P2.ProgRvF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK fld oAFFINITY)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type}

variable (ar : machine.Arch A) in
/-- **The VM ReplyRecv local path at the generated tree** (module docstring). -/
noncomputable def rr_localPathG (hA : P0.ArchTotal ar) (hK : RegionOK K) (hU : E2E.UserOK K) {rptr ep : U64}
    (hm : E2E.MasksWr st)
    (hmA : ∀ s, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s →
      ∀ d, K.heap d = some .tcb → m0 (fld d oAFFINITY) = L.mem s (fld d oAFFINITY))
    (huf : ∀ s b v, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → b ∈ K.user → Aligned b →
      VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        VmRS (st := st) K Locks (L.wr s b v) = VmRS (st := st) K Locks s ∧
        VmWS (st := st) K Locks (L.wr s b v) = VmWS (st := st) K Locks s ∧
        RrDS (st := st) (L.wr s b v) = RrDS (st := st) s)
    (hro : ∀ s s' a r, VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep s → (∃ b, RrRep st rptr s b) →
      Alt st (VmRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' →
      interp st ar (R.syscall.handle_reply_recv_vm_local (rptr, ep)) s' a = ok r →
      Once st ar (VmRS (st := st) K Locks s) (· ∈ K.user) ∅ ∅ (R.syscall.handle_reply_recv_vm_local (rptr, ep)) s' a) :
    E2E.LocalPath (own K) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) where
  S := S
  A := A
  X := Bool
  st := st
  L := L
  ar := ar
  F := rrBody S rptr ep
  p := R.syscall.handle_reply_recv_vm_local (rptr, ep)
  Acc := fun b => b = true
  Locks := Locks
  Pre := VmRRPre st ar K T Cs Ω H Sg Rp Scs Nt Z Ac Locks rptr ep
  RS := VmRS (st := st) K Locks
  WS := VmWS (st := st) K Locks
  DS := RrDS (st := st)
  isProg := IsProg.on (rr_isProg S rptr ep) _ _ _
  obl := rr_pathObl hA hK hU hmA (fun mm x a => congrFun (congrFun (rr_isProg S rptr ep A ar mm) x) a)
  side := rr_pathSide hA hK hU (fun mm x a => congrFun (congrFun (rr_isProg S rptr ep A ar mm) x) a)
    (rr_noZero rptr ep) hm huf
  once := rr_readOnce hA hK hU (fun mm x a => congrFun (congrFun (rr_isProg S rptr ep A ar mm) x) a)
    (rr_noZero rptr ep) hm hro
  total := fun s a => rr_total hA (rptr, ep) s a
  masks := hm

end

end Fl4ProofsA64.P2.PathObl
