/-
# P2 (localvm, line P2-LVM gen 1, restated gen 5): **`local_vm_syscall`'s VCPU state invocations as an
`E2E.LocalPath` under `ownV`**

`vinv_localPathG`: `localvm.handle_vcpu_invocation_local` (fl4-sync's `local_vm_syscall` for the `X86VCPU*` state
labels; the syscall number `number`, the invoked cap's slot `slot`, the VCPU `v`) for rule 7's map `OwnMapV.ownV K`,
assembled from `P2/AccessLvmEnter.lean`'s body-generic `lvms_localPathR` (Architect ruling, option (1)) with the
same shapes as the `SysVMEnter` path: `Pre = VexitEnt ∧ Px` (`n` free: the invocation reads no notification),
`RS / WS = VexitRS / VexitWS`, `DS = IoDS` (a decline after `syscall_prefix`, `lookup_extra_caps`' error included,
has written only the caller's `FAULT_IP` and the timestamp words). `IsProg` [P] / `NoZero` [W] by `vinv_isProg` /
`vinv_noZero` (`P2/ProgGenLwLP.lean`).

Premises of `vinv_localPathG`: `hA`, `hK` [J], `hU` [J], `hm` [P], `hEU` [J], `hlk` [P], `VexitEnt`'s fields, and
the obligations `hAR` (accepted runs on `PathObl.acc`'s own guard `guard st (VexitRS …) (VexitWS …)`), `hAm`
(on `mguard`), `hDU` (declines on the user-free guard) and `hro` (`ReadOnce` of the tree), discharged in
`P2/AccessLvmInvA.lean` (`vinv_localPathR`) but for `hro`.

(gen 5: the gen-1 statement took the accepted runs on the user-free guard `VexitRSU` (`hAU`), which is false for
`X86VCPUWriteRegisters` with an IPC buffer (gen-2 finding); it is replaced by this shape, and gen 2's
`vinv_localPathG2` (`hDU` discharged, the false `hAU` left) is removed.)
-/
import Fl4Proofs.P2.AccessLvmEnter
import Fl4Proofs.P2.ProgGenLwLP
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.OwnMap
open Fl4Proofs.P2.PathObl (guard mguard StepOK IoDS)
open Fl4Proofs.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {number : I64} {slot : obj.Slot} {v n : U64} {lk : S → U64 → Prop}
  {m : U64 → U64} {Px : S → Prop}

/-- **The VCPU state invocations as a local path under `ownV`, at the generated tree** (module docstring). -/
noncomputable def vinv_localPathG (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hm : E2E.MasksWr st)
    (hro : E2E.ReadOnce st ar (PathObl.R.vinvBodyG number slot v) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m)
      (· ∈ K.user) (fun s => VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s) (VexitRS K st lk))
    (hEU : ∀ s b v', VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s ∧ Px s → b ∈ K.user → Aligned b →
      VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n (L.wr s b v') ∧ Px (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s)
    (hAR : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (true, s1, a1) →
      localvm.handle_vcpu_invocation_local (guard st (VexitRS K st lk s) (VexitWS K st lk s)) ar s a number slot v =
        ok (true, s1, a1))
    (hAm : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (true, s1, a1) →
      localvm.handle_vcpu_invocation_local (mguard st
        (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) (L.cpu s)
          (lk s) (L.mem x) (L.mem y))) ar s a number slot v = ok (true, s1, a1))
    (hDU : ∀ s a s1 a1, VexitEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk v n s → Px s →
      localvm.handle_vcpu_invocation_local st ar s a number slot v = ok (false, s1, a1) →
      localvm.handle_vcpu_invocation_local (guard st (VexitRSU K st lk s) (IoDS (st := st) s)) ar s a number slot v =
        ok (false, s1, a1)) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  have hT : ∀ s a, ∃ r, vinvBody S number slot v ar st s a = ok r := fun s a => by
    obtain ⟨r, e, -⟩ := spec_ex_fd
      (P0.localvm.handle_vcpu_invocation_local.p0 st ar s a number slot v LawfulStore.total hA)
    exact ⟨r, e⟩
  lvms_localPathR ar hT hK hU (vinv_isProg S number slot v) (vinv_noZero number slot v) hm hro hEU hlk hAR hAm hDU

end

end Fl4Proofs.P2
