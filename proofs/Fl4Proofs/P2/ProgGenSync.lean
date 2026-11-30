/-
# P2: the Arch-call leaf of `vcpu_sync` (line P2-LVM gen 1)

`AR.vcpu_sync` with its `interp` equation and `NoZero` fact, as `xtask/scripts/gen_arch_leaves.py` emits it for the
`ArchCall.vcpu_sync` constructor (Architect ruling 2026-11-29, a trusted-backend call as `vcpu_release`): the leaf
the generated `Lw` chain (`vcpu.decode`, `P2/ProgGenLw*.lean`) calls. Kept in a module of its own so that
`P2/ProgGenBase.lean`, which holds the other leaves, is unchanged. No premises.
-/
import Fl4Proofs.P2.ProgGenBase
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2.PathObl
open fl4_core

section
variable {S : Type} {A : Type} (st : machine.Store S) (ar : machine.Arch A)

def AR.vcpu_sync (x0 : U64) (x1 : U64) : SProg Unit := .arch (.vcpu_sync x0 x1) fun _ => .ret ()
@[reif_simps] theorem AR.vcpu_sync_eq (x0 : U64) (x1 : U64) (s : S) (a : A) :
    interp st ar (AR.vcpu_sync x0 x1) s a = (ar.vcpu_sync a x0 x1 >>= fun a' => ok ((), s, a')) := by
  rcases result_trichotomy (ar.vcpu_sync a x0 x1) with ⟨r, e⟩ | ⟨er, e⟩ | e <;>
    simp [AR.vcpu_sync, interp, callArch, e]
@[reif_nz] theorem AR.vcpu_sync_nz (x0 : U64) (x1 : U64) : NoZero (AR.vcpu_sync x0 x1) := by
  intro v; trivial

end

end Fl4Proofs.P2.PathObl
