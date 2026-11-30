/-
# P2 (localvm, line P2-LVM gen 1): **`vtimer_localPathG2` without its `hFU` / `hFm` / `hDU` [W] premises**

`vtimer_localPathG2` (`P2/LvmOnce.lean`) discharged `IsProg`, `NoZero` and `ReadOnce` of `local_vm_timer_irq` but
asked the fire case on the user-free guard (`hFU` [W], both halves: the due timer's signal waking a thread or not),
its `move` (`hFm` [W]) and the declines on the same guard (`hDU` [W]). All of them are proved by now, generic over
the read set:

* the non-waking and waking halves of `hFU`: famw gen 4's `vtimer_acc_fnw_ownU` / **`vtimer_acc_fwk_ownU`**
  (`P2/E2EVFl4W5.lean`: lvm gen 9/10's `vtimer_accG_fnw` / `vtimer_accG_fwk` at `R := VexitRSU`); `hDU`:
  `vtimer_dec_ownU` (the same file);
* `hFm`, and the `VexitRS` fire case: lvm gen 10's `vtimer_localPathF` (`P2/AccessLvmTv.lean`).

Here they are composed: **`vtimer_hroF`** (`vtimer_hro`'s `hFU` / `hDU` from those lemmas, the waking split by
`NoWake`) and **`vtimer_localPathG3`**, a corollary beside `vtimer_localPathG2` (which is unchanged):
`vtimer_localPathF` at the generated tree with `hro := vtimer_hroF`.

Premises of `vtimer_localPathG3` (no [W] left of the fire case or the declines):
* `hA` (a total Arch instance), [J] `hK` `RegionOKV`, [J] `hU` `UserOKV`, [P] `hm` `MasksWr`;
* [J] `hVU` `VcpuNU`, [J] `hTU` (`VtmU` at every entry), as `vtimer_localPathG2`;
* [J] `hEU`, [P] `hlk` (aligned user writes), `hNt`, [J] `hM` (map memory = entry on every thread's `AFFINITY`), as
  `vtimer_localPathF`;
* the waking case's layout / glue facts, as `vtimer_localPathF` (and the native `irq_localPathP3`): [J] `hOL`
  (`ObjLay`), [P] `hPL` (`PlanLk`), [J] `hUB` (a `UserOK` user set holding every IPC-buffer lookup), [J] `hSL`
  (`SlotLayV`), [J] `hpSg` (the bound VCPU's `PENDING` is no frame word);
* `VtmEnt`'s fields.

Against `vtimer_localPathG2`: removed `hFU` [W], `hFm` [W], `hDU` [W]; added `hM`, `hOL`, `hPL`, `hUB`, `hSL`, `hpSg`
(all `vtimer_localPathF`'s).
-/
import Fl4Proofs.P2.E2EVFl4W5
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P2
open fl4_core Fl4Proofs.P0.Consts Fl4Proofs.P1
open Fl4Proofs.P2.OwnMap Fl4Proofs.P2.PathObl
open Fl4Proofs.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV)
open Fl4Proofs.P2.E2E (Once ReadOnce)
open Classical

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayoutV}
variable {A : Type} (ar : machine.Arch A) {irq n : U64} {pl : localtimer.TimerIrqPlan} {lk : S → U64 → Prop}
  {m : U64 → U64}

/-- **`hro` of the VM-timer tree with the fire case and declines proved** (module docstring). -/
theorem vtimer_hroF (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hVU : VcpuNU K) (hm : E2E.MasksWr st)
    (hTU : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s → VtmU K st irq s)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn) (hOL : ObjLay K.toKLayout H Rp) (hPL : PlanLk lk pl)
    (hUB : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s → SlotLayV K.toKLayout st T s)
    (hpSg : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s →
      core.num.U64.wrapping_add (vOf st s) vcpu.PENDING ∉ Sg) :
    ReadOnce st ar (R.localvm.handle_vm_timer_irq_local irq pl n) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m) (· ∈ K.user) (VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n) (VexitRS K st lk) :=
  vtimer_hro ar hA hK hVU hm hTU
    (fun s a s1 a1 hE hf h => by
      by_cases hw : NoWake st s
      · exact vtimer_acc_fnw_ownU ar hA hK hVU hNt hE (hTU s hE) hf hw h
      · obtain ⟨U, hUs, hb⟩ := hUB s hE
        exact vtimer_acc_fwk_ownU ar hA hK hVU hNt hE (hTU s hE) hOL hPL hUs hb (hSL s hE) (hpSg s hE) hf hw h)
    (fun s a s1 a1 hE h => vtimer_dec_ownU ar hA hK hVU hNt hE (hTU s hE) h)

/-- **`local_vm_timer_irq` with `IsProg`, `NoZero`, `ReadOnce`, the whole fire case and the declines discharged**
(module docstring): `vtimer_localPathF` at the generated tree, `hro := vtimer_hroF`. -/
noncomputable def vtimer_localPathG3 (hA : P0.ArchTotal ar) (hK : RegionOKV K) (hU : UserOKV K)
    (hm : E2E.MasksWr st) (hVU : VcpuNU K)
    (hTU : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s → VtmU K st irq s)
    (hEU : ∀ s b v', VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s → b ∈ K.user → Aligned b →
      VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n (L.wr s b v'))
    (hlk : ∀ s b v', b ∈ K.user → Aligned b → lk (L.wr s b v') = lk s)
    (hNt : ∀ q ∈ Nt, H q = some .ntfn)
    (hM : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s → ∀ y ∈ T, m (fld y oAFFINITY) = L.mem s (affA y))
    (hOL : ObjLay K.toKLayout H Rp) (hPL : PlanLk lk pl)
    (hUB : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s →
      ∃ U : Set U64, UserOK st T Cs Ω H U s ∧ ∀ y ∈ T, msg.lookup_ipc_buffer st s true y ⦃ b => BufOK U b ⦄)
    (hSL : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s → SlotLayV K.toKLayout st T s)
    (hpSg : ∀ s, VtmEnt K st T Cs Ω H Sg Rp Scs Nt Z Ac lk irq n s →
      core.num.U64.wrapping_add (vOf st s) vcpu.PENDING ∉ Sg) :
    E2E.LocalPath (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m) (· ∈ K.user) :=
  vtimer_localPathF ar hA hK hU (vtimer_isProg S irq pl n) (vtimer_noZero irq pl n) hm
    (vtimer_hroF ar hA hK hVU hm hTU hNt hOL hPL hUB hSL hpSg) hEU hlk hNt hM hOL hPL hUB hSL hpSg

end

end Fl4Proofs.P2
