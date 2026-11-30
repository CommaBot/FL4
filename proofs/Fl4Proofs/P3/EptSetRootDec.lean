/-
P3 (line mmuAD, gen 42b38): **`TCBSetEPTRoot` (label 88) through FL4's dispatcher at `VmEptState`** — the
Architect's ruling (2026-11-29 04:55Z) item 1: FL4's `syscall::decode_invocation` on an invoked `Thread p` cap in the
second phase (syscall.rs: `tcb::decode`; tcb.rs l. 410-420: the `TCBSetEPTRoot` branch) against the extended
decoder `fl4DecodeInvocationV` at a thread cap with `fl4SetEptRootLabel` (Fl4Spec/Ext/VirtDispatch: `decodeSetEptRoot`)
and, on success, the perform `invokeSetEptRootF` (Fl4Spec/Ext/VirtKernelF), every outcome covered.

* **`SetEptDecPost`**: either FL4 returned an error with its store and arch state unchanged (so `VmEptState` is
  kept as it was) and the extended decoder's single outcome is a related error (`ErrRel`), or the first extra cap is a
  mapped level-0 `Ept` cap `c` (`EptRootC`) from the CNode slot `(ps, idxs)`, the extended decoder's single outcome is
  `.setEptRoot ⟨p, absCap c, (ps, idxs)⟩`, and P3/EptSetRoot's `SetEptPost` holds (FL4 `Ok ()`; restart first
  after #127 / #128: the spec's `setThreadState curThread Restart` from `σ` has the outcome `σ1`, then an outcome `σ3`
  of `invokeSetEptRootF` from `σ1`, with `VmEptState` at FL4's state after the insert and `σ3`).
* **`VmEptState.decodeSetEpt`** (on an `Entered` spec state `σ`, `hni`, as P3/EptSetRoot's `setEptRoot_decode_vmEpt`
  after #128): P3/VirtSetEptDec's `decode_invocation_thread_eq` (the dispatch), then
  `setEptRoot_decode_err` (an empty first extra slot, or one not holding a mapped level-0 `Ept` cap) or
  P3/EptSetRoot's `setEptRoot_decode_vmEpt` (the decode and the perform at `VmEptState`); the CNode facts of the
  source slot from `ExtraSRel`, the target's thread cap (`hlive`) from the invoked slot.

The order (gen 42b44, after #127 / #128): `fl4HandleInvocationVF` runs `setThreadState thread .restart` *before*
`fl4PerformInvocationVF`, and FL4's `TCBSetEPTRoot` now restarts the caller *before* the delete and insert as well
(tcb.rs, #127), so `SetEptPost` is in the handler's order and no spec-side commutation is needed. Gen 42b44 restated
`VmEptState.decodeSetEpt` on #128's restart-first `setEptRoot_decode_vmEpt`: one new hypothesis `hni : Entered σ`
after `J` (proof: passed through); `SetEptDecPost` unchanged (its `SetEptPost` is #128's).

Named premises: `ArchRefines arI AR` [P] and `hstall` [J] (both existing, as `setEptRoot_decode_vmEpt`). No new
premise. No `sorry`; only the three standard axioms. New file; no existing statement changed.
-/
import Fl4Proofs.P3.EptSetRoot
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {s : S} {a : A} {σ : Fl4Spec.State Unit} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched Fl4Proofs.P1

/-- **The post of label 88 at FL4's dispatcher** (module docstring). -/
def SetEptDecPost (V X : Set U64) (XL : U64 → Nat) (AR : A → Fl4Spec.Cr3 → Prop) (Z : XSets) (H : P1.Heap)
    (Cs : Set U64) (σ : Fl4Spec.State Unit) (s : S) (a : A) (p : U64) (m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV)
    (res : core.result.Result Unit error.Exc × S × A) : Prop :=
  (∃ e, res = (.Err e, s, a) ∧ ∃ e', m.run σ = ({(.error e', σ)}, False) ∧ ErrRel e e') ∨
  (∃ (ps : U64) (idxs : List Bool) (c : capability.Cap), EptRootC c ∧
    m.run σ = ({(.ok (.setEptRoot ⟨p.bv, absCap c, (ps.bv, idxs)⟩), σ)}, False) ∧
    SetEptPost (L := L) arI V X XL AR Z H Cs σ p ps idxs c res)

set_option maxHeartbeats 4000000 in
/-- **`TCBSetEPTRoot` through FL4's dispatcher at `VmEptState`** (module docstring). Premises: `ArchRefines` [P],
`hstall` [J] (existing). -/
theorem VmEptState.decodeSetEpt [Fl4Proofs.P1.PlainStore st] (hA : ArchRefines arI AR)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ) (hni : Entered σ)
    (length slot : U64) (p : U64) (blk call don : Bool) (buf : U64) (extra : Aeneas.Std.Array obj.Slot 3#usize)
    (hstall : smp.remote_tcb_stall st arI s a p = ok (s, a)) (x0 : U64)
    (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (cps : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)) (hex : ExtraSRel Z.th (L.mem s) x0 cps)
    (slbl : Fl4Spec.Data) (hl : Fl4Spec.dataToNat slbl = Fl4Spec.fl4SetEptRootLabel) (args : List Fl4Spec.Data)
    (ci : Fl4Spec.CapRef) (sl : Fl4Spec.CslotPtr) (buffer : Option Fl4Spec.ObjRef)
    (ht : Z.th p = some .tcb) (hsl : IsSlot Z.th slot) (hcs : capV (L.mem s) slot = .Thread p) :
    syscall.decode_invocation st arI s a fl4_abi.label.TCBSetEPTRoot length slot (.Thread p) blk call don false buf
      extra ⦃ res => SetEptDecPost (L := L) arI V X XL AR Z H Cs σ s a p
        (specDecV false slbl args ci sl (.Thread p) cps buffer) res ⦄ := by
  obtain ⟨ct, hct, -⟩ := P1.spec_ex_fd (P1.sched.cur_thread.spec (st := st) s)
  rw [decode_invocation_thread_eq arI s a _ length slot p blk call don buf extra ct hct]
  by_cases hb : x0 = 0#u64 ∨ ¬ EptRootC (capV (L.mem s) x0)
  · obtain ⟨e, h1, e', h2, h3⟩ := setEptRoot_decode_err arI s a σ p ⟨length, buf, call, slot, extra⟩ hstall Z.th x0
      hx0 cps hex hb slbl hl args ci sl buffer
    rw [h1, WP.spec_ok]
    exact Or.inl ⟨e, rfl, e', h2, h3⟩
  · obtain ⟨hx0n, hR⟩ := not_or.1 hb
    obtain ⟨q, asid, va, hc⟩ := not_not.1 hR
    have hex' := hex
    rcases hex' with ⟨h0, -⟩ | ⟨-, ps, rs, idxs, rest, hps, hls, -, hcps⟩
    · exact absurd h0 hx0n
    obtain ⟨ps', idxs', rest', hcps', hrun, hdec⟩ :=
      setEptRoot_decode_vmEpt arI hA J hni p ⟨length, buf, call, slot, extra⟩ hstall x0 hx0 cps hex hx0n hc slbl hl
        args ci sl buffer ht ⟨slot, hsl, hcs⟩
    rw [hcps] at hcps'
    simp only [List.cons.injEq, Prod.mk.injEq] at hcps'
    obtain ⟨⟨-, hpe, hie⟩, -⟩ := hcps'
    obtain rfl : ps = ps' := P1.eq_of_bv hpe
    subst hie
    exact WP.spec_mono (hdec rs hps hls) fun res h => Or.inr ⟨ps, idxs, _, ⟨q, asid, va, rfl⟩, hrun, h⟩

end

end

end Fl4Proofs.P3
