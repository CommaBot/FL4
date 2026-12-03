/-
P3 (line mmuAD, gen 42b68, option (b) step b4, the Architect's ruling 12:36Z): **`handle_invocation` at `VmEptState`
against the extended handler `fl4HandleInvocationVF`** (`VmEptState.handleInvocation`).

* **`pp_err_uniq`** (spec): the spec's preemption point has one `error` outcome (XTopJointPPH's `pp_err_eq`, the
  clock and the IRQ line being oracles of the machine state: `getCurrentTime_eq`, `getActiveIRQ_eq`).
* **`VmEptPre.relTopM`** (item 1): the preempted state of P3/RetVmReset's `VmEptPre` is related (`RelTopM`). The
  preemption point's footprint at `JAtZB` is P3JDelMT's `JAtZB.ppJDMC` (gen 42b50 moved it to `JAtZB`; it gives
  `XTopAt` at every outcome, preempted included), so nothing is generalised; its `σ'` is `VmEptPre`'s by
  `pp_err_uniq`. Platform facts: the existing [P] records `ARKeep`, `ArchTotal`, `MachPlatC`, `PPPlatA` and
  `numDomains = 1` (as at P3/VmCnodeAll's `cnodeDecodeAll`).
* **`VEAny.relTop`**; **`VDispPostVE.toG`**: P3/VmDisp's dispatcher post gives HandleTopG's `TopPostDMXPG` at the
  extended dispatcher, `X` = `VEAny`, `XP` = some `VmEptPre` (the decode error is not `Preempted`:
  `ErrRel.not_preempted`). `VDispPostVE` is unchanged.
* **`VmEptState.handleInvocation`** (item 3): HandleTopG's `handle_invocation_refinesMXPG` at
  `(fl4DecodeInvocationV, fl4PerformInvocationVF onCore remoteCur)`, `rep = true`, from a `VmEptState` entry state:
  the fault arms by P3/VmHandle's `VmEptState.handleFaultV` / `extraV`, the tails by `VEAny.repS` / `repF`, `hPK` by
  P3/VmPerfCur's `perfCurKeepVF` (item 2), and the decode of the looked-up cap through `VDispPostVE.toG` from the
  cap's dispatcher post `hDisp` (`VDispPostVE`: P3/VmDisp's `VmEptState.decodeDisp` gives it for every VM-side arm).
  The post is `HIPostMXPG`'s, an outcome of `fl4HandleInvocationVF onCore remoteCur true` (HandleTopG's
  `fl4HandleInvocationVF_hiG`, `rfl`) with `VEAny`, or some `VmEptPre` after a preemption.

No named premise ([P] records only the existing ones listed above, [J] facts of the entry state `Entered`, the ready
queues and the fault handler as at `VmEptState.handleFaultV`). No route through `JAtZV3`. No existing statement
changed. New file.
-/
import Fl4Proofs.P3.VmHandle
import Fl4Proofs.P3.VmPerfCur
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

/-- **The spec's preemption point has one `error` outcome** (module docstring). -/
theorem pp_err_uniq (hnd : Fl4Spec.numDomains = 1) {σ σa σb : Fl4Spec.State Unit}
    (ha : ((.error (), σa) : Except Unit Unit × Fl4Spec.State Unit) ∈
      ((Fl4Spec.preemptionPoint (Z := Unit)).run σ).1)
    (hb : ((.error (), σb) : Except Unit Unit × Fl4Spec.State Unit) ∈
      ((Fl4Spec.preemptionPoint (Z := Unit)).run σ).1) : σa = σb := by
  have h := pp_err_eq (Sched.updateTimeStamp_eq' hnd (doMachineOp_single (getCurrentTime_eq σ.machineState)))
    (doMachineOp_single (getActiveIRQ_eq true _))
  exact (h _ ha rfl).trans (h _ hb rfl).symm

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} (arI : machine.Arch A)
variable {AR : A → Fl4Spec.Cr3 → Prop} {MR : A → Fl4Spec.MachineState → Prop}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched Fl4Proofs.P1 Fl4Proofs.P3.Endp

/-- **The preempted state of `VmEptPre` is related** (module docstring). -/
theorem VmEptPre.relTopM (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) {V X : Set U64} {XL : U64 → Nat} {s : S} {a : A}
    {σ : Fl4Spec.State Unit} (h : VmEptPre (L := L) arI V X XL AR MR s a σ) : RelTopM (L := L) s σ := by
  obtain ⟨Z, H, Cs, Ac, Lst, D, s0, a0, σ0, ⟨J, -, -, hP0, hMR, hVT, -⟩, hpp, hy⟩ := h
  have hw := J.1.1.ppJDMC hAK hA hnd hM hPA hMR hVT hP0
  rw [hpp, WP.spec_ok] at hw
  obtain ⟨σ', hor, hX, -⟩ := hw
  rcases hor with ⟨h1, -⟩ | ⟨-, hσ'⟩
  · cases h1
  · rw [← pp_err_uniq hnd hσ' hy]; exact hX.relTop

/-- Every `VEAny` state is related. -/
theorem VEAny.relTop {s : S} {a : A} {σ : Fl4Spec.State Unit} (h : VEAny (L := L) arI AR s a σ) :
    RelTopM (L := L) s σ :=
  match h with
  | ⟨_, _, _, _, _, _, _, _, _, J⟩ => J.1.1.xtop.relTop

/-- **The VM-side dispatcher post in HandleTopG's form** (module docstring). -/
theorem VDispPostVE.toG (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) {onCore remoteCur : Fl4Spec.ObjRef → Bool}
    {σ : Fl4Spec.State Unit} {blk call don : Bool} {m : Fl4Spec.SEMonad Unit Fl4Spec.Fl4InvocationV} {s : S}
    {res : core.result.Result Unit error.Exc × S × A}
    (h : VDispPostVE (L := L) arI AR MR onCore remoteCur σ blk call don m s res) :
    TopPostDMXPG (L := L) (Fl4Spec.fl4PerformInvocationVF (Z := Unit) onCore remoteCur) (VEAny (L := L) arI AR)
      (fun s a σ => ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s a σ)
      σ blk call don m s res := by
  rcases h with ⟨e, h1, h2, ⟨e', h3, h3'⟩, h4⟩ | ⟨inv, hd, σ1, hst, y, hy, ⟨h1, hy1, hX⟩ | ⟨h1, hy1, V, X, XL, hP⟩⟩
  · have hne : res.1 ≠ .Err .Preempted := by
      rw [h1]; intro he; cases he; exact ErrRel.not_preempted h3'
    refine Or.inl ⟨e, h1, h2, ⟨e', h3, h3'⟩, ?_⟩
    try dsimp only
    rw [if_neg hne]; exact h4
  · have hne : res.1 ≠ .Err .Preempted := by rw [h1]; intro he; cases he
    obtain ⟨th, G, hR⟩ := hX.relTop arI
    refine Or.inr ⟨inv, hd, σ1, hst, y, hy, ⟨th, G, Or.inl ⟨h1, hy1⟩, hR⟩, ?_⟩
    try dsimp only
    rw [if_neg hne]; exact hX
  · obtain ⟨th, G, hR⟩ := hP.relTopM arI hAK hA hnd hM hPA
    refine Or.inr ⟨inv, hd, σ1, hst, y, hy, ⟨th, G, Or.inr ⟨h1, hy1⟩, hR⟩, ?_⟩
    try dsimp only
    rw [if_pos h1]; exact ⟨V, X, XL, hP⟩

set_option maxHeartbeats 4000000 in
/-- The decoder receives the successful lookup equation for the invoked cap and slot. -/
theorem VmEptState.handleInvocationAtLookup (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) (onCore remoteCur : Fl4Spec.ObjRef → Bool)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64)
    -- the front end's reads (`HIRead`)
    (info : msginfo.MessageInfo) (hinfo : msg.msg_info st s ct = ok info)
    (mi : Fl4Spec.MessageInfo) (hmi : Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False))
    (buf : U64) (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf)
    (buffer : Option Fl4Spec.ObjRef)
    (hbuffer : Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False))
    (r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault)
    (hr2 : ipc.lookup_extra_caps st s ct buf info = ok r2)
    (er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr)))
    (her : (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False))
    (args : List Fl4Spec.Data) (hmrs : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False))
    -- the decode and invocation of the looked-up cap, in the dispatcher post's form
    (hDisp : ∀ (sl : Fl4Spec.CslotPtr) (c : capability.Cap) (e : Aeneas.Std.Array obj.Slot 3#usize)
      (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)), (∃ p, sl.1 = p.bv ∧ Z.th p = some (.cnode sl.2.length)) →
      capAt (L.mem s) (cslotAddr sl) = ok c →
      Fl4Spec.getCap (Z := Unit) sl σ = ({(absCap c, σ)}, False) →
      (Fl4Spec.lookupCapAndSlot (Z := Unit) ct.bv (Fl4Spec.toBl cptr.bv)).run σ =
        ({(.ok (absCap c, sl), σ)}, False) → r2 = .Ok e → er = .ok exs →
      syscall.decode_invocation st arI s ar info.label (msgLen info buf) (cslotAddr sl) c blocking is_call
        can_donate first_phase buf e ⦃ res =>
          let m := specDecV first_phase mi.miLabel args (Fl4Spec.toBl cptr.bv) sl c exs buffer
          VDispPostVE (L := L) arI AR MR onCore remoteCur σ blocking is_call can_donate m s res ∨
            VDispReplyVE (L := L) arI (AR := AR) onCore remoteCur σ blocking is_call can_donate m ct s res ⦄) :
    syscall.handle_invocation st arI s ar is_call blocking can_donate first_phase cptr ⦃ res =>
      ∃ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) onCore remoteCur true is_call blocking can_donate
          first_phase (Fl4Spec.toBl cptr.bv)).run σ).1,
        ((res.1 = .Ok () ∧ y.1 = .ok ()) ∨ (res.1 = .Err .Preempted ∧ y.1 = .error ())) ∧
        RelTopM (L := L) res.2.1 y.2 ∧
        (if res.1 = .Err .Preempted then
          ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR res.2.1 res.2.2 y.2
        else VEAny (L := L) arI AR res.2.1 res.2.2 y.2) ⦄ := by
  obtain ⟨hcur, -⟩ := J.1.1.curEq hct
  have hX := J.1.1.xtop
  have htcb := (hX.curTcb hcur).1
  refine handle_invocation_refinesMXPG_atLookup arI Fl4Spec.fl4DecodeInvocationV
    (Fl4Spec.fl4PerformInvocationVF (Z := Unit) onCore remoteCur) (VEAny (L := L) arI AR)
    (fun s a σ => ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR s a σ) true s ar σ
    Z.th Z.G hX.rel.1 hX.rel.2.1 hX.rel.2.2.1 hX.rel.2.2.2.1 hX.rel.2.2.2.2.1 (J.any arI) ct hct hcur htcb
    is_call blocking can_donate first_phase cptr info hinfo mi hmi buf hbuf buffer hbuffer r2 hr2 er her ?rr
    args hmrs ?fl ?repS ?repF ?pk ?dec
  case rr =>
    exact (J.extraV arI hct hinfo hmi hbuf hbuffer hr2 her).imp id fun ⟨f, f', h1, h2, hf⟩ =>
      ⟨f, f', h1, h2, fun _ => J.handleFaultV arI hA hni hct hnq hvfh hf⟩
  case fl => exact fun _ _ _ hl => J.handleFaultV arI hA hni hct hnq hvfh (capFaultCorr_lookup cptr hl)
  case repS => exact fun s1 a1 σ' hR hX1 hc => VEAny.repS arI ct is_call s1 a1 σ' hR hX1 hc
  case repF => exact fun a1 e e' hX1 he => VEAny.repF arI hcur is_call a1 e e' hX1 he
  case pk =>
    intro inv σ1 y hst hy
    rw [perfCurKeepVF onCore remoteCur _ _ _ inv σ1 y hy, ← hcur]
    exact (dk_setThreadState' _ _).ct
      (show ((), σ1) ∈ (Fl4Spec.setThreadState (Z := Unit) σ.curThread .restart σ).1 by
        rw [hst]; exact Set.mem_singleton _)
  case dec =>
    intro sl c e exs hsl hc hget hlook he hexs
    obtain ⟨res, hr, hp⟩ := P1.spec_ex_fd (hDisp sl c e exs hsl hc hget hlook he hexs)
    unfold XCapPG DecOKDMXPG DecOKRMXG
    rcases hp with h | h
    · exact Or.inl (by rw [hr, WP.spec_ok]; exact h.toG arI hAK hA hnd hM hPA)
    · exact Or.inr (by rw [hr, WP.spec_ok]; exact h)

/-- **`handle_invocation` at `VmEptState` refines `fl4HandleInvocationVF onCore remoteCur true`** (module
docstring): `VEAny` after, some `VmEptPre` after a preemption. -/
theorem VmEptState.handleInvocation (hAK : ARKeep arI AR) (hA : P0.ArchTotal arI) (hnd : Fl4Spec.numDomains = 1)
    (hM : MachPlatC arI MR) (hPA : PPPlatA arI AR) (onCore remoteCur : Fl4Spec.ObjRef → Bool)
    {V X : Set U64} {XL : U64 → Nat} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64}
    {D : Set U64} {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) (hni : Entered σ)
    {ct : U64} (hct : sched.cur_thread st s = ok ct) (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hvfh : ∀ x, σ.kheap σ.curThread = some (.tcb x) → Fl4Spec.validFaultHandler x.tcbFaultHandler)
    (is_call blocking can_donate first_phase : Bool) (cptr : U64)
    -- the front end's reads (`HIRead`)
    (info : msginfo.MessageInfo) (hinfo : msg.msg_info st s ct = ok info)
    (mi : Fl4Spec.MessageInfo) (hmi : Fl4Spec.getMessageInfo (Z := Unit) ct.bv σ = ({(mi, σ)}, False))
    (buf : U64) (hbuf : msg.lookup_ipc_buffer st s false ct = ok buf)
    (buffer : Option Fl4Spec.ObjRef)
    (hbuffer : Fl4Spec.lookupIpcBuffer (Z := Unit) false ct.bv σ = ({(buffer, σ)}, False))
    (r2 : core.result.Result (Aeneas.Std.Array obj.Slot 3#usize) error.Fault)
    (hr2 : ipc.lookup_extra_caps st s ct buf info = ok r2)
    (er : Except Fl4Spec.Fault (List (Fl4Spec.Cap × Fl4Spec.CslotPtr)))
    (her : (Fl4Spec.lookupExtraCaps (Z := Unit) ct.bv buffer mi).run σ = ({(er, σ)}, False))
    (args : List Fl4Spec.Data) (hmrs : Fl4Spec.getMrs (Z := Unit) ct.bv buffer mi σ = ({(args, σ)}, False))
    -- the decode and invocation of the looked-up cap, in the dispatcher post's form
    (hDisp : ∀ (sl : Fl4Spec.CslotPtr) (c : capability.Cap) (e : Aeneas.Std.Array obj.Slot 3#usize)
      (exs : List (Fl4Spec.Cap × Fl4Spec.CslotPtr)), (∃ p, sl.1 = p.bv ∧ Z.th p = some (.cnode sl.2.length)) →
      capAt (L.mem s) (cslotAddr sl) = ok c →
      Fl4Spec.getCap (Z := Unit) sl σ = ({(absCap c, σ)}, False) → r2 = .Ok e → er = .ok exs →
      syscall.decode_invocation st arI s ar info.label (msgLen info buf) (cslotAddr sl) c blocking is_call
        can_donate first_phase buf e ⦃ res =>
          let m := specDecV first_phase mi.miLabel args (Fl4Spec.toBl cptr.bv) sl c exs buffer
          VDispPostVE (L := L) arI AR MR onCore remoteCur σ blocking is_call can_donate m s res ∨
            VDispReplyVE (L := L) arI (AR := AR) onCore remoteCur σ blocking is_call can_donate m ct s res ⦄) :
    syscall.handle_invocation st arI s ar is_call blocking can_donate first_phase cptr ⦃ res =>
      ∃ y ∈ ((Fl4Spec.fl4HandleInvocationVF (Z := Unit) onCore remoteCur true is_call blocking can_donate
          first_phase (Fl4Spec.toBl cptr.bv)).run σ).1,
        ((res.1 = .Ok () ∧ y.1 = .ok ()) ∨ (res.1 = .Err .Preempted ∧ y.1 = .error ())) ∧
        RelTopM (L := L) res.2.1 y.2 ∧
        (if res.1 = .Err .Preempted then
          ∃ (V X : Set U64) (XL : U64 → Nat), VmEptPre (L := L) arI V X XL AR MR res.2.1 res.2.2 y.2
        else VEAny (L := L) arI AR res.2.1 res.2.2 y.2) ⦄ :=
  J.handleInvocationAtLookup arI hAK hA hnd hM hPA onCore remoteCur hni hct hnq hvfh
    is_call blocking can_donate first_phase cptr info hinfo mi hmi buf hbuf buffer hbuffer r2 hr2 er her args hmrs
    (fun sl c e exs hsl hc hget _ he hexs => hDisp sl c e exs hsl hc hget he hexs)

end

end

end Fl4Proofs.P3
