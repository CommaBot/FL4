/-
P3 (line mmuAD, gen 42b37): **the decoded untyped invocation at `VmEptState`** — the Architect's ruling
(2026-11-29 03:55Z) item 3: FL4's `untyped::decode` from a CNode slot's untyped cap (RAM or device), against the
gated spec decoder `fl4DecodeUntypedInvocationV`, across all 19 type numbers, with P3/RetVmRst's `VmUtPost` (the spec's
restart, then `VmEptState` after an `Ok`, `VmEptPre` after a preemption) as the continuation's post.

* **`VmEptState.decodeUt`**: P3/VirtUtGateV's `untyped_decode_refinesVG` (both gate outcomes: the gate closed —
  `virtKind = none`, a VT-x type — FL4 refuses with `InvalidArgument 0` and the spec throws `invalidArgument 0`; the
  gate open, P3/VirtUtDecV's `untyped_decode_refines_withVG`), its continuation by the reset flag and the device flag:
  `reset = false`: P3/RetVmDec's `VmEptState.retypeR`; `reset = true`: P3/RetVmRst's `VmEptState.retypeRst` (RAM) /
  `VmEptState.retypeRstD` (device). The VCPU type's `virtualization() ≠ 0` comes from the decode's gate
  (`withVG` passes it to the continuation).

Named premises: `hag` [P] (existing, P3/VirtUtGateV's platform agreement), `ZvVirtAgree arI` [P] (existing),
`∀ a, CapAgree arI a` [P] (existing, as P3/JAtZV3Vmcs), `RegionUnrefAt` [J], `hRd0` [J], `DevApart` / `DevFreeT` /
`DevGpm` [J] and the reset's / retype's (all existing). No new premise. No `sorry`; only the three standard axioms.
New file.
-/
import Fl4Proofs.P3.RetVmRst
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
  {Lst : U64 → List U64} {D : Set U64} {V X : Set U64} {XL : U64 → Nat}

open Classical Fl4Proofs.P3.Vs Fl4Proofs.P3.Sched

set_option maxHeartbeats 4000000 in
/-- **The decoded untyped invocation at `VmEptState`** (module docstring). -/
theorem VmEptState.decodeUt [Fl4Proofs.P1.PlainStore st] {s : S} {ar : A} {σ : Fl4Spec.State Unit}
    {MR : A → Fl4Spec.MachineState → Prop}
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s ar σ) [VxE Z] (hni : Entered σ)
    (hA : P0.ArchTotal arI) (hag : ∀ r, arI.virtualization ar = ok r → r.val = Fl4Spec.virtKind.code)
    (hVA : ZvVirtAgree arI) (hCap : ∀ a', VirtSanEq.CapAgree arI a')
    (lbl : U64) (slbl : Fl4Spec.Data)
    (hlbl : Fl4Spec.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf ct : U64) (hct : sched.cur_thread st s = ok ct) (args : List U64)
    (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs)
    {p sb fi : U64} {dev : Bool} (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p sb fi dev))
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List Fl4Spec.Cap) (hex : ExtraRel Z.th (L.mem s) x0 excaps)
    (hfan : Fl4Spec.retypeFanOutLimit = 256#64) (hc0 : Z.c = 0#u64)
    (hBO : BufObjHyp Z.B σ) (hAF : ArchFitHyp H σ) (hRU : RegionUnrefAt (L := L) H Cs D s)
    (hUZ : dev = false → UtZero (L.mem s) Z.G σ) (hUN : dev = false → UtNodesJ (L.mem s) Z.G (L.ksb s))
    (hDA : dev = true → DevApart (L := L) Z.th H Z.G Cs s) (hDF : dev = true → DevFreeT (L.mem s) Z.G σ)
    (hGP : dev = true → DevGpm (L.mem s) Z.G σ)
    (hAK : ARKeep arI AR) (hnd : Fl4Spec.numDomains = 1) (hMP : MachPlat arI MR) (hPA : PPPlatA arI AR)
    (hrcb : Fl4Spec.resetChunkBits = 16)
    (hRd0 : σ.consumedTime = 0 → ∀ y n, σ.kheap σ.curSc = some (.schedContext y n) → Fl4Spec.scActive y = true →
      Fl4Spec.refillReady σ.curTime (Fl4Spec.refillHd y) = true)
    (hnq : ∀ d p, σ.curThread ∉ σ.readyQueues d p)
    (hVM : (∀ y, ¬ Mdb.Desc Z.G.par y (cslotAddr (pp.bv, idx))) → ∀ s1,
      sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      Vs.VsReachMiss p.val (p.val + 2 ^ sb.val) (L.mem s1) (L.ksb s1)
        (Vs.NeedR Z.th (L.mem s1) 5) (Vs.NeedR Z.th (L.mem s1) 4) (Vs.NeedR Z.th (L.mem s1) 3)
        (Vs.NeedR Z.th (L.mem s1) 2) (Vs.NeedR Z.th (L.mem s1) 1))
    (hMR : MR ar σ.machineState) (hVT : ValidMachineTime σ) (hVIM : ValidIrqMasks σ) :
    untyped.decode st arI s ar lbl length (cslotAddr (pp.bv, idx)) (.Untyped p sb fi dev) buf extra ⦃ res =>
      UPost σ (Fl4Spec.fl4DecodeUntypedInvocationV slbl (args.map UScalar.bv) (pp.bv, idx)
        (absCap (.Untyped p sb fi dev)) excaps) s ar (VmUtPost (L := L) arI AR MR σ) res ⦄ := by
  have B := J.1.1
  obtain ⟨hP, ⟨hSR, hV, hM, hC, hI⟩, -⟩ := B.xtop.rel
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  refine untyped_decode_refinesVG arI hA Z.th s ar hag σ Z.G hSR hV hP hM hC hI lbl slbl hlbl length buf ct hct args
    hlen hargs _ (pp.bv, idx) rfl hAs p sb fi dev hcap extra x0 hx0 excaps hex hfan _ ?_
  intro nt us dest off win t r reset fiv _ hctx hg
  have hgate : nt.val = 14 → ∃ v, arI.virtualization ar = ok v ∧ v ≠ 0#u64 := fun e => hg (by omega) (by omega)
  cases reset
  · exact WP.spec_mono (J.retypeR hni hct hpp hidx hcap hc0 hctx hBO hAF hRU hUZ hUN hDA hDF
      fun e => ⟨hA, hCap ar, hVA.code ar, hVA, hgate e⟩)
      fun res ⟨σ1, h1, σ', h2, h3, Z', H', Cs', Ac', Lst', D', h4⟩ =>
        ⟨σ1, h1, Or.inl ⟨h3, σ', mem_of_run h2, _, _, _, Z', H', Cs', Ac', Lst', D', h4⟩⟩
  · cases dev
    · exact J.retypeRst hni hct hpp hidx hcap hc0 hctx hBO hAF hRU hAK hA hnd hMP hPA hrcb hRd0 hnq hVM (hUZ rfl)
        (hUN rfl) hMR hVT hVIM fun e => ⟨hCap, hVA, hgate e⟩
    · exact J.retypeRstD hni hct hpp hidx hcap hc0 hctx hBO hAF hRU (hDA rfl) (hDF rfl) (hGP rfl) hA hrcb hVM
        fun e => ⟨hCap, hVA, hgate e⟩

end

end

end Fl4Proofs.P3
