/-
P3 (aarch64, A64-P3 Stage 5, line prst): **the Retype arm whose reset is preempted**, at the syscall-entry record.

* **`JSyscallA.untypedRetypeRstPreA`**: the untyped has no CDT child and `reset_untyped`, from the restarted state,
  returns `Preempted` (a case hypothesis on the run). Then `syscall.decode_invocation` returns `Preempted`, the spec's
  `fl4InvokeUntypedA64` of the decoded invocation has a preempted outcome `σ'`, the current thread word is kept,
  `A64RelPS3` holds (at the view with the dead threads dropped, `dropMA`), the clock relation holds and `PreExitA σ'`.

Named premises: [P] `ArchTotal`, `ArchPlat`, `A64FrameMasks`, the virtualization word (`hvi`/`hvirt`),
`retypeFanOutLimit = 256` (`hfan`), `resetChunkBits = 16` (`hchunk`), the post-reset barriers (`hPost`), the platform
facts of the preemption point (`DelPlatA`), `Clock` and `CounterStepA` at entry; [S] one core (`hnN`, `hCs`);
[J] `JSyscallA`. New theorems only.
-/
import Fl4ProofsA64.P3.UtPreDecA
import Fl4ProofsA64.P3.UtPreExitA
import Fl4ProofsA64.P3.Stage3UtArmA
import Fl4ProofsA64.P3.Stage3DelAsmA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **The Retype arm whose reset is preempted** (module docstring). -/
theorem JSyscallA.untypedRetypeRstPreA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64} {blk call don fp : Bool}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hslc : capA st s slot = .Untyped p sb fi false)
    (sl : CslotPtr) (hsl : slot = cslotAddrA sl) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
    (hnochild : ¬ ∃ x, σ.cdt x = some sl)
    (inv : UntypedInvocation)
    (hdecS : (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
      (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
    -- [S] one core
    (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    -- [P] the preemption point's platform, the chunk size, the post-reset barriers
    {Clock : A → MachineState → Prop} (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCnt : CounterStepA σ) (hchunk : resetChunkBits = 16)
    (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    -- the case: the reset is preempted
    {s3 : S} {a3 : A}
    (hres : untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
      ok (core.result.Result.Err .Preempted, s3, a3)) :
    ∃ (s' : S) (a' : A) (σ' : State Unit),
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don fp buf extra =
          ok (core.result.Result.Err .Preempted, s', a') ∧
        (∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.error (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run (stUpdA σ σ.curThread xT .restart)).1) ∧
        L.curW s' = L.curW s ∧ A64RelPS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m ∧ Clock a' σ'.machineState ∧
        PreExitA σ' := by
  haveI : Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes) := ⟨hnN⟩
  subst hsl
  have hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false) := by
    rw [capA_eq]; exact congrArg ok hslc
  have D := J.decPreA hslot hext
  rw [hslc] at D
  have Pl := J.toJStage3A.sysPlace hext hslot hcov
  have RS := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hn : hPl.ipa.val = Fl4SpecA64.fl4A64Platform.s2IpaBits := by
    obtain ⟨n0, e0, hv⟩ := P.s2Ipa a
    have e1 := hPl.ipa_eq a
    rw [e0] at e1
    rw [← okinj e1]
    exact hv
  have hcpu : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have h1 := P.numNodes1
  have hone : ∀ c ∈ Z.Cs, c = L.cpu s := fun c hc =>
    UScalar.eq_of_val_eq (by have := hCs c hc; have := hCs _ hcpu; omega)
  have K := utDecode_recResetPreA hA J sl hsrc D Pl hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf args hlen
    hargs exs hex hnochild (fun c hc hne => absurd (hone c hc) hne) (fun c hc hne => absurd (hone c hc) hne) hn hPost
    hchunk P.numDomains1 P.now P.counter P.rawNow (fun s a h => P.arStamp s a _ h)
    (fun a σ h hc => P.irqPending a σ _ h hc) P.minBudget P.del.clockFr hCl hCnt hres
  obtain ⟨⟨r1, s1, a1⟩, hdec, hpost⟩ := spec_existsA K
  have hdc : syscall.decode_invocation st ar s a lbl length (cslotAddrA sl) (capA st s (cslotAddrA sl)) blk call don fp
      buf extra = untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf extra := by
    rw [hslc]
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]
  rcases hpost with ⟨e, e', -, hrun, -⟩ | ⟨inv', hrun, hq⟩
  · exfalso
    obtain ⟨h1', -⟩ := Prod.mk.inj (hdecS.symm.trans hrun)
    cases (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h1')).1
  · have hi : inv' = inv := by
      obtain ⟨h1', -⟩ := Prod.mk.inj (hdecS.symm.trans hrun)
      exact (Except.ok.inj (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h1')).1).symm
    subst hi
    obtain ⟨hok, base, retypeBase, t, us, slots, rfl, xT, hkT, σ3, hm, J3, T, Kp⟩ := hq
    simp only at hok J3 T
    subst hok
    have hg : McGrowA m (dropMA (utDA p sb.val) m) := dropMA_growA _ m
    obtain ⟨B, PE⟩ := utPre_exitA J hkT Kp T hg
    have hcur : σ3.curThread = σ.curThread := Kp.cur
    refine ⟨s1, a1, σ3, ?_, ⟨xT, hkT, utInvokeA64_preempted_memA hm⟩, curW_keptA J.toJStage3A J3 hcur,
      A64RelPS3.ofJg hg J3 B (by rfl), T.clk, PE⟩
    rw [hdc, hdec]

end

end

end Fl4ProofsA64.P3
