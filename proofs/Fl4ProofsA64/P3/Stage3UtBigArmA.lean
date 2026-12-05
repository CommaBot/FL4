/-
P3 (aarch64, A64-P3 Stage 5, line prst, Part B): **the Retype arm whose reset runs the chunk loop to completion**, at
the syscall-entry record.

* **`JSyscallA.untypedRetypeRstBigA`**: the untyped has no CDT child, is used and at least 64 KiB, and `reset_untyped`
  from the restarted state returns `Ok` (case hypotheses). Then the decode returns `Ok`, the spec's
  `fl4InvokeUntypedA64` of the decoded invocation has the outcome `σ'`, the current thread word is kept and `A64RelS3`
  holds at the grown view. The body facts survive the clock ticks: `DelBudA` through each passed preemption point.

Named premises: [P] `ArchTotal`, `ArchPlat`, `A64FrameMasks`, `hvi`/`hvirt`, `hfan`, `hVP`, `hKt`/`hK0`,
`resetChunkBits = 16`, the post-reset barriers, `DelPlatA`, `Clock` and `CounterStepA` at entry; [S] one core;
[J] `JSyscallA`. New theorems only.
-/
import Fl4ProofsA64.P3.UtBigDecA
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
/-- **The Retype arm with a completed chunk loop** (module docstring). -/
theorem JSyscallA.untypedRetypeRstBigA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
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
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64)
    -- [S] one core
    (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    -- [P] the preemption point's platform and entry clock, the chunk size, the post-reset barriers
    {Clock : A → MachineState → Prop} (P : DelPlatA st ar AR Clock) (hCl : Clock a σ.machineState)
    (hCnt : CounterStepA σ) (hchunk : resetChunkBits = 16)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    -- the case: a used untyped of at least a chunk, and the reset completes
    (hfi : fi ≠ 0#u64) (hbig : 16 ≤ sb.val) {s3 : S} {a3 : A}
    (hres : untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
      ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (s' : S) (a' : A) (σ' : State Unit),
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don fp buf extra =
          ok (core.result.Result.Ok (), s', a') ∧
        (∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run (stUpdA σ σ.curThread xT .restart)).1) ∧
        L.curW s' = L.curW s ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m := by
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
  have K := utDecode_recResetBigA hA J sl hsrc D Pl hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf args hlen
    hargs exs hex hnochild (fun c hc hne => absurd (hone c hc) hne) (fun c hc hne => absurd (hone c hc) hne)
    (fun c hc hne => absurd (hone c hc) hne) (fun c hc hne => absurd (hone c hc) hne) hn hPost hchunk
    P.numDomains1 P.now P.counter P.rawNow (fun s a h => P.arStamp s a _ h)
    (fun a σ h hc => P.irqPending a σ _ h hc) P.minBudget P.minAgree P.del.clockFr hCl hCnt hfi hbig hres hVP hKt hK0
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
    obtain ⟨xT, hkT, aligned, nt, usF, dest, off, win, hok, σ3, hm, ⟨a4, T, Kp, Bud⟩, σ', hmem, Z0, m0, hZ, kp, H'', OS'',
      U'', Ac', Pp'', Tb'', N'', E'', Rp'', Bf'', stack'', κ'', J'⟩ := hq
    simp only at hok
    subst hok
    have hg : McGrowA m (utRtMA m0 (UtOfTyA 1 nt usF aligned win.val)) := by
      rcases hZ with ⟨-, h0⟩ | ⟨-, h0⟩
      · rw [h0]; exact utRtMA_growA m _
      · rw [h0]; exact (dropMA_growA _ m).trans (utRtMA_growA _ _)
    obtain ⟨PP, -⟩ := utPre_exitA J hkT Kp T (McGrowA.refl m)
    have B3 : Sched.BodyOKA σ3 m :=
      { validTime := T.valid, budget := fun y n hk hg' _ => Bud y n hk hg', ctAct := PP.ctAct, sw := PP.sw,
        scNotIdle := PP.scNotIdle, owner := PP.owner }
    have hns : ∀ u, σ3.schedulerAction ≠ .switchThread u := fun u h => by
      rw [Kp.act] at h
      exact J.noSwitch u h
    have B := Sched.BodyOKA.ofGrow hg (Sched.BodyOKA.utKeepCur B3 kp.cur hns T.cur.sc
      (let ⟨t, ht, _⟩ := T.cur.tcb; ⟨t, ht⟩))
    have hcur : σ'.curThread = σ.curThread := kp.cur.glob.cur.trans Kp.cur
    refine ⟨s1, a1, σ', ?_, ⟨xT, hkT, hmem⟩, curW_keptA J.toJStage3A J' hcur,
      A64RelS3.ofJg hg J' B (by rcases hZ with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> rfl)⟩
    rw [hdc, hdec]

end

end

end Fl4ProofsA64.P3
