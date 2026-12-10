/-
P3 (aarch64, Stage 6 `dev`, D4): **the Retype arm on a device Untyped** (`UtScopeA.retypeDev`).

* **`JSyscallA.untypedRetypeDevA`**: the device twin of `JSyscallA.untypedRetypeA` (`P3/Stage3UtArmA`): the invoked slot
  holds a device Untyped with a CDT child (so no reset); the children are Untyped or frame objects (a device Untyped
  retyped into any other type is a decode `Err`, covered by `decErrSpecA`). `syscall.decode_invocation` returns `Ok`, the
  spec's `fl4InvokeUntypedA64` of the decoded invocation has the outcome `σ'`, the current thread word is kept and
  `A64RelS3` holds at the *unchanged* multi-core view `m` (no TCB is created: `McGrowA.refl`).

Named premises: [P] `ArchTotal`, `ArchPlat`, `A64FrameMasks`, the virtualization word (`hvi`/`hvirt`),
`retypeFanOutLimit = 256`; [J] `JSyscallA`. No `hVP`/`hKt`/`hK0`: a device retype creates no VCPU, HighVSpace or TCB.
-/
import Fl4ProofsA64.P3.Stage3UtArmA
import Fl4ProofsA64.P3.UtDecRecDevA
import Fl4ProofsA64.P3.UtDecRecDevRstA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **The Retype arm on a device Untyped with a CDT child** (module docstring). -/
theorem JSyscallA.untypedRetypeDevA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64} {blk call don fp : Bool}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hslc : capA st s slot = .Untyped p sb fi true)
    (sl : CslotPtr) (hsl : slot = cslotAddrA sl) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) extra exs)
    (hchild : ∃ x, σ.cdt x = some sl)
    (inv : UntypedInvocation)
    (hdecS : (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
      (absCapA (.Untyped p sb fi true)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
 :
    ∃ (s' : S) (a' : A) (σ' : State Unit),
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don fp buf extra =
          ok (core.result.Result.Ok (), s', a') ∧
        (∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run (stUpdA σ σ.curThread xT .restart)).1) ∧
        L.curW s' = L.curW s ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m := by
  subst hsl
  have hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi true) := by
    rw [capA_eq]; exact congrArg ok hslc
  have D := J.decPreA hslot hext
  rw [hslc] at D
  have P := J.toJStage3A.sysPlace hext hslot hcov
  have RS := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have K := utDecode_recDevA hA J.toJStage3A extra sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs exs hex hchild
  obtain ⟨⟨r1, s1, a1⟩, hdec, hpost⟩ := spec_existsA K
  have hdc : syscall.decode_invocation st ar s a lbl length (cslotAddrA sl) (capA st s (cslotAddrA sl)) blk call don fp
      buf extra = untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi true) buf extra := by
    rw [hslc]
    simp only [syscall.decode_invocation, cur_thread_ok, bind_ok]
  rcases hpost with ⟨e, e', -, hrun, -⟩ | ⟨inv', hrun, hq⟩
  · exfalso
    obtain ⟨h1, -⟩ := Prod.mk.inj (hdecS.symm.trans hrun)
    cases (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h1)).1
  · have hi : inv' = inv := by
      obtain ⟨h1, -⟩ := Prod.mk.inj (hdecS.symm.trans hrun)
      exact (Except.ok.inj (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 h1)).1).symm
    subst hi
    obtain ⟨base, retypeBase, t, us, slots, rfl, hok, xT, hkT, aligned, nt, usF, dest, off, win, hU, ⟨r, hr⟩, Kr⟩ := hq
    simp only at hok
    subst hok
    obtain ⟨vm, kp, Ac', J'⟩ := Kr r hr
    obtain ⟨⟨⟩, σ1⟩ := r
    have B := Sched.BodyOKA.ofUtKeepA J hkT kp
    have hcur : (utInvStA t retypeBase us slots σ1).curThread = σ.curThread := kp.glob.cur
    refine ⟨s1, a1, utInvStA t retypeBase us slots σ1, ?_, ⟨xT, hkT, vm _ _ _ _ _ (utInvoke_noReset_memA hr)⟩,
      curW_keptA J.toJStage3A J' hcur, A64RelS3.ofJg (McGrowA.refl m) J' B rfl⟩
    rw [hdc, hdec]

set_option maxHeartbeats 8000000 in
/-- **The Retype arm on a device Untyped that resets** (`UtScopeA.retypeDevRst`): the untyped has no CDT child, so the decode
restarts the caller and resets the untyped (a device reset clears nothing: it rewrites the free index; no chunk loop, no
preemption), then creates Untypeds or frames. `A64RelS3` holds at the view `m` or `dropMA` of the dropped threads (no TCB is
created). -/
theorem JSyscallA.untypedRetypeDevRstA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64} {blk call don fp : Bool}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hslc : capA st s slot = .Untyped p sb fi true)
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
      (absCapA (.Untyped p sb fi true)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
    -- [S] one core
    (hnN : n ≤ Fl4SpecA64.fl4A64Platform.numNodes) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    -- [P] the platform's Stage-2 IPA width
    (hIpa : S2IpaE ar a) :
    ∃ (s' : S) (a' : A) (σ' : State Unit),
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don fp buf extra =
          ok (core.result.Result.Ok (), s', a') ∧
        (∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run (stUpdA σ σ.curThread xT .restart)).1) ∧
        L.curW s' = L.curW s ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m := by
  haveI : Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes) := ⟨hnN⟩
  subst hsl
  have hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi true) := by
    rw [capA_eq]; exact congrArg ok hslc
  have D := J.decPreA hslot hext
  rw [hslc] at D
  have P := J.toJStage3A.sysPlace hext hslot hcov
  have RS := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hn : hPl.ipa.val = Fl4SpecA64.fl4A64Platform.s2IpaBits := by
    obtain ⟨n0, e0, hv⟩ := hIpa
    have e1 := hPl.ipa_eq a
    rw [e0] at e1
    rw [← okinj e1]
    exact hv
  have hcpu : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have hone : ∀ c ∈ Z.Cs, c = L.cpu s := fun c hc =>
    UScalar.eq_of_val_eq (by have := hCs c hc; have := hCs _ hcpu; omega)
  have K := utDecode_recDevRstA hA J.sact J.toJStage3A extra sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs exs hex hnochild
    (fun c hc hne => absurd (hone c hc) hne) (fun c hc hne => absurd (hone c hc) hne) hn
  obtain ⟨⟨r1, s1, a1⟩, hdec, hpost⟩ := spec_existsA K
  have hdc : syscall.decode_invocation st ar s a lbl length (cslotAddrA sl) (capA st s (cslotAddrA sl)) blk call don fp
      buf extra = untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi true) buf extra := by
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
    obtain ⟨base, retypeBase, t, us, slots, rfl, xT, hkT, aligned, nt, usF, dest, off, win, rd, hU, hb, hrb, hu, hsl',
      hok, σ3, hm, kc, Bf3, m3, hBm, hRec⟩ := hq
    simp only at hok
    subst hok hb hrb hu hsl'
    obtain ⟨⟨r, hr⟩, Kr⟩ := hRec
    obtain ⟨vm, kp, Ac', J'⟩ := Kr r hr
    have hg : McGrowA m m3 := by
      rcases hBm with ⟨-, h0⟩ | ⟨-, h0⟩
      · rw [h0]; exact McGrowA.refl m
      · rw [h0]; exact dropMA_growA _ m
    obtain ⟨⟨⟩, σ1⟩ := r
    have hcur : (utInvStA t (specPtr aligned) usF.val (windowSlotsA dest rd off.val win.val) σ1).curThread = σ.curThread := kp.glob.cur.trans kc.glob.cur
    have B := Sched.BodyOKA.ofGrow hg (Sched.BodyOKA.ofUtKeepCurA J hkT (kc.trans kp.cur))
    refine ⟨s1, a1, utInvStA t (specPtr aligned) usF.val (windowSlotsA dest rd off.val win.val) σ1, ?_,
      ⟨xT, hkT, vm _ _ _ _ _ (utInvoke_reset_memA hm hr)⟩, curW_keptA J.toJStage3A J' hcur,
      A64RelS3.ofJg hg J' B rfl⟩
    rw [hdc, hdec]


end

end

end Fl4ProofsA64.P3
