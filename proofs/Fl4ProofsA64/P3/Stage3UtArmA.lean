/-
P3 (aarch64, A64-P3 Stage 4, Untyped dispatch): **the Retype arm at the syscall-entry record** (RAM Untyped cap, a
child exists so no reset, no TCB created).

* `utRtMA_noTcbA`: with no TCB created the grown multi-core view is the old one (`utRtMA m ∅ = m`), so the record
  holds at the dispatch's fixed `m`. (TCB creation needs the `∃ m'` relation, step S6.)
* `Sched.BodyOKA.ofUtKeepA`: the body-end facts from `UtKeepA` (`P3/UtKeepA`): `BodyOKA.ofEntry` across `Restart` and a
  Retype that keeps the globals, the last machine time and every TCB and SC.
* **`JSyscallA.untypedRetypeA`**: from the entry record and the decode-site facts, `syscall.decode_invocation` at the
  invoked slot's own Untyped cap returns `Ok`, the spec's `fl4InvokeUntypedA64` of the decoded invocation has the outcome
  `σ'`, the current thread word is kept and `A64RelS3` holds.

The decode-site facts (`DecPre`, `SysPlace`, `RsSiteA`) come from the record as in `DecErrSpecPA.untyped`.

Named premises: [P] `ArchTotal`, `ArchPlat`, `A64FrameMasks`, the virtualization word (`hvi`/`hvirt`), `retypeFanOutLimit = 256`
(`hfan`), the platform's VCPU registers `hVP` and the kernel TTBR1 constants `hKt` / `hK0`; [S] `hnew` (the new typed heap is
placed and no new range wraps) and `hnt1` (no TCB is created). Case hypotheses: the cap, the label and the arguments.
-/
import Fl4ProofsA64.P3.Stage3DispBaseA
import Fl4ProofsA64.P3.UtDecRecA
import Fl4ProofsA64.P3.UtKeepA
import Fl4ProofsA64.P3.Stage3RsSiteA
import Fl4ProofsA64.P3.Stage3SysPlaceA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

/-- **No TCB created: the multi-core view is kept.** -/
theorem utRtMA_noTcbA (m : McState) {nt us aligned : U64} {win : Nat} (h : nt.val ≠ 1) :
    utRtMA m (UtOfTyA 1 nt us aligned win) = m := by
  have e : (fun p => if ∃ t ∈ UtOfTyA 1 nt us aligned win, specPtr t = p then some 0 else m.tcbAffinity p) =
      m.tcbAffinity := by
    funext p
    rw [if_neg]
    rintro ⟨t, ⟨ht, -⟩, -⟩
    exact h ht
  unfold utRtMA
  rw [e]

namespace Sched

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The body-end facts across `Restart` and a Retype** (module docstring). -/
theorem BodyOKA.ofUtKeepA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) {σ' : State Unit}
    (K : UtKeepA (stUpdA σ σ.curThread x .restart) σ') : BodyOKA σ' m := by
  obtain ⟨y0, k0, hy0⟩ := J.curInv.sc
  have ne : σ.curSc ≠ σ.curThread := fun e => by rw [e, hk] at hy0; cases hy0
  have h0 : (stUpdA σ σ.curThread x .restart).kheap σ.curSc = some (.schedContext y0 k0) := by
    simp only [stUpdA, setObjA, Function.update_of_ne ne]; exact hy0
  have h1 := K.sc _ _ _ h0
  refine BodyOKA.ofEntry J (Or.inl K.glob.act) K.glob.time K.last K.glob.cur K.glob.csc K.glob.cons K.glob.rls
    (fun y' k h => ?_) (fun _ y h => ?_)
  · rw [h1] at h
    obtain ⟨rfl, rfl⟩ := KernelObject.schedContext.inj (Option.some.inj h)
    exact ⟨y0, hy0, rfl, rfl, rfl⟩
  · have hq := K.tcb σ.curThread { x with tcbState := .restart } (by simp [stUpdA, setObjA])
    obtain rfl := KernelObject.tcb.inj (Option.some.inj ((show σ'.kheap σ.curThread = _ from hq).symm.trans h))
    exact Or.inr rfl

end

end Sched

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 8000000 in
/-- **The Retype arm without a reset** (module docstring). -/
theorem JSyscallA.untypedRetypeA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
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
    (hchild : ∃ x, σ.cdt x = some sl)
    (inv : UntypedInvocation)
    (hdecS : (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
      (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)).run σ = ({(.ok inv, σ)}, False))
    (hnew : ∀ aligned nt us dest off win : U64,
      UtArgs st s extra (cslotAddrA sl) p sb fi false false aligned nt us dest off win →
      PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s) ∧
        ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    (hnt1 : ∀ aligned nt us dest off win : U64,
      UtArgs st s extra (cslotAddrA sl) p sb fi false false aligned nt us dest off win → nt.val ≠ 1)
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    ∃ (s' : S) (a' : A) (σ' : State Unit),
      syscall.decode_invocation st ar s a lbl length slot (capA st s slot) blk call don fp buf extra =
          ok (core.result.Result.Ok (), s', a') ∧
        (∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run (stUpdA σ σ.curThread xT .restart)).1) ∧
        L.curW s' = L.curW s ∧ A64RelS3 st AR ar hPl.ipa n Z.Cs s' a' σ' m := by
  subst hsl
  have hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false) := by
    rw [capA_eq]; exact congrArg ok hslc
  have D := J.decPreA hslot hext
  rw [hslc] at D
  have P := J.toJStage3A.sysPlace hext hslot hcov
  have RS := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have K := utDecode_recNoResetA hA J.toJStage3A extra sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl
    length buf args hlen hargs exs hex hchild hnew hVP hKt hK0
  obtain ⟨⟨r1, s1, a1⟩, hdec, hpost⟩ := spec_existsA K
  have hdc : syscall.decode_invocation st ar s a lbl length (cslotAddrA sl) (capA st s (cslotAddrA sl)) blk call don fp
      buf extra = untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf extra := by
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
    obtain ⟨vm, kp, H'', Z'', OS'', U'', Ac', Pp'', Tb'', N'', E'', Rp'', stack'', κ'', m'', J', eZ, eO, eM⟩ :=
      Kr r hr
    have hnt : nt.val ≠ 1 := hnt1 aligned nt usF dest off win hU
    have hm : m'' = m := by rw [eM]; exact utRtMA_noTcbA m hnt
    rw [hm] at J'
    obtain ⟨⟨⟩, σ1⟩ := r
    have B := Sched.BodyOKA.ofUtKeepA J hkT kp
    have hcur : (utInvStA t retypeBase us slots σ1).curThread = σ.curThread := kp.glob.cur
    refine ⟨s1, a1, utInvStA t retypeBase us slots σ1, ?_, ⟨xT, hkT, vm _ _ _ _ _ (utInvoke_noReset_memA hr)⟩,
      curW_keptA J.toJStage3A J' hcur, A64RelS3.ofJ J' B (by rw [eZ]; rfl)⟩
    rw [hdc, hdec]

end

end

end Fl4ProofsA64.P3
