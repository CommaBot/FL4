/-
P3 (aarch64, A64-P3 Stage 5, line prst, Part B): **`untyped::decode` for a Retype whose reset runs the chunk loop to
completion** (a RAM untyped of at least 64 KiB, used, and `reset_untyped` returns `Ok`: case hypotheses).

* `utRetype_resetBigRunA`: at the reset's exit, a spec reset matches, `JStage3A` holds over the dropped sets, with the
  timing facts, the frame (`UtPreKeepA`) and `DelBudA`.
* `utDecode_recResetBigA`: the decode-level top (`utDecode_recResetGenA`), with a spec outcome of the invocation and the
  record after the creation.

Named premises: those of `utDecode_recResetGenA`, [P] `hPost`, `hchunk`, `hnd`, the clock and interrupt facts, `hag`;
[J] `JSyscallA`. New theorems only.
-/
import Fl4ProofsA64.P3.UtBigCarryA
import Fl4ProofsA64.P3.UtPreDecA
import Fl4ProofsA64.P3.UtDecExA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}
variable {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64}

set_option maxHeartbeats 1000000 in
/-- **The exit of a completed chunk loop** (module docstring). -/
theorem utRetype_resetBigRunA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {s : S} {a : A}
    {σ : State Unit} (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (Y : UtRstReadyA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex (cslotAddrA cte)
      p sb fi s a σ)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (hnd : numDomains = 1) {Clock : A → MachineState → Prop} (Pc : NowAgreeA ar Clock)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A), AR a Z.hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit), AR a Z.hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ ms.timeState = σ.machineState.timeState ∧
        Clock r.2 ms ∧ AR r.2 Z.hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hT0 : UtPpTimeA Clock a (utDelStA (specPtr p) sb.val σ))
    (hK0 : UtPreKeepA σ (utDelStA (specPtr p) sb.val σ))
    (hB0 : DelBudA (utDelStA (specPtr p) sb.val σ))
    (hfi : fi ≠ 0#u64) (hbig : 16 ≤ sb.val)
    {s3 : S} {a3 : A}
    (hres : untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ σ3, (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 ∧
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s3 a3 σ3 (dropMA (utDA p sb.val) m) ∧
      UtPpTimeA Clock a3 σ3 ∧ UtPreKeepA σ σ3 ∧ DelBudA σ3 := by
  have R := utReset_bigA ar Y.sact Y.rec_ Y.dec Y.place Y.cap Y.noch Y.symL Y.othT Y.othC hn cte hq hth rfl hPost
    (fun _ _ _ _ => True) (fun a σ' => UtPpTimeA Clock a σ' ∧ UtPreKeepA σ σ' ∧ DelBudA σ')
    (fun _ _ _ h H hm => ⟨h.1.cnStep H hm, h.2.1.cnStep H, delBud_cnStepA h.2.2 H⟩) ⟨hT0, hK0, hB0⟩
    (fun Rq' Nt' o _ => utBig_ppA (σ0 := σ) (Clock := Clock)
      (R := fun s a σ' => UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
        (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
        (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb
        (cslotAddrA cte) Rq' Nt' (Array.repeat 3#usize 0#u64) s a σ' o)
      hnd hNow hag (utPp_hookA (AR := AR) (Z := dropZA (utDA p sb.val) Z) ar hnd Pc
        (fun _ _ _ J sact nsw => utRst_hvpA J sact nsw) hC hNow hAr hirq hmb) (fun _ _ _ _ => trivial))
    hfi hbig hchunk
  rw [hres, WP.spec_ok] at R
  rcases R with ⟨-, σ3, _, _, hm, I, T, K, B⟩ | ⟨h, -⟩
  · exact ⟨σ3, hm, I.rec_, T, K, B⟩
  · cases h

variable {J7 : JSlotA S}

set_option maxHeartbeats 4000000 in
/-- **The decode-level top of a completed chunk loop** (module docstring). -/
theorem utDecode_recResetBigA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    (D : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s ex (cslotAddrA sl))
    (hcapF : obj.Slot.cap st (cslotAddrA sl) s = ok (.Untyped p sb fi false))
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hfm : A64FrameMasks st s)
    (vi : U64) (hvi : ar.virtualization a = ok vi) (hvirt : vi = 0#u64 ↔ fl4A64Virt = false)
    (hfan : Fl4SpecA64.retypeFanOutLimit = 256#64)
    (lbl : U64) (slbl : Fl4SpecA64.Data)
    (hlbl : Fl4SpecA64.genInvocationType slbl = .untypedRetype ↔ lbl = fl4_abi.label.UntypedRetype)
    (length buf : U64) (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)) (hex : ExtraOKA Z.th (L.mem s) ex exs)
    (hnochild : ¬ ∃ x, σ.cdt x = some sl)
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (othT0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (hnd : numDomains = 1) {Clock : A → MachineState → Prop} (Pc : NowAgreeA ar Clock)
    (hC : ∀ i, fl4RawCounterOracle i ≤ fl4RawCounterOracle (i + 1))
    (hNow : ∀ σ : State Unit, fl4ReadRawCounter σ.machineState = getCurrentTime σ.machineState)
    (hAr : ∀ (s : S) (a : A), AR a Z.hw → sched.update_timestamp st ar s a ⦃ r => AR r.2 Z.hw ⦄)
    (hirq : ∀ (a : A) (σ : State Unit), AR a Z.hw → Clock a σ.machineState →
      ar.irq_pending a ⦃ r => ∃ o ms, (o, { σ with machineState := ms }) ∈
        (doMachineOp (getActiveIRQ true) σ).1 ∧ (r.1 = true ↔ ¬ o = none) ∧
        ms.underlyingMemory = σ.machineState.underlyingMemory ∧
        ms.lastMachineTime = σ.machineState.lastMachineTime ∧ ms.timeState = σ.machineState.timeState ∧
        Clock r.2 ms ∧ AR r.2 Z.hw ⦄)
    (hmb : ∀ a : A, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hag : fl4MinBudget = MIN_BUDGET)
    (hFr : ∀ a ms ms', Clock a ms → ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime →
      Clock a ms')
    (hCl : Clock a σ.machineState) (hCnt : CounterStepA σ)
    -- the case: a used untyped of at least a chunk, and the reset completes
    (hfi : fi ≠ 0#u64) (hbig : 16 ≤ sb.val) {s3 : S} {a3 : A}
    (hres : untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
      ok (core.result.Result.Ok (), s3, a3))
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          ∃ (aligned nt usF dest off win : U64),
            res.1 = .Ok () ∧ ∃ σ3, (.ok (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run
                (stUpdA σ σ.curThread xT .restart)).1 ∧
              (∃ a4 : A, UtPpTimeA Clock a4 σ3 ∧ UtPreKeepA (stUpdA σ σ.curThread xT .restart) σ3 ∧ DelBudA σ3) ∧
              ∃ σ', (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run
                (stUpdA σ σ.curThread xT .restart)).1 ∧
              ∃ (Z0 : XSetsA) (m0 : McState),
                (Z0 = Z ∧ m0 = m ∨ Z0 = dropZA (utDA p sb.val) Z ∧ m0 = dropMA (utDA p sb.val) m) ∧
                UtKeepA σ3 σ' ∧
                ∃ (H'' : Heap) (OS'' U'' Ac' Pp'' Tb'' N'' E'' Rp'' : Set U64)
                    (Bf'' : Set (U64 × Fl4SpecA64.Word)) (stack'' : U64 → List U64) (κ'' : U64 → U64),
                  JStage3A st AR (utRecZA Z0 (cslotAddrA sl) nt usF aligned dest off win) H'' OS'' U'' Ac' Pp''
                    Tb'' Lv ia ie N'' E'' Rp'' Bf'' stack'' κ'' n (J5A st) (J7A st (J7R2A st ar nA)) res.2.1
                    res.2.2 σ' (utRtMA m0 (UtOfTyA 1 nt usF aligned win.val))) res ⦄ := by
  refine WP.spec_mono (utDecode_recResetGenA hA J.sact J.toJStage3A ex sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl
    slbl hlbl length buf args hlen hargs exs hex hnochild othT othC othT0 othC0 hn
    (fun xT a4 σ3 => UtPpTimeA Clock a4 σ3 ∧ UtPreKeepA (stUpdA σ σ.curThread xT .restart) σ3 ∧ DelBudA σ3) ?_ hVP
    hKt hK0) fun res h => h.monoQ fun inv g => ?_
  · intro xT hkT Y base nt us dest off win K _ hdrop
    have J2 := (utReset_startA Y.rec_ Y.dec Y.place Y.cap Y.noch Y.symL Y.othT Y.othC hn sl hsrc.choose_spec.1
      hsrc.choose_spec.2 rfl).1
    obtain ⟨T0, Kp0⟩ := utPre_startA J hkT J2 hCl hCnt hFr
    have B0 := utBig_budA J hkT Kp0 rfl rfl
    obtain ⟨σ3, hm, J3, T, Kp, B⟩ := utRetype_resetBigRunA ar sl hsrc.choose_spec.1 hsrc.choose_spec.2 Y hn hPost hchunk
      hnd Pc hC hNow hAr hirq hmb hag T0 Kp0 B0 hfi hbig hres
    have e := utRetype_splitA (st := st) ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) base nt us
      dest off win false
    rw [e, hres, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact hdrop hfi s3 a3 σ3 hres hm J3 ⟨T, Kp, B⟩
  · obtain ⟨base, retypeBase, t, us, slots, rfl, xT, hkT, aligned, nt, usF, dest, off, win, rd, hU, rfl, rfl, rfl,
      rfl, hok, σ3, hm, hW, Z0, m0, hZ, ⟨r, hr⟩, Kr⟩ := g
    obtain ⟨vm, kp, H'', OS'', U'', Ac', Pp'', Tb'', N'', E'', Rp'', Bf'', stack'', κ'', J'⟩ := Kr r hr
    obtain ⟨⟨⟩, σ1⟩ := r
    exact ⟨xT, hkT, aligned, nt, usF, dest, off, win, hok, σ3, hm, hW, _, vm _ _ _ _ _ (utInvoke_reset_memA hm hr),
      Z0, m0, hZ, kp, H'', OS'', U'', Ac', Pp'', Tb'', N'', E'', Rp'', Bf'', stack'', κ'', J'⟩

end

end

end Fl4ProofsA64.P3
