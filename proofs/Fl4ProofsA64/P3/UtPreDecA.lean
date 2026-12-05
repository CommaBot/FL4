/-
P3 (aarch64, A64-P3 Stage 5, line prst): **`untyped::decode` for a Retype whose reset is preempted**.

* `utRst_hvpA`: the preemption point's VSpace-word premise at a record (`vsOk` and `JStage3TA.vsr_offPPWA`).
* `utRetype_resetPreA`: a retype with `reset` whose `reset_untyped` returns `Preempted` (a case hypothesis): the result
  is `Preempted`, a preempted spec reset matches, and `JStage3A` holds over the dropped sets, with the timing facts and
  the frame (`UtPreKeepA`) at the exit.
* `utDecode_recResetPreA`: the same through `untyped::decode`, from the syscall-entry record.

None of the creation's premises is used: the retype stops inside the reset.

Named premises: [P] `ArchTotal`, `A64FrameMasks`, `hvi`/`hvirt`, `hfan`, `hn`, `hPost`, `hchunk`, `hnd`, the clock and
interrupt facts (`Pc`, `hC`, `hNow`, `hAr`, `hirq`, `hmb`, `hFr`, `hCl`, `hCnt`); [S] `othT`, `othC` (one core);
[J] `JSyscallA`. New theorems only.
-/
import Fl4ProofsA64.P3.UtPreCarryA
import Fl4ProofsA64.P3.UtRtResetPpA
import Fl4ProofsA64.P3.UtRstReadyA
import Fl4ProofsA64.P3.DelPpA
import Fl4ProofsA64.P3.Stage3PreemptTA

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

/-- **The preemption point's VSpace-word premise at a record** (module docstring). -/
theorem utRst_hvpA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u) :
    ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ ¬ PPW st s b := fun b hb =>
  ⟨VrOK.al J.vsOk b hb, (J.toTA sact noSwitch).vsr_offPPWA J.vsOk hb⟩

variable {Ud Acd Rq Nt : Set U64} {ex : Aeneas.Std.Array obj.Slot 3#usize} {p sb fi : U64}

set_option maxHeartbeats 1000000 in
/-- **A retype whose reset is preempted** (module docstring). -/
theorem utRetype_resetPreA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (ar : machine.Arch A) {s : S} {a : A}
    {σ : State Unit} (cte : CslotPtr) {qc : U64} (hq : cte.1 = specPtr qc) (hth : Z.th qc = some (.cnode cte.2.length))
    (Y : UtRstReadyA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m Ud Acd Rq Nt ex (cslotAddrA cte)
      p sb fi s a σ)
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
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
    (hT0 : UtPpTimeA Clock a (utDelStA (specPtr p) sb.val σ))
    (hK0 : UtPreKeepA σ (utDelStA (specPtr p) sb.val σ))
    {s3 : S} {a3 : A}
    (hres : untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Err .Preempted, s3, a3))
    (base nt us dest off win : U64) :
    untyped.retype st ar s a (cslotAddrA cte) true base nt us dest off win false ⦃ r =>
      r.1 = .Err .Preempted ∧ ∃ σ3, (.error (), σ3) ∈ ((resetUntypedCap (Z := Unit) cte).run σ).1 ∧
        JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
          (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
          (dropSetA (utDA p sb.val) Rp) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) r.2.1 r.2.2 σ3 (dropMA (utDA p sb.val) m) ∧
        UtPpTimeA Clock r.2.2 σ3 ∧ UtPreKeepA σ σ3 ⦄ := by
  have no : ∀ (s4 : S) (a4 : A),
      untyped.reset_untyped st ar s a (cslotAddrA cte) = ok (core.result.Result.Ok (), s4, a4) → False := by
    intro s4 a4 h
    rw [hres] at h
    cases (Prod.mk.inj (okinj h)).1
  refine utRetype_resetA ar cte hq hth Y hn hPost hchunk
    (fun o s a σ' => ∃ Rq' Nt' : Set U64, UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z)
      (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie
      (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
      (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb
      (cslotAddrA cte) Rq' Nt' (Array.repeat 3#usize 0#u64) s a σ' o ∧ (UtPpTimeA Clock a σ' ∧ UtPreKeepA σ σ'))
    (fun a σ' => UtPpTimeA Clock a σ' ∧ UtPreKeepA σ σ')
    (fun _ _ _ h H hm => ⟨h.1.cnStep H hm, h.2.cnStep H⟩) ⟨hT0, hK0⟩ ?hpp base nt us dest off win _
    (fun _ h _ => (no _ _ h).elim) (fun _ _ _ _ h _ _ _ _ _ => (no _ _ h).elim)
    (fun _ _ _ _ _ _ _ h _ _ _ => (no _ _ h).elim) ?hpre
  case hpp =>
    intro _ Rq' Nt' o _ s1 a1 σ1 h
    have hook := utPre_ppA (st := st) (ar := ar) (OS := dropSetA (utDA p sb.val) OS) (σ0 := σ) (Clock := Clock)
      (R := fun s a σ' => UtRstInvA (ar := ar) st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H)
        (dropSetA (utDA p sb.val) OS) U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
        (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
        (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n nA (dropMA (utDA p sb.val) m) p sb
        (cslotAddrA cte) Rq' Nt' (Array.repeat 3#usize 0#u64) s a σ' o)
      hnd hNow (utPp_hookA (AR := AR) (Z := dropZA (utDA p sb.val) Z) ar hnd Pc
        (fun _ _ _ J sact nsw => utRst_hvpA J sact nsw) hC hNow hAr hirq hmb)
    refine WP.spec_mono (hook s1 a1 σ1 h) ?_
    rintro r ⟨hc, σ', g⟩
    exact ⟨hc, σ', g.imp id fun ⟨e, mem, hR⟩ => ⟨e, mem, Rq', Nt', hR⟩⟩
  case hpre =>
    intro s4 a4 σ4 o hm ⟨_, _, I, T, K⟩
    exact ⟨rfl, σ4, hm, I.rec_, T, K⟩

variable {J5 J7 : JSlotA S}

set_option maxHeartbeats 1000000 in
/-- **The decode-level top of a preempted reset** (module docstring). -/
theorem utDecode_recResetPreA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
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
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : fi ≠ 0#u64 → ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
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
    (hFr : ∀ a ms ms', Clock a ms → ms'.timeState = ms.timeState → ms'.lastMachineTime = ms.lastMachineTime →
      Clock a ms')
    (hCl : Clock a σ.machineState) (hCnt : CounterStepA σ)
    {s3 : S} {a3 : A}
    (hres : untyped.reset_untyped st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a (cslotAddrA sl) =
      ok (core.result.Result.Err .Preempted, s3, a3)) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => res.1 = .Err .Preempted ∧
          ∃ (base retypeBase : Word) (t : ApiObjectType) (us : Nat) (slots : List CslotPtr),
          inv = .retype sl true base retypeBase t us slots false ∧
          ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
            ∃ σ3, (.error (), σ3) ∈ ((resetUntypedCap (Z := Unit) sl).run (stUpdA σ σ.curThread xT .restart)).1 ∧
              JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS)
                U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
                (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rp)
                (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA))
                res.2.1 res.2.2 σ3 (dropMA (utDA p sb.val) m) ∧
              UtPpTimeA Clock res.2.2 σ3 ∧ UtPreKeepA (stUpdA σ σ.curThread xT .restart) σ3) res ⦄ := by
  obtain ⟨qc, hq, hth⟩ := hsrc
  refine utDecode_resetA J.toJStage3A ex sl ⟨qc, hq, hth⟩ D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf
    args hlen hargs exs hex hnochild _ ?_
  intro aligned nt us dest off win t rd xT fiv X hU hkT _ _ _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrs, -⟩ := id hU
  have he := hrs.1 rfl
  obtain ⟨⟨⟩, he⟩ := he
  obtain ⟨y, hk, -, -, Y⟩ := utRstReady_restartA J.sact J.toJStage3A D P hcapF he RS.sym RS.run RS.cur RS.vs RS.vc
    othT othC
  obtain rfl : y = xT := by
    have h := hk.symm.trans hkT
    injection h with h
    injection h
  have J2 := (utReset_startA Y.rec_ Y.dec Y.place Y.cap Y.noch Y.symL Y.othT Y.othC hn sl hq hth rfl).1
  obtain ⟨T0, K0⟩ := utPre_startA J hkT J2 hCl hCnt hFr
  refine WP.spec_mono (utRetype_resetPreA ar sl hq hth Y hn hPost hchunk hnd Pc hC hNow hAr hirq hmb T0 K0 hres
    aligned nt us dest off win) ?_
  rintro res ⟨hr, σ3, hm, J3, T, K⟩
  exact ⟨hr, _, _, _, _, _, rfl, y, hkT, σ3, hm, J3, T, K⟩

end

end

end Fl4ProofsA64.P3
