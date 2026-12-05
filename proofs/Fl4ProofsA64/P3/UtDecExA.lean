/-
P3 (aarch64, A64-P3 Untyped): **the decode-level tops with a spec outcome**: FL4's result matches an existing outcome of
the spec's invocation (`fl4InvokeUntypedA64`) from the restarted state, and the record holds at that outcome.

* `utDecode_recNoResetExA`: no reset.
* `utDecode_recResetExA`: with a reset, the preempted outcome included.

From `utDecode_recNoResetA` / `utDecode_recResetA` and their premises. MakePool's top (`makePool_perform_dropA`)
already concludes a spec outcome. No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtDecRecA
import Fl4ProofsA64.P3.UtDecRecRstA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec Classical

noncomputable section

/-- `Q` may be weakened in `UPostA`. -/
theorem UPostA.monoQ {S A : Type} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.SEMonad Unit Fl4SpecA64.UntypedInvocation} {s : S} {a : A}
    {Q Q' : Fl4SpecA64.UntypedInvocation → core.result.Result Unit error.Exc × S × A → Prop}
    {res : core.result.Result Unit error.Exc × S × A} (h : UPostA σ m s a Q res) (g : ∀ inv, Q inv res → Q' inv res) :
    UPostA σ m s a Q' res :=
  h.imp id fun ⟨inv, r, q⟩ => ⟨inv, r, g inv q⟩

/-- A preempted reset preempts FL4's untyped invocation. -/
theorem utInvokeA64_preempted_memA {srcSlot : CslotPtr} {base retypeBase : Word} {t : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {dev : Bool} {σ σr : State Unit}
    (hr : (.error (), σr) ∈ ((resetUntypedCap (Z := Unit) srcSlot).run σ).1) :
    (.error (), σr) ∈ ((fl4InvokeUntypedA64 (Z := Unit)
      (.retype srcSlot true base retypeBase t objSz slots dev)).run σ).1 := by
  unfold fl4InvokeUntypedA64
  exact mem_bindE_errD (utInvoke_preempted_memA hr)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rq : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 1000000 in
/-- **The decode-level top, no reset, with its spec outcome** (module docstring). -/
theorem utDecode_recNoResetExA (hA : P0.ArchTotal ar)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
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
    (hchild : ∃ x, σ.cdt x = some sl)
    (hnew : ∀ aligned nt us dest off win : U64,
      UtArgs st s ex (cslotAddrA sl) p sb fi false false aligned nt us dest off win →
      PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s) ∧
        ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => res.1 = .Ok () ∧ ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          ∃ σ', (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run (stUpdA σ σ.curThread xT .restart)).1 ∧
            ∃ aligned nt usF dest off win : U64,
              UtArgs st s ex (cslotAddrA sl) p sb fi false false aligned nt usF dest off win ∧
              ∃ (H'' : Heap) (Z'' : XSetsA) (OS'' U'' Ac' Pp'' Tb'' N'' E'' Rp'' : Set U64)
                  (stack'' : U64 → List U64) (κ'' : U64 → U64) (m'' : McState),
                JStage3A st AR Z'' H'' OS'' U'' Ac' Pp'' Tb'' Lv ia ie N'' E'' Rp'' Bf stack'' κ'' n (J5A st)
                  (J7A st (J7R2A st ar nA)) res.2.1 res.2.2 σ' m'' ∧
                Z'' = utRecZA Z (cslotAddrA sl) nt usF aligned dest off win ∧
                OS'' = OS ∪ NewSl false nt usF aligned win ∧
                m'' = utRtMA m (UtOfTyA 1 nt usF aligned win.val)) res ⦄ := by
  refine WP.spec_mono (utDecode_recNoResetA hA J ex sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length buf
    args hlen hargs exs hex hchild hnew hVP hKt hK0) fun res h => h.monoQ fun inv g => ?_
  obtain ⟨base, retypeBase, t, us, slots, rfl, hok, xT, hkT, aligned, nt, usF, dest, off, win, hU, ⟨r, hr⟩, K⟩ := g
  obtain ⟨vm, -, H'', Z'', OS'', U'', Ac', Pp'', Tb'', N'', E'', Rp'', stack'', κ'', m'', J', eZ, eO, eM⟩ := K r hr
  obtain ⟨⟨⟩, σ1⟩ := r
  exact ⟨hok, xT, hkT, _, vm _ _ _ _ _ (utInvoke_noReset_memA hr), aligned, nt, usF, dest, off, win, hU, H'', Z'',
    OS'', U'', Ac', Pp'', Tb'', N'', E'', Rp'', stack'', κ'', m'', J', eZ, eO, eM⟩

set_option maxHeartbeats 1000000 in
/-- **The decode-level top, with a reset, with its spec outcome** (module docstring). -/
theorem utDecode_recResetExA [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)] (hA : P0.ArchTotal ar)
    (sact : SActA σ)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rq Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {p sb fi : U64} (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (sl : CslotPtr) (hsrc : ∃ q, sl.1 = specPtr q ∧ Z.th q = some (.cnode sl.2.length))
    {Ud Acd : Set U64}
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
    (hnew : ∀ aligned nt us dest off win : U64,
      UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt us dest off win →
      PlaceA (utRtThA (dropThA (utDA p sb.val) Z.th) false nt us aligned win.val) (L.ksb s) ∧
      PlaceA (utRtThA Z.th false nt us aligned win.val) (L.ksb s) ∧
        ∀ j, j < win.val → utRangedA nt.val → SpNoOvA (bjA aligned (zA nt.val us) j) (zOfA nt.val us.val))
    (othT : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)
      (L.nodeAt (L.wr s (stA (L.curW s)) sched.TS_RESTART) c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the decode-site's own state has no other core's current thread or SC in the region either
    (othT0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_THREAD)) ∉ utDA p sb.val)
    (othC0 : ∀ c ∈ Z.Cs, c ≠ L.cpu s → specPtr (L.mem s (L.nodeAt s c layout.node.CUR_SC)) ∉ utDA p sb.val)
    -- the reset
    (hn : nA.val = fl4A64Platform.s2IpaBits)
    (hPost : ∀ σ' : State Unit, ((), σ') ∈ (archPostResetUntyped (Z := Unit) false sb.val σ').1)
    (hchunk : resetChunkBits = 16)
    (hnd : numDomains = 1) {Clock : A → MachineState → Prop} (Pc : NowAgreeA ar Clock)
    (hvp : ∀ (s : S) (a : A) (σ : State Unit),
      JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS) U Ac
        (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N) (dropSetA (utDA p sb.val) E)
        (dropSetA (utDA p sb.val) Rq) (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st)
        (J7A st (J7R2A st ar nA)) s a σ (dropMA (utDA p sb.val) m) →
      ∀ b, VsR (L.ksb s) (dropSetA (utDA p sb.val) Pp ∪ Tb) b → Aligned b ∧ ¬ PPW st s b)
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
    (hT0 : ∀ xT, σ.kheap σ.curThread = some (.tcb xT) →
      UtPpTimeA Clock a (utDelStA (specPtr p) sb.val (stUpdA σ σ.curThread xT .restart)))
    -- the arch facts of the creation
    (hVP : ∀ a1 : A, UtVcpuPlatA ar a1) {k : U64 → U64}
    (hKt : ∀ (a1 : A) (i : U64), i.val < 511 → ar.kernel_ttbr1_entry a1 0#u64 i = ok (k i))
    (hK0 : ∀ i : U64, i.val < 256 → k i = 0#u64) :
    untyped.decode st ar s a lbl length (cslotAddrA sl) (.Untyped p sb fi false) buf ex ⦃ res =>
      UPostA σ (fl4DecodeUntypedInvocationVirt (Z := Unit) slbl (args.map UScalar.bv) sl
        (absCapA (.Untyped p sb fi false)) (exs.map Prod.fst)) s a
        (fun inv res => ∃ xT, σ.kheap σ.curThread = some (.tcb xT) ∧
          ∃ (aligned nt usF dest off win : U64),
            UtArgs st s ex (cslotAddrA sl) p sb fi false true aligned nt usF dest off win ∧
            ((res.1 = .Ok () ∧
                ∃ σ', (.ok (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run
                    (stUpdA σ σ.curThread xT .restart)).1 ∧
                  ∃ (Z0 : XSetsA) (m0 : McState),
                    (Z0 = Z ∧ m0 = m ∨ Z0 = dropZA (utDA p sb.val) Z ∧ m0 = dropMA (utDA p sb.val) m) ∧
                    ∃ (H'' : Heap) (OS'' U'' Ac' Pp'' Tb'' N'' E'' Rp'' : Set U64)
                        (Bf'' : Set (U64 × Fl4SpecA64.Word)) (stack'' : U64 → List U64) (κ'' : U64 → U64),
                      JStage3A st AR (utRecZA Z0 (cslotAddrA sl) nt usF aligned dest off win) H'' OS'' U'' Ac' Pp''
                        Tb'' Lv ia ie N'' E'' Rp'' Bf'' stack'' κ'' n (J5A st) (J7A st (J7R2A st ar nA)) res.2.1
                        res.2.2 σ' (utRtMA m0 (UtOfTyA 1 nt usF aligned win.val)))
             ∨ (res.1 = .Err .Preempted ∧
                ∃ σ', (.error (), σ') ∈ ((fl4InvokeUntypedA64 (Z := Unit) inv).run
                    (stUpdA σ σ.curThread xT .restart)).1 ∧
                  JStage3A st AR (dropZA (utDA p sb.val) Z) (dropHA (utDA p sb.val) H) (dropSetA (utDA p sb.val) OS)
                    U Ac (dropSetA (utDA p sb.val) Pp) Tb Lv ia ie (dropSetA (utDA p sb.val) N)
                    (dropSetA (utDA p sb.val) E) (dropSetA (utDA p sb.val) Rq)
                    (utBfOffA (utDA p sb.val) (dropBfA (utDA p sb.val) Bf)) stack κ n (J5A st) (J7A st (J7R2A st ar nA))
                    res.2.1 res.2.2 σ' (dropMA (utDA p sb.val) m)))) res ⦄ := by
  refine WP.spec_mono (utDecode_recResetA hA sact J ex sl hsrc D P hcapF RS hfm vi hvi hvirt hfan lbl slbl hlbl length
    buf args hlen hargs exs hex hnochild hnew othT othC othT0 othC0 hn hPost hchunk hnd Pc hvp hC hNow hAr hirq hmb hT0
    hVP hKt hK0) fun res h => h.monoQ fun inv g => ?_
  obtain ⟨base, retypeBase, t, us, slots, rfl, xT, hkT, aligned, nt, usF, dest, off, win, rd, hU, rfl, rfl, rfl, rfl,
    g⟩ := g
  refine ⟨xT, hkT, aligned, nt, usF, dest, off, win, hU, ?_⟩
  rcases g with ⟨hok, σ3, hm, Z0, m0, hZ, ⟨r, hr⟩, K⟩ | ⟨herr, σ3, hm, J'⟩
  · obtain ⟨vm, H'', OS'', U'', Ac', Pp'', Tb'', N'', E'', Rp'', Bf'', stack'', κ'', J'⟩ := K r hr
    obtain ⟨⟨⟩, σ1⟩ := r
    exact Or.inl ⟨hok, _, vm _ _ _ _ _ (utInvoke_reset_memA hm hr), Z0, m0, hZ, H'', OS'', U'', Ac', Pp'', Tb'', N'',
      E'', Rp'', Bf'', stack'', κ'', J'⟩
  · exact Or.inr ⟨herr, σ3, utInvokeA64_preempted_memA hm, J'⟩

end

end

end Fl4ProofsA64.P3
