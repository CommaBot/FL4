/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 4): **the record across `activate_thread`**
(`hExit`), and `syscall.finish` at the record with it discharged.

* `JStage3A.curScNotIdleA`: under [S] one node, a current SC that is not the idle SC's name is no idle SC.
* `JStage3A.activateA`: from the record at the schedule exit and `exitFactsA`'s facts there, `activate_thread` returns
  and the entry record `JStage3EntryA` holds at the activated state: the system invariants by A64 P1's walk
  (`activate_thread.sw`), the state relations from the exact outcome (`activate_thread_exactA`).
* `JStage3A.finishEA`: `finishFA` with `hExit` proved; left: `SchedGapA`, `BodyExitA`, `idleHead`, `hSig` (Lift 2a),
  [P] `ArRootKeepA`, `Fl4TicksToUsAgreeA`, [S4] `hNative`, [S] `numNodes = 1`.

Named premises of `activateA`: [P] `Fl4TicksToUsAgreeA`; [S4] `hNative` (the activated thread runs no guest);
[S] `numNodes = 1`.

New module.
-/
import Fl4ProofsA64.P3.Stage3KEntryActSpecA
import Fl4ProofsA64.P3.Stage3KEntryFinishFA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.OuterEntry Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The current SC is no core's idle SC** unless it is the idle SC's own name ([S] one node). -/
theorem JStage3A.curScNotIdleA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit}
    {m : McState} (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes J5 J7 s a σ m)
    (h : σ.curSc ≠ idleScPtr) : NotIdleScA m σ.curSc := by
  refine ⟨h, fun c hc e => ?_⟩
  have c0 : c = m.curCore := by
    have lt : m.curCore < fl4A64Platform.numNodes := J.sinv.mc.curCore_lt
    exact (Nat.lt_one_iff.1 (lt_of_lt_of_eq hc h1)).trans (Nat.lt_one_iff.1 (lt_of_lt_of_eq lt h1)).symm
  have w := J.sr.sch.curScOfW _ J.sr.sch.cpuCs
  rw [← J.sr.sch.core, J.sr.sch.csc] at w
  rw [c0] at e
  unfold scRenA at w
  split at w
  · exact h w
  · rename_i ne
    exact ne (w.symm.trans e)

set_option maxHeartbeats 4000000 in
/-- **The entry record across `activate_thread`** (module docstring). -/
theorem JStage3A.activateA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (facts : CurInvA σ ∧ OffOKA σ ∧ OffReadyA σ ∧ ActIdleA σ ∧ (σ.curSc ≠ idleScPtr → NotIdleScA m σ.curSc) ∧
      ValidMachineTimeA σ ∧ σ.schedulerAction = .resumeCurThread ∧
      (∀ x, σ.kheap σ.curThread = some (.tcb x) → ActivateStateOKA x.tcbState))
    (toUs : Fl4TicksToUsAgreeA ar a)
    (hNative : ∀ τ, ((), τ) ∈ (fl4ActivateThread (Z := Unit) σ).1 →
      ∀ y, τ.kheap τ.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    sched.activate_thread st ar s a ⦃ r => r.2 = a ∧ ∃ τ,
      fl4ActivateThread (Z := Unit) σ = ({((), τ)}, False) ∧
      JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 τ m ∧
      (τ.curThread ≠ τ.idleThread → ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbState ≠ .idleThreadState) ∧
      (∀ y, τ.kheap τ.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) ⦄ := by
  obtain ⟨curInv, offOK, offReady, actIdle, notIdle, validTime, hres, legalAll⟩ := facts
  have H3 := J.yieldQueueA
  have ht := H3.sched.curT
  have hcur := H3.sched.sch.curThread
  let t := L.curW s
  let q := σ.curThread
  have hq : q = specPtr t := hcur
  obtain ⟨x, hx0, R⟩ := J.ep.tcb t ht
  have hx : σ.kheap q = some (.tcb x) := by rw [hq]; exact hx0
  have legal := legalAll x hx
  have hcore : m.curCore < fl4A64Platform.numNodes := J.sinv.mc.curCore_lt
  have hc0 : 0#u64 ∈ Z.Cs := by
    obtain ⟨c, hc, e⟩ := J.coresAll 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hcore)
    have : c = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    exact this ▸ hc
  -- A64 P1's walk of the whole activation
  have walk : sched.activate_thread st ar s a ⦃ s' _ => SW st H Z.Cs OS Z.V ia ie Ac s s' ∧
      (L.actionW s' = L.actionW s ∨ L.actionW s' = 1#u64) ⦄ := by
    obtain ⟨Pt, Ub, Pp', Tb', Hr, Te, Kt, Lv', Re, bits, KLv, W⟩ := J7A.unp J.j7
    have I := J.delIn hA hPl W
    exact sched.activate_thread.sw (st := st) (ar := ar) hA a I hc0 J.ko (SW.start J.sys.sysl J.symL J.blkA)
  -- the spec's scheduler validity and the action
  have stIdle : ∀ y, σ.kheap σ.idleThread = some (.tcb y) → y.tcbState = .idleThreadState := fun y hy => by
    obtain ⟨z, hz, hs⟩ := J.sinv.idleTcb
    rw [hz] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    exact hs
  have hrs : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbState = .restart → TgtA σ.curThread σ := by
    intro y hy hr
    have ne : σ.curThread ≠ σ.idleThread := fun e => by
      have := stIdle y (e ▸ hy)
      rw [hr] at this
      cases this
    obtain ⟨⟨z, sc, hz, es, ha⟩, nr⟩ := J.schedValid.act hres ne
    exact ⟨⟨z, sc, hz, es, ha⟩, nr⟩
  refine WP.spec_mono (spec_andA (activate_thread_exactA H3 a J.scNZ toUs hx legal R.regs) walk) ?_
  rintro ⟨s', a'⟩ ⟨⟨ea, τ, x2, e1, H2, hC, SP, regs2, w0, SF, W⟩, post⟩
  change SW st H Z.Cs OS Z.V ia ie Ac s s' ∧ _ at post
  obtain ⟨Wk, -⟩ := post
  change a' = a at ea
  subst a'
  change WritesIn st s s' _ at w0 W
  change YieldQueueRelA (st := st) Z m κ s' τ at H2
  change ∀ rg, (L.mem s' (Endp.regA t (regIdxA rg))).bv = x2.tcbArch.tcbContext.userRegs rg at regs2
  have mem : ((), τ) ∈ (fl4ActivateThread (Z := Unit) σ).1 := by rw [e1]; exact Set.mem_singleton _
  have fa := activate_act σ hres hrs σ ⟨rfl, SchedValidA.toFIA J.schedValid⟩ ((), τ) mem
  have act : τ.schedulerAction = .resumeCurThread := fa.2
  have HS : SpecSchedA σ τ := SF.1
  have SSz : SSzA σ τ := SF.2.1
  have hum := SF.2.2
  have eτ : τ = { σ with kheap := τ.kheap } := by
    conv_lhs => rw [SP.rest]
    rw [act, ← hres]
  have fcur : τ.curThread = σ.curThread := hC
  have fidle : τ.idleThread = σ.idleThread := by
    have h := congrArg (fun z : State Unit => z.idleThread) eτ
    exact h
  have frq : τ.readyQueues = σ.readyQueues := by
    have h := congrArg (fun z : State Unit => z.readyQueues) eτ
    exact h
  have frel : τ.releaseQueue = σ.releaseQueue := by
    have h := congrArg (fun z : State Unit => z.releaseQueue) eτ
    exact h
  have fsc : τ.curSc = σ.curSc := by
    have h := congrArg (fun z : State Unit => z.curSc) eτ
    exact h
  have fct : τ.curTime = σ.curTime := by
    have h := congrArg (fun z : State Unit => z.curTime) eτ
    exact h
  have fco : τ.consumedTime = σ.consumedTime := by
    have h := congrArg (fun z : State Unit => z.consumedTime) eτ
    exact h
  have fms : τ.machineState = σ.machineState := by
    have h := congrArg (fun z : State Unit => z.machineState) eτ
    exact h
  -- the current TCB's fields
  obtain ⟨f, ex2⟩ := SP.tcb
  have x2state : x2.tcbState = activatedStateA x.tcbState := by rw [ex2]
  have x2sc : x2.tcbSchedContext = x.tcbSchedContext := by rw [ex2]
  have x2fault : x2.tcbFault = x.tcbFault := by rw [ex2]
  have x2bound : x2.tcbBoundNotification = x.tcbBoundNotification := by rw [ex2]
  have x2prio : x2.tcbPriority = x.tcbPriority := by rw [ex2]
  have x2dom : x2.tcbDomain = x.tcbDomain := by rw [ex2]
  have x2frame : x2.tcbIpcframe = x.tcbIpcframe := by rw [ex2]
  have x2buf : x2.tcbIpcBuffer = x.tcbIpcBuffer := by rw [ex2]
  have x2mcp : x2.tcbMcpriority = x.tcbMcpriority := by rw [ex2]
  have x2st : x2.tcbState = .running ∨ x2.tcbState = .idleThreadState := by
    have nv : x2.tcbState ≠ .ext .runningVM :=
      hNative τ mem x2 (by rw [fcur]; exact SP.at1)
    rw [x2state] at nv ⊢
    rcases legal with h | h | h | h <;> rw [h] at nv ⊢
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (nv rfl).elim
  have xNB : epBlocked x.tcbState = none ∧ (∀ p, x.tcbState ≠ .blockedOnNotification p) := by
    rcases legal with h | h | h | h <;> rw [h] <;> exact ⟨rfl, fun _ h => by cases h⟩
  have x2NB : epBlocked x2.tcbState = none ∧ (∀ p, x2.tcbState ≠ .blockedOnNotification p) ∧
      (∀ e d, x2.tcbState ≠ .blockedOnSend e d) ∧ (∀ e r d, x2.tcbState ≠ .blockedOnReceive e r d) ∧
      (∀ r, x2.tcbState ≠ .blockedOnReply r) ∧ ipcQueuedThreadState x2.tcbState = false := by
    rcases x2st with h | h <;> rw [h] <;>
      exact ⟨rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
        (fun _ h => by cases h), rfl⟩
  have x2idle : x.tcbState = .idleThreadState → x2.tcbState = .idleThreadState := fun h => by
    rw [x2state, h]; rfl
  have x2idle' : x2.tcbState = .idleThreadState → x.tcbState = .idleThreadState := fun h => by
    rw [x2state] at h
    revert h
    cases x.tcbState <;> intro h <;> first | rfl | cases h
  have x2run : runnable x.tcbState = true → runnable x2.tcbState = true := fun h => by
    rcases x2st with e | e
    · rw [e]; rfl
    · rw [x2idle' e] at h; cases h
  -- the heap
  have tcbF : ∀ p z, σ.kheap p = some (.tcb z) → ∃ z', τ.kheap p = some (.tcb z') ∧
      ((p = q ∧ z = x ∧ z' = x2) ∨ (p ≠ q ∧ z' = z)) := fun p z h => by
    by_cases e : p = q
    · subst e
      rw [hx] at h
      exact ⟨x2, SP.at1, Or.inl ⟨rfl, (KernelObject.tcb.inj (Option.some.inj h)).symm, rfl⟩⟩
    rcases SP.other p e with o | ⟨y, n, c, h0, -⟩
    · exact ⟨z, o.trans h, Or.inr ⟨e, rfl⟩⟩
    · rw [h0] at h; cases h
  have tcbB : ∀ p z', τ.kheap p = some (.tcb z') →
      (p = q ∧ z' = x2) ∨ (p ≠ q ∧ σ.kheap p = some (.tcb z')) := fun p z' h => by
    by_cases e : p = q
    · subst e
      rw [SP.at1] at h
      exact Or.inl ⟨rfl, (KernelObject.tcb.inj (Option.some.inj h)).symm⟩
    rcases SP.other p e with o | ⟨y, n, c, -, h1'⟩
    · exact Or.inr ⟨e, o ▸ h⟩
    · rw [h1'] at h; cases h
  have objF : ∀ p o, σ.kheap p = some o → (∀ z, o ≠ .tcb z) → (∀ y n, o ≠ .schedContext y n) →
      τ.kheap p = some o := fun p o h nt ns => by
    have e : p ≠ q := fun e => by rw [e, hx] at h; exact nt x (Option.some.inj h).symm
    rcases SP.other p e with o' | ⟨y, n, c, h0, -⟩
    · exact o'.trans h
    · rw [h0] at h; exact absurd (Option.some.inj h).symm (ns y n)
  have objB : ∀ p o, τ.kheap p = some o → (∀ z, o ≠ .tcb z) → (∀ y n, o ≠ .schedContext y n) →
      σ.kheap p = some o := fun p o h nt ns => by
    have e : p ≠ q := fun e => by rw [e, SP.at1] at h; exact nt x2 (Option.some.inj h).symm
    rcases SP.other p e with o' | ⟨y, n, c, -, h1'⟩
    · exact o' ▸ h
    · rw [h1'] at h; exact absurd (Option.some.inj h).symm (ns _ n)
  have scF : ∀ p y n, σ.kheap p = some (.schedContext y n) → ∃ y', τ.kheap p = some (.schedContext y' n) ∧
      (∃ c yf, y' = { y with scConsumed := c, scYieldFrom := yf }) := fun p y n h => by
    have e : p ≠ q := fun e => by rw [e, hx] at h; cases h
    rcases SP.other p e with o | ⟨y0, n0, c, h0, h1'⟩
    · exact ⟨y, o.trans h, y.scConsumed, y.scYieldFrom, rfl⟩
    · rw [h0] at h
      obtain ⟨ey, en⟩ := KernelObject.schedContext.inj (Option.some.inj h)
      subst ey en
      exact ⟨_, h1', c, none, rfl⟩
  have scB : ∀ p y' n, τ.kheap p = some (.schedContext y' n) → ∃ y, σ.kheap p = some (.schedContext y n) ∧
      (∃ c yf, y' = { y with scConsumed := c, scYieldFrom := yf }) := fun p y' n h => by
    have e : p ≠ q := fun e => by rw [e, SP.at1] at h; cases h
    rcases SP.other p e with o | ⟨y0, n0, c, h0, h1'⟩
    · exact ⟨y', o ▸ h, y'.scConsumed, y'.scYieldFrom, rfl⟩
    · rw [h1'] at h
      obtain ⟨ey, en⟩ := KernelObject.schedContext.inj (Option.some.inj h)
      subst ey en
      exact ⟨y0, h0, c, none, rfl⟩
  -- the memory
  have N1 := J.sr.toSchedSRN
  have htA := N1.core.tcbs t ht
  have PE := J.iplaced.e
  have mk : ∀ b, Aligned b → ¬ MWrA (st := st) Z m σ s b → ¬ ActWordA t b → L.mem s' b = L.mem s b :=
    fun b hb h1' h2 => w0.mem_eq hb fun h => h.elim h1' h2
  have actT : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 →
      (u ≠ t ∨ (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3472 ∧ K.val ≠ 512 ∧ K.val ≠ 3328)) →
      ¬ ActWordA t (wa u K) := by
    intro u hu K hK h h'
    have huA := N1.core.tcbs u hu
    have ne : ∀ K' : U64, K'.val < 4096 → (K.val ≠ K'.val ∨ u ≠ t) → wa u K ≠ wa t K' := by
      intro K' hK' hh
      refine field_ne huA htA hK hK' fun e => ?_
      exact hh.resolve_right (fun c => c e)
    have go : ∀ K' : U64, K'.val < 4096 → (K.val = K'.val → u ≠ t) → wa u K ≠ wa t K' := fun K' hK' hh =>
      ne K' hK' (by by_cases c : K.val = K'.val; exacts [Or.inr (hh c), Or.inl c])
    have side : ∀ v : Nat, (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3472 ∧ K.val ≠ 512 ∧
        K.val ≠ 3328 → K.val ≠ v) → K.val = v → u ≠ t := fun v hv e =>
      h.resolve_right fun c => hv c e
    have h3472 : (3472#u64 : U64).val = 3472 := by decide
    rcases h' with e | e | e | e | e | e
    · exact go 256#u64 (by decide) (side _ (fun c => by simpa using c.1)) e
    · exact go 264#u64 (by decide) (side _ (fun c => by simpa using c.2.1)) e
    · exact go 272#u64 (by decide) (side _ (fun c => by simpa using c.2.2.1)) e
    · change wa u K = wa t 3472#u64 at e
      exact go 3472#u64 (by decide) (side _ (fun c => by rw [h3472]; exact c.2.2.2.1)) e
    · exact go 512#u64 (by decide) (side _ (fun c => by simpa using c.2.2.2.2.1)) e
    · rw [stA_eq] at e
      exact go 3328#u64 (by decide) (side _ (fun c => by simpa using c.2.2.2.2.2)) e
  have kT : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      (u ≠ t ∨ (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3472 ∧ K.val ≠ 512 ∧ K.val ≠ 3328)) →
      L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1' h2 h3 h4 =>
    mk _ (field_aligned (N1.core.tcbs u hu) h1' h2) (tcbK_offMWrA N1 hu h1' h3) (actT u hu K h1' h4)
  -- a word outside every TCB of `T` is no activation word
  have actOff : ∀ b : U64, (b.val < t.val ∨ t.val + 4096 ≤ b.val) → ¬ ActWordA t b := by
    intro b hb h'
    have v : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val htA hK
    have go : ∀ K : U64, K.val < 4096 → b ≠ wa t K := fun K hK e => by
      have := congrArg (fun w : U64 => w.val) e
      simp only [v K hK] at this
      omega
    rcases h' with e | e | e | e | e | e
    · exact go _ (by decide) e
    · exact go _ (by decide) e
    · exact go _ (by decide) e
    · exact go 3472#u64 (by decide) e
    · exact go _ (by decide) e
    · rw [stA_eq] at e; exact go _ (by decide) e
  have w : WritesIn st s s' (SchedStepWA (st := st) Z m σ s) := W
  have wN : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) := w.mono fun _ h => Or.inl h
  have kb : L.ksb s' = L.ksb s := w.1
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Z.Q Z.R := by
    obtain ⟨Q0, R0, h⟩ := Wk.1.blk.1
    exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact H2.sched.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine wN.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q' := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q'.al, q'.om, q'.sg, q'.os, RegionOffNodes.ksb kb q'.ks⟩
  -- endpoints
  let σc : State Unit := { σ with kheap := fun p => if p = q then σ.kheap p else τ.kheap p }
  have cq : σc.kheap q = σ.kheap q := if_pos rfl
  have cne : ∀ p, p ≠ q → σc.kheap p = τ.kheap p := fun p h => if_neg h
  have cT : ∀ p z, σ.kheap p = some (.tcb z) → σc.kheap p = some (.tcb z) := fun p z h => by
    by_cases e : p = q
    · rw [e] at h ⊢; rw [cq]; exact h
    obtain ⟨z', hz, c⟩ := tcbF p z h
    rcases c with ⟨c, -⟩ | ⟨-, c⟩
    · exact absurd c e
    · rw [cne p e, hz, c]
  have cO : ∀ p o, σ.kheap p = some o → (∀ z, o ≠ .tcb z) → (∀ y n, o ≠ .schedContext y n) →
      σc.kheap p = some o := fun p o h nt ns => by
    have e : p ≠ q := fun e => by rw [e, hx] at h; exact nt x (Option.some.inj h).symm
    rw [cne p e]; exact objF p o h nt ns
  have eτc : τ = { σc with kheap := Function.update σc.kheap q (some (.tcb x2)) } := by
    have : Function.update σc.kheap q (some (.tcb x2)) = τ.kheap := by
      funext p
      by_cases e : p = q
      · rw [e, Function.update_self, SP.at1]
      · rw [Function.update_of_ne e, cne p e]
    conv_lhs => rw [eτ]
    simp only [σc]
    rw [show (Function.update (fun p => if p = q then σ.kheap p else τ.kheap p) q (some (.tcb x2))) = τ.kheap from this]
  have epc : EpStateRel Z.T E Rp Bf (L.mem s) σc := by
    refine J.ep.frame PE (fun _ _ _ => rfl) ⟨fun p z h => cO p _ h (by intro _ c; cases c) (by intro _ _ c; cases c),
      fun p z h => ⟨z, cO p _ h (by intro _ c; cases c) (by intro _ _ c; cases c), rfl⟩,
      fun p z h => ⟨z, cT p z h, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have eqT : ∀ y, y ∈ Z.T → specPtr y = q → y = t := fun y _ h => specPtr_inj (h.trans hq)
  have epq : ∀ e ∈ E, ∀ z, σc.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz hm
    obtain ⟨z0, hz0, hr⟩ := J.ep.ep e he
    have := cO _ _ hz0 (by intro _ c; cases c) (by intro _ _ c; cases c)
    rw [this] at hz
    obtain rfl := KernelObject.endpoint.inj (Option.some.inj hz)
    have code := R.st
    have nb : tsCode x.tcbState ≠ 3 ∧ tsCode x.tcbState ≠ 4 := by
      rcases legal with h | h | h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩
    cases z0 with
    | idleEP => exact absurd hm (by simp [Endpoint.epQueue])
    | sendEP l =>
      obtain ⟨-, xs, -, el, -, hall⟩ := hr
      have hm' : specPtr t ∈ xs.map specPtr := el ▸ hm
      have := (hall t (mem_map_specPtrSc.1 hm')).1
      exact nb.2 (code.symm.trans this)
    | recvEP l =>
      obtain ⟨-, xs, -, el, -, hall⟩ := hr
      have hm' : specPtr t ∈ xs.map specPtr := el ▸ hm
      have := (hall t (mem_map_specPtrSc.1 hm')).1
      exact nb.1 (code.symm.trans this)
  have efOff : ∀ b, Aligned b → EFoot Z.T E Rp Bf b → ¬ TF t b → L.mem s' b = L.mem s b := by
    intro b hb hf ntf
    refine mk b hb (endpFootOffWrite N1 J.ipcPlace hf) fun h' => ?_
    have v : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => field_val htA hK
    have tf : ∀ K : U64, K.val < 4096 → TOffN K.val → b = wa t K → False := fun K hK hn e => by
      refine ntf ⟨?_, ?_⟩
      · rw [e, v K hK]; omega
      · rw [e, v K hK, Nat.add_sub_cancel_left]; exact hn
    rcases h' with e | e | e | e | e | e
    · exact tf 256#u64 (by decide) (by unfold TOffN; simp) e
    · exact tf 264#u64 (by decide) (by unfold TOffN; simp) e
    · exact tf 272#u64 (by decide) (by unfold TOffN; simp) e
    · change b = wa t 3472#u64 at e
      have tv : t.val = (L.curW s).val := rfl
      have bv : b.val = t.val + 3472 := by
        rw [e, v _ (by decide)]; rfl
      rcases hf with ⟨e', he, h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, h⟩ | h
      · have := PE.et e' he t ht; omega
      · have := PE.rt r hr t ht; omega
      · by_cases eu : u = t
        · subst eu
          rcases h with h | h
          · have := h.2; rw [bv, Nat.add_sub_cancel_left] at this; unfold TOffN at this; omega
          · unfold TL at h; omega
        · have d : u.val + 4096 ≤ t.val ∨ t.val + 4096 ≤ u.val := by
            have := tcb_disj PE hu ht (Ne.symm eu)
            omega
          rcases h with h | h
          · have := TF.range h; have := h.1; omega
          · unfold TL at h; omega
      · have := PE.bt b h t ht; omega
    · exact tf 512#u64 (by decide) (by unfold TOffN; simp) e
    · rw [stA_eq] at e
      exact tf 3328#u64 (by decide) (by unfold TOffN; simp) e
  have stK : (L.mem s' (stA t)).val = tsCode x2.tcbState := by
    have h := H2.states t ht x2 (by rw [← hq]; exact SP.at1)
    rw [h]
    rcases x2st with e | e <;> rw [e] <;> rfl
  have kf : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) →
      (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3472 ∧ K.val ≠ 512 ∧ K.val ≠ 3328) →
      L.mem s' (wa t K) = L.mem s (wa t K) := fun K a1 a2 a3 a4 => kT t ht K a1 a2 a3 (Or.inr a4)
  have prioK : L.mem s' (prioA t) = L.mem s (prioA t) := by
    rw [prioA_eq']; exact kf _ (by simp) (by simp) (by simp) (by simp)
  have blkK : ∀ u ∈ Z.T, L.mem s' (Notif.tBlockA u) = L.mem s (Notif.tBlockA u) := fun u hu => by
    rw [Notif.tBlockA_eq]
    exact kT u hu _ (by simp) (by simp) (by simp) (Or.inr (by simp))
  have rel : TcbRelE Rp (L.mem s') t x2 := by
    have w3 : ∀ K : U64, (K = 3368#u64 ∨ K = 3376#u64 ∨ K = 3384#u64 ∨ K = 3392#u64 ∨ K = 3400#u64 ∨
        K = 3408#u64 ∨ K = 3416#u64 ∨ K = 3424#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := fun K h => by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact kf _ (by decide) (by decide) (by decide) (by decide)
    have bound : L.mem s' (tBoundA t) = L.mem s (tBoundA t) := w3 _ (Or.inl rfl)
    have fl : L.mem s' (tFaultA t) = L.mem s (tFaultA t) := w3 _ (Or.inr (Or.inl rfl))
    have f0 : L.mem s' (tFw0A t) = L.mem s (tFw0A t) := w3 _ (Or.inr (Or.inr (Or.inl rfl)))
    have f1 : L.mem s' (tFw1A t) = L.mem s (tFw1A t) := w3 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have f2 : L.mem s' (tFw2A t) = L.mem s (tFw2A t) := w3 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have l0 : L.mem s' (tLfA t) = L.mem s (tLfA t) := w3 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have l1 : L.mem s' (tLf0A t) = L.mem s (tLf0A t) :=
      w3 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    have l2 : L.mem s' (tLf1A t) = L.mem s (tLf1A t) :=
      w3 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    exact
      { st := stK
        blk := fun e h => by rw [x2NB.1] at h; cases h
        send := fun e d h => absurd h (x2NB.2.2.1 e d)
        recv := fun e r d h => absurd h (x2NB.2.2.2.1 e r d)
        reply := fun r h => absurd h (x2NB.2.2.2.2.1 r)
        regs := regs2
        prio := by rw [prioK, x2prio]; exact R.prio
        fault0 := by rw [fl, x2fault]; exact R.fault0
        faultT := by rw [fl, x2fault]; exact R.faultT
        bound := by rw [bound, x2bound]; exact R.bound
        faultR := by
          have := R.faultR
          unfold FaultRel at this ⊢
          rw [fl, f0, f1, f2, l0, l1, l2, x2fault]
          exact this }
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') τ := by
    have h := epc.upd_tcb PE ht x2 (m' := L.mem s') (fun b hb h => efOff b hb h.1 h.2) (Or.inl epq) rel
    rw [eτc]
    rw [hq] at *
    exact h
  -- notifications
  have nt0 : NtfnStateRel N Z.T (L.mem s) σc := by
    refine J.ntfn.frame J.iplaced.n (fun _ _ _ => rfl)
      ⟨fun p z h => cO p _ h (by intro _ c; cases c) (by intro _ _ c; cases c),
        fun p z h => ⟨z, cT p z h, rfl, rfl, rfl⟩⟩
  have PN := J.iplaced.n
  have nfK : ∀ b, Aligned b → Notif.NFoot N Z.T b → ¬ ActWordA t b → L.mem s' b = L.mem s b := fun b hb hf ha =>
    mk b hb (nfoot_offMWrA N1 J.ipcPlace.notification hf) ha
  have ntq : ∀ n' ∈ N, ∀ z, σc.kheap (specPtr n') = some (.notification z) → specPtr t ∉ z.ntfnObj.ntfnQueue := by
    intro n' hn z hz hm
    obtain ⟨z0, hz0, hr⟩ := J.ntfn.ntfn n' hn
    have := cO _ _ hz0 (by intro _ c; cases c) (by intro _ _ c; cases c)
    rw [this] at hz
    obtain rfl := KernelObject.notification.inj (Option.some.inj hz)
    have hobj := hr.obj
    have code := R.st
    have nb : tsCode x.tcbState ≠ 6 := by
      rcases legal with h | h | h | h <;> rw [h] <;> decide
    revert hm hobj
    cases z0.ntfnObj with
    | idleNtfn => intro hm _; exact absurd hm (by simp [Ntfn.ntfnQueue])
    | activeNtfn _ => intro hm _; exact absurd hm (by simp [Ntfn.ntfnQueue])
    | waitingNtfn l =>
      intro hm hobj
      obtain ⟨-, xs, -, el, -, hall⟩ := hobj
      have hm' : specPtr t ∈ xs.map specPtr := el ▸ hm
      have := (hall t (mem_map_specPtrSc.1 hm')).1
      exact nb (code.symm.trans this)
  have ntfn : NtfnStateRel N Z.T (L.mem s') τ := by
    have hN : ∀ n' ∈ N, NWordsEq (L.mem s) (L.mem s') n' := fun n' hn => by
      have k : ∀ b, Aligned b → Notif.NFoot N Z.T b → (n'.val ≤ b.val ∧ b.val < n'.val + 40) →
          L.mem s' b = L.mem s b := fun b hb hf hr => by
        refine nfK b hb hf (actOff b ?_)
        have := PN.disj n' hn t ht
        omega
      have go : ∀ b, Aligned b ∧ Notif.NFoot N Z.T b → (n'.val ≤ b.val ∧ b.val < n'.val + 40) →
          L.mem s' b = L.mem s b := fun b h r => k b h.1 h.2 r
      have ha := PN.ntfn n' hn
      have v : ∀ K : U64, K.val < 40 → (wa n' K).val = n'.val + K.val := fun K h =>
        nfield_val ha (by omega : K.val < 64)
      have e0 : (epHeadA n').val = n'.val + 0 := by rw [Notif.epHeadA_eq, v 0#u64 (by decide)]; rfl
      have e1 : (epTSA n').val = n'.val + 8 := by rw [Notif.epTSA_eq, v 8#u64 (by decide)]; rfl
      have e2 : (nBadgeA n').val = n'.val + 16 := by rw [nBadgeA_eq, v 16#u64 (by decide)]; rfl
      have e3 : (nBoundA n').val = n'.val + 24 := by rw [nBoundA_eq, v 24#u64 (by decide)]; rfl
      have e4 : (nScA n').val = n'.val + 32 := by rw [nScA_eq, v 32#u64 (by decide)]; rfl
      exact ⟨go _ (foot_head PN hn) (by omega), go _ (foot_ts PN hn) (by omega), go _ (foot_badge PN hn) (by omega),
        go _ (foot_bound PN hn) (by omega), go _ (foot_sc PN hn) (by omega)⟩
    have hT : ∀ y ∈ Z.T, y ≠ t → TFieldsEq (L.mem s) (L.mem s') y := fun y hy hne => by
      have o : ∀ K : U64, K.val < 4096 → ¬ ActWordA t (wa y K) := fun K hK => actT y hy K hK (Or.inl hne)
      refine ⟨nfK _ (foot_st PN hy).1 (foot_st PN hy).2 ?_, nfK _ (foot_blk PN hy).1 (foot_blk PN hy).2 ?_,
        nfK _ (foot_breg PN hy).1 (foot_breg PN hy).2 ?_, nfK _ (foot_prio PN hy).1 (foot_prio PN hy).2 ?_⟩
      · rw [stA_eq]; exact o _ (by simp)
      · rw [Notif.tBlockA_eq]; exact o _ (by simp)
      · rw [Notif.badgeRegA_eq]; exact o _ (by simp)
      · rw [prioA_eq']; exact o _ (by simp)
    have hL : ∀ y ∈ Z.T, TLinksEq (L.mem s) (L.mem s') y := fun y hy => by
      refine ⟨nfK _ (foot_prev PN hy).1 (foot_prev PN hy).2 ?_, nfK _ (foot_next PN hy).1 (foot_next PN hy).2 ?_⟩
      · rw [Notif.prevEp_eq]; exact actT y hy _ (by simp) (Or.inr (by simp))
      · rw [Notif.nextEp_eq]; exact actT y hy _ (by simp) (Or.inr (by simp))
    have rel1 : TcbRel1 (L.mem s') t x2 := by
      refine ⟨stK, fun n' h => absurd h (x2NB.2.1 n'), ?_, ?_⟩
      · rw [badgeRegA_eq_regA]; exact regs2 badge_register
      · rw [prioK, x2prio]; exact R.prio
    have h := nt0.upd_tcb ht x2 (m' := L.mem s') hN hT hL (Or.inl ntq) rel1
    rw [eτc]
    rw [hq] at *
    exact h
  -- replies
  have reply : ReplyStackRelA (L.mem s') Rp Z.C τ (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ y n h => ?_) (fun r hr y h => ?_)
    · obtain ⟨r32, -, rfit⟩ := PE.rep r hr
      have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
        intro o o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine mk _ ?_ (other_offMWrA N1 (J.ipcPlace.reply r hr) (by omega) (by omega)) (actOff _ ?_)
        · show (wa r o).val % 8 = 0
          omega
        · have := PE.rt r hr t ht
          omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
    · obtain ⟨y', hy', c', yf, e⟩ := scF _ _ _ h
      exact ⟨y', n, hy', by rw [e]⟩
    · exact ⟨y, objB _ _ h (by intro _ c; cases c) (by intro _ _ c; cases c), rfl⟩
  have bufCover : BufCover st Z.T Bf s' τ := by
    refine J.bufCover_wA w0 (fun u hu K hK h => ?_) (fun p z h => ?_)
    · have hK1 : K.val < 4096 := by omega
      have off : K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592 := by omega
      exact h.elim (tcbK_offMWrA N1 hu hK1 off) (actT u hu K hK1 (Or.inr (by omega)))
    · obtain ⟨z', hz, c⟩ := tcbF p z h
      rcases c with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
      · exact ⟨z', hz, by rw [ez', ez, x2frame], by rw [ez', ez, x2buf]⟩
      · exact ⟨z', hz, by rw [ez'], by rw [ez']⟩
  have bufAl : UtBufAlA Z.T τ := fun u hu y hy => by
    rcases tcbB _ _ hy with ⟨e, ey⟩ | ⟨-, h⟩
    · rw [ey, x2buf]
      exact J.bufAl u hu x (by rw [e]; exact hx)
    · exact J.bufAl u hu y h
  have idleNF : IdleNoFaultA m τ := fun c hc => by
    obtain ⟨z, hz, hf⟩ := J.idleNoFault c hc
    obtain ⟨z', hz', k⟩ := tcbF _ _ hz
    refine ⟨z', hz', ?_⟩
    rcases k with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
    · rw [ez', x2fault, ← ez]; exact hf
    · rw [ez']; exact hf
  have scCov : ScCovA Z.C m τ := fun p y n h => by
    obtain ⟨y0, h0⟩ := SSz p y n h
    exact J.scCov p y0 n h0
  have f3 : ∀ c < fl4A64Platform.numNodes, ∃ z, τ.kheap (m.idleThreadOf c) = some (.tcb z) ∧
      z.tcbState = .idleThreadState := fun c hc => by
    obtain ⟨z, hz, hs⟩ := J.sidle.f3 c hc
    obtain ⟨z', hz', k⟩ := tcbF _ _ hz
    refine ⟨z', hz', ?_⟩
    rcases k with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
    · rw [ez']; exact x2idle (ez ▸ hs)
    · rw [ez']; exact hs
  have idleVt : ∀ c < fl4A64Platform.numNodes,
      vtCapA τ (m.idleThreadOf c) = some .nullCap ∧ vcpuOfA τ (m.idleThreadOf c) = none := fun c hc => by
    obtain ⟨z, hz, -⟩ := J.sidle.f3 c hc
    obtain ⟨z', hz', k⟩ := tcbF _ _ hz
    have ev : z'.tcbVtable = z.tcbVtable ∧ z'.tcbArch.tcbVcpu = z.tcbArch.tcbVcpu := by
      rcases k with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
      · exact ⟨by rw [ez', ez, ex2], by rw [ez', ez, ex2]; rfl⟩
      · exact ⟨by rw [ez'], by rw [ez']⟩
    exact idleVtKeepA hz hz' ev.1 ev.2 (J.sidle.idleSlot c hc) (J.sidle.idleBound c hc)
  have sidle : SIdleA τ m fl4A64Platform.numNodes := by
    refine ⟨f3, fun y n hy => ?_, fun p y n hy he => ?_, J.sidle.f6.of_eq HS.specCapAt, fun y n hy => ?_,
      fun c hc => (idleVt c hc).1, fun c hc => (idleVt c hc).2⟩
    · obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ hy
      rw [e]; exact J.sidle.f4 y0 n h0
    · obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ hy
      exact J.sidle.f5 p y0 n h0 (by rw [fidle] at he; rw [e] at he; exact he)
    · obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ hy
      rw [e, fct]; exact J.sidle.f7 y0 n h0
  have idleT : ∀ z, σ.kheap σ.idleThread = some (.tcb z) → ∃ z', τ.kheap σ.idleThread = some (.tcb z') ∧
      z'.tcbSchedContext = z.tcbSchedContext ∧ (z.tcbState = .idleThreadState → z'.tcbState = .idleThreadState) := by
    intro z hz
    obtain ⟨z', hz', k⟩ := tcbF _ _ hz
    refine ⟨z', hz', ?_⟩
    rcases k with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
    · rw [ez', ez]; exact ⟨x2sc, x2idle⟩
    · rw [ez']; exact ⟨rfl, id⟩
  have capB : ∀ p o b c, τ.kheap p = some o → capOf o b = some c →
      ∃ o0, σ.kheap p = some o0 ∧ capOf o0 b = some c := by
    intro p o b c ho hc
    cases o with
    | cnode k tb =>
      exact ⟨_, objB p _ ho (by intro _ e; cases e) (by intro _ _ e; cases e), hc⟩
    | tcb z =>
      rcases tcbB p z ho with ⟨e, ez⟩ | ⟨-, h⟩
      · refine ⟨.tcb x, by rw [e]; exact hx, ?_⟩
        rw [← hc, ez, ex2]
        rfl
      · exact ⟨_, h, hc⟩
    | _ => cases hc
  have sinv : SInvXA τ m fl4A64Platform.numNodes := by
    refine
      { mc := J.sinv.mc
        view := ?_
        curTcb := ⟨x2, by rw [fcur]; exact SP.at1⟩
        idleTcb := ?_
        onlyIdle := fun p z h hs => ?_
        idleSc := ?_
        curSc := ?_
        ctQ := fun _ => by rw [frq, fcur]; exact J.sinv.ctQ hres
        idleQ := by rw [frq]; exact J.sinv.idleQ
        rq := ?_
        rls := ?_
        rpos := ?_
        irqN := ?_
        zc := ?_
        rlsRun := ?_
        curScReady := ?_
        faultSt := ?_ }
    · show τ.idleThread = m.idleThreadOf m.curCore
      rw [fidle]; exact J.sinv.view
    · obtain ⟨z, hz, hs⟩ := J.sinv.idleTcb
      obtain ⟨z', hz', -, k⟩ := idleT z hz
      exact ⟨z', by rw [fidle]; exact hz', k hs⟩
    · rcases tcbB p z h with ⟨e, ez⟩ | ⟨-, h0⟩
      · rw [e]
        exact J.sinv.onlyIdle q x hx (x2idle' (ez ▸ hs))
      · exact J.sinv.onlyIdle p z h0 hs
    · obtain ⟨z, y, n, hz, es, hy, ht'⟩ := J.sinv.idleSc
      obtain ⟨z', hz', e1', -⟩ := idleT z hz
      obtain ⟨y', hy', c, yf, ey⟩ := scF _ _ _ hy
      exact ⟨z', y', n, by rw [fidle]; exact hz', e1'.trans es, hy', by rw [ey, fidle]; exact ht'⟩
    · obtain ⟨y, n, hy⟩ := J.sinv.curSc
      obtain ⟨y', hy', -⟩ := scF _ _ _ hy
      exact ⟨y', n, by rw [fsc]; exact hy'⟩
    · intro d p u hm
      rw [frq] at hm
      obtain ⟨z, hz, hr⟩ := J.sinv.rq d p u hm
      obtain ⟨z', hz', k⟩ := tcbF _ _ hz
      refine ⟨z', hz', ?_⟩
      rcases k with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
      · rw [ez']; exact x2run (ez ▸ hr)
      · rw [ez']; exact hr
    · intro u hm
      rw [frel] at hm
      obtain ⟨z, hz⟩ := J.sinv.rls u hm
      obtain ⟨z', hz', -⟩ := tcbF _ _ hz
      exact ⟨z', hz'⟩
    · intro p y n h act'
      obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ h
      rw [e] at act' ⊢
      exact J.sinv.rpos p y0 n h0 act'
    · have cn : ∀ p k tb, σ.kheap p = some (.cnode k tb) ↔ τ.kheap p = some (.cnode k tb) := fun p k tb =>
        ⟨fun h => objF p _ h (by intro _ e; cases e) (by intro _ _ e; cases e),
          fun h => objB p _ h (by intro _ e; cases e) (by intro _ _ e; cases e)⟩
      have ct : ∀ n p, capTableAt n p τ ↔ capTableAt n p σ := fun n p => by
        unfold Fl4SpecA64.capTableAt
        exact exists_congr fun cs => and_congr (cn p n cs).symm Iff.rfl
      refine
        { node := ?_
          slot := fun irq hi o b c ho hc => ?_
          ref := fun p o b c ho hc => ?_ }
      · have h := J.sinv.irqN.node
        unfold Fl4SpecA64.IrqNodeFl4 Fl4SpecA64.validIrqNodeFl4 Fl4SpecA64.irqNodeDomFl4 at h ⊢
        simp only [HS.irqN, ct]
        exact h
      · rw [HS.irqN] at ho
        obtain ⟨o0, h0, c0⟩ := capB _ _ _ _ ho hc
        exact J.sinv.irqN.slot irq hi o0 b c h0 c0
      · rw [HS.irqN]
        obtain ⟨o0, h0, c0⟩ := capB _ _ _ _ ho hc
        exact J.sinv.irqN.ref p o0 b c h0 c0
    · intro p z' h hs hr
      rw [fco]
      rcases tcbB p z' h with ⟨e, ez⟩ | ⟨-, h0⟩
      · rw [ez] at hs
        exact J.sinv.zc p x (by rw [e]; exact hx) (by rw [← x2sc, ← fsc]; exact hs) (by rw [← frel]; exact hr)
      · exact J.sinv.zc p z' h0 (by rw [← fsc]; exact hs) (by rw [← frel]; exact hr)
    · intro u hm
      rw [frel] at hm
      obtain ⟨z, hz, hr⟩ := J.sinv.rlsRun u hm
      obtain ⟨z', hz', k⟩ := tcbF _ _ hz
      refine ⟨z', hz', ?_⟩
      rcases k with ⟨-, ez, ez'⟩ | ⟨-, ez'⟩
      · rw [ez']; exact x2run (ez ▸ hr)
      · rw [ez']; exact hr
    · intro hc y n h ha
      rw [fsc] at h
      rw [fco] at hc
      obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ h
      have := J.sinv.curScReady hc y0 n h0 (by rw [e] at ha; exact ha)
      unfold refillHd at this ⊢
      rw [e, fct]; exact this
    · intro p z' h hf
      rcases tcbB p z' h with ⟨e, ez⟩ | ⟨-, h0⟩
      · exfalso
        rw [ez] at hf
        have hf' := J.sinv.faultSt p x (by rw [e]; exact hx) (by rw [← x2fault]; exact hf)
        rcases legal with h' | h' | h' | h' <;> rw [h'] at hf' <;>
          rcases hf' with ⟨_, _, h''⟩ | ⟨_, h''⟩ | h'' <;> cases h''
      · exact J.sinv.faultSt p z' h0 hf
  have rv : RunVcpuInv st Z.T s' := fun u hu hne => by
    have kv : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA at *
      exact kT u hu 3672#u64 (by simp) (by simp) (by simp) (Or.inr (by simp))
    rw [kv] at hne
    have old := J.runVcpu u hu hne
    by_cases e : u = t
    · subst e
      have vm : x.tcbState = .ext .runningVM := by
        have c := R.st
        rw [old] at c
        have c8 : tsCode x.tcbState = 8 := c.symm.trans (by unfold sched.TS_RUNNING_VM; rfl)
        revert c8
        rcases legal with h | h | h | h <;> rw [h] <;> intro c8 <;> first | rfl | exact absurd c8 (by decide)
      refine UScalar.eq_of_val_eq (stK.trans ?_)
      rw [x2state, vm]
      unfold sched.TS_RUNNING_VM
      rfl
    · rw [← old]
      rw [stA_eq]
      exact kT u hu 3328#u64 (by simp) (by simp) (by simp) (Or.inl e)
  have bq : BlkQueuedA Z.T E N (L.mem s') τ := by
    refine ⟨fun u hu z hz e hb => ?_, fun u hu z hz p hb => ?_⟩
    · rcases tcbB _ _ hz with ⟨-, ez⟩ | ⟨-, h⟩
      · rw [ez, x2NB.1] at hb; cases hb
      obtain ⟨k1, y, k2, k3⟩ := J.blkQ.ep u hu z h e hb
      exact ⟨by rw [blkK u hu]; exact k1, y, objF _ _ k2 (by intro _ c; cases c) (by intro _ _ c; cases c), k3⟩
    · rcases tcbB _ _ hz with ⟨-, ez⟩ | ⟨-, h⟩
      · rw [ez] at hb; exact absurd hb (x2NB.2.1 p)
      obtain ⟨k1, y, l, k2, k3, k4⟩ := J.blkQ.ntfn u hu z h p hb
      exact ⟨by rw [blkK u hu]; exact k1, y, l, objF _ _ k2 (by intro _ c; cases c) (by intro _ _ c; cases c), k3, k4⟩
  have schedV : SchedValidA τ := SchedValidB.toA fa.1.1 fa.1.2
  have Qk : QKeepA σ τ :=
    ⟨fun p z' h => by
        rcases tcbB p z' h with ⟨e, ez⟩ | ⟨-, h0⟩
        · exact ⟨x, by rw [e]; exact hx, by rw [ez, x2prio]⟩
        · exact ⟨z', h0, rfl⟩,
      fun p x' h => ⟨x', objB p _ h (by intro _ c; cases c) (by intro _ _ c; cases c), List.Sublist.refl _⟩,
      fun p x' h => ⟨x', objB p _ h (by intro _ c; cases c) (by intro _ _ c; cases c), List.Sublist.refl _⟩,
      fun p y' n h => by
        obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ h
        subst e
        exact ⟨y0, n, h0, fun r => ⟨r, id⟩⟩,
      fun p y h => ⟨y, objB p _ h (by intro _ c; cases c) (by intro _ _ c; cases c), id⟩,
      ⟨congrArg (·.domainIndex) eτ, congrArg (·.domainStartIndex) eτ, congrArg (·.domainList) eτ⟩⟩
  have j := J.j57_stepNWA wN τ
  have J2 := JStage3A.of_schedWr (J5 := J5A st) (Rj := J7R2A st ar hPl.ipa) J (Q := Z.Q) (Rl := Z.R)
    (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s') (a' := a) (σ' := τ) w HS SSz Qk hum J.j.1.ar
    (fun _ _ => rfl) bufAl ⟨J.ent_stepNWA wN Wk.1.blk, Wk.1.sys⟩ sq poolOff H2.sched scCov ep ntfn reply bufCover
    idleNF H2.mcp H2.links sinv sidle rv bq Wk.1.sym schedV j.1 j.2
  -- the entry extras
  have scC : ∀ y n, τ.kheap τ.curSc = some (.schedContext y n) →
      ∃ y0, σ.kheap σ.curSc = some (.schedContext y0 n) ∧ y.scRefills = y0.scRefills ∧
        scActive y = scActive y0 := fun y n h => by
    rw [fsc] at h
    obtain ⟨y0, h0, c, yf, e⟩ := scB _ _ _ h
    exact ⟨y0, h0, by rw [e], by rw [e]⟩
  have curInv' : CurInvA τ := by
    obtain ⟨⟨z, hz, es, -⟩, ⟨y, n, hy⟩, ha, nr⟩ := curInv
    rw [hx] at hz
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hz)
    obtain ⟨y', hy', -⟩ := scF _ _ _ hy
    refine ⟨⟨x2, by rw [fcur]; exact SP.at1, by rw [x2sc, fsc]; exact es, x2NB.2.2.2.2.2⟩,
      ⟨y', n, by rw [fsc]; exact hy'⟩, fun ni y1 n1 h => ?_, by rw [fcur, frel]; exact nr⟩
    obtain ⟨y0, h0, -, e⟩ := scC _ _ h
    rw [e]; exact ha (by rw [← fsc]; exact ni) y0 n1 h0
  have offReady' : OffReadyA τ := fun y n h => by
    obtain ⟨y0, h0, e, -⟩ := scC _ _ h
    have := offReady y0 n h0
    unfold refillHd at this ⊢
    rw [e, fco, fct]; exact this
  have offOK' : OffOKA τ := fun pos y n h ha => by
    obtain ⟨y0, h0, e, ea'⟩ := scC _ _ h
    have := offOK (by rw [← fco]; exact pos) y0 n h0 (fun ni => by rw [← ea']; exact ha (by rw [fsc]; exact ni))
    unfold refillHd at this ⊢
    rw [e, fco, fct]; exact this
  have actIdle' : ActIdleA τ := by
    refine ⟨fun u h => (by rw [act] at h; cases h), ?_⟩
    obtain ⟨z, hz, es, hs, nr⟩ := actIdle.2
    obtain ⟨z', hz', e1', k⟩ := idleT z hz
    exact ⟨z', by rw [fidle]; exact hz', e1'.trans es, k hs, by rw [fidle, frel]; exact nr⟩
  have sact : SActA τ := by
    refine ⟨fun u h => (by rw [act] at h; cases h), x2, by rw [fcur]; exact SP.at1, ?_⟩
    rcases x2st with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨rfl, τ, e1, ⟨J2, curInv', offOK', offReady', actIdle', fun h => ?_, ?_, sact⟩, fun hni y hy hs => ?_,
    fun y hy => ?_⟩
  · rw [fsc] at h ⊢; exact notIdle h
  · unfold ValidMachineTimeA at validTime ⊢
    rw [fct, fms]; exact validTime
  · rw [hx] at hy
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hy)
    obtain ⟨c, hc, ec⟩ := J.sinv.onlyIdle q x hx hs
    have cc : c = m.curCore :=
      (Nat.lt_one_iff.1 (lt_of_lt_of_eq hc h1)).trans (Nat.lt_one_iff.1 (lt_of_lt_of_eq hcore h1)).symm
    apply hni
    rw [fcur, fidle]
    change q = _
    rw [ec, cc]; exact J.sinv.view.symm
  · exact hNative τ mem y hy

set_option maxHeartbeats 1000000 in
/-- **`syscall.finish` at the record** with `hSched`, `hAct` and `hExit` discharged (module docstring). -/
theorem JStage3A.finishEA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {s : S} {a : A} {σ : State Unit} {m : McState}
    {tm : A → Nat → DeadlineViewA} {view : State Unit → Fl4TimerView}
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar) (arch : ArchSwFA st ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hSw : SwA σ) (B : BodyExitA σ)
    (hSig : ∀ (Q : U64 → U64 → List U64) (Rl : U64 → List U64) (s : S) (a : A) (σ : State Unit) (t badge : U64),
      JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ fl4A64Platform.numNodes
        (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m →
      SwA σ → t ∈ Z.T → L.mem s (boundA t) ≠ 0#u64 →
      notification.send_signal st ar s a (L.mem s (boundA t)) badge ⦃ r =>
        ∃ σ' b Q' Rl', sendSignal (Z := Unit) (specPtr (L.mem s (boundA t))) b σ = ({((), σ')}, False) ∧
          JStage3A st AR { Z with Q := Q', R := Rl' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ
            fl4A64Platform.numNodes (J5A st) (J7A st (J7R2A st ar hPl.ipa)) r.1 r.2 σ' m ⦄)
    (G : SchedGapA (st := st) Z m κ s a σ ar tm view) (arK : ArRootKeepA ar AR)
    (idleHead : ∀ τ, ((), τ) ∈ (fl4Schedule kLimitA view σ).1 →
      ∀ y k, τ.kheap idleScPtr = some (.schedContext y k) → refillReady τ.curTime (refillHd y) = true)
    (toUs : ∀ a', Fl4TicksToUsAgreeA ar a')
    (hNative : ∀ τ1 τ2, ((), τ1) ∈ (fl4Schedule kLimitA view σ).1 →
      ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ2.kheap τ2.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM) :
    syscall.finish st ar s a ⦃ r =>
      StepPostA (KExitA st ar AR hPl.ipa m) (fl4Finish kLimitA view) σ r ⦄ := by
  refine JStage3A.finishFA hA hPl arch hCs h1 J hSw B hSig G arK idleHead toUs hNative ?_
  intro f out σ1 τ1 τ2 Q Rl ef eout J1 hf tail hact facts atExit
  obtain ⟨s1, a1, Q', Rl', Tcur, Ccur, hw, sch, J2⟩ := atExit
  have step := fl4Schedule_of_tail kLimitA view hf tail
  have hn : ∀ τ, ((), τ) ∈ (fl4ActivateThread (Z := Unit) τ1).1 →
      ∀ y, τ.kheap τ.curThread = some (.tcb y) → y.tcbState ≠ .ext .runningVM :=
    fun τ h => hNative τ1 τ step h
  obtain ⟨r, er, ea, τ, e1, J3, hidle, hvm⟩ :=
    spec_ex_fd (JStage3A.activateA (ar := ar) hA hPl h1 J2 facts (toUs a1) hn)
  have eτ : τ2 = τ := by
    rw [e1] at hact
    exact (Prod.mk.inj (Set.mem_singleton_iff.1 hact)).2
  subst eτ
  have H3 := J3.toJStage3A.yieldQueueA
  have ht := H3.sched.curT
  obtain ⟨y, hy⟩ := J3.toJStage3A.sinv.curTcb
  have hy' : τ2.kheap (specPtr (L.curW r.1)) = some (.tcb y) := by rw [← H3.sched.sch.curThread]; exact hy
  have run := (vcpu_check_off_vmA (ar := ar) (s := r.1) H3 r.2 ht hy' (hvm y hy)).1
  have eo : out = r := by
    have : syscall.finish st ar s a = ok r := by
      unfold syscall.finish
      rw [sch, bind_ok]
      simp only [uncurry_apply_pair]
      rw [er, bind_ok]
      obtain ⟨s2, a2⟩ := r
      simp only [uncurry_apply_pair]
      rw [eq_of_spec_fd (sched.cur_thread.spec s2), bind_ok]
      exact run
    exact ok_inj_ff (eout.symm.trans this)
  rw [eo]
  exact ⟨_, H, OS, U, Ac, Pp, Tb, Lv, ia, ie, N, E, Rp, Bf, stack, κ, J3, hidle⟩

end

end

end Fl4ProofsA64.P3.Sched
