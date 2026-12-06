/-
P3 (aarch64, A64-P3 Stage 3, T3 steps 2–5): **the arms' final-state facts, once**, for the heap-keeping decode arms
(`DecArmS1aEnt`) at a syscall entry (`JSyscallA`).

* **`JSyscallA.decPreA`** (step 3): `DecPre` at the decode site, the G4 facts (`act` / `running` / `curSc` / `cur`)
  read off the record.
* **`JSyscallA.decodeFinA`** (step 2): from `decode_invocation st ar s … = ok (r, s3, a3)`, the arms' `fin` bundle at
  `s3` and any spec state: `SysL`, `SymL`, `BXI` at some `Ac'`, `UserOK U` and `J7A st (J7R2A st ar hPl.ipa)` (and
  `ksb s3 = ksb s`). The arm supplies the decode-site facts (the invoked slot and its `SlotCov`, the extra slots,
  `hIq`, `hScC`). New scheduler pages at `s3` are covered by R2 at `s3` (`schedPage_ptA`).
* Step 5: `J7R2A`'s Stage-2 width is instantiated at `hPl.ipa` ([P] `ArchPlat`; the arm tie is `hPl.ipa_eq a`).
  `S2IpaE` stays its own [P] (Architect ruling, T3 Gate-1 (v)).
* **`Sched.exit_noSwitch`** (step 4): after `schedule` and `activate_thread` (`exit_spec`) no thread switch is pending,
  which is `JStage3TA.noSwitch` at the next syscall entry; **`Sched.JSyscallA.ofSchedExit`** builds `JSyscallA` with
  `act` taken from that exit.

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`; `exit_spec`'s (`FIA`, `hAwk`, `hSw`, `hidle`).
-/
import Fl4ProofsA64.P3.Stage3SchedExitFieldsA
import Fl4ProofsA64.P3.Stage3J7StepA
import Fl4ProofsA64.P3.Stage3DecExtraA
import Fl4ProofsA64.P3.Stage3DelInA
import Fl4ProofsA64.P3.Stage3SysPlaceA
import Fl4ProofsA64.P3.Stage3OffAsEA
import Fl4ProofsA64.P1.S1aStepPool
import Fl4ProofsA64.P1.S1aSubFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A `Result` triple at an `ok` run. -/
theorem post_of_okA {α : Type} {m : Result α} {x : α} {P : α → Prop} (h : m ⦃ r => P r ⦄) (e : m = ok x) : P x := by
  rw [e] at h
  exact (WP.spec_ok _).1 h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **Scheduler pages after an S1a step lie in `Pt`**: the record's table sets do (`hZ`, the entry's `J7A` link), and
R2 at the post state places every table cap of `OS`. -/
theorem schedPage_ptA {Z : XSetsA} {H : Heap} {OS Pt Pp' Tb' Hr Te Kt : Set U64} {Lv' Re bits : U64 → Nat} {n : U64}
    {s s' : S} (R : S1aR2 st H OS Pt Pp' Tb' Hr Te Kt Lv' Re bits n s')
    (link : ∀ p, SchedPageA st Z OS s p → p ∈ Pt) : ∀ p, SchedPageA st Z OS s' p → p ∈ Pt := by
  intro p hp
  rcases hp with h | h | h | h | h | h | h | ⟨u, hu, h⟩
  · exact link p (Or.inl h)
  · exact link p (Or.inr (Or.inl h))
  · exact link p (Or.inr (Or.inr (Or.inl h)))
  · exact link p (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact link p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact link p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact link p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · rcases h with ⟨m, a, v, h⟩ | ⟨m, a, h⟩ | ⟨a, v, h⟩ | ⟨q, a, v, h, e⟩ | ⟨y, a, h, e⟩
    · exact R.pageTables u hu p m a v h
    · exact (R.nativeRoots u hu p m a h).2
    · exact (R.eptRoots u hu p _ _ _ _ h).2 ⟨p, rfl, Or.inl rfl⟩
    · exact (R.eptRoots u hu q _ _ _ _ h).2 ⟨q, rfl, Or.inr ⟨rfl, e⟩⟩
    · exact R.highFootprint ⟨y, by rw [R.highRoots]; exact ⟨u, hu, false, a, h⟩, Or.inr ⟨rfl, e⟩⟩

/-- **`DecPre` at a syscall entry** (module docstring). -/
theorem JSyscallA.decPreA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {x : U64} (hx : x ∈ OS) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ y ∈ extra.val, y ≠ 0#u64 → y ∈ OS) :
    DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (capA st s x) extra :=
  J.toJStage3EntryA.decPreA J.actW J.running J.curSc J.cur hx hext

/-- **The `fin` bundle from the entry facts at the post state** (the tail of `decodeFinA`, shared with the
`DeriveSubframe` arm's `decodeFinSubA`). -/
theorem JSyscallA.finTailA {ar : machine.Arch A} (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    {Pt Ub Pp7 Tb7 Hr Te Kt : Set U64} {Lv7 Re bits KLv : U64 → Nat}
    (W : J7UnpA st ar hPl.ipa Z H OS s Pt Ub Pp7 Tb7 Hr Te Kt Lv7 Re bits KLv) {s3 : S}
    (hk : L.ksb s3 = L.ksb s)
    (e1 : S1aStepEnt st H Z.Cs OS U ia ie s3)
    (Fx : S1aStepFix st H Z.Cs OS Z.V Ub Pt Kt KLv ia ie hPl.ipa s3) (e4' : PoolNamed st OS s3)
    (σ3 : Fl4SpecA64.State Unit) (m3 : Fl4SpecA64.McState) :
    L.ksb s3 = L.ksb s ∧ ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
      J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m3 := by
  obtain ⟨S1, -, ⟨Ac', bx⟩, -, us, -, -⟩ := e1
  have hsp : ∀ p, SchedPageA st Z OS s3 p → p ∈ Pt := by
    obtain ⟨_, -, -, -, ⟨_, _, _, _, _, _, _, R'⟩, -⟩ := Fx
    exact schedPage_ptA R' W.sp
  have sym : SymL st H Z.Cs s3 := by
    obtain ⟨_, i, _⟩ := Fx
    exact i.2.1
  exact ⟨hk, Ac', S1, sym, bx, us,
    J7A.of_stepFixedA Fx W.vr hk W.al W.vu e4' hsp
      (fun b hb o ho => by rw [hk]; exact W.ks b hb o ho) (J7R2K.of_stepFixedA (σ' := σ3) (m := m3) Fx W.ktK)⟩

/-- **The `fin` bundle of the heap-keeping decode arms** (module docstring). -/
theorem JSyscallA.decodeFinA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hfm : A64FrameMasks st s)
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hsl : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = cap)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    {lbl : U64} (hc : DecArmS1aEnt cap lbl)
    (hIq : ∀ irq, cap = .IrqHandler irq →
      (lbl = fl4_abi.label.IRQClearIRQHandler ∨ lbl = fl4_abi.label.IRQSetIRQHandler) → irq.val < 5376)
    (hScC : ∀ cpu, cap = .SchedControl cpu → cpu ∈ Z.Cs ∧
      ∀ x ∈ extra.val, x ≠ 0#u64 → ∀ p sz, capA st s x = .SchedContext p sz → sz.val = H.scBits p)
    {len : U64} {blk call don fp : Bool} {buf : U64} {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hd : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra = ok (r, s3, a3))
    (σ3 : Fl4SpecA64.State Unit) (m3 : Fl4SpecA64.McState) :
    L.ksb s3 = L.ksb s ∧ ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
      J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m3 := by
  subst hcap
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have hPI : PoolIdx st OS s := Fl4ProofsA64.P3.S1aPoolCaps.poolIdxA W.r2.poolCaps
  have D := J.decPreA hsl hext
  have P := J.toJStage3A.sysPlace hext hsl hcov
  have B := J.sys.sysl
  have Y := J.symL
  have hrd : obj.Slot.cap st slot s = ok (capA st s slot) := capA_eq s slot
  have mcp := J.toJStage3A.mcpBound
  have fh : ∀ t, capA st s slot = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) :=
    fun t e => J.fhOK t (J.tcbs ▸ (J.toJStage3A.slotCapTy hsl).1.2.2.2.2.2 t e)
  have e1 := post_of_okA (syscall.decode_invocation.s1aStepEntAll hA hM hPl W.ktK I hPI D P B Y hrd J.ko hfm W.pn
    W.col W.cc W.al a hc hIq hSC mcp J.cur.2 fh hScC W.r2 W.sep W.df W.hiK len blk call don fp buf) hd
  have e2 := post_of_okA (syscall.decode_invocation.s1aStepFix hA hM hPl I hPI D P B Y hrd J.ko W.pn W.col a hc hIq
    hSC mcp J.cur.2 fh hScC W.r2 W.sep W.df W.hiK len blk call don fp buf) hd
  have e3 := post_of_okA (syscall.decode_invocation.fixHeap hA hM hPl I hPI D P B Y hrd J.ko W.col a hc hIq hSC mcp
    J.cur.2 fh hScC W.r2 W.df W.hiK len blk call don fp buf) hd
  have e4 := post_of_okA (syscall.decode_invocation.poolNamedFix hA hM hPl I hPI D P B Y hrd J.ko W.col a hc hIq hSC
    mcp J.cur.2 fh hScC W.r2 W.df W.hiK W.pn len blk call don fp buf) hd
  have hk : L.ksb s3 = L.ksb s := e3.2.2
  exact JSyscallA.finTailA hPl J W hk e1.2 e2 e4 σ3 m3

/-- **The `fin` bundle after `DeriveSubframe`** (E0.5d): `decodeFinA` for the new arm, from `subFin`. -/
theorem JSyscallA.decodeFinSubA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hsl : slot ∈ OS) (hcap : capA st s slot = cap)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hcov : SlotCov st OS s slot)
    {lbl : U64} (hc : DecArmS1aSub cap lbl)
    {len : U64} {blk call don fp : Bool} {buf : U64} {r : core.result.Result Unit error.Exc} {s3 : S} {a3 : A}
    (hd : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra = ok (r, s3, a3))
    (σ3 : Fl4SpecA64.State Unit) (m3 : Fl4SpecA64.McState) :
    L.ksb s3 = L.ksb s ∧ ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧
      BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧
      J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ3 m3 := by
  subst hcap
  obtain ⟨Pt, Ub, Pp7, Tb7, Hr, Te, Kt, Lv7, Re, bits, KLv, W⟩ := J7A.unp J.j7
  have I := J.toJStage3A.delIn hA hPl W
  have D := J.decPreA hsl hext
  have P := J.toJStage3A.sysPlace hext hsl hcov
  have hrd : obj.Slot.cap st slot s = ok (capA st s slot) := capA_eq s slot
  obtain ⟨-, e1, e2, e4, hk⟩ := post_of_okA (syscall.decode_invocation.subFin I D P J.sys.sysl J.symL hrd W.col W.cc
    W.df a hc W.r2 W.sep W.hiK W.pn len blk call don fp buf) hd
  exact JSyscallA.finTailA hPl J W hk e1 e2 e4 σ3 m3

end

end

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

/-- **No switch is pending after the kernel exit** (`schedule`, then `activate_thread`; module docstring). -/
theorem exit_noSwitch (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 τ1 τ2 : State Unit} (hσ : FIA σ0)
    (hAwk : ∀ σ1, fl4TimerFires σ0 σ1 → FIA σ1)
    (hSw : ∀ σ1 σ2 σ3, fl4TimerFires σ0 σ1 → ((), σ2) ∈ (awaken (Z := Unit) σ1).1 →
      ((), σ3) ∈ (checkDomainTime (Z := Unit) σ2).1 → SwA σ3)
    (hidle : ∀ x, τ1.kheap τ1.idleThread = some (.tcb x) → x.tcbState = .idleThreadState)
    (h1 : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1) :
    ∀ u, τ2.schedulerAction ≠ .switchThread u := fun u e => by
  rw [(exit_spec limit timer hσ hAwk hSw hidle h1 h2).2] at e
  cases e

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`JSyscallA` at the state a kernel exit leaves**, `act` from the exit (module docstring). -/
theorem JSyscallA.ofSchedExit {A : Type} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {m : McState}
    (limit : Nat) (timer : State Unit → Fl4TimerView) {σ0 τ1 τ2 : State Unit} (hσ : FIA σ0)
    (hAwk : ∀ σ1, fl4TimerFires σ0 σ1 → FIA σ1)
    (hSw : ∀ σ1 σ2 σ3, fl4TimerFires σ0 σ1 → ((), σ2) ∈ (awaken (Z := Unit) σ1).1 →
      ((), σ3) ∈ (checkDomainTime (Z := Unit) σ2).1 → SwA σ3)
    (hidle : ∀ x, τ1.kheap τ1.idleThread = some (.tcb x) → x.tcbState = .idleThreadState)
    (h1 : ((), τ1) ∈ (fl4Schedule (Z := Unit) limit timer σ0).1)
    (h2 : ((), τ2) ∈ (fl4ActivateThread (Z := Unit) τ1).1)
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a τ2 m)
    (running : Runnable (L.mem s (stA (L.curW s))))
    (curSc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (cur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64) :
    JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a τ2 m :=
  JSyscallA.ofExit J (exit_spec limit timer hσ hAwk hSw hidle h1 h2).2 running curSc cur

end

end Fl4ProofsA64.P3.Sched
