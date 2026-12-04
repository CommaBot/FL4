/-
P3 (aarch64, A64-P3 Stage-3 T3 item G3, part 2): **the `JStage3A → SysPlace` adapter and the decode-site cap
typing** (G3 freeze table, D rows `SlotTy`, `slotw`, `WinOK`, `WuApart`, `CapOK`, `CanBlock`).

* Typed slots: `slotIdx_addrA` (FL4's `p + 32 i` is the spec-named slot address), `isSlot_tcbA`, `isSlot_cnA`;
  `JStage3A.capWfA` (a typed slot's cap is `CapWfA`, from `StateRelA` through `IsSlotA.absA` / `getAbsA`).
* **`SlotTy`** (`JStage3A.slotTy`), per `OS` slot: the cap's `DelCapOK` / `CapIn` (`CapKindA` for `CapTyped`;
  `CapWfA` for the IRQ bound and `IoPort`; `CapValidA` + J5's `IsSlotA → OS` + `OSOK.slot` for CNode caps' slots and
  thread caps; F7 `zwf` (`ZOKA`) for both zombie kinds; a slot that is no typed slot is null by J5), the `PREV` link
  (`prevOK_ofLkA`, `MdbLk` + `NullLk` of `SysL`) and the `NEXT` link (`nextOK_ofLkA`).
* **`SysPlace`** (`JStage3A.sysPlace`): from the record and the decode site's lookup results (`ext`, `src`, and `SlotCov` of the invoked slot for
  `slotw`: a TCB slot is no `CapSlotW` slot, so `slotw` is a decode-site fact, not a record one).
* **`CapOK`** of every `OS` cap at the record's state (`JStage3A.capOK`): `CapTyped` (`CapKindA`), thread caps
  (`CapValidA`), SC caps (`CapKindA`; non-null by `SysL.sc`; not bound to the idle thread by `TSc` + `SysL.ci`).
* **`CanBlock`** of the current thread and `DecPre` (`JStage3EntryA.canBlock`, `JStage3EntryA.decPre`) from the
  record and the syscall-entry facts of G4 (`JSyscallA`'s `act` as `L.actionW s = 0`, `running`, `curSc`, `cur`,
  taken as hypotheses until `JSyscallA` lands on this branch). `CanBlock.nq` is PTU's `precut_nq`.
  **`DecPre.extra` is taken as a hypothesis (G3 stop-first):** it asks `CapOK` at every state that differs from the
  decode's only in the current core's node words (all but `DEBUG_TCBS`), `IDLE_THREAD` included, so an extra SC cap
  whose SC is bound to a thread `t` fails it at the state that writes `t` into `IDLE_THREAD`; `JStage3A.capOK` gives
  the decode-state half.

Named premises: none new (the G4 facts and `DecPre.extra` are hypotheses of the assembly lemma, listed above). New
module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3DelInA
import Fl4ProofsA64.P3.Stage3RestartA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## Typed slots -/

/-- FL4's slot `p + 32 i` is the spec-named slot address. -/
theorem slotIdx_addrA (p i : U64) : slotIdx p i = slotAddrA (specPtr p) (BitVec.ofNat 64 i.val) := by
  rw [slotAddrA_sp]
  apply UScalar.eq_of_val_eq
  have h1 : (slotIdx p i).val = (p.val + i.val * 32 % 2 ^ 64) % 2 ^ 64 := by
    unfold slotIdx
    rw [wa_val]
    simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  rw [h1]
  show _ = (p.bv + BitVec.ofNat 64 i.val * 32#64).toNat
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have e1 : p.bv.toNat = p.val := rfl
  have e2 : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt i.bv.isLt
  rw [e1, e2]

/-- A TCB's slot `i < 7` is a typed slot. -/
theorem isSlot_tcbA {th : TypedHeapA} {t i : U64} (h : th t = some .tcb) (hi : i.val < 7) :
    IsSlotA th (slotIdx t i) :=
  ⟨t, Or.inr ⟨h, i.val, by unfold tcbSlotsA; omega, slotIdx_addrA t i⟩⟩

/-- A CNode's slot `i < 2^r` is a typed slot. -/
theorem isSlot_cnA {th : TypedHeapA} {p i : U64} {r : Nat} (h : th p = some (.cnode r)) (hi : i.val < 2 ^ r) :
    IsSlotA th (slotIdx p i) :=
  ⟨p, Or.inl ⟨r, h, i.val, hi, slotIdx_addrA p i⟩⟩

theorem slotIdx_zeroA (p : U64) : slotIdx p 0#u64 = p := by
  apply UScalar.eq_of_val_eq
  unfold slotIdx
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
  all_goals exact Nat.mod_eq_of_lt p.bv.isLt

/-! ## The MDB links -/

/-- **`LinkOK` of every `OS` slot's `PREV` word** (PTU's `precut_prev`). -/
theorem prevOK_ofLkA {G : List (List U64)} {t : S} {O : Set U64}
    (lk : MdbLk st O G t) (nl : NullLk st O t) {x : U64} (hx : x ∈ O) :
    LinkOK O (L.mem t (wa x 16#u64)) := by
  by_cases h : capA st t x = .Null
  · exact Or.inl (nl x hx h).1
  have hm : x ∈ G.flatten := (lk.members x).2 ⟨hx, h⟩
  obtain ⟨ch, hch, hxc⟩ := List.mem_flatten.1 hm
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hxc
  cases i with
  | zero =>
    exact Or.inl (lk.head ch hch x (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, e]))
  | succ j =>
    have hj : j < ch.length := by omega
    have c := lk.chain ch hch j ch[j] x (List.getElem?_eq_getElem hj) (by rw [List.getElem?_eq_getElem hi, e])
    refine Or.inr ?_
    rw [c.2]
    exact ((lk.members _).1 (List.mem_flatten.2 ⟨ch, hch, List.getElem_mem hj⟩)).1

/-- **`NextOK` of every `OS` slot's `NEXT` word.** -/
theorem nextOK_ofLkA {G : List (List U64)} {t : S} {O : Set U64}
    (lk : MdbLk st O G t) (nl : NullLk st O t) {x : U64} (hx : x ∈ O) :
    NextOK O (L.mem t (wa x 24#u64)) := by
  intro n hn
  have hN : NxA st t x = n := okinj ((sext48_eq _).symm.trans hn)
  subst hN
  by_cases h : capA st t x = .Null
  · exact Or.inl (nl x hx h).2
  have hm : x ∈ G.flatten := (lk.members x).2 ⟨hx, h⟩
  obtain ⟨ch, hch, hxc⟩ := List.mem_flatten.1 hm
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hxc
  by_cases hl : i + 1 < ch.length
  · have c := lk.chain ch hch i x ch[i + 1] (by rw [List.getElem?_eq_getElem hi, e]) (List.getElem?_eq_getElem hl)
    refine Or.inr ?_
    rw [c.1]
    exact ((lk.members _).1 (List.mem_flatten.2 ⟨ch, hch, List.getElem_mem hl⟩)).1
  · refine Or.inl (lk.last ch hch x ?_)
    rw [List.getLast?_eq_getElem?]
    have e2 : ch.length - 1 = i := by omega
    rw [e2, List.getElem?_eq_getElem hi, e]

end

/-! ## The rows from the record -/

section rows
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A typed slot's cap is well formed (`CapWfA`, from the CSpace relation). -/
theorem JStage3A.capWfA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : U64} (hy : IsSlotA Z.th y) : CapWfA (capA st s y) := by
  obtain ⟨sl, hs, e⟩ := hy.absA J.j.1.place
  obtain ⟨c, -, hr⟩ := J.j.1.st.getAbsA hs
  rw [e, capAtA_eq] at hr
  exact hr.1

/-- A typed slot's cap is valid (`CapValidA`: CNode / thread caps name typed objects). -/
theorem JStage3A.capValidA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {y : U64} (hy : IsSlotA Z.th y) : CapValidA Z.th (capA st s y) := by
  have h := J.j.1.cv y hy
  rwa [capAtA_eq] at h

/-- A typed object's slot is an `OS` slot with `SlotW` placement. -/
theorem JStage3A.slotW_of (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {y : U64} (hy : IsSlotA Z.th y) : y ∈ OS ∧ W7.SlotW H.tcbs H.omega H.frame y :=
  ⟨J.j5.2.1 y hy, J.sys.ent.os.slot y (J.j5.2.1 y hy)⟩

/-- A TCB of the record is a typed TCB. -/
theorem JStage3A.thTcb (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ H.tcbs) : Z.th t = some .tcb := by
  rw [J.tcbs] at ht
  exact (J.j.1.thT t).2 ht

set_option maxHeartbeats 1000000 in
/-- **A slot cap's typing** (`CapTy`, module docstring). -/
theorem JStage3A.slotCapTy (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {x : U64} (hx : x ∈ OS) : CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS (capA st s x) := by
  by_cases hy : IsSlotA Z.th x
  swap
  · rw [J.j5.2.2 x hx hy]
    exact ⟨Fl4ProofsA64.P1.W7.R.A5.I.DelCapOK.null,
      CapIn.ctrl (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)⟩
  have wf := J.capWfA hy
  have cv := J.capValidA hy
  have kd := J.capTy x hx
  have zw := J.zwf x hy
  obtain ⟨c, hc⟩ : ∃ c, capA st s x = c := ⟨_, rfl⟩
  rw [hc] at wf cv kd zw ⊢
  have slotsCn : ∀ p r g b, c = .CNode p r g b → ∀ i : U64, i.val < 2 ^ (r.val % 64) →
      slotIdx p i ∈ OS ∧ W7.SlotW H.tcbs H.omega H.frame (slotIdx p i) := by
    intro p r g b e i hi
    subst e
    have h64 : r.val < 64 := wf.1
    rw [Nat.mod_eq_of_lt h64] at hi
    exact J.slotW_of (isSlot_cnA cv.1 hi)
  have slotsZ : ∀ p t k, c = .Zombie p t k → ∀ i : U64, i.val < k.val →
      slotIdx p i ∈ OS ∧ W7.SlotW H.tcbs H.omega H.frame (slotIdx p i) := by
    intro p t k e i hi
    rcases zw p t k e with ⟨-, ht, hk⟩ | ⟨-, hcn, hk⟩
    · exact J.slotW_of (isSlot_tcbA ht (by unfold tcbSlotsA at hk; omega))
    · exact J.slotW_of (isSlot_cnA hcn (by omega))
  have baseZ : ∀ p t k, c = .Zombie p t k → W7.SlotW H.tcbs H.omega H.frame p := by
    intro p t k e
    rcases zw p t k e with ⟨-, ht, -⟩ | ⟨-, hcn, -⟩
    · have := (J.slotW_of (isSlot_tcbA (i := 0#u64) ht (by simp))).2
      rwa [slotIdx_zeroA] at this
    · have := (J.slotW_of (isSlot_cnA (i := 0#u64) hcn (by simp))).2
      rwa [slotIdx_zeroA] at this
  refine ⟨⟨⟨kd.1, fun p b x y e => ⟨kd.2.1 p b x y e, kd.2.1 p b x y e⟩, fun p g e => kd.2.2.1 p g e⟩,
    fun i e => ?_, fun f l o e => ?_, fun p r g b e => ⟨?_, fun i hi => (slotsCn p r g b e i hi).2⟩,
    fun p t k e => ⟨baseZ p t k e, fun i hi => (slotsZ p t k e i hi).2⟩, fun p e => ?_⟩,
    fun p r g b e i hi => (slotsCn p r g b e i hi).1, fun p t k e i hi => (slotsZ p t k e i hi).1⟩
  · subst e
    have : i.val < Fl4SpecA64.fl4IrqCount := wf
    unfold Fl4SpecA64.fl4IrqCount at this
    exact this
  · subst e
    exact wf.elim
  · subst e
    have := (J.slotW_of (isSlot_cnA (i := 0#u64) cv.1 (by simp))).2
    rwa [slotIdx_zeroA] at this
  · subst e
    have h := (J.j.1.thT p).1 cv
    rw [← J.tcbs] at h
    exact h

/-- **`SlotTy`** (module docstring). -/
theorem JStage3A.slotTy (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m) :
    SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s := by
  intro x hx
  obtain ⟨G, par, lk, -, -, nl, -⟩ := J.sys.sysl.sys.stz.1.1
  refine ⟨fun c hc => ?_, prevOK_ofLkA lk nl hx, nextOK_ofLkA lk nl hx⟩
  have e : capA st s x = c := okinj ((capA_dec s x).symm.trans hc)
  rw [← e]
  exact J.slotCapTy hx

/-- Core 0 is a core of the record. -/
theorem JStage3A.core0 (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    0#u64 ∈ Z.Cs := by
  obtain ⟨k, hk, -, hc⟩ := J.j.1.csN
  exact (hc 0#u64).2 (by simpa using hk)

/-- **`SysPlace`** at the decode site: the record and the lookup results (module docstring). -/
theorem JStage3A.sysPlace (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hsrc : slot ∈ OS) (hcov : SlotCov st OS s slot) :
    SysPlace st H Z.Cs H.frame H.replies H.ntfns OS s extra slot :=
  ⟨J.sys.ent.heap, J.sys.ent.os, J.winOK, J.slotTy, J.core0, hext, hsrc,
    SlotCov.slotW J.sys.ent.heap J.sys.ent.os J.sys.sysl hsrc hcov, J.wuApart⟩

/-- A TCB of the heap is not at address `0`. -/
theorem JStage3A.tcb_ne0 (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ H.tcbs) : t ≠ 0#u64 :=
  ne0_of_heap J.sys.sysl.ly.h0 ht

/-- **`CapOK` of every `OS` cap at the record's state** (module docstring). -/
theorem JStage3A.capOK (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {x : U64} (hx : x ∈ OS) : CapOK st H.tcbs H.replies H.scs H.ntfns H s (capA st s x) := by
  have T := J.slotCapTy hx
  have kd := J.capTy x hx
  refine ⟨T.1.1, T.1.2.2.2.2.2, fun p b e => ?_⟩
  have hsc : p ∈ H.scs := ⟨b.val, kd.2.2.2.1 p b e⟩
  have h0 : p ≠ 0#u64 := ne0_of_heap J.sys.sysl.ly.h0 (kd.2.2.2.1 p b e)
  refine ⟨hsc, h0, fun hi => ?_⟩
  have hB := J.sys.ent.bxi
  have hI : L.idleW s ∈ H.tcbs := hB.1.choose_spec.choose_spec.idleT
  have hT := hB.2.2.1.2.2.tsc p hsc h0 (by rw [hi]; exact J.tcb_ne0 hI)
  rw [hi] at hT
  have ci := J.sys.sysl.ci x hx
  rw [hT] at ci
  exact ci.2.1 b e

/-- The current thread is not the idle thread when it is runnable (the idle thread's state is `idleThreadState`). -/
theorem JStage3A.cur_ne_idle (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hr : Runnable (L.mem s (stA (L.curW s)))) : L.idleW s ≠ L.curW s := by
  intro e
  have hI : L.idleW s ∈ Z.T := by
    rw [← J.tcbs]; exact J.sys.ent.bxi.1.choose_spec.choose_spec.idleT
  obtain ⟨x, hk, hst, -⟩ := J.j.1.sch.tcb _ hI
  obtain ⟨y, hy, hys⟩ := J.sinv.idleTcb
  rw [J.j.1.sch.idle, hk] at hy
  have hxy : x = y := by
    have h1 := Option.some.inj hy
    injection h1
  subst hxy
  rw [e, hys] at hst
  have c1 : (sched.TS_RUNNING : U64).val = 1 := by unfold sched.TS_RUNNING; rfl
  have c2 : (sched.TS_RESTART : U64).val = 2 := by unfold sched.TS_RESTART; rfl
  have c8 : (sched.TS_RUNNING_VM : U64).val = 8 := by unfold sched.TS_RUNNING_VM; rfl
  rcases hr with h | h | h <;> rw [h] at hst <;> simp only [c1, c2, c8, tsCodeA] at hst <;> exact absurd hst (by decide)

/-- The bound SC of the current thread is active when the action is `resume` (`BoundInv.sact`). -/
theorem JStage3A.curSc_act (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hact : L.actionW s = 0#u64) (h0 : L.mem s (scA (L.curW s)) ≠ 0#u64) : L.mem s (scA (L.curW s)) ∈ Ac := by
  have hB := J.sys.ent.bxi
  exact hB.2.1.sact _ J.sq.curT (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hact, rfl⟩))))) h0

/-- PTU's `precut_nq`: the current thread is not queued. -/
theorem JStage3A.cur_nq (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    (L.mem s (inqA (L.curW s)) &&& sched.Q_QUEUED) = 0#u64 := by
  by_contra hq
  have hc : L.curW s ∈ H.tcbs := J.sq.curT
  have mem := (J.sq.queued (L.curW s) hc).1 hq
  rw [J.sr.curOn] at mem
  have hp : (L.mem s (prioA (L.curW s))).val < 256 := J.sq.prio _ hc
  have hr := J.sr.rest.rq _ hp
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  refine J.sinv.ctQ 0 (BitVec.ofNat 8 (L.mem s (prioA (L.curW s))).val) ?_
  rw [hr, ct]
  exact List.mem_map_of_mem mem

/-- **`CanBlock` of the current thread** from the record and the syscall-entry facts (module docstring). -/
theorem JStage3A.canBlock (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hact : L.actionW s = 0#u64) (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64) :
    CanBlock st H.tcbs Ac s (L.curW s) where
  mem := J.sq.curT
  nb := fun hb => by
    rcases hrun with h | h | h <;> rcases hb with h' | h' | h' <;> rw [h] at h' <;>
      exact absurd (congrArg UScalar.val h') (by
        first
        | (simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_SEND,
            sched.TS_BLOCKED_ON_RECV, sched.TS_BLOCKED_ON_NTFN]; done)
        | decide)
  nrp := fun h' => by
    rcases hrun with h | h | h <;> rw [h] at h' <;>
      exact absurd (congrArg UScalar.val h') (by
        first
        | (simp [sched.TS_RUNNING, sched.TS_RESTART, sched.TS_RUNNING_VM, sched.TS_BLOCKED_ON_REPLY]; done)
        | decide)
  nq := J.cur_nq
  nr := hcur
  na := by rw [hact]; exact fun e => J.tcb_ne0 J.sq.curT e.symm
  ni := J.cur_ne_idle hrun
  ac := J.curSc_act hact

/-- **`DecPre` at the decode site** (module docstring): the record, the syscall-entry facts and the invoked cap's
`OS` slot; `extra` is the open hypothesis `hext`. -/
theorem JStage3EntryA.decPre
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hact : L.actionW s = 0#u64) (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcsc : L.mem s (scA (L.curW s)) ≠ 0#u64 → L.cscW s = L.mem s (scA (L.curW s)))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64)
    {x : U64} (hx : x ∈ OS) {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ s', WritesIn st s s' (NodeW st s) → ∀ sl ∈ extra.val, sl ≠ 0#u64 →
      obj.Slot.cap st sl s' ⦃ c => CapOK st H.tcbs H.replies H.scs H.ntfns H s' c ⦄) :
    DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (capA st s x) extra where
  bxi := J.sys.ent.bxi
  csc := by rw [hcsc hcur.2]; exact J.toJStage3A.curSc_act hact hcur.2
  cap := J.toJStage3A.capOK hx
  extra := hext
  run := hrun
  act := hact
  hcsc := hcsc
  cb := J.toJStage3A.canBlock hact hrun hcur.1
  user := J.sys.ent.user
  rv := by have h := J.runVcpu; rwa [← J.tcbs] at h
  nvm := J.curNotVmA

end rows

end

end Fl4ProofsA64.P3
