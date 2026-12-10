/-
P4 (DESIGN.md §9), confidentiality **freeze-gate witnesses for the TCB invoke arms** (`ConfInvTcbTop`: `setTLSBase`, `writeRegisters`, `copyRegisters`; `ConfInvTcbBind`:
`schedContextBindTcb`, `schedContextUnbindTcb`) at `DetExt`, one-label policy `wAag gF ExL.lo`.

The states are the `Unit` witness families embedded by `emb`: `wsT o` (the subject's thread `1` current, `NoSwitch`; the runs differ in the hidden notification `0`), and for the scheduling-context
arms `wsT o` with the context `7` added (`scB`: not sporadic, one ready and sufficient refill, bound to nobody, for bind; `scW 1` bound to the thread `1` which holds it, for unbind).
For each arm the **whole precondition** (`Pre`) holds in both runs at once, with no free hook: [S] `NoSwitch`, the target TCBs present, and for the context arms non-sporadic + `RefillOk` + [P]
facts (all concrete here). The arm has an actual outcome in each run (membership in `performInvocation …` / the monad), the outcomes have equal results, are `ReadsEquiv` / `AffectsEquiv`
(`perf_tcb_*`, `*_rr`) and **differ** (the hidden notification `0` survives). No premises.
-/
import Fl4ProofsA64.P4.ConfInvTcbTop
import Fl4ProofsA64.P4.ConfInvTcbBind
import Fl4ProofsA64.P4.ConfWitTcb
import Fl4ProofsA64.P4.ConfWitDon
import Fl4ProofsA64.P4.ConfWitReplySc

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical

noncomputable section

theorem k0_of_update {σ τ : State DetExt} {p : ObjRef} {o : KernelObject} (h : τ.kheap = Function.update σ.kheap p (some o)) (hp : p ≠ 0) :
    τ.kheap 0 = σ.kheap 0 := by
  rw [h, Function.update_of_ne hp.symm]

theorem wsT_k5 (o : Notification) : (wsT o).kheap 5 = some (.tcb (tcbF .inactive none)) := by
  show (jK (fBase o)) 5 = _
  simp [jK, fBase]

theorem emb_wsT_k0 (o : Notification) : (emb (wsT o)).kheap 0 = some (.notification o) := by
  simp only [wsT, schedUpd, curUpd, jS_kheap, jK, fBase, emb]; simp

theorem wsT_pairD :
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) := by
  obtain ⟨hR, hA, -⟩ := jS_pair (fBase nIdle) (o := nIdle) (o' := nAct) pair_ne
  exact ⟨ReadsEquiv.emb ((hR.curUpd_same 1).schedUpd_same .resumeCurThread),
    AffectsEquiv.emb ((hA.curUpd_same 1).schedUpd_any .resumeCurThread .resumeCurThread)⟩

theorem wsT_neD : emb (wsT nIdle) ≠ emb (wsT nAct) := fun h => by
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [emb_wsT_k0] at this
  exact pair_ne (by simpa using this)

theorem wsT_refD (o : Notification) (ho : o = nIdle ∨ o = nAct) : PasRefined (wAag gF ExL.lo) (emb (wsT o)) :=
  pasRefined_emb.2 (wit_refined (wS_witSt o ho))

theorem wsT_nsD (o : Notification) : NoSwitch (emb (wsT o)) := wsT_ns o

/-- `p` is observed in the one label. -/
theorem lo_read {p : ObjRef} (hp : p ≠ 0) : (wAag gF ExL.lo).canRead p := canRead_of_owned (lo_owned hp)

/-! ### `setTLSBase` -/

theorem tls_witness (v : Word) :
    PasRefined (wAag gF ExL.lo) (emb (wsT nIdle)) ∧ PasRefined (wAag gF ExL.lo) (emb (wsT nAct)) ∧
    ReadsEquiv (wAag gF ExL.lo) (emb (wsT nIdle)) (emb (wsT nAct)) ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo (emb (wsT nIdle)) (emb (wsT nAct)) ∧
    emb (wsT nIdle) ≠ emb (wsT nAct) ∧
    (((∃ x, (emb (wsT nIdle)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT nIdle))) ∧
      ((∃ x, (emb (wsT nAct)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT nAct)))) ∧
    ∃ x y, x ∈ (performInvocation false false false (.invokeTCB (.setTLSBase 1 v)) (emb (wsT nIdle))).1 ∧
      y ∈ (performInvocation false false false (.invokeTCB (.setTLSBase 1 v)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨D1, D2⟩ := wsT_pairD
  have k : ∀ o, (emb (wsT o)).kheap 1 = some (.tcb (tcbF .running none)) := wsT_k1
  have o1 : ∀ o, ExceptT.run (invokeTcb (Z := DetExt) (.setTLSBase 1 v)) (emb (wsT o)) =
      ({(Except.ok [], tlsStep (emb (wsT o)) 1 (tcbF .running none) v)}, False) := fun o => setTLSBase_out (k o) (wsT_nsD o)
  have mem : ∀ o, (Except.ok [], tlsStep (emb (wsT o)) 1 (tcbF .running none) v) ∈
      (performInvocation false false false (.invokeTCB (.setTLSBase 1 v)) (emb (wsT o))).1 := fun o => by
    show _ ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.setTLSBase 1 v)) (emb (wsT o))).1
    rw [o1 o]; exact Set.mem_singleton _
  have A := perf_tcb_tls (wAag gF ExL.lo) ExL.lo false false false (t := 1) v (lo_owned (by decide))
  have pre : ∀ o, ((∃ x, (emb (wsT o)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT o))) := fun o => ⟨⟨_, k o⟩, wsT_nsD o⟩
  obtain ⟨-, I, Af⟩ := A _ _ D1 D2 (pre nIdle) (pre nAct) _ (mem nIdle) _ (mem nAct)
  have k0 : ∀ o, (tlsStep (emb (wsT o)) 1 (tcbF .running none) v).kheap 0 = some (.notification o) := fun o => by
    have : (tlsStep (emb (wsT o)) 1 (tcbF .running none) v).kheap = Function.update (emb (wsT o)).kheap 1 (some (.tcb (tlsTcb (tcbF .running none) v))) := by
      unfold tlsStep; split_ifs <;> rfl
    rw [k0_of_update this (by decide), emb_wsT_k0]
  refine ⟨wsT_refD _ (Or.inl rfl), wsT_refD _ (Or.inr rfl), D1, D2, wsT_neD, ⟨pre nIdle, pre nAct⟩, _, _, mem nIdle, mem nAct, rfl, I, Af, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [k0] at this
  exact pair_ne (by simpa using this)

/-! ### `writeRegisters` (no resume) -/

theorem write_witness (vs : List Word) (ar : ArchCopyRegisterSets) :
    (((∃ x, (emb (wsT nIdle)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT nIdle))) ∧
      ((∃ x, (emb (wsT nAct)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT nAct)))) ∧
    ∃ x y, x ∈ (performInvocation false false false (.invokeTCB (.writeRegisters 1 false vs ar)) (emb (wsT nIdle))).1 ∧
      y ∈ (performInvocation false false false (.invokeTCB (.writeRegisters 1 false vs ar)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨D1, D2⟩ := wsT_pairD
  have k : ∀ o, (emb (wsT o)).kheap 1 = some (.tcb (tcbF .running none)) := wsT_k1
  have o1 : ∀ o, ExceptT.run (invokeTcb (Z := DetExt) (.writeRegisters 1 false vs ar)) (emb (wsT o)) =
      ({(Except.ok [], wrStep (emb (wsT o)) 1 (tcbF .running none) vs)}, False) := fun o => writeRegisters_out (k o) (wsT_nsD o)
  have mem : ∀ o, (Except.ok [], wrStep (emb (wsT o)) 1 (tcbF .running none) vs) ∈
      (performInvocation false false false (.invokeTCB (.writeRegisters 1 false vs ar)) (emb (wsT o))).1 := fun o => by
    show _ ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.writeRegisters 1 false vs ar)) (emb (wsT o))).1
    rw [o1 o]; exact Set.mem_singleton _
  have A := perf_tcb_write (wAag gF ExL.lo) ExL.lo false false false (t := 1) vs ar (lo_owned (by decide))
  have pre : ∀ o, ((∃ x, (emb (wsT o)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT o))) := fun o => ⟨⟨_, k o⟩, wsT_nsD o⟩
  obtain ⟨-, I, Af⟩ := A _ _ D1 D2 (pre nIdle) (pre nAct) _ (mem nIdle) _ (mem nAct)
  have k0 : ∀ o, (wrStep (emb (wsT o)) 1 (tcbF .running none) vs).kheap 0 = some (.notification o) := fun o => by
    have : (wrStep (emb (wsT o)) 1 (tcbF .running none) vs).kheap = Function.update (emb (wsT o)).kheap 1 (some (.tcb (wrTcb (tcbF .running none) vs))) := by
      unfold wrStep; split_ifs <;> rfl
    rw [k0_of_update this (by decide), emb_wsT_k0]
  refine ⟨⟨pre nIdle, pre nAct⟩, _, _, mem nIdle, mem nAct, rfl, I, Af, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [k0] at this
  exact pair_ne (by simpa using this)

/-! ### `copyRegisters` (no suspend, no resume): source `5`, destination `1` -/

theorem copy_witness (tf ti : Bool) (ar : ArchCopyRegisterSets) :
    ((∃ x, (emb (wsT nIdle)).kheap 5 = some (.tcb x)) ∧ (∃ x, (emb (wsT nIdle)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT nIdle))) ∧
    ((∃ x, (emb (wsT nAct)).kheap 5 = some (.tcb x)) ∧ (∃ x, (emb (wsT nAct)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT nAct))) ∧
    ∃ x y, x ∈ (performInvocation false false false (.invokeTCB (.copyRegisters 1 5 false false tf ti ar)) (emb (wsT nIdle))).1 ∧
      y ∈ (performInvocation false false false (.invokeTCB (.copyRegisters 1 5 false false tf ti ar)) (emb (wsT nAct))).1 ∧
      x.1 = y.1 ∧ ReadsEquiv (wAag gF ExL.lo) x.2 y.2 ∧ AffectsEquiv (wAag gF ExL.lo) ExL.lo x.2 y.2 ∧ x.2 ≠ y.2 := by
  obtain ⟨D1, D2⟩ := wsT_pairD
  have k : ∀ o, (emb (wsT o)).kheap 1 = some (.tcb (tcbF .running none)) := wsT_k1
  have k5 : ∀ o, (emb (wsT o)).kheap 5 = some (.tcb (tcbF .inactive none)) := wsT_k5
  have o1 : ∀ o, ExceptT.run (invokeTcb (Z := DetExt) (.copyRegisters 1 5 false false tf ti ar)) (emb (wsT o)) =
      ({(Except.ok [], cpStep (emb (wsT o)) 1 (tcbF .inactive none) (tcbF .running none) tf ti)}, False) :=
    fun o => copyRegisters_out (by decide) (k5 o) (k o) (wsT_nsD o)
  have mem : ∀ o, (Except.ok [], cpStep (emb (wsT o)) 1 (tcbF .inactive none) (tcbF .running none) tf ti) ∈
      (performInvocation false false false (.invokeTCB (.copyRegisters 1 5 false false tf ti ar)) (emb (wsT o))).1 := fun o => by
    show _ ∈ (ExceptT.run (invokeTcb (Z := DetExt) (.copyRegisters 1 5 false false tf ti ar)) (emb (wsT o))).1
    rw [o1 o]; exact Set.mem_singleton _
  have A := perf_tcb_copy (wAag gF ExL.lo) ExL.lo false false false (d := 1) (src := 5) tf ti ar (lo_owned (by decide)) (lo_owned (by decide)) (by decide)
  have pre : ∀ o, ((∃ x, (emb (wsT o)).kheap 5 = some (.tcb x)) ∧ (∃ x, (emb (wsT o)).kheap 1 = some (.tcb x)) ∧ NoSwitch (emb (wsT o))) :=
    fun o => ⟨⟨_, k5 o⟩, ⟨_, k o⟩, wsT_nsD o⟩
  obtain ⟨-, I, Af⟩ := A _ _ D1 D2 (pre nIdle) (pre nAct) _ (mem nIdle) _ (mem nAct)
  have k0 : ∀ o, (cpStep (emb (wsT o)) 1 (tcbF .inactive none) (tcbF .running none) tf ti).kheap 0 = some (.notification o) := fun o => by
    have : (cpStep (emb (wsT o)) 1 (tcbF .inactive none) (tcbF .running none) tf ti).kheap =
        Function.update (emb (wsT o)).kheap 1 (some (.tcb (cpTcb (tcbF .inactive none) (tcbF .running none) tf ti))) := by
      unfold cpStep; split_ifs <;> rfl
    rw [k0_of_update this (by decide), emb_wsT_k0]
  refine ⟨pre nIdle, pre nAct, _, _, mem nIdle, mem nAct, rfl, I, Af, ?_⟩
  intro h
  have := congrArg (fun σ : State DetExt => σ.kheap 0) h
  simp only [k0] at this
  exact pair_ne (by simpa using this)

end

end Fl4ProofsA64.P4
