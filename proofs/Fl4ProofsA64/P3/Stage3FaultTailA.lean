/-
P3 (aarch64, A64-P3 Stage 3, fault arms, Option A of the lead's ruling 2026-12-04): **`handle_fault`'s fault write
and `send_ipc` as one step from the entry state.** `set_fault` leaves the running current thread with a fault, so no
`JStage3A` holds between the write and the send (`SInvXA.faultSt`); the arms read the faulted state's relations from
`FaultPcA` and close the record from the entry state, as the kernel-entry timeout sends do (`P3/Stage3KEntrySendA`).

* `SIKXA.updFault` (moved here from `P3/Stage3SikxAlgA`): a TCB's fault rewritten.
* `JStage3A.faultRepA`, `inUserFrame_updTcbA`, `JStage3A.repOK_faultA`, `JStage3A.sendFp_faultA`: entry-state facts
  at the faulted state.
* **`JSyscallA.faultTailA`**: the record after the fault write and an `SIKA` body from the faulted state; the composite
  is an `SIKXA` step from the entry state, `SInvXA` by `SIKXA.sinv` with `SIKXA.faultStA`.

Named premises: the callers' ([P] `ArchTotal`, `ArchPlat`, `hCs`; [S] `h1`). New module.
-/
import Fl4ProofsA64.P3.Stage3FaultSetA
import Fl4ProofsA64.P3.Stage3KEntrySendA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp Fl4SpecA64

/-- A TCB's fault rewritten. -/
theorem SIKXA.updFault {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (f : Option Fault) :
    SIKXA i M N don σ (updK σ t (.tcb { x with tcbFault := f })) := by
  refine ⟨rfl, fun p => ?_, fun _ _ _ a => Or.inl a, fun _ a => a, Or.inl rfl,
    fun g => RdyA.updNs g t _ (fun _ _ e => by cases e)⟩
  by_cases e1 : p = t
  · subst e1
    exact Or.inr ⟨x, { x with tcbFault := f }, hk, by simp [updK], ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl,
      rfl, rfl⟩⟩
  · refine Or.inl ?_
    have e : (updK σ t (.tcb { x with tcbFault := f })).kheap p = σ.kheap p := by simp [updK, e1]
    rw [e]
    exact .same _

end Fl4ProofsA64.P3.Sched

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A user frame is kept by a TCB write. -/
theorem inUserFrame_updTcbA {σ : State Unit} {t p : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x)) (y : Tcb)
    (h : inUserFrame p σ) : inUserFrame p (updK σ t (.tcb y)) := by
  obtain ⟨sz, h⟩ := h
  refine ⟨sz, ?_⟩
  have e : p &&& ~~~(Fl4SpecA64.mask (pageBitsForSize sz)) ≠ t := fun e => by rw [e, hk] at h; cases h
  rw [updK_kheap, Function.update_of_ne e]
  exact h

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The reply objects' words are off the fault words. -/
theorem JStage3A.faultRepA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) (ty w0 w1 w2 : U64) :
    ∀ r ∈ Rp, ∀ o : U64, o.val < 32 → o.val % 8 = 0 →
      L.mem (faultWordsA st s t ty w0 w1 w2) (wa r o) = L.mem s (wa r o) := by
  intro r hr o ho h8
  have hta : TcbAddr t := J.sr.core.tcbs _ ht
  have hr3 := J.iplaced.e.rep r hr
  have hdis := J.iplaced.e.rt r hr t ht
  have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  refine (faultWords_wrG (st := st) J.sr.core.tcbs ht s ty w0 w1 w2).mem_eq (by unfold Aligned; rw [hv]; omega)
    fun hw => ?_
  obtain ⟨K, hK, e⟩ := faultWA_eq hw
  have ev := congrArg UScalar.val e
  rw [hv, field_val hta (by rcases hK with rfl | rfl | rfl | rfl <;> simp)] at ev
  have : 3376 ≤ K.val ∧ K.val ≤ 3400 := by rcases hK with rfl | rfl | rfl | rfl <;> simp
  omega

/-- A receiver's reply object at the faulted state (`repOKA` at the entry state). -/
theorem JStage3A.repOK_faultA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t d : U64} (hd : d ∈ Z.T) (hdt : specPtr d ≠ specPtr t) {x : Tcb}
    (hkx : σ.kheap (specPtr t) = some (.tcb x)) (f : Option Fault) :
    RepOKA (updK σ (specPtr t) (.tcb { x with tcbFault := f })) (specPtr d) := by
  intro y hy ep r dd hs
  rw [updK_kheap, Function.update_of_ne hdt] at hy
  obtain ⟨xr, hk, hb⟩ := J.repOKA hd y hy ep r dd hs
  have hrt : r ≠ specPtr t := fun e => by rw [e, hkx] at hk; cases hk
  exact ⟨xr, by rw [updK_kheap, Function.update_of_ne hrt]; exact hk, hb⟩

/-- A send's write set at the faulted state, at the entry state. -/
theorem JStage3A.sendFp_faultA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (f : Option Fault) (ty w0 w1 w2 : U64) {t' e d b : U64} {W : Prop}
    (h : SendFpA st Z.T Rp Bf (fun σ s => MWrA (st := st) Z m σ s) (updK σ (specPtr t) (.tcb { x with tcbFault := f }))
      (faultWordsA st s t ty w0 w1 w2) t' e d W b) :
    SendFpA st Z.T Rp Bf (fun σ s => MWrA (st := st) Z m σ s) σ s t' e d W b := by
  have w1' := faultWords_wrG (st := st) J.sr.core.tcbs ht s ty w0 w1 w2
  have hta : TcbAddr t := J.sr.core.tcbs _ ht
  rcases h with (h | ⟨w, hw, hb, c⟩ | h | h) | h | h | h | h
  · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inr (Or.inl ⟨w, hw, ?_, c⟩))
    have hwa := J.sr.core.tcbs w hw
    rw [← hb]
    exact (w1'.mem_eq (field_aligned hwa (K := 3336#u64) (by simp) (by simp))
      (not_faultWA hta hwa (by simp) (by simp))).symm
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl (ssz_updK_tcb σ _ _) w1'.1 h))))

set_option maxHeartbeats 2000000 in
/-- **The record after `handle_fault`'s fault write and a `send_ipc` body** (module docstring). The body is an `SIKA`
step from the faulted state with the faulted thread a mover; `reply` and `blkQ` are given on the composite step. -/
theorem JSyscallA.faultTailA (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {ty w0 w1 w2 : U64} {f : Fault} {x : Tcb} (hkx : σ.kheap (specPtr (L.curW s)) = some (.tcb x))
    {fe : error.Fault} {s2 : S} {σ2 : State Unit}
    (hp2 : faults.handle_fault st ar s a (L.curW s) fe = ok (s2, a))
    (wI : WritesIn st (faultWordsA st s (L.curW s) ty w0 w1 w2) s2 (fun b =>
      IpcFpA st Z E Rp Bf m (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f }))
        (faultWordsA st s (L.curW s) ty w0 w1 w2) b ∨ RepWA Rp b))
    {M Nq : ObjRef → Prop} {don : Bool}
    (K : SIKA σ.idleThread M Nq don (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f })) σ2)
    (hMt : M (specPtr (L.curW s)))
    (HS : SpecSchedA (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f })) σ2)
    (SSz : SSzA (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f })) σ2)
    (Qk : IpcSortedA (specPtr '' E) (specPtr '' N) (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f })) →
      QBlkA (specPtr '' E) (specPtr '' N) (updK σ (specPtr (L.curW s)) (.tcb { x with tcbFault := some f })) σ2)
    (hz : ∀ x : Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ2.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64}
    (sr : SchedSRA st { Z with Q := Q, R := Rl } m κ s2 σ2) (E2 : EpStateRel Z.T E Rp Bf (L.mem s2) σ2)
    {stack' : U64 → List U64}
    (reply : SIKXA σ.idleThread M Nq don σ σ2 → ReplyStackRelA (L.mem s2) Rp Z.C σ2 (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (wk : NtfnWaitKeepMA M Z.T N (L.mem s) (L.mem s2))
    (hMs : ∀ u ∈ Z.T, M (specPtr u) → ∀ y, σ.kheap (specPtr u) = some (.tcb y) →
      ∀ p, y.tcbState ≠ .blockedOnNotification p)
    (hMs' : ∀ u ∈ Z.T, M (specPtr u) → ∀ y, σ2.kheap (specPtr u) = some (.tcb y) →
      ∀ p, y.tcbState ≠ .blockedOnNotification p)
    (blkQ : SIKXA σ.idleThread M Nq don σ σ2 → BlkQueuedA Z.T E N (L.mem s2) σ2) (sv : SchedValidA σ2)
    (notM : ∀ c < n, ¬ M (m.idleThreadOf c)) (hMI : ¬ M σ.idleThread)
    (hMq : ∀ y, M y → ∀ d p, y ∉ σ.readyQueues d p)
    (hN : ∀ y, Nq y → y ≠ σ.curThread ∧ y ≠ σ.idleThread ∧ (∀ c < n, m.idleThreadOf c ≠ y) ∧
      ∀ z, σ2.kheap y = some (.tcb z) → runnable z.tcbState = true)
    (hN' : ∀ y, Nq y → ∃ z, σ.kheap y = some (.tcb z))
    (hMrls : ∀ y, M y → y ∉ σ.releaseQueue)
    (hMf : ∀ p, M p → ∀ y, σ2.kheap p = some (.tcb y) → y.tcbFault ≠ none → FaultStA y.tcbState)
    (hMv : ∀ u ∈ Z.T, M (specPtr u) → L.mem s (stA u) ≠ sched.TS_RUNNING_VM) :
    JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st)
      (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  set t := L.curW s with ht_def
  set x1 : Tcb := { x with tcbFault := some f } with hx1
  set σ1 := updK σ (specPtr t) (.tcb x1) with hσ1
  have htZ : t ∈ Z.T := J.sr.curT
  have w1' : WritesIn st s (faultWordsA st s t ty w0 w1 w2) (FaultWA t) :=
    faultWords_wrG (st := st) J.sr.core.tcbs htZ s ty w0 w1 w2
  have SSz1 : SSzA σ σ1 := ssz_updK_tcb σ _ _
  have far : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p hp => by simp [hσ1, hp]
  have hk1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [hσ1]
  have K13 : SIKXA σ.idleThread M Nq don σ σ2 := (SIKXA.updFault hkx (some f)).transS K
  have wX : WritesIn st s s2 (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ FaultWA t b ∨ RepWA Rp b) :=
    (w1'.trans wI).mono fun b h => h.elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim (fun h => Or.inl (h.imp id (mwr_back rfl rfl SSz1 w1'.1))) (fun h => Or.inr (Or.inr h)))
  have wall : WritesIn st s s2 (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b) :=
    wX.mono fun b h => h.elim
      (fun h => h.elim (ewrite_stepNA_buf J.sr.core.tcbs) (fun h => Or.inl (Or.inl (Or.inl h))))
      (fun h => h.elim (fun h => Or.inl (Or.inl (Or.inr (faultTcbStepA J.sr.core.tcbs htZ h))))
        (fun h => Or.inl (Or.inr (Or.inr (Or.inr h)))))
  have P1 := J.faultRpA hA hPl hp2
  have j7 : J7A st (J7R2A st ar hPl.ipa) Z H OS s2 σ2 m := J7A.of_rpPostA hA hPl J.toJStage3A P1 wall
  have HS1 : SpecSchedA σ σ1 :=
    { kh := fun p => by
        by_cases e : p = specPtr t
        · right; left
          subst e
          exact ⟨x, x1, hkx, hk1, ⟨rfl, rfl, rfl⟩⟩
        · exact Or.inl (far p e)
      irqS := rfl
      irqN := rfl
      asid := rfl
      vcur := rfl
      cdt := rfl
      orig := rfl }
  have Q01 : QBlkA (specPtr '' E) (specPtr '' N) σ σ1 := QSendA.toBlk J.ipcSorted
    ((QKeepA.upd hkx (QObjA.ofTcb (y := x1) rfl)).trans
      (QKeepA.of_kheap (by rw [hσ1]; rfl) (by rw [hσ1]; exact ⟨rfl, rfl, rfl, rfl⟩))).toSend
  have Q12 := Qk Q01.sorted
  have Q02 : QBlkA (specPtr '' E) (specPtr '' N) σ σ2 :=
    ⟨Q12.sorted, fun h => Q12.act (Q01.act h), fun p y h => by
      obtain ⟨x', hx', g⟩ := Q12.rt p y h
      obtain ⟨x0, hx0, g0⟩ := Q01.rt p x' hx'
      exact ⟨x0, hx0, fun h => g (g0 h)⟩, Q01.dom.trans Q12.dom⟩
  have hcons : σ2.consumedTime = σ.consumedTime := by rw [K.frame] <;> rfl
  have hRdy : RdyA σ := J.sidle.rdyA J.sinv
  have hfk : ∀ p, ¬ M p → ∀ x' y, σ.kheap p = some (.tcb x') → σ2.kheap p = some (.tcb y) →
      y.tcbFault = x'.tcbFault := by
    intro p hp x' y hx hy
    have hpt : p ≠ specPtr t := fun e => hp (e ▸ hMt)
    obtain ⟨y', hy', g⟩ := K.tcbF (show σ1.kheap p = some (.tcb x') by rw [far p hpt]; exact hx)
    rw [hy] at hy'
    cases hy'
    exact g.fault
  have sinv : SInvXA σ2 m n := K13.sinv J.sinv notM hMI hMq hN hN' J.noSwitch hMrls (Or.inl hcons) hRdy
    (K13.faultStA J.sinv.faultSt hfk hMf)
  have hIdle : ∀ c < fl4A64Platform.numNodes, ¬ M (m.idleThreadOf c) := fun c hc h => by
    have hcur : m.curCore < fl4A64Platform.numNodes := by rw [J.j.1.sch.core]; exact hCs _ J.j.1.sch.cpuCs
    have hcc : c = m.curCore := by
      have a : c < 1 := h1 ▸ hc
      have b : m.curCore < 1 := h1 ▸ hcur
      exact (Nat.lt_one_iff.1 a).trans (Nat.lt_one_iff.1 b).symm
    rw [hcc, ← J.sinv.view] at h
    exact hMI h
  have idle : IdleNoFaultA m σ2 := fun c hc => by
    obtain ⟨y, hy, hf⟩ := J.idleNoFault c hc
    obtain ⟨y', hy', -⟩ := K13.tcbF hy
    exact ⟨y', hy', (hfk _ (hIdle c hc) y y' hy hy').trans hf⟩
  exact J.toJStage3A.of_ipcStepUXSA (Q := Q) (Rl := Rl) (curOf := Z.curOf) (curScOf := Z.curScOf) wall
    (HS1.trans HS) (SSz1.trans SSz) Q02 hz (fun _ _ => rfl) (BlkOK.bxi P1.2.2.1) P1.1 P1.2.1
    (J.sys.ent.user.ksb wall.1) j7 sr E2 (J.toJStage3A.ntfn_ipcXMA wX htZ K13 E2 wk hMs hMs') (reply K13) hdr
    (SIKXA.ipcKeepN K13) idle (J.toJStage3A.tw_ipcXA wX htZ) sinv (K13.sidle J.sidle notM hRdy)
    (J.toJStage3A.runVcpu_ipcXA wX htZ K13 E2 hMv) (blkQ K13) sv

end

end

end Fl4ProofsA64.P3
