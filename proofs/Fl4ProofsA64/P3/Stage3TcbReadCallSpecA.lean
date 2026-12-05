/-
P3 (aarch64, A64-P3 Stage 4, line tcbregr): **the spec's `replyFromKernel` of an arbitrary message** (the Call reply of
ReadRegisters) as an `SIKA` step and a `UFrA` step.

* `storeWordOffs_sikA`, `setMrs_sikA`, `replyFromKernel_sikA`: the caller's TCB changes only in its `tcbArch` (the
  register context), the heap shape, queues, scheduler action and SCs are kept (`SIKA` for any `i M N don`).
* `replyFromKernel_ufrA`: from a state where `t` is a TCB `x`, `replyFromKernel t _` is a `UFrA` step of the bytes of
  `x`'s IPC buffer (`ipcBufOfA true x`): user memory changes only inside the receive buffer's 128 words.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcKeepSA
import Fl4ProofsA64.P3.Stage3SendFaultSpecA
import Fl4ProofsA64.P3.Stage3SendSpecFrA
import Fl4ProofsA64.P3.DelSinvLoopA
import Fl4ProofsA64.P3.Stage3SendQA
import Fl4ProofsA64.P3.RestartA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.Stage3SendBudgetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

section
variable {i : ObjRef} {M N : ObjRef → Prop} {don : Bool}

theorem storeWordOffs_sikA (p : ObjRef) (x : Nat) (v : Word) :
    PresR (SIKA i M N don) (storeWordOffs (Z := Unit) p x v) := by
  unfold storeWordOffs
  refine PresR.bind (eqPres_sikA (by eqpres)) (fun _ => ?_)
  exact PresR.bind (eqPres_sikA (by eqpres)) (fun _ => doMachineOp_sikA _)

theorem setMrs_sikA (t : ObjRef) (buf : Option ObjRef) (msgs : List Message) :
    PresR (SIKA i M N don) (setMrs (Z := Unit) t buf msgs) :=
  setMrs_genA t buf msgs
    (fun s x regs hk => (SIKA.upd hk (.tcb _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩)
      (idleRdy_nscA (by intro _ _ c; cases c))))
    (fun rb _ k _ v => storeWordOffs_sikA rb k v)

theorem replyFromKernel_sikA (t : ObjRef) (x : Data × List Data) :
    PresR (SIKA i M N don) (replyFromKernel (Z := Unit) t x) := by
  unfold replyFromKernel
  refine PresR.bind_pure _ _ ?_
  refine PresR.bind (eqPres_sikA (by unfold lookupIpcBuffer; eqpres)) (fun buf => ?_)
  refine PresR.bind (asUser_sikA t _) (fun _ => ?_)
  refine PresR.bind (setMrs_sikA t buf _) (fun len => ?_)
  unfold setMessageInfo
  exact asUser_sikA t _


/-- `replyFromKernel` of any message from a state where `t` is a TCB `x`: `UFrA` of `x`'s receive buffer's bytes and
`QKeepA` (`UQA`). -/
theorem replyFromKernel_uqA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (l : Data) (msg : List Data) :
    ∀ r ∈ (replyFromKernel (Z := Unit) t (l, msg) σ).1, UQA (BufBytesA (ipcBufOfA true x)) σ r.2 := by
  intro r hr
  unfold replyFromKernel at hr
  rw [Notif.nd_pure_bind'] at hr
  dsimp only at hr
  rw [Notif.nd_bind_one (lookupIpcBuffer_eqA hk true)] at hr
  have hU : ∀ {α : Type} (f : UserMonad α), PresR (UQA (BufBytesA (ipcBufOfA true x))) (asUser (Z := Unit) t f) :=
    fun f s y hy => ⟨UFrA.of_fr (asUser_presA t f s y hy), asUser_qA t f s y hy⟩
  refine (?_ : PresR (UQA (BufBytesA (ipcBufOfA true x))) _) σ r hr
  refine PresR.bind (hU _) (fun _ => ?_)
  refine PresR.bind (setMrs_genA (R := UQA (BufBytesA (ipcBufOfA true x))) t (ipcBufOfA true x) _
    (fun s x' regs hx' => ⟨UFrA.of_fr (SchedFrameA.upd_tcb hx' ⟨rfl, rfl, rfl⟩), QKeepA.upd hx' (QObjA.ofTcb rfl)⟩)
    (fun rb e k hk' v s y hy => ⟨e ▸ storeWordOffs_ufrA rb hk' v s y hy, storeWordOffs_qA rb k v s y hy⟩))
    (fun len => ?_)
  unfold setMessageInfo
  exact hU _

/-- `UQA` with the budget frame `BLA`. -/
def UQBA (B : Word → Prop) (σ σ' : State Unit) : Prop := UQA B σ σ' ∧ BLA σ σ'

instance (B : Word → Prop) : PreO (UQBA B) where
  refl σ := ⟨PreO.refl σ, PreO.refl σ⟩
  trans h1 h2 := ⟨PreO.trans h1.1 h2.1, PreO.trans h1.2 h2.2⟩

/-- `replyFromKernel` of any message is a `UQBA` step of the caller's receive buffer. -/
theorem replyFromKernel_uqbA {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (l : Data) (msg : List Data) :
    ∀ r ∈ (replyFromKernel (Z := Unit) t (l, msg) σ).1, UQBA (BufBytesA (ipcBufOfA true x)) σ r.2 := by
  intro r hr
  unfold replyFromKernel at hr
  rw [Notif.nd_pure_bind'] at hr
  dsimp only at hr
  rw [Notif.nd_bind_one (lookupIpcBuffer_eqA hk true)] at hr
  have hU : ∀ {α : Type} (f : UserMonad α), PresR (UQBA (BufBytesA (ipcBufOfA true x))) (asUser (Z := Unit) t f) :=
    fun f s y hy => ⟨⟨UFrA.of_fr (asUser_presA t f s y hy), asUser_qA t f s y hy⟩,
      (PresR.blA (asUser_bkA t f)) s y hy⟩
  refine (?_ : PresR (UQBA (BufBytesA (ipcBufOfA true x))) _) σ r hr
  refine PresR.bind (hU _) (fun _ => ?_)
  refine PresR.bind (setMrs_genA (R := UQBA (BufBytesA (ipcBufOfA true x))) t (ipcBufOfA true x) _
    (fun s x' regs hx' => ⟨⟨UFrA.of_fr (SchedFrameA.upd_tcb hx' ⟨rfl, rfl, rfl⟩), QKeepA.upd hx' (QObjA.ofTcb rfl)⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun y' n h => by
        by_cases e : s.curSc = t
        · rw [e] at h; simp only [Function.update_self] at h; cases h
        · exact ⟨y', by simpa [Function.update_of_ne e] using h, rfl, rfl⟩⟩⟩)
    (fun rb e k hk' v s y hy => ⟨⟨e ▸ storeWordOffs_ufrA rb hk' v s y hy, storeWordOffs_qA rb k v s y hy⟩,
      storeWordOffs_blA rb k v s y hy⟩))
    (fun len => ?_)
  unfold setMessageInfo
  exact hU _

/-- **The Call reply and the caller's `Running`** (the spec side of ReadRegisters Call from the post-`Restart` state):
the caller `c` is the current thread with TCB `x1`; after `replyFromKernel` its TCB is `xT` (the same but for the register
context); setting it `Running` gives `σ3`, an `SIKA` step (the caller the only mover) and a `UQA` step of `x1`'s buffer. -/
theorem finishCall_specA {σ1 σT : State Unit} {c : ObjRef} {x1 xT : Tcb} {l : Data} {words : List Data}
    (hk : σ1.kheap c = some (.tcb x1))
    (hReply : replyFromKernel (Z := Unit) c (l, words) σ1 = ({((), σT)}, False))
    (hkT : σT.kheap c = some (.tcb xT))
    (hsch : schedulable c (setObjA σT c (.tcb { xT with tcbState := .running })) = true)
    (hscne : σT.curSc ≠ c) :
    ∃ σ3, setThreadState (Z := Unit) c .running σT = ({((), σ3)}, False) ∧ σ3 = stUpdA σT c xT .running ∧
      SIKA σ1.idleThread (fun p => p = c) (fun _ => False) false σ1 σ3 ∧
      UQBA (BufBytesA (ipcBufOfA true x1)) σ1 σ3 := by
  have hset : setThreadState (Z := Unit) c .running σT = ({((), stUpdA σT c xT .running)}, False) :=
    setThreadState_eqA σT c xT hkT .running (fun _ _ => hsch)
  refine ⟨_, hset, rfl, ?_, ?_⟩
  · have h1 := (replyFromKernel_sikA (i := σ1.idleThread) (M := fun p => p = c) (N := fun _ => False) (don := false)
      c (l, words)) σ1 ((), σT) (by rw [hReply]; rfl)
    have h2 := (setThreadState_sikA (i := σ1.idleThread) (M := fun p => p = c) (N := fun _ => False) (don := false)
      c rfl .running (by intro e; cases e)) σT ((), stUpdA σT c xT .running) (by rw [hset]; rfl)
    exact SIKA.trans h1 h2
  · have h1 := replyFromKernel_uqbA hk l words ((), σT) (by rw [hReply]; rfl)
    have h2 : UQBA (BufBytesA (ipcBufOfA true x1)) σT (stUpdA σT c xT .running) :=
      ⟨⟨UFrA.of_fr ((inferInstance : SPresInst (setThreadState (Z := Unit) c .running)).pres σT ((), _)
        (by rw [hset]; rfl)),
        (inferInstance : QInst (setThreadState (Z := Unit) c .running)).pres σT ((), _) (by rw [hset]; rfl)⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun y' n h => ⟨y', by
          simpa [stUpdA, setObjA, Function.update_of_ne hscne] using h, rfl, rfl⟩⟩⟩
    exact PreO.trans h1 h2

end

end

end Fl4ProofsA64.P3.Sched
