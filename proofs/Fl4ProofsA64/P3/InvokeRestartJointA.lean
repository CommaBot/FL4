/-
P3 (AArch64): combine the CSpace/entry and MCS views at the concrete
TS_RESTART write. The register reads and slot ghosts in this post
are for the reached successor.

[J] The accepted invocation supplies the existing Restart placement,
current-SC and scheduler entry facts used by JEntA.restartA.
-/
import Fl4ProofsA64.P3.RestartA
import Fl4ProofsA64.P3.EpCancelA
import Fl4ProofsA64.P3.NtfnWriteA
import Fl4ProofsA64.P3.LocalInvokePostA
import Fl4ProofsA64.P3.SlotCoverageA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Sched

noncomputable section

/-- Updating an existing TCB's state preserves the converse read coverage
of both kinds of slot-bearing object. -/
theorem SlotHeapCovA.threadState {th : TypedHeapA} {σ : State Unit} {t : ObjRef} {x : Tcb}
    (cov : SlotHeapCovA th σ) (hk : σ.kheap t = some (.tcb x)) (state : ThreadState) :
    SlotHeapCovA th (stUpdA σ t x state) where
  cnode p radix cs h wf := cov.cnode p radix cs (stUpd_back h (fun _ eq => by cases eq)) wf
  tcb p y h := by
    by_cases e : p = t
    · subst p
      exact cov.tcb t x hk
    · exact cov.tcb p y (by simpa [setObjA, Function.update_of_ne e] using h)

section
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem msgRegisterBoundA {i r : U64} (hr : msg.msg_register i = ok r) : r.val < 37 := by
  unfold msg.msg_register at hr
  split_ifs at hr <;> rw [← okinj hr] <;>
    simp [layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

private theorem restart_register_wordA {s : S} {t r : U64} (ht : TcbAddr t) (hr : r.val < 37) :
    L.mem (L.wr s (stA t) sched.TS_RESTART) (regWA t r) = L.mem s (regWA t r) := by
  change L.mem (L.wr s (stA t) sched.TS_RESTART) (Endp.regA t r) = _
  refine mem_wr_ne' (Endp.a_st ht).1 (Endp.regA_tf ht hr).1 ?_
  intro e
  have ev := congrArg UScalar.val e
  rw [stA_eq, Notif.tfield_val ht (by decide : (3328#u64 : U64).val < 4096), Endp.regA_val ht hr] at ev
  simp at ev
  omega

/-- The caller's message registers are read back after the actual Restart
write. The spec updates only the thread state at this point. -/
theorem RegViewA.restartJoint {s : S} {σ : State Unit} {t : U64} {x : Tcb}
    (V : RegViewA (L.mem s) σ t) (ht : TcbAddr t)
    (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    RegViewA (L.mem (L.wr s (stA t) sched.TS_RESTART)) (stUpdA σ (specPtr t) x .restart) t := by
  intro y hy
  have e : y = { x with tcbState := .restart } := by
    simpa [setObjA, eq_comm] using hy
  subst y
  obtain ⟨info, words⟩ := V x hk
  refine ⟨?_, fun i r hi hr => ?_⟩
  · rw [restart_register_wordA ht (by simp [layout.reg.MSG_INFO, layout.reg.X1] : layout.reg.MSG_INFO.val < 37)]
    exact info
  · rw [restart_register_wordA ht (msgRegisterBoundA hr)]
    exact words i r hi hr

private theorem runnableNotWaitingA {ts : ThreadState} (hr : runnable ts = true) :
    Notif.tsCode ts ≠ 3 ∧ Notif.tsCode ts ≠ 4 ∧ Notif.tsCode ts ≠ 6 := by
  cases ts <;> simp [runnable, Notif.tsCode] at hr ⊢

/-- The exact caller state write preserves both IPC views. A runnable
caller cannot appear in either waiting queue. -/
theorem restart_ipc_viewsA {s : S} {σ : State Unit} {T E R N : Set U64} {Bf : Set (U64 × Word)}
    (ep : Endp.EpStateRel T E R Bf (L.mem s) σ) (epPlace : Endp.EPlaced T E R Bf)
    (ntfn : Notif.NtfnStateRel N T (L.mem s) σ) (ntfnPlace : Notif.NPlaced T N)
    {t : U64} (ht : t ∈ T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hr : runnable x.tcbState = true) :
    let s1 := L.wr s (stA t) sched.TS_RESTART
    let σ1 := stUpdA σ (specPtr t) x .restart
    Endp.EpStateRel T E R Bf (L.mem s1) σ1 ∧ Notif.NtfnStateRel N T (L.mem s1) σ1 := by
  intro s1 σ1
  have code : sched.TS_RESTART.val = Notif.tsCode .restart := by rw [ts_vals.2.1]; rfl
  obtain ⟨notRecv, notSend, notNtfn⟩ := runnableNotWaitingA hr
  have epTcb := ep.at_tcb ht hk
  have ntTcb := ntfn.at_tcb ht hk
  constructor
  · have notQueued : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) →
        specPtr t ∉ z.epQueue := by
      intro e he z hz hq
      obtain ⟨z', hz', rel⟩ := ep.ep e he
      rw [hz] at hz'
      obtain rfl := KernelObject.endpoint.inj (Option.some.inj hz')
      obtain ⟨qs, _, hqs, members⟩ := rel.queue
      rw [hqs, List.mem_map] at hq
      obtain ⟨u, hu, hEq⟩ := hq
      have eu : u = t := specPtr_inj hEq
      subst u
      have state := (members t hu).2
      rw [epTcb.st] at state
      exact state.elim notRecv notSend
    exact (Endp.write_state_rel epPlace s σ ep ht hk notQueued .restart (by decide) _ code).1
  · obtain ⟨writes, kept⟩ := Notif.twr_wr (st := st) ntfnPlace ht (K := 3328#u64) (Or.inl rfl) s
      sched.TS_RESTART
    rw [← stA_eq] at writes kept
    refine ntfn.upd_tcb ht _ writes.ntfn writes.tcb writes.links (Or.inl ?_) ?_
    · intro n hn z hz hq
      obtain ⟨z', hz', rel⟩ := ntfn.ntfn n hn
      rw [hz] at hz'
      obtain rfl := KernelObject.notification.inj (Option.some.inj hz')
      have blocked := (rel.obj.blocked hq).2.1
      rw [ntTcb.st] at blocked
      exact notNtfn blocked
    · refine ⟨?_, (fun _ h => by cases h), ?_, ?_⟩
      · rw [L.mem_wr_same (Notif.foot_st ntfnPlace ht).1]; exact code
      · show (L.mem s1 (Notif.badgeRegA t)).bv = Notif.badgeOf x
        rw [Notif.badgeRegA_eq, kept _ (by simp) (by simp) (by simp), ← Notif.badgeRegA_eq]
        exact ntTcb.badge
      · show (L.mem s1 (prioA t)).val = x.tcbPriority.toNat
        rw [Notif.prioA_eq', kept _ (by simp) (by simp) (by simp), ← Notif.prioA_eq']
        exact ntTcb.prio

set_option maxHeartbeats 950000 in
/-- The one concrete Restart write simultaneously produces JEntA,
SchedSRA, the register view and the typed lookup/CDT coverage. -/
theorem invokeRestart_jointA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
    {s : S} {a : A} {σ : State Unit} {m : McState} {κ : U64 → U64}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧
      L.mem s (scA (L.curW s)) ≠ 0#u64 ∧ L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧
      stA (L.curW s) ≠ core.num.U64.wrapping_add v 24#u64)
    (SR : SchedSRA st Z m κ s σ) (states : StEqA Z.T (L.mem s) σ)
    (registers : RegViewA (L.mem s) σ (L.curW s)) (coverage : SlotHeapCovA Z.th σ)
    {En Re N : Set U64} {Bf : Set (U64 × Word)}
    (ep : Endp.EpStateRel Z.T En Re Bf (L.mem s) σ) (epPlace : Endp.EPlaced Z.T En Re Bf)
    (ntfn : Notif.NtfnStateRel N Z.T (L.mem s) σ) (ntfnPlace : Notif.NPlaced Z.T N) :
    sched.set_thread_state st s (L.curW s) sched.TS_RESTART ⦃ s1 =>
      ∃ σ1,
        setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
        JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s1 a σ1 m ∧
        SchedSRA st Z m κ s1 σ1 ∧ StEqA Z.T (L.mem s1) σ1 ∧
        RegViewA (L.mem s1) σ1 (L.curW s1) ∧ SlotHeapCovA Z.th σ1 ∧
        Endp.EpStateRel Z.T En Re Bf (L.mem s1) σ1 ∧ Notif.NtfnStateRel N Z.T (L.mem s1) σ1 ∧
        SymL st H Z.Cs s1 ∧ OSKeep st OS s s1 ∧
        (∀ y, SlotWA Z.th y → capAtA (L.mem s1) y = capAtA (L.mem s) y) ∧
        ∀ n, SInvXA σ m n → SInvXA σ1 m n ⦄ := by
  obtain ⟨x, hk, run, step, E1, sym, os, slots, inv⟩ := E.restartA P Y hrun hcur hvs hvc
  let t := L.curW s
  let s1 := L.wr s (stA t) sched.TS_RESTART
  let σ1 := stUpdA σ σ.curThread x .restart
  have ct : σ.curThread = specPtr t := E.j.1.sch.curThread
  have hx : σ.kheap (specPtr t) = some (.tcb x) := ct ▸ hk
  have hr : runnable x.tcbState = true := (runnable_iffA (states t SR.curT x hx)).1 hrun
  have code : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  have result := sc_set_runnable_stateA SR states SR.curT hx hr
    (ts := .restart) rfl code
  rw [run, WP.spec_ok] at result ⊢
  obtain ⟨τ, schedStep, SR1, states1, _, _⟩ := result
  have eq : τ = σ1 := by
    rw [← ct, step] at schedStep
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst schedStep))).2.symm
  subst τ
  have ht : TcbAddr t := E.sq.tcbs t E.sq.curT
  have newCur : L.curW s1 = t :=
    specPtr_inj (E1.j.1.sch.curThread.symm.trans ct)
  have regs : RegViewA (L.mem s1) σ1 (L.curW s1) := by
    rw [newCur]
    change RegViewA (L.mem s1) (stUpdA σ σ.curThread x .restart) t
    rw [ct]
    exact registers.restartJoint ht hx
  have views : Endp.EpStateRel Z.T En Re Bf (L.mem s1) σ1 ∧ Notif.NtfnStateRel N Z.T (L.mem s1) σ1 := by
    rw [show σ1 = stUpdA σ (specPtr t) x .restart by simp only [σ1, ct]]
    exact restart_ipc_viewsA ep epPlace ntfn ntfnPlace SR.curT hx hr
  exact ⟨σ1, step, E1, SR1, states1, regs, coverage.threadState hk .restart,
    views.1, views.2, sym, os, slots, inv⟩

end
end
end Fl4ProofsA64.P3
