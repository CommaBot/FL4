/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b): **the record glue across the fault clear of a Reply**.

`of_ipcStepUA` asks `IpcKeepA σ σ'` (every fault kept), but the fault Reply clears the caller's fault. The
kernel-entry variant `JStage3A.of_ipcStepUXA` (`P3/Stage3KEntrySendKeepA`) takes `IpcKeepNA` (no fault clause) and the
idle threads' faults (`IdleNoFaultA`) instead, with the `SIKXA` form of the step. This module takes the fault Reply's
keeps (`IpcKeepA (faultClrA σ t x) σ'`, `SIKA … (faultClrA σ t x) σ'`) to them:

* `SIKA.clrX`, `IpcKeepNA.ofClr`, `IdleNoFaultA.ofClr`.
* `ntfn_ipcMRXA`, `blkQ_ipcMXA`, `runVcpu_ipcRXA`: `ntfn_ipcMA` / `blkQ_ipcMA` / `runVcpu_ipcA` over `SIKXA` (the
  reply words stay in the write set; `ntfn_ipcXMA` has none).
* `JStage3A.ntfnWait_replyFA`: `NtfnWaitKeepMA` from the fault Reply's narrow write set (`ReplyNwFA`).

No premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SendBlkArmA
import Fl4ProofsA64.P3.ReplyHookStallA
import Fl4ProofsA64.P3.ReplyCallerA
import Fl4ProofsA64.P3.ReplyNotIdleA
import Fl4ProofsA64.P3.Stage3ReplyDetachedA
import Fl4ProofsA64.P3.Stage3ReplyLiveKeepFA
import Fl4ProofsA64.P3.Stage3KEntrySendKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem SIKA.clrX {i : ObjRef} {M N : ObjRef → Prop} {don : Bool} {σ σ' : State Unit} {t : ObjRef} {x : Tcb}
    (R : SIKA i M N don (faultClrA σ t x) σ') (hk : σ.kheap t = some (.tcb x)) : SIKXA i M N don σ σ' := by
  have hc : σ'.consumedTime = σ.consumedTime := by rw [R.frame]; rfl
  refine ⟨?_, fun p => ?_, R.rq, R.rls, R.act, fun g => R.rdy (RdyA.updNs g t _ (fun _ _ e => by cases e))⟩
  · rw [hc]; exact R.frame
  · by_cases h : p = t
    · subst h
      have o := R.obj p
      rw [faultClrA_at] at o
      right
      generalize σ'.kheap p = oy at o ⊢
      cases o with
      | same => exact ⟨x, _, hk, rfl, ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩⟩
      | tcb _ y g => exact ⟨x, y, hk, rfl, ⟨g.frame, g.buf, g.mcp, g.yt, g.caps, g.st, g.sc, g.vcpu, g.flags⟩⟩
    · have o := R.obj p
      rw [faultClrA_ne h] at o
      exact Or.inl o

theorem IpcKeepNA.ofClr {σ σ' : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (K : IpcKeepA (faultClrA σ t x) σ') : IpcKeepNA σ σ' := by
  refine ⟨fun p y h => ?_, fun p y k h => ?_, fun p y k h => ?_⟩
  · have e : ∃ y', (faultClrA σ t x).kheap p = some (.tcb y') ∧ y'.tcbIpcframe = y.tcbIpcframe ∧
        y'.tcbIpcBuffer = y.tcbIpcBuffer ∧ y'.tcbMcpriority = y.tcbMcpriority ∧ y'.tcbYieldTo = y.tcbYieldTo ∧
        y'.tcbFlags = y.tcbFlags := by
      by_cases hp : p = t
      · subst hp
        rw [hk] at h
        cases h
        exact ⟨_, faultClrA_at, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨y, by rw [faultClrA_ne hp]; exact h, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨y', e', f1, f2, f3, f4, f5⟩ := e
    obtain ⟨z, hz, -, a1, a2, a3, a4, a5⟩ := K.tcb p y' e'
    exact ⟨z, hz, trivial, a1.trans f1, a2.trans f2, a3.trans f3, a4.trans f4, a5.trans f5⟩
  · obtain ⟨y', k', hy, e⟩ := K.scF p y k ((faultClrA_sc hk).2 h)
    exact ⟨y', k', hy, e⟩
  · obtain ⟨y0, k0, hy, e⟩ := K.scB p y k h
    exact ⟨y0, k0, (faultClrA_sc hk).1 hy, e⟩

theorem IdleNoFaultA.ofClr {m : McState} {σ σ' : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (K : IpcKeepA (faultClrA σ t x) σ') (hI : IdleNoFaultA m σ)
    (hne : ∀ c < fl4A64Platform.numNodes, m.idleThreadOf c ≠ t) : IdleNoFaultA m σ' := fun c hc => by
  obtain ⟨y, hy, hf⟩ := hI c hc
  obtain ⟨z, hz, e, -⟩ := K.tcb _ y (by rw [faultClrA_ne (hne c hc)]; exact hy)
  exact ⟨z, hz, e.trans hf⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {A : Type} {AR' : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
  {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s s' : S} {a : A}
  {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {i : Fl4SpecA64.ObjRef}
  {M Nq : Fl4SpecA64.ObjRef → Prop} {don : Bool}

variable (J : JStage3A st AR' Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

/-- **`RunVcpuInv`** across the send: the movers run no VCPU. -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.runVcpu_ipcRXA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b)) (K : SIKXA i M Nq don σ σ')
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (hMv : ∀ t ∈ Z.T, M (specPtr t) → L.mem s (Fl4ProofsA64.P1.stA t) ≠ sched.TS_RUNNING_VM) :
    RunVcpuInv st Z.T s' := fun t ht h0 => by
  have e : L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) :=
    J.tcbKept_ipcA w (K := 3672#u64) ht (by simp) (by simp) (by unfold TWOffN; simp) (by simp)
  rw [e] at h0
  by_cases hM : M (specPtr t)
  · exact absurd (J.runVcpu.zero ht (hMv t ht hM)) h0
  · rw [J.stKept_ipcXA K E' ht hM]; exact J.runVcpu t ht h0

/-- **`NtfnStateRel` at the new state** (module docstring): `hMs` the movers wait on no notification before, `hMs'`
nor after. -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.ntfn_ipcMRXA (w : WritesIn st s s' (fun b => IpcFpA st Z E Rp Bf m σ s b ∨ RepWA Rp b)) (K : SIKXA i M Nq don σ σ')
    (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ') (wk : NtfnWaitKeepMA M Z.T N (L.mem s) (L.mem s'))
    (hMs : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ.kheap (specPtr t) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p)
    (hMs' : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ'.kheap (specPtr t) = some (.tcb x) →
      ∀ p, x.tcbState ≠ .blockedOnNotification p) :
    NtfnStateRel N Z.T (L.mem s') σ' := by
  have hP := J.iplaced
  have nw : ∀ q ∈ N, ∀ O : U64, O.val < 40 → O.val % 8 = 0 → L.mem s' (wa q O) = L.mem s (wa q O) := by
    intro q hq O h1 h2
    have hna := hP.n.ntfn q hq
    have hv : (wa q O).val = q.val + O.val := Notif.nfield_val hna (by omega)
    refine w.mem_eq (Notif.nfield_aligned hna (by omega) h2) ?_
    have hw : IpcObjWA N E Rp (wa q O) := Or.inl ⟨q, hq, by omega, by omega⟩
    rintro ((c | c) | ⟨r, hr, c⟩)
    · exact nw_not_efoot hP hq (by omega) (by omega) c.foot
    · exact J.ipc_offMwrA hw c
    · have hqH : H q = some .ntfn := J.utIpc.ntfn q hq
      have hrH : H r = some .reply := J.utIpc.reply r hr
      have := J.sys.ent.heap.disj q _ r _ hqH hrH (fun e => by rw [e, hrH] at hqH; cases hqH)
      have hv : (wa q O).val = q.val + O.val := Notif.nfield_val hna (by omega)
      simp only [HKind.bits] at this
      omega
  refine ⟨fun q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨x, hx, hr⟩ := J.ntfn.ntfn q hq
    refine ⟨x, K.ntfnF hx, hr.frame ?_ fun y _ hm => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Notif.epHeadA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.epTSA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nBadgeA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nBoundA_eq]; exact nw q hq _ (by simp) (by simp)
      · rw [Notif.nScA_eq]; exact nw q hq _ (by simp) (by simp)
    · obtain ⟨hyT, hy6, hyb⟩ := hr.obj.blocked hm
      have hM : ¬ M (specPtr y) := fun c => by
        obtain ⟨z, hz, rz⟩ := J.ntfn.tcb y hyT
        have h6 := rz.st
        rw [hy6] at h6
        cases hs : z.tcbState with
        | blockedOnNotification p => exact hMs y hyT c z hz p hs
        | ext e => rw [hs] at h6; cases e <;> simp [tsCode] at h6
        | _ => rw [hs] at h6; simp [tsCode] at h6
      obtain ⟨k1, k2, k3⟩ := wk y hyT hM (by rw [hyb]; exact hq)
      exact ⟨J.stKept_ipcXA K E' hyT hM, k1, k2, k3⟩
  · obtain ⟨x, hx, r⟩ := J.ntfn.tcb t ht
    obtain ⟨y, hy, r'⟩ := E'.tcb t ht
    refine ⟨y, hy, ⟨r'.st, fun p hp => ?_, ?_, r'.prio⟩⟩
    · have hM : ¬ M (specPtr t) := fun c => hMs' t ht c y hy p hp
      obtain ⟨y', hy', g⟩ := K.tcbF hx
      rw [hy] at hy'
      cases hy'
      have hs : x.tcbState = .blockedOnNotification p := by
        rw [← g.st.resolve_right fun c => hM c.1]; exact hp
      have hb := r.blk p hs
      have hN : L.mem s (Notif.tBlockA t) ∈ N := (J.blkQ.ntfn t ht x hx p hs).1
      rw [(wk t ht hM hN).1]; exact hb
    · rw [badgeRegA_eq_regA]
      exact r'.regs _

/-- **`BlkQueuedA` at the new state**: the movers end blocked on neither an endpoint nor a notification. -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.blkQ_ipcMXA (K : SIKXA i M Nq don σ σ') (E' : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (wk : NtfnWaitKeepMA M Z.T N (L.mem s) (L.mem s'))
    (hMs' : ∀ t ∈ Z.T, M (specPtr t) → ∀ x, σ'.kheap (specPtr t) = some (.tcb x) →
      Fl4SpecA64.epBlocked x.tcbState = none ∧ ∀ p, x.tcbState ≠ .blockedOnNotification p) :
    BlkQueuedA Z.T E N (L.mem s') σ' := by
  have kept : ∀ t ∈ Z.T, ∀ y, σ'.kheap (specPtr t) = some (.tcb y) → ¬ M (specPtr t) →
      ∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbState = y.tcbState := fun t _ y hy hM => by
    obtain ⟨x, hx, g⟩ := K.tcbB hy
    exact ⟨x, hx, (g.st.resolve_right fun c => hM c.1).symm⟩
  refine ⟨fun t ht y hy e hb => ?_, fun t ht y hy p hp => ?_⟩
  · have hM : ¬ M (specPtr t) := fun c => by rw [(hMs' t ht c y hy).1] at hb; cases hb
    obtain ⟨x, hx, es⟩ := kept t ht y hy hM
    obtain ⟨hE, z, hz, hm⟩ := J.blkQ.ep t ht x hx e (es ▸ hb)
    obtain ⟨z', hz', hq⟩ := K.epF hz
    obtain ⟨x1, hx1, r⟩ := J.ep.tcb t ht
    obtain ⟨y1, hy1, r'⟩ := E'.tcb t ht
    rw [hx] at hx1; cases hx1
    rw [hy] at hy1; cases hy1
    have eq : L.mem s' (Notif.tBlockA t) = L.mem s (Notif.tBlockA t) :=
      specPtr_inj ((r'.blk e hb).trans (r.blk e (es ▸ hb)).symm)
    exact ⟨by rw [eq]; exact hE, z', hz', hq _ hm hM⟩
  · have hM : ¬ M (specPtr t) := fun c => (hMs' t ht c y hy).2 p hp
    obtain ⟨x, hx, es⟩ := kept t ht y hy hM
    obtain ⟨hN, z, q, hz, ho, hm⟩ := J.blkQ.ntfn t ht x hx p (es.trans hp)
    exact ⟨by rw [(wk t ht hM hN).1]; exact hN, z, q, K.ntfnF hz, ho, hm⟩

/-- **`NtfnWaitKeepMA`** from the fault Reply's narrow write set (the caller's block word and `Ep` links are not
written for another thread; module docstring). -/
theorem _root_.Fl4ProofsA64.P3.JStage3A.ntfnWait_replyFA {r t : U64} (hr : r ∈ Rp) (ht : t ∈ Z.T)
    (w : WritesIn st s s' (ReplyNwFA (st := st) Z m σ s Rp r t Bf)) :
    NtfnWaitKeepMA (fun o => o = specPtr t) Z.T N (L.mem s) (L.mem s') := by
  intro y hy hM hN
  have hP := J.iplaced
  have hya := hP.e.tcb y hy
  have hfy := hya.fits
  have hyt : y ≠ t := fun c => hM (by rw [c])
  have apart : t.val + 4096 ≤ y.val ∨ y.val + 4096 ≤ t.val := by
    have := J.sr.place.apart t y .tcb .tcb ((J.sr.thT t).2 ht) ((J.sr.thT y).2 hy) hyt.symm
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    omega
  have key : ∀ (K : U64) (b : U64), (K.val = 3336 ∨ K.val = 3496 ∨ K.val = 3504) → b = wa y K → Aligned b →
      L.mem s' b = L.mem s b := by
    intro K b hK hb hal
    have hbv : b.val = y.val + K.val := by rw [hb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    refine w.mem_eq hal ?_
    rintro (((c | c | c | c) | c | c) | c)
    · obtain ⟨q, hq, c⟩ := c
      have h1 := hP.e.rt q hq y hy
      have h2 := replyNextPlaceA (Z := Z) hP.e hq
      have h3 := replyPrevPlaceA (Z := Z) hP.e hq
      rcases c with c | c <;> rw [c] at hbv <;> omega
    · have h1 := hP.e.rt r hr y hy
      have h2 : b.val = r.val := by rw [c, Endp.rTcbA_val]
      omega
    · have h1 : b.val = t.val + 3328 := by rw [c]; exact Endp.val_st (hP.e.tcb t ht)
      omega
    · rw [hb] at c
      exact J.tcbWord_offMwrA hy (by omega) (by omega) c
    · obtain ⟨i, c⟩ := c
      have h1 := regIdxA_lt i
      rw [Endp.regA_val (hP.e.tcb t ht) h1] at c
      omega
    · have := hP.e.bt _ c y hy; omega
    · have h1 : b.val = t.val + 3376 := by
        rw [c]; exact field_val (hP.e.tcb t ht) (K := 3376#u64) (by simp)
      omega
  refine ⟨?_, ?_, ?_⟩
  · exact key 3336#u64 _ (by simp) (by unfold Notif.tBlockA; rfl) (Endp.a_blk hya).1
  · exact key 3504#u64 _ (by simp) (by rw [prevEp_eq]) (Endp.a_prev hya).1
  · exact key 3496#u64 _ (by simp) (by rw [nextEp_eq]) (Endp.a_next hya).1

end

end

end Fl4ProofsA64.P3.Sched
