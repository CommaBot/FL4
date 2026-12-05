/-
P3 (AArch64, delete hooks W3 Reply): **the record across the final Reply finaliser, receive arm** (`cancel_ipc` of a
thread blocked on receive with this reply object).

The receiver is in its endpoint's spec queue by the record's `blkQ`.

New module.
-/
import Fl4ProofsA64.P3.Stage3BA
import Fl4ProofsA64.P3.Stage3QKeepPresA
import Fl4ProofsA64.P3.ReplyCancelFootA
import Fl4ProofsA64.P3.Stage3CancelFootA
import Fl4ProofsA64.P3.ReplyCallerA
import Fl4ProofsA64.P3.DelEpHookA
import Fl4ProofsA64.P3.CancelSchedA
import Fl4ProofsA64.P3.DelBlkKeepA
import Fl4ProofsA64.P3.Stage3CancelRecvPInvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`BlkOK` after `cancel_ipc` of a receiver** (the receive arm of A64 P1's `fin_reply.blk`, which needs no
`RunVcpuInv`). -/
theorem JStage3BA.cancelRecv_blkA {ar : machine.Arch A}
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {i : U64} (hiT : i ∈ H.tcbs) (hrecv : L.mem s (Fl4ProofsA64.P1.stA i) = sched.TS_BLOCKED_ON_RECV) :
    ipc.cancel_ipc st ar s a i ⦃ r =>
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, -, hS, hSg⟩ := J.blkA
  have hX := J.blkA.2.2.1
  refine WP.spec_mono (WP.spec_and (ipc.cancel_ipc.all s a i Q R h0 hiT hB hX hSg.sub)
    (Fl4ProofsA64.P1.K7.ipc.cancel_ipc.kw7 s a i h0 hiT hX.1 hSg.sub (fun hs => by
      obtain ⟨h1, h2⟩ := hX.2.1.reply i hiT hs
      exact ⟨h1, h2, hX.2.1.next _ h1, hX.2.1.prev _ h1⟩) (fun hs h0' => (hX.2.1.recv i hiT hs h0').1))) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, hB1, hX1, -, -, -, k1, -⟩, f1⟩
  exact ⟨⟨Q, R, h1⟩, hB1, hX1, hS.keepT hX k1,
    ⟨hSg.sub, fun b hb => by rw [k1.ksb]; exact hSg.ks b hb, fun o h1' h2' => by rw [k1.ksb]; exact hSg.ksΩ o h1' h2'⟩⟩

/-- `JStage3BA.cancelRecv_blkA` at `JStage3TA`. -/
theorem JStage3TA.cancelRecv_blkA {ar : machine.Arch A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {i : U64} (hiT : i ∈ H.tcbs) (hrecv : L.mem s (Fl4ProofsA64.P1.stA i) = sched.TS_BLOCKED_ON_RECV) :
    ipc.cancel_ipc st ar s a i ⦃ r =>
      BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ⦄ :=
  J.toBA.cancelRecv_blkA hiT hrecv

/-- A TCB word at an offset the receive arm does not write. -/
theorem JStage3BA.tcbWord_offRecvA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {e : U64} (he : e ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {tc t K : U64} (htc : tc ∈ Z.T) (ht : t ∈ Z.T)
    (hK : K.val < 4096)
    (h7 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
      K.val ≠ 3592) (hf : K.val ≠ 3376) :
    ¬ (wa t K = tFaultA tc ∨ EpSigWA Rp Q e (wa t K) ∨ MWrA (st := st) Z m σ s (wa t K)) := by
  rintro (h | h)
  swap
  · exact J.tcbWord_offEpA he hQ ht hK h7 h
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have h' := congrArg (fun w : U64 => w.val) h
  simp only [hv, val_fault (J.iplaced.e.tcb tc htc)] at h'
  by_cases ett : t = tc
  · subst ett; omega
  · have := tcb_disj J.iplaced.e ht htc (Ne.symm ett)
    omega

/-- `JStage3BA.tcbWord_offRecvA` at `JStage3TA`. -/
theorem JStage3TA.tcbWord_offRecvA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {e : U64} (he : e ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {tc t K : U64} (htc : tc ∈ Z.T) (ht : t ∈ Z.T)
    (hK : K.val < 4096)
    (h7 : K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
      K.val ≠ 3592) (hf : K.val ≠ 3376) :
    ¬ (wa t K = tFaultA tc ∨ EpSigWA Rp Q e (wa t K) ∨ MWrA (st := st) Z m σ s (wa t K)) :=
  J.toBA.tcbWord_offRecvA he hQ htc ht hK h7 hf

/-- The receive arm's write set is a scheduler / IPC-object write set. -/
theorem JStage3BA.recvW_stepNA
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {e : U64} (he : e ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {t b : U64} (ht : t ∈ Z.T)
    (h : b = tFaultA t ∨ EpSigWA Rp Q e b ∨ MWrA (st := st) Z m σ s b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b := by
  rcases h with h | h
  swap
  · exact J.epW_stepNA he hQ h
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : ∀ K : U64, K.val < 4096 → (wa t K).val = t.val + K.val := fun K hK => by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have eb : b = wa t 3376#u64 := h
  have e1 := hv 3376#u64 (by simp)
  have o3376 : (3376#u64 : U64).val = 3376 := by simp
  refine Or.inl (Or.inr ⟨t, ht, ?_⟩)
  rw [eb]
  refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun w : U64 => w.val) h
    simp only [e1, hv 3664#u64 (by simp)] at this
    simp at this
  · unfold runVcpuA at h
    have := congrArg (fun w : U64 => w.val) h
    simp only [e1, hv 3672#u64 (by simp)] at this
    simp at this

/-- `JStage3BA.recvW_stepNA` at `JStage3TA`. -/
theorem JStage3TA.recvW_stepNA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {e : U64} (he : e ∈ E) {Q : Set U64} (hQ : Q ⊆ Z.T) {t b : U64} (ht : t ∈ Z.T)
    (h : b = tFaultA t ∨ EpSigWA Rp Q e b ∨ MWrA (st := st) Z m σ s b) :
    SchedStepNWA (st := st) N E Rp Z m σ s b :=
  J.toBA.recvW_stepNA he hQ ht h

set_option maxHeartbeats 2000000 in
/-- **The record across the final Reply finaliser, receive arm** with the write set,
the TCB frames and the spec facts a following wake needs. -/
theorem JStage3BA.replyRecv_recFA [J7PpKA st J7] {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (h7 : ∀ (Q : U64 → U64 → List U64) (R : U64 → List U64) (s : S) (σ : Fl4SpecA64.State Unit),
      J7 Z H OS s σ m → J7 { Z with Q := Q, R := R } H OS s σ m)
    {p : U64} (hH : H p = some .reply) (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64)
    (hrecv : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a (L.mem s (Endp.rTcbA p)) ⦃ r =>
      r.2 = a ∧ ∃ σ' Q R,
        cancelIpc (Z := Unit) (specPtr (L.mem s (Endp.rTcbA p))) σ = ({((), σ')}, False) ∧
        JStage3BA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          J7 r.1 a σ' m ∧
        OSKeep st OS s r.1 ∧ L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        L.mem r.1 (Endp.rTcbA p) = 0#u64 ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → K.val ≠ 3376 → L.mem r.1 (wa u K) = L.mem s (wa u K)) ∧
        QKeepA σ σ' ∧
        (∃ x', σ'.kheap (specPtr (L.mem s (Endp.rTcbA p))) = some (.tcb x') ∧ x'.tcbState = .inactive) ∧
        RelIfBound σ' (specPtr (L.mem s (Endp.rTcbA p))) ∧
        (∀ q, q ≠ specPtr (L.mem s (Endp.rTcbA p)) → (∀ z, σ.kheap q ≠ some (.endpoint z)) →
          (∀ y, σ.kheap q ≠ some (.reply y)) → σ'.kheap q = σ.kheap q) ∧
        σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc ∧
        WritesIn st s r.1 (CancelFootA st Rp Z.T s (L.mem s (Endp.rTcbA p))) ⦄ := by
  have rvi : objects.finalise_cap_object st ar s a (.Reply p false) true ⦃ r => RunVcpuInv st H.tcbs r.2.1 ⦄ :=
    Fl4ProofsA64.P1.fin_reply.rvi hA s a p false true J.blkA (show p ∈ H.replies from hH) (J.tcbs ▸ J.runVcpu)
  obtain ⟨t, et⟩ : ∃ t, L.mem s (Endp.rTcbA p) = t := ⟨_, rfl⟩
  have eprog : objects.finalise_cap_object st ar s a (.Reply p false) true = (do
      let (s1, a1) ← ipc.cancel_ipc st ar s a t
      ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)) := by
    have e1 : obj.Reply.tcb st p s = ok t := (eq_of_spec_fd (obj.Reply.tcb.spec (L := L) s p)).trans (congrArg ok et)
    have en : obj.Tcb.is_null t = ok false :=
      (eq_of_spec_fd (obj.Tcb.is_null.spec _)).trans (by rw [← et]; simp [h0])
    have es : obj.Tcb.state st t s = ok sched.TS_BLOCKED_ON_RECV :=
      (eq_of_spec_fd (obj.Tcb.state.spec (L := L) s _)).trans (congrArg ok (et ▸ hrecv))
    have ne : sched.TS_BLOCKED_ON_RECV ≠ sched.TS_BLOCKED_ON_REPLY := by
      unfold sched.TS_BLOCKED_ON_RECV sched.TS_BLOCKED_ON_REPLY; decide
    simp only [objects.finalise_cap_object, ↓reduceIte, e1, en, es, bind_ok, if_neg ne, Bool.false_eq_true]
  rw [eprog] at rvi
  rw [et] at h0 hrecv ⊢
  have hp : p ∈ Rp := J.ipcHeapCov.reply p hH
  have ht : t ∈ Z.T := by rw [← et]; exact (J.replyCallerA hH (by rw [et]; exact h0)).1
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hc := J.curCore_lt hCs
  have hP := J.iplaced
  have hta := hP.e.tcb t ht
  obtain ⟨x, hk, hx⟩ := J.ep.tcb t ht
  have h3 : tsCode x.tcbState = 3 := by
    rw [← hx.st, hrecv]; unfold sched.TS_BLOCKED_ON_RECV; rfl
  obtain ⟨e', ro, d, hs⟩ := tsCode_three h3
  have R := J.blkA.2.2.1.2.1
  have back := R.back p hH (by show L.mem s (Endp.rTcbA p) ≠ 0#u64; rw [et]; exact h0)
  have hip : L.mem s (tReplyA t) = p := by rw [← et]; exact back.2.2.1
  have p0 : p ≠ 0#u64 := back.1
  have ero : ro = some (specPtr p) := by
    rw [← (hx.recv e' ro d hs).1, hip, optRef_ne p0]
  subst ero
  have hb : epBlocked x.tcbState = some e' := by rw [hs]; rfl
  obtain ⟨heE, z, hkz, hq⟩ := J.blkQ.ep t ht x hk e' hb
  obtain ⟨e, ee⟩ : ∃ e, L.mem s (tBlockA t) = e := ⟨_, rfl⟩
  have es : specPtr e = e' := by rw [← ee]; exact hx.blk e' hb
  subst es
  rw [ee] at heE
  obtain ⟨xr, hkr, hrb⟩ := J.ep.reply p hp
  have hback : xr.replyTcb = some (specPtr t) := by rw [hrb, et, optRef_ne h0]
  have hrep : RepOKA σ (specPtr t) := J.repOKA ht
  let Q : Set U64 := {q | q ∈ Z.T ∧ L.mem s (tBlockA q) = e}
  have hQ : Q ⊆ Z.T := fun _ h => h.1
  have htQ : t ∈ Q := ⟨ht, ee⟩
  have ops := J.schedOpsA (ar := ar) hc hmb hmax htu
  have hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ) := cancelScheduleA_of_placement J.ipcPlace
  have rel := cancel_ipc_rel (ar := ar) ops.1 hSched ops.2.2.1 hP s a σ J.ntfn J.ep J.ipcSchedA ht hk
    (fun r h => by rw [hs] at h; cases h)
    (fun e1 h => by
      rw [hb] at h
      cases h
      exact ⟨by rw [ee]; exact heE, z, hkz, hq⟩)
    (fun n' h => by rw [hs] at h; cases h) hrep
  have fp := cancel_ipc_recvF (ar := ar) (Wr := fun _ s b => SKsA (L.ksb s) b) (J.schedOpsEA (ar := ar) hc hmb hmax htu)
    (schedFootE0A_ks (st := st) (Z := Z) (m := m) (κ := κ) (E := E) (R := Rp) (Bf := Bf))
    hP.e s a σ J.ep J.ipcSchedA ht hk heE hkz hq ee hp hkr hs (Q := Q) htQ (fun w hw h => ⟨hw, h⟩)
  obtain ⟨σ', hsp, K, hrn, hinv, hns, hoth, hct, hit, hcs⟩ := cancelRecv_specKA hk hkz hq hkr hback hs
  have of := cancelIpc_of_rel (ar := ar) ops.1 hSched ops.2.2.1 hP s a σ J.ntfn J.ep J.ipcSchedA ht hk
    (by rw [hs]; rfl) hrep (by rw [ee]; exact heE) (fun e1 h => by
      rw [hb] at h
      cases h
      exact ⟨z, hkz, hq⟩)
  have blk := J.cancelRecv_blkA (ar := ar) htH hrecv
  have rv : ipc.cancel_ipc st ar s a t ⦃ r => RunVcpuInv st H.tcbs r.1 ⦄ := by
    obtain ⟨⟨s1, a1⟩, hr, -⟩ := spec_existsA rel
    rw [hr, bind_ok] at rvi
    rw [hr]
    exact (WP.spec_ok _).2 ((WP.spec_ok ((capability.Cap.Null, capability.Cap.Null), s1, a1)).1 rvi)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and blk rv) of) (WP.spec_and rel fp)) ?_
  rintro ⟨s', a'⟩ ⟨⟨⟨blk', rv'⟩, σ3, x3, hsp3, -, -, -, hk3, hin3, hrb3⟩, ⟨ha, σ2, hsp2, ntfn, E', SR'⟩, wF⟩
  dsimp only at blk' rv' ha E' SR' ntfn wF hk3 ⊢
  have e2 : σ2 = σ' := by
    have := hsp2.symm.trans hsp
    simpa using congrArg Prod.fst this
  subst e2
  have e3 : σ3 = σ2 := by
    have := hsp3.symm.trans hsp
    simpa using congrArg Prod.fst this
  rw [e3] at hk3 hrb3
  have F : SchedFrameA σ σ2 :=
    cancelIpc_presA (specPtr t) σ ((), σ2) (by rw [hsp]; exact Set.mem_singleton _)
  -- the spec state after the fault clear
  have hk1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr t) =
      some (.tcb { x with tcbFault := none }) := by rw [updK_kheap, Function.update_self]
  have k1 : ∀ q o, (∀ y, o ≠ .tcb y) → σ.kheap q = some o →
      (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap q = some o := fun q o ho h => by
    have ne : q ≠ specPtr t := fun e0 => by rw [e0, hk] at h; cases h; exact ho x rfl
    rw [updK_kheap, Function.update_of_ne ne]; exact h
  have k1b : ∀ q o, (∀ y, o ≠ .tcb y) →
      (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap q = some o → σ.kheap q = some o :=
    fun q o ho h => by
      have ne : q ≠ specPtr t := fun e0 => by rw [e0, hk1] at h; cases h; exact ho _ rfl
      rw [updK_kheap, Function.update_of_ne ne] at h; exact h
  have k1t : ∀ q y, σ.kheap q = some (.tcb y) → ∃ y1,
      (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap q = some (.tcb y1) ∧
      y1.tcbMcpriority = y.tcbMcpriority ∧ y1.tcbYieldTo = y.tcbYieldTo ∧ y1.tcbIpcframe = y.tcbIpcframe ∧
      y1.tcbIpcBuffer = y.tcbIpcBuffer ∧ (y.tcbFault = none → y1.tcbFault = none) ∧
      y1.tcbFlags = y.tcbFlags := fun q y h => by
    by_cases e0 : q = specPtr t
    · have ey : y = x := by
        rw [e0, hk] at h
        exact (KernelObject.tcb.inj (Option.some.inj h)).symm
      rw [ey]
      exact ⟨{ x with tcbFault := none }, by rw [e0]; exact hk1, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    · exact ⟨y, by rw [updK_kheap, Function.update_of_ne e0]; exact h, rfl, rfl, rfl, rfl, id, rfl⟩
  have TK : ∀ q y, σ.kheap q = some (.tcb y) → ∃ y2, σ2.kheap q = some (.tcb y2) ∧
      y2.tcbIpcframe = y.tcbIpcframe ∧ y2.tcbIpcBuffer = y.tcbIpcBuffer ∧
      (y.tcbFault = none → y2.tcbFault = none) := fun q y h => by
    obtain ⟨y1, h1, -, -, f, b, g, -⟩ := k1t q y h
    obtain ⟨y2, h2, k⟩ := K.tcb h1
    exact ⟨y2, h2, k.frame.trans f, k.buf.trans b, fun e0 => k.fault.trans (g e0)⟩
  have wC : WritesIn st s s' (CancelFootA st Rp Z.T s t) := by
    refine wF.mono fun b h => ?_
    rcases h with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      rw [ee]
      exact h
    · exact Or.inr (Or.inr h)
  have wE : WritesIn st s s' (fun b => b = tFaultA t ∨ EpSigWA Rp Q e b ∨ MWrA (st := st) Z m σ s b) :=
    wF.mono fun b h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    wE.mono fun _ h => J.recvW_stepNA heE hQ ht h
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
        K.val ≠ 3592) → K.val ≠ 3376 → L.mem s' (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 h4 =>
    wE.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2) (J.tcbWord_offRecvA heE hQ ht hu h1 h3 h4)
  obtain ⟨Q', R', H3⟩ := SR'
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q' R' := by
    obtain ⟨Q0, R0, h0'⟩ := blk'.1
    exact SchedQueuesInv.reQA h0' (by rw [J.tcbs]; exact H3.core)
  have kb : L.ksb s' = L.ksb s := w.1
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0' := J.poolOff i
    rw [vspace.asid_table.eq] at h0' ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e0 : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e0]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0' hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ2 (scNameA m) stack := by
    have R1 : ReplyStackRelA (L.mem s) Rp Z.C (updK σ (specPtr t) (.tcb { x with tcbFault := none }))
        (scNameA m) stack :=
      J.reply.frame (fun _ _ => ⟨rfl, rfl⟩)
        (fun _ _ y k h => ⟨y, k, k1 _ _ (fun _ e0 => by cases e0) h, rfl⟩)
        (fun _ _ y h => ⟨y, k1b _ _ (fun _ e0 => by cases e0) h, rfl⟩)
    refine R1.epFr K fun r hr => ?_
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
    have one : ∀ o : U64, 8 ≤ o.val → o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
      intro o o0 o1 o2
      have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine wE.mem_eq ?_ ?_
      · show (wa r o).val % 8 = 0
        omega
      rintro (h | h)
      · have h' := congrArg (fun w : U64 => w.val) h
        simp only [v, val_fault hta] at h'
        have := hP.e.rt r hr t ht
        omega
      · exact J.reply_offEpA heE hQ hr (by omega) (by omega) h
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega) (by omega), one _ (by omega) (by omega) (by omega)⟩
  have mcp : McpRelA Z.T m (L.mem s') σ2 := by
    have M1 : McpRelA Z.T m (L.mem s) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) := fun u hu => by
      obtain ⟨y, hy, e0, hf⟩ := J.mcp u hu
      obtain ⟨y1, h1, m1, -, -, -, -, fl⟩ := k1t _ _ hy
      exact ⟨y1, h1, by rw [m1]; exact e0, fun g => (hf g).keep rfl fl⟩
    exact M1.epFr K fun u hu => ⟨tw u hu 3440#u64 (by simp) (by simp) (by simp) (by simp),
      tw u hu 3456#u64 (by simp) (by simp) (by simp) (by simp)⟩
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ2 := by
    have Y1 : YieldRelA Z.T Z.C m (L.mem s) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) := by
      refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k hy q hq' => ?_⟩
      · obtain ⟨y, hy, e0⟩ := J.yieldRel.tcb u hu
        obtain ⟨y1, h1, -, m1, -⟩ := k1t _ _ hy
        exact ⟨y1, h1, by rw [m1]; exact e0⟩
      · obtain ⟨hcc, y, k, hy, e0⟩ := J.yieldRel.toSc u hu h
        exact ⟨hcc, y, k, k1 _ _ (fun _ e1 => by cases e1) hy, e0⟩
      · exact J.yieldRel.frm c hcc y k (k1b _ _ (fun _ e1 => by cases e1) hy) q hq'
    exact Y1.epFr K fun u hu => tw u hu 3472#u64 (by simp) (by simp) (by simp) (by simp)
  have buf : BufCover st Z.T Bf s' σ2 :=
    J.bufCover_wA wE (fun u hu K hK => J.tcbWord_offRecvA heE hQ ht hu (by omega) (by omega) (by omega))
      (fun q y h => by
        obtain ⟨y2, hy, b, c, -⟩ := TK q y h
        exact ⟨y2, hy, b, c⟩)
  have bufAl : UtBufAlA Z.T σ2 := fun u hu y hy => by
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
    obtain ⟨y', hy', -, e0, -⟩ := TK _ _ hx0
    rw [hy] at hy'; cases hy'
    rw [e0]; exact J.bufAl u hu x0 hx0
  have idle : IdleNoFaultA m σ2 := fun c hc' => by
    obtain ⟨x0, hx0, hf⟩ := J.idleNoFault c hc'
    obtain ⟨y, hy, -, -, g⟩ := TK _ _ hx0
    exact ⟨y, hy, g hf⟩
  have scCov : ScCovA Z.C m σ2 := fun q y k h => by
    obtain ⟨y', hy⟩ := F.2.1 q y k h
    exact J.scCov q y' k hy
  have inv : SPairA σ2 m n := SPairA.cancelRecv ⟨J.sinv, J.sidle⟩ hk hs hkz hq hrep
    (by rw [hsp]; exact Set.mem_singleton _)
  have hvr : ∀ sc ∈ Z.C, ∀ q ∈ stack sc, RBlk st s' q := by
    refine J.vr_specA blk' (fun _ _ h => h) (fun sc _ q _ c _ _ x2 o hx2 hs2 => ?_) E'
      (fun c hc => tw c hc 3360#u64 (by simp) (by simp) (by simp) (by simp))
    have ne : specPtr c ≠ specPtr t := fun e0 => by
      rw [e0, hk] at hx2
      rw [← KernelObject.tcb.inj (Option.some.inj hx2), hs] at hs2
      cases hs2
    have h1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr c) = some (.tcb x2) := by
      rw [updK_kheap, Function.update_of_ne ne]; exact hx2
    obtain ⟨y, hy, k⟩ := K.tcb h1
    refine ⟨y, hy, ?_⟩
    rcases k.st with e | ⟨⟨-, nr⟩, -⟩
    · exact e
    · exact absurd hs2 (nr o)
  have j := J.j57_stepNWA w σ2
  have bq : BlkQueuedA Z.T E N (L.mem s') σ2 := by
    obtain ⟨M, dq⟩ := cancelIpc_recv_blkA hk hkz hq hs (σ' := σ2) (by rw [hsp]; exact Set.mem_singleton _)
    refine J.blkQ.finA M (fun u hu => ?_) (fun u hu => ?_) (fun y hy r hr => ?_) (fun y q hn => ?_)
    · obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
      exact ⟨x0, hx0⟩
    · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp) (by simp)
    · rw [hkz] at hy; cases hy; exact dq r hr
    · rw [hkz] at hn; cases hn
  have J' := JStage3BA.of_schedWrN (blkQ := bq) J (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s')
    (a' := a) (σ' := σ2) w F.1 F.2.1
    (Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) (by rw [hsp]; exact Set.mem_singleton _)) F.2.2 J.j.1.ar (fun _ _ => rfl) bufAl (J.ent_stepNWA w blk') sq poolOff H3
    scCov E' ntfn reply buf idle mcp yr inv.sinv inv.sidle (J.tcbs ▸ rv') hvr j.1 (h7 Q' R' _ _ j.2)
  have hz : L.mem s' (Endp.rTcbA p) = 0#u64 := by
    obtain ⟨xr', hkr', hrb'⟩ := E'.reply p hp
    obtain ⟨y2, hy2⟩ : ∃ y : Fl4SpecA64.Reply, y.replyTcb = none ∧ σ2.kheap (specPtr p) = some (.reply y) :=
      ⟨_, rfl, hrn⟩
    rw [hy2.2] at hkr'
    cases hkr'
    rw [hy2.1] at hrb'
    by_contra hne
    rw [optRef_ne hne] at hrb'
    cases hrb'
  exact ⟨ha, σ2, Q', R', hsp, ha ▸ J', J.sigW_osKeepA w, kb, w.2.1, F,
    fun u hu => tw u hu 3664#u64 (by simp) (by simp) (by simp) (by simp), hz, ⟨Q', R', H3⟩, w, tw,
    Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) (by rw [hsp]; exact Set.mem_singleton _),
    ⟨x3, hk3, hin3⟩, hrb3,
    fun q q1 q2 q3 => hoth q q1 (fun c => q2 z (c ▸ hkz)) (fun c => q3 xr (c ▸ hkr)), hct, hit, hcs, wC⟩

/-- `cancel_ipc` of a receiver starts no switch and keeps `SActA`. -/
theorem JStage3TA.cancelRecv_noSwA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {e : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e ro d)
    {σ' : Fl4SpecA64.State Unit} (h : ((), σ') ∈ (cancelIpc (Z := Unit) (specPtr t) σ).1) :
    (∀ u, σ'.schedulerAction ≠ .switchThread u) ∧ SActA σ' := by
  have hb : epBlocked x.tcbState = some e := by rw [hs]; rfl
  obtain ⟨-, z, hkz, hq⟩ := J.blkQ.ep t ht x hk e hb
  have I := cancelIpc_invA (m := m) (n := n) ⟨J.sinv, J.sidle, J.sact⟩ J.noSwitch hk
    (fun e1 c => by rw [hb] at c; cases c; exact ⟨z, hkz, hq⟩) (fun n' c => by rw [hs] at c; cases c)
    (J.repOKA ht) (r := ((), σ')) h
  exact ⟨I.2, I.1.sact⟩

set_option maxHeartbeats 2000000 in
/-- `JStage3BA.replyRecv_recFA` at `JStage3TA` (no switch is started). **Receive arm** with the write set,
the TCB frames and the spec facts a following wake needs. -/
theorem JStage3TA.replyRecv_recFA [J7PpKA st J7] {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (h7 : ∀ (Q : U64 → U64 → List U64) (R : U64 → List U64) (s : S) (σ : Fl4SpecA64.State Unit),
      J7 Z H OS s σ m → J7 { Z with Q := Q, R := R } H OS s σ m)
    {p : U64} (hH : H p = some .reply) (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64)
    (hrecv : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a (L.mem s (Endp.rTcbA p)) ⦃ r =>
      r.2 = a ∧ ∃ σ' Q R,
        cancelIpc (Z := Unit) (specPtr (L.mem s (Endp.rTcbA p))) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          J7 r.1 a σ' m ∧
        OSKeep st OS s r.1 ∧ L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        L.mem r.1 (Endp.rTcbA p) = 0#u64 ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → K.val ≠ 3376 → L.mem r.1 (wa u K) = L.mem s (wa u K)) ∧
        QKeepA σ σ' ∧
        (∃ x', σ'.kheap (specPtr (L.mem s (Endp.rTcbA p))) = some (.tcb x') ∧ x'.tcbState = .inactive) ∧
        RelIfBound σ' (specPtr (L.mem s (Endp.rTcbA p))) ∧
        (∀ q, q ≠ specPtr (L.mem s (Endp.rTcbA p)) → (∀ z, σ.kheap q ≠ some (.endpoint z)) →
          (∀ y, σ.kheap q ≠ some (.reply y)) → σ'.kheap q = σ.kheap q) ∧
        σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc ∧
        WritesIn st s r.1 (CancelFootA st Rp Z.T s (L.mem s (Endp.rTcbA p))) ⦄ := by
  have ht : L.mem s (Endp.rTcbA p) ∈ Z.T := (J.replyCallerA hH h0).1
  refine WP.spec_mono (J.toBA.replyRecv_recFA (ar := ar) hA h7 hH h0 hrecv hCs hmb hmax htu) ?_
  rintro r ⟨ha, σ', Q, R, h1, h2, rest⟩
  obtain ⟨x, hk, hx⟩ := J.ep.tcb _ ht
  have h3 : tsCode x.tcbState = 3 := by
    rw [← hx.st, hrecv]; unfold sched.TS_BLOCKED_ON_RECV; rfl
  obtain ⟨e', ro, d, hs⟩ := tsCode_three h3
  have N := J.cancelRecv_noSwA ht hk hs (σ' := σ') (by rw [h1]; exact Set.mem_singleton _)
  exact ⟨ha, σ', Q, R, h1, h2.toTA N.1 N.2, rest⟩

set_option maxHeartbeats 1000000 in
/-- **The record across the final Reply finaliser, receive arm** (module docstring). -/
theorem JStage3TA.replyRecv_recA {ar : machine.Arch A} {ipa : U64} (hA : P0.ArchTotal ar)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7LA st (J7R2A st ar ipa)) s a σ m)
    {p : U64} (hH : H p = some .reply) (h0 : L.mem s (Endp.rTcbA p) ≠ 0#u64)
    (hrecv : L.mem s (Fl4ProofsA64.P1.stA (L.mem s (Endp.rTcbA p))) = sched.TS_BLOCKED_ON_RECV)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a (L.mem s (Endp.rTcbA p)) ⦃ r =>
      r.2 = a ∧ ∃ σ' Q R,
        cancelIpc (Z := Unit) (specPtr (L.mem s (Endp.rTcbA p))) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7LA st (J7R2A st ar ipa)) r.1 a σ' m ∧
        OSKeep st OS s r.1 ∧ L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧ SchedFrameA σ σ' ∧
        (∀ t ∈ Z.T, L.mem r.1 (wa t 3664#u64) = L.mem s (wa t 3664#u64)) ∧
        L.mem r.1 (Endp.rTcbA p) = 0#u64 ∧
        Std6KeepA st Z H OS Bf s σ r.1 σ' ⦄ := by
  refine WP.spec_mono (J.replyRecv_recFA (ar := ar) hA (fun _ _ _ _ h => h) hH h0 hrecv hCs hmb hmax htu) ?_
  rintro r ⟨ha, σ', Q, R, h1, h2, h3, h4, h5, h6, h7, h8, -, w, -⟩
  exact ⟨ha, σ', Q, R, h1, h2, h3, h4, h5, h6, h7, h8, fun {_} sub h => Std6GA.schedStepA J h sub w h3 h6⟩

end

end

end Fl4ProofsA64.P3
