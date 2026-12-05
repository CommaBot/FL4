/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **Notification send to an idle notification whose bound TCB is blocked on a
receive, with or without a reply object, at the record**.

* `JStage3TA.cancelRecvNR_recA`: the record across `cancel_ipc` of that receiver (twin of
  `JStage3TA.replyRecv_recA`), with the write set and the frames the wake needs.
* `JStage3TA.cancelRecvAny_recA`: both receivers (the reply case is `JStage3TA.replyRecv_recFA`).
* `JStage3A.sigBoundRecv_stepA`: the whole `send_signal` arm (cancel, then the wake chain of
  `P3/Stage3SigWakeRecA`).
* `JSyscallA.signalBoundRecvA`: the arm at a syscall entry.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SigWakeRecA
import Fl4ProofsA64.P3.Stage3SigBoundCancelA
import Fl4ProofsA64.P3.Stage3TcbResumeSpecA
import Fl4ProofsA64.P3.SendSignalDetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **The record across `cancel_ipc` of a receiver without a reply object** (module docstring). -/
theorem JStage3BA.cancelRecvNR_recA {ar : machine.Arch A}
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {e' : ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e' none d)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a t ⦃ r =>
      r.2 = a ∧ ∃ σ' x' Q R,
        cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        JStage3BA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 a σ' m ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → K.val ≠ 3376 → L.mem r.1 (wa u K) = L.mem s (wa u K)) ∧
        SchedFrameA σ σ' ∧ QKeepA σ σ' ∧ σ'.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = .inactive ∧
        RelIfBound σ' (specPtr t) ∧
        EpSpecKeepA (updK σ (specPtr t) (.tcb { x with tcbFault := none })) σ' ∧
        (∀ q, q ≠ specPtr t → (∀ z, σ.kheap q ≠ some (.endpoint z)) → σ'.kheap q = σ.kheap q) ∧
        σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc ∧
        WritesIn st s r.1 (CancelFootA st Rp Z.T s t) ⦄ := by
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hc := J.curCore_lt hCs
  have hP := J.iplaced
  have hta := hP.e.tcb t ht
  have hx := J.ep.at_tcb ht hk
  have hrecv : L.mem s (Fl4ProofsA64.P1.stA t) = sched.TS_BLOCKED_ON_RECV := by
    refine UScalar.eq_of_val_eq ?_
    have := hx.st
    rw [hs] at this
    exact this.trans (by unfold sched.TS_BLOCKED_ON_RECV; rfl)
  have h3 : tsCode x.tcbState = 3 := by rw [hs]; rfl
  have hb : epBlocked x.tcbState = some e' := by rw [hs]; rfl
  obtain ⟨heE, z, hkz, hq⟩ := J.blkQ.ep t ht x hk e' hb
  obtain ⟨e, ee⟩ : ∃ e, L.mem s (tBlockA t) = e := ⟨_, rfl⟩
  have es : specPtr e = e' := by rw [← ee]; exact hx.blk e' hb
  subst es
  rw [ee] at heE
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
  have fp := cancel_ipc_recvNRF (ar := ar) (Wr := fun _ s b => SKsA (L.ksb s) b) (J.schedOpsEA (ar := ar) hc hmb hmax htu)
    (schedFootE0A_ks (st := st) (Z := Z) (m := m) (κ := κ) (E := E) (R := Rp) (Bf := Bf))
    hP.e s a σ J.ep J.ipcSchedA ht hk heE hkz hq ee hs (Q := Q) htQ (fun w hw h => ⟨hw, h⟩)
  have of := cancelIpc_of_rel (ar := ar) ops.1 hSched ops.2.2.1 hP s a σ J.ntfn J.ep J.ipcSchedA ht hk
    (by rw [hs]; rfl) hrep (by rw [ee]; exact heE) (fun e1 h => by
      rw [hb] at h
      cases h
      exact ⟨z, hkz, hq⟩)
  obtain ⟨σ', hsp, K, hoth, hct, hit, hcs⟩ := cancelRecvNR_specA hk hkz hq hs
  have blk := J.cancelRecv_blkA (ar := ar) htH hrecv
  refine WP.spec_mono (WP.spec_and (WP.spec_and blk of) (WP.spec_and rel fp)) ?_
  rintro ⟨s', a'⟩ ⟨⟨blk', σ3, x3, hsp3, -, -, -, hk3, hin3, hrb3⟩, ⟨ha, σ2, hsp2, ntfn, E', SR'⟩, wF⟩
  dsimp only at blk' ha E' SR' ntfn wF hk3 ⊢
  have e2 : σ2 = σ' := by
    have := hsp2.symm.trans hsp
    simpa using congrArg Prod.fst this
  have e3 : σ3 = σ' := by
    have := hsp3.symm.trans hsp
    simpa using congrArg Prod.fst this
  subst e2 e3
  have F : SchedFrameA σ σ3 :=
    cancelIpc_presA (specPtr t) σ ((), σ3) (by rw [hsp]; exact Set.mem_singleton _)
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
  have TK : ∀ q y, σ.kheap q = some (.tcb y) → ∃ y2, σ3.kheap q = some (.tcb y2) ∧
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
  have rv : RunVcpuInv st H.tcbs s' := by
    intro y hy h0
    have hyT : y ∈ Z.T := by rw [← J.tcbs]; exact hy
    have ev : L.mem s' (runVcpuA y) = L.mem s (runVcpuA y) :=
      tw y hyT 3672#u64 (by simp) (by simp) (by simp) (by simp)
    rw [ev] at h0
    have RV : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
    have hR := RV y hy h0
    have ne : specPtr y ≠ specPtr t := fun c => by
      have := specPtr_inj c
      subst this
      rw [hrecv] at hR
      exact absurd hR (by unfold sched.TS_BLOCKED_ON_RECV sched.TS_RUNNING_VM; decide)
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb y hyT
    have ne2 : specPtr y ≠ specPtr e := fun c => by rw [c, hkz] at hx0; cases hx0
    have c0 := (J.ep.at_tcb hyT hx0).st
    have c1 := (E'.at_tcb hyT ((hoth _ ne ne2).trans hx0)).st
    exact (UScalar.eq_of_val_eq (c1.trans c0.symm) : L.mem s' (stA y) = L.mem s (stA y)).trans hR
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
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ3 (scNameA m) stack := by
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
  have mcp : McpRelA Z.T m (L.mem s') σ3 := by
    have M1 : McpRelA Z.T m (L.mem s) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) := fun u hu => by
      obtain ⟨y, hy, e0, hf⟩ := J.mcp u hu
      obtain ⟨y1, h1, m1, -, -, -, -, fl⟩ := k1t _ _ hy
      exact ⟨y1, h1, by rw [m1]; exact e0, fun g => (hf g).keep rfl fl⟩
    exact M1.epFr K fun u hu => ⟨tw u hu 3440#u64 (by simp) (by simp) (by simp) (by simp),
      tw u hu 3456#u64 (by simp) (by simp) (by simp) (by simp)⟩
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ3 := by
    have Y1 : YieldRelA Z.T Z.C m (L.mem s) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) := by
      refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hcc y k hy q hq' => ?_⟩
      · obtain ⟨y, hy, e0⟩ := J.yieldRel.tcb u hu
        obtain ⟨y1, h1, -, m1, -⟩ := k1t _ _ hy
        exact ⟨y1, h1, by rw [m1]; exact e0⟩
      · obtain ⟨hcc, y, k, hy, e0⟩ := J.yieldRel.toSc u hu h
        exact ⟨hcc, y, k, k1 _ _ (fun _ e1 => by cases e1) hy, e0⟩
      · exact J.yieldRel.frm c hcc y k (k1b _ _ (fun _ e1 => by cases e1) hy) q hq'
    exact Y1.epFr K fun u hu => tw u hu 3472#u64 (by simp) (by simp) (by simp) (by simp)
  have buf : BufCover st Z.T Bf s' σ3 :=
    J.bufCover_wA wE (fun u hu K hK => J.tcbWord_offRecvA heE hQ ht hu (by omega) (by omega) (by omega))
      (fun q y h => by
        obtain ⟨y2, hy, b, c, -⟩ := TK q y h
        exact ⟨y2, hy, b, c⟩)
  have bufAl : UtBufAlA Z.T σ3 := fun u hu y hy => by
    obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
    obtain ⟨y', hy', -, e0, -⟩ := TK _ _ hx0
    rw [hy] at hy'; cases hy'
    rw [e0]; exact J.bufAl u hu x0 hx0
  have idle : IdleNoFaultA m σ3 := fun c hc' => by
    obtain ⟨x0, hx0, hf⟩ := J.idleNoFault c hc'
    obtain ⟨y, hy, -, -, g⟩ := TK _ _ hx0
    exact ⟨y, hy, g hf⟩
  have scCov : ScCovA Z.C m σ3 := fun q y k h => by
    obtain ⟨y', hy⟩ := F.2.1 q y k h
    exact J.scCov q y' k hy
  have inv : SPairA σ3 m n := SPairA.cancelRecv ⟨J.sinv, J.sidle⟩ hk hs hkz hq hrep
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
  have j := J.j57_stepNWA w σ3
  have bq : BlkQueuedA Z.T E N (L.mem s') σ3 := by
    obtain ⟨M, dq⟩ := cancelIpc_recvNR_blkA hk hkz hq hs (σ' := σ3) (by rw [hsp]; exact Set.mem_singleton _)
    refine J.blkQ.finA M (fun u hu => ?_) (fun u hu => ?_) (fun y hy r hr => ?_) (fun y q hn => ?_)
    · obtain ⟨x0, hx0, -⟩ := J.ntfn.tcb u hu
      exact ⟨x0, hx0⟩
    · rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp) (by simp)
    · rw [hkz] at hy; cases hy; exact dq r hr
    · rw [hkz] at hn; cases hn
  have J' := JStage3BA.of_schedWrN (blkQ := bq) J (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s')
    (a' := a) (σ' := σ3) w F.1 F.2.1
    (Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) (by rw [hsp]; exact Set.mem_singleton _)) F.2.2 J.j.1.ar (fun _ _ => rfl) bufAl (J.ent_stepNWA w blk') sq poolOff H3
    scCov E' ntfn reply buf idle mcp yr inv.sinv inv.sidle (J.tcbs ▸ rv) hvr j.1 j.2
  exact ⟨ha, σ3, x3, Q', R', hsp, ha ▸ J', ⟨Q', R', H3⟩, w, tw, F,
    Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) (by rw [hsp]; exact Set.mem_singleton _), hk3, hin3, hrb3, K,
    fun q q1 q2 => hoth q q1 (fun c => q2 z (c ▸ hkz)), hct, hit, hcs, wC⟩

/-- `JStage3BA.cancelRecvNR_recA` at `JStage3TA` (no switch is started). -/
theorem JStage3TA.cancelRecvNR_recA {ar : machine.Arch A}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {e' : ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e' none d)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a t ⦃ r =>
      r.2 = a ∧ ∃ σ' x' Q R,
        cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 a σ' m ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → K.val ≠ 3376 → L.mem r.1 (wa u K) = L.mem s (wa u K)) ∧
        SchedFrameA σ σ' ∧ QKeepA σ σ' ∧ σ'.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = .inactive ∧
        RelIfBound σ' (specPtr t) ∧
        EpSpecKeepA (updK σ (specPtr t) (.tcb { x with tcbFault := none })) σ' ∧
        (∀ q, q ≠ specPtr t → (∀ z, σ.kheap q ≠ some (.endpoint z)) → σ'.kheap q = σ.kheap q) ∧
        σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc ∧
        WritesIn st s r.1 (CancelFootA st Rp Z.T s t) ⦄ := by
  refine WP.spec_mono (J.toBA.cancelRecvNR_recA (ar := ar) ht hk hs hCs hmb hmax htu) ?_
  rintro r ⟨ha, σ', x', Q, R, h1, h2, rest⟩
  have N := J.cancelRecv_noSwA ht hk hs (σ' := σ') (by rw [h1]; exact Set.mem_singleton _)
  exact ⟨ha, σ', x', Q, R, h1, h2.toTA N.1 N.2, rest⟩

/-- **The record across `cancel_ipc` of a receive-blocked thread**, with or without a reply object
(`cancelRecvNR_recA` / `replyRecv_recFA`). -/
theorem JStage3BA.cancelRecvAny_recA {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (J : JStage3BA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e' ro d)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a t ⦃ r =>
      r.2 = a ∧ ∃ σ' x' Q R,
        cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        JStage3BA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 a σ' m ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → K.val ≠ 3376 → L.mem r.1 (wa u K) = L.mem s (wa u K)) ∧
        SchedFrameA σ σ' ∧ QKeepA σ σ' ∧ σ'.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = .inactive ∧
        RelIfBound σ' (specPtr t) ∧
        (∀ q, q ≠ specPtr t → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ'.kheap q = σ.kheap q) ∧
        σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc ∧
        WritesIn st s r.1 (CancelFootA st Rp Z.T s t) ⦄ := by
  cases ro with
  | none =>
    refine WP.spec_mono (J.cancelRecvNR_recA (ar := ar) ht hk hs hCs hmb hmax htu) ?_
    rintro r ⟨ha, σ', x', Q, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12, h13⟩
    exact ⟨ha, σ', x', Q, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun q q1 q2 _ => h12 q q1 q2, h13⟩
  | some rr =>
    have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    have hx := J.ep.at_tcb ht hk
    have hrecv : L.mem s (Fl4ProofsA64.P1.stA t) = sched.TS_BLOCKED_ON_RECV := by
      refine UScalar.eq_of_val_eq ?_
      have := hx.st
      rw [hs] at this
      exact this.trans (by unfold sched.TS_BLOCKED_ON_RECV; rfl)
    have h0 : L.mem s (tReplyA t) ≠ 0#u64 := fun c => by
      have := (hx.recv e' (some rr) d hs).1
      rw [c, optRef_zero] at this
      cases this
    obtain ⟨p, ep⟩ : ∃ p, L.mem s (tReplyA t) = p := ⟨_, rfl⟩
    have back : p ∈ H.replies ∧ L.mem s (Endp.rTcbA p) = t := ep ▸ J.blkA.2.2.1.2.1.recv t htH hrecv h0
    obtain ⟨pH, et⟩ := back
    have p0 : L.mem s (Endp.rTcbA p) ≠ 0#u64 := by
      rw [et]; exact fun c => (J.iplaced.e.tcb t ht).ne0 (by rw [c]; rfl)
    have w := J.replyRecv_recFA (ar := ar) hA (fun _ _ _ _ h => h) (p := p) pH p0 (by rw [et]; exact hrecv) hCs hmb hmax htu
    rw [et] at w
    refine WP.spec_mono w ?_
    rintro r ⟨ha, σ', Q, R, h1, h2, -, -, -, h6, -, -, h9, h10, h11, h12, ⟨x', h13, h14⟩, h15, h16, h17⟩
    exact ⟨ha, σ', x', Q, R, h1, h2, h9, h10, h11, h6, h12, h13, h14, h15, h16, h17⟩

/-- `JStage3BA.cancelRecvAny_recA` at `JStage3TA` (no switch is started). -/
theorem JStage3TA.cancelRecvAny_recA {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload} (hs : x.tcbState = .blockedOnReceive e' ro d)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    ipc.cancel_ipc st ar s a t ⦃ r =>
      r.2 = a ∧ ∃ σ' x' Q R,
        cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) r.1 a σ' m ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → K.val ≠ 3376 → L.mem r.1 (wa u K) = L.mem s (wa u K)) ∧
        SchedFrameA σ σ' ∧ QKeepA σ σ' ∧ σ'.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = .inactive ∧
        RelIfBound σ' (specPtr t) ∧
        (∀ q, q ≠ specPtr t → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ'.kheap q = σ.kheap q) ∧
        σ'.curThread = σ.curThread ∧ σ'.idleThread = σ.idleThread ∧ σ'.curSc = σ.curSc ∧
        WritesIn st s r.1 (CancelFootA st Rp Z.T s t) ⦄ := by
  refine WP.spec_mono (J.toBA.cancelRecvAny_recA (ar := ar) hA ht hk hs hCs hmb hmax htu) ?_
  rintro r ⟨ha, σ', x', Q, R, h1, h2, rest⟩
  have N := J.cancelRecv_noSwA ht hk hs (σ' := σ') (by rw [h1]; exact Set.mem_singleton _)
  exact ⟨ha, σ', x', Q, R, h1, h2.toTA N.1 N.2, rest⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

section recB
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`send_signal` on an idle notification whose bound thread is receive-blocked without a reply object, at the
record** (with or without a reply object; module docstring). -/
theorem JStage3A.sigBoundRecv_stepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hA : P0.ArchTotal ar)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p : U64} (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn) {t : ObjRef} (hb : x.ntfnBoundTcb = some t) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload}
    (hs : xt.tcbState = .blockedOnReceive e' ro d) (badge : U64) :
    notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧
      ∃ σ', sendSignal (Z := Unit) (specPtr p) badge.bv σ = ({((), σ')}, False) ∧
        BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac r.1 ∧ RunVcpuInv st Z.T r.1 ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ σ'.machineState = σ.machineState ∧
        (SysL st H Z.Cs OS ia ie r.1 → SymL st H Z.Cs r.1 →
          Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U r.1 →
          J7A st (J7R2A st ar nA) Z H OS r.1 σ' m →
          ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
            (J7A st (J7R2A st ar nA)) r.1 a σ' m) ⦄ := by
  have T := J.toBA
  have hP := J.iplaced
  have hc := T.curCore_lt hCs
  obtain ⟨hH, hO, -⟩ := T.schedOpsA (ar := ar) hc hmb hmax htu
  have hF := T.schedFootNA (ar := ar) hc hmb
  have hdl := T.donLocal_single hCs h1 hp
  have hAr := wakeTailArchA (st := st) (ar := ar) (Z := Z) (m := m) (κ := κ) (N := N) hc hmb
  have pH : H p = some .ntfn := J.utIpc.ntfn p hp
  have pNt : p ∈ H.ntfns := pH
  have rv1 : RunVcpuInv st H.tcbs s := J.tcbs ▸ J.runVcpu
  have blk := Fl4ProofsA64.P1.notification.send_signal.tinv0 (ar := ar) hA s a p badge (BXI.blk J.sys.ent.bxi) pNt pH rv1
  have rvi := Fl4ProofsA64.P1.notification.send_signal.rvi (ar := ar) hA s a p badge (BXI.blk J.sys.ent.bxi) pNt pH rv1
  have hx := J.ntfn.at_ntfn hp hk
  obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hb)
  subst hbt
  have hiT := hx.bound_mem hb0
  obtain ⟨u, hu⟩ : ∃ u, L.mem s (nBoundA p) = u := ⟨_, rfl⟩
  rw [hu] at hkt hb0 hiT hb
  have hrb : Fl4SpecA64.receiveBlocked xt.tcbState = true := by rw [hs]; rfl
  have hs3 : L.mem s (Fl4ProofsA64.P1.stA u) = sched.TS_BLOCKED_ON_RECV := by
    have h3 := (J.ntfn.at_tcb hiT hkt).st
    rw [hs] at h3
    rw [tsVals.2.2.1]
    exact UScalar.eq_of_val_eq h3
  have body : notification.send_signal st ar s a p badge ⦃ r => r.2 = a ∧
      ∃ s1 σ1 x1 σ', cancelIpc (Z := Unit) (specPtr u) σ = ({((), σ1)}, False) ∧
        (∃ Q R, JStage3BA st AR { Z with Q := Q, R := R } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
          (J7A st (J7R2A st ar nA)) s1 a σ1 m) ∧
        WritesIn st s s1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧
        SchedFrameA σ σ1 ∧ QKeepA σ σ1 ∧ σ1.kheap (specPtr u) = some (.tcb x1) ∧ x1.tcbState = .inactive ∧
        (∀ q, q ≠ specPtr u → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
          σ1.kheap q = σ.kheap q) ∧
        σ1.curThread = σ.curThread ∧ σ1.idleThread = σ.idleThread ∧ σ1.curSc = σ.curSc ∧
        sendSignal (Z := Unit) (specPtr p) badge.bv σ = specWake (specPtr u) (specPtr p) badge.bv σ1 ∧
        ¬ (specWake (specPtr u) (specPtr p) badge.bv σ1).2 ∧
        ((), σ') ∈ (specWake (specPtr u) (specPtr p) badge.bv σ1).1 ∧ NtfnStateRel N Z.T (L.mem r.1) σ' ∧
        IpcSchedRelA st Z m κ r.1 σ' ∧
        FpW st (fun σ s => MWrA (st := st) Z m σ s) (fun b => b = Fl4ProofsA64.P1.stA u ∨ b = badgeRegA u) σ1 s1 r.1 ⦄ := by
    unfold notification.send_signal
    step with obj.Ntfn.state.spec as ⟨ns, hns⟩
    have hIdle : ns = obj.NTFN_IDLE := by rw [hns]; exact stOf_idle hx.obj hidle
    simp only [hIdle, ↓reduceIte]
    step with obj.Ntfn.bound_tcb.spec as ⟨i, hi⟩
    step with obj.Tcb.is_null.spec as ⟨bn, hNull⟩
    have hi' : i = u := hi.trans hu
    subst hi'
    simp only [hNull, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with obj.Tcb.state.spec as ⟨ts, hts⟩
    simp only [hts, hs3, ↓reduceIte]
    refine WP.spec_bind (T.cancelRecvAny_recA (ar := ar) hA hiT hkt hs hCs hmb hmax htu) ?_
    rintro ⟨s1, a1⟩ ⟨ha1, σ1, x1, Q, R, hcan, J1, SR1, w1, tw1, F1, Qk1, hk1, hin, hrb1, hoth, hct, hit, hcs, -⟩
    dsimp only at ha1 J1 SR1 w1 tw1 ⊢
    subst a1
    have hspec : sendSignal (Z := Unit) (specPtr p) badge.bv σ =
        specWake (specPtr i) (specPtr p) badge.bv σ1 := by
      unfold Fl4SpecA64.sendSignal
      rw [nd_bind_one (getNotification_eq hk)]
      simp only [hidle, hb]
      rw [nd_bind_one (getThreadState_eq hkt)]
      simp only [hrb, ↓reduceIte]
      rw [nd_bind_one hcan]
      rfl
    have hq1 : ∀ n' ∈ N, ∀ z, σ1.kheap (specPtr n') = some (.notification z) →
        specPtr i ∉ z.ntfnObj.ntfnQueue := by
      intro n' hn' z hz hm
      obtain ⟨-, h6, -⟩ := (J1.ntfn.at_ntfn hn' hz).obj.blocked hm
      have := (J1.ntfn.at_tcb hiT hk1).st
      rw [hin, h6] at this
      cases this
    have hon : L.mem s1 (affA i) = L.cpu s1 := J1.onCore_single hCs h1 hiT
    refine WP.spec_mono (wake_refinesW hH hO hF hP.n hAr
      (W := fun b => b = Fl4ProofsA64.P1.stA i ∨ b = badgeRegA i) s1 a σ1 J1.ntfn SR1 hiT hp hk1 hq1 badge (Or.inr hrb1)
      (by rw [hin]; rfl) (by rw [hin]; exact fun h => by cases h) hon J.ntfn T.ipcSchedA hdl
      (cancelIpc_recv_nscK hkt hrb hcan) (Or.inl rfl) (Or.inr rfl)) ?_
    rintro r ⟨har, hnf, σ', hm, Rn, SR, fp⟩
    exact ⟨har, s1, σ1, x1, σ', hcan, ⟨Q, R, J1⟩, w1, F1, Qk1, hk1, hin, hoth, hct, hit, hcs, hspec, hnf, hm, Rn,
      SR, fp⟩
  refine WP.spec_mono (WP.spec_and (WP.spec_and body blk) rvi) ?_
  rintro r ⟨⟨⟨har, s1, σ1, x1, σ', hcan, ⟨Q1, R1, J1⟩, w1, F1, Qk1, hk1, hin, hoth, hct, hit, hcs, hspec, hnf, hmw,
    Rn, SR', fp⟩, blk'⟩, rv'⟩
  have hm0 : ((), σ') ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ).1 := by rw [hspec]; exact hmw
  have hne : specPtr p ≠ specPtr u := fun c => by rw [c, hkt] at hk; cases hk
  have hk1p : σ1.kheap (specPtr p) = some (.notification x) :=
    (hoth _ hne (fun z c => by rw [hk] at c; cases c) (fun y c => by rw [hk] at c; cases c)).trans hk
  have eupd : updK σ1 (specPtr p) (.notification x) = σ1 := by
    unfold updK
    rw [← hk1p, Function.update_eq_self]
  obtain ⟨σ3, hW, h3, hms⟩ := wake_chainA (x' := x) hk1 hne (by rw [eupd]; exact hmw)
  have WK := wake_wakeKeepA hk1p hk1 h3 hms hW
  have NK := wake_ntfnSpecKeepA hk1p hk1 hne h3 hW
  have QK : QKeepA σ1 σ' := Sched.qk_of hmw
  have F : SchedFrameA σ σ' :=
    (inferInstance : SPresInst (sendSignal (Z := Unit) (specPtr p) badge.bv)).pres σ ((), σ') hm0
  have hQ : ({u} : Set U64) ⊆ Z.T := fun v hv => by rw [Set.mem_singleton_iff] at hv; rw [hv]; exact hiT
  have kb1 : L.ksb s1 = L.ksb s := w1.1
  have ssz1 : SSzA σ σ1 := F1.2.1
  have wk : WritesIn st s1 r.1
      (fun b => (SigWrA {u} p b ∨ b = badgeRegA u) ∨ MWrA (st := st) Z m σ s b) := by
    refine fp.mono fun b h => ?_
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr ⟨u, rfl, Or.inl h⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hF.back ssz1 kb1 h)
  have w : WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) :=
    (WritesIn.trans (st := st) w1 (wk.mono fun _ h => T.sigWk_stepNWA hp hQ hiT h)).mono
      fun _ h => h.elim id id
  have hms : σ'.machineState = σ.machineState := by
    obtain ⟨-, z, hkz, hq⟩ := J.blkQ.ep u hiT xt hkt e' (by rw [hs]; rfl)
    exact (wake_msA hk1 hne (by rw [eupd]; exact hmw)).trans
      (cancelIpc_recv_msA hkt hs hkz hq (J.toBA.repOKA hiT) (by rw [hcan]; exact Set.mem_singleton _))
  refine ⟨har, σ', Det.sendSignal_singletonA (by rw [hspec]; exact hnf) hm0, blk', J.tcbs ▸ rv', w, hms,
    fun sysl symL userOK j7 => ?_⟩
  have tww : ∀ v ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3328 ∧ K.val ≠ 3496 ∧ K.val ≠ 3504 ∧ K.val ≠ 256 ∧ K.val ≠ 3464 ∧ K.val ≠ 3480 ∧
        K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem r.1 (wa v K) = L.mem s1 (wa v K) :=
    fun v hv K k1 k2 k3 => wk.mem_eq (field_aligned (J.sr.core.tcbs v hv) k1 k2) (T.tcbWord_offWkA hp hQ hiT hv k1 k3)
  obtain ⟨Q', R', H3⟩ := SR'
  have notq : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr u ∉ z.epQueue := by
    have c := (J1.ep.at_tcb hiT hk1).st
    rw [hin] at c
    have c0 : (L.mem s1 (Fl4ProofsA64.P1.stA u)).val = 0 := c
    exact notqE_of_code J1.ep (t := u) (by rw [c0]; decide) (by rw [c0]; decide)
  have ep : EpStateRel Z.T E Rp Bf (L.mem r.1) σ' :=
    EpStateRel.frameWG J1.ep hP hp (Q := {u}) (fun v hv => hQ hv) rfl
      (fun e he z hz y _ hq hy => by
        rw [Set.mem_singleton_iff] at hy
        rw [hy] at hq
        exact notq e he z hz hq)
      (fun b hb hf hn hbd => wk.mem_eq hb fun h =>
        h.elim (fun h2 => h2.elim hn hbd) (endpFootOffWrite J.sr.toSchedSRN J.ipcPlace hf))
      (fun v hv z hz => (Rn.at_tcb hv hz).st) (fun z hz => (Rn.at_tcb hiT hz).badge) WK
  have reply : ReplyStackRelA (L.mem r.1) Rp Z.C σ' (scNameA m) stack := by
    refine J1.reply.ntfnFr NK fun r' hr' => ?_
    obtain ⟨r32, -, rfit⟩ := hP.e.rep r' hr'
    have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem r.1 (wa r' o) = L.mem s1 (wa r' o) := by
      intro o o1 o2
      have v : (wa r' o).val = r'.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine wk.mem_eq ?_ (T.reply_offWkA hp hQ hiT hr' (by omega) (by omega))
      show (wa r' o).val % 8 = 0
      omega
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
    exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
  have K : IpcKeepA σ1 σ' := by
    refine ⟨fun v xq h => ?_, fun p0 y k h => ?_, fun p0 y' k' h => ?_⟩
    · obtain ⟨y, hy, f1, -, -, f4, f5, -, -⟩ := WK.tcb v xq h
      obtain ⟨y2, hy2, m1, m2⟩ := NK.tcb h
      rw [hy] at hy2
      cases hy2
      exact ⟨_, hy, f1, f4, f5, m1, m2.1, m2.2⟩
    · obtain ⟨z, hz, -, k2⟩ := NK.sc h
      exact ⟨z, k, hz, k2⟩
    · obtain ⟨z, hz, -, k2⟩ := NK.sc_back h
      exact ⟨z, k', hz, k2⟩
  have at_ : ∀ t ∈ Z.T, ∃ x, σ1.kheap (specPtr t) = some (.tcb x) := fun t ht => by
    obtain ⟨x, hx, -⟩ := J1.ntfn.tcb t ht
    exact ⟨x, hx⟩
  have bufCover : BufCover st Z.T Bf r.1 σ' := by
    intro u hu y b sb v hy hb hl
    obtain ⟨x, hx⟩ := at_ u hu
    obtain ⟨y0, hy0, -, hfr, hbuf, -, -, -⟩ := K.tcb _ _ hx
    rw [hy] at hy0
    cases hy0
    have hb0 : ipcBufOfA b x = some sb := by
      unfold ipcBufOfA at hb ⊢
      rwa [hfr, hbuf] at hb
    have hib : IbSame (L := L) s1 r.1 u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tww u hu _ (by simp) (by simp) (by simp)
      · rw [sbWordA_eq]; exact tww u hu _ (by simp) (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tww u hu _ (by simp) (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J1.bufCover u hu x b sb v hx hb0 hl
  have bufAl : UtBufAlA Z.T σ' := fun t ht y hy => by
    obtain ⟨x, hx⟩ := at_ t ht
    obtain ⟨y0, hy0, -, -, hbuf, -, -, -⟩ := K.tcb _ _ hx
    rw [hy] at hy0
    cases hy0
    rw [hbuf]; exact J1.bufAl t ht x hx
  have idle : IdleNoFaultA m σ' := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J1.idleNoFault c hc
    obtain ⟨y, hy, e, -⟩ := K.tcb _ _ hx
    exact ⟨y, hy, e.trans hf⟩
  have mcp : McpRelA Z.T m (L.mem r.1) σ' := fun t ht => by
    obtain ⟨x, hx, e, hf⟩ := J1.mcp t ht
    obtain ⟨y, hy, -, -, -, hm, -, hfl⟩ := K.tcb _ _ hx
    refine ⟨y, hy, ?_, fun g => (hf g).keep ?_ hfl⟩
    · unfold mcpA at e ⊢
      rw [tww t ht _ (by simp) (by simp) (by simp), hm]
      exact e
    · unfold flagsA
      exact tww t ht _ (by simp) (by simp) (by simp)
  have ye : ∀ t ∈ Z.T, L.mem r.1 (yieldA t) = L.mem s1 (yieldA t) := fun t ht => by
    unfold yieldA; exact tww t ht _ (by simp) (by simp) (by simp)
  have yr : YieldRelA Z.T Z.C m (L.mem r.1) σ' := by
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hc y k h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := J1.yieldRel.tcb t ht
      obtain ⟨y, hy, -, -, -, -, hyt, -⟩ := K.tcb _ _ hx
      exact ⟨y, hy, by rw [ye t ht, hyt]; exact e⟩
    · rw [ye t ht] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J1.yieldRel.toSc t ht h
      obtain ⟨y', k', hy', e'⟩ := K.scF _ _ _ hy
      exact ⟨hC, y', k', hy', e'.trans e⟩
    · obtain ⟨y0, k0, h0, e⟩ := K.scB _ _ _ h
      obtain ⟨t, ht, e1, e2⟩ := J1.yieldRel.frm c hc y0 k0 h0 p (e ▸ hp)
      exact ⟨t, ht, e1, by rw [ye t ht]; exact e2⟩
  -- the spec invariants
  have tidle : specPtr u ≠ σ1.idleThread := fun c => by
    obtain ⟨z, hz, hz'⟩ := J.sinv.idleTcb
    rw [hit] at c
    rw [← c, hkt] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    cases hz'
  have tidles : ∀ c < n, m.idleThreadOf c ≠ specPtr u := fun c hcn e0 => by
    obtain ⟨z, hz, hz'⟩ := J.sidle.f3 c hcn
    rw [e0, hkt] at hz
    have := KernelObject.tcb.inj (Option.some.inj hz)
    subst this
    rw [hs] at hz'
    cases hz'
  have hsc : ∀ sc, x.ntfnSc = some sc → sc ≠ idleScPtr := fun sc h c => by
    subst c
    exact J1.sr.inv.ntfnIdle (specPtr p) x hk1p h
  have hsuf1 : x.ntfnSc = some σ1.curSc → ∀ z k, σ1.kheap σ1.curSc = some (.schedContext z k) → z.scTcb = none →
      scActive z = true → refillSufficient 0 (refillHd z) = true := fun e y k hy _ ha => by
    obtain ⟨y0, n0, hy0⟩ := J.sinv.curSc
    rw [hcs] at e hy
    rw [hoth σ.curSc (fun c => by rw [c, hkt] at hy0; cases hy0)
      (fun z c => by rw [c] at hy0; cases hy0) (fun z c => by rw [c] at hy0; cases hy0)] at hy
    exact J.ntfnScSufA hk e hy ha
  have hdom : x1.tcbDomain = σ1.curDomain := by
    obtain ⟨x', hx', e0, -⟩ := J1.sr.rest.prio u hiT
    rw [hk1] at hx'
    have := KernelObject.tcb.inj (Option.some.inj hx')
    subst this
    rw [e0, J1.sr.rest.curDom.1]
  have hLoop := SPairA.wake ⟨J1.sinv, J1.sidle⟩ hk1p hsc hk1 (by rw [hin]; rfl)
    (cancelIpc_faultNoneA _ (by rw [hcan]; exact Set.mem_singleton _) x1 hk1) tidle tidles hdom
    badge.bv hsuf1 hmw
  have bq : BlkQueuedA Z.T E N (L.mem r.1) σ' := by
    refine ⟨fun v hv y h e hbk => ?_, fun v hv y h q' hbk => ?_⟩
    · obtain ⟨x0, hx0⟩ := at_ v hv
      obtain ⟨y0, hy0, -, -, -, -, -, hne0, heq⟩ := WK.tcb _ x0 hx0
      rw [h] at hy0
      cases hy0
      by_cases ed : specPtr v = specPtr u
      · rw [(heq ed).2] at hbk
        simp [Fl4SpecA64.epBlocked] at hbk
      · have hst := (hne0 ed).2
        obtain ⟨c, z, hz, hmem⟩ := J1.blkQ.ep v hv x0 hx0 e (by rw [← hst]; exact hbk)
        refine ⟨by rw [Notif.tBlockA_eq, tww v hv 3336#u64 (by simp) (by simp) (by simp),
          ← Notif.tBlockA_eq]; exact c, z, WK.ep _ _ hz, hmem⟩
    · obtain ⟨x0, hx0⟩ := at_ v hv
      obtain ⟨y0, hy0, -, -, -, -, -, hne0, heq⟩ := WK.tcb _ x0 hx0
      rw [h] at hy0
      cases hy0
      by_cases ed : specPtr v = specPtr u
      · rw [(heq ed).2] at hbk
        cases hbk
      · have hst := (hne0 ed).2
        obtain ⟨c, z, l, hz, hl, hmem⟩ := J1.blkQ.ntfn v hv x0 hx0 q' (by rw [← hst]; exact hbk)
        have tb : L.mem r.1 (Notif.tBlockA v) = L.mem s1 (Notif.tBlockA v) := by
          rw [Notif.tBlockA_eq]; exact tww v hv 3336#u64 (by simp) (by simp) (by simp)
        have eqp : q' ≠ specPtr p := fun c0 => by
          rw [c0, hk1p] at hz
          cases hz
          rw [hidle] at hl
          cases hl
        have hnt : q' ≠ specPtr u := fun c0 => by rw [c0, hk1] at hz; cases hz
        exact ⟨by rw [tb]; exact c, z, l,
          wake_kept hk1p hne h3 hW eqp hnt hz (fun _ e => by cases e) (fun _ _ e => by cases e), hl, hmem⟩
  have sv : SchedValidA σ' := by
    have hI := SchedValidA.toFIA J.schedValid
    have hid : IdleSt σ := fun x0 hx0 => by
      obtain ⟨x2, hx2, hs2⟩ := J.sinv.idleTcb
      rw [hx2] at hx0
      cases hx0
      exact hs2
    have := sendSignal_fia (specPtr p) badge.bv σ σ ⟨rfl, hI, J.rqDomPrio, hid, J.sigQ hp⟩ ((), σ') hm0
    exact SchedValidB.toA this.1.1 this.1.2
  refine ⟨Q', R', ?_⟩
  exact J.of_stepFinA (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) w F.1 F.2.1 (Qk1.trans QK) F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 H3 ep Rn reply bufCover bufAl idle mcp yr hLoop.sinv
    hLoop.sidle (J.tcbs ▸ rv') bq sv

end recB

section armA
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **Notification send to an idle notification with a receive-blocked bound thread (with or without a reply object),
at a syscall entry** (module docstring). -/
theorem JSyscallA.signalBoundRecvA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hn : fl4A64Platform.numNodes ≤ n)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot lbl len buf : U64} {recv blk call don fp : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Notification p badge true recv)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hp : p ∈ N) {x : Notification} (hk : σ.kheap (specPtr p) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn) {t : ObjRef} (hb : x.ntfnBoundTcb = some t) {xt : Tcb}
    (hkt : σ.kheap t = some (.tcb xt)) {e' : ObjRef} {ro : Option ObjRef} {d : ReceiverPayload}
    (hs : xt.tcbState = .blockedOnReceive e' ro d) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1 ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
        ok (.Ok (), s2, a) ∧
      (FIA σ1 ∧ RqDomPrio σ1 ∧ IdleSt σ1 ∧ SigQ (specPtr p) σ1) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  set s1 := L.wr s (stA (L.curW s)) sched.TS_RESTART with hs1
  set σ1 := stUpdA σ σ.curThread xc .restart with hσ1
  have ne1 : specPtr p ≠ σ.curThread := fun e => by rw [e, hkc] at hk; cases hk
  have hk1 : σ1.kheap (specPtr p) = some (.notification x) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne1]; exact hk
  have hrun : runnable xc.tcbState = true := by
    have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have states : StEqA Z.T (L.mem s) σ := fun u hu y hy => (J.ep.at_tcb hu hy).st
    exact (runnable_iffA (states _ J.sr.curT xc (ct ▸ hkc))).1 J.running
  have ne2 : t ≠ σ.curThread := fun e => by
    rw [e, hkc] at hkt
    cases hkt
    rw [hs] at hrun
    cases hrun
  have hkt1 : σ1.kheap t = some (.tcb xt) := by
    rw [hσ1]; simp only [stUpdA, setObjA, Function.update_of_ne ne2]; exact hkt
  have body := J1.sigBoundRecv_stepA hA hCs h1 hmb hmax htu hp hk1 hidle hb hkt1 hs badge
  obtain ⟨⟨s2, a2⟩, eb, ha2, σ2, hs2, blk', rv', -, -, K⟩ := exists_of_specA body
  have hm2 : ((), σ2) ∈ (sendSignal (Z := Unit) (specPtr p) badge.bv σ1).1 := by
    rw [hs2]; exact Set.mem_singleton _
  simp only at ha2 eb
  have ha2' : a = a2 := ha2.symm
  subst ha2'
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don fp buf extra =
      ok (.Ok (), s2, a) := by
    rw [hcap, decodeNotification_programA]
    simp only [↓reduceIte, ipcInvokeProgramA, cur_thread_ok, bind_ok, hst]
    rw [show notification.send_signal st ar (L.wr s (stA (L.curW s)) sched.TS_RESTART) a p badge = ok (s2, a)
      from eb]
    simp only [bind_ok]
    rfl
  have F := J.decodeFinA hA hM hPl hfm hslot hcov (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ2 m
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := F
  obtain ⟨Q, Rl, J2⟩ := K sysl symL userOK j7
  have hid1 : IdleSt σ1 := fun x0 hx0 => by
    obtain ⟨x1, hx1, hs1⟩ := J1.sinv.idleTcb
    rw [hx1] at hx0; cases hx0; exact hs1
  exact ⟨xc, σ1, σ2, s2, hkc, rfl, hsp, hm2, hdec,
    ⟨Sched.SchedValidA.toFIA J1.schedValid, J1.rqDomPrio, hid1, J1.sigQ hp⟩, Q, Rl, J2⟩

end armA

end

end

end Fl4ProofsA64.P3
