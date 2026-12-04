/-
P3 (aarch64, A64-P3 Stage 3, Lift 2a): **Notification send to an idle notification whose bound TCB is blocked on a
receive without a reply object, at the record**.

* `JStage3TA.cancelRecvNR_recA`: the record across `cancel_ipc` of that receiver (twin of
  `JStage3TA.replyRecv_recA`), with the write set and the frames the wake needs.
* `JStage3A.sigBoundRecv_stepA`: the whole `send_signal` arm (cancel, then the wake chain of
  `P3/Stage3SigWakeRecA`).
* `JSyscallA.signalBoundRecvA`: the arm at a syscall entry.

No named premise (the receiver without a reply object is a case of the statement). New module.
-/
import Fl4ProofsA64.P3.Stage3SigWakeRecA
import Fl4ProofsA64.P3.Stage3SigBoundCancelA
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
        EpSpecKeepA (updK σ (specPtr t) (.tcb { x with tcbFault := none })) σ' ⦄ := by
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
  have fp := cancel_ipc_recvNRF (ar := ar) (Z := Z) (m := m) rfl (J.schedOpsEA (ar := ar) hc hmb hmax htu) J.schedFootEA
    hP.e s a σ J.ep J.ipcSchedA ht hk heE hkz hq ee hs (Q := Q) htQ (fun w hw h => ⟨hw, h⟩)
  have of := cancelIpc_of_rel (ar := ar) ops.1 hSched ops.2.2.1 hP s a σ J.ntfn J.ep J.ipcSchedA ht hk
    (by rw [hs]; rfl) hrep (by rw [ee]; exact heE) (fun e1 h => by
      rw [hb] at h
      cases h
      exact ⟨z, hkz, hq⟩)
  obtain ⟨σ', hsp, K, hoth⟩ := cancelRecvNR_specA hk hkz hq hs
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
  have wE : WritesIn st s s' (fun b => b = tFaultA t ∨ EpSigWA Rp Q e b ∨ MWrA (st := st) Z m σ s b) := wF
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
  have inv : LoopInvA σ3 m n ∧ NoSwA σ3 :=
    cancelIpc_invA ⟨J.sinv, J.sidle, J.sact⟩ J.noSwitch hk
      (fun e1 h => by rw [hb] at h; cases h; exact ⟨z, hkz, hq⟩) (fun n' h => by rw [hs] at h; cases h) hrep
      (r := ((), σ3)) (by rw [hsp]; exact Set.mem_singleton _)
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
  have J' := JStage3TA.of_schedWrN (blkQ := bq) J (Q := Q') (Rl := R') (curOf := Z.curOf) (curScOf := Z.curScOf) (s' := s')
    (a' := a) (σ' := σ3) w F.1 F.2.1
    (Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) (by rw [hsp]; exact Set.mem_singleton _)) F.2.2 J.j.1.ar (fun _ _ => rfl) bufAl (J.ent_stepNWA w blk') sq poolOff H3
    scCov E' ntfn reply buf idle mcp yr inv.1.sinv inv.1.sidle (J.tcbs ▸ rv) hvr inv.2 inv.1.sact j.1 j.2
  exact ⟨ha, σ3, x3, Q', R', hsp, ha ▸ J', ⟨Q', R', H3⟩, w, tw, F,
    Sched.qk_of (m := cancelIpc (Z := Unit) (specPtr t)) (by rw [hsp]; exact Set.mem_singleton _), hk3, hin3, hrb3, K⟩

end

end

end Fl4ProofsA64.P3
