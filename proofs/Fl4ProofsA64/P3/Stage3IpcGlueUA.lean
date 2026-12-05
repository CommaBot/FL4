/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-2): **the IPC record glue over `of_schedWrU`** (an IPC body that writes the
receiver's buffer words and user memory).

* **`JStage3A.of_stepFinUA`**: `of_stepFinA` with `BufW Bf` in the write set and user memory changed only off the free
  RAM untyped parts (`hz`, J10's form: `JStage3A.specZero_of_bufA` from typed `other` objects, or
  `P3/Stage3RecvBufA`'s `specZero_of_recvBufA` from a receive buffer's frame). The `OS` slots, kernel-state words (ASID table, IRQ state) are off the buffer words by `bufOff` /
  `buf_ksA`.
* **`JStage3A.of_ipcStepUA`**: `of_ipcStepA` over it.

Both take the reply stacks after the step (`stack'`) with the dead reply objects off them (`hdr`). The
buffer words are off the VSpace and VCPU words by `bufVs` / `bufOff.vcw`. New module.
-/
import Fl4ProofsA64.P3.Stage3IpcGlueA
import Fl4ProofsA64.P3.Stage3BufWrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState} {Q : U64 → U64 → List U64} {Rl : U64 → List U64}
  {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}

set_option maxHeartbeats 1000000 in
/-- **`of_stepFinUSA` with `QBlkRA` and the dead replies' `replyTcb` as a hypothesis** (Lift 2c: a step that links a
reply object that no thread was blocked on). -/
theorem JStage3A.of_stepFinURSA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QBlkRA (specPtr '' E) (specPtr '' N) σ σ')
    (hrt : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ x, σ'.kheap (specPtr r) = some (.reply x) → x.replyTcb = none)
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (bufCover : BufCover st Z.T Bf s' σ') (bufAl : UtBufAlA Z.T σ')
    (idleNoFault : IdleNoFaultA m σ') (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m := by
  have kb : L.ksb s' = L.ksb s := w.1
  have bks : ∀ b, (L.ksb s).val ≤ b.val → b.val < (L.ksb s).val + 788736 → ¬ BufW Bf b := fun b h1 h2 hb => by
    have hksz : ksSizeA = 788736 := rfl
    have := J.buf_ksA hb
    omega
  have osk : OSKeep st OS s s' := fun y hy => by
    have hfit := J.sys.ent.os.fit y hy
    have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
      intro o o1 o2
      have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      have hal : Aligned (wa y o) := J.sys.ent.os.al hy o1 o2
      have hin : InOS OS (wa y o) := ⟨y, hy, by omega, by omega⟩
      exact w.mem_eq hal (fun h => h.elim (J.os_offStepNA hal hin) (fun hb => J.bufOff.os _ hb hin))
    have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
    exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
      key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩
  have vsr : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine w.mem_eq (J.vsOk.al b hb) (fun h => h.elim ?_ (fun h => J.bufVs b h hb))
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA J.vsOk hb h
  have sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s' :=
    ⟨⟨J.sys.ent.heap, bxi, J.sys.ent.os, userOK, (utVsPt_keepA J.sys.ent.vs kb vsr).1,
      by rw [kb]; exact J.sys.ent.ksw⟩, sysl⟩
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl := by
    obtain ⟨Q0, R0, h0⟩ := bxi.1
    exact SchedQueuesInv.reCoreA h0 (by rw [J.tcbs]; exact sr.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (fun h => h.elim (J.asid_offStepNA (by omega) (by omega)) (bks _ (by omega) (by omega)))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have scCov : ScCovA Z.C m σ' := fun q x k h => by
    obtain ⟨y, hy⟩ := SSz q x k h
    exact J.scCov q y k hy
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have j5 : J5A st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m :=
    ⟨⟨MdbInvA.keepO hTr.lk hTr.tree J.j5.1.1 osk, IrqRunA.keepO hTr.lk J.j5.1.2.1 osk,
      HandlersActiveA.keepO hTr.lk J.j5.1.2.2 osk kb (fun i hi => by
        have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
        have hv := irqWordA_val J.sr.ksFit hi
        have hal : Aligned (irqWordA (L.ksb s) i) := by
          have := J.sr.toSchedSRN.ksb_al
          show _ % 8 = 0
          omega
        rw [eI]
        have hksz : ksSizeA = 788736 := rfl
        exact w.mem_eq hal (fun h => h.elim (J.irq_offStepNA hi) (bks _ (by omega) (by omega))))⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  exact JStage3A.of_schedWrXSS (hdr := hdr) (symL := symL) (schedValid := schedValid) (vcX := fun v hv o a b hb => J.bufOff.vcw _ hb v hv o a b rfl) (Q := Q) (Rl := Rl)
    (curOf := curOf) (curScOf := curScOf) (a' := a) J J.bufXOffA (fun b hv hb => J.bufVs b hb hv) bufAl w HS SSz Qk hrt hz J.j.1.ar hcurOf sys sq poolOff
    sr scCov ep ntfn reply bufCover idleNoFault mcp yieldRel sinv sidle runVcpu blkQ j5 j7

set_option maxHeartbeats 1000000 in
/-- **`of_stepFinA` across a body that also writes buffer words and user memory** (module docstring). -/
theorem JStage3A.of_stepFinUSA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QBlkA (specPtr '' E) (specPtr '' N) σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (bufCover : BufCover st Z.T Bf s' σ') (bufAl : UtBufAlA Z.T σ')
    (idleNoFault : IdleNoFaultA m σ') (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m :=
  JStage3A.of_stepFinURSA (J := J) (w := w) (HS := HS) (SSz := SSz) (hz := hz) (hcurOf := hcurOf) (bxi := bxi) (sysl := sysl) (symL := symL) (userOK := userOK) (j7 := j7) (sr := sr) (ep := ep) (ntfn := ntfn) (reply := reply) (hdr := hdr) (bufCover := bufCover) (bufAl := bufAl) (idleNoFault := idleNoFault) (mcp := mcp) (yieldRel := yieldRel) (sinv := sinv) (sidle := sidle) (runVcpu := runVcpu) (blkQ := blkQ) (schedValid := schedValid) (stack' := stack') (Qk := Qk.toR) (hrt := J.hrt_qblkA Qk)

set_option maxHeartbeats 1000000 in
/-- `of_stepFinUSA` for a step shrinking the endpoint and notification queues (`QSendA`). -/
theorem JStage3A.of_stepFinUA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QSendA σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (bufCover : BufCover st Z.T Bf s' σ') (bufAl : UtBufAlA Z.T σ')
    (idleNoFault : IdleNoFaultA m σ') (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m :=
  JStage3A.of_stepFinUSA (J := J) (w := w) (HS := HS) (SSz := SSz) (hz := hz) (hcurOf := hcurOf) (bxi := bxi)
    (sysl := sysl) (symL := symL) (userOK := userOK) (j7 := j7) (sr := sr) (ep := ep) (ntfn := ntfn)
    (stack' := stack') (reply := reply) (hdr := hdr) (bufCover := bufCover) (bufAl := bufAl)
    (idleNoFault := idleNoFault) (mcp := mcp) (yieldRel := yieldRel) (sinv := sinv) (sidle := sidle)
    (runVcpu := runVcpu) (blkQ := blkQ) (schedValid := schedValid)
    (Qk := QSendA.toBlk J.ipcSorted Qk)

set_option maxHeartbeats 1000000 in
/-- **`of_ipcStepUSA` with `QBlkRA` and the dead replies' `replyTcb` as a hypothesis** (Lift 2c). -/
theorem JStage3A.of_ipcStepURSA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QBlkRA (specPtr '' E) (specPtr '' N) σ σ')
    (hrt : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ x, σ'.kheap (specPtr r) = some (.reply x) → x.replyTcb = none)
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (K : IpcKeepA σ σ')
    (tw : ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O))
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m := by
  have at_ : ∀ t ∈ Z.T, ∃ x, σ.kheap (specPtr t) = some (.tcb x) := fun t ht => by
    obtain ⟨x, hx, -⟩ := J.ntfn.tcb t ht
    exact ⟨x, hx⟩
  have bufCover : BufCover st Z.T Bf s' σ' := by
    intro u hu y b sb v hy hb hl
    obtain ⟨x, hx⟩ := at_ u hu
    obtain ⟨y0, hy0, -, hfr, hbuf, -, -⟩ := K.tcb _ _ hx
    rw [hy] at hy0
    cases hy0
    have hb0 : ipcBufOfA b x = some sb := by
      unfold ipcBufOfA at hb ⊢
      rwa [hfr, hbuf] at hb
    have hib : IbSame (L := L) s s' u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp)
      · rw [sbWordA_eq]; exact tw u hu _ (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw u hu _ (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J.bufCover u hu x b sb v hx hb0 hl
  have bufAl : UtBufAlA Z.T σ' := fun t ht y hy => by
    obtain ⟨x, hx⟩ := at_ t ht
    obtain ⟨y0, hy0, -, -, hbuf, -, -⟩ := K.tcb _ _ hx
    rw [hy] at hy0
    cases hy0
    rw [hbuf]; exact J.bufAl t ht x hx
  have idle : IdleNoFaultA m σ' := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J.idleNoFault c hc
    obtain ⟨y, hy, e, -⟩ := K.tcb _ _ hx
    exact ⟨y, hy, e.trans hf⟩
  have mcp : McpRelA Z.T m (L.mem s') σ' :=
    J.mcp.congrA (fun t ht => ⟨tw t ht _ (by simp) (by simp), tw t ht _ (by simp) (by simp)⟩) (fun t ht x hx => by
      obtain ⟨y, hy, -, -, -, hm, hfl⟩ := K.tcb _ _ hx
      exact ⟨y, hy, hm, hfl.2⟩)
  have ye : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht => by
    unfold yieldA; exact tw t ht _ (by simp) (by simp)
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hc y k h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := J.yieldRel.tcb t ht
      obtain ⟨y, hy, -, -, -, -, hyt⟩ := K.tcb _ _ hx
      exact ⟨y, hy, by rw [ye t ht, hyt.1]; exact e⟩
    · rw [ye t ht] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc t ht h
      obtain ⟨y', k', hy', e'⟩ := K.scF _ _ _ hy
      exact ⟨hC, y', k', hy', e'.trans e⟩
    · obtain ⟨y0, k0, h0, e⟩ := K.scB _ _ _ h
      obtain ⟨t, ht, e1, e2⟩ := J.yieldRel.frm c hc y0 k0 h0 p (e ▸ hp)
      exact ⟨t, ht, e1, by rw [ye t ht]; exact e2⟩
  exact J.of_stepFinURSA w HS SSz Qk hrt hz hcurOf bxi sysl symL userOK j7 sr ep ntfn reply hdr bufCover bufAl idle mcp yr sinv
    sidle runVcpu blkQ schedValid

set_option maxHeartbeats 1000000 in
/-- **`of_ipcStepA` across a body that also writes buffer words and user memory** (module docstring). -/
theorem JStage3A.of_ipcStepUSA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QBlkA (specPtr '' E) (specPtr '' N) σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (K : IpcKeepA σ σ')
    (tw : ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O))
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m :=
  JStage3A.of_ipcStepURSA (J := J) (w := w) (HS := HS) (SSz := SSz) (hz := hz) (hcurOf := hcurOf) (bxi := bxi) (sysl := sysl) (symL := symL) (userOK := userOK) (j7 := j7) (sr := sr) (ep := ep) (ntfn := ntfn) (reply := reply) (hdr := hdr) (K := K) (tw := tw) (sinv := sinv) (sidle := sidle) (runVcpu := runVcpu) (blkQ := blkQ) (schedValid := schedValid) (stack' := stack') (Qk := Qk.toR) (hrt := J.hrt_qblkA Qk)

set_option maxHeartbeats 1000000 in
/-- `of_ipcStepUSA` for a step shrinking the endpoint and notification queues (`QSendA`). -/
theorem JStage3A.of_ipcStepUA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QSendA σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (K : IpcKeepA σ σ')
    (tw : ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O))
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m :=
  JStage3A.of_ipcStepUSA (J := J) (w := w) (HS := HS) (SSz := SSz) (hz := hz) (hcurOf := hcurOf) (bxi := bxi)
    (sysl := sysl) (symL := symL) (userOK := userOK) (j7 := j7) (sr := sr) (ep := ep) (ntfn := ntfn)
    (stack' := stack') (reply := reply) (hdr := hdr) (K := K) (tw := tw) (sinv := sinv) (sidle := sidle)
    (runVcpu := runVcpu) (blkQ := blkQ) (schedValid := schedValid)
    (Qk := QSendA.toBlk J.ipcSorted Qk)


end

end

end Fl4ProofsA64.P3
