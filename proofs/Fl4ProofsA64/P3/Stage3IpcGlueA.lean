/-
P3 (aarch64, A64-P3 Stage 3, Lift 2): **the shared record glue of the IPC arms** (`JStage3A` across an operation body).

* **`JStage3A.of_stepFinA`**: `JStage3A.of_schedWrN` with the facts every body gets the same way derived here: the
  system invariants (`SysInvA`, from the final `BXI` / `SysL` / `UserOK` and the kept VSpace words), the scheduler
  queues (`SchedQueuesInv`, from `BXI` and `SchedSRA`'s lists), `PoolOff`, `ScCovA`, `J5A` and `J7A`'s change of the
  queue ghosts. The body supplies what it changes: `SchedSRA`, the endpoint / notification relations, reply stacks,
  buffer coverage, `mcp`, yield, the spec invariants, `RunVcpuInv`, `BlkQueuedA`, `SchedValidA`.
* **`IpcKeepA`**: the TCB and SC fields no IPC body changes (fault, IPC frame and buffer, `mcp`, yield links).
* **`JStage3A.of_ipcStepA`**: `of_stepFinA` with buffer coverage, buffer alignment, idle fault, `mcp` and yield derived
  from `IpcKeepA` and the kept TCB words (offsets below 224, 3440, 3472, 3512).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3SchedWrNA
import Fl4ProofsA64.P3.Stage3FinA
import Fl4ProofsA64.P3.EpSendRecvA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The scheduler invariant at `SchedCoreA`'s queue lists**: the lists memory holds. -/
theorem SchedQueuesInv.reCoreA {T Cs Ω : Set U64} {H : Heap} {s : S} {Q Q' : U64 → U64 → List U64}
    {R R' : U64 → List U64} (h : SchedQueuesInv st T Cs Ω H s Q' R') (c : SchedCoreA st T Cs s Q R) :
    SchedQueuesInv st T Cs Ω H s Q R := by
  have eQ : ∀ k ∈ Cs, ∀ p : U64, p.val < 256 → Q k p = Q' k p := fun k hk p hp =>
    QueueRel.unique c.tcbs ((c.ready k hk).1.rel p hp) ((h.ready k hk).1.rel p hp)
  have eR : ∀ k ∈ Cs, R k = R' k := fun k hk => QueueRel.unique c.tcbs (c.release k hk) (h.release k hk)
  exact
    { tcbs := c.tcbs, nodes := c.nodes, cur := h.cur, aff := c.aff, prio := c.prio, ready := c.ready,
      release := c.release, inQ := c.inQ, inR := c.inR, queued := c.queued, released := c.released, excl := c.excl,
      action := h.action
      runQ := fun k hk p hp t ht => h.runQ k hk p hp t (eQ k hk p hp ▸ ht)
      runR := fun k hk t ht => h.runR k hk t (eR k hk ▸ ht)
      actOK := fun ha => ⟨(h.actOK ha).1, fun k hk => eR k hk ▸ (h.actOK ha).2 k hk⟩
      eps := h.eps, curT := h.curT, idleT := h.idleT, ksOut := h.ksOut, omega := h.omega, inqLt := h.inqLt }

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {ar : machine.Arch A} {nA : U64} {s s' : S} {a : A} {σ σ' : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState} {Q : U64 → U64 → List U64} {Rl : U64 → List U64}
  {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across an operation body** (module docstring). -/
theorem JStage3A.of_stepFinA {Ac' : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {stack' : U64 → List U64}
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (bufCover : BufCover st Z.T Bf s' σ') (bufAl : UtBufAlA Z.T σ')
    (idleNoFault : IdleNoFaultA m σ') (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ')
    (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c := by exact fun _ _ h => h) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m := by
  have kb : L.ksb s' = L.ksb s := w.1
  have osk : OSKeep st OS s s' := J.osKeep_stepNA w
  have vsr : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine w.mem_eq (J.vsOk.al b hb) ?_
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA J.vsOk hb h
  have sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s' :=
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
      refine w.mem_eq ?_ (J.asid_offStepNA (by omega) (by omega))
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
        exact w.mem_eq hal (J.irq_offStepNA hi))⟩, J.j5.2.1,
      fun y hy hn => by rw [osk.capA hy]; exact J.j5.2.2 y hy hn⟩
  exact JStage3A.of_schedWrN J (hsub := hsub) (Q := Q) (Rl := Rl) (curOf := curOf) (curScOf := curScOf) (a' := a) w HS SSz Qk hum
    J.j.1.ar hcurOf bufAl sys sq poolOff sr scCov ep ntfn reply bufCover idleNoFault mcp yieldRel sinv sidle runVcpu
    blkQ symL schedValid j5 j7

/-- **The TCB and SC fields an IPC body keeps** (module docstring). -/
structure IpcKeepA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbFault = x.tcbFault ∧
    y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer ∧ y.tcbMcpriority = x.tcbMcpriority ∧
    y.tcbYieldTo = x.tcbYieldTo ∧ y.tcbFlags = x.tcbFlags
  scF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scYieldFrom = y.scYieldFrom
  scB : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scYieldFrom = y.scYieldFrom

/-- (integration round 2) `IpcKeepA` without the TCB flags. -/
structure IpcKeepFA (σ σ' : Fl4SpecA64.State Unit) : Prop where
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbFault = x.tcbFault ∧
    y.tcbIpcframe = x.tcbIpcframe ∧ y.tcbIpcBuffer = x.tcbIpcBuffer ∧ y.tcbMcpriority = x.tcbMcpriority ∧
    y.tcbYieldTo = x.tcbYieldTo
  scF : ∀ p y k, σ.kheap p = some (.schedContext y k) →
    ∃ y' k', σ'.kheap p = some (.schedContext y' k') ∧ y'.scYieldFrom = y.scYieldFrom
  scB : ∀ p y' k', σ'.kheap p = some (.schedContext y' k') →
    ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y'.scYieldFrom = y.scYieldFrom

theorem IpcKeepA.toF {σ σ' : Fl4SpecA64.State Unit} (K : IpcKeepA σ σ') : IpcKeepFA σ σ' :=
  ⟨fun p x h => by obtain ⟨y, hy, a1, a2, a3, a4, a5, -⟩ := K.tcb p x h; exact ⟨y, hy, a1, a2, a3, a4, a5⟩, K.scF, K.scB⟩

theorem IpcKeepFA.trans {σ1 σ2 σ3 : Fl4SpecA64.State Unit} (h1 : IpcKeepFA σ1 σ2) (h2 : IpcKeepFA σ2 σ3) :
    IpcKeepFA σ1 σ3 :=
  ⟨fun p x h => by
      obtain ⟨y, hy, a1, a2, a3, a4, a5⟩ := h1.tcb p x h
      obtain ⟨z, hz, b1, b2, b3, b4, b5⟩ := h2.tcb p y hy
      exact ⟨z, hz, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩,
    fun p y k h => by
      obtain ⟨y', k', h', e⟩ := h1.scF p y k h
      obtain ⟨y'', k'', h'', e'⟩ := h2.scF p y' k' h'
      exact ⟨y'', k'', h'', e'.trans e⟩,
    fun p y k h => by
      obtain ⟨y', k', h', e⟩ := h2.scB p y k h
      obtain ⟨y'', k'', h'', e'⟩ := h1.scB p y' k' h'
      exact ⟨y'', k'', h'', e.trans e'⟩⟩

/-- A step keeping every TCB and SC object. -/
theorem IpcKeepA.of_objs {σ σ' : Fl4SpecA64.State Unit}
    (ht : ∀ p x, σ.kheap p = some (.tcb x) → σ'.kheap p = some (.tcb x))
    (hf : ∀ p y k, σ.kheap p = some (.schedContext y k) → σ'.kheap p = some (.schedContext y k))
    (hb : ∀ p y k, σ'.kheap p = some (.schedContext y k) → σ.kheap p = some (.schedContext y k)) :
    IpcKeepA σ σ' :=
  ⟨fun p x h => ⟨x, ht p x h, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun p y k h => ⟨y, k, hf p y k h, rfl⟩,
    fun p y k h => ⟨y, k, hb p y k h, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- (integration round 2) `of_ipcStepA` with the MCP / flags relation given at the post state and `IpcKeepFA` (the TCB
flags may change: TCB SetFlags). -/
theorem JStage3A.of_ipcStepFlA {Ac' : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (K : IpcKeepFA σ σ') (mcp : McpRelA Z.T m (L.mem s') σ')
    (tw : ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O))
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m := by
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
  have ye : ∀ t ∈ Z.T, L.mem s' (yieldA t) = L.mem s (yieldA t) := fun t ht => by
    unfold yieldA; exact tw t ht _ (by simp) (by simp)
  have yr : YieldRelA Z.T Z.C m (L.mem s') σ' := by
    refine ⟨fun t ht => ?_, fun t ht h => ?_, fun c hc y k h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := J.yieldRel.tcb t ht
      obtain ⟨y, hy, -, -, -, -, hyt⟩ := K.tcb _ _ hx
      exact ⟨y, hy, by rw [ye t ht, hyt]; exact e⟩
    · rw [ye t ht] at h ⊢
      obtain ⟨hC, y, k, hy, e⟩ := J.yieldRel.toSc t ht h
      obtain ⟨y', k', hy', e'⟩ := K.scF _ _ _ hy
      exact ⟨hC, y', k', hy', e'.trans e⟩
    · obtain ⟨y0, k0, h0, e⟩ := K.scB _ _ _ h
      obtain ⟨t, ht, e1, e2⟩ := J.yieldRel.frm c hc y0 k0 h0 p (e ▸ hp)
      exact ⟨t, ht, e1, by rw [ye t ht]; exact e2⟩
  exact J.of_stepFinA w HS SSz Qk hum hcurOf bxi sysl symL userOK j7 sr ep ntfn reply bufCover bufAl idle mcp yr sinv
    sidle runVcpu blkQ schedValid


set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across an IPC body** (module docstring). -/
theorem JStage3A.of_ipcStepA {Ac' : Set U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (bxi : BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' σ' m)
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (K : IpcKeepA σ σ')
    (tw : ∀ t ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3440 ∨ O.val = 3472 ∨ O.val = 3512 ∨ O.val = 3456 → O.val % 8 = 0 →
      L.mem s' (wa t O) = L.mem s (wa t O))
    (sinv : SInvXA σ' m n) (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (schedValid : SchedValidA σ') :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a σ' m :=
  J.of_ipcStepFlA w HS SSz Qk hum hcurOf bxi sysl symL userOK j7 sr ep ntfn reply K.toF
    (J.mcp.congrA (fun t ht => ⟨tw t ht _ (by simp) (by simp), tw t ht _ (by simp) (by simp)⟩) fun t ht x hx => by
      obtain ⟨y, hy, -, -, -, hm, -, hfl⟩ := K.tcb _ _ hx
      exact ⟨y, hy, hm, hfl⟩)
    (fun t ht O h h8 => tw t ht O (by rcases h with h | h | h | h <;> simp [h]) h8) sinv sidle runVcpu blkQ schedValid

end

end

end Fl4ProofsA64.P3
