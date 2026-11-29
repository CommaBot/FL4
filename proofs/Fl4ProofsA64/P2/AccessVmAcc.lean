/-
# P2 (AArch64): `PathObl.acc` for the VM-fault local path, up to the handler running

AArch64's own text (x86_64's twin is `Fl4Proofs/P2/AccessVmAcc.lean`, whose P1 layer `FaultEntAt` /
`faultEntAt_ofT` / `vm_queue` is not on AArch64). The accepted run of `syscall.handle_vm_fault_local` on the
store guarded to the maximal sets `VmRS K Locks s` / `VmWS K Locks s` (`P2/VmPre.lean`) at its entry state `s`:

* `sfG_keep`, `sfG_fault`, `epFast_keep`: what `set_fault` (`sfG`) and the fast dequeue (`epFast`) keep;
* `vm_qf` (now in `P2/VmRd.lean`): at a state with `BXI`, the receive head of a heap endpoint in the receive state and (when the
  queue goes on) its successor are TCBs of `T`, blocked on receive on that endpoint;
* writable words at `s`: `VmPre.wsNode` (this core's node), `wsHome` (a home field of a TCB homed here),
  `wsObj` / `rsObj` (a word of a locked endpoint / reply object), `rwLink` (the queue links of a thread
  queued on a locked object), `objNeTcb`;
* `VmMid14`: the state the fast path reaches with the handler `Running` (P1's `faultTail2G_eq`);
* **`vm_acc_of_tail`**: the accepted run on `guard st (VmRS K Locks s) (VmWS K Locks s)` ends as the real
  run, given that the tail from the handler `Running` (`faultTail3`: the handler's SC, its scheduler links,
  `switch_to`) does (`htail`, as x86_64's `vm_acc_of_tail`).

Premises: `VmPre`'s (`P2/VmPre.lean`: `hyp` [J], `lk` [P], `hRp` [J], `VmGlue` [P], `VmLayA` [J], …); the
statement's `htail` is a hypothesis (discharged by the tail argument, x86_64's `faultTail3.guardVm`).
-/
import Fl4ProofsA64.P2.AccessVmF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own region InNode InW fld TcbSlot RegionOK GateField TimerField GField
  tcbOwner)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-! ## What `set_fault` and the fast dequeue keep -/

theorem sfG_keep {X : S} {t ty w0 w1 w2 b : U64} (ht : TcbAddr t) (hb : Aligned b)
    (h0 : b ≠ core.num.U64.wrapping_add t 3376#u64) (h1 : b ≠ core.num.U64.wrapping_add t 3384#u64)
    (h2 : b ≠ core.num.U64.wrapping_add t 3392#u64) (h3 : b ≠ core.num.U64.wrapping_add t 3400#u64) :
    L.mem (sfG (L := L) X t ty w0 w1 w2) b = L.mem X b := by
  unfold sfG faultA
  rw [mem_wr_ne' (field_aligned ht (by simp) (by simp)) hb (Ne.symm h3),
    mem_wr_ne' (field_aligned ht (by simp) (by simp)) hb (Ne.symm h2),
    mem_wr_ne' (field_aligned ht (by simp) (by simp)) hb (Ne.symm h1),
    mem_wr_ne' (field_aligned (K := 3376#u64) ht (by simp) (by simp)) hb (Ne.symm h0)]

theorem sfG_fault {X : S} {t ty w0 w1 w2 : U64} (ht : TcbAddr t) :
    L.mem (sfG (L := L) X t ty w0 w1 w2) (faultA t) = ty := by
  have hf : Aligned (faultA t) := field_aligned (K := 3376#u64) ht (by simp) (by simp)
  have ne : ∀ K : U64, K.val < 4096 → K.val ≠ 3376 → core.num.U64.wrapping_add t K ≠ faultA t :=
    fun K hK hne => field_ne ht ht hK (K2 := 3376#u64) (by simp) (fun _ => by simpa using hne)
  unfold sfG
  rw [mem_wr_ne' (field_aligned ht (by simp) (by simp)) hf (ne 3400#u64 (by simp) (by simp)),
    mem_wr_ne' (field_aligned ht (by simp) (by simp)) hf (ne 3392#u64 (by simp) (by simp)),
    mem_wr_ne' (field_aligned ht (by simp) (by simp)) hf (ne 3384#u64 (by simp) (by simp)),
    L.mem_wr_same hf]

theorem epFast_keep {X : S} {ep d b : U64} (hb : Aligned b) (ah : Aligned (epHeadA ep))
    (aT : Aligned (epTSA ep)) (an : Aligned (nextA .Ep d)) (ap : Aligned (prevA .Ep d))
    (af : (L.epQ X ep).end ≠ d → Aligned (prevA .Ep (L.mem X (nextA .Ep d))))
    (nh : b ≠ epHeadA ep) (nt : b ≠ epTSA ep) (nn : b ≠ nextA .Ep d) (np : b ≠ prevA .Ep d)
    (nf : (L.epQ X ep).end ≠ d → b ≠ prevA .Ep (L.mem X (nextA .Ep d))) :
    L.mem (epFast (L := L) X ep d) b = L.mem X b := by
  unfold epFast epW
  dsimp only
  rw [mem_wr_ne' ap hb (Ne.symm np), mem_wr_ne' an hb (Ne.symm nn)]
  by_cases hne : (L.epQ X ep).end = d
  · rw [if_pos hne, mem_wr_ne' aT hb (Ne.symm nt), mem_wr_ne' ah hb (Ne.symm nh)]
  · rw [if_neg hne, mem_wr_ne' aT hb (Ne.symm nt), mem_wr_ne' ah hb (Ne.symm nh),
      mem_wr_ne' (af hne) hb (Ne.symm (nf hne))]

/-! ## Writable words at the entry state -/

variable {A : Type} {ar : machine.Arch A}
variable {K : KLayout} {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {Locks : S → U64 → Prop}
  {s : S}

/-- (gen 9, x86_64 `AccessVmAcc.VmWd`, the same statement) **The words of `VmWS` the accepted VM-fault run writes
besides `STATE`**: node words, endpoint / reply-object words, TCB words off the deciding offsets (`AFFINITY`,
`STATE`, `BLOCK_OBJ`, the timer fields' ends) and SC words other than the one `own` reads (offset 16). -/
def VmWd (K : KLayout) (b : U64) : Prop :=
  (∃ c, region K b = .node c) ∨ (∃ p, region K b = .obj p) ∨
  (∃ t, region K b = .tcb t ∧ b.val - t.val ≠ 3520 ∧ b.val - t.val ≠ 3328 ∧ b.val - t.val ≠ 3336 ∧
    b.val - t.val ≠ 3528 ∧ b.val - t.val ≠ 3568) ∨
  (∃ p, region K b = .sc p ∧ b.val ≠ p.val + 16)

variable (st) in
/-- (gen 9, x86_64 `AccessVmAcc.VmSW`, the same statement) The `STATE` writes of the accepted VM-fault run as a
hypothesis on the store `gS`: a thread of `T` homed on this core (queued at the entry only on a held lock) is
written the values `INACTIVE`, `RUNNING`, `BLOCKED_ON_REPLY` as by `st`. -/
def VmSW (gS : machine.Store S) (T : Set U64) (Locks : S → U64 → Prop) (s : S) : Prop :=
  ∀ d v, d ∈ T → L.mem s (affA d) = L.cpu s →
    (OwnMap.QueuedState (L.mem s (stA d)) → Locks s (L.mem s (blockA d))) →
    (v = sched.TS_INACTIVE ∨ v = sched.TS_RUNNING ∨ v = sched.TS_BLOCKED_ON_REPLY) → SWr gS st d v

section wr
variable (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
include P

theorem VmPre.wsNode (o : U64) (ho : o.val < 4288) (h8 : o.val % 8 = 0) :
    VmWS (st := st) K Locks s (L.nodeAt s (L.cpu s) o) := by
  refine ⟨nodeAt_aligned P.np ho h8, ?_⟩
  unfold WPerm; rw [P.own_node o ho]; rfl

/-- A home field of a TCB homed on this core. -/
theorem VmPre.wsHome {t off : U64} (ht : K.heap t = some .tcb) (haff : L.mem s (affA t) = L.cpu s)
    (h1 : 192 ≤ off.val) (h2 : off.val < 4096) (h8 : off.val % 8 = 0) (hg : ¬ GateField off.val)
    (htm : ¬ TimerField off.val) (hG : ¬ GField off.val) : VmWS (st := st) K Locks s (fld t off) := by
  refine ⟨field_aligned (P.lay.tcbA t ht) h2 h8, ?_⟩
  show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) (fld t off))
  rw [P.own_tcb ht h1 h2]; simp only [tcbOwner, if_neg hg, if_neg htm, if_neg hG]; exact haff

/-- A word of a locked object (endpoint or reply object). -/
theorem VmPre.wsObj {p b : U64} (hr : region K b = .obj p) (ha : Aligned b) (hl : Locks s p) :
    VmWS (st := st) K Locks s b := by
  refine ⟨ha, ?_⟩
  show HeldBy (L.cpu s) (Locks s) (own K (L.mem s) b)
  simp only [own, hr]; exact hl

theorem VmPre.rsObj {p b : U64} (hr : region K b = .obj p) (ha : Aligned b) (hl : Locks s p) :
    VmRS (st := st) K Locks s b :=
  ⟨ha, P.notUser (by rw [hr]; simp), Or.inl (P.wsObj hr ha hl).2⟩

/-- The queue links of a thread queued on a locked object. -/
theorem VmPre.rwLink {y off : U64} (hy : K.heap y = some .tcb) (ho : off.val = 3496 ∨ off.val = 3504)
    (hq : OwnMap.QueuedState (L.mem s (stA y))) (hl : Locks s (L.mem s (blockA y))) :
    VmRS (st := st) K Locks s (fld y off) ∧ VmWS (st := st) K Locks s (fld y off) := by
  have h2 : off.val < 4096 := by omega
  have hg : ¬ GateField off.val := by unfold GateField; omega
  have htm : ¬ TimerField off.val := by unfold TimerField; omega
  have hG : GField off.val := by unfold GField; omega
  have hq' : OwnMap.QueuedState (L.mem s (fld y OwnMap.oSTATE)) := by
    rw [show fld y OwnMap.oSTATE = stA y by rw [stA_eq]; rfl]; exact hq
  have hw : HeldBy (L.cpu s) (Locks s) (own K (L.mem s) (fld y off)) := by
    rw [P.own_tcb hy (by omega) h2]
    simp only [tcbOwner, if_neg hg, if_neg htm, if_pos hG, OwnMap.gOwner, if_pos hq']
    exact hl
  have ha : Aligned (fld y off) := field_aligned (P.lay.tcbA y hy) h2 (by omega)
  exact ⟨⟨ha, P.notUser (by rw [P.lay.tcbw y hy off (by omega) h2]; simp), Or.inl hw⟩, ha, hw⟩

/-- A word of an object region is no TCB word. -/
theorem VmPre.objNeTcb {p b t off : U64} (hr : region K b = .obj p) (ht : K.heap t = some .tcb)
    (h1 : 192 ≤ off.val) (h2 : off.val < 4096) : b ≠ fld t off := fun e => by
  rw [e, P.lay.tcbw t ht off h1 h2] at hr; cases hr

/-- (gen 9) A node word is a `VmWd` word. -/
theorem VmPre.wdNode (o : U64) (ho : o.val < 4288) : VmWd K (L.nodeAt s (L.cpu s) o) :=
  Or.inl ⟨_, P.lay.node _ _ (P.inNode o ho)⟩

/-- (gen 9) A TCB word off the deciding offsets is a `VmWd` word. -/
theorem VmPre.wdTcb {t off : U64} (ht : K.heap t = some .tcb) (h1 : 192 ≤ off.val) (h2 : off.val < 4096)
    (hn : off.val ≠ 3520 ∧ off.val ≠ 3328 ∧ off.val ≠ 3336 ∧ off.val ≠ 3528 ∧ off.val ≠ 3568) :
    VmWd K (fld t off) := by
  have e := P.fldv ht h2
  exact Or.inr (Or.inr (Or.inl ⟨t, P.lay.tcbw t ht off h1 h2, by rw [e]; exact hn.1, by rw [e]; exact hn.2.1,
    by rw [e]; exact hn.2.2.1, by rw [e]; exact hn.2.2.2.1, by rw [e]; exact hn.2.2.2.2⟩))

end wr

/-- (gen 9) An object word is a `VmWd` word. -/
theorem wdObj {p b : U64} (hr : region K b = .obj p) : VmWd K b := Or.inr (Or.inl ⟨p, hr⟩)

/-- (gen 9) An SC word other than offset 16 is a `VmWd` word. -/
theorem wdSc {p b : U64} (hr : region K b = .sc p) (h16 : b.val ≠ p.val + 16) : VmWd K b :=
  Or.inr (Or.inr (Or.inr ⟨p, hr, h16⟩))

/-! ## The accepted run up to its tail -/

variable (st) in
/-- **The state the fast path reaches with the handler `Running`** (P1's `faultTailG_eq` / `faultTail2G_eq`):
`set_fault` to `s2`, the dequeue `epFast`, the buffer lookup, `set_mrs_fault`, `MSG_INFO`, `BADGE`, then the
reply and state words (`fS10`, `fS13`, the handler `Running`). -/
def VmMid14 (ar : machine.Arch A) (X1 : S) (a1 : A) (t : U64) (f : error.Fault) (ptr badge d rr : U64)
    (s14 : S) : Prop :=
  ∃ s2 rb sent S6 S7 S8 mi, faults.set_fault st X1 t f = ok s2 ∧
    msg.lookup_ipc_buffer st (epFast (L := L) s2 ptr d) true d = ok rb ∧
    faults.set_mrs_fault st ar (epFast (L := L) s2 ptr d) a1 t d rb = ok (sent, S6) ∧
    msginfo.MessageInfo.new fl4_abi.consts.fault.VMFault 0#u64 0#u64 sent = ok mi ∧
    msg.set_msg_info st S6 d mi = ok S7 ∧ obj.Tcb.set_reg st d S7 layout.reg.BADGE badge = ok S8 ∧
    s14 = L.wr (fS13 (L := L) (fS10 (L := L) S8 d rr) t rr) (stA d) sched.TS_RUNNING

set_option maxHeartbeats 4000000 in
/-- (gen 9: generalised from the guarded store, x86_64 `vm_acc_of_tail`'s shape) **The accepted VM-fault local
path on any store `gS`** answering `VmRS K Locks s` words as `st`, writes of the `VmWd` words of `VmWS K Locks s`
as `st` (`hW`) and the `STATE` writes (`VmSW`), given its tail from the handler `Running` (`htail`) agrees on
`gS`: the run ends as the real run. -/
theorem vm_acc_of_tailG (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    {gS : machine.Store S} {W : U64 → Prop} [GRd gS st (VmRS (st := st) K Locks s)] [GWr gS st W]
    (hW : ∀ b, VmWd K b → VmWS (st := st) K Locks s b → W b) (hSW : VmSW st gS T Locks s)
    {a : A} {addr code : U64} {r : Bool × S × A}
    (htail : ∀ X1 a1 ptr badge d rr ins s14, sched.update_timestamp st ar s a = ok (X1, a1) →
      FaultChecks st X1 (L.curW X1) ptr badge d rr →
      VmMid14 st ar X1 a1 (L.curW X1) (error.Fault.VmFault addr code ins) ptr badge d rr s14 →
      faultTail3 st ar s14 a1 d = ok r →
      faultTail3 gS ar s14 a1 d = ok r)
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local gS ar s a addr code = ok r := by
  obtain ⟨b0, s', a'⟩ := r
  simp only at hr
  subst hr
  refine vm_local_gs_of
    (P.rdNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME]))
    (hW _ (P.wdNode _ (by simp [layout.node.CUR_TIME]))
      (P.wsNode _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])))
    (P.rdNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED]))
    (hW _ (P.wdNode _ (by simp [layout.node.CONSUMED]))
      (P.wsNode _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])))
    (fun X1 a1 eu => vm_rdOf hA P eu) (vm_headRd_acc hA P h) ?_ h
  intro X1 a1 f eu ⟨ins, ef⟩ ptr badge d rr C hk
  subst ef
  have eu0 := eu
  obtain ⟨⟨n, a2⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  rw [update_timestamp_ok ar P.np hn] at eu
  obtain ⟨eX, -⟩ := Prod.mk.inj (ok_inj_ff eu)
  subst eX
  have HY := P.hyp a _ a1 eu0
  have hlk := P.lk a _ a1 ptr badge d rr eu0 C
  have htl := fun s14 => htail _ a1 ptr badge d rr ins s14 eu0 C
  obtain ⟨sl, x, y, g, gr, hsl, hcap, -⟩ := C.cap
  obtain ⟨-, -, aTS, aHd, rTS, rHd, -⟩ := P.epAt eu0 hsl hcap
  have hpH : H ptr = some .ep := by
    have h1 := HY.cap
    rw [hsl, WP.spec_ok, hcap, WP.spec_ok] at h1
    exact h1.1 ptr badge x y g gr rfl
  have hst1 : L.epState (utW (L := L) s n) ptr = obj.EP_RECV :=
    ok_inj_ff ((eq_of_spec_fd (obj.Ep.state.spec _ ptr)).symm.trans C.ep)
  have hhd : d = L.mem (utW (L := L) s n) (epHeadA ptr) := ok_inj_ff (C.head.symm.trans (ep_head_ok _ ptr))
  have Q := vm_qf HY.bxi hpH hst1 hhd
  obtain ⟨hdT, hdb, hds⟩ := Q d (Or.inl rfl)
  have hrr : rr = L.mem (utW (L := L) s n) (replyA d) :=
    ok_inj_ff (C.reply.symm.trans (eq_of_spec_fd (obj.Tcb.reply_obj.spec _ d)))
  have hrR : rr ∈ Rp := by
    rw [hrr]; exact (HY.bxi.2.2.1.2.1.recv d hdT hds (by rw [← hrr]; exact C.r0)).1
  have hrP := HY.bxi.2.2.1.1.rp rr hrR
  have HF := here_facts (L := L) C.here
  -- the current thread and the handler at the entry state
  have et : L.curW (utW (L := L) s n) = L.curW s := P.utCur n
  rw [et] at hk ⊢
  simp only [et] at htl
  have ht := P.hT _ P.cT
  have htA := P.lay.tcbA _ ht
  have hdK := P.hT d hdT
  have hdA := P.lay.tcbA d hdK
  have hTk : ∀ y ∈ T, ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 →
      L.mem (utW (L := L) s n) (fld y off) = L.mem s (fld y off) :=
    fun y hy off h1 h2 h8 => P.utTcb n (P.hT y hy) h1 h2 h8
  have hdaff : L.mem s (affA d) = L.cpu s := by
    have e : L.mem (utW (L := L) s n) (affA d) = L.mem s (affA d) := hTk d hdT 3520#u64 (by simp) (by simp) (by simp)
    rw [← e, HF.aff, utW_cpu]
  have qst : ∀ y ∈ T, L.mem (utW (L := L) s n) (stA y) = sched.TS_BLOCKED_ON_RECV →
      L.mem (utW (L := L) s n) (blockA y) = ptr →
      OwnMap.QueuedState (L.mem s (stA y)) ∧ Locks s (L.mem s (blockA y)) := by
    intro y hy h1 h2
    have e1 : L.mem (utW (L := L) s n) (stA y) = L.mem s (stA y) := by
      rw [stA_eq]; exact hTk y hy 3328#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem (utW (L := L) s n) (blockA y) = L.mem s (blockA y) := by
      rw [blockA_eq]; exact hTk y hy 3336#u64 (by simp) (by simp) (by simp)
    rw [← e1, h1, ← e2, h2]
    exact ⟨by unfold OwnMap.QueuedState; simp [sched.TS_BLOCKED_ON_RECV], hlk.1⟩
  have ld := qst d hdT hds hdb
  have htq : ¬ OwnMap.QueuedState (L.mem s (stA (L.curW s))) := by
    have e1 : L.mem (utW (L := L) s n) (stA (L.curW s)) = L.mem s (stA (L.curW s)) := by
      rw [stA_eq]; exact hTk _ P.cT 3328#u64 (by simp) (by simp) (by simp)
    have hnb := HY.nb
    rw [P.utCur n, e1] at hnb
    intro hq
    apply hnb
    unfold OwnMap.QueuedState at hq
    unfold Blocked
    rcases hq with hq | hq
    · have e : sched.TS_BLOCKED_ON_RECV.val = 3 := by simp [sched.TS_BLOCKED_ON_RECV]
      exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [hq, e])))
    · have e : sched.TS_BLOCKED_ON_NTFN.val = 6 := by simp [sched.TS_BLOCKED_ON_NTFN]
      exact Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [hq, e])))
  have wH : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VmRS (st := st) K Locks s (fld (L.curW s) off) ∧ VmWS (st := st) K Locks s (fld (L.curW s) off) :=
    fun off h1 h2 h8 hg htm hG => ⟨P.rdHome ht P.curAff h1 h2 h8 hg htm hG, P.wsHome ht P.curAff h1 h2 h8 hg htm hG⟩
  have wD : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VmRS (st := st) K Locks s (fld d off) ∧ VmWS (st := st) K Locks s (fld d off) :=
    fun off h1 h2 h8 hg htm hG => ⟨P.rdHome hdK hdaff h1 h2 h8 hg htm hG, P.wsHome hdK hdaff h1 h2 h8 hg htm hG⟩
  -- `set_fault`
  have h2 := set_fault_vm (st := st) (utW (L := L) s n) (L.curW s) addr code ins
  generalize hs2 : sfG (L := L) (utW (L := L) s n) (L.curW s) fl4_abi.consts.fault.VMFault addr code
    (if ins then 1#u64 else 0#u64) = s2 at h2
  have k2 : ∀ b, Aligned b → (∀ K : U64, (K = 3376#u64 ∨ K = 3384#u64 ∨ K = 3392#u64 ∨ K = 3400#u64) →
      b ≠ core.num.U64.wrapping_add (L.curW s) K) → L.mem s2 b = L.mem (utW (L := L) s n) b := by
    intro b hb hne
    rw [← hs2]
    exact sfG_keep htA hb (hne _ (Or.inl rfl)) (hne _ (Or.inr (Or.inl rfl))) (hne _ (Or.inr (Or.inr (Or.inl rfl))))
      (hne _ (Or.inr (Or.inr (Or.inr rfl))))
  have kObj : ∀ b, Aligned b → region K b = .obj ptr → L.mem s2 b = L.mem (utW (L := L) s n) b :=
    fun b hb hr => k2 b hb fun K hK => P.objNeTcb (t := L.curW s) (off := K) hr ht
      (by rcases hK with rfl | rfl | rfl | rfl <;> simp) (by rcases hK with rfl | rfl | rfl | rfl <;> simp)
  have kFld : ∀ y, TcbAddr y → ∀ K' : U64, K'.val < 4096 → K'.val % 8 = 0 → 3400 < K'.val →
      L.mem s2 (core.num.U64.wrapping_add y K') = L.mem (utW (L := L) s n) (core.num.U64.wrapping_add y K') :=
    fun y hy K' h1 h8 h3 => k2 _ (field_aligned hy h1 h8) fun K hK => field_ne hy htA h1
      (by rcases hK with rfl | rfl | rfl | rfl <;> simp)
      (fun _ => by rcases hK with rfl | rfl | rfl | rfl <;> simp <;> omega)
  have eQ : L.epQ s2 ptr = L.epQ (utW (L := L) s n) ptr := by
    unfold LawfulStore.epQ; rw [kObj _ aHd rHd, kObj _ aTS rTS]
  have eNx : L.mem s2 (nextA .Ep d) = L.mem (utW (L := L) s n) (nextA .Ep d) :=
    kFld d hdA 3496#u64 (by simp) (by simp) (by simp)
  -- the dequeue's words
  have hsucc : (L.epQ s2 ptr).end ≠ d → L.mem s2 (nextA .Ep d) ∈ T ∧
      OwnMap.QueuedState (L.mem s (stA (L.mem s2 (nextA .Ep d)))) ∧
      Locks s (L.mem s (blockA (L.mem s2 (nextA .Ep d)))) := by
    intro hne
    rw [eQ] at hne
    rw [eNx]
    obtain ⟨hyT, hyb, hys⟩ := Q _ (Or.inr ⟨hne, rfl⟩)
    exact ⟨hyT, qst _ hyT hys hyb⟩
  have wWH : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val → off.val ≠ 3328 → off.val ≠ 3336 → W (fld (L.curW s) off) :=
    fun off h1 h2 h8 hg htm hG h28 h36 => hW _ (P.wdTcb ht h1 h2 ⟨by unfold GateField at hg; omega, h28, h36,
      by unfold TimerField at htm; omega, by unfold TimerField at htm; omega⟩) (wH off h1 h2 h8 hg htm hG).2
  rw [faultTailG.guard_pre (gS := gS) ar
    (utW (L := L) s n) a1 (L.curW s) _ _ ptr badge d rr h2
    ⟨(wWH 3376#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp)),
     (wWH 3384#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp)),
     (wWH 3392#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp)),
     (wWH 3400#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp)),
     (wWH 3408#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp)),
     (wWH 3416#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp)),
     (wWH 3424#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
       (by simp) (by simp))⟩
    (P.rsObj rTS aTS hlk.1) (hW _ (wdObj rHd) (P.wsObj rHd aHd hlk.1)) (hW _ (wdObj rTS) (P.wsObj rTS aTS hlk.1))
    (P.rwLink hdK (off := 3496#u64) (by simp) ld.1 ld.2).1
    (fun hne => by
      obtain ⟨hyT, hq, hl⟩ := hsucc hne
      exact hW _ (P.wdTcb (P.hT _ hyT) (off := 3504#u64) (by simp) (by simp) (by simp))
        (P.rwLink (P.hT _ hyT) (off := 3504#u64) (by simp) hq hl).2)
    (hW _ (P.wdTcb hdK (off := 3496#u64) (by simp) (by simp) (by simp))
      (P.rwLink hdK (off := 3496#u64) (by simp) ld.1 ld.2).2)
    (hW _ (P.wdTcb hdK (off := 3504#u64) (by simp) (by simp) (by simp))
      (P.rwLink hdK (off := 3504#u64) (by simp) ld.1 ld.2).2)]
  rw [faultTailG_eq st ar a1 (L.curW s) _ _ ptr badge d rr h2] at hk
  have hk0 := hk
  unfold faultTail2G at hk
  obtain ⟨rb, hbuf, k1⟩ := bind_eq_ok hk
  obtain ⟨⟨sent, S6⟩, hmrs, k3⟩ := bind_eq_ok k1
  try simp only [uncurry_apply_pair] at k3
  obtain ⟨mi, hmi, k4⟩ := bind_eq_ok k3
  obtain ⟨S7, hS7, k5⟩ := bind_eq_ok k4
  obtain ⟨S8, hS8, -⟩ := bind_eq_ok k5
  rw [faultTail2G_eq ar _ a1 (L.curW s) _ d rr badge hbuf hmrs hmi hS7 hS8] at hk0
  -- the fault type at the dequeue's state
  have hty : obj.Tcb.fault_type st (L.curW s) (epFast (L := L) s2 ptr d) = ok fl4_abi.consts.fault.VMFault := by
    rw [fault_type_ok]
    have hfA : Aligned (faultA (L.curW s)) := field_aligned (K := 3376#u64) htA (by simp) (by simp)
    have nT : ∀ y, TcbAddr y → ∀ K' : U64, K'.val < 4096 → 3400 < K'.val →
        faultA (L.curW s) ≠ core.num.U64.wrapping_add y K' :=
      fun y hy K' h1 h3 => field_ne htA hy (K1 := 3376#u64) (by simp) h1 (fun _ => by simp; omega)
    have nE : ∀ b, region K b = .obj ptr → faultA (L.curW s) ≠ b := fun b hr e =>
      P.objNeTcb (t := L.curW s) (off := 3376#u64) hr ht (by simp) (by simp) e.symm
    rw [epFast_keep hfA aHd aTS (field_aligned (K := 3496#u64) hdA (by simp) (by simp))
      (field_aligned (K := 3504#u64) hdA (by simp) (by simp))
      (fun hne => field_aligned (K := 3504#u64) (P.lay.tcbA _ (P.hT _ (hsucc hne).1)) (by simp) (by simp))
      (nE _ rHd) (nE _ rTS) (nT d hdA 3496#u64 (by simp) (by simp)) (nT d hdA 3504#u64 (by simp) (by simp))
      (fun hne => nT _ (P.lay.tcbA _ (P.hT _ (hsucc hne).1)) 3504#u64 (by simp) (by simp)),
      ← hs2, sfG_fault htA]
  have hrK : K.heap rr = some .reply := P.hRp rr hrR
  have hrt : region K (core.num.U64.wrapping_add rr layout.reply.TCB) = .obj rr := by
    have hv : (rTcbA rr).val = rr.val := rTcbA_val hrP
    exact P.lay.rpw rr hrK _ ⟨by unfold rTcbA at hv; omega, by unfold rTcbA at hv; omega⟩
  have hra : Aligned (core.num.U64.wrapping_add rr layout.reply.TCB) := by
    have hv : (rTcbA rr).val = rr.val := rTcbA_val hrP
    unfold rTcbA at hv; unfold Aligned; omega
  have hreg : ∀ q : U64, q.val < 384 → W (regA d q) := by
    intro q hq
    obtain ⟨K', hK', e⟩ := regA_eq hdA hq
    rw [e]
    exact hW _ (P.wdTcb hdK (off := K') (by omega) (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩)
      (wD K' (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).2
  have hregT : ∀ q : U64, q.val < 384 → VmRS (st := st) K Locks s (regA (L.curW s) q) := by
    intro q hq
    obtain ⟨K', hK', e⟩ := regA_eq htA hq
    rw [e]
    exact (wH K' (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).1
  rw [faultTail2G.guard_vm (gS := gS) ar
    _ a1 (L.curW s) _ d rr badge hbuf hmrs hmi hS7 hS8
    (P.rdGate hdK (off := 3512#u64) (by simp) (by simp) (by simp) (by simp [GateField]))
    (fun sl' hsl' => P.rdTslot hdK hsl' (by simp [layout.tcb.SLOT_BUFFER])) hty
    (wH 3376#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (wH 3384#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (wH 3392#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (wH 3400#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])).1
    (hregT _ (by simp [layout.reg.FAULT_IP]))
    (fun i q hi hq => by
      have hq4 : q.val < 384 := by
        unfold msg.msg_register at hq
        by_cases h0 : i = 0#u64
        · rw [if_pos h0] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X2]
        · rw [if_neg h0] at hq
          by_cases h1 : i = 1#u64
          · rw [if_pos h1] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X3]
          · rw [if_neg h1] at hq
            by_cases h2 : i = 2#u64
            · rw [if_pos h2] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X4]
            · rw [if_neg h2] at hq; rw [← ok_inj_ff hq]; simp [layout.reg.X5]
      exact hreg q hq4)
    (hreg _ (by simp [layout.reg.MSG_INFO, layout.reg.X1])) (hreg _ (by simp [layout.reg.BADGE, layout.reg.X0]))
    (hW _ (wdObj hrt) (P.wsObj hrt hra hlk.2))
    (fun v hv => hSW d v hdT hdaff (fun _ => ld.2) (hv.elim Or.inl fun h => Or.inr (Or.inl h)))
    (hSW _ _ P.cT P.curAff (fun hq => absurd hq htq) (Or.inr (Or.inr rfl)))
    (wWH 3360#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
      (by simp) (by simp))]
  exact htl _ ⟨s2, rb, sent, S6, S7, S8, mi, h2, hbuf, hmrs, hmi, hS7, hS8, rfl⟩ hk0

/-- **The accepted VM-fault local path on the guarded store**, given its tail from the handler `Running`
(`htail`) agrees there: the run ends as the real run (`vm_acc_of_tailG` at `guard`). -/
theorem vm_acc_of_tail (hA : P0.ArchTotal ar) (P : VmPre st ar K T Cs Ω U H Sg Rp Scs Nt Z Ac Locks s)
    {a : A} {addr code : U64} {r : Bool × S × A}
    (htail : ∀ X1 a1 ptr badge d rr ins s14, sched.update_timestamp st ar s a = ok (X1, a1) →
      FaultChecks st X1 (L.curW X1) ptr badge d rr →
      VmMid14 st ar X1 a1 (L.curW X1) (error.Fault.VmFault addr code ins) ptr badge d rr s14 →
      faultTail3 st ar s14 a1 d = ok r →
      faultTail3 (guard st (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s)) ar s14 a1 d = ok r)
    (h : syscall.handle_vm_fault_local st ar s a addr code = ok r) (hr : r.1 = true) :
    syscall.handle_vm_fault_local (guard st (VmRS (st := st) K Locks s) (VmWS (st := st) K Locks s)) ar s a
      addr code = ok r :=
  vm_acc_of_tailG hA P (fun _ _ hb => hb) (fun d v hd haff _ _ => SWr.of_W (by
    show VmWS (st := st) K Locks s (stA d)
    rw [stA_eq]
    exact P.wsHome (P.hT d hd) haff (off := 3328#u64) (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField]))) htail h hr

end

end Fl4ProofsA64.P2.PathObl
