/-
P3 (aarch64, A64-P3 Lift 1b, 4b): **the error reply's record walk** (`syscall.reply_error`, x86 P3/ReplyFailX and
XTopJointReplyTail).

* `error_codeA`, `error_mrs_genA`: FL4's label and message words of a `SysError` related to l4v's `SyscallError`
  (`VsErrRelA`) are `msgFromSyscallError`'s.
* `tcbRegW_viewsA`, `bufWordW_viewsA`: a write of a register word or of a tracked IPC-buffer word keeps the merged
  IPC views (`TcbIpcViewsA`), with the spec's register write / user-memory store.
* `replyErr_walkA`: `reply_error` of a record TCB (badge register, message registers and buffer words, the debug word,
  the message info) is one outcome of `fl4ReplyFromKernelError true`, keeping the views; only the TCB's registers and
  tracked buffer words are written, and user memory only inside the TCB's receive buffer.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.Stage3ReplyErrBufA
import Fl4ProofsA64.P3.Stage3ReplyOneA
import Fl4ProofsA64.P3.EpFaultCapA
import Fl4ProofsA64.P3.TcbRegViewA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section words
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **FL4's error label is l4v's.** -/
theorem error_codeA (e : error.SysError) (e' : SyscallError) (h : VsErrRelA (.Sys e) e') :
    ∃ c : U64, error.SysError.code e = ok c ∧ c.bv = (msgFromSyscallError e').1 ∧
      c.bv &&& Fl4SpecA64.mask msgLabelBits = c.bv := by
  have key : ∀ c : U64, c.val ≤ 10 → c.bv &&& Fl4SpecA64.mask msgLabelBits = c.bv := fun c hc => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (Fl4SpecA64.mask msgLabelBits : BitVec 64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (show c.val < 2 ^ 52 by omega)
  rcases h with h | ⟨n, he, rfl⟩
  · cases e <;> cases e' <;> simp only [SysErrRelA] at h <;>
      refine ⟨_, rfl, ?_, key _ ?_⟩ <;>
      (unfold_projs
       simp [msgFromSyscallError, fl4_abi.consts.error.InvalidArgument, fl4_abi.consts.error.IllegalOperation,
         fl4_abi.consts.error.RangeError, fl4_abi.consts.error.AlignmentError, fl4_abi.consts.error.FailedLookup,
         fl4_abi.consts.error.TruncatedMessage, fl4_abi.consts.error.DeleteFirst, fl4_abi.consts.error.RevokeFirst,
         fl4_abi.consts.error.NotEnoughMemory])
  · cases he
    refine ⟨_, rfl, ?_, key _ ?_⟩ <;> simp [msgFromSyscallError, fl4_abi.consts.error.InvalidCapability]

/-- A related lookup failure's words are l4v's `msg_from_lookup_failure`. -/
theorem lfMsg_relA {lf : error.LookupFault} {lf' : LookupFailure} (h : LookupFaultRelA lf lf') :
    ((fl4LfMsgA lf).map UScalar.bv : List Word) = msgFromLookupFailure lf' := by
  cases lf <;> cases lf' <;> simp only [LookupFaultRelA] at h
  · rfl
  · subst h
    simp only [fl4LfMsgA, List.map_cons, List.map_nil, msgFromLookupFailure, List.cons.injEq, and_true]
    exact ⟨rfl, bv_ofNat_valA _ rfl⟩
  · obtain ⟨rfl, rfl⟩ := h
    simp only [fl4LfMsgA, List.map_cons, List.map_nil, msgFromLookupFailure, List.cons.injEq, and_true]
    exact ⟨rfl, bv_ofNat_valA _ rfl, bv_ofNat_valA _ rfl⟩
  · rename_i g left gs left' g'
    obtain ⟨rfl, rfl, hg, hgs, -⟩ := h
    simp only [fl4LfMsgA, List.map_cons, List.map_nil, msgFromLookupFailure, List.cons.injEq, and_true]
    refine ⟨rfl, bv_ofNat_valA _ rfl, ?_, ?_⟩
    · rw [ofBl_bitsOfA _ _ (by omega), Nat.mod_eq_of_lt hg]
      exact bv_ofNat_valA _ rfl
    · rw [length_bitsOfA]
      exact bv_ofNat_valA _ rfl

/-- **`error_mrs` writes l4v's error message** under a message invariant `I`. -/
theorem error_mrs_genA {I : S → List Word → Prop} {t buf : U64} {g : Nat → Nat} (hset : SetMrLawA st I t buf g)
    (hg0 : g 0 = 0) {s : S} (hI : I s []) (e : error.SysError) (e' : SyscallError) (h : VsErrRelA (.Sys e) e') :
    syscall.error_mrs st s t buf e ⦃ r => r.1.val = g (msgFromSyscallError e').2.length ∧
      I r.2 (msgFromSyscallError e').2 ⦄ := by
  have one : ∀ v : U64, msg.set_mr st s t buf 0#u64 v ⦃ r => r.1.val = g 1 ∧ I r.2 [v.bv] ⦄ := fun v =>
    hset s [] hI 0#u64 rfl (by simp) v
  have none0 : (ok (0#u64, s) : Result (U64 × S)) ⦃ r => r.1.val = g 0 ∧ I r.2 [] ⦄ := by
    rw [WP.spec_ok]; exact ⟨by rw [hg0]; rfl, hI⟩
  unfold syscall.error_mrs
  rcases h with h | ⟨n, he, rfl⟩
  swap
  · cases he
    refine WP.spec_mono (one n) fun r hr => ?_
    simp only [msgFromSyscallError]
    rw [← bv_ofNat_valA n rfl]
    exact hr
  cases e <;> cases e' <;> simp only [SysErrRelA] at h
  case InvalidArgument.invalidArgument a n =>
    subst h
    refine WP.spec_mono (one a) fun r hr => ?_
    simp only [msgFromSyscallError]
    rw [← bv_ofNat_valA a rfl]
    exact hr
  case IllegalOperation.illegalOperation => exact none0
  case AlignmentError.alignmentError => exact none0
  case TruncatedMessage.truncatedMessage => exact none0
  case DeleteFirst.deleteFirst => exact none0
  case RevokeFirst.revokeFirst => exact none0
  case NotEnoughMemory.notEnoughMemory b n =>
    subst h
    exact one b
  case RangeError.rangeError mn mx mn' mx' =>
    obtain ⟨rfl, rfl⟩ := h
    dsimp only
    refine WP.spec_bind (one mn) ?_
    rintro ⟨i1, s1⟩ ⟨-, h1⟩
    try simp only [WP.uncurry'_pair]
    exact hset s1 _ h1 1#u64 rfl (by simp) mx
  case FailedLookup.failedLookup source lf src' lf' =>
    obtain ⟨rfl, hlf⟩ := h
    have hw := lfMsg_relA hlf
    have go : ∀ (w : U64), w.bv = (if src' = true then (1 : Word) else 0) →
        (do
          let (_, s1) ← msg.set_mr st s t buf 0#u64 w
          faults.set_mrs_lookup_failure_at st s1 t buf lf 1#u64) ⦃ r =>
          r.1.val = g (msgFromSyscallError (.failedLookup src' lf')).2.length ∧
            I r.2 (msgFromSyscallError (.failedLookup src' lf')).2 ⦄ := by
      intro w hwv
      refine WP.spec_bind (one w) ?_
      rintro ⟨i1, s1⟩ ⟨-, h1⟩
      try simp only [WP.uncurry'_pair]
      unfold faults.set_mrs_lookup_failure_at
      refine WP.spec_mono (set_mrs_lookup_failure_genA hset h1 1#u64 rfl (by simp) lf) fun r hr => ?_
      have e2 : (msgFromSyscallError (.failedLookup src' lf')).2 =
          [w.bv] ++ ((fl4LfMsgA lf).map UScalar.bv : List Word) := by
        rw [hw, hwv]; rfl
      rw [e2]
      refine ⟨?_, hr.2⟩
      rw [hr.1]; simp [Nat.add_comm]
    dsimp only
    cases src' with
    | true => exact go 1#u64 rfl
    | false => exact go 0#u64 rfl

theorem msgErr_lenA (e' : SyscallError) : (msgFromSyscallError e').2.length ≤ 5 := by
  cases e' with
  | failedLookup b lf => cases lf <;> simp [msgFromSyscallError, msgFromLookupFailure]
  | _ => simp [msgFromSyscallError]

end words

/-! ## The writes and the merged views -/

section views
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E Rp : Set U64} {Bf : Set (U64 × Word)}
  {stack : U64 → List U64}

/-- A register word of `t` or a tracked IPC-buffer word. -/
def RepW (Bf : Set (U64 × Word)) (t b : U64) : Prop := (∃ r : Register, b = Endp.regA t (regIdxA r)) ∨ BufW Bf b

/-- **A write to a tracked IPC-buffer word keeps the merged views**, with the spec's user-memory store. -/
theorem bufWordW_viewsA (hP : IPlacedA N Z.T E Rp Bf) (P : IpcSchedPlacementA Z.th N E Rp Bf) {s : S}
    {σ : State Unit} (V : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ) {bp : U64 × Word} (hb : bp ∈ Bf)
    {k : U64} (hk : k.val < 128) (v : U64) :
    TcbIpcViewsA st Z m κ N E Rp Bf stack (L.wr s (bufW bp.1 k) v)
        (setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr bp.2 k.val) v.bv)) ∧
      WritesIn st s (L.wr s (bufW bp.1 k) v) (EWrite Z.T E Rp Bf) := by
  have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk, rfl⟩
  have hal := hP.e.balign _ hw
  have hW : WritesIn st s (L.wr s (bufW bp.1 k) v) (EWrite Z.T E Rp Bf) :=
    (writesIn_wr hal).mono fun b e => by rw [e]; exact Or.inr (Or.inr (Or.inr hw))
  have hag := agree_wr (L := L) (s := s) (v := v) hal
  have off : ∀ b : U64, Aligned b → ¬ BufW Bf b → L.mem (L.wr s (bufW bp.1 k) v) b = L.mem s b :=
    fun b hb' hn => hag b hb' (val_ne_of_ne fun h => hn (h ▸ hw))
  have tcbOff : ∀ u ∈ Z.T, ∀ b : U64, u.val ≤ b.val → b.val < u.val + 4096 → ¬ BufW Bf b := fun u hu b h1 h2 hb' => by
    have := hP.e.bt b hb' u hu; omega
  have fld : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem (L.wr s (bufW bp.1 k) v) (wa u K) = L.mem s (wa u K) := by
    intro u hu K h1 h2
    have hua := hP.n.tcb u hu
    have hv := field_val hua h1
    exact off _ (field_aligned hua h1 h2) (tcbOff u hu _ (by omega) (by omega))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hW⟩
  · have O := schedOpsEAOfPlacementA (st := st) (m := m) (κ := κ) P
    exact O.stable _ _ _ _ V.rel hW (EpStep.setUmA _ _) (NoBlockE.setUmA _ _)
  · refine V.ntfn.frame hP.n (fun a ha hf => off a ha fun hb' => ?_) ⟨fun _ _ h => h, fun _ x h => ⟨x, h, rfl, rfl, rfl⟩⟩
    rcases hf with ⟨q, hq, h1, h2⟩ | ⟨u, hu, hf⟩
    · have := hP.nb q hq a hb'; omega
    · have hua := hP.n.tcb u hu
      have : u.val ≤ a.val ∧ a.val < u.val + 4096 := by
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [val_st hua]; omega
        · rw [val_blk hua]; omega
        · rw [badgeRegA_eq, tw_val hua (by simp)]; simp
        · rw [val_prio hua]; omega
        · rw [val_next hua]; omega
        · rw [val_prev hua]; omega
      exact tcbOff u hu a this.1 this.2 hb'
  · exact V.ep.upd_buf hP.e hb hk v (fun b hb' hne => hag b hb' (val_ne_of_ne hne)) (rd_wr_eq hal)
  · refine V.stk.frame (fun r hr => ?_) (fun c _ y n h => ⟨y, n, h, rfl⟩) (fun r _ x h => ⟨x, h, rfl⟩)
    have hr3 := hP.e.rep r hr
    have key : ∀ o : U64, o.val = 8 ∨ o.val = 16 → L.mem (L.wr s (bufW bp.1 k) v) (wa r o) = L.mem s (wa r o) := by
      intro o ho
      have hv : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine off _ (by unfold Aligned; rw [hv]; omega) fun hb' => ?_
      have := hP.e.br _ hb' r hr; omega
    exact ⟨key _ (Or.inr (by simp [layout.reply.NEXT])), key _ (Or.inl (by simp [layout.reply.PREV]))⟩
  · exact V.mcp.congrA (fun u hu => ⟨by unfold mcpA; exact fld u hu _ (by simp) (by simp),
      by unfold flagsA; exact fld u hu _ (by simp) (by simp)⟩) (fun u hu x hx => ⟨x, hx, rfl, rfl⟩)
  · have ye : ∀ u ∈ Z.T, L.mem (L.wr s (bufW bp.1 k) v) (yieldA u) = L.mem s (yieldA u) := fun u hu => by
      unfold yieldA; exact fld u hu _ (by simp) (by simp)
    refine ⟨fun u hu => ?_, fun u hu h => ?_, fun c hc y n h p hp => ?_⟩
    · obtain ⟨x, hx, e⟩ := V.yld.tcb u hu
      exact ⟨x, hx, by rw [ye u hu]; exact e⟩
    · rw [ye u hu] at h ⊢
      exact V.yld.toSc u hu h
    · obtain ⟨u, hu, e1, e2⟩ := V.yld.frm c hc y n h p hp
      exact ⟨u, hu, e1, by rw [ye u hu]; exact e2⟩

/-- The message invariant: the views at the spec state `τ ms`, and the writes since `s0`. -/
def ErrInvA (Z : XSetsA) (m : McState) (κ : U64 → U64) (N E Rp : Set U64) (Bf : Set (U64 × Word))
    (stack : U64 → List U64) (t : U64) (s0 : S) (τ : List Word → State Unit) (s : S) (ms : List Word) : Prop :=
  TcbIpcViewsA st Z m κ N E Rp Bf stack s (τ ms) ∧ WritesIn st s0 s (RepW Bf t) ∧
    WritesIn st s0 s (EWrite Z.T E Rp Bf)

variable (hP : IPlacedA N Z.T E Rp Bf) (P : IpcSchedPlacementA Z.th N E Rp Bf) {t : U64} (ht : t ∈ Z.T)
include hP P ht

/-- A register write under the views and the write sets. -/
theorem regW_stepA {s0 s : S} {σ : State Unit} (V : TcbIpcViewsA st Z m κ N E Rp Bf stack s σ)
    (w1 : WritesIn st s0 s (RepW Bf t)) (w2 : WritesIn st s0 s (EWrite Z.T E Rp Bf))
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (r : Register) (v : U64) :
    TcbIpcViewsA st Z m κ N E Rp Bf stack (L.wr s (Endp.regA t (regIdxA r)) v)
        (updK σ (specPtr t) (.tcb (setReg x r v.bv))) ∧
      WritesIn st s0 (L.wr s (Endp.regA t (regIdxA r)) v) (RepW Bf t) ∧
      WritesIn st s0 (L.wr s (Endp.regA t (regIdxA r)) v) (EWrite Z.T E Rp Bf) := by
  have hal : Aligned (Endp.regA t (regIdxA r)) := (a_reg (hP.n.tcb t ht) r).1
  refine ⟨tcbRegWrite_viewsA hP P V ht hk r v, ?_, ?_⟩
  · exact (w1.trans (writesIn_wr hal (v := v))).mono fun b h =>
      h.elim id (fun e => Or.inl ⟨r, e⟩)
  · exact (w2.trans (write_reg_rel hP.e s σ V.ep ht hk r v).2.1).mono fun _ h => h.elim id id

/-- **`set_mr` into a receiver with an IPC buffer** keeps `ErrInvA`. -/
theorem errSetMr_bufA {s0 : S} {σ0 : State Unit} {x0 : Tcb} {bp : U64 × Word} (hb : bp ∈ Bf) (hb0 : bp.1 ≠ 0#u64) :
    SetMrLawA st (ErrInvA (st := st) Z m κ N E Rp Bf stack t s0 (mrState σ0 (specPtr t) x0 bp.2)) t bp.1 id := by
  intro s ms ⟨V, w1, w2⟩ i hi hi' v
  have hiv : (wa i 1#u64).val = i.val + 1 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  by_cases h4 : i.val < 4
  · rw [set_mr_reg s t bp.1 i v h4, WP.spec_ok]
    have h := regW_stepA hP P ht V w1 w2 (mrState_kheap σ0 (specPtr t) x0 bp.2 ms) (mrIdx i.val) v
    rw [mrState_snoc_lt _ _ _ _ _ _ i.val hi (by omega)] at h
    exact ⟨hiv, h⟩
  · rw [set_mr_buf s t bp.1 i v (by omega) hb0, WP.spec_ok]
    have hk : (wa i 1#u64).val < 128 := by omega
    obtain ⟨V', hW⟩ := bufWordW_viewsA hP P V hb hk v
    rw [hiv, hi] at V'
    rw [mrState_snoc_ge _ _ _ _ _ _ (by omega) (by omega)] at V'
    have hw : BufW Bf (bufW bp.1 (wa i 1#u64)) := ⟨bp, hb, _, hk, rfl⟩
    refine ⟨hiv, V', ?_, (w2.trans hW).mono fun _ h => h.elim id id⟩
    exact (w1.trans (writesIn_wr (hP.e.balign _ hw) (v := v))).mono fun b h =>
      h.elim id (fun e => Or.inr (e ▸ hw))

/-- **`set_mr` into a receiver without an IPC buffer** keeps `ErrInvA`. -/
theorem errSetMr_nobufA {s0 : S} {σ0 : State Unit} {x0 : Tcb} :
    SetMrLawA st (ErrInvA (st := st) Z m κ N E Rp Bf stack t s0 (mrStateNA σ0 (specPtr t) x0)) t 0#u64
      (fun n => min n 4) := by
  intro s ms ⟨V, w1, w2⟩ i hi _ v
  by_cases h4 : i.val < 4
  · rw [set_mr_reg s t 0#u64 i v h4, WP.spec_ok]
    have h := regW_stepA hP P ht V w1 w2 (mrStateNA_kheap σ0 (specPtr t) x0 ms) (mrIdx i.val) v
    rw [mrStateNA_snoc_lt _ _ _ _ _ i.val hi (by omega)] at h
    refine ⟨?_, h⟩
    show _ = min (i.val + 1) 4
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  · rw [set_mr_nobuf s t i v (by omega), WP.spec_ok]
    have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
    refine ⟨by show _ = min (i.val + 1) 4; rw [hN]; omega, ?_, w1, w2⟩
    rw [mrStateNA_append_ge _ _ _ _ _ (by omega)]; exact V

end views

/-! ## The spec state of the reply -/

section shape

/-- `σ'` is `σ0` with another user context of the TCB at `p` and user memory changed only in `B`. -/
def ErrShapeA (σ0 : State Unit) (p : ObjRef) (x : Tcb) (B : Word → Prop) (σ' : State Unit) : Prop :=
  ∃ (uc : UserContext) (um : Word → Word8),
    σ' = setUm (updK σ0 p (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc } })) um ∧
      ∀ a, ¬ B a → um a = σ0.machineState.underlyingMemory a

theorem storeMem_offA (um : Word → Word8) (p w a : Word) (h : ∀ y : Word, y.toNat < 8 → a ≠ p + y) :
    storeMem um p w a = um a := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  unfold storeMem
  rw [intUpto_07]
  simp only [List.foldl_cons, List.foldl_nil]
  repeat rw [Function.update_of_ne]
  all_goals first | assumption | simpa

theorem storeBuf_offA {sb : Word} {k : Nat} (hk : k < 128) (um : Word → Word8) (w a : Word)
    (h : ¬ BufBytesA (some sb) a) : storeMem um (bufAddr sb k) w a = um a :=
  storeMem_offA um _ w a fun y hy e => h ⟨sb, rfl, k, hk, y, hy, e⟩

theorem mrMem_offA {sb a : Word} (h : ¬ BufBytesA (some sb) a) :
    ∀ (ps : List (Nat × Word)) (um : Word → Word8), (∀ q ∈ ps, q.1 < 128) → mrMem um sb ps a = um a
  | [], _, _ => rfl
  | (k, v) :: ps, um, hq => by
    unfold mrMem
    rw [mrMem_offA h ps _ (fun q hq' => hq q (by simp [hq'])),
      storeBuf_offA (show k < 128 from hq (k, v) (by simp)) um v a h]

theorem mrPairs_ltA (ms : List Word) : ∀ q ∈ mrPairs ms, q.1 < 128 := by
  intro q hq
  have := List.of_mem_zip (show (q.1, q.2) ∈ (List.range' 5 116).zip (ms.drop 4) from hq)
  have h := (List.mem_range'_1.1 this.1)
  omega

end shape

end

end Fl4ProofsA64.P3.ReplyErr
