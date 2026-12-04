/-
P3 (aarch64, A64-P3-IPC gen 7, ruling item 2): **FL4's `set_mr` against the spec's `set_mrs`, both branches** (x86
`P3/EpFault`'s `set_mr_rel` / `MrInv` / `set_mr_inv` and `P3/EpXferBuf`'s `EpStateRel.upd_buf`, ported to the A64
`EpStateRel` / `EpBufA` shapes; FL4's AArch64 `msg::set_mr` / `msg::buf_set` are the x86 text, extraction diffed).

* Spec side: `mrState_snoc_lt` / `mrState_snoc_ge` (one more message word changes one inline register, or one buffer
  word `bufAddr p (k + 1)`: `mrRegs_snoc_*`, `mrPairs_snoc_*`, `mrMem_snoc`), `mrState_kheap`, `EpStep.setUmA`.
* **`EpStateRel.upd_buf`**: FL4's write of a tracked buffer word (`BufW Bf`) and the spec's store of the user word it
  stands for keep the relation (`EPlaced.binj` / `balign` / `be` / `br` / `bt`, `load_store_same` / `_other`).
* FL4: `buf_set_eq`; **`set_mr_buf`** (the buffer branch, `4 ≤ i`, `buf ≠ 0`: buffer word `i + 1`) and
  `set_mr_nobuf` (no buffer: nothing written, `N_MSG_REGISTERS` returned).
* **`set_mr_step`** (x86 `set_mr_rel`): the next message word `v` of `ms` (`i = |ms| < 120`) to a receiver whose IPC
  buffer is tracked (`bp ∈ Bf`, `bp.1 ≠ 0`), from `mrState σ0 rcv x0 bp.2 ms` to `mrState σ0 rcv x0 bp.2 (ms ++ [v])`,
  on `EpStateRel ∧ SR` (`SchedOpsEA.stable`: `NoBlockE` — a register or user-memory write changes no thread state),
  nothing else written but the receiver's registers and the buffer words (`RcvRegA`, `BufW`); **`MrInvA`** /
  **`set_mr_inv`** for callers writing a whole message (`set_mrs_fault`, `reply1`, `copy_mrs`).

Hypotheses: `EPlaced`, `rcv ∈ T`, `bp ∈ Bf` (the receiver's buffer, placement as gen 2's `Bf`), the length bound; the
interface `SchedOpsEA`. No named premise. `EpBufA` / `BufCover` untouched.
-/
import Fl4ProofsA64.P3.EpBufA
import Fl4ProofsA64.P3.SchedOpsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

/-! ## The spec's `set_mrs`, one word at a time -/

section Spec
open Fl4SpecA64

theorem setReg_withRegsA (x : Tcb) (R : Register → Word) (r : Register) (v : Word) :
    setReg (withRegs x R) r v = withRegs x (Function.update R r v) := rfl

theorem setUm_setUmA (σ : State Unit) (a b : Word → Word8) : setUm (setUm σ a) b = setUm σ b := rfl

theorem setUm_umA (σ : State Unit) (a : Word → Word8) : (setUm σ a).machineState.underlyingMemory = a := rfl

/-- The receiver in `mrState`. -/
theorem mrState_kheap (σ : State Unit) (rcv : ObjRef) (x : Tcb) (p : ObjRef) (ms : List Word) :
    (mrState σ rcv x p ms).kheap rcv = some (.tcb (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms))) := by
  show (updK σ rcv _).kheap rcv = _
  rw [updK_kheap, Function.update_self]

/-- One more word, on an inline register (x86 `mrState_snoc_lt`). -/
theorem mrState_snoc_lt (σ : State Unit) (rcv : ObjRef) (x : Tcb) (p : ObjRef) (ms : List Word) (v : Word) (k : Nat)
    (hk : k = ms.length) (h : ms.length < 4) :
    updK (mrState σ rcv x p ms) rcv (.tcb (setReg (withRegs x (mrRegs x.tcbArch.tcbContext.userRegs ms)) (mrIdx k) v)) =
      mrState σ rcv x p (ms ++ [v]) := by
  subst hk
  unfold mrState
  rw [mrPairs_snoc_lt _ _ h, mrRegs_snoc_lt _ _ _ h, setReg_withRegsA]
  simp only [updK, setUm, Function.update_idem]

/-- One more word, in the buffer (x86 `mrState_snoc_ge`). -/
theorem mrState_snoc_ge (σ : State Unit) (rcv : ObjRef) (x : Tcb) (p : ObjRef) (ms : List Word) (v : Word)
    (h : 4 ≤ ms.length) (h' : ms.length < 120) :
    setUm (mrState σ rcv x p ms) (storeMem (mrState σ rcv x p ms).machineState.underlyingMemory
      (bufAddr p (ms.length + 1)) v) = mrState σ rcv x p (ms ++ [v]) := by
  unfold mrState
  rw [mrPairs_snoc_ge _ _ h h', mrRegs_snoc_ge _ _ _ h, mrMem_snoc, setUm_umA, setUm_setUmA]

/-- Storing user memory is an endpoint step (x86 `EpStep.setUm'`). -/
theorem EpStep.setUmA (σ : State Unit) (um : Word → Word8) : EpStep σ (setUm σ um) :=
  ⟨rfl, rfl, fun _ => Or.inl rfl⟩

/-- Storing user memory blocks no thread. -/
theorem NoBlockE.setUmA (σ : State Unit) (um : Word → Word8) : NoBlockE σ (setUm σ um) :=
  NoBlockE.of fun p x y h1 h2 => by
    change σ.kheap p = _ at h2
    rw [h1] at h2
    injection h2 with h2; injection h2 with h2
    subst h2; exact ⟨rfl, rfl⟩

end Spec

/-! ## A buffer word on both sides -/

section Buf
open Fl4SpecA64
variable {T E R : Set U64} {Bf : Set (U64 × Word)}

/-- An endpoint, reply or TCB word of the relation is no buffer word. -/
theorem not_bufW (hP : EPlaced T E R Bf) {a : U64}
    (ha : (∃ e ∈ E, a.val = e.val ∨ a.val = e.val + 8) ∨ (∃ r ∈ R, a.val = r.val) ∨ (∃ t ∈ T, TF t a ∨ TL t a)) :
    ¬ BufW Bf a := by
  intro hw
  rcases ha with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩
  · have := hP.be a hw e he; omega
  · have := hP.br a hw r hr; omega
  · have := h.range; have := hP.bt a hw t ht; omega
  · have := hP.bt a hw t ht; unfold TL at h; omega

/-- **Writing a tracked buffer word** on both sides keeps the relation (x86 `EpStateRel.upd_buf`). -/
theorem EpStateRel.upd_buf {m m' : U64 → U64} {σ : State Unit} (hR : EpStateRel T E R Bf m σ)
    (hP : EPlaced T E R Bf) {bp : U64 × Word} (hb : bp ∈ Bf) {k : U64} (hk : k.val < 128) (v : U64)
    (hA : Agree m m' (fun a => a ≠ bufW bp.1 k)) (hv : m' (bufW bp.1 k) = v) :
    EpStateRel T E R Bf m' (setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr bp.2 k.val) v.bv)) := by
  have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk, rfl⟩
  have hm : ∀ a, Aligned a →
      ((∃ e ∈ E, a.val = e.val ∨ a.val = e.val + 8) ∨ (∃ r ∈ R, a.val = r.val) ∨ (∃ t ∈ T, TF t a ∨ TL t a)) →
      m' a = m a := fun a ha hf => hA a ha fun e => not_bufW hP hf (e ▸ hw)
  refine ⟨fun e he => ?_, fun r hr => ?_, fun t ht => ?_, fun bq hq k' hk' => ?_⟩
  · obtain ⟨x, hkx, hx⟩ := hR.ep e he
    refine ⟨x, hkx, hx.frame (hm _ (a_head hP he).1 (Or.inl ⟨e, he, Or.inl (val_head e)⟩))
      (hm _ (a_ts hP he).1 (Or.inl ⟨e, he, Or.inr (val_ts hP he)⟩)) fun y hy _ => ?_⟩
    have hya := hP.tcb y hy
    exact ⟨hm _ (a_st hya).1 (Or.inr (Or.inr ⟨y, hy, Or.inl (a_st hya).2⟩)),
      hm _ (a_blk hya).1 (Or.inr (Or.inr ⟨y, hy, Or.inl (a_blk hya).2⟩)),
      hm _ (a_prev hya).1 (Or.inr (Or.inr ⟨y, hy, Or.inr (a_prev hya).2⟩)),
      hm _ (a_next hya).1 (Or.inr (Or.inr ⟨y, hy, Or.inr (a_next hya).2⟩))⟩
  · obtain ⟨x, hkx, hx⟩ := hR.reply r hr
    exact ⟨x, hkx, by rw [hx, hm _ (a_rtcb hP hr).1 (Or.inr (Or.inl ⟨r, hr, rTcbA_val r⟩))]⟩
  · obtain ⟨x, hkx, hx⟩ := hR.tcb t ht
    exact ⟨x, hkx, hx.frame (hP.tcb t ht) fun a ha hf => hm a ha (Or.inr (Or.inr ⟨t, ht, Or.inl hf⟩))⟩
  · refine ⟨?_, (hR.buf bq hq k' hk').2⟩
    show (m' (bufW bq.1 k')).bv =
      loadWordAt (storeMem σ.machineState.underlyingMemory (bufAddr bp.2 k.val) v.bv) (bufAddr bq.2 k'.val)
    by_cases e : bufW bq.1 k' = bufW bp.1 k
    · have e2 := (hP.binj bq hq bp hb k' k hk' hk).1 e
      rw [e, e2, hv, load_store_same]
    · have e2 : bufAddr bq.2 k'.val ≠ bufAddr bp.2 k.val := fun h => e ((hP.binj bq hq bp hb k' k hk' hk).2 h)
      rw [hA _ (hP.balign _ ⟨bq, hq, k', hk', rfl⟩) e,
        load_store_other _ _ (hR.buf bp hb k hk).2 (hR.buf bq hq k' hk').2 e2]
      exact (hR.buf bq hq k' hk').1

end Buf

/-! ## FL4's `set_mr` -/

section Fl4
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem buf_set_eq (s : S) (w i v : U64) : msg.buf_set st s w i v = ok (L.wr s (bufW w i) v) := by
  unfold msg.buf_set bufW
  simp only [lift, bind_ok, L.write_eq]

/-- **`set_mr` past the inline registers, with an IPC buffer** (`4 ≤ i`, `buf ≠ 0`): buffer word `i + 1`. -/
theorem set_mr_buf (s : S) (t buf i v : U64) (hi : 4 ≤ i.val) (hb : buf ≠ 0#u64) :
    msg.set_mr st s t buf i v = ok (core.num.U64.wrapping_add i 1#u64,
      L.wr s (bufW buf (core.num.U64.wrapping_add i 1#u64)) v) := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  have h4 : ¬ i < msg.N_MSG_REGISTERS := by scalar_tac
  have hb' : (buf != 0#u64) = true := by simpa using hb
  unfold msg.set_mr
  rw [if_neg h4, if_pos hb']
  simp only [lift, bind_ok, buf_set_eq]

/-- `set_mr` past the inline registers without an IPC buffer: nothing written. -/
theorem set_mr_nobuf (s : S) (t i v : U64) (hi : 4 ≤ i.val) :
    msg.set_mr st s t 0#u64 i v = ok (msg.N_MSG_REGISTERS, s) := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  have h4 : ¬ i < msg.N_MSG_REGISTERS := by scalar_tac
  unfold msg.set_mr
  rw [if_neg h4]
  simp

/-- A register word of the receiver at `rcv` (x86 `RcvReg`). -/
def RcvRegA (rcv b : U64) : Prop := ∃ r, b.val = (regA rcv (regIdxA r)).val

variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}

/-- **`set_mr` of the next message word** (x86 `set_mr_rel`): from `mrState … ms` to `mrState … (ms ++ [v])`, both
branches (inline register for `|ms| < 4`, buffer word `|ms| + 1` after), `SR` kept, only the receiver's registers and
the buffer words written. -/
theorem set_mr_step (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ0 : Fl4SpecA64.State Unit)
    {rcv : U64} (hr : rcv ∈ T) (x0 : Fl4SpecA64.Tcb) {bp : U64 × Fl4SpecA64.Word} (hb : bp ∈ Bf) (hb0 : bp.1 ≠ 0#u64)
    (ms : List Fl4SpecA64.Word) (hR : EpStateRel T E R Bf (L.mem s) (mrState σ0 (specPtr rcv) x0 bp.2 ms))
    (hSR : SR s (mrState σ0 (specPtr rcv) x0 bp.2 ms)) (i : U64) (hi : i.val = ms.length) (hi' : i.val < 120)
    (v : U64) :
    msg.set_mr st s rcv bp.1 i v ⦃ r => r.1.val = i.val + 1 ∧
      EpStateRel T E R Bf (L.mem r.2) (mrState σ0 (specPtr rcv) x0 bp.2 (ms ++ [v.bv])) ∧
      SR r.2 (mrState σ0 (specPtr rcv) x0 bp.2 (ms ++ [v.bv])) ∧
      Agree (L.mem s) (L.mem r.2) (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b) ⦄ := by
  have hra := hP.tcb rcv hr
  have hks := mrState_kheap σ0 (specPtr rcv) x0 bp.2 ms
  have hiv : (core.num.U64.wrapping_add i 1#u64).val = i.val + 1 := by
    simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
  by_cases h4 : i.val < 4
  · rw [set_mr_reg s rcv bp.1 i v h4, WP.spec_ok]
    obtain ⟨hR1, hW1, hS1⟩ := write_reg_rel hP s _ hR hr hks (mrIdx i.val) v
    have hSR1 := hO.stable _ _ _ _ hSR hW1 hS1 (NoBlockE.tcbK hks _ rfl rfl)
    rw [mrState_snoc_lt _ _ _ _ _ _ i.val hi (by omega)] at hR1 hSR1
    have ha := a_reg hra (mrIdx i.val)
    exact ⟨hiv, hR1, hSR1, fun b hb' hn => agree_wr (L := L) (s := s) (v := v) ha.1 b hb' (fun h => hn.1 ⟨_, h⟩)⟩
  · rw [set_mr_buf s rcv bp.1 i v (by omega) hb0, WP.spec_ok]
    have hk : (core.num.U64.wrapping_add i 1#u64).val < 128 := by omega
    have hw : BufW Bf (bufW bp.1 (core.num.U64.wrapping_add i 1#u64)) := ⟨bp, hb, _, hk, rfl⟩
    have hal := hP.balign _ hw
    have hag := agree_wr (L := L) (s := s) (v := v) hal
    have hR1 := hR.upd_buf hP hb hk v (fun b hb' hne => hag b hb' (val_ne_of_ne hne)) (rd_wr_eq hal)
    have hW : WritesIn st s (L.wr s (bufW bp.1 (core.num.U64.wrapping_add i 1#u64)) v) (EWrite T E R Bf) :=
      (writesIn_wr hal).mono fun b e => by rw [e]; exact Or.inr (Or.inr (Or.inr hw))
    have hS1 := hO.stable _ _ _ _ hSR hW (EpStep.setUmA _ _) (NoBlockE.setUmA _
      (storeMem (mrState σ0 (specPtr rcv) x0 bp.2 ms).machineState.underlyingMemory
        (bufAddr bp.2 (core.num.U64.wrapping_add i 1#u64).val) v.bv))
    rw [hiv, hi] at hR1 hS1
    rw [mrState_snoc_ge _ _ _ _ _ _ (by omega) (by omega)] at hR1 hS1
    exact ⟨hiv, hR1, hS1, fun b hb' hn => hag b hb' (fun h => hn.2 (by rw [UScalar.eq_of_val_eq h]; exact hw))⟩

/-- The invariant of a message being written (x86 `MrInv`): related to `mrState` of the words written so far, `SR`,
and nothing changed but the receiver's registers and the buffer words. -/
def MrInvA (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (SR : S → Fl4SpecA64.State Unit → Prop) (s0 : S)
    (σ0 : Fl4SpecA64.State Unit) (rcv : U64) (x0 : Fl4SpecA64.Tcb) (p : Fl4SpecA64.ObjRef) (s : S)
    (ms : List Fl4SpecA64.Word) : Prop :=
  EpStateRel T E R Bf (L.mem s) (mrState σ0 (specPtr rcv) x0 p ms) ∧ SR s (mrState σ0 (specPtr rcv) x0 p ms) ∧
    Agree (L.mem s0) (L.mem s) (fun b => ¬ RcvRegA rcv b ∧ ¬ BufW Bf b)

/-- `set_mr` keeps `MrInvA` with one more word (x86 `set_mr_inv`). -/
theorem set_mr_inv (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) {s0 : S} {σ0 : Fl4SpecA64.State Unit}
    {rcv : U64} (hr : rcv ∈ T) {x0 : Fl4SpecA64.Tcb} {bp : U64 × Fl4SpecA64.Word} (hb : bp ∈ Bf)
    (hb0 : bp.1 ≠ 0#u64) {s : S} {ms : List Fl4SpecA64.Word}
    (hI : MrInvA (L := L) T E R Bf SR s0 σ0 rcv x0 bp.2 s ms) (i : U64) (hi : i.val = ms.length)
    (hi' : i.val < 120) (v : U64) :
    msg.set_mr st s rcv bp.1 i v ⦃ r => r.1.val = i.val + 1 ∧
      MrInvA (L := L) T E R Bf SR s0 σ0 rcv x0 bp.2 r.2 (ms ++ [v.bv]) ⦄ :=
  WP.spec_mono (set_mr_step hO hP s σ0 hr x0 hb hb0 ms hI.1 hI.2.1 i hi hi' v) fun _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, fun b hb' hn => (h4 b hb' hn).trans (hI.2.2 b hb' hn)⟩

/-- `MrInvA` with no word written yet, from a receiver at `σ0` (`mrState … [] = σ0`, x86 `mrState_nil`). -/
theorem mrState_nil {σ : Fl4SpecA64.State Unit} {rcv : Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap rcv = some (.tcb x)) (p : Fl4SpecA64.ObjRef) : mrState σ rcv x p [] = σ := by
  have h1 : mrRegs x.tcbArch.tcbContext.userRegs [] = x.tcbArch.tcbContext.userRegs := by
    funext reg; simp [mrRegs]
  have h2 : withRegs x x.tcbArch.tcbContext.userRegs = x := rfl
  have h3 : updK σ rcv (.tcb x) = σ := by
    unfold updK
    rw [show Function.update σ.kheap rcv (some (.tcb x)) = σ.kheap from by rw [← hk, Function.update_eq_self]]
  unfold mrState
  rw [h1, h2, h3]
  rfl

theorem MrInvA.nil {s : S} {σ : Fl4SpecA64.State Unit} {rcv : U64} {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr rcv) = some (.tcb x)) (p : Fl4SpecA64.ObjRef) (hR : EpStateRel T E R Bf (L.mem s) σ)
    (hSR : SR s σ) : MrInvA (L := L) T E R Bf SR s σ rcv x p s [] := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩ <;> rw [mrState_nil hk p] <;> assumption

end Fl4

end

end Fl4ProofsA64.P3.Endp
