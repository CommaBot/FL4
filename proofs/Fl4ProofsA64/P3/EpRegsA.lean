/-
P3 (aarch64, A64-P3-IPC gen 2): **registers of a saved user context, and the front end's two views as projections of
`EpStateRel`** (x86 `P3/EpRegs`, plus the A64 link to S3's `FrontEndExtraA`).

* `write_reg_rel` (x86's): FL4's `set_reg t (regIdxA r) v` is related to the spec's `as_user t (setRegister r v)`
  (`setReg`): one register word changes, the thread state does not; `TcbRelE.set_reg`, `EpStateRel.at_ep` /
  `at_tcb` / `at_reply`.
* **The register map is FrontEndExtraA's**: `regA = regWA`, `bufW = bufWA`, `loadWordAt = loadWordAtA`, `bufAddr =
  bufAddrA` (all `rfl`). `msg_register_regIdxA`: FL4's `msg::msg_register i` (`X2..X5`) is `regIdxA` of l4v's
  `msgRegisters[i]` (`[X2 .. X5]`).
* **`EpStateRel.regView`**: `RegViewA` (the current TCB's message-info and message registers are the spec TCB's) for
  every TCB of `T` — a projection of `TcbRelE.regs`.
* **`EpStateRel.bufView`**: `BufViewA` for every tracked buffer `(buf, sb) ∈ Bf` with `buf ≠ 0` — a projection of
  `EpStateRel.buf`; `bufViewA_none` for `buf = 0` with no spec buffer. (Which `(buf, sb)` a TCB's `IPC_BUFFER` word and
  l4v's `lookup_ipc_buffer` give is x86 `IpcBuf`'s `lookup_buf_full` / `BufCover`, to be ported with the IPC-buffer
  caps; the view itself needs nothing else.)

So `FrontEndExtraA`'s decode-site hypotheses `RegViewA` / `BufViewA` follow from `EpStateRel` once it is a `JAtZA`
projection (with `BufCover`'s placement). No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.EpQueueA
import Fl4ProofsA64.P3.FrontEndExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

section
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

theorem EpStateRel.at_ep {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {e : U64}
    (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x)) : EpObjRel m T e x := by
  obtain ⟨y, hky, hy⟩ := hR.ep e he
  rw [hk] at hky; cases hky; exact hy

theorem EpStateRel.at_tcb {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {t : U64}
    (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) : TcbRelE R m t x := by
  obtain ⟨y, hky, hy⟩ := hR.tcb t ht
  rw [hk] at hky; cases hky; exact hy

theorem EpStateRel.at_reply {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {r : U64}
    (hr : r ∈ R) {x : Fl4SpecA64.Reply} (hk : σ.kheap (specPtr r) = some (.reply x)) :
    x.replyTcb = optRef (m (rTcbA r)) := by
  obtain ⟨y, hky, hy⟩ := hR.reply r hr
  rw [hk] at hky; cases hky; exact hy

theorem tf_ne_of {t a b : U64} (hb : ¬ TF t b) (ha : TF t a) : b.val ≠ a.val := fun e => hb (ha.of_val e)

theorem setReg_regs (x : Fl4SpecA64.Tcb) (r : Fl4SpecA64.Register) (v : Fl4SpecA64.Word) :
    (setReg x r v).tcbArch.tcbContext.userRegs = Function.update x.tcbArch.tcbContext.userRegs r v := rfl

theorem regA_ne {t : U64} (ht : TcbAddr t) {r r' : Fl4SpecA64.Register} (h : r' ≠ r) :
    (regA t (regIdxA r')).val ≠ (regA t (regIdxA r)).val := by
  rw [regA_val ht (regIdxA_lt r'), regA_val ht (regIdxA_lt r)]
  intro e
  exact h (regIdxA_inj (by omega))

/-- A TCB with one register changed. -/
theorem TcbRelE.set_reg {m m' : U64 → U64} {t : U64} {x : Fl4SpecA64.Tcb} (ht : TcbAddr t) (h : TcbRelE R m t x)
    (r : Fl4SpecA64.Register) (v : U64)
    (hA : Agree m m' (fun b => TF t b ∧ b.val ≠ (regA t (regIdxA r)).val)) (hv : m' (regA t (regIdxA r)) = v) :
    TcbRelE R m' t (setReg x r v.bv) := by
  have g : ∀ {b}, Aligned b ∧ TF t b → b.val ≠ (regA t (regIdxA r)).val → m' b = m b :=
    fun hb hne => hA _ hb.1 ⟨hb.2, hne⟩
  have hr := regA_val ht (regIdxA_lt r)
  have := regIdxA_lt r
  refine ⟨?_, fun e he => ?_, fun e d he => ?_, fun e rr d he => ?_, fun rr he => ?_, fun r' => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g (a_st ht) (by rw [val_st ht]; omega)]; exact h.st
  · rw [g (a_blk ht) (by rw [val_blk ht]; omega)]; exact h.blk e he
  · rw [g (a_badge ht) (by rw [val_badge ht]; omega), g (a_flags ht) (by rw [val_flags ht]; omega)]
    exact h.send e d he
  · rw [g (a_reply ht) (by rw [val_reply ht]; omega)]; exact h.recv e rr d he
  · rw [g (a_reply ht) (by rw [val_reply ht]; omega)]; exact h.reply rr he
  · rw [setReg_regs]
    by_cases e : r' = r
    · subst e; rw [hv]; simp
    · rw [g (a_reg ht r') (regA_ne ht e), Function.update_of_ne e]; exact h.regs r'
  · rw [g (a_prio ht) (by rw [val_prio ht]; omega)]; exact h.prio
  · rw [g (a_fault ht) (by rw [val_fault ht]; omega)]; exact h.fault0
  · rw [g (a_fault ht) (by rw [val_fault ht]; omega)]; exact h.faultT
  · rw [g (a_bound ht) (by rw [val_bound ht]; omega)]; exact h.bound
  · exact h.faultR.congr (g (a_fault ht) (by rw [val_fault ht]; omega)) (g (a_fw0 ht) (by rw [val_fw0 ht]; omega))
      (g (a_fw1 ht) (by rw [val_fw1 ht]; omega)) (g (a_lf ht) (by rw [val_lf ht]; omega))
      (g (a_lf0 ht) (by rw [val_lf0 ht]; omega)) (g (a_lf1 ht) (by rw [val_lf1 ht]; omega))
      (g (a_fw2 ht) (by rw [val_fw2 ht]; omega))

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem wr_ewrite {t b : U64} (ht : t ∈ T) (hb : TWF t b) (hal : Aligned b) (s : S) (v : U64) :
    WritesIn st s (L.wr s b v) (EWrite T E R Bf) :=
  (writesIn_wr hal).mono fun c hc => by subst hc; exact Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl hb⟩))

theorem twf_reg {t : U64} (ht : TcbAddr t) (r : Fl4SpecA64.Register) : TWF t (regA t (regIdxA r)) := by
  have hr := regA_val ht (regIdxA_lt r)
  have := regIdxA_lt r
  exact ⟨by omega, by rw [hr]; unfold TWOffN; omega⟩

/-- **Writing register `r` of the TCB at `t`.** -/
theorem write_reg_rel (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (r : Fl4SpecA64.Register) (v : U64) :
    EpStateRel T E R Bf (L.mem (L.wr s (regA t (regIdxA r)) v)) (updK σ (specPtr t) (.tcb (setReg x r v.bv))) ∧
      WritesIn st s (L.wr s (regA t (regIdxA r)) v) (EWrite T E R Bf) ∧
      EpStep σ (updK σ (specPtr t) (.tcb (setReg x r v.bv))) := by
  have hta := hP.tcb t ht
  have hx := hR.at_tcb ht hk
  have ha := a_reg hta r
  have hag := agree_wr (L := L) (s := s) (v := v) ha.1
  refine ⟨hR.upd_tcb hP ht _ (hag.mono fun b hb => tf_ne_of hb.2 ha.2)
    (Or.inr ⟨hag _ (a_st hta).1 (by
        show (stA t).val ≠ _; rw [val_st hta, regA_val hta (regIdxA_lt r)]; have := regIdxA_lt r; omega),
      hag _ (a_blk hta).1 (by
        show (tBlockA t).val ≠ _; rw [val_blk hta, regA_val hta (regIdxA_lt r)]; have := regIdxA_lt r; omega)⟩)
    (hx.set_reg hta r v (hag.mono fun b hb => hb.2) (L.mem_wr_same ha.1)), wr_ewrite ht (twf_reg hta r) ha.1 s v,
    EpStep.tcb hk x.tcbState _⟩

end

/-! ## FrontEndExtraA's views -/

theorem regA_eq_regWA (t i : U64) : regA t i = regWA t i := rfl
theorem bufW_eq_bufWA (buf k : U64) : bufW buf k = bufWA buf k := rfl
theorem loadWordAt_eqA : loadWordAt = loadWordAtA := rfl
theorem bufAddr_eqA : bufAddr = bufAddrA := rfl

theorem ok_eqE {α : Type _} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  have h2 : (ok x : Result α) ⦃ r => r = x ⦄ := by rw [WP.spec_ok]
  rw [h, WP.spec_ok] at h2; exact h2.symm

/-- FL4's message register `i` (`msg::msg_register`, `X2..X5`) is l4v's `msgRegisters[i]` (`[X2 .. X5]`). -/
theorem msg_register_regIdxA {i : U64} (hi : i.val < 4) :
    msg.msg_register i = ok (regIdxA (Fl4SpecA64.msgRegisters.getD i.val .x5)) := by
  have hne : ∀ k : Nat, i.val = k → ∀ j : U64, j.val ≠ k → i ≠ j := fun k hk j hj e => hj (e ▸ hk)
  unfold msg.msg_register
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [h]; rfl) : i = 0#u64), h]; unfold layout.reg.X2; rfl
  · rw [if_neg (hne 1 h 0#u64 (by decide)), if_pos (UScalar.eq_of_val_eq (by rw [h]; rfl) : i = 1#u64), h]
    unfold layout.reg.X3; rfl
  · rw [if_neg (hne 2 h 0#u64 (by decide)), if_neg (hne 2 h 1#u64 (by decide)),
      if_pos (UScalar.eq_of_val_eq (by rw [h]; rfl) : i = 2#u64), h]
    unfold layout.reg.X4; rfl
  · rw [if_neg (hne 3 h 0#u64 (by decide)), if_neg (hne 3 h 1#u64 (by decide)), if_neg (hne 3 h 2#u64 (by decide)), h]
    unfold layout.reg.X5; rfl

/-- **The register view of a related TCB** (`RegViewA`'s two conjuncts at its spec TCB). -/
theorem TcbRelE.regView {m : U64 → U64} {t : U64} {x : Fl4SpecA64.Tcb} (h : TcbRelE R m t x) :
    (m (regWA t layout.reg.MSG_INFO)).bv = x.tcbArch.tcbContext.userRegs Fl4SpecA64.msg_info_register ∧
    ∀ i r : U64, i.val < 4 → msg.msg_register i = ok r →
      (m (regWA t r)).bv = x.tcbArch.tcbContext.userRegs (Fl4SpecA64.msgRegisters.getD i.val .x5) := by
  refine ⟨?_, fun i r hi hr => ?_⟩
  · rw [← regIdxA_msgInfo]; exact h.regs _
  · rw [msg_register_regIdxA hi] at hr
    rw [← ok_eqE hr]; exact h.regs _

/-- **`RegViewA` is a projection of `EpStateRel`**: at every TCB of `T`. -/
theorem EpStateRel.regView {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {t : U64}
    (ht : t ∈ T) : RegViewA m σ t := fun x hk => (hR.at_tcb ht hk).regView

/-- **`BufViewA` is a projection of `EpStateRel`**: at every tracked buffer with a nonzero FL4 word. -/
theorem EpStateRel.bufView {Z : Type} {m : U64 → U64} {σ : Fl4SpecA64.State Z} (hR : EpStateRel T E R Bf m σ)
    {buf : U64} {sb : Fl4SpecA64.Word} (hb : (buf, sb) ∈ Bf) (h0 : buf ≠ 0#u64) :
    BufViewA m σ.machineState.underlyingMemory buf (some sb) :=
  ⟨⟨fun h => absurd h h0, fun h => by cases h⟩, fun sb' hs k hk => by cases hs; exact hR.buf _ hb k hk⟩

/-- No buffer on either side. -/
theorem bufViewA_none (m : U64 → U64) (um : Fl4SpecA64.Word → Fl4SpecA64.Word8) : BufViewA m um 0#u64 none :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => by cases h⟩

end

end

end Fl4ProofsA64.P3.Endp
