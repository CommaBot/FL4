/-
P3 (aarch64, A64-P3-IPC gen 2): **the inline message registers** (`X2..X5`): the spec's register file after a
message (x86 `P3/EpMrs`'s register half) and FL4's `set_mr` on them.

* Spec side (x86's, at l4v AArch64's `msgRegisters = [X2 .. X5]`): `mrIdx i` (`msgRegisters[i]`, default `X5` as in
  `FrontEndExtraA`'s `RegViewA`), `mrRegs ctx ms` (l4v `set_mrs`'s `new_regs`), `mrRegs_mr` / `mrRegs_other`, the snoc
  lemmas (`mrRegs_snoc_lt` / `_ge`: one more word changes one register or none), `mrPairs` (the buffer words
  `set_mrs` stores, `zipWithM_x store_word_offs [5 ..] (drop 4 ms)`) with `mrPairs_snoc_lt` / `_ge`.
* FL4 side: **`set_mr_reg`**: for `i < 4`, `msg::set_mr` writes register `regIdxA (mrIdx i)` (`msg_register_regIdxA`)
  and returns `i + 1`; **`set_mr_rel`**: that write keeps `EpStateRel` against the spec TCB with `setReg (mrIdx i)`
  (`write_reg_rel`).
x86's `setMrs_eq` / `mrMem` (the buffer half: `storeWordOffs`, `inUserFrame`) come with the A64 port of `EpBytes` /
`EpBufSpec` (gen 3). No named premise. No `Fl4SpecA64` edit.
-/
import Fl4ProofsA64.P3.EpRegsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp

noncomputable section

section Spec
open Fl4SpecA64 Classical

/-- The `i`-th message register (l4v AArch64 `msgRegisters`, `[X2 .. X5]`; x86 `mrIdx`). -/
def mrIdx (i : Nat) : Register := msgRegisters.getD i .x5

theorem mrIdx_mem (i : Nat) : mrIdx i ∈ msg_registers := by
  unfold mrIdx msg_registers
  rw [List.getD_eq_getElem?_getD]
  cases h : msgRegisters[i]? with
  | none => simp [msgRegisters, Register.x2ToX5]
  | some r => rw [Option.getD_some]; exact List.mem_of_getElem? h

/-- The receiver's registers after the message `ms` (l4v `set_mrs`). -/
def mrRegs (ctx : Register → Word) (ms : List Word) : Register → Word := fun reg =>
  if reg ∈ msg_registers.take ms.length then the ms[theIndex msg_registers reg]? else ctx reg

/-- The buffer words `set_mrs` stores. -/
def mrPairs (ms : List Word) : List (Nat × Word) := (List.range' 5 116).zip (ms.drop 4)

/-- The receiver TCB with the registers `regs`. -/
def withRegs (x : Tcb) (regs : Register → Word) : Tcb :=
  { x with tcbArch := archTcbSetRegisters regs x.tcbArch }

theorem theIndex_mr : ∀ j, j < 4 → theIndex msg_registers (mrIdx j) = j := by
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem mr_cases (reg : Register) : (∃ j, j < 4 ∧ reg = mrIdx j) ∨ reg ∉ msg_registers := by
  cases reg
  all_goals first
    | (right; decide)
    | (left; exact ⟨0, by omega, rfl⟩)
    | (left; exact ⟨1, by omega, rfl⟩)
    | (left; exact ⟨2, by omega, rfl⟩)
    | (left; exact ⟨3, by omega, rfl⟩)

theorem mrIdx_mem_take {j k : Nat} (hj : j < 4) : mrIdx j ∈ msg_registers.take k ↔ j < k := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | rfl | hk <;>
  first | decide | (rw [List.take_of_length_le (by simp [msg_registers, msgRegisters, Register.x2ToX5]; omega)]; simp [mrIdx,
    msg_registers, msgRegisters, Register.x2ToX5]; omega)

theorem mrRegs_mr (ctx : Register → Word) (ms : List Word) {j : Nat} (hj : j < 4) :
    mrRegs ctx ms (mrIdx j) = if j < ms.length then ms.getD j 0 else ctx (mrIdx j) := by
  unfold mrRegs
  rw [theIndex_mr j hj]
  by_cases h : j < ms.length
  · rw [if_pos ((mrIdx_mem_take hj).2 h), if_pos h, List.getElem?_eq_getElem h]
    simp [the, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rw [if_neg (fun h' => h ((mrIdx_mem_take hj).1 h')), if_neg h]

theorem mrRegs_other (ctx : Register → Word) (ms : List Word) {reg : Register} (h : reg ∉ msg_registers) :
    mrRegs ctx ms reg = ctx reg := by
  unfold mrRegs
  rw [if_neg (fun h' => h (List.mem_of_mem_take h'))]

/-- Appending a word to a message of fewer than four words: one more register. -/
theorem mrRegs_snoc_lt (ctx : Register → Word) (ms : List Word) (v : Word) (h : ms.length < 4) :
    mrRegs ctx (ms ++ [v]) = Function.update (mrRegs ctx ms) (mrIdx ms.length) v := by
  funext reg
  rcases mr_cases reg with ⟨j, hj, rfl⟩ | hr
  · rw [mrRegs_mr _ _ hj]
    by_cases e : j = ms.length
    · subst e; simp
    · rw [Function.update_of_ne (fun h' => e (by
          have := congrArg (theIndex msg_registers) h'; rwa [theIndex_mr _ hj, theIndex_mr _ h] at this)),
        mrRegs_mr _ _ hj]
      simp only [List.length_append, List.length_singleton]
      by_cases hl : j < ms.length
      · rw [if_pos (by omega), if_pos hl, List.getD_append _ _ _ _ hl]
      · rw [if_neg (by omega), if_neg hl]
  · rw [mrRegs_other _ _ hr, Function.update_of_ne (fun h' => hr (by rw [h']; exact mrIdx_mem _)),
      mrRegs_other _ _ hr]

/-- Appending a word to a message of at least four words: the registers stay. -/
theorem mrRegs_snoc_ge (ctx : Register → Word) (ms : List Word) (v : Word) (h : 4 ≤ ms.length) :
    mrRegs ctx (ms ++ [v]) = mrRegs ctx ms := by
  funext reg
  rcases mr_cases reg with ⟨j, hj, rfl⟩ | hr
  · rw [mrRegs_mr _ _ hj, mrRegs_mr _ _ hj, List.getD_append _ _ _ _ (by omega)]
    simp only [List.length_append, List.length_singleton]
    rw [if_pos (by omega), if_pos (by omega)]
  · rw [mrRegs_other _ _ hr, mrRegs_other _ _ hr]

theorem mrPairs_snoc_lt (ms : List Word) (v : Word) (h : ms.length < 4) : mrPairs (ms ++ [v]) = mrPairs ms := by
  unfold mrPairs
  rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]

theorem zip_range'_snoc {α : Type} (v : α) : ∀ (l : List α) (a n : Nat), l.length < n →
    (List.range' a n).zip (l ++ [v]) = (List.range' a n).zip l ++ [(a + l.length, v)]
  | [], a, n, h => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [List.range'_succ]
  | x :: l, a, n, h => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [List.range'_succ, List.cons_append, List.zip_cons_cons, List.length_cons]
    rw [zip_range'_snoc v l (a + 1) k (by simp at h; omega)]
    simp; omega

theorem mrPairs_snoc_ge (ms : List Word) (v : Word) (h : 4 ≤ ms.length) (h' : ms.length < 120) :
    mrPairs (ms ++ [v]) = mrPairs ms ++ [(ms.length + 1, v)] := by
  unfold mrPairs
  rw [List.drop_append_of_le_length h, zip_range'_snoc v _ 5 116 (by simp; omega)]
  simp; omega

end Spec

/-! ## FL4's `set_mr` on a message register -/

section Fl4
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`set_mr` of an inline message register** (`i < 4`): one register word, `regIdxA (mrIdx i)`. -/
theorem set_mr_reg (s : S) (t buf i v : U64) (hi : i.val < 4) :
    msg.set_mr st s t buf i v =
      ok (core.num.U64.wrapping_add i 1#u64, L.wr s (regA t (regIdxA (mrIdx i.val))) v) := by
  have hN : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
  have h4 : i < msg.N_MSG_REGISTERS := by scalar_tac
  unfold msg.set_mr
  rw [if_pos h4, msg_register_regIdxA hi, bind_ok]
  unfold obj.Tcb.set_reg
  simp only [lift, bind_ok, L.write_eq, regA, mrIdx]

/-- **`set_mr` of an inline message register keeps the endpoint relation**, against the spec TCB with that register
set (`setReg (mrIdx i)`). -/
theorem set_mr_rel {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) (buf i v : U64) (hi : i.val < 4) :
    msg.set_mr st s t buf i v ⦃ r => r.1 = core.num.U64.wrapping_add i 1#u64 ∧
      EpStateRel T E R Bf (L.mem r.2) (updK σ (specPtr t) (.tcb (setReg x (mrIdx i.val) v.bv))) ∧
      WritesIn st s r.2 (EWrite T E R Bf) ∧ EpStep σ (updK σ (specPtr t) (.tcb (setReg x (mrIdx i.val) v.bv))) ⦄ := by
  rw [set_mr_reg s t buf i v hi, WP.spec_ok]
  exact ⟨rfl, write_reg_rel hP s σ hR ht hk (mrIdx i.val) v⟩

end Fl4

end

end Fl4ProofsA64.P3.Endp
