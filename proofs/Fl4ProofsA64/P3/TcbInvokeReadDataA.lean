/-
P3 (AArch64): ReadRegisters writes the selected source register words
to the same inline registers and buffer slots as an ordinary kernel reply.
[J] The caller's reply buffer is covered by the message relation, and the
source TCB is distinct from the caller at the actual post-suspend state.
-/
import Fl4ProofsA64.P3.TcbInvokeReadLoopsA
import Fl4ProofsA64.P3.EpFaultMoreA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Endp

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T E R : Set U64} {Bf : Set (U64 × Word)}
variable {I : S → List Word → Prop} {s : S} {caller src buf n : U64}
variable {g : Nat → Nat} {regs : Register → Word}

private theorem readSrcWordA (P : EPlaced T E R Bf) (hs : src ∈ T) (hc : caller ∈ T)
    (hOther : src ≠ caller) (M : MsgLawA st Bf I caller buf g s)
    (hRegs : ∀ r, (L.mem s (Endp.regA src (regIdxA r))).bv = regs r)
    {s' : S} {words : List Word} (hI : I s' words) (r : Register) :
    (L.mem s' (Endp.regA src (regIdxA r))).bv = regs r := by
  rw [snd_word_eqA P hs hc hOther (M.agree _ _ hI) (a_reg (P.tcb src hs) r), hRegs]

/-- The inline loop writes the chosen prefix of frame words via the
message relation. Each source read still sees the post-suspend registers. -/
theorem tcbReadRegisters_frameInlinePostA (P : EPlaced T E R Bf) (hs : src ∈ T) (hc : caller ∈ T)
    (hOther : src ≠ caller) (M : MsgLawA st Bf I caller buf g s)
    (hRegs : ∀ r, (L.mem s (Endp.regA src (regIdxA r))).bv = regs r) :
    tcb.read_registers_loop0 st s src n caller 0#u64 ⦃ r =>
      r.2.val = min n.val 4 ∧ I r.1 ((frameRegisters.take r.2.val).map regs) ⦄ := by
  refine tcbReadRegisters_frameInlineA (I := fun i q => I q ((frameRegisters.take i).map regs)) ?_ ?_
  · exact M.start
  intro s' i hi hIndex hI
  have hi4 : i.val < 4 := by omega
  have hLen : ((frameRegisters.take i.val).map regs).length = i.val := by simp; omega
  let r := frameRegisters[i.val]
  let v := L.mem s' (Endp.regA src (regIdxA r))
  have hRead := readSrcWordA P hs hc hOther M hRegs hI r
  rw [msg_register_regIdxA hi4, bind_ok, set_reg_eqA, WP.spec_ok]
  change I (L.wr s' (Endp.regA caller (regIdxA (mrIdx i.val))) v)
    ((frameRegisters.take (i.val + 1)).map regs)
  rw [take_succ_mapA regs frameRegisters i.val hi]
  change I _ (_ ++ [regs r])
  rw [← hRead]
  exact M.set.regs hI i hLen.symm hi4 v

private theorem readRegBuffer_offsetA {i j : U64} (hi : i.val < 120) (hj : j.val = i.val + 1) :
    j = core.num.U64.wrapping_add i 1#u64 := by
  apply UScalar.eq_of_val_eq
  rw [hj, core.num.U64.wrapping_add_val_eq]
  simp [U64.size_def, U64.numBits]
  omega

/-- The buffered frame loop continues at the first word after the inline prefix. -/
theorem tcbReadRegisters_frameBufferPostA (P : EPlaced T E R Bf) (hs : src ∈ T) (hc : caller ∈ T)
    (hOther : src ≠ caller) (M : MsgLawA st Bf I caller buf g s)
    (hRegs : ∀ r, (L.mem s (Endp.regA src (regIdxA r))).bv = regs r)
    {sInline : S} {start : U64} (hb : buf ≠ 0#u64) (hStart : 4 ≤ start.val)
    (hStartBound : start.val ≤ min n.val frameRegisters.length)
    (hI : I sInline ((frameRegisters.take start.val).map regs)) :
    tcb.read_registers_loop1 st sInline src n buf start ⦃ r =>
      r.2.val = min n.val frameRegisters.length ∧ I r.1 ((frameRegisters.take r.2.val).map regs) ⦄ := by
  refine WP.spec_mono
    (tcbReadRegisters_frameBufferA (I := fun i q => 4 ≤ i ∧ I q ((frameRegisters.take i).map regs))
      ⟨hStart, hI⟩ hStartBound ?_) ?_
  swap
  · rintro r ⟨hCount, _, hMessage⟩
    exact ⟨hCount, hMessage⟩
  rintro s' i j hi _ hj ⟨hi4, hMessage⟩
  have hFrame : frameRegisters.length = 17 := rfl
  have hSmall : i.val < 120 := by omega
  have hLen : ((frameRegisters.take i.val).map regs).length = i.val := by simp; omega
  let r := frameRegisters[i.val]
  let v := L.mem s' (Endp.regA src (regIdxA r))
  have hRead := readSrcWordA P hs hc hOther M hRegs hMessage r
  have hAddr := readRegBuffer_offsetA hSmall hj
  rw [buf_set_eq, WP.spec_ok]
  refine ⟨by omega, ?_⟩
  rw [hj, take_succ_mapA regs frameRegisters i.val hi, hAddr]
  change I (L.wr s' (bufW buf (core.num.U64.wrapping_add i 1#u64)) v) (_ ++ [regs r])
  rw [← hRead]
  exact M.set.bufs hb hMessage i hLen.symm hi4 hSmall v

/-- A buffered GP word extends the full frame prefix at the matching message offset. -/
theorem tcbReadRegisters_gpBufferPostA (P : EPlaced T E R Bf) (hs : src ∈ T) (hc : caller ∈ T)
    (hOther : src ≠ caller) (M : MsgLawA st Bf I caller buf g s)
    (hRegs : ∀ r, (L.mem s (Endp.regA src (regIdxA r))).bv = regs r)
    {sFrame : S} (hb : buf ≠ 0#u64) (hI : I sFrame (frameRegisters.map regs)) :
    tcb.read_registers_loop3 st sFrame src n buf 0#u64 ⦃ r =>
      r.2.val = min gpRegisters.length (n.val - 17) ∧
      I r.1 (frameRegisters.map regs ++ (gpRegisters.take r.2.val).map regs) ⦄ := by
  refine tcbReadRegisters_gpBufferA (I := fun k q =>
    I q (frameRegisters.map regs ++ (gpRegisters.take k).map regs)) ?_ ?_
  · simpa only [List.take_zero, List.map_nil, List.append_nil] using hI
  intro s' k j hk _ hj hMessage
  have hFrame : frameRegisters.length = 17 := rfl
  have hGp : gpRegisters.length = 19 := rfl
  let i := core.num.U64.wrapping_add k 17#u64
  have hi : i.val = k.val + 17 := by
    simp [i, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]
    omega
  have hi4 : 4 ≤ i.val := by omega
  have hSmall : i.val < 120 := by omega
  have hLen : (frameRegisters.map regs ++ (gpRegisters.take k.val).map regs).length = i.val := by
    simp only [List.length_append, List.length_map, List.length_take]
    omega
  let r := gpRegisters[k.val]
  let v := L.mem s' (Endp.regA src (regIdxA r))
  have hRead := readSrcWordA P hs hc hOther M hRegs hMessage r
  have hAddr := readRegBuffer_offsetA (i := i) (j := j) hSmall (by omega)
  rw [buf_set_eq, WP.spec_ok, take_succ_mapA regs gpRegisters k.val hk, ← List.append_assoc, hAddr]
  change I (L.wr s' (bufW buf (core.num.U64.wrapping_add i 1#u64)) v) (_ ++ [regs r])
  rw [← hRead]
  exact M.set.bufs hb hMessage i hLen.symm hi4 hSmall v

end
end Fl4ProofsA64.P3
