/-
P3 (AArch64): ReadRegisters writes the selected source register words
to the same inline registers and buffer slots as an ordinary kernel reply.
[J] The caller's reply buffer is covered by the message relation, and the
source TCB is distinct from the caller at the actual post-suspend state.
-/
import Fl4ProofsA64.P3.TcbInvokeReadCallA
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

private theorem readRegisterWords_appendA (regs : Register → Word) (n : Nat) :
    ((frameRegisters ++ gpRegisters).take n).map regs =
      (frameRegisters.take n).map regs ++ (gpRegisters.take (n - 17)).map regs := by
  simp only [List.take_append, List.map_append, show frameRegisters.length = 17 from rfl]

/-- The selected payload loops produce the same message as the abstract
register list. Without a buffer the invariant extends over the omitted
suffix and the count records only the words actually delivered. -/
theorem tcbReadRegisters_dataA (P : EPlaced T E R Bf) (hs : src ∈ T) (hc : caller ∈ T)
    (hOther : src ≠ caller) (M : MsgLawA st Bf I caller buf g s)
    (hRegs : ∀ r, (L.mem s (Endp.regA src (regIdxA r))).bv = regs r) (hN : n.val ≤ 36) :
    tcbReadRegisters_dataProgramA (st := st) s src caller n buf ⦃ r =>
      r.2.val = (if buf = 0#u64 then min n.val 4 else n.val) ∧
      I r.1 (((frameRegisters ++ gpRegisters).take n.val).map regs) ⦄ := by
  have hFrame : frameRegisters.length = 17 := rfl
  have hNF : tcb.N_FRAME.val = 17 := by rw [tcb.N_FRAME]; rfl
  have hGp : gpRegisters.length = 19 := rfl
  unfold tcbReadRegisters_dataProgramA
  refine WP.spec_bind (tcbReadRegisters_frameInlinePostA P hs hc hOther M hRegs) ?_
  rintro ⟨sInline, i⟩ ⟨hCount, hI⟩
  change i.val = min n.val 4 at hCount
  change I sInline ((frameRegisters.take i.val).map regs) at hI
  by_cases hb : buf = 0#u64
  · subst buf
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, bind_ok,
      uncurry_apply_pair, WP.spec_ok]
    refine ⟨?_, ?_⟩
    · exact tcbReadRegisters_replyCountA hN false hCount rfl
    · let words := (frameRegisters ++ gpRegisters).take n.val
      have hHead : (words.take i.val).map regs = (frameRegisters.take i.val).map regs := by
        have hMin : min i.val n.val = i.val := by omega
        have hSub : i.val - frameRegisters.length = 0 := by omega
        rw [show words = (frameRegisters ++ gpRegisters).take n.val from rfl,
          List.take_take, hMin, List.take_append, hSub, List.take_zero, List.append_nil]
      have hMsg : I sInline ((words.take i.val).map regs) := hHead.symm ▸ hI
      by_cases hSmall : n.val ≤ 4
      · rw [show i.val = n.val by omega, List.take_take, min_self] at hMsg
        exact hMsg
      · have hLen : 4 ≤ ((words.take i.val).map regs).length := by
          simp only [words, List.length_map, List.length_take, List.length_append]
          omega
        have hFull := M.ext rfl sInline _ ((words.drop i.val).map regs) hMsg hLen
        rw [← List.map_append, List.take_append_drop] at hFull
        exact hFull
  · have hb' : (buf != 0#u64) = true := bne_iff_ne.mpr hb
    simp only [hb', ite_true, ite_eq_right hb]
    have hFrameRun : (if i < n ∧ i < tcb.N_FRAME then
        tcb.read_registers_loop1 st sInline src n buf i else ok (sInline, i)) ⦃ r =>
          r.2.val = min n.val 17 ∧ I r.1 ((frameRegisters.take r.2.val).map regs) ⦄ := by
      by_cases hGo : i < n ∧ i < tcb.N_FRAME
      · rw [ite_eq_left hGo]
        have hi : i.val < n.val := hGo.1
        have hStart : 4 ≤ i.val := by omega
        have hLimit : i.val ≤ min n.val frameRegisters.length := by omega
        simpa only [hFrame] using tcbReadRegisters_frameBufferPostA P hs hc hOther M hRegs hb hStart hLimit hI
      · rw [ite_eq_right hGo, WP.spec_ok]
        have hStop : ¬ (i.val < n.val ∧ i.val < tcb.N_FRAME.val) := hGo
        have hIcount : i.val = min n.val 17 := by omega
        exact ⟨hIcount, hI⟩
    refine WP.spec_bind hFrameRun ?_
    rintro ⟨sFrame, frameCount⟩ ⟨hFcount, hFrameMsg⟩
    simp only [uncurry_apply_pair]
    change frameCount.val = min n.val 17 at hFcount
    change I sFrame ((frameRegisters.take frameCount.val).map regs) at hFrameMsg
    by_cases hMore : 17#u64 < n
    · rw [ite_eq_left hMore]
      have hn : 17 < n.val := hMore
      have hFullFrame : frameRegisters.take frameCount.val = frameRegisters := by
        apply List.take_of_length_le
        omega
      rw [hFullFrame] at hFrameMsg
      refine WP.spec_bind (tcbReadRegisters_gpBufferPostA P hs hc hOther M hRegs hb hFrameMsg) ?_
      rintro ⟨sGp, gpCount⟩ ⟨hGcount, hGpMsg⟩
      change gpCount.val = min gpRegisters.length (n.val - 17) at hGcount
      change I sGp (frameRegisters.map regs ++ (gpRegisters.take gpCount.val).map regs) at hGpMsg
      have hGexact : gpCount.val = n.val - 17 := by omega
      have hFrameTake : frameRegisters.take n.val = frameRegisters := List.take_of_length_le (by omega)
      refine (WP.spec_ok _).2 ⟨tcbReadRegisters_replyCountA hN true hFcount (hGp ▸ hGcount), ?_⟩
      rw [readRegisterWords_appendA, hFrameTake, ← hGexact]
      exact hGpMsg
    · rw [ite_eq_right hMore, bind_ok, uncurry_apply_pair, WP.spec_ok]
      have hn : ¬17 < n.val := hMore
      have hCountFrame : frameCount.val = n.val := by omega
      have hNoGp : (0#u64 : U64).val = (if true then min 19 (n.val - 17) else 0) := by
        change 0 = min 19 (n.val - 17)
        omega
      refine ⟨tcbReadRegisters_replyCountA hN true hFcount hNoGp, ?_⟩
      rw [readRegisterWords_appendA, show n.val - 17 = 0 by omega,
        List.take_zero, List.map_nil, List.append_nil, ← hCountFrame]
      exact hFrameMsg

end
end Fl4ProofsA64.P3
