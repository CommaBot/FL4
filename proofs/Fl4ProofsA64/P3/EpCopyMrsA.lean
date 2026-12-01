/-
P3 (aarch64, A64-P3-IPC gen 8, ruling item 2): **FL4's `copy_mrs` against l4v `copy_mrs`** (x86 `P3/EpXferSpec`'s
`copyRegsTcb` / `copy_regs_eq` / `copyMrs_noRecvBuf`, `P3/EpBufSpec`'s `copyBufMem` / `mapM_copy` / `copyMrs_bufs` /
`copyMrs_noSendBuf`, `P3/EpXfer`'s `copy_mrs_loop0_spec` / `copy_mrs_norecv` and `P3/EpXferBuf`'s
`copy_mrs_loop1_rel` / `loop0_rel` / `copy_mrs_rel`, ported to the A64 `EpStateRel` / `EpBufA` shapes; FL4's AArch64
`msg::copy_mrs` is the x86 text with `X2..X5` as the inline registers, extraction diffed).

* Spec side: `copyRegsTcbA` (the receiver with the sender's registers `rs`), **`copy_regs_eqA`** (the register loop:
  one outcome), `copyBufMemA` / `bufIdxA` / **`mapM_copyA`** (the buffer loop: one outcome, aligned words, the
  receiver's words in user frames), **`copyMrs_bufsA`**, **`copyMrs_noSendBufA`**, **`copyMrs_noRecvBufA`**.
* FL4: **`copy_mrs_loop0_specA`** (the first `min n 4` message registers of the sender go to the receiver, nothing
  else written but those registers), **`copy_mrs_norecvA`** (no receive buffer: the first loop only),
  `TcbRelE.with_regsA`, **`loop0_relA`** (the relation after the first loop, against `copyRegsTcbA`),
  **`copy_mrs_loop1_relA`** (the buffer words `5 .. n`, both buffers tracked: `bs ∈ Bf`, `br ∈ Bf`, against
  `copyBufMemA`), **`copy_mrs_relA`** (with a receive buffer: one spec outcome, related, `SR` kept).

Hypotheses: `EPlaced`, `snd ∈ T`, `rcv ∈ T`, `snd ≠ rcv`, the buffers tracked (`bs ∈ Bf`, `br ∈ Bf`, nonzero: the
`BufCover` / `lookup_buf_full` facts at the decode site), the receiver's buffer words in user frames (`hu`, as x86's
`copy_mrs_rel`), `n ≤ 120`; the interface `SchedOpsEA` (`stable`). No named premise.
-/
import Fl4ProofsA64.P3.EpSetMrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

/-! ## The spec's `copy_mrs` -/

section Spec
open Fl4SpecA64

theorem updK_selfA {σ : State Unit} {p : ObjRef} {o : KernelObject} (hk : σ.kheap p = some o) : updK σ p o = σ := by
  unfold updK
  rw [show Function.update σ.kheap p (some o) = σ.kheap from by rw [← hk, Function.update_eq_self]]

/-- The receiver `x` with the registers `rs` taken from `vals` (x86 `copyRegsTcb`). -/
def copyRegsTcbA (x : Tcb) (vals : Register → Word) (rs : List Register) : Tcb :=
  rs.foldl (fun acc r => setReg acc r (vals r)) x

theorem copyRegsTcbA_regs (x : Tcb) (vals : Register → Word) :
    ∀ rs : List Register, ∀ r, (copyRegsTcbA x vals rs).tcbArch.tcbContext.userRegs r =
      if r ∈ rs then vals r else x.tcbArch.tcbContext.userRegs r
  | [], r => by simp [copyRegsTcbA]
  | r' :: rs, r => by
    show (copyRegsTcbA (setReg x r' (vals r')) vals rs).tcbArch.tcbContext.userRegs r = _
    rw [copyRegsTcbA_regs _ vals rs r]
    by_cases h : r ∈ rs
    · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
    · rw [if_neg h, setReg_regs]
      by_cases e : r = r'
      · subst e; rw [Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne e, if_neg (by simp [e, h])]

theorem copyRegsTcbA_other (x : Tcb) (vals : Register → Word) :
    ∀ rs : List Register, copyRegsTcbA x vals rs = { x with tcbArch := (copyRegsTcbA x vals rs).tcbArch }
  | [] => rfl
  | r' :: rs => by
    show copyRegsTcbA (setReg x r' (vals r')) vals rs = _
    rw [copyRegsTcbA_other _ vals rs]
    rfl

/-- Copying the registers `rs` from the sender to the receiver (x86 `copy_regs_eq`). -/
theorem copy_regs_eqA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) :
    ∀ rs : List Register,
      Fl4Spec.NonDet.mapM (fun r => do
          let v ← asUser (Z := Unit) snd <| getRegister r
          asUser rcv <| setRegister r v) rs σ =
        ({(rs.map fun _ => (), updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs rs)))}, False)
  | [] => by
    show (pure [] : Fl4Spec.NonDet (State Unit) (List Unit)) σ = ({([], updK σ rcv (.tcb xr))}, False)
    rw [nd_pure_apply', updK_selfA hkr]
  | r :: rs => by
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_one' (show (do
          let v ← asUser (Z := Unit) snd <| getRegister r
          asUser rcv <| setRegister r v) σ = ({((), updK σ rcv (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r))))},
          False) by
        rw [nd_bind_one (asUser_getRegister_eqA hks r), asUser_setRegister_eq _ _ hkr])]
    have hks' : (updK σ rcv (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r)))).kheap snd = some (.tcb xs) := by
      simp [hne, hks]
    have hkr' : (updK σ rcv (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r)))).kheap rcv =
        some (.tcb (setReg xr r (xs.tcbArch.tcbContext.userRegs r))) := by simp
    rw [nd_bind_one' (copy_regs_eqA hne hks' hkr' rs)]
    show ({_}, False) = _
    simp only [updK, Function.update_idem]
    rfl

/-- User memory after copying the buffer words `xs` from `sb` to `rb` (x86 `copyBufMem`). -/
def copyBufMemA (um : Word → Word8) (sb rb : Word) : List Nat → (Word → Word8)
  | [] => um
  | x :: xs => copyBufMemA (storeMem um (bufAddr rb x) (loadWordAt um (bufAddr sb x))) sb rb xs

/-- The buffer words `copy_mrs` copies (x86 `bufIdx`). -/
def bufIdxA (n : LengthType) : List Nat :=
  List.range' (msg_registers.length + 1) (unat n + 1 - (msg_registers.length + 1))

theorem copyBufMemA_snoc (um : Word → Word8) (sb rb : Word) :
    ∀ (xs : List Nat) (x : Nat), copyBufMemA um sb rb (xs ++ [x]) =
      storeMem (copyBufMemA um sb rb xs) (bufAddr rb x) (loadWordAt (copyBufMemA um sb rb xs) (bufAddr sb x))
  | [], x => rfl
  | y :: xs, x => copyBufMemA_snoc _ sb rb xs x

/-- The buffer loop of `copy_mrs` (x86 `mapM_copy`). -/
theorem mapM_copyA (sb rb : Word) : ∀ (xs : List Nat) (σ : State Unit),
    (∀ x ∈ xs, (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧ inUserFrame (bufAddr rb x) σ) →
    Fl4Spec.NonDet.mapM (fun x => do
        let v ← loadWordOffs (Z := Unit) sb x
        storeWordOffs rb x v) xs σ =
      ({(xs.map fun _ => (), setUm σ (copyBufMemA σ.machineState.underlyingMemory sb rb xs))}, False)
  | [], σ, _ => by
    show (pure [] : Fl4Spec.NonDet (State Unit) (List Unit)) σ = _
    rw [nd_pure_apply']; rfl
  | x :: xs, σ, h => by
    obtain ⟨h1, h2, h3⟩ := h x (by simp)
    unfold Fl4Spec.NonDet.mapM
    rw [nd_bind_one' (show (do
        let v ← loadWordOffs (Z := Unit) sb x
        storeWordOffs rb x v) σ = ({((), setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr rb x)
          (loadWordAt σ.machineState.underlyingMemory (bufAddr sb x))))}, False) by
      rw [nd_bind_one (loadWordOffs_eqA σ sb x h1)]
      exact storeWordOffs_eq σ rb x _ h2 h3)]
    rw [nd_bind_one' (mapM_copyA sb rb xs _ fun y hy => by
      obtain ⟨g1, g2, g3⟩ := h y (by simp [hy])
      exact ⟨g1, g2, g3⟩)]
    rfl

/-- **`copy_mrs` with both IPC buffers** (x86 `copyMrs_bufs`). -/
theorem copyMrs_bufsA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (sb rb : ObjRef) (n : LengthType)
    (h : ∀ x ∈ bufIdxA n, (bufAddr sb x).toNat % 8 = 0 ∧ (bufAddr rb x).toNat % 8 = 0 ∧
      inUserFrame (bufAddr rb x) σ) :
    copyMrs (Z := Unit) snd (some sb) rcv (some rb) n σ =
      ({(min n (natToLen ((msg_registers.take (unat n)).length + ((bufIdxA n).map fun _ => ()).length)),
        setUm (updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat n)))))
          (copyBufMemA σ.machineState.underlyingMemory sb rb (bufIdxA n)))}, False) := by
  unfold copyMrs
  rw [nd_pure_bind', nd_bind_one (copy_regs_eqA hne hks hkr _)]
  dsimp only
  rw [show List.range' (msg_registers.length + 1) (unat n + 1 - (msg_registers.length + 1)) = bufIdxA n from rfl]
  rw [nd_bind_one (mapM_copyA sb rb (bufIdxA n) (updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
      (msg_registers.take (unat n))))) (fun x hx => by
    obtain ⟨g1, g2, g3⟩ := h x hx
    exact ⟨g1, g2, inUserFrame_updK hkr (fun _ h => by cases h) _ g3⟩))]
  rfl

/-- `copy_mrs` without a send buffer (x86 `copyMrs_noSendBuf`). -/
theorem copyMrs_noSendBufA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (rbuf : Option ObjRef)
    (n : LengthType) :
    copyMrs (Z := Unit) snd none rcv rbuf n σ =
      ({(min n (natToLen ((msg_registers.take (unat n)).length + ([] : List Word).length)),
        updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat n)))))}, False) := by
  unfold copyMrs
  rw [nd_pure_bind', nd_bind_one (copy_regs_eqA hne hks hkr _)]
  cases rbuf <;> (dsimp only; rw [nd_pure_bind']; rfl)

/-- `copy_mrs` without a receive buffer (x86 `copyMrs_noRecvBuf`). -/
theorem copyMrs_noRecvBufA {σ : State Unit} {snd rcv : ObjRef} {xs xr : Tcb} (hne : snd ≠ rcv)
    (hks : σ.kheap snd = some (.tcb xs)) (hkr : σ.kheap rcv = some (.tcb xr)) (sbuf : Option ObjRef)
    (n : LengthType) :
    copyMrs (Z := Unit) snd sbuf rcv none n σ =
      ({(min n (natToLen ((msg_registers.take (unat n)).length + ([] : List Word).length)),
        updK σ rcv (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take (unat n)))))}, False) := by
  unfold copyMrs
  rw [nd_pure_bind', nd_bind_one (copy_regs_eqA hne hks hkr _)]
  cases sbuf <;> (dsimp only; rw [nd_pure_bind']; rfl)

end Spec

/-! ## FL4's first loop: the inline message registers -/

section Loop0
open Fl4SpecA64

theorem take_succ_memA (i : Nat) (hi : i < 4) (r : Register) :
    r ∈ msg_registers.take (i + 1) ↔ r ∈ msg_registers.take i ∨ r = mrIdx i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [msg_registers, msgRegisters, Register.x2ToX5, mrIdx] <;> tauto

theorem take_fourA (k : Nat) (hk : 4 ≤ k) : msg_registers.take k = msg_registers := by
  apply List.take_of_length_le; simp [msg_registers, msgRegisters, Register.x2ToX5]; omega

theorem set_reg_eqA {S : Type} {st : machine.Store S} [L : LawfulStore st] (s : S) (t i v : U64) :
    obj.Tcb.set_reg st t s i v = ok (L.wr s (regA t i) v) := by
  unfold obj.Tcb.set_reg
  simp only [lift, bind_ok, L.write_eq, regA]

/-- A message register word of the receiver at `rcv` (x86 `RcvMR`). -/
def RcvMRA (rcv b : U64) : Prop := ∃ r ∈ msg_registers, b.val = (regA rcv (regIdxA r)).val

variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Word)}

/-- **The first loop of `copy_mrs`** (x86 `copy_mrs_loop0_spec`): the first `min n 4` message registers of the
sender go to the receiver; nothing else changes. -/
theorem copy_mrs_loop0_specA (hP : EPlaced T E R Bf) (s : S) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) (n : U64) :
    msg.copy_mrs_loop0 st s snd rcv n 0#u64 ⦃ r => r.2.val = min n.val 4 ∧
      (∀ reg, L.mem r.1 (regA rcv (regIdxA reg)) =
        if reg ∈ msg_registers.take n.val then L.mem s (regA snd (regIdxA reg))
        else L.mem s (regA rcv (regIdxA reg))) ∧
      Agree (L.mem s) (L.mem r.1) (fun b => ¬ RcvMRA rcv b) ∧ WritesIn st s r.1 (EWrite T E R Bf) ⦄ := by
  have hsa := hP.tcb snd hs
  have hra := hP.tcb rcv hr
  have hd := tcb_disj hP hr hs hne
  unfold msg.copy_mrs_loop0
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
    (inv := fun x => x.2.val ≤ 4 ∧ x.2.val ≤ n.val ∧
      (∀ reg, L.mem x.1 (regA rcv (regIdxA reg)) =
        if reg ∈ msg_registers.take x.2.val then L.mem s (regA snd (regIdxA reg))
        else L.mem s (regA rcv (regIdxA reg))) ∧
      Agree (L.mem s) (L.mem x.1) (fun b => ¬ RcvMRA rcv b) ∧ WritesIn st s x.1 (EWrite T E R Bf))
  · rintro ⟨s', i⟩ ⟨hi4, hin, hregs, hag, hw⟩
    unfold msg.copy_mrs_loop0.body
    simp only at hi4 hin hregs hag hw ⊢
    by_cases h1 : i < n
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i < msg.N_MSG_REGISTERS
      · have hi : i.val < 4 := by
          have : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
          have := (gt_iff_val).1 h2; omega
        simp only [h2, ↓reduceIte]
        rw [msg_register_regIdxA hi, bind_ok, tcb_reg_eqA, bind_ok, set_reg_eqA, bind_ok, ← regA_eq_regWA]
        step as ⟨i2, hi2⟩
        have hsnd : ∀ reg, L.mem s' (regA snd (regIdxA reg)) = L.mem s (regA snd (regIdxA reg)) := by
          intro reg
          refine hag _ (a_reg hsa reg).1 ?_
          rintro ⟨r', -, hv'⟩
          rw [regA_val hsa (regIdxA_lt reg), regA_val hra (regIdxA_lt r')] at hv'
          have := regIdxA_lt reg; have := regIdxA_lt r'; omega
        have ha := a_reg hra (mrIdx i.val)
        have hi2v : i2.val = i.val + 1 := by simpa using hi2
        refine ⟨by omega, by have := (gt_iff_val).1 h1; omega, fun reg => ?_, ?_, ?_, by omega⟩
        · rw [hi2v]
          by_cases e : reg = mrIdx i.val
          · subst e
            rw [show Fl4SpecA64.msgRegisters.getD i.val .x5 = mrIdx i.val from rfl, rd_wr_eq ha.1,
              if_pos ((take_succ_memA _ hi _).2 (Or.inr rfl)), hsnd]
          · rw [show Fl4SpecA64.msgRegisters.getD i.val .x5 = mrIdx i.val from rfl,
              rd_wr_ne ha.1 (a_reg hra reg).1 (fun h => regA_ne hra e (congrArg UScalar.val h).symm), hregs reg]
            by_cases hm : reg ∈ msg_registers.take i.val
            · rw [if_pos hm, if_pos ((take_succ_memA _ hi _).2 (Or.inl hm))]
            · rw [if_neg hm, if_neg (fun h => ((take_succ_memA _ hi _).1 h).elim hm e)]
        · exact fun b hb hn => (agree_wr (L := L) (s := s') (v := L.mem s' (regA snd (regIdxA (mrIdx i.val)))) ha.1
            b hb fun h => hn ⟨_, mrIdx_mem i.val, h⟩).trans (hag b hb hn)
        · exact (hw.trans (wr_ewrite hr (twf_reg hra _) ha.1 _ _)).mono fun b hb => by rcases hb with h | h <;> exact h
      · simp only [h2, ↓reduceIte, WP.spec_ok]
        have : msg.N_MSG_REGISTERS.val = 4 := by unfold msg.N_MSG_REGISTERS; rfl
        have hi : i.val = 4 := by
          have h2' : ¬ i.val < 4 := fun h => h2 ((gt_iff_val).2 (by rw [this]; exact h))
          omega
        have hn4 : 4 ≤ n.val := by have := (gt_iff_val).1 h1; omega
        refine ⟨by omega, fun reg => ?_, hag, hw⟩
        rw [hregs reg, hi, take_fourA 4 (le_refl _), take_fourA n.val hn4]
    · simp only [h1, ↓reduceIte, WP.spec_ok]
      have hni : i.val = n.val := by
        have : ¬ i.val < n.val := fun h => h1 ((gt_iff_val).2 h)
        omega
      refine ⟨by omega, fun reg => ?_, hag, hw⟩
      rw [hregs reg, hni]
  · refine ⟨by simp, by simp, fun reg => by simp, Agree.rfl', WritesIn.refl _ _⟩

/-- `copy_mrs` without a receive buffer: the first loop only (x86 `copy_mrs_norecv`). -/
theorem copy_mrs_norecvA (hP : EPlaced T E R Bf) (s : S) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) (sb n : U64) :
    msg.copy_mrs st s snd sb rcv 0#u64 n ⦃ r => r.1.val = min n.val 4 ∧
      (∀ reg, L.mem r.2 (regA rcv (regIdxA reg)) =
        if reg ∈ msg_registers.take n.val then L.mem s (regA snd (regIdxA reg))
        else L.mem s (regA rcv (regIdxA reg))) ∧
      Agree (L.mem s) (L.mem r.2) (fun b => ¬ RcvMRA rcv b) ∧ WritesIn st s r.2 (EWrite T E R Bf) ⦄ := by
  unfold msg.copy_mrs
  refine WP.spec_bind (copy_mrs_loop0_specA (L := L) hP s hs hr hne n) ?_
  rintro ⟨s1, i⟩ h
  simp only [↓reduceIte]
  show (ok (i, s1)) ⦃ _ ⦄
  simp only [WP.spec_ok]
  exact h

/-- A TCB whose register words changed and nothing else of its fields (x86 `TcbRelE.with_regs`; the A64 register
words are `t + 256 .. t + 544`). -/
theorem TcbRelE.with_regsA {m m' : U64 → U64} {t : U64} {x x' : Tcb} (ht : TcbAddr t)
    (h : TcbRelE R m t x) (hA : Agree m m' (fun b => TF t b ∧ (b.val < t.val + 256 ∨ t.val + 552 ≤ b.val)))
    (hx : x' = { x with tcbArch := x'.tcbArch })
    (hregs : ∀ r, (m' (regA t (regIdxA r))).bv = x'.tcbArch.tcbContext.userRegs r) : TcbRelE R m' t x' := by
  have g : ∀ {b}, Aligned b ∧ TF t b → (b.val < t.val + 256 ∨ t.val + 552 ≤ b.val) → m' b = m b :=
    fun hb hv => hA _ hb.1 ⟨hb.2, hv⟩
  rw [hx]
  refine ⟨?_, fun e he => ?_, fun e d he => ?_, fun e rr d he => ?_, fun rr he => ?_, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g (a_st ht) (by rw [val_st ht]; omega)]; exact h.st
  · rw [g (a_blk ht) (by rw [val_blk ht]; omega)]; exact h.blk e he
  · rw [g (a_badge ht) (by rw [val_badge ht]; omega), g (a_flags ht) (by rw [val_flags ht]; omega)]
    exact h.send e d he
  · rw [g (a_reply ht) (by rw [val_reply ht]; omega)]; exact h.recv e rr d he
  · rw [g (a_reply ht) (by rw [val_reply ht]; omega)]; exact h.reply rr he
  · rw [← hx]; exact hregs r
  · rw [g (a_prio ht) (by rw [val_prio ht]; omega)]; exact h.prio
  · rw [g (a_fault ht) (by rw [val_fault ht]; omega)]; exact h.fault0
  · rw [g (a_fault ht) (by rw [val_fault ht]; omega)]; exact h.faultT
  · rw [g (a_bound ht) (by rw [val_bound ht]; omega)]; exact h.bound
  · exact h.faultR.congr (g (a_fault ht) (by rw [val_fault ht]; omega)) (g (a_fw0 ht) (by rw [val_fw0 ht]; omega))
      (g (a_fw1 ht) (by rw [val_fw1 ht]; omega)) (g (a_lf ht) (by rw [val_lf ht]; omega))
      (g (a_lf0 ht) (by rw [val_lf0 ht]; omega)) (g (a_lf1 ht) (by rw [val_lf1 ht]; omega))
      (g (a_fw2 ht) (by rw [val_fw2 ht]; omega))

variable {SR : S → State Unit → Prop}

/-- The receiver after the first loop, as a spec step that blocks no thread. -/
theorem copyRegs_step {σ : State Unit} {p : ObjRef} {xr : Tcb} (hkr : σ.kheap p = some (.tcb xr))
    (vals : Register → Word) (rs : List Register) :
    EpStep σ (updK σ p (.tcb (copyRegsTcbA xr vals rs))) ∧ NoBlockE σ (updK σ p (.tcb (copyRegsTcbA xr vals rs))) := by
  have hx1 := copyRegsTcbA_other xr vals rs
  have hst0 := congrArg Tcb.tcbState hx1
  have hst : (copyRegsTcbA xr vals rs).tcbState = xr.tcbState := hst0
  refine ⟨?_, NoBlockE.tcbK hkr _ (by rw [hst]; exact hx1) hst⟩
  have h := EpStep.tcb hkr xr.tcbState (copyRegsTcbA xr vals rs).tcbArch
  rwa [← copyRegsTcbA_other] at h

/-- **The relation after the first `copy_mrs` loop** (x86 `loop0_rel`). -/
theorem loop0_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) {s s1 : S} {σ : State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs)) (hkr : σ.kheap (specPtr rcv) = some (.tcb xr))
    (k : Nat)
    (hregs : ∀ reg, L.mem s1 (regA rcv (regIdxA reg)) =
        if reg ∈ msg_registers.take k then L.mem s (regA snd (regIdxA reg))
        else L.mem s (regA rcv (regIdxA reg)))
    (hag : Agree (L.mem s) (L.mem s1) (fun b => ¬ RcvMRA rcv b)) (hw : WritesIn st s s1 (EWrite T E R Bf)) :
    EpStateRel T E R Bf (L.mem s1)
      (updK σ (specPtr rcv) (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take k)))) ∧
    SR s1 (updK σ (specPtr rcv) (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take k)))) := by
  have hra := hP.tcb rcv hr
  have hxs := hR.at_tcb hs hks
  have hxr := hR.at_tcb hr hkr
  set x1 := copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take k) with hx1
  have hnotreg : ∀ b, TF rcv b → (b.val < rcv.val + 256 ∨ rcv.val + 552 ≤ b.val) → ¬ RcvMRA rcv b := by
    rintro b - hv' ⟨r, -, hb⟩
    rw [regA_val hra (regIdxA_lt r)] at hb; have := regIdxA_lt r; omega
  have hR1 : EpStateRel T E R Bf (L.mem s1) (updK σ (specPtr rcv) (.tcb x1)) := by
    refine hR.upd_tcb hP hr x1 (hag.mono fun b hb h' => hb.2 ?_)
      (Or.inr ⟨hag _ (a_st hra).1 ?_, hag _ (a_blk hra).1 ?_⟩)
      (hxr.with_regsA hra (hag.mono fun b hb => hnotreg b hb.1 hb.2) (copyRegsTcbA_other _ _ _) fun r => ?_)
    · obtain ⟨r', -, hb'⟩ := h'
      exact TF.of_val (a_reg hra r').2 hb'
    · exact hnotreg _ (a_st hra).2 (by rw [val_st hra]; omega)
    · exact hnotreg _ (a_blk hra).2 (by rw [val_blk hra]; omega)
    · rw [hregs r, hx1, copyRegsTcbA_regs]
      split
      · exact hxs.regs r
      · exact hxr.regs r
  obtain ⟨hS1, hN1⟩ := copyRegs_step hkr xs.tcbArch.tcbContext.userRegs (msg_registers.take k)
  exact ⟨hR1, hO.stable _ _ _ _ hSR hw hS1 hN1⟩

end Loop0

/-! ## FL4's second loop: the buffer words -/

section Loop1
open Fl4SpecA64
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Word)}
  {SR : S → State Unit → Prop}

theorem range'_snoc5A (k : Nat) : List.range' 5 (k + 1) = List.range' 5 k ++ [5 + k] := by
  rw [List.range'_concat]; simp

/-- **The second loop of `copy_mrs`** (x86 `copy_mrs_loop1_rel`): the buffer words `5 .. n`, both buffers tracked. -/
theorem copy_mrs_loop1_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {bs br : U64 × Word} (hbs : bs ∈ Bf) (hbr : br ∈ Bf)
    (n i0 : U64) (hn : n.val ≤ 120) (hi0 : i0.val = min n.val 4) :
    msg.copy_mrs_loop1 st s bs.1 br.1 n i0 ⦃ r => r.1.val = n.val ∧
      EpStateRel T E R Bf (L.mem r.2)
        (setUm σ (copyBufMemA σ.machineState.underlyingMemory bs.2 br.2 (List.range' 5 (n.val - 4)))) ∧
      SR r.2 (setUm σ (copyBufMemA σ.machineState.underlyingMemory bs.2 br.2 (List.range' 5 (n.val - 4)))) ∧
      Agree (L.mem s) (L.mem r.2) (fun b => ¬ BufW Bf b) ∧ WritesIn st s r.2 (EWrite T E R Bf) ⦄ := by
  unfold msg.copy_mrs_loop1
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => i0.val ≤ x.2.val ∧ x.2.val ≤ n.val ∧
      EpStateRel T E R Bf (L.mem x.1)
        (setUm σ (copyBufMemA σ.machineState.underlyingMemory bs.2 br.2 (List.range' 5 (x.2.val - 4)))) ∧
      SR x.1 (setUm σ (copyBufMemA σ.machineState.underlyingMemory bs.2 br.2 (List.range' 5 (x.2.val - 4)))) ∧
      Agree (L.mem s) (L.mem x.1) (fun b => ¬ BufW Bf b) ∧ WritesIn st s x.1 (EWrite T E R Bf))
  · rintro ⟨s', i⟩ ⟨h1, h2, hR', hS', hA', hW'⟩
    unfold msg.copy_mrs_loop1.body
    simp only at h1 h2 hR' hS' hA' hW' ⊢
    by_cases hc1 : i < n
    · have hlt : i.val < n.val := (gt_iff_val).1 hc1
      have h4 : 4 ≤ i.val := by omega
      have hmax : msg.MSG_MAX_LENGTH.val = 120 := by unfold msg.MSG_MAX_LENGTH; rfl
      have hc2 : i < msg.MSG_MAX_LENGTH := (gt_iff_val).2 (by rw [hmax]; omega)
      simp only [hc1, hc2, ↓reduceIte]
      step as ⟨i1, hi1⟩
      rw [buf_get_eqA, ← bufW_eq_bufWA, bind_ok, buf_set_eq, bind_ok, WP.spec_ok]
      have hi1v : i1.val = i.val + 1 := by simpa using hi1
      have hk : i1.val < 128 := by omega
      set um' := copyBufMemA σ.machineState.underlyingMemory bs.2 br.2 (List.range' 5 (i.val - 4))
      have hwr : BufW Bf (bufW br.1 i1) := ⟨br, hbr, i1, hk, rfl⟩
      have hal := hP.balign _ hwr
      have hag := agree_wr (L := L) (s := s') (v := L.mem s' (bufW bs.1 i1)) hal
      have hR1 := hR'.upd_buf hP hbr hk (L.mem s' (bufW bs.1 i1))
        (fun b hb hne => hag b hb (val_ne_of_ne hne)) (rd_wr_eq hal)
      have hvb : (L.mem s' (bufW bs.1 i1)).bv = loadWordAt um' (bufAddr bs.2 i1.val) := (hR'.buf bs hbs i1 hk).1
      have hlist : List.range' 5 (i1.val - 4) = List.range' 5 (i.val - 4) ++ [i1.val] := by
        rw [show i1.val - 4 = (i.val - 4) + 1 by omega, range'_snoc5A]; congr 2; omega
      have hmem : copyBufMemA σ.machineState.underlyingMemory bs.2 br.2 (List.range' 5 (i1.val - 4)) =
          storeMem um' (bufAddr br.2 i1.val) (L.mem s' (bufW bs.1 i1)).bv := by
        rw [hlist, copyBufMemA_snoc, hvb]
      have hW : WritesIn st s' (L.wr s' (bufW br.1 i1) (L.mem s' (bufW bs.1 i1))) (EWrite T E R Bf) :=
        (writesIn_wr hal).mono fun b hb => by rw [hb]; exact Or.inr (Or.inr (Or.inr hwr))
      dsimp only
      refine ⟨by omega, by omega, ?_, ?_, ?_, (hW'.trans hW).mono fun b h => h.elim id id, by omega⟩
      · rw [hmem, ← setUm_setUmA σ um']; rw [setUm_umA] at hR1; exact hR1
      · rw [hmem, ← setUm_setUmA σ um']
        exact hO.stable _ _ _ _ hS' hW (EpStep.setUmA _ _) (NoBlockE.setUmA _ _)
      · exact fun b hb hn => (hag b hb fun h => hn (by rw [UScalar.eq_of_val_eq h]; exact hwr)).trans (hA' b hb hn)
    · simp only [hc1, ↓reduceIte, WP.spec_ok]
      have : i.val = n.val := by have : ¬ i.val < n.val := fun h => hc1 ((gt_iff_val).2 h); omega
      refine ⟨this, ?_, ?_, hA', hW'⟩ <;> rw [← this] <;> assumption
  · dsimp only
    refine ⟨le_refl _, by omega, ?_, ?_, Agree.rfl', WritesIn.refl s _⟩
    · rw [show i0.val - 4 = 0 by omega]; exact hR
    · rw [show i0.val - 4 = 0 by omega]; exact hSR

end Loop1

/-! ## `copy_mrs` with a receive buffer -/

section Copy
open Fl4SpecA64
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64} {Bf : Set (U64 × Word)}
  {SR : S → State Unit → Prop}

theorem xfer_lenA {i : U64} {Ln : LengthType} (hi : i.val = min Ln.toNat 4) :
    i.bv = min Ln (natToLen ((msg_registers.take (unat Ln)).length + ([] : List Word).length)) := by
  have hl : (msg_registers.take (unat Ln)).length + ([] : List Word).length = min Ln.toNat 4 := by
    simp [msg_registers, msgRegisters, Register.x2ToX5, unat]
  rw [hl]
  have hle : natToLen (min Ln.toNat 4) ≤ Ln := by
    rw [BitVec.le_def]
    unfold natToLen
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have key : i.bv = natToLen (min Ln.toNat 4) := by
    apply BitVec.eq_of_toNat_eq
    unfold natToLen
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  rw [BitVec.min_def]
  by_cases hc : Ln ≤ natToLen (min Ln.toNat 4)
  · rw [if_pos hc]; rw [key]; exact (BitVec.le_antisymm hc hle).symm
  · rw [if_neg hc]; exact key

theorem xfer_len_bufA {n : U64} (hn : n.val ≤ 120) :
    n.bv = min n.bv (natToLen ((msg_registers.take (unat n.bv)).length +
      ((bufIdxA n.bv).map fun _ => ()).length)) := by
  have hl : (msg_registers.take (unat n.bv)).length + ((bufIdxA n.bv).map fun _ => ()).length = n.bv.toNat := by
    simp [msg_registers, msgRegisters, Register.x2ToX5, unat, bufIdxA]
    have : n.bv.toNat = n.val := rfl
    omega
  rw [hl, BitVec.min_def]
  have : natToLen n.bv.toNat = n.bv := by unfold natToLen; simp
  rw [this, if_pos (BitVec.le_refl _)]

theorem bufIdxA_eq (n : U64) : bufIdxA n.bv = List.range' 5 (n.val - 4) := by
  unfold bufIdxA
  simp only [msg_registers, msgRegisters, Register.x2ToX5, List.length_cons, List.length_nil, unat]
  congr 1

/-- The spec's buffer word `x` is aligned when word 0 is. -/
theorem bufAddr_align {p : Word} (h0 : (bufAddr p 0).toNat % 8 = 0) (x : Nat) (hx : x < 128) :
    (bufAddr p x).toNat % 8 = 0 := by
  simp only [bufAddr, Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
  unfold bufAddr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [wordSize]
  omega

/-- **`copy_mrs` with a receive buffer** (x86 `copy_mrs_rel`): one spec outcome, the receiver's registers and buffer
as l4v's, the relation and `SR` kept, nothing else written but the receiver's message registers and buffer words. -/
theorem copy_mrs_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S) (σ : State Unit)
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {snd rcv : U64} (hs : snd ∈ T) (hr : rcv ∈ T)
    (hne : snd ≠ rcv) {xs xr : Tcb} (hks : σ.kheap (specPtr snd) = some (.tcb xs))
    (hkr : σ.kheap (specPtr rcv) = some (.tcb xr)) {br : U64 × Word} (hbr : br ∈ Bf) (hbr0 : br.1 ≠ 0#u64)
    (hu : ∀ k, k < 128 → inUserFrame (bufAddr br.2 k) σ) {sw : U64} {sb : Option ObjRef}
    (hsw : (sb = none ∧ sw = 0#u64) ∨ (∃ bs ∈ Bf, sb = some bs.2 ∧ sw = bs.1 ∧ bs.1 ≠ 0#u64))
    (n : U64) (hn : n.val ≤ 120) :
    msg.copy_mrs st s snd sw rcv br.1 n ⦃ r => ∃ σc, copyMrs (Z := Unit) (specPtr snd) sb (specPtr rcv) (some br.2)
        n.bv σ = ({(r.1.bv, σc)}, False) ∧
      σc.kheap = Function.update σ.kheap (specPtr rcv) (some (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs
        (msg_registers.take n.val)))) ∧
      EpStateRel T E R Bf (L.mem r.2) σc ∧ SR r.2 σc ∧
      Agree (L.mem s) (L.mem r.2) (fun b => ¬ RcvMRA rcv b ∧ ¬ BufW Bf b) ∧ r.1.val ≤ 120 ∧
      WritesIn st s r.2 (EWrite T E R Bf) ∧ EpStep σ σc ⦄ := by
  have hne' : specPtr snd ≠ specPtr rcv := fun h => hne (specPtr_inj h)
  unfold msg.copy_mrs
  refine WP.spec_bind (copy_mrs_loop0_specA (L := L) hP s hs hr hne n) ?_
  rintro ⟨s1, i⟩ ⟨hi, hregs, hag, hw⟩
  obtain ⟨hR1, hS1⟩ := loop0_relA hO hP hR hSR hs hr hks hkr n.val hregs hag hw
  have hun : unat n.bv = n.val := rfl
  set σ1 := updK σ (specPtr rcv) (.tcb (copyRegsTcbA xr xs.tcbArch.tcbContext.userRegs (msg_registers.take n.val)))
  have hE1 : EpStep σ σ1 := (copyRegs_step hkr _ _).1
  simp only [hbr0, ↓reduceIte]
  rcases hsw with ⟨rfl, rfl⟩ | ⟨bs, hbs, rfl, rfl, hsw0⟩
  · simp only [↓reduceIte]
    show (ok (i, s1)) ⦃ _ ⦄
    simp only [WP.spec_ok]
    refine ⟨σ1, ?_, rfl, hR1, hS1, hag.mono fun b hb => hb.1, by rw [hi]; omega, hw, hE1⟩
    rw [copyMrs_noSendBufA hne' hks hkr _ _, hun]
    congr
    exact (xfer_lenA (by rw [hi]; rfl)).symm
  · simp only [hsw0, ↓reduceIte]
    refine WP.spec_mono (copy_mrs_loop1_relA hO hP s1 σ1 hR1 hS1 hbs hbr n i hn hi) ?_
    rintro ⟨n2, s2⟩ ⟨hn2, hR2, hS2, hA2, hW2⟩
    refine ⟨_, ?_, rfl, hR2, hS2, fun b hb hn' => (hA2 b hb hn'.2).trans (hag b hb hn'.1),
      by rw [hn2]; exact hn, (hw.trans hW2).mono fun b h => h.elim id id, hE1.trans (EpStep.setUmA _ _)⟩
    rw [copyMrs_bufsA hne' hks hkr bs.2 br.2 n.bv ?_]
    · have e : n2 = n := UScalar.eq_of_val_eq hn2
      subst e
      rw [← xfer_len_bufA hn, bufIdxA_eq, hun]
      rfl
    · intro x hx
      rw [bufIdxA_eq] at hx
      have hx' : x < 128 := by simp at hx; omega
      exact ⟨bufAddr_align (hR.buf bs hbs 0#u64 (by decide)).2 x hx',
        bufAddr_align (hR.buf br hbr 0#u64 (by decide)).2 x hx', hu x hx'⟩

end Copy

end

end Fl4ProofsA64.P3.Endp
