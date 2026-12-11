import Fl4ProofsA64.P1.S1aSchedActivate
import Fl4ProofsA64.P1.S1aSchedAppendPick
import Fl4ProofsA64.P1.QueueDecTcb

/-!
P1 (aarch64, Wave 36 slot 3): **`TCBWriteRegisters` with `resume` writing the new thread's PC and SP.**

With a register count of `2`, the first copy loop writes the first two frame registers of `t`, `FAULT_IP` (TCB offset 528) and
`SP_EL0` (504), from message words 2 and 3, which are the caller's registers `X4` (offset 288) and `X5` (296); neither is `SPSR`,
so nothing is sanitised away. Then `NEXT_IP` (512) := `FAULT_IP` and `restart t` runs
(`tcb.decode_write_registers.resumeV2`, an instance of `resumeG`). At the exit `t` is in `Restart` with
`FAULT_IP = NEXT_IP =` the caller's `X4` and `SP_EL0 =` the caller's `X5`.

Also `AppendPickW.keep_omega`: `schedule`'s path of `appendPickV` changes no word of `Ω`.

Premises: those of `resumeV`, with message length at least `4` and register count `2`. No [S].
Not covered: other register counts, `resume` clear. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs : Set U64} {A : Type _} {ar : machine.Arch A}

/-- `appendPickV`'s footprint holds no word of `Ω`. -/
theorem AppendPickW.not_omega {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s : S} {r t : U64}
    (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hr : r ∈ T) (ht : t ∈ T) {b : U64} (hb : b ∈ Ω) :
    ¬ AppendPickW st s r t b := by
  have ho := h.omega b hb
  have hN := h.nodes _ h.cur
  have hmem : ∀ x ∈ [r, t], x ∈ T := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rintro (⟨x, hx, e | e⟩ | e | e | ⟨o, -, hlt, -, e⟩)
  · have := nextA_inside (h.tcbs x (hmem x hx)) .Sched; have := ho.2.1 x (hmem x hx); rw [e] at this; omega
  · have := prevA_inside (h.tcbs x (hmem x hx)) .Sched; have := ho.2.1 x (hmem x hx); rw [e] at this; omega
  · have := ho.2.1 r hr; rw [e, inqA_val (h.tcbs r hr)] at this; omega
  · have := ho.2.1 t ht; rw [e, inqA_val (h.tcbs t ht)] at this; omega
  · have := ho.2.2 _ h.cur; rw [e, nodeAt_val hN hlt] at this; omega

/-- `appendPickV`'s writes miss every word of `Ω`. -/
theorem AppendPickW.keep_omega {X : Set U64} {Q : U64 → U64 → List U64} {R : U64 → List U64} {s s' : S} {r t : U64}
    (w : WritesIn st s s' (AppendPickW st s r t)) (h : SchedQueuesInvX st T Cs Ω H X s Q R) (hr : r ∈ T) (ht : t ∈ T)
    {b : U64} (hb : b ∈ Ω) : L.mem s' b = L.mem s b :=
  w.mem_eq (h.omega b hb).1 (AppendPickW.not_omega h hr ht hb)

/-- The state after `restart_caller` and the two register copies: `t`'s `FAULT_IP` and `SP_EL0` from `r`'s `X4` and `X5`. -/
def wrRegs2 (st : machine.Store S) [L : LawfulStore st] (s : S) (r t : U64) : S :=
  L.wr (L.wr (L.wr s (stA r) sched.TS_RESTART) (core.num.U64.wrapping_add t 528#u64)
      (L.mem s (core.num.U64.wrapping_add r 288#u64)))
    (core.num.U64.wrapping_add t 504#u64) (L.mem s (core.num.U64.wrapping_add r 296#u64))

/-- **`TCBWriteRegisters` with `resume`, writing PC and SP** (module docstring). -/
theorem tcb.decode_write_registers.resumeV2 (s : S) (a : A) (c : tcb.Ctx) {r t sc rsc flags : U64}
    {Q : U64 → U64 → List U64} {R : U64 → List U64}
    (h : SchedQueuesInv st T Cs Ω H s Q R) (hcur : L.curW s = r) (ht : t ∈ T) (tne : t ≠ r)
    -- the message
    (hlen : 4 ≤ c.length.val) (hflags : tcb.arg st s c 0#u64 = ok flags) (hbit : flags &&& 1#u64 ≠ 0#u64)
    (hcount : tcb.arg st s c 1#u64 = ok 2#u64)
    -- the caller
    (hrrun : Runnable (L.mem s (stA r))) (hrsc : L.mem s (scA r) = rsc) (hrsc0 : rsc ≠ 0#u64)
    (hrrel : L.mem s (inqA r) &&& sched.Q_RELEASE = 0#u64) (hractive : L.mem s (maxA rsc) ≠ 0#u64) (hrΩ : maxA rsc ∈ Ω)
    -- the thread being resumed
    (hst : L.mem s (stA t) = sched.TS_INACTIVE) (hinq : L.mem s (inqA t) = 0#u64)
    (hsc : L.mem s (scA t) = sc) (hsc0 : sc ≠ 0#u64) (hbound : L.mem s (scTcbA sc) = t)
    (hactive : L.mem s (maxA sc) ≠ 0#u64) (hnsp : L.mem s (sporA sc) = 0#u64)
    (hΩ : scTcbA sc ∈ Ω ∧ maxA sc ∈ Ω ∧ sporA sc ∈ Ω)
    (hready : sporadic.ready st (resumeWr st (L.wr (wrRegs2 st s r t) (core.num.U64.wrapping_add t 512#u64)
      (L.mem (wrRegs2 st s r t) (core.num.U64.wrapping_add t 528#u64))) t) sc = ok true)
    (hsuff : sporadic.sufficient st ar (resumeWr st (L.wr (wrRegs2 st s r t) (core.num.U64.wrapping_add t 512#u64)
      (L.mem (wrRegs2 st s r t) (core.num.U64.wrapping_add t 528#u64))) t) a sc 0#u64 = ok true)
    (hdom : L.mem s (domA t) = L.mem s (core.num.U64.wrapping_add (L.ksb s) layout.ks.CUR_DOMAIN))
    (haff : L.mem s (affA t) = L.cpu s) (hres : L.actionW s = 0#u64) :
    tcb.decode_write_registers st ar s a t c ⦃ x s' a' => x = core.result.Result.Ok () ∧ a' = a ∧
      SchedQueuesInv st T Cs Ω H s' Q R ∧ L.curW s' = r ∧ L.actionW s' = t ∧
      L.mem s' (stA t) = sched.TS_RESTART ∧ L.mem s' (stA r) = sched.TS_RESTART ∧
      L.mem s' (core.num.U64.wrapping_add t 528#u64) = L.mem s (core.num.U64.wrapping_add r 288#u64) ∧
      L.mem s' (core.num.U64.wrapping_add t 512#u64) = L.mem s (core.num.U64.wrapping_add r 288#u64) ∧
      L.mem s' (core.num.U64.wrapping_add t 504#u64) = L.mem s (core.num.U64.wrapping_add r 296#u64) ∧
      WritesIn st s s' (fun b => b = stA r ∨ b = core.num.U64.wrapping_add t 528#u64 ∨
        b = core.num.U64.wrapping_add t 504#u64 ∨ b = core.num.U64.wrapping_add t 512#u64 ∨ b = faultA t ∨ b = stA t ∨
        b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ∧
      L.mem s' (faultA t) = 0#u64 ⦄ := by
  have hrT : r ∈ T := hcur ▸ h.curT
  have hta := h.tcbs t ht
  have hra := h.tcbs r hrT
  have asr : Aligned (stA r) := by rw [stA_eq]; exact field_aligned hra (by simp) (by simp)
  have a528 : Aligned (core.num.U64.wrapping_add t 528#u64) := field_aligned hta (by simp) (by simp)
  have a504 : Aligned (core.num.U64.wrapping_add t 504#u64) := field_aligned hta (by simp) (by simp)
  generalize e1 : L.wr s (stA r) sched.TS_RESTART = s1
  generalize v4 : L.mem s (core.num.U64.wrapping_add r 288#u64) = pc
  generalize v5 : L.mem s (core.num.U64.wrapping_add r 296#u64) = sp
  generalize ea : L.wr s1 (core.num.U64.wrapping_add t 528#u64) pc = sa
  generalize eb : L.wr sa (core.num.U64.wrapping_add t 504#u64) sp = sb
  have eW : wrRegs2 st s r t = sb := by unfold wrRegs2; rw [e1, v4, v5, ea, eb]
  rw [eW] at hready hsuff
  -- the caller's message registers are not written
  have x4 : L.mem s1 (core.num.U64.wrapping_add r 288#u64) = pc := by
    rw [← v4, ← e1]
    refine L.mem_wr_ne asr (field_aligned hra (by simp) (by simp)) fun e => ?_
    rw [stA_eq, field_val hra (by simp), field_val hra (by simp)] at e; simp at e
  have x5 : L.mem sa (core.num.U64.wrapping_add r 296#u64) = sp := by
    have x51 : L.mem s1 (core.num.U64.wrapping_add r 296#u64) = sp := by
      rw [← v5, ← e1]
      refine L.mem_wr_ne asr (field_aligned hra (by simp) (by simp)) fun e => ?_
      rw [stA_eq, field_val hra (by simp), field_val hra (by simp)] at e; simp at e
    rw [← x51, ← ea]
    exact L.mem_wr_ne a528 (field_aligned hra (by simp) (by simp))
      (tcb_fields_ne hta hra tne (by simp) (by simp))
  -- one iteration of the first loop
  have body : ∀ (x : S) (i j k rg K K' v : U64) (u : Usize), i < 17#u64 → i < 2#u64 →
      lift (UScalar.cast .Usize i) = ok u → Array.index_usize regs.FRAME_REGISTERS u = ok rg →
      (i + 2#u64 : Result U64) = ok j → msg.syscall_arg st x r c.buf j = ok v → rg ≠ layout.reg.SPSR_EL1 →
      rg.val < 384 → K.val = 256 + 8 * rg.val → (i + 1#u64 : Result U64) = ok k →
      tcb.write_registers_loop0.body st t c.buf r 2#u64 x i =
        ok (ControlFlow.cont (L.wr x (core.num.U64.wrapping_add t K) v, k)) := by
    intro x i j k rg K _ v u h17 h2 ec ei ej ev hn hlt hK ek
    have es : regs.sanitise_for_tcb st x t rg v = ok v := by
      unfold regs.sanitise_for_tcb regs.sanitise
      simp only [hn, ↓reduceIte]
    have n17 : i < tcb.N_FRAME := by unfold tcb.N_FRAME; exact h17
    unfold tcb.write_registers_loop0.body
    simp only [n17, h2, ↓reduceIte, ec, ei, ej, ev, es, obj.Tcb.set_reg.val x hta hlt hK, ek, bind_ok]
  have arg : ∀ (x : S) (j rg K : U64), j < 4#u64 → msg.msg_register j = ok rg → rg.val < 384 →
      K.val = 256 + 8 * rg.val → msg.syscall_arg st x r c.buf j = ok (L.mem x (core.num.U64.wrapping_add r K)) := by
    intro x j rg K hj em hlt hK
    have n4 : j < msg.N_MSG_REGISTERS := by unfold msg.N_MSG_REGISTERS; exact hj
    unfold msg.syscall_arg
    simp only [n4, ↓reduceIte, em, bind_ok, obj.Tcb.reg.val x hra hlt hK]
  have fip : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have spv : layout.reg.SP_EL0.val = 31 := by simp [layout.reg.SP_EL0]
  have x4v : layout.reg.X4.val = 4 := by simp [layout.reg.X4]
  have x5v : layout.reg.X5.val = 5 := by simp [layout.reg.X5]
  have nf : layout.reg.FAULT_IP ≠ layout.reg.SPSR_EL1 := by
    unfold layout.reg.FAULT_IP layout.reg.SPSR_EL1; decide
  have ns : layout.reg.SP_EL0 ≠ layout.reg.SPSR_EL1 := by
    unfold layout.reg.SP_EL0 layout.reg.SPSR_EL1; decide
  have arg2 : msg.syscall_arg st s1 r c.buf 2#u64 = ok pc := by
    rw [arg s1 2#u64 layout.reg.X4 288#u64 (by decide) (by unfold msg.msg_register; rfl) (by rw [x4v]; omega)
      (by rw [x4v]; rfl), x4]
  have arg3 : msg.syscall_arg st sa r c.buf 3#u64 = ok sp := by
    rw [arg sa 3#u64 layout.reg.X5 296#u64 (by decide) (by unfold msg.msg_register; rfl) (by rw [x5v]; omega)
      (by rw [x5v]; rfl), x5]
  have c0u : (UScalar.cast .Usize 0#u64 : Usize) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [cast_usize_small (by decide)]; rfl)
  have c1u : (UScalar.cast .Usize 1#u64 : Usize) = 1#usize :=
    UScalar.eq_of_val_eq (by rw [cast_usize_small (by decide)]; rfl)
  have b0 : tcb.write_registers_loop0.body st t c.buf r 2#u64 s1 0#u64 = ok (ControlFlow.cont (sa, 1#u64)) := by
    rw [← ea]
    exact body s1 0#u64 2#u64 1#u64 layout.reg.FAULT_IP 528#u64 0#u64 pc 0#usize (by decide) (by decide) (by rw [c0u]; rfl)
      (by unfold regs.FRAME_REGISTERS; rfl) (by rfl) arg2 nf (by rw [fip]; omega) (by rw [fip]; rfl) (by rfl)
  have b1 : tcb.write_registers_loop0.body st t c.buf r 2#u64 sa 1#u64 = ok (ControlFlow.cont (sb, 2#u64)) := by
    rw [← eb]
    exact body sa 1#u64 3#u64 2#u64 layout.reg.SP_EL0 504#u64 0#u64 sp 1#usize (by decide) (by decide) (by rw [c1u]; rfl)
      (by unfold regs.FRAME_REGISTERS; rfl) (by rfl) arg3 ns (by rw [spv]; omega) (by rw [spv]; rfl) (by rfl)
  have b2 : tcb.write_registers_loop0.body st t c.buf r 2#u64 sb 2#u64 = ok (ControlFlow.done sb) := by
    have c1 : (2#u64 : U64) < 17#u64 := by decide
    have c0 : ¬ ((2#u64 : U64) < 2#u64) := by decide
    simp [tcb.write_registers_loop0.body, tcb.N_FRAME, c1, c0]
  have l0 : tcb.write_registers_loop0 st s1 t c.buf r 2#u64 0#u64 = ok sb := by
    unfold tcb.write_registers_loop0
    rw [loop]
    simp only [b0, bind_ok]
    rw [loop]
    simp only [b1, bind_ok]
    rw [loop]
    simp only [b2, bind_ok]
  have l1 : tcb.write_registers_loop1 st sb t c.buf r 2#u64 0#u64 = ok sb := by
    unfold tcb.write_registers_loop1
    rw [loop]
    have c1 : (0#u64 : U64) < 19#u64 := by decide
    have c0 : ¬ ((17#u64 : U64) < 2#u64) := by decide
    have add : (0#u64 + 17#u64 : Result U64) = ok 17#u64 := by rfl
    simp [tcb.write_registers_loop1.body, tcb.N_GP, tcb.N_FRAME, c1, c0, add]
  have wa_ : WritesIn st s1 sa (· = core.num.U64.wrapping_add t 528#u64) := by rw [← ea]; exact writesIn_wr a528
  have wb : WritesIn st sa sb (· = core.num.U64.wrapping_add t 504#u64) := by rw [← eb]; exact writesIn_wr a504
  have hP : ∀ b, (b = core.num.U64.wrapping_add t 528#u64 ∨ b = core.num.U64.wrapping_add t 504#u64) → RegWordOf t b := by
    rintro b (e | e)
    · exact ⟨528#u64, by simp, by simp, by simp, e⟩
    · exact ⟨504#u64, by simp, by simp, by simp, e⟩
  have hinv : SchedQueuesInv st T Cs Ω H s1 Q R → SchedQueuesInv st T Cs Ω H sb Q R := fun h1 => by
    rw [← eb, ← ea]
    exact inv_wr_field (inv_wr_field h1 ht (K := 528#u64) (by simp) (by simp) (by simp)) ht (K := 504#u64)
      (by simp) (by simp) (by simp)
  have f528 : L.mem sb (core.num.U64.wrapping_add t 528#u64) = pc := by
    refine (wb.mem_eq a528 fun e => ?_).trans (by rw [← ea]; exact L.mem_wr_same a528)
    have ev := congrArg UScalar.val e
    rw [field_val hta (by simp), field_val hta (by simp)] at ev; simp at ev
  have f504 : L.mem sb (core.num.U64.wrapping_add t 504#u64) = sp := by rw [← eb]; exact L.mem_wr_same a504
  refine WP.spec_mono (tcb.decode_write_registers.resumeG (ar := ar) s a c (w := 2#u64) (sm := sb) (sL := sb)
    (P := fun b => b = core.num.U64.wrapping_add t 528#u64 ∨ b = core.num.U64.wrapping_add t 504#u64)
    h hcur ht tne (by simpa using hlen) hflags hbit hcount (by decide) (by rw [e1]; exact l0) l1 hP
    (by rw [e1]; exact (wa_.trans wb)) (by rw [e1]; exact hinv) hrrun hrsc hrsc0 hrrel hractive hrΩ
    hst hinq hsc hsc0 hbound hactive hnsp hΩ hready hsuff hdom haff hres) fun p hp => ?_
  obtain ⟨x, s', a'⟩ := p
  simp only [WP.uncurry'_pair] at hp ⊢
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, regs, w, ft⟩ := hp
  have a512 : Aligned (core.num.U64.wrapping_add t 512#u64) := field_aligned hta (by simp) (by simp)
  have off : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 512 →
      L.mem (L.wr sb (core.num.U64.wrapping_add t 512#u64) (L.mem sb (core.num.U64.wrapping_add t 528#u64)))
        (core.num.U64.wrapping_add t K) = L.mem sb (core.num.U64.wrapping_add t K) := fun K hK hK8 hne =>
    L.mem_wr_ne a512 (field_aligned hta hK hK8) fun e => by
      rw [field_val hta (by simp), field_val hta hK] at e; simp at e; omega
  refine ⟨q1, q2, q3, q4, q5, q6, q7, ?_, ?_, ?_, w.mono fun b hb => ?_, ft⟩
  · rw [regs _ (by simp) (by simp) (by simp), off _ (by simp) (by simp) (by simp), f528]
  · rw [regs _ (by simp) (by simp) (by simp), L.mem_wr_same a512, f528]
  · rw [regs _ (by simp) (by simp) (by simp), off _ (by simp) (by simp) (by simp), f504]
  · rcases hb with hb | (hb | hb) | hb
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (Or.inr hb))

end

end Fl4ProofsA64.P1
