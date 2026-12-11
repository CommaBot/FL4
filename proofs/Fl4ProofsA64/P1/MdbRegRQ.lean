/-
P1 (aarch64, gen 152): **TCB ReadRegisters to `ArmQIAt ∧ TabKeepOrZero`, the optional suspend with
`vcpu::cancel_run`** (Architect 11:49Z ruling, item a; no `hrv`, no `IpcBufC`).

* **`SusW.osk`**: a MdbSspTail `SusW` footprint from a `BlkOK` state keeps every `OS` word (`ofSusW`'s `OSKeep`).
* **`ArmQIAt.ofDFBs`**: MdbArmDfB's `ArmQIAt.ofDFBK` from any `BlkOK` state with `SysPlace` and `SysL` (not only the
  decode's `DecPre` state): a `DFB c Ko Bw` step with `FrBw` extra words gives `ArmQIAt ∧ TabKeep ∧ OSKeep`.
* **`RRQ`** (MdbRegRL's `RRI` with the caller's `STATE` word `TS_RESTART` and the caller current), **`RRQ.reg`**,
  **`RRQ.buf`** (`RRI.reg` / `RRI.buf` with QueueDecTcb's `blk_rf` / QueueSlots7's `blk_of_capw` field frames),
  **`RRQ.run`** (the caller set running: QueueInvAll's `running_bxi` for the end's `BlkOK`, `SysL.dfB`,
  `ArmQIAt.ofDFBs`), **`RRQ.tail`** (the message info, then `run`).
* **`tcb.read_registers.armQ`** (after the caller's restart, a `DelR` / `RsR` state): the optional suspend by
  MdbSusQ's `sched.suspend.dmr` (`SysL.dfMDR`, `ArmQIAt.ofSusW`, `OthF` keeps the caller's `STATE` / buffer words),
  then the copy loops (QueueDecTcbRR's `loopK.gen` on `RRQ`) and `RRQ.tail` / `RRQ.run`; the buffer by MdbXferQ's
  `lookup_bufK` (`BufIn ∧ BufK`: the buffer's words are `FrBw` words).
* Tops: **`tcb.decode_read_registers.armQAt`** (error leaves by MdbHiVsArm's `ArmQIAt.ofStall`; the restart by
  `restart_caller.delRP` → `ArmQIAt.ofDelR`; composed by `ArmQIAt.transZ`), **`tcb.decode.readRegsQAt`**,
  **`syscall.decode_invocation.readRegs_armQIAt`**.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `tcb.decode_read_registers.armQAt`, `tcb.decode.readRegsQAt` and
`readRegs_armQIAt` also post `ArmVsK` (last conjunct; the restart's by MdbHiVsArm's `tcb.restart_caller.armVsK`).

Named premises: none. Case facts: none new. MdbRegRL's `IpcBufC` is not needed here: its `ts` is `DelIn.ts`, its
`ia` is `SysL.ipc` (MdbIpcAl's `IpcAl`) at the decode's state; `hrv` is not needed (`suspend.dmr`).
-/
import Fl4ProofsA64.P1.MdbSusQ
import Fl4ProofsA64.P1.MdbXferQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A `SusW` footprint keeps every `OS` word** (module docstring). -/
theorem SusW.osk {s0 s s' : S} {Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s)
    (w : WritesIn st s s' (SusW st H Cs Vc s)) : OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := h.1
  have hSg := h.2.2.2.2
  exact OSKeep.of_in I.del.os w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | hd | hv) | ⟨y, hy, e⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2 (K8.KW.to7 hk)
    · exact dbg_not_capw q hb hd
    · exact I.del.vc.os b hv ⟨x, hx, h1, h2⟩
    · exact kw7_not_os (Es := EH H) q hSg.sub I.del.sca (fun _ he => he) hx hb h1 h2
        (Or.inl ⟨y, hy, 3672#u64, by simp, by simp, by simp, by simp, e⟩)

/-- **`ArmQIAt.ofDFBK` from any `BlkOK` state** (module docstring). -/
theorem ArmQIAt.ofDFBs {Rp Nt Vc' Ub' Pt' : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Ko : Set Nat} {Bw : U64 → Prop} {Ac3 Ac' : Set U64} {s s' : S}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (d : DFB st H Cs c Ko Bw s s') (hBw : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s b)
    (hS : SysL st H Cs OS ia ie s' ∧ SymL st H Cs s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ OSKeep st OS s s' := by
  obtain ⟨Q, Rq, q⟩ := h.1
  have hSg := h.2.2.2.2
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  have k : OSKeep st OS s s' := OSKeep.of_in P.os d.w fun x hx b hb h1 h2 hF => by
    rcases hF with (hk | ⟨o, -, hl, -, e⟩) | hw
    · exact kw7_not_os (Scs := ∅) (Z := H.scBits) (Es := ∅) q hSg.sub
        (fun _ _ c hc => absurd hc (Set.notMem_empty c)) (fun e he => absurd he (Set.notMem_empty e)) hx hb h1 h2
        (K8.KW.to7 hk)
    · exact B.ly.kslo o hl x hx (by rw [← e]; exact ⟨h1, h2⟩)
    · exact (hBw b hw).1.2.2 x hx ⟨h1, h2⟩
  have hA : ∀ b, (DfW st H.tcbs Cs H.frame H.scBits Ko s b ∨ Bw b) → ¬ AsW (L.ksb s) b := fun b hd => by
    rcases hd with hd | hw
    · exact DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
    · obtain ⟨ptr, z, hp, hz, h1, h2⟩ := (hBw b hw).1.2.1
      exact fun ha => frObj_notAsW hks F.ksw hp hz h1 h2 ha
  exact (fun h => ⟨h.1, h.2, k⟩) (ArmQIAt.ofWK hvr d.w hA k hS hb
    (ArmVsK.ofFoot P.heap q d.w (fun b hb => hb.imp_right fun hw => Or.inr (hBw b hw).2) hA).toVs)

/-- (A64-S1A gen 31) **A `DFB` step with `FrBw ∧ FrCw` extra words keeps every placed `VsR` word** (MdbArmVsG's
`ArmVsK.ofFoot`; `ofDFBs`'s footprint). -/
theorem ArmVsK.ofDFBs {Rp Nt Vc' Ub' Pt' : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Ko : Set Nat} {Bw : U64 → Prop} {Ac3 : Set U64} {s s' : S}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac3 s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s) Pt') (hks : HeapKsOff H (L.ksb s))
    (d : DFB st H Cs c Ko Bw s s') (hBw : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s b) :
    ArmVsK st H OS Vc s s' := by
  obtain ⟨Q, Rq, q⟩ := h.1
  have F : TabF st H Cs OS s := TabF.of hvr q B.ly.ksw P.core0
  refine ArmVsK.ofFoot P.heap q d.w (fun b hb => hb.imp_right fun hw => Or.inr (hBw b hw).2) fun b hd => ?_
  rcases hd with hd | hw
  · exact DfW.notAsW P.heap F hvr (fun c hc => q.nodes c hc) hd
  · obtain ⟨ptr, z, hp, hz, h1, h2⟩ := (hBw b hw).1.2.1
    exact fun ha => frObj_notAsW hks F.ksw hp hz h1 h2 ha

/-! ## The write phase with the caller's state -/

/-- **`RRI` with the caller restarting and current** (module docstring). -/
def RRQ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Ac : Set U64) (c : U64) (Bw : U64 → Prop)
    (s3 s' : S) : Prop :=
  RRI st H Cs Ac c Bw s3 s' ∧ L.mem s' (stA c) = sched.TS_RESTART ∧ L.curW s' = c

theorem RRQ.reg {c : U64} {Bw : U64 → Prop} {s3 s1 : S} (h : RRQ st H Cs Ac c Bw s3 s1) (hc : c ∈ H.tcbs)
    {r v : U64} (hr : r.val < 384) : obj.Tcb.set_reg st c s1 r v ⦃ RRQ st H Cs Ac c Bw s3 ⦄ :=
  WP.spec_mono (obj.Tcb.set_reg.dfX (c := c) (Ko := ∅) (v := v) (LvC.of_blk h.1.2) hc hr) fun _ ⟨d, w⟩ => by
    obtain ⟨b', -, ec, f⟩ := blk_rf h.1.2 w
    exact ⟨⟨h.1.1.trans (DFB.ofDF d), b'⟩,
      by rw [stA_eq, f c hc 3328#u64 (by simp) (by simp) (by simp), ← stA_eq]; exact h.2.1, ec.trans h.2.2⟩

theorem RRQ.buf {c buf : U64} {s3 s1 : S} (hH : HeapOK H) (hb : buf ≠ 0#u64 → BufIn H OS buf)
    (h0 : buf ≠ 0#u64) (h : RRQ st H Cs Ac c (RRBw buf) s3 s1) (hc : c ∈ H.tcbs) {j v : U64} (hj : j.val < 128) :
    msg.buf_set st s1 buf j v ⦃ RRQ st H Cs Ac c (RRBw buf) s3 ⦄ := by
  unfold msg.buf_set
  simp only [lift, bind_ok]
  refine WP.spec_mono (LawfulStore.write_spec s1 _ v) fun s2 e => ?_
  subst e
  obtain ⟨hal, ptr, z, hp, h1, h2, -⟩ := hb h0
  have hf := hH.fits ptr _ hp
  simp only [HKind.bits] at hf
  have hv : (wa buf (core.num.U64.wrapping_mul j 8#u64)).val = buf.val + 8 * j.val := by
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    omega
  have hW : RRBw buf (wa buf (core.num.U64.wrapping_mul j 8#u64)) :=
    ⟨h0, by unfold Aligned; rw [hv]; omega, by rw [hv]; omega, by rw [hv]; omega⟩
  have hBw : ∀ b, RRBw buf b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb' => (BufIn.word hH (hb h0) hb').1
  have w : WritesIn st s1 (L.wr s1 (wa buf (core.num.U64.wrapping_mul j 8#u64)) v) (RRBw buf) :=
    (writesIn_wr (st := st) (s := s1) (v := v) hW.2.1).mono fun b e => by subst e; exact hW
  obtain ⟨b', -, ec, -, -, f, -, -⟩ := blk_of_capw h.1.2 w fun b hb' => Or.inr (hBw b hb')
  exact ⟨⟨h.1.1.trans (DFB.ofBw (LvC.of_blk h.1.2) w hBw), b'⟩,
    by rw [stA_eq, f c hc 3328#u64 (by simp) (by simp) (by simp), ← stA_eq]; exact h.2.1, ec.trans h.2.2⟩

set_option maxHeartbeats 1000000 in
/-- **The caller set running** (module docstring). -/
theorem RRQ.runX {Rp Nt Vc' Ub' Pt' : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Bw : U64 → Prop} {s3 s5 : S}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s3) Pt') (hks : HeapKsOff H (L.ksb s3))
    (P3 : SysPlace st H Cs H.frame Rp Nt OS s3 extra slot) (h3 : BK s3) (hc3 : L.curW s3 = c)
    (hrun : Runnable (L.mem s3 (stA c))) (B3 : SysL st H Cs OS ia ie s3) (Y3 : SymL st H Cs s3)
    (hc : c ∈ H.tcbs) (hFr : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s3 b) (h : RRQ st H Cs Ac c Bw s3 s5) :
    sched.set_thread_state st s5 c sched.TS_RUNNING ⦃ s6 =>
      (ArmQIAt st H Cs OS Vc ia ie s3 s6 ∧ TabKeep st s3 s6) ∧ ArmVsK st H OS Vc s3 s6 ∧ OSKeep st OS s3 s6 ∧ BK s6 ⦄ := by
  refine WP.spec_mono (WP.spec_and (sched.set_thread_state.dfA s5 c _ h.1.2 hc)
    (sched.set_thread_state.running_bxi h.1.2.bxi hc h.2.1)) ?_
  rintro s6 ⟨⟨f6, l6⟩, b6⟩
  have d : DFB st H Cs c ∅ Bw s3 s6 := h.1.1.trans (DFB.ofDF (DF.ofKL f6 l6 (tc_le _ _)))
  subst hc3
  have hS := SysL.dfB P3 h3.bxi hrun (fun _ h => absurd h (Set.notMem_empty _)) (fun b hb => (hFr b hb).1.1)
    (fun x hx b h1 h2 hb => (hFr b hb).1.2.2 x hx ⟨h1, h2⟩) B3 Y3 d
  have X := ArmQIAt.ofDFBs (Vc := Vc) P3 B3 h3 hvr hks d hFr hS b6.blk
  exact ⟨⟨X.1, X.2.1⟩, ArmVsK.ofDFBs P3 B3 h3 hvr hks d hFr, X.2.2, b6.blk⟩

/-- **The caller set running** (module docstring). Without the end state's `BlkOK` (`RRQ.runX`). -/
theorem RRQ.run {Rp Nt Vc' Ub' Pt' : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Bw : U64 → Prop} {s3 s5 : S}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s3) Pt') (hks : HeapKsOff H (L.ksb s3))
    (P3 : SysPlace st H Cs H.frame Rp Nt OS s3 extra slot) (h3 : BK s3) (hc3 : L.curW s3 = c)
    (hrun : Runnable (L.mem s3 (stA c))) (B3 : SysL st H Cs OS ia ie s3) (Y3 : SymL st H Cs s3)
    (hc : c ∈ H.tcbs) (hFr : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s3 b) (h : RRQ st H Cs Ac c Bw s3 s5) :
    sched.set_thread_state st s5 c sched.TS_RUNNING ⦃ s6 =>
      (ArmQIAt st H Cs OS Vc ia ie s3 s6 ∧ TabKeep st s3 s6) ∧ ArmVsK st H OS Vc s3 s6 ∧ OSKeep st OS s3 s6 ⦄ :=
  WP.spec_mono (RRQ.runX hvr hks P3 h3 hc3 hrun B3 Y3 hc hFr h) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 1000000 in
/-- **The tail**: the message info, then the caller set running (`RRQ.run`). -/
theorem RRQ.tailX {Rp Nt Vc' Ub' Pt' : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Bw : U64 → Prop} {s3 s' : S} {a1 : A}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s3) Pt') (hks : HeapKsOff H (L.ksb s3))
    (P3 : SysPlace st H Cs H.frame Rp Nt OS s3 extra slot) (h3 : BK s3) (hc3 : L.curW s3 = c)
    (hrun : Runnable (L.mem s3 (stA c))) (B3 : SysL st H Cs OS ia ie s3) (Y3 : SymL st H Cs s3)
    (hc : c ∈ H.tcbs) (hFr : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s3 b) (h : RRQ st H Cs Ac c Bw s3 s') (x y : U64) :
    (do
      let i ← lift (wa x y)
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 i
      let s5 ← msg.set_msg_info st s' c mi
      let s6 ← sched.set_thread_state st s5 c sched.TS_RUNNING
      ok (s6, a1)) ⦃ r => (ArmQIAt st H Cs OS Vc ia ie s3 r.1 ∧ TabKeep st s3 r.1) ∧ ArmVsK st H OS Vc s3 r.1 ∧
        OSKeep st OS s3 r.1 ∧ BK r.1 ⦄ := by
  simp only [lift, bind_ok]
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (Pₘ := RRQ st H Cs Ac c Bw s3) ?_ fun s5 h5 => ?_
  · unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
      RRQ.reg h hc (by simp [layout.reg.MSG_INFO, layout.reg.X1])
  exact WP.spec_bind (RRQ.runX hvr hks P3 h3 hc3 hrun B3 Y3 hc hFr h5) fun s6 h6 => (WP.spec_ok _).2 h6

/-- **The tail**: the message info, then the caller set running (`RRQ.run`). Without the end state's `BlkOK` (`RRQ.tailX`). -/
theorem RRQ.tail {Rp Nt Vc' Ub' Pt' : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot c : U64}
    {Bw : U64 → Prop} {s3 s' : S} {a1 : A}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc' Ub' (L.ksb s3) Pt') (hks : HeapKsOff H (L.ksb s3))
    (P3 : SysPlace st H Cs H.frame Rp Nt OS s3 extra slot) (h3 : BK s3) (hc3 : L.curW s3 = c)
    (hrun : Runnable (L.mem s3 (stA c))) (B3 : SysL st H Cs OS ia ie s3) (Y3 : SymL st H Cs s3)
    (hc : c ∈ H.tcbs) (hFr : ∀ b, Bw b → FrBw H OS b ∧ FrCw st OS s3 b) (h : RRQ st H Cs Ac c Bw s3 s') (x y : U64) :
    (do
      let i ← lift (wa x y)
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 i
      let s5 ← msg.set_msg_info st s' c mi
      let s6 ← sched.set_thread_state st s5 c sched.TS_RUNNING
      ok (s6, a1)) ⦃ r => (ArmQIAt st H Cs OS Vc ia ie s3 r.1 ∧ TabKeep st s3 r.1) ∧ ArmVsK st H OS Vc s3 r.1 ∧
        OSKeep st OS s3 r.1 ⦄ :=
  WP.spec_mono (RRQ.tailX hvr hks P3 h3 hc3 hrun B3 Y3 hc hFr h x y) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## ReadRegisters -/

set_option maxHeartbeats 4000000 in
/-- **`read_registers` after the caller's restart to `ArmQIAt ∧ TabKeep`** (module docstring). -/
theorem tcb.read_registers.armQX {s0 s2 : S} {a : A} {src n : U64} {sus call : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R2 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s2)
    (R : RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s0 s2) (hks : HeapKsOff H (L.ksb s0))
    (hc2 : L.curW s2 = L.curW s0) (hst : L.mem s2 (stA (L.curW s0)) = sched.TS_RESTART)
    (hsrc : src ∈ H.tcbs) (hne : src ≠ L.curW s0)
    (hnm : ∀ k, H src = some k → ∃ x ∈ OS, NamesA (capA st s2 x) src k)
    (hL : msg.lookup_ipc_buffer st s2 true (L.curW s0) ⦃ b => b ≠ 0#u64 → BufIn H OS b ∧ BufK H b ∧ BufCw st OS s2 b ⦄) :
    tcb.read_registers st ar s2 a src sus n call ⦃ r =>
      (ArmQIAt st H Cs OS Vc ia ie s2 r.1 ∧ TabKeep st s2 r.1) ∧ ArmVsK st H OS Vc s2 r.1 ∧ OSKeep st OS s2 r.1 ∧
        BK r.1 ⦄ := by
  have hct : L.curW s0 ∈ H.tcbs := by rw [← hc2]; exact R.blk.1.choose_spec.choose_spec.curT
  have hT := R.blk.1.choose_spec.choose_spec.tcbs
  have hH := R.pl.heap
  have hne' : L.curW s0 ≠ src := fun e => hne e.symm
  have hW : ∀ v ∈ Vc, VcWords H.omega H.frame v := fun v hv => (I.vty.obj v hv).1
  have kb2 : L.ksb s2 = L.ksb s0 := R2.jv.ksb
  unfold tcb.read_registers
  refine WP.spec_bind (sched.cur_thread.spec s2) fun ct ect => ?_
  have e : ct = L.curW s0 := (show ct = L.curW s2 from ect).trans hc2
  subst e
  refine WP.spec_bind (Pₘ := fun r : S × A => SysL st H Cs OS ia ie r.1 ∧ SymL st H Cs r.1 ∧
      SysPlace st H Cs H.frame H.replies H.ntfns OS r.1 extra slot ∧ (BK r.1) ∧ L.curW r.1 = L.curW s0 ∧
      L.mem r.1 (stA (L.curW s0)) = sched.TS_RESTART ∧
      msg.lookup_ipc_buffer st r.1 true (L.curW s0) = msg.lookup_ipc_buffer st s2 true (L.curW s0) ∧
      L.ksb r.1 = L.ksb s0 ∧ OSKeep st OS s2 r.1 ∧ (ArmQIAt st H Cs OS Vc ia ie s2 r.1 ∧ TabKeep st s2 r.1) ∧
      ArmVsK st H OS Vc s2 r.1) ?_ ?_
  · split
    · refine WP.spec_mono (sched.suspend.dmr a src R.blk hsrc R.sys.ly.h0 R.sys.vr R.sym (R.na src hsrc)
        (fun hnz => (R2.jv.2.run src hsrc).resolve_left hnz) hW hct) ?_
      rintro ⟨s3, a3⟩ hh
      simp only [WP.uncurry'_pair] at hh ⊢
      obtain ⟨b3, d3, o3, c3⟩ := hh
      have hS3 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R2.jv.2.w hb).2.1) R.blk I.del.sca hnm hnm
        R2.sys d3
      have k : OSKeep st OS s2 s3 := SusW.osk I R.blk d3.w
      have ko : ∀ K : U64, (K.val = 3328 ∨ K.val = 3512 ∨ K.val = 64 ∨ K.val = 72) →
          L.mem s3 (wa (L.curW s0) K) = L.mem s2 (wa (L.curW s0) K) := fun K hK =>
        o3 _ hct hne' K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨hS3.1, hS3.2, R.pl.keepO k d3.w.1, b3, c3.trans hc2, ?_, ?_, d3.w.1.trans kb2, k,
        ArmQIAt.ofSusW I R2 hks R.pl.core0 R.blk d3.w hS3 b3, (ArmVsK.ofSusW I R2 hks R.pl.core0 R.blk d3.w).2.1⟩
      · rw [stA_eq, ko 3328#u64 (by simp), ← stA_eq]; exact hst
      · exact lookup_buf_agree (ko 3512#u64 (by simp))
          (by rw [sbA_field (hT _ hct)]; exact ko 64#u64 (by simp))
          (by rw [sbA8_field (hT _ hct)]; exact ko 72#u64 (by simp))
    · exact (WP.spec_ok _).2 ⟨R.sys, R.sym, R.pl, R.blk, hc2, hst, rfl, kb2, OSKeep.rfl' s2,
        ArmQIAt.ofSusW I R2 hks R.pl.core0 R.blk (WritesIn.refl _ _) ⟨R.sys, R.sym⟩ R.blk, ArmVsK.refl s2⟩
  rintro ⟨s3, a1⟩ ⟨B3, Y3, P3, b3, ec3, st3, lk3, kb3, k23, A23, K23⟩
  try simp only [uncurry_apply_pair]
  have hvr3 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := by rw [kb3]; exact I.del.vr
  have hks3 : HeapKsOff H (L.ksb s3) := by rw [kb3]; exact hks
  have hrun3 : Runnable (L.mem s3 (stA (L.curW s0))) := by rw [st3]; exact Or.inr (Or.inl rfl)
  have I0 : ∀ {Bw : U64 → Prop}, RRQ st H Cs Ac (L.curW s0) Bw s3 s3 := fun {_} =>
    ⟨⟨DFB.ofDF (DF.refl _), b3⟩, st3, ec3⟩
  split
  swap
  · exact WP.spec_bind (RRQ.runX (Bw := RRBw 0#u64) hvr3 hks3 P3 b3 ec3 hrun3 B3 Y3 hct
      (fun b hb => absurd rfl hb.1) I0) fun s4 h4 => (WP.spec_ok _).2
        ⟨⟨A23.1.transV h4.1.1 (K23.trans k23 h4.2.1).toVs, A23.2.trans h4.1.2⟩, K23.trans k23 h4.2.1,
          OSKeep.trans' k23 h4.2.2.1, h4.2.2.2⟩
  rw [lk3]
  refine WP.spec_bind hL fun buf hbuf => ?_
  have hFr : ∀ b, RRBw buf b → FrBw H OS b ∧ FrCw st OS s3 b := fun b hb => by
    obtain ⟨hI, ⟨ptr, z, hp, hz, g1, g2⟩, hC⟩ := hbuf hb.1
    have hw := BufIn.word hH hI hb
    obtain ⟨-, -, g3, g4⟩ := hb
    exact ⟨⟨hw.1, ⟨ptr, z, hp, hz, by omega, by omega⟩, hw.2⟩, FrCw.keepO k23 (hC b g3 g4)⟩
  have hRg : ∀ s1 r v, RRQ st H Cs Ac (L.curW s0) (RRBw buf) s3 s1 → r.val < 384 →
      obj.Tcb.set_reg st (L.curW s0) s1 r v ⦃ RRQ st H Cs Ac (L.curW s0) (RRBw buf) s3 ⦄ :=
    fun _ _ _ h hr => RRQ.reg h hct hr
  have hBg : buf ≠ 0#u64 → ∀ s1 j v, RRQ st H Cs Ac (L.curW s0) (RRBw buf) s3 s1 → j.val < 128 →
      msg.buf_set st s1 buf j v ⦃ RRQ st H Cs Ac (L.curW s0) (RRBw buf) s3 ⦄ :=
    fun h0 _ _ _ h hj => RRQ.buf hH (fun h => (hbuf h).1) h0 h hct hj
  have T : ∀ {s' : S}, RRQ st H Cs Ac (L.curW s0) (RRBw buf) s3 s' → ∀ x y : U64,
      (do
        let i ← lift (wa x y)
        let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 i
        let s5 ← msg.set_msg_info st s' (L.curW s0) mi
        let s6 ← sched.set_thread_state st s5 (L.curW s0) sched.TS_RUNNING
        ok (s6, a1)) ⦃ r => ArmQIAt st H Cs OS Vc ia ie s2 r.1 ∧ TabKeep st s2 r.1 ∧ ArmVsK st H OS Vc s2 r.1 ∧
          OSKeep st OS s2 r.1 ∧ BK r.1 ⦄ := fun {_} h x y =>
    WP.spec_mono (RRQ.tailX (Vc := Vc) (a1 := a1) hvr3 hks3 P3 b3 ec3 hrun3 B3 Y3 hct hFr h x y) fun _ h =>
      ⟨A23.1.transV h.1.1 (K23.trans k23 h.2.1).toVs, A23.2.trans h.1.2, K23.trans k23 h.2.1,
        OSKeep.trans' k23 h.2.2.1, h.2.2.2⟩
  refine WP.spec_bind (hRg s3 _ 0#u64 I0 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s4 h4 => ?_
  refine WP.spec_bind (tcb.read_registers_loop0.gen h4 hRg) ?_
  rintro ⟨s5, i⟩ h5
  try simp only [uncurry_apply_pair]
  repeat' (first
    | exact T ‹_› _ _
    | exact WP.spec_mono (T ‹_› _ _) fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    | (refine WP.spec_bind (tcb.read_registers_loop1.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop3.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop5.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop7.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop9.gen ‹_› (hBg (by simpa using ‹(buf != 0#u64) = true›))) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop2.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop4.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop6.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | (refine WP.spec_bind (tcb.read_registers_loop8.gen ‹_› hRg) ?_
       rintro ⟨_, _⟩ _; try simp only [uncurry_apply_pair])
    | split
    | (step as ⟨_, _⟩))

/-- **`read_registers` after the caller's restart to `ArmQIAt ∧ TabKeep`** (module docstring). Without the end state's `BlkOK` (`tcb.read_registers.armQX`). -/
theorem tcb.read_registers.armQ {s0 s2 : S} {a : A} {src n : U64} {sus call : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R2 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s2)
    (R : RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s0 s2) (hks : HeapKsOff H (L.ksb s0))
    (hc2 : L.curW s2 = L.curW s0) (hst : L.mem s2 (stA (L.curW s0)) = sched.TS_RESTART)
    (hsrc : src ∈ H.tcbs) (hne : src ≠ L.curW s0)
    (hnm : ∀ k, H src = some k → ∃ x ∈ OS, NamesA (capA st s2 x) src k)
    (hL : msg.lookup_ipc_buffer st s2 true (L.curW s0) ⦃ b => b ≠ 0#u64 → BufIn H OS b ∧ BufK H b ∧ BufCw st OS s2 b ⦄) :
    tcb.read_registers st ar s2 a src sus n call ⦃ r =>
      (ArmQIAt st H Cs OS Vc ia ie s2 r.1 ∧ TabKeep st s2 r.1) ∧ ArmVsK st H OS Vc s2 r.1 ∧ OSKeep st OS s2 r.1 ⦄ :=
  WP.spec_mono (tcb.read_registers.armQX I R2 R hks hc2 hst hsrc hne hnm hL) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **`decode_read_registers.armQAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem tcb.decode_read_registers.armSAtX {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_read_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧ OSKeep st OS s r.2.1 ∧
        BK r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have E1 : ArmQIAt st H Cs OS Vc ia ie s s1 ∧ TabKeepOrZero st s s1 ∧ ArmVsK st H OS Vc s s1 ∧
      OSKeep st OS s s1 :=
    (fun h => ⟨h.1, h.2, ArmVsK.ofDFI I D P B d1, ds1.1⟩) (ArmQIAt.ofStall I h1 d1 ds1 vk1
      (SysL.df (Ko := ∅) P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _)) B Y d1) (ArmVsK.ofDFI I D P B d1))
  have est : L.mem s1 (stA (L.curW s1)) = L.mem s (stA (L.curW s)) := by
    rw [h1.cur, stA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have hr := runnable_ok D.run
  unfold tcb.decode_read_registers
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · simp only [error.truncated, error.sys, bind_ok]; exact (WP.spec_ok _).2 ⟨E1.1, E1.2.1, E1.2.2.1, E1.2.2.2, h1.bxi.blk⟩
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun n _ => ?_
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · step as ⟨i, _⟩
    simp only [error.range, error.sys, bind_ok]; exact (WP.spec_ok _).2 ⟨E1.1, E1.2.1, E1.2.2.1, E1.2.2.2, h1.bxi.blk⟩
  step as ⟨i, _⟩
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · simp only [error.range, error.sys, bind_ok]; exact (WP.spec_ok _).2 ⟨E1.1, E1.2.1, E1.2.2.1, E1.2.2.2, h1.bxi.blk⟩
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · simp only [error.illegal, error.sys, bind_ok]; exact (WP.spec_ok _).2 ⟨E1.1, E1.2.1, E1.2.2.1, E1.2.2.2, h1.bxi.blk⟩
  rename_i hne
  have hne' : t ≠ L.curW s := by
    intro e; apply hne; rw [e, show ct = L.curW s from ect.trans h1.cur]; simp
  refine WP.spec_bind (WP.spec_and (WP.spec_and (tcb.restart_caller.delRP I D P B Y h1 d1 ds1 vk1)
    (tcb.restart_caller.armVsK I D P B h1 d1 ds1)) (WP.spec_and (Stalled.restart D h1)
      (tcb.restart_caller.blk (Es := ∅) s1 h1.bxi.blk (est ▸ hr.1) (est ▸ hr.2)))) ?_
  rintro s2 ⟨⟨⟨⟨RS2, R2⟩, Q2, Z2⟩, K2⟩, ⟨-, -, ec2, -⟩, ⟨-, -, est2, -⟩⟩
  rw [h1.cur] at est2
  have hx : sbA (L.curW s) ∈ OS := by rw [sbA_slotIdx]; exact I.ts _ hct 2#u64 (by simp)
  have hL : msg.lookup_ipc_buffer st s2 true (L.curW s) ⦃ b => b ≠ 0#u64 → BufIn H OS b ∧ BufK H b ∧
      BufCw st OS s2 b ⦄ :=
    lookup_bufKC R2.sys P.heap hx (R2.sys.ipc _ hct)
  simp only [lift, bind_ok]
  refine WP.spec_bind (tcb.read_registers.armQX (ar := ar) I R2 RS2 hks ec2 est2 ht hne' (RS2.namedT hcap ht) hL) ?_
  rintro ⟨s3, a3⟩ h3
  exact (WP.spec_ok _).2 ((fun h => ⟨h.1, h.2, ArmVsK.trans K2.1 K2.2 h3.2.1, OSKeep.trans' K2.2 h3.2.2.1, h3.2.2.2⟩)
    (ArmQIAt.transZ (ArmQIAt.ofDelR R2 Q2 Z2.1.toVs) Z2 h3.1 ⟨h3.2.1, h3.2.2.1⟩))

/-- **`decode_read_registers.armQAt` exporting the slot fact** (A64-S1A gen 41). Without the end state's `BlkOK` (`tcb.decode_read_registers.armSAtX`). -/
theorem tcb.decode_read_registers.armSAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_read_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧ OSKeep st OS s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_read_registers.armSAtX I D P B Y hks hcap h1 d1 ds1 vk1) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- **`decode_read_registers` after the stall to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode_read_registers.armQAt {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_read_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode_read_registers.armSAt I D P B Y hks hcap h1 d1 ds1 vk1) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

local macro "lbl_neR" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.TCBReadRegisters, fl4_abi.label.TCBWriteRegisters, fl4_abi.label.TCBCopyRegisters,
    fl4_abi.label.TCBConfigure, fl4_abi.label.TCBSetPriority, fl4_abi.label.TCBSetMCPriority,
    fl4_abi.label.TCBSetSchedParams, fl4_abi.label.TCBSetTimeoutEndpoint, fl4_abi.label.TCBSetIPCBuffer,
    fl4_abi.label.TCBSetSpace, fl4_abi.label.TCBSuspend, fl4_abi.label.TCBResume, fl4_abi.label.TCBBindNotification,
    fl4_abi.label.TCBUnbindNotification, fl4_abi.label.TCBSetTLSBase, fl4_abi.label.TCBSetPACKeys,
    fl4_abi.label.TCBSetHighVSpace, fl4_abi.label.TCBSetBreakpoint, fl4_abi.label.TCBGetBreakpoint,
    fl4_abi.label.TCBUnsetBreakpoint, fl4_abi.label.TCBConfigureSingleStepping, fl4_abi.label.TCBSetEPTRoot,
    fl4_abi.label.TCBSetFlags, fl4_abi.label.TCBSetTimer, fl4_abi.label.TCBReadFPU, core.num.U64.MAX, U64.rMax]))

set_option maxHeartbeats 2000000 in
/-- **`readRegsQAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem tcb.decode.readRegsSAtX (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBReadRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧ OSKeep st OS s r.2.1 ∧
        BK r.2.1 ⦄ := by
  unfold tcb.decode
  refine WP.spec_bind (smp.remote_tcb_stall.delS hA D I a t) ?_
  rintro ⟨s1, a1⟩ ⟨⟨h1, d1⟩, ds1, vk1⟩
  try simp only [uncurry_apply_pair]
  iterate 3
    refine spec_ite (fun hc => absurd (hl.symm.trans hc) ?_) fun _ => ?_
    · lbl_neR
  refine spec_ite (fun _ => ?_) fun hc => absurd hl hc
  exact tcb.decode_read_registers.armSAtX I D P B Y hks hcap h1 d1 ds1 vk1

/-- **`readRegsQAt` exporting the slot fact** (A64-S1A gen 41). Without the end state's `BlkOK` (`tcb.decode.readRegsSAtX`). -/
theorem tcb.decode.readRegsSAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBReadRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧ OSKeep st OS s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.readRegsSAtX hA I D P B Y hks hcap hl) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **TCB ReadRegisters to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem tcb.decode.readRegsQAt (hA : P0.ArchTotal ar) {s : S} {a : A} {lbl t len buf : U64} {call : Bool}
    {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (hl : lbl = fl4_abi.label.TCBReadRegisters) :
    tcb.decode st ar s a lbl t { length := len, buf, call, slot, extra } ⦃ r =>
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ⦄ :=
  WP.spec_mono (tcb.decode.readRegsSAt hA I D P B Y hks hcap hl) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`readRegs_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.readRegs_armSAtX (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ∧
        BK s' ⦄ :=
  syscall.decode_invocation.tcbG
    (Φ := fun x => ArmQIAt st H Cs OS Vc ia ie s x ∧ TabKeepOrZero st s x ∧ ArmVsK st H OS Vc s x ∧
      OSKeep st OS s x ∧ BK x)
    ((fun h => ⟨h.1, h.2, ArmVsK.refl s, OSKeep.rfl' s, D.bxi.blk⟩) (ArmQIAt.ofPR ⟨B, Y⟩ ⟨Ac, D.bxi.blk⟩ id (PoolR.refl s) (ArmVs.refl s)))
    a len blk call don fp buf
    fun _ _ e => tcb.decode.readRegsSAtX hA I D P B Y hks hcap (e.trans hl)

/-- **`readRegs_armQIAt` exporting the slot fact** (A64-S1A gen 41). Without the end state's `BlkOK` (`syscall.decode_invocation.readRegs_armSAtX`). -/
theorem syscall.decode_invocation.readRegs_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.readRegs_armSAtX hA I D P B Y hks hcap a hl len blk call don fp buf) fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **The Thread arm of `decode_invocation` at ReadRegisters to `ArmQIAt ∧ TabKeepOrZero`** (module docstring). -/
theorem syscall.decode_invocation.readRegs_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {t : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.TCBReadRegisters)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Thread t) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.readRegs_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
