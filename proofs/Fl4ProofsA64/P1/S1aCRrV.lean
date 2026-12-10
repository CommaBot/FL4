/-
P1 (aarch64, A64-P1 Wave-24 slot 2, E1): **TCB `ReadRegisters` keeps the VCPU typing** (the template is `tcb.copy_registers.vcty`).

`read_registers` may `suspend src` (`vcpu::cancel_run` zeroes VCPU words), so `VcTy` does not follow from `tcb.read_registers.armQX`'s post;
the body is walked as `armQX` does, with `VcTy` carried.
* **`VKeep.ofDFB`**: `VKeep.ofDfW` for a `DFB` footprint (`DfW` or the extra words `Bw`), the extra words off every VCPU word, off the `OS` slots
  and in `Ω \ Sg`.
* **`FrCw.mem_ub`**, **`DFB.vt`**: a caller-buffer word (`FrBw ∧ FrCw`) is a `Ub` word (`FrUb`), hence no VCPU word (`VcOK.ubv`).
* **`RRQ.runV`**, **`RRQ.tailV`**: the end of the write phase (`set_thread_state running`, with the message info) as a `DFB` step from the base `s3`.
* **`tcb.read_registers.vcty`**: `VcTy` at the end (the suspend by `sched.suspend.vcty`, the write phase by `DFB.vt`).
* **`tcb.decode_read_registers.vcty`**: after the target's stall, `BlkOK`, `VcTy` and the state block's base at the end.

Named premises: none new. New file only.
-/
import Fl4ProofsA64.P1.S1aCTcbSusV
import Fl4ProofsA64.P1.S1aCTcbRsV
import Fl4ProofsA64.P1.MdbRegRQ

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}
  {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "BK" s => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s
local notation "VT" s => VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s

set_option maxHeartbeats 4000000 in
/-- **A `DFB` footprint keeps the `VcTy` words** when its extra words are off the VCPU and the `OS` words (module docstring). -/

theorem VKeep.ofDFB {Ko : Set Nat} {Bw : U64 → Prop} {OS Vc Ub : Set U64} {s s' : S} (h : BK s)
    (hO : OSOK H.tcbs H.omega H.frame OS) (hV : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hA : ScApart H.scs H.scBits OS)
    (hv : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (kslo : ∀ o : U64, o.val < 224 → ∀ y ∈ OS, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32))
    (hBw : ∀ b, Bw b → (b ∈ H.omega ∧ b ∉ H.frame) ∧ ¬ VcW Vc b ∧ ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32))
    (w : WritesIn st s s' (fun b => DfW st H.tcbs Cs H.frame H.scBits Ko s b ∨ Bw b)) : VKeep st H.tcbs Vc s s' := by
  obtain ⟨Q, R, q⟩ := h.1
  have hob := h.2.2.1.1
  have hsub := h.2.2.2.2.sub
  have hE : ∀ e ∈ (∅ : Set U64), H e = some .ep ∨ H e = some .ntfn := fun _ he => he.elim
  have ksΩ : ∀ o : U64, o.val < 224 → o.val % 8 = 0 → OutsideObjs st H.tcbs Cs s (wa (L.ksb s) o) :=
    fun o ho h8 => q.omega _ (ks_lo h ho h8).1
  have lk : ∀ t ∈ H.tcbs, ∀ K' : U64, (K'.val = 3664 ∨ K'.val = 3672) → L.mem s' (wa t K') = L.mem s (wa t K') :=
    fun t ht K' hK => by
      have hn := lnk_not_kw8 (Scs := H.scs) (Es := ∅) q hob hsub hE ht hK
      refine WritesIn.mem_eq w (field_aligned (q.tcbs t ht) (by omega) (by omega)) fun hF => ?_
      rcases hF with (hk | ⟨o, -, ho, h8, e⟩) | hb'
      · exact hn.1 (kw8_scsE hk)
      · have hK1 : K'.val < 4096 := by omega
        exact out_ne_field (ksΩ o ho h8) ht (q.tcbs t ht) hK1 (by rw [e])
      · have hK1 : K'.val < 4096 := by omega
        exact out_ne_field (q.omega _ (hBw _ hb').1.1) ht (q.tcbs t ht) hK1 rfl
  have cw : ∀ y ∈ OS, ∀ b, W7.CapW H.tcbs H.omega H.frame b → y.val ≤ b.val → b.val < y.val + 32 → Aligned b →
      L.mem s' b = L.mem s b := fun y hy b hb h1 h2 hal =>
    WritesIn.mem_eq w hal fun hF => by
      rcases hF with (hk | ⟨o, -, ho, h8, e⟩) | hb'
      · exact kw7_not_os (Es := ∅) q hsub hA hE hy hb h1 h2 (K8.KW.to7 (kw8_scsE hk))
      · subst e; exact kslo o ho y hy ⟨h1, h2⟩
      · exact (hBw _ hb').2.2 y hy ⟨h1, h2⟩
  refine { ksb := w.1, vc := (fun b hb => ?_), bnd := (fun t ht => lk t ht _ (Or.inl (by simp))),
           run := (fun t ht => lk t ht 3672#u64 (Or.inr (by simp))), cap := (fun t ht => Or.inl ?_) }
  · obtain ⟨hal, hΩ, hS⟩ := hv.w hb
    have hn := vcw_not_kw8 (Scs := H.scs) (Es := ∅) q hV hE ⟨hΩ, hS⟩ hb
    refine WritesIn.mem_eq w hal fun hF => ?_
    rcases hF with (hk | ⟨o, -, ho, h8, e⟩) | hb'
    · exact hn.1 (kw8_scsE hk)
    · exact hv.ks b hb o (by omega) e.symm
    · exact (hBw _ hb').2.1 hb
  · have hy := hV.bcov t ht
    obtain ⟨v8, -, -⟩ := vals hO hy
    rw [DPF.slot_cap_dec, DPF.slot_cap_dec, cw _ hy _ (hO.cw0 hy) (by omega) (by omega) (hO.al0 hy),
      cw _ hy _ (hO.cw hy (k := 8#u64) (by simp) (by simp)) (by omega) (by omega)
        (hO.al hy (k := 8#u64) (by simp) (by simp))]
/-- **A buffer word of a non-device `Frame` cap is a `Ub` word** (`FrUb`). -/
theorem FrCw.mem_ub {s : S} (hf : FrUb st Ub OS s) {b : U64} (hb : FrCw st OS s b) (ha : Aligned b) : b ∈ Ub := by
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hb
  exact hf y hy ptr size rights x1 x2 x3 x4 hc bits hbits b ha h1 h2

/-- **A `DFB` step with caller-buffer extra words keeps `VcTy`** (module docstring). -/
theorem DFB.vt {s0 s3 s' : S} {c : U64} {Bw : U64 → Prop} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0) (h3 : BK s3)
    (B3 : SysL st H Cs OS ia ie s3) (hf : FrUb st Ub OS s3) (hv : VT s3)
    (hBw : ∀ b, Bw b → Aligned b ∧ FrBw H OS b ∧ FrCw st OS s3 b) (d : DFB st H Cs c ∅ Bw s3 s') : VT s' :=
  hv.keep (VKeep.ofDFB h3 I.del.os I.del.vc I.del.sca hv B3.ly.kslo
    (fun b hb => ⟨(hBw b hb).2.1.1, fun hvw => I.del.vc.ubv b (FrCw.mem_ub hf (hBw b hb).2.2 (hBw b hb).1) hvw,
      (hBw b hb).2.1.2.2⟩) d.w)

/-- **The caller set running** as a `DFB` step from the base `s3`. -/
theorem RRQ.runV {Bw : U64 → Prop} {s3 s5 : S} {c : U64} (hc : c ∈ H.tcbs) (h : RRQ st H Cs Ac c Bw s3 s5) :
    sched.set_thread_state st s5 c sched.TS_RUNNING ⦃ s6 => DFB st H Cs c ∅ Bw s3 s6 ⦄ :=
  WP.spec_mono (sched.set_thread_state.dfA s5 c _ h.1.2 hc) fun _ ⟨f6, l6⟩ =>
    h.1.1.trans (DFB.ofDF (DF.ofKL f6 l6 (tc_le _ _)))

/-- **The tail** (the message info, then the caller set running) as a `DFB` step from the base `s3`. -/
theorem RRQ.tailV {Bw : U64 → Prop} {s3 s' : S} {a1 : A} {c : U64} (hc : c ∈ H.tcbs) (h : RRQ st H Cs Ac c Bw s3 s')
    (x y : U64) :
    (do
      let i ← lift (wa x y)
      let mi ← msginfo.MessageInfo.new 0#u64 0#u64 0#u64 i
      let s5 ← msg.set_msg_info st s' c mi
      let s6 ← sched.set_thread_state st s5 c sched.TS_RUNNING
      ok (s6, a1)) ⦃ r => DFB st H Cs c ∅ Bw s3 r.1 ⦄ := by
  simp only [lift, bind_ok]
  refine WP.spec_bind (P0.msginfo.MessageInfo.new.p0 _ _ _ _) fun mi _ => ?_
  refine WP.spec_bind (Pₘ := RRQ st H Cs Ac c Bw s3) ?_ fun s5 h5 => ?_
  · unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 _) fun w _ =>
      RRQ.reg h hc (by simp [layout.reg.MSG_INFO, layout.reg.X1])
  exact WP.spec_bind (RRQ.runV hc h5) fun s6 h6 => (WP.spec_ok _).2 h6

set_option maxHeartbeats 4000000 in
/-- **`read_registers` after the caller's restart keeps the VCPU typing** (module docstring). -/

theorem tcb.read_registers.vcty {s0 s2 : S} {a : A} {src n : U64} {sus call : Bool}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s0)
    (R2 : DelR st H Cs OS Vc Ub Ac Ty ia ie s0 s2)
    (R : RsR st H Cs OS ia ie H.replies H.ntfns Ac extra slot s0 s2) (hks : HeapKsOff H (L.ksb s0))
    (hc2 : L.curW s2 = L.curW s0) (hst : L.mem s2 (stA (L.curW s0)) = sched.TS_RESTART)
    (hsrc : src ∈ H.tcbs) (hne : src ≠ L.curW s0)
    (hnm : ∀ k, H src = some k → ∃ x ∈ OS, NamesA (capA st s2 x) src k)
    (hL : msg.lookup_ipc_buffer st s2 true (L.curW s0) ⦃ b => b ≠ 0#u64 → BufIn H OS b ∧ BufK H b ∧ BufCw st OS s2 b ⦄) :
    tcb.read_registers st ar s2 a src sus n call ⦃ r => VT r.1 ⦄ := by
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
      ArmVsK st H OS Vc s2 r.1 ∧ VT r.1) ?_ ?_
  · split
    · refine WP.spec_mono (WP.spec_and (sched.suspend.dmr a src R.blk hsrc R.sys.ly.h0 R.sys.vr R.sym (R.na src hsrc)
        (fun hnz => (R2.jv.2.run src hsrc).resolve_left hnz) hW hct)
        (sched.suspend.vcty I.del.os I.del.vc I.del.sca a src R.blk R2.jv.2 hsrc (R.na src hsrc))) ?_
      rintro ⟨s3, a3⟩ ⟨hh, hv3⟩
      simp only [WP.uncurry'_pair] at hh hv3 ⊢
      obtain ⟨b3, d3, o3, c3⟩ := hh
      have hS3 := SysL.dfMDR I.del.heap I.del.os I.del.vc (fun b hb => (R2.jv.2.w hb).2.1) R.blk I.del.sca hnm hnm
        R2.sys d3
      have k : OSKeep st OS s2 s3 := SusW.osk I R.blk d3.w
      have ko : ∀ K : U64, (K.val = 3328 ∨ K.val = 3512 ∨ K.val = 64 ∨ K.val = 72) →
          L.mem s3 (wa (L.curW s0) K) = L.mem s2 (wa (L.curW s0) K) := fun K hK =>
        o3 _ hct hne' K (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨hS3.1, hS3.2, R.pl.keepO k d3.w.1, b3, c3.trans hc2, ?_, ?_, d3.w.1.trans kb2, k,
        ArmQIAt.ofSusW I R2 hks R.pl.core0 R.blk d3.w hS3 b3, (ArmVsK.ofSusW I R2 hks R.pl.core0 R.blk d3.w).2.1, hv3⟩
      · rw [stA_eq, ko 3328#u64 (by simp), ← stA_eq]; exact hst
      · exact lookup_buf_agree (ko 3512#u64 (by simp))
          (by rw [sbA_field (hT _ hct)]; exact ko 64#u64 (by simp))
          (by rw [sbA8_field (hT _ hct)]; exact ko 72#u64 (by simp))
    · exact (WP.spec_ok _).2 ⟨R.sys, R.sym, R.pl, R.blk, hc2, hst, rfl, kb2, OSKeep.rfl' s2,
        ArmQIAt.ofSusW I R2 hks R.pl.core0 R.blk (WritesIn.refl _ _) ⟨R.sys, R.sym⟩ R.blk, ArmVsK.refl s2, R2.jv.2⟩
  rintro ⟨s3, a1⟩ ⟨B3, Y3, P3, b3, ec3, st3, lk3, kb3, k23, A23, K23, v3⟩
  try simp only [uncurry_apply_pair]
  have hvr3 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s3) Pt := by rw [kb3]; exact I.del.vr
  have hks3 : HeapKsOff H (L.ksb s3) := by rw [kb3]; exact hks
  have hrun3 : Runnable (L.mem s3 (stA (L.curW s0))) := by rw [st3]; exact Or.inr (Or.inl rfl)
  have hfu3 : FrUb st Ub OS s3 := R2.fu.keepO k23
  have I0 : ∀ {Bw : U64 → Prop}, RRQ st H Cs Ac (L.curW s0) Bw s3 s3 := fun {_} =>
    ⟨⟨DFB.ofDF (DF.refl _), b3⟩, st3, ec3⟩
  split
  swap
  · exact WP.spec_bind (RRQ.runV (Bw := RRBw 0#u64) hct I0) fun s4 h4 => (WP.spec_ok _).2
      (DFB.vt I b3 B3 hfu3 v3 (fun b hb => absurd rfl hb.1) h4)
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
        ok (s6, a1)) ⦃ r => VT r.1 ⦄ := fun {_} h x y =>
    WP.spec_mono (RRQ.tailV (a1 := a1) hct h x y) fun _ d =>
      DFB.vt I b3 B3 hfu3 v3 (fun b hb => ⟨hb.2.1, hFr b hb⟩) d
  refine WP.spec_bind (hRg s3 _ 0#u64 I0 (by simp [layout.reg.BADGE, layout.reg.X0])) fun s4 h4 => ?_
  refine WP.spec_bind (tcb.read_registers_loop0.gen h4 hRg) ?_
  rintro ⟨s5, i⟩ h5
  try simp only [uncurry_apply_pair]
  repeat' (first
    | exact T ‹_› _ _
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

set_option maxHeartbeats 4000000 in
/-- **`decode_read_registers` after the target's stall**: `BlkOK`, `VcTy` and the state block's base at the end. -/
theorem tcb.decode_read_registers.vcty {s s1 : S} {a1 : A} {t len buf : U64} {call : Bool} {slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Thread t) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Thread t))
    (h1 : Stalled st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s s1)
    (d1 : DF st H Cs (L.curW s) ∅ s s1) (ds1 : DS st H.tcbs OS Vc s s1) (vk1 : VsKeep st (L.ksb s) Pt s s1) :
    tcb.decode_read_registers st ar s1 a1 t { length := len, buf, call, slot, extra } ⦃ r =>
      (BK r.2.1) ∧ (VT r.2.1) ∧ L.ksb r.2.1 = L.ksb s ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have ht : t ∈ H.tcbs := D.cap.2.1 t rfl
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hT := D.bxi.1.choose_spec.choose_spec.tcbs
  have E1 : (BK s1) ∧ (VT s1) ∧ L.ksb s1 = L.ksb s := ⟨h1.bxi.blk, I.vty.keepZ ds1.2, ds1.2.ksb⟩
  have est : L.mem s1 (stA (L.curW s1)) = L.mem s (stA (L.curW s)) := by
    rw [h1.cur, stA_eq]; exact h1.fld _ hct _ (by simp) (by simp)
  have hr := runnable_ok D.run
  unfold tcb.decode_read_registers
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · simp only [error.truncated, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun flags _ => ?_
  refine WP.spec_bind (P0.tcb.arg.p0 st s1 _ _ hS) fun n _ => ?_
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · step as ⟨i, _⟩
    simp only [error.range, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  step as ⟨i, _⟩
  refine spec_ite (fun _ => ?_) fun _ => ?_
  · simp only [error.range, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
  refine WP.spec_bind (sched.cur_thread.spec s1) fun ct ect => ?_
  simp only [obj.Tcb.Insts.CoreCmpPartialEqTcb.eq, bind_ok]
  split
  · simp only [error.illegal, error.sys, bind_ok]; exact (WP.spec_ok _).2 E1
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
  refine WP.spec_bind (WP.spec_and (tcb.read_registers.armQX (ar := ar) I R2 RS2 hks ec2 est2 ht hne' (RS2.namedT hcap ht) hL)
    (tcb.read_registers.vcty (ar := ar) I R2 RS2 hks ec2 est2 ht hne' (RS2.namedT hcap ht) hL)) ?_
  rintro ⟨s3, a3⟩ ⟨h3, v3⟩
  exact (WP.spec_ok _).2 ⟨h3.2.2.2, v3, h3.1.2.1.trans R2.jv.ksb⟩


end Fl4ProofsA64.P1.W7.R.ST
