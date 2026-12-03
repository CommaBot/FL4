/-
P1 (aarch64, gen 155): **VCPU ReadState / WriteState (`vcpu::decode_state_transfer`) to `ArmQIAt ∧ TabKeepOrZero`**
(Architect ruling of 13:26Z, item 1): MdbVcArmQ's VCPU-word `DFB` frame widened to the frame object (ReadState) and
the bound thread's registers (WriteState, `DfW` words through MdbRegL's `set_reg.dfX`).

* **`VFW H Vc OS`**: a VCPU word (`VcW Vc`) or a MdbFpuL `FrBw H OS` word (a word of an `other z` frame object of the
  heap in `Ω \ Sg`, off the `OS` slots); `DFB.bw` (a `DFB` step over a smaller extra-word set), `dfbf_runW` (a
  `DFB c ∅ VFW` word is a MdbRunF `RunW` word); **`ArmQIAt.ofDFBf`** (the close: MdbLiveX `SysL.dfB`, MdbRunQ
  `ofRunW0`, as MdbVcArmQ's `ofDFBv`).
* **`frU_of`**: the frame of a non-device frame cap in an `OS` slot at the decode's checked offset is 128 `FrBw` words
  (`FrameOK`, `FrOff`, MdbFpuL's `frame_words` / `frame_word`; MdbRunQ's `runBuf_of` without the `Ub` half).
* **`VQ.readFr`**: VcpuCheckInv's `read_state_to_frame.fw` into those words from a MdbVcArmQ `VQ` state.
* **`VJ`** (`VQ` and the VCPU's `TCB` word `0` or a thread) and **`VJ.wsfH`** (MdbRunW's `WsfH`: VCPU word writes at
  a nonzero offset, register writes of a thread by `set_reg.dfX` / QueueDecTcb's `blk_rf`); the walk is MdbRunW's
  `write_state_from_frame.gen`. The `TCB` word across the stall and the restart: QueueDecVcpuStA's `vcpu.st_restart`.
* **`vcpu.decode_state_transfer.vq`** (QueueDecVcpuStA's `decode_state_transfer.dec` walk with the frame from
  `frU_of` in place of [P] `VcpuStA.frame` and the `TCB` word from `DelIn.vty` in place of [P] `VcpuStA.tcb`) and
  **`syscall.decode_invocation.vcSt_armQIAt`** (ReadState ∨ WriteState).
* (gen 164, main #139 re-extraction after #130) WriteState: `read_vgic_frame`'s `none` (error) / `some` (stall,
  restart, write) arms replace `validate_vgic_lrs`; `write_state_from_frame` takes the VGIC words.

(A64-S1A gen 40, Architect ruling for gen 40, R3) `ArmQIAt.ofDFBf` and `vcSt_armQIAt` also post `ArmVsK` (last
conjunct; MdbRunQ's `ofRunW0`).

Named premises: none. Case facts: none new (`DelIn`, `HeapKsOff`; `vc ∈ Vc` by `DelIn.vcc` at the invoked slot; the
extra slot in `OS` by `SysPlace.ext`).
-/
import Fl4ProofsA64.P1.MdbVcArmQ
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

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {sd : S}
variable {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

variable (st) in
/-- **A VCPU word or a frame-object word** (module docstring; A64-S1A gen 30: the frame word also an `FrCw` word at
the decode's state `sd`). -/
def VFW (H : Heap) (Vc OS : Set U64) (sd : S) (b : U64) : Prop :=
  VcW Vc b ∨ (FrBw H OS b ∧ FrCw st OS sd b)

/-- A `DFB` step over a smaller extra-word set. -/
theorem DFB.bw {c : U64} {Ko : Set Nat} {Bw Bw' : U64 → Prop} {s s' : S} (d : DFB st H Cs c Ko Bw s s')
    (f : ∀ b, Bw b → Bw' b) : DFB st H Cs c Ko Bw' s s' :=
  ⟨d.w.mono fun b h => h.imp id (f b), d.lv⟩

/-- **A `DFB c ∅ VFW` word is a `RunW` word.** -/
theorem dfbf_runW {s0 : S} {b : U64}
    (h : DfW st H.tcbs Cs H.frame H.scBits ∅ s0 b ∨ VFW st H Vc OS sd b) : RunW st H Cs Vc OS sd s0 b := by
  rcases h with h | hv | hf
  · exact dfbv_runW (Or.inl h)
  · exact dfbv_runW (Or.inr hv)
  · exact Or.inr hf

/-- **The close of a `VFW` `DFB` step** (module docstring). -/
theorem ArmQIAt.ofDFBf {s s' : S} {cap : capability.Cap} {slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {Ac' : Set U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (d : DFB st H Cs (L.curW s) ∅ (VFW st H Vc OS s) s s')
    (hb : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' := by
  have hS := SysL.dfB P D.bxi D.run (fun _ h => absurd h (Set.notMem_empty _))
    (fun b hb => hb.elim (fun hv => (I.vty.w hv).2) fun hf => hf.1.1)
    (fun x hx b h1 h2 hb => hb.elim (fun hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) fun hf => hf.1.2.2 x hx ⟨h1, h2⟩)
    B Y d
  have A' := ArmQIAt.ofRunW0 I B hks P.core0 D.bxi.blk (d.w.mono fun b hb => dfbf_runW hb) hS hb
  exact ⟨A'.1, A'.2.1.toDel, A'.2.2⟩

/-- **The frame of an `OS` slot's non-device frame cap at a checked offset is 128 `FrBw` words** (module docstring). -/
theorem frU_of {s : S} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (B : SysL st H Cs OS ia ie s) {x : U64}
    (hx : x ∈ OS) {ptr rights x3 x4 bits sz off : U64} {size : capability.FrameSize} {x1 x2 : Bool}
    (hcap : capA st s x = .Frame ptr size rights false x1 x2 x3 x4)
    (hbits : capability.FrameSize.bits size = ok bits) (hsz : (1#u64 <<< (bits &&& 63#u64) : Result U64) = ok sz)
    (h63 : (off &&& 63#u64) = 0#u64) (hlt : off.val < sz.val) (hge : 1024 ≤ sz.val - off.val) :
    FrU {b | FrBw H OS b ∧ FrCw st OS s b} (wa ptr off) := by
  have hH := I.del.heap
  have hp : H ptr = some (.other bits.val) := B.sys.fr _ hx ptr size rights x1 x2 x3 x4 hcap bits hbits
  have hFo := (B.fo _ hx ptr size rights x1 x2 x3 x4 hcap bits hbits).1
  have hb64 : 12 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  intro i hi
  obtain ⟨hal', hin⟩ := frame_off_words hH hp hbits hsz h63 hlt hge hi
  show FrBw H OS _ ∧ FrCw st OS s _
  refine And.intro (And.intro (frame_word hH hp hal' hin) (And.intro ⟨ptr, bits.val, hp, hb64, hin⟩ fun z hz g => ?_))
    ⟨x, hx, ptr, size, rights, x1, x2, x3, x4, bits, hcap, hbits, hin⟩
  rcases hFo z hz with g' | g' <;> omega

/-- **`read_state_to_frame` into `FrBw` words from a `VQ` state** (module docstring). -/
theorem VQ.readFr (hA : P0.ArchTotal ar) {c : U64} {s x : S} (p : VQ st H Cs Vc Ac c s x) {vc f mask : U64}
    (a : A) (hfr : FrU {b | FrBw H OS b ∧ FrCw st OS s b} f) :
    vcpu.read_state_to_frame st ar x a vc f mask ⦃ x' => DFB st H Cs c ∅ (VFW st H Vc OS s) s x' ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' x' ⦄ :=
  WP.spec_mono (vcpu.read_state_to_frame.fw hA x a vc f mask hfr fun b hb => hb.1.1.1.1) fun x' w =>
    ⟨(DFB.bw p.2 fun _ h => Or.inl h).trans
      (DFB.bw (DFB.ofBw (LvC.of_blk p.1) w fun b hb => hb.1.1) fun _ h => Or.inr h),
      Ac, (blk_of_capw p.1 w fun b hb => Or.inr hb.1.1).1⟩

/-! ## WriteState -/

/-- **The WriteState carry**: `VQ` and the VCPU's `TCB` word `0` or a thread. -/
def VJ (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs Vc Ac : Set U64) (c vc : U64) (s x : S) : Prop :=
  VQ st H Cs Vc Ac c s x ∧ (L.mem x (wa vc vcpu.TCB) = 0#u64 ∨ L.mem x (wa vc vcpu.TCB) ∈ H.tcbs)

/-- **`VJ` is a `WsfH` invariant** (module docstring). -/
theorem VJ.wsfH {c vc : U64} {s : S} (hw : VcWords H.omega H.frame vc) (hvc : vc ∈ Vc)
    (hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame) : WsfH st H.tcbs vc (VJ st H Cs Vc Ac c vc s) where
  wr x o v h h0 ho h8 := by
    refine ⟨VQ.wr hw hvc hWv h.1 ho h8, ?_⟩
    have hx := hw o ho h8
    have hz := hw 0#u64 (by simp) (by simp)
    have hne : (wa vc o).val ≠ (wa vc 0#u64).val := by
      intro e
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits] at e <;> omega
    rw [vcpu.tcb_off, L.mem_wr_ne hx.1 hz.1 hne, ← vcpu.tcb_off]
    exact h.2
  tcb x h hne := h.2.resolve_left hne
  reg t ht x r v h hr := by
    obtain ⟨⟨Q, R, hq⟩, -⟩ := h.1.1
    have hta := hq.tcbs t ht
    have hz := hw 0#u64 (by simp) (by simp)
    refine WP.spec_mono (WP.spec_and (obj.Tcb.set_reg.wrS x t r v hta hr)
      (obj.Tcb.set_reg.dfX (c := c) (Ko := ∅) (v := v) (LvC.of_blk h.1.1) ht hr)) fun s' hs' => ?_
    obtain ⟨⟨K, hK, e⟩, d, w⟩ := hs'
    obtain ⟨b', -⟩ := blk_rf h.1.1 w
    refine ⟨⟨b', h.1.2.trans (DFB.ofDF d)⟩, ?_⟩
    subst e
    have hKa : Aligned (wa t K) := field_aligned hta (by omega) (by omega)
    rw [vcpu.tcb_off, L.mem_wr_ne hKa hz.1
      (fun e => omega_ne_field hq hz.2.1 ht (K := K) (by omega) (UScalar.eq_of_val_eq e).symm), ← vcpu.tcb_off]
    exact h.2

set_option hygiene false in
/-- An error leaf with the state unchanged. -/
local macro "errT" : tactic => `(tactic| first
  | exact (WP.spec_ok _).2 E0
  | (simp only [bind_ok, bind_tc_ok, lift, error.illegal, error.truncated, error.range, error.invalid_arg,
      error.invalid_cap]
     first | exact E0 | exact (WP.spec_ok _).2 E0))

set_option hygiene false in
/-- A total step whose value is not needed. -/
local macro "tbT" : tactic => `(tactic| (refine WP.spec_bind (Pₘ := fun _ => True) (by p0_split) fun _ _ => ?_))

set_option hygiene false in
/-- The stall of the VCPU and the caller's restart (`p2`, with the `TCB` word `j2`). -/
local macro "srT" : tactic => `(tactic| (
  refine WP.spec_bind (vcpu.stall_vcpu.stD hA (Stalled.refl0 D) (DF.refl s)) ?_
  rintro ⟨s1, a1⟩ ⟨h1, d1⟩
  try simp only [uncurry_apply_pair]
  have run1 : Runnable (L.mem s1 (stA (L.curW s))) := by
    rw [stA_eq, h1.fld _ hct _ (by simp) (by simp), ← stA_eq]; exact D.run
  refine WP.spec_bind (WP.spec_and (WP.spec_and (sched.set_thread_state.dfR s1 (L.curW s) h1.bxi.blk hct run1)
    (sched.set_thread_state.restart_blk (Es := ∅) s1 (L.curW s) h1.bxi.blk hct (runnable_ok run1).1
      (runnable_ok run1).2)) (vcpu.st_restart D h1 hw hT0)) fun s2 hs2 => ?_
  obtain ⟨⟨⟨h2, fw2, l2⟩, -⟩, j2⟩ := hs2
  have p2 : VQ st H Cs Vc Ac (L.curW s) s s2 := ⟨h2, DFB.ofDF (d1.trans (DF.ofKL fw2 l2 (tc_le _ _)))⟩))

set_option hygiene false in
/-- ReadState's tail. -/
local macro "stRT" : tactic => `(tactic| (
  srT
  refine spec_ite (fun _ => ?_) (fun hn => absurd htf hn)
  exact WP.spec_bind (VQ.readFr hA p2 a1 hfr) fun s4 h4 => (WP.spec_ok _).2 h4))

set_option hygiene false in
/-- WriteState's tail. -/
local macro "stWT" : tactic => `(tactic| (
  srT
  refine spec_ite (fun hy => absurd hy htf) (fun _ => ?_)
  exact WP.spec_bind (vcpu.write_state_from_frame.gen hA (VJ.wsfH (c := L.curW s) (s := s) hw hvc hWv) s2 a1 _ _
    ⟨p2, j2.2⟩) fun s4 h4 => (WP.spec_ok _).2 ⟨DFB.bw h4.1.2 fun _ h => Or.inl h, Ac, h4.1.1⟩))

set_option maxHeartbeats 4000000 in
/-- **ReadState / WriteState are `VFW` `DFB` steps keeping `BlkOK`** (module docstring). -/
theorem vcpu.decode_state_transfer.vq (hA : P0.ArchTotal ar) {s : S} {vc slot : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hvc : vc ∈ Vc) (a : A) (len buf : U64) (rd : Bool) :
    vcpu.decode_state_transfer st ar s a vc len buf extra rd ⦃ r =>
      DFB st H Cs (L.curW s) ∅ (VFW st H Vc OS s) s r.2.1 ∧
        ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hct : L.curW s ∈ H.tcbs := D.bxi.1.choose_spec.choose_spec.curT
  have hw : VcWords H.omega H.frame vc := (I.vty.obj vc hvc).1
  have hT0 := (I.vty.obj vc hvc).2.1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (I.vty.w hb).2
  have E0 : DFB st H Cs (L.curW s) ∅ (VFW st H Vc OS s) s s ∧
      ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s :=
    ⟨DFB.ofDF (DF.refl _), Ac, D.bxi.blk⟩
  unfold vcpu.decode_state_transfer
  refine spec_ite (fun _ => by errT) (fun _ => ?_)
  have hl0 : (0#usize).val < extra.val.length := by rw [extra.property]; simp
  refine WP.spec_bind (Aeneas.Std.Array.index_usize_spec extra 0#usize hl0) fun sl hsl => ?_
  simp only [obj.Slot.is_null, bind_ok]
  refine spec_ite (fun _ => by errT) (fun h0 => ?_)
  have hmem : sl ∈ extra.val := hsl ▸ List.getElem_mem hl0
  have hne : sl ≠ 0#u64 := by simpa using h0
  have hsl : sl ∈ OS := P.ext sl hmem hne
  step with sched.cur_thread.spec as ⟨ct, ect⟩
  have e : ct = L.curW s := ect
  subst e
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun off _ => ?_
  refine WP.spec_bind (P0.msg.syscall_arg.p0 st s _ buf _ hS) fun mask _ => ?_
  tbT
  simp only [lift, bind_ok]
  refine spec_ite (fun _ => by errT) (fun _ => ?_)
  refine WP.spec_bind (Pₘ := fun c => c = capA st s sl) (by rw [capA_eq]; exact (WP.spec_ok _).2 rfl)
    fun c hc => ?_
  cases c
  all_goals try errT
  rename_i ptr fsz rights dev x1 x2 x3 x4
  try dsimp only
  refine spec_ite (fun _ => by errT) (fun hdev => ?_)
  have hd : dev = false := by simpa using hdev
  subst hd
  refine spec_ite (fun _ => by errT) (fun _ => ?_)
  refine spec_ite (fun htf => ?_) (fun htf => ?_)
  · refine spec_ite (fun _ => by errT) (fun hrw => ?_)
    refine WP.spec_bind (spec_eqv (P0.capability.FrameSize.bits.p0 fsz)) fun bits ⟨eb, _⟩ => ?_
    refine WP.spec_bind (spec_eqv (P := fun _ => True) (by p0_split)) fun size1 ⟨es, _⟩ => ?_
    refine spec_ite (fun _ => by errT) (fun ha => ?_)
    refine spec_ite (fun _ => by errT) (fun hlt => ?_)
    step as ⟨i6, hi6⟩
    refine spec_ite (fun _ => by errT) (fun hsz => ?_)
    have hfr : FrU {b | FrBw H OS b ∧ FrCw st OS s b} (wa ptr off) :=
      frU_of I B hsl hc.symm eb es (by apply UScalar.eq_of_val_eq; simpa using ha) (by scalar_tac)
        (vcpu.size_ok (by scalar_tac) hsz)
    refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
    refine WP.spec_bind (hA.vcpu_gic_version a) fun i7 _ => ?_
    refine spec_ite (fun _ => by stRT) (fun hn => absurd htf hn)
  · refine WP.spec_bind (P0.capability.FrameSize.bits.p0 fsz) fun bits _ => ?_
    tbT
    refine spec_ite (fun _ => by errT) (fun _ => ?_)
    refine spec_ite (fun _ => by errT) (fun _ => ?_)
    tbT
    refine spec_ite (fun _ => by errT) (fun _ => ?_)
    refine WP.spec_bind (P0.vcpu.num_lrs.p0 ar a hA) fun lrs hl => ?_
    refine WP.spec_bind (hA.vcpu_gic_version a) fun i7 _ => ?_
    refine spec_ite (fun hy => absurd hy htf) (fun _ => ?_)
    tbT
    tbT
    refine spec_ite (fun _ => ?_) (fun _ => by stWT)
    refine WP.spec_bind (P0.vcpu.read_vgic_frame.p0 st s _ lrs _ hS) fun o _ => ?_
    rcases o with _ | v
    · try dsimp only
      errT
    · try dsimp only
      stWT

local macro "lbl_neT" : tactic => `(tactic| exact lbl_ne_of_val (by
  simp [fl4_abi.label.ARMVCPUSetTCB, fl4_abi.label.ARMVCPUInjectIRQ, fl4_abi.label.ARMVCPUReadReg,
    fl4_abi.label.ARMVCPUWriteReg, fl4_abi.label.ARMVCPUAckVPPI, fl4_abi.label.ARMVCPUReadState,
    fl4_abi.label.ARMVCPUWriteState, fl4_abi.label.ARMVCPURun]))

/-- **`vcSt_armQIAt` exporting the slot fact** (A64-S1A gen 41). -/
theorem syscall.decode_invocation.vcSt_armSAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUReadState ∨ lbl = fl4_abi.label.ARMVCPUWriteState)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s' ⦄ := by
  have hvc : vc ∈ Vc := I.vcc slot P.src vc (by rw [capA_eq] at hcap; exact okinj hcap)
  have cl : ∀ (r : (core.result.Result Unit error.Exc) × S × A),
      (DFB st H Cs (L.curW s) ∅ (VFW st H Vc OS s) s r.2.1 ∧
        ∃ Ac', BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' r.2.1) →
      ArmQIAt st H Cs OS Vc ia ie s r.2.1 ∧ TabKeepOrZero st s r.2.1 ∧ ArmVsK st H OS Vc s r.2.1 ∧
        OSKeep st OS s r.2.1 := fun r d => by
    obtain ⟨Ac', hb'⟩ := d.2
    have arm := ArmQIAt.ofDFBf I D P B Y hks d.1 hb'
    exact ⟨arm.1, arm.2.1, arm.2.2, DFB.osk P.os D.bxi.blk (fun x hx b h1 h2 hb => hb.elim
      (fun hv => I.del.vc.os b hv ⟨x, hx, h1, h2⟩) fun hf => hf.1.2.2 x hx ⟨h1, h2⟩) d.1⟩
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  unfold vcpu.decode
  rcases hl with rfl | rfl
  · iterate 5
      refine spec_ite (fun hc => absurd hc ?_) fun _ => ?_
      · lbl_neT
    refine spec_ite (fun _ => ?_) fun hc => absurd rfl hc
    exact WP.spec_mono (vcpu.decode_state_transfer.vq hA I D P B hvc a len buf true) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact cl _ d
  · iterate 6
      refine spec_ite (fun hc => absurd hc ?_) fun _ => ?_
      · lbl_neT
    refine spec_ite (fun _ => ?_) fun hc => absurd rfl hc
    exact WP.spec_mono (vcpu.decode_state_transfer.vq hA I D P B hvc a len buf false) fun r d => by
      obtain ⟨_, s', a'⟩ := r
      exact cl _ d

/-- **The `Vcpu` arm of `decode_invocation` at ReadState / WriteState to `ArmQIAt ∧ TabKeepOrZero`** (module
docstring). -/
theorem syscall.decode_invocation.vcSt_armQIAt (hA : P0.ArchTotal ar) {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {vc : U64} (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s)
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Vcpu vc) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok (.Vcpu vc))
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.ARMVCPUReadState ∨ lbl = fl4_abi.label.ARMVCPUWriteState)
    (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.Vcpu vc) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.vcSt_armSAt hA I D P B Y hks hcap a hl len blk call don fp buf)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
