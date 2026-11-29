/-
# P2 (AArch64 vcpu run, line P2-A64V gen 6): the exit's entry facts for `set_vm_root`, `complete_run` without [W]

Gen 3's `vxa_crun` leaves `set_vm_root ct` (the last step of `complete_run`'s tail `crunTail`) as a hypothesis
`hvr` at every state P2-A64's `vcpu.complete_run.guard` hands its tail (`WritesIn … (CrW U vc ct)`). Such a state
fixes no value of `ct`'s `RUN_VCPU` (a `CrW` word), and `set_vm_root` reads the guest words of a nonzero
`RUN_VCPU` (P1's `VmOff.gt` / `gs`), so `hvr` as stated there is not dischargeable. This module:

* **`VxPreR`** (extends `VxPre`, which is unchanged; Architect 21:12Z): `tab` [J] (`TabRd` over `VxRS`, the shape
  of P2-A64's `VmPre.tab`), `asid` [J] (P1's `AsidOff`), `asidSep` [J] (no ASID table word is a VCPU word), and
  the facts gen 3 / gen 5 took as hypotheses of the accepted half: `hub` [P] (`VrPre.ctub`'s argument:
  fl4-kernel `entry.rs` routes a thread with a bound VCPU to the gate), `vfit` [J] (`vfit_of`), `gbind` [J]
  (`gbind_of` plus the guest's membership in `T`, `VcObj`), `buf` [J] (P1's `VcTy.buf` over a frame of user words);
* derived, not premises: **`VxPreR.krΩ`** (the kernel root word is an `Ω` word: P1's `SCsOK.ksΩ`, offset 48) and
  **`VxPreR.tabU`** (no ASID table or pool word is a user word: `tab` puts them in `VxRS`, which excludes user
  words). So of the ruled `AsidSep` only the VCPU half is a premise; why it cannot be derived: the ASID table lies at
  `ks + 772352`, past the 223488-byte kernel-global block P1 types (`SgOK.ksΩ`, `VcTy.ks` only separate the VCPU
  words from that block), the VCPU words and the ASID words are both `Ω` words off `Sg` (`VcWords`, `AsidOff`), and
  neither P1's typed heap (`HeapOK`, the VCPUs' `.other 12` objects) nor the ownership layout (both are region
  `.none`) places the kernel-state block;
* **`vxa_hvr`**: `set_vm_root ct` agrees on the guarded store after the tail's `set_thread_state`, at a state
  reached by `CrW` writes from one that kept the ASID table words, given `RUN_VCPU(ct) = 0` there (A64T's
  `irq_vmRootR` + P2-A64's `vspace.set_vm_root.guard`);
* **`vcpu.complete_run.guardZ`**: P2-A64's `vcpu.complete_run.guard` (`P2/AccessVcpuRun.lean`, read-only) with the
  tail hypothesis also given `RUN_VCPU(ct) = 0` at the tail's state (`complete_run` writes it to 0 before the
  register writes, none of which is `RUN_VCPU`); the proof is that guard's, with that one fact added;
* `sched.set_thread_state.guardS` / **`crunTail.guardS`**: gen 3's `guardC` / `guardA` with the `STATE` write
  given as `SWr` (so a store that checks `STATE` writes by value, `PathObl.gd`, fits);
* **`vxa_crunR`**: `complete_run ct` runs the same on any store answering `VxRS K Locks s` reads as `st` and
  writing as `st` the `VxWS K Locks s` words that decide no owner (`hW`) and `ct`'s `STATE` with `RUNNING` (`hwS`),
  at a state `Y` reached from the exit's post-`update_timestamp` state `X1` by writes of other threads' register
  words (`E`; the plain exit: none; the HVC exit: the guest's `ELR_EL1`). No `hvr`.

Premises (module): `VxPreR`'s `tab` / `asid` / `asidSep` / `vfit` / `gbind` / `buf` [J], `hub` [P]; `VxPre`'s.
-/
import Fl4ProofsA64.P2.VexitAHvc
import Fl4ProofsA64.P2.FootTimerIrqVr
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region InW fld GateField TimerField GField)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV InVcpu)

/-! ## `VxPreR` -/

section pre
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **The exit path's entry facts for its accepted half** (module docstring). -/
structure VxPreR (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (Locks : S → U64 → Prop) (vc : U64) (s : S) : Prop
    extends VxPre st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s where
  /-- [J] (P2-A64's `VmPre.tab`, x86_64 `vm_acc`'s `hTab`) the ASID words `set_vm_root` may read (the 128-entry
  table at `ks + 772352`, the pool words `lo < 512` of each nonzero entry) are in the read set: no typed object
  covers them (region `.none`, owner the gate) and they are kernel words, not user memory. -/
  tab : TabRd (L := L) (VxRS (st := st) K Locks s) s
  /-- [J] (P1's `AsidOff`, x86_64 `P1/FastFinInv.lean`) the ASID words are `Ω` words off `Sg`. -/
  asid : AsidOff (L := L) Ω Sg s
  /-- [J] (the ruled `AsidSep`, VCPU half; module docstring) no ASID table word is a word of a VCPU. -/
  asidSep : ∀ hi : U64, hi.val < 128 → ∀ v b, InVcpu K v b → atAF (L.ksb s) hi ≠ b
  /-- [P] (as `VrPre.ctub`) the current thread has no bound VCPU: fl4-kernel-aarch64's `entry.rs` routes a thread
  with a bound VCPU (`VCPU ≠ 0`) to the gate, so the local exit runs for a VMM thread. -/
  hub : K.vcpuOf (L.curW s) = 0#u64
  /-- [J] (`vfit_of`, P1's `VcOK.fit`) the run VCPU does not wrap. -/
  vfit : vc ≠ 0#u64 → vc.val + 4096 ≤ 2 ^ 64
  /-- [J] (`gbind_of` with `VcBack`; P1's `VcObj` for `∈ T`) the run VCPU's guest is a thread of the layout whose
  `VCPU` names it back. -/
  gbind : L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb ∧ K.vcpuOf (L.mem s vc) = vc ∧ L.mem s vc ∈ T
  /-- [J] (P1's `VcTy.buf`) the current thread's run frame lies in aligned user words. -/
  buf : ∃ U : Set U64, (∀ b ∈ U, b ∈ K.user) ∧ (∀ b ∈ U, Aligned b) ∧ RunBuf st U s (L.curW s)

variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}

/-- **The kernel root word is an `Ω` word** (P1's `SCsOK.ksΩ`). -/
theorem VxPreR.krΩ (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) : krA (L := L) s ∈ Ω :=
  P.bxi.2.2.2.2.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])

/-- **No ASID table or pool word is a user word** (`tab`: they are `VxRS` words). -/
theorem VxPreR.tabU (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s) {hi : U64} (hhi : hi.val < 128) :
    atAF (L.ksb s) hi ∉ K.user ∧ (L.mem s (atAF (L.ksb s) hi) ≠ 0#u64 → ∀ lo : U64, lo.val < 512 →
      peAF (L.mem s (atAF (L.ksb s) hi)) lo ∉ K.user) :=
  ⟨(P.tab hi hhi).1.2.1, fun h0 lo hlo => ((P.tab hi hhi).2 lo hlo h0).2.1⟩

end pre

/-! ## `set_vm_root ct` in `complete_run`'s tail -/

section hvr
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}

set_option maxHeartbeats 2000000 in
/-- **`set_vm_root ct` after the tail's `set_thread_state`** (module docstring). -/
theorem vxa_hvr (hK : RegionOKV K) (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} [GRd gS st (VxRS (st := st) K Locks s)]
    {A : Type} (ar : machine.Arch A) {U : Set U64} (hUu : ∀ b ∈ U, b ∈ K.user) (h0 : vc ≠ 0#u64)
    {Y X s11 : S} (kY : L.ksb Y = L.ksb s) (cY : L.cpu Y = L.cpu s)
    (eAt : ∀ hi : U64, hi.val < 128 → L.mem Y (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi))
    (hX : WritesIn st Y X (CrW U vc (L.curW s))) (hrX : L.mem X (runVcpuA (L.curW s)) = 0#u64)
    (e11 : sched.set_thread_state st X (L.curW s) sched.TS_RUNNING = ok s11) (a' : A) :
    vspace.set_vm_root gS ar s11 a' (L.curW s) = vspace.set_vm_root st ar s11 a' (L.curW s) := by
  have B := P.toVBase
  have h0' := P.bxi.1.choose_spec.choose_spec
  have hTp : TcbPlaced T := h0'.tcbs
  have hcC : L.cpu s ∈ Cs := h0'.cur
  have hN : NodePlaced st T s (L.cpu s) := B.np
  have hcT : L.curW s ∈ T := h0'.curT
  have ht' := hTp _ hcT
  have htK := P.hT _ hcT
  have hf := P.vfit h0
  have kX : L.ksb X = L.ksb s := hX.1.trans kY
  have cX : L.cpu X = L.cpu s := hX.2.1.trans cY
  have hNX : NodePlaced st T X (L.cpu X) := by rw [cX]; exact hN.ksb kX
  obtain ⟨w11, -, -⟩ := post_of_ok (sched.set_thread_state.vckW2 X (L.curW s) _ hTp hNX hcT) e11
  have k11 : L.ksb s11 = L.ksb s := w11.1.trans kX
  have hsa : (layout.node.SCHED_ACTION).val < 4288 := by simp [layout.node.SCHED_ACTION]
  have eSA : L.nodeAt X (L.cpu X) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [cX, nodeAt_of_ksb kX]
  have hvS : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
    rw [stA_eq, tcb_wadd_val ht' (by simp)]; simp
  have hvR : (runVcpuA (L.curW s)).val = (L.curW s).val + 3672 := by
    show (core.num.U64.wrapping_add (L.curW s) 3672#u64).val = _
    rw [tcb_wadd_val ht' (by simp)]; simp
  -- a word outside the objects and off `CrW` is `Y`'s at `s11`
  have keep : ∀ b, OutsideObjs st T Cs s b → ¬ CrW U vc (L.curW s) b → L.mem s11 b = L.mem Y b := by
    intro b hO hc
    have hst : b ≠ stA (L.curW s) := by
      intro e; have := hO.2.1 _ hcT; rw [e, hvS] at this; omega
    have hs : b ≠ L.nodeAt X (L.cpu X) layout.node.SCHED_ACTION := by
      rw [eSA]; exact fun e => out_ne_nodeA hO hcC hN hsa e
    rw [w11.2.2 b hO.1 (by rintro (e | e); exacts [hst e, hs e])]
    exact hX.2.2 b hO.1 hc
  have ncr : ∀ b, OutsideObjs st T Cs s b → b ∉ K.user → (∀ v b', InVcpu K v b' → b ≠ b') →
      ¬ CrW U vc (L.curW s) b := by
    rintro b hO hu hv (hb | e | e | ⟨K', k1, k2, -, e⟩)
    · exact hu (hUu b hb)
    · have hv' : (core.num.U64.wrapping_add vc vcpu.RUN_CALLER).val = vc.val + 24 := by
        rw [vlj_wa_val (p := vc) (o := vcpu.RUN_CALLER) (by simp; omega)]; simp
      exact hv vc _ ⟨P.vcK h0, by unfold InW; omega⟩ e
    · have := hO.2.1 _ hcT; rw [e, hvR] at this; omega
    · have := hO.2.1 _ hcT; rw [e, tcb_wadd_val ht' (by omega)] at this; omega
  -- the ASID table words at `s11`
  have eAt' : ∀ hi : U64, hi.val < 128 →
      L.mem s11 (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
    intro hi hhi
    have hO := h0'.omega _ (P.asid hi hhi).1
    exact (keep _ hO (ncr _ hO (P.tabU hhi).1 (P.asidSep hi hhi))).trans (eAt hi hhi)
  -- `RUN_VCPU(ct)` at `s11`
  have hrv11 : L.mem s11 (runVcpuA (L.curW s)) = 0#u64 := by
    have ha : Aligned (runVcpuA (L.curW s)) := field_aligned ht' (by simp) (by simp)
    rw [w11.2.2 _ ha ?_]
    · exact hrX
    rintro (e | e)
    · have := congrArg UScalar.val e; rw [hvR, hvS] at this; omega
    · exact node_ne_field hNX (by simp [layout.node.SCHED_ACTION]) hcT ht' (K := 3672#u64) (by simp) e.symm
  -- the words read
  have cw : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) :=
    fun off a b c d e f => (B.ctWR hK P.hub a b c d e f).2
  have hsl : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_VTABLE = ok (vtA (L.curW s)) := slot_vt _
  have hvt : (vtA (L.curW s)).val = (L.curW s).val + 32 := by
    rw [vtA_eq, tcb_wadd_val ht' (by simp)]; simp
  have hv8 : core.num.U64.wrapping_add (vtA (L.curW s)) 8#u64 = core.num.U64.wrapping_add (L.curW s) 40#u64 := by
    rw [vtA_eq]; exact wadd_wadd ht' (by simp) (by simp) (by simp)
  have hh8 : core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64 = core.num.U64.wrapping_add (L.curW s) 200#u64 := by
    rw [hvA_eq]; exact wadd_wadd ht' (by simp) (by simp) (by simp)
  have h40 : (core.num.U64.wrapping_add (L.curW s) 40#u64).val = (L.curW s).val + 40 := by
    rw [tcb_wadd_val ht' (by simp)]; simp
  refine vspace.set_vm_root.guard (gS := gS) ar s11 a' (L.curW s) ?_
  refine Fl4ProofsA64.P2.irq_vmRootR hTp hcT hN hcC (fun b hb => h0'.omega b hb) P.krΩ P.asid k11 eAt' hrv11
    (B.rdGate hK (off := 3664#u64) htK (by simp) (by simp) (by simp) (by simp [GateField])) ⟨?_, ?_⟩ ⟨?_, ?_⟩
    ?_ (cw 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField]))
    (B.rdKs hK (o := layout.ks.KERNEL_ROOT) (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT]))
    P.tab
  · refine B.tslotR hK hsl (by simp [layout.tcb.SLOT_VTABLE]) ⟨le_refl _, by omega⟩ ?_
    rw [vtA_eq]; exact field_aligned ht' (by simp) (by simp)
  · rw [hv8]
    refine B.tslotR hK hsl (by simp [layout.tcb.SLOT_VTABLE]) ⟨by omega, by omega⟩
      (field_aligned ht' (by simp) (by simp))
  · rw [hvA_eq]
    exact cw 192#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
  · rw [hh8]
    exact cw 200#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])
  · rw [stA_eq]
    exact cw 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])

end hvr

/-! ## `complete_run` with `RUN_VCPU = 0` at the tail -/

section guardZ
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
variable [L : LawfulStore st] {U : Set U64} {A : Type} (ar : machine.Arch A)

set_option maxHeartbeats 2000000 in
/-- **`complete_run ct`, the tail at a state with `RUN_VCPU(ct) = 0`** (module docstring; P2-A64's
`vcpu.complete_run.guard` with that fact added to `hT`). -/
theorem vcpu.complete_run.guardZ (hA : P0.ArchTotal ar) (s : S) (a : A) (ct vc stop w1 w2 w3 : U64)
    (hta : TcbAddr ct) (hvc : L.mem s (runVcpuA ct) = vc) (h0 : vc ≠ 0#u64)
    (hrv : R (runVcpuA ct)) (hro : R (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET))
    (hrm : R (core.num.U64.wrapping_add vc vcpu.RUN_OUT_MASK))
    (hsl : R (sbWordA ct)) (hsl8 : R (core.num.U64.wrapping_add (sbWordA ct) 8#u64))
    (hbuf : RunBuf st U s ct) (hal : ∀ b ∈ U, Aligned b) (hUW : ∀ b ∈ U, W b)
    (hv : VcRegs R vc) (hpp : R (core.num.U64.wrapping_add vc vcpu.VPPI_MASKED))
    (htr : R (core.num.U64.wrapping_add vc vcpu.TCB)) (htA : Aligned (core.num.U64.wrapping_add vc vcpu.TCB))
    (htU : core.num.U64.wrapping_add vc vcpu.TCB ∉ U)
    (ht : (L.mem s (core.num.U64.wrapping_add vc vcpu.TCB) != 0#u64) = true → ∀ j : U64, j.val < 37 →
      R (regA (L.mem s (core.num.U64.wrapping_add vc vcpu.TCB)) j))
    (hcw : W (core.num.U64.wrapping_add vc vcpu.RUN_CALLER))
    (hcA : Aligned (core.num.U64.wrapping_add vc vcpu.RUN_CALLER)) (hrw : W (runVcpuA ct))
    (hRW : ∀ r : U64, r.val < 384 → W (regA ct r)) (hip : R (regA ct layout.reg.NEXT_IP))
    (hT : ∀ X a', WritesIn st s X (CrW U vc ct) → L.mem X (runVcpuA ct) = 0#u64 →
      crunTail ar gS X a' ct = crunTail ar st X a' ct) :
    vcpu.complete_run gS ar s a ct stop w1 w2 w3 = vcpu.complete_run st ar s a ct stop w1 w2 w3 := by
  have hrv' : R (core.num.U64.wrapping_add ct 3672#u64) := hrv
  have hvc' : L.mem s (core.num.U64.wrapping_add ct 3672#u64) = vc := hvc
  have hrw' : W (core.num.U64.wrapping_add ct 3672#u64) := hrw
  have aR : Aligned (core.num.U64.wrapping_add ct 3672#u64) := field_aligned hta (by simp) (by simp)
  have SR : ∀ {s0 x y : S} {r v : U64}, r.val < 384 → WritesIn st s0 x (Fl4ProofsA64.P1.RegW ct) →
      obj.Tcb.set_reg st ct x r v = ok y → WritesIn st s0 y (Fl4ProofsA64.P1.RegW ct) := fun hr w e =>
    post_of_ok (obj.Tcb.set_reg.regW _ hta hr w) e
  unfold vcpu.complete_run
  rw [eq_ok_of_spec layout.tcb.RUN_VCPU.spec]
  simp only [bind_ok, lift]
  rw [gst_read hrv', L.read_eq]
  simp only [bind_ok]
  rw [hvc', if_neg h0, if_neg h0, gst_read hro, L.read_eq, gst_read hrm, L.read_eq]
  simp only [bind_ok]
  refine bind_guard_congr rfl fun a1 _ => ?_
  -- the frame copy
  refine bind_guard_congr_spec (P := fun x => WritesIn st s x (· ∈ U)) ?_ fun s1 wc => ?_
  · by_cases hm : (L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OUT_MASK) != 0#u64) = true
    swap
    · rw [if_neg hm, if_neg hm]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hm, if_pos hm]
    have hs : obj.Tcb.slot ct layout.tcb.SLOT_BUFFER = ok (sbWordA ct) := by
      simp [obj.Tcb.slot, lift, sbWordA]
    rw [hs, bind_ok, bind_ok, obj.Slot.cap.guard _ s hsl hsl8]
    obtain ⟨c, hc, -⟩ := spec_ex_fd (P0.obj.Slot.cap.p0 st (sbWordA ct) s L.total)
    simp only [hc, bind_ok]
    cases c
    all_goals try exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rename_i ptr size rights dev c1 c2 c3 c4
    obtain ⟨bits, hbits, -⟩ := spec_ex_fd (P0.capability.FrameSize.bits.p0 size)
    have h63 : (bits &&& 63#u64).val < 64 := by
      rw [UScalar.val_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp)
    obtain ⟨sz, hsz, -⟩ := spec_ex_fd (P0.one_shift_positive _ h63)
    simp only [hbits, hsz, bind_ok]
    by_cases hd : dev = true
    · rw [if_pos hd, if_pos hd]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_neg hd, if_neg hd]
    by_cases hrt : rights = capability.VM_READ_WRITE
    swap
    · rw [if_neg hrt, if_neg hrt]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hrt, if_pos hrt]
    by_cases ho : (L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) &&& 63#u64) = 0#u64
    swap
    · rw [if_neg ho, if_neg ho]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos ho, if_pos ho]
    by_cases hlt : L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET) < sz
    swap
    · rw [if_neg hlt, if_neg hlt]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hlt, if_pos hlt]
    have hlt' : (L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET)).val < sz.val := hlt
    obtain ⟨i7, hi7, hv7⟩ := spec_ex_fd (U64.sub_spec (x := sz)
      (y := L.mem s (core.num.U64.wrapping_add vc vcpu.RUN_OFFSET)) (by scalar_tac))
    simp only [hi7, bind_ok]
    by_cases hge : i7 >= fl4_abi.consts.vcpu_state_mask.SIZE
    swap
    · rw [if_neg hge, if_neg hge]; exact ⟨rfl, (WP.spec_ok _).2 (WritesIn.refl _ _)⟩
    rw [if_pos hge, if_pos hge]
    have hge' : 1024 ≤ i7.val := by scalar_tac
    have hF := hbuf ptr size rights dev c1 c2 c3 c4 bits sz hc (by simpa using hd) hrt hbits hsz
      (by rw [hvc]; exact ho) (by rw [hvc]; exact hlt') (by rw [hvc]; unfold runOffA; omega)
    rw [hvc] at hF
    exact ⟨vcpu.read_state_to_frame.guard ar s a1 vc _ _ hv hF hal hUW hpp htr htA htU ht,
      vcpu.read_state_to_frame.fw hA s a1 _ _ _ hF hal⟩
  -- `RUN_CALLER`, `RUN_VCPU`
  rw [gst_write hcw, L.write_eq]
  simp only [bind_ok]
  rw [gst_write hrw', L.write_eq]
  simp only [bind_ok]
  have wP : WritesIn st s (L.wr (L.wr s1 (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) 0#u64)
      (core.num.U64.wrapping_add ct 3672#u64) 0#u64)
      (fun b => b ∈ U ∨ b = core.num.U64.wrapping_add vc vcpu.RUN_CALLER ∨ b = runVcpuA ct) :=
    ((wc.trans (writesIn_wr hcA)).trans (writesIn_wr aR)).mono fun b hb => by
      rcases hb with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have z3 : L.mem (L.wr (L.wr s1 (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) 0#u64)
      (core.num.U64.wrapping_add ct 3672#u64) 0#u64) (core.num.U64.wrapping_add ct 3672#u64) = 0#u64 :=
    L.mem_wr_same aR
  generalize L.wr (L.wr s1 (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) 0#u64)
    (core.num.U64.wrapping_add ct 3672#u64) 0#u64 = s3 at wP z3 ⊢
  have W0 : WritesIn st s3 s3 (Fl4ProofsA64.P1.RegW ct) := WritesIn.refl _ _
  -- the registers
  have hB : layout.reg.BADGE.val < 384 := by simp [layout.reg.BADGE, layout.reg.X0]
  rw [obj.Tcb.set_reg.guard ct s3 _ _ (hRW _ hB)]
  refine bind_guard_congr rfl fun s4 e4 => ?_
  have w4 := SR hB W0 e4
  refine bind_guard_congr rfl fun i6 h6 => ?_
  have r6 := post_of_ok (msg_register_lt _) h6
  rw [obj.Tcb.set_reg.guard ct s4 _ _ (hRW _ r6)]
  refine bind_guard_congr rfl fun s5 e5 => ?_
  have w5 := SR r6 w4 e5
  refine bind_guard_congr rfl fun i7 h7 => ?_
  have r7 := post_of_ok (msg_register_lt _) h7
  rw [obj.Tcb.set_reg.guard ct s5 _ _ (hRW _ r7)]
  refine bind_guard_congr rfl fun s6 e6 => ?_
  have w6 := SR r7 w5 e6
  refine bind_guard_congr rfl fun i8 h8 => ?_
  have r8 := post_of_ok (msg_register_lt _) h8
  rw [obj.Tcb.set_reg.guard ct s6 _ _ (hRW _ r8)]
  refine bind_guard_congr rfl fun s7 e7 => ?_
  have w7 := SR r8 w6 e7
  refine bind_guard_congr rfl fun i9 h9 => ?_
  have r9 := post_of_ok (msg_register_lt _) h9
  rw [obj.Tcb.set_reg.guard ct s7 _ _ (hRW _ r9)]
  refine bind_guard_congr rfl fun s8 e8 => ?_
  have w8 := SR r9 w7 e8
  refine bind_guard_congr rfl fun mi _ => ?_
  have hM : layout.reg.MSG_INFO.val < 384 := by simp [layout.reg.MSG_INFO, layout.reg.X1]
  rw [msg.set_msg_info.guard s8 ct mi (hRW _ hM)]
  refine bind_guard_congr rfl fun s9 e9 => ?_
  have sp9 : msg.set_msg_info st s8 ct mi ⦃ x => WritesIn st s3 x (Fl4ProofsA64.P1.RegW ct) ⦄ := by
    unfold msg.set_msg_info
    exact WP.spec_bind (P0.msginfo.MessageInfo.to_word.p0 mi) fun i _ => obj.Tcb.set_reg.regW s8 hta hM w8
  have w9 : WritesIn st s3 s9 (Fl4ProofsA64.P1.RegW ct) := post_of_ok sp9 e9
  rw [obj.Tcb.reg.guard ct s9 _ hip]
  refine bind_guard_congr rfl fun ip _ => ?_
  have hF : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
  rw [obj.Tcb.set_reg.guard ct s9 _ _ (hRW _ hF)]
  refine bind_guard_congr rfl fun s10 e10 => ?_
  have w10 := SR hF w9 e10
  have nR : ¬ Fl4ProofsA64.P1.RegW ct (core.num.U64.wrapping_add ct 3672#u64) := by
    rintro ⟨K', k1, k2, -, e⟩
    have e' := congrArg UScalar.val e
    rw [tcb_wadd_val hta (by simp), tcb_wadd_val hta (by omega)] at e'
    have : (3672#u64 : U64).val = 3672 := by simp
    omega
  refine hT s10 a1 ((wP.trans w10).mono fun b hb => by
    rcases hb with h | h
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
    (by show L.mem s10 (core.num.U64.wrapping_add ct 3672#u64) = 0#u64; rw [w10.2.2 _ aR nR]; exact z3)

/-- `set_thread_state` with a possibly null SC, its `STATE` write given as `SWr`. -/
theorem sched.set_thread_state.guardS (s : S) (t : obj.Tcb) (v : U64) (hn : NodeSt (L := L) R W s)
    (hw : SWr gS st t v) (h1 : R (stA t)) (h2 : R (scA t))
    (h3 : L.mem (L.wr s (stA t) v) (scA t) ≠ 0#u64 → R (maxA (L.mem (L.wr s (stA t) v) (scA t))))
    (h4 : R (inqA t)) :
    sched.set_thread_state gS s t v = sched.set_thread_state st s t v := by
  unfold sched.set_thread_state
  rw [obj.Tcb.set_state.guardV t s v hw, eq_of_spec_fd (obj.Tcb.set_state.spec s t v)]
  simp only [bind_ok]
  exact sched.schedule_tcb.guardC (L.wr s (stA t) v) t hn.wr h1 h2 h3 h4

/-- **`complete_run`'s tail**, its `STATE` write given as `SWr` (gen 3's `crunTail.guardA`). -/
theorem crunTail.guardS (X : S) (a : A) (ct : U64) (hn : NodeSt (L := L) R W X)
    (hw : SWr gS st ct sched.TS_RUNNING) (h1 : R (stA ct)) (h2 : R (scA ct))
    (h3 : L.mem (L.wr X (stA ct) sched.TS_RUNNING) (scA ct) ≠ 0#u64 →
      R (maxA (L.mem (L.wr X (stA ct) sched.TS_RUNNING) (scA ct))))
    (h4 : R (inqA ct))
    (hk : ∀ s11, sched.set_thread_state st X ct sched.TS_RUNNING = ok s11 →
      R (L.nodeAt s11 (L.cpu s11) layout.node.CUR_THREAD) ∧
        vspace.set_vm_root gS ar s11 a ct = vspace.set_vm_root st ar s11 a ct) :
    crunTail ar gS X a ct = crunTail ar st X a ct := by
  unfold crunTail
  rw [sched.set_thread_state.guardS X ct _ hn hw h1 h2 h3 h4]
  refine bind_guard_congr rfl fun s11 e => ?_
  obtain ⟨hc, hv⟩ := hk s11 e
  rw [sched.cur_thread.guard (gS := gS) s11 hc]
  refine bind_guard_congr rfl fun t _ => bind_guard_congr rfl fun b _ => ?_
  by_cases hb : b = true
  · rw [if_pos hb, if_pos hb]; exact hv
  · rw [if_neg hb, if_neg hb]

end guardZ

/-! ## `complete_run` at the exit, without `hvr` -/

section crun
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}
variable {A : Type} (ar : machine.Arch A)

/-- The words another thread's register writes may touch (the HVC exit's guest `ELR_EL1`): register words of
a thread of `T` other than the current one. -/
def ORegW (T : Set U64) (ct b : U64) : Prop :=
  ∃ t o : U64, t ∈ T ∧ t ≠ ct ∧ 256 ≤ o.val ∧ o.val < 552 ∧ b = core.num.U64.wrapping_add t o

set_option maxHeartbeats 4000000 in
/-- **`complete_run ct` at the exit runs the same on the checked store** (module docstring). -/
theorem vxa_crunR (hA : P0.ArchTotal ar) (hK : RegionOKV K)
    (P : VxPreR st K T Cs Ω H Sg Rp Scs Nt Z Ac Locks vc s)
    {gS : machine.Store S} {W : U64 → Prop} [GRd gS st (VxRS (st := st) K Locks s)] [GWr gS st W]
    (hW : ∀ b, VxWS (st := st) K Locks s b → ¬ OwnMap.DecW K.toKLayout b → W b)
    (hwS : SWr gS st (L.curW s) sched.TS_RUNNING)
    (h0 : vc ≠ 0#u64) {a a1 : A} {X1 : S} (eu : sched.update_timestamp st ar s a = ok (X1, a1))
    {E : U64 → Prop} (hE : ∀ b, E b → ORegW T (L.curW s) b)
    {Y : S} (wY : WritesIn st X1 Y E) (stop w1 w2 w3 : U64)
    {U : Set U64} (hbuf : RunBuf st U Y (L.curW s)) (hUu : ∀ b ∈ U, b ∈ K.user) (hal : ∀ b ∈ U, Aligned b) :
    vcpu.complete_run gS ar Y a1 (L.curW s) stop w1 w2 w3 = vcpu.complete_run st ar Y a1 (L.curW s) stop w1 w2 w3 := by
  have B := P.toVBase
  have hub := P.hub
  have hf := P.vfit h0
  have h0' := P.bxi.1.choose_spec.choose_spec
  have hTp : TcbPlaced T := h0'.tcbs
  have htT := B.cT
  have ht := P.hT _ htT
  have hta := P.lay.base.tcbA _ ht
  have hvK := P.vcK h0
  have hvA := P.lay.vA vc hvK
  -- `s → X1`: the timestamp
  obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu' := eu
  rw [update_timestamp_ok ar B.np hn] at eu'
  have eS := (Prod.mk.inj (ok_inj_ff eu')).1
  have hk : XKeep (st := st) (K := K) s X1 := by rw [← eS]; exact B.utKeepX hK n
  -- `X1 → Y`: other threads' register words
  have nEr : ∀ b, (∀ t, K.heap t = some .tcb → region K.toKLayout b ≠ .tcb t) → ¬ E b := by
    intro b hr he
    obtain ⟨t, o, htT', -, ho1, ho2, rfl⟩ := hE b he
    have htK' := P.hT t htT'
    exact hr t htK' (P.lay.base.tcbw t htK' o (by omega) (by omega))
  have nEc : ∀ off : U64, off.val < 4096 → ¬ E (core.num.U64.wrapping_add (L.curW s) off) := by
    intro off ho he
    obtain ⟨t, o, htT', hne, ho1, ho2, e⟩ := hE _ he
    exact tcb_word_ne hta (hTp t htT') ho (by omega) (fun e' => absurd e'.symm hne) e
  have kY : L.ksb Y = L.ksb s := wY.1.trans hk.ksb
  have cY : L.cpu Y = L.cpu s := wY.2.1.trans hk.cpu
  -- owners of the written words
  have ndT : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val ≠ 3520 → off.val ≠ 3328 → off.val ≠ 3336 →
      off.val ≠ 3528 → off.val ≠ 3568 → ¬ OwnMap.DecW K.toKLayout (core.num.U64.wrapping_add (L.curW s) off) := by
    intro off h1 h2 n1 n2 n3 n4 n5
    have hv : (core.num.U64.wrapping_add (L.curW s) off).val - (L.curW s).val = off.val := by
      rw [tcb_wadd_val hta h2]; omega
    exact OwnMap.nondec_of_region hK.base
      (Or.inl ⟨L.curW s, P.lay.base.tcbw _ ht off h1 h2, by omega, by omega, by omega, by omega, by omega⟩)
  have ndNone : ∀ b, region K.toKLayout b = .none → ¬ OwnMap.DecW K.toKLayout b :=
    fun b h => OwnMap.nondec_of_region hK.base (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have ndNode : ∀ b c, region K.toKLayout b = .node c → ¬ OwnMap.DecW K.toKLayout b :=
    fun b c h => OwnMap.nondec_of_region hK.base (Or.inr (Or.inl ⟨c, h⟩))
  -- the current thread's home words
  have cw : ∀ off : U64, 192 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
      ¬ TimerField off.val → ¬ GField off.val →
      VxWS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) ∧
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add (L.curW s) off) :=
    fun off a b c d e f => B.ctWR hK hub a b c d e f
  -- the VCPU's binding word and its value at `Y`
  have evt : core.num.U64.wrapping_add vc vcpu.TCB = vc := vtcb_self vc
  have hvr0 : region K.toKLayout vc = .none := hK.none _ _ (OwnMapV.vtcb_in hvK)
  have egst : L.mem Y vc = L.mem s vc :=
    (wY.2.2 vc hvA (nEr vc fun t _ e => by rw [hvr0] at e; cases e)).trans
      (hk.far vc hvA (by rw [hvr0]; simp) (by rw [hvr0]; simp))
  have hrv : L.mem Y (runVcpuA (L.curW s)) = vc := by
    rw [P.vcg]
    exact (wY.2.2 _ (field_aligned hta (K := 3672#u64) (by simp) (by simp)) (nEc 3672#u64 (by simp))).trans
      (hk.ctw 3672#u64 (by simp) (by simp) (by simp))
  have vcw : ∀ o : U64, 0 < o.val → o.val < 4096 → o.val % 8 = 0 →
      VxWS (st := st) K Locks s (core.num.U64.wrapping_add vc o) ∧
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add vc o) :=
    fun o a b c => P.vcWR hK hf h0 a b c
  have hRC : (core.num.U64.wrapping_add vc vcpu.RUN_CALLER).val = vc.val + 24 := by
    rw [vlj_wa_val (p := vc) (o := vcpu.RUN_CALLER) (by simp; omega)]; simp
  have inRC : InVcpu K vc (core.num.U64.wrapping_add vc vcpu.RUN_CALLER) := ⟨hvK, by unfold InW; omega⟩
  -- the ASID table words at `Y`
  have eAtY : ∀ hi : U64, hi.val < 128 → L.mem Y (atAF (L.ksb s) hi) = L.mem s (atAF (L.ksb s) hi) := by
    intro hi hhi
    have hO := h0'.omega _ (P.asid hi hhi).1
    refine (wY.2.2 _ hO.1 fun he => ?_).trans ?_
    · obtain ⟨t, o, htT', -, ho1, ho2, e⟩ := hE _ he
      have := hO.2.1 t htT'
      rw [e, tcb_wadd_val (hTp t htT') (by omega)] at this
      omega
    · rw [← eS]
      exact utW_mem B.np n hO.1 (fun e => out_ne_nodeA hO h0'.cur B.np (by simp [layout.node.CUR_TIME]) e)
        (fun e => out_ne_nodeA hO h0'.cur B.np (by simp [layout.node.CONSUMED]) e)
  refine vcpu.complete_run.guardZ ar hA Y a1 (L.curW s) vc stop w1 w2 w3 hta hrv h0
    (cw 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).2
    (vcw _ (by simp) (by simp) (by simp)).2 (vcw _ (by simp) (by simp) (by simp)).2 ?_ ?_ hbuf hal
    (fun b hb => hW b ⟨hal b hb, Or.inl (hUu b hb)⟩ (ndNone b (P.lay.base.user b (hUu b hb)).1)) ?_
    (vcw _ (by simp) (by simp) (by simp)).2 ?_ ?_ ?_ ?_
    (hW _ (vcw vcpu.RUN_CALLER (by simp) (by simp) (by simp)).1 (OwnMapV.vcpu_nondec hK inRC)) ?_
    (hW _ (cw 3672#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
      (by simp [GField])).1 (ndT 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)))
    ?_ ?_ ?_
  · -- the buffer slot's first word
    have hs : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) := by
      simp [obj.Tcb.slot, lift, sbWordA]
    have k : (64#u64).val = 64 := by simp
    have hv : (sbWordA (L.curW s)).val = (L.curW s).val + 64 := by
      rw [sbWordA_eq, vxa_val _ _ hta (by simp), k]
    refine B.tslotR hK hs (by simp) ⟨le_refl _, by omega⟩ ?_
    rw [sbWordA_eq]; exact field_aligned hta (by simp) (by simp)
  · have hs : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_BUFFER = ok (sbWordA (L.curW s)) := by
      simp [obj.Tcb.slot, lift, sbWordA]
    have k : (64#u64).val = 64 := by simp
    have k8 : (72#u64).val = 72 := by simp
    have hv : (sbWordA (L.curW s)).val = (L.curW s).val + 64 := by
      rw [sbWordA_eq, vxa_val _ _ hta (by simp), k]
    have hv8 : (core.num.U64.wrapping_add (sbWordA (L.curW s)) 8#u64).val = (L.curW s).val + 72 := by
      rw [sbWordA8_eq, vxa_val _ _ hta (by simp), k8]
    refine B.tslotR hK hs (by simp) ⟨by omega, by omega⟩ ?_
    rw [sbWordA8_eq]; exact field_aligned hta (by simp) (by simp)
  · -- the VCPU's register words
    intro idx hidx
    have hm : (core.num.U64.wrapping_mul idx 8#u64).val = idx.val * 8 := by
      simp [core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]; omega
    obtain ⟨o, ho⟩ := vlj_u64 (64 + idx.val * 8) (by omega)
    have e1 : (core.num.U64.wrapping_add vc vcpu.REGS).val = vc.val + 64 := by
      rw [vlj_wa_val (p := vc) (o := vcpu.REGS) (by simp; omega)]; simp
    have e2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add vc vcpu.REGS)
        (core.num.U64.wrapping_mul idx 8#u64)).val = vc.val + 64 + idx.val * 8 := by
      rw [vlj_wa_val (p := core.num.U64.wrapping_add vc vcpu.REGS) (o := core.num.U64.wrapping_mul idx 8#u64)
        (by rw [e1, hm]; omega), e1, hm]
    have e3 : (core.num.U64.wrapping_add vc o).val = vc.val + o.val := vlj_wa_val (by omega)
    have e : core.num.U64.wrapping_add (core.num.U64.wrapping_add vc vcpu.REGS)
        (core.num.U64.wrapping_mul idx 8#u64) = core.num.U64.wrapping_add vc o := by
      apply UScalar.eq_of_val_eq
      rw [e2, e3]; omega
    rw [e]
    exact (vcw o (by omega) (by omega) (by omega)).2
  · -- the binding word
    rw [evt]; exact ⟨hvA, P.lay.vuser vc vc (OwnMapV.vtcb_in hvK), OwnMapV.rpermV_vtcb hK hvK⟩
  · rw [evt]; exact hvA
  · rw [evt]; exact fun hu => P.lay.vuser vc vc (OwnMapV.vtcb_in hvK) (hUu _ hu)
  · -- the guest's registers
    rw [evt, egst]
    intro hne j hj
    have hg0 : L.mem s vc ≠ 0#u64 := by simpa using hne
    obtain ⟨hgt, hgv, -⟩ := P.gbind hg0
    exact P.gregR hK h0 hgt hgv hj
  · exact (vcw vcpu.RUN_CALLER (by simp) (by simp) (by simp)).1.1
  · -- `ct`'s registers
    intro r hr
    obtain ⟨o, ho, e⟩ := regA_eq hta (r := r) hr
    rw [e]
    exact hW _ (cw o (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).1 (ndT o (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨o, ho, e⟩ := regA_eq hta (r := layout.reg.NEXT_IP) (by simp)
    rw [e]
    simp at ho
    exact (cw o (by omega) (by omega) (by omega) (by unfold GateField; omega) (by unfold TimerField; omega)
      (by unfold GField; omega)).2
  · -- the tail
    intro X a' hX hrX
    have kX : L.ksb X = L.ksb s := hX.1.trans kY
    have cX : L.cpu X = L.cpu s := hX.2.1.trans cY
    have nX : ∀ o, L.nodeAt X (L.cpu X) o = L.nodeAt s (L.cpu s) o := fun o => by
      rw [cX, nodeAt_of_ksb kX]
    have hsa : (layout.node.SCHED_ACTION).val < 4288 ∧ (layout.node.SCHED_ACTION).val % 8 = 0 := by
      simp [layout.node.SCHED_ACTION]
    have hcu : (layout.node.CUR_THREAD).val < 4288 ∧ (layout.node.CUR_THREAD).val % 8 = 0 := by
      simp [layout.node.CUR_THREAD]
    have hn : NodeSt (L := L) (VxRS (st := st) K Locks s) W X := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [nX]
      · exact B.rdNode hK _ hcu.1 hcu.2
      · exact B.rdNode hK _ hsa.1 hsa.2
      · exact hW _ (B.nodeWR hK _ hsa.1 hsa.2).1 (ndNode _ _ (B.nodeReg _ hsa.1))
    have sta := cw layout.tcb.STATE (by simp) (by simp) (by simp) (by simp [GateField])
      (by simp [TimerField]) (by simp [GField])
    -- the SC field at `X` is the entry's
    have hsc : L.mem X (scA (L.curW s)) = L.mem s (scA (L.curW s)) := by
      rw [scA_eq, hX.2.2 (core.num.U64.wrapping_add (L.curW s) 3464#u64) (field_aligned hta (by simp) (by simp))
        (vxa_notCrW hK P.toVxPre hUu hf h0 (off := 3464#u64) (by simp) (by simp) (by simp))]
      exact (wY.2.2 _ (field_aligned hta (by simp) (by simp)) (nEc 3464#u64 (by simp))).trans
        (hk.ctw 3464#u64 (by simp) (by simp) (by simp))
    refine crunTail.guardS ar X a' (L.curW s) hn hwS sta.2
      (B.rdGate hK (off := 3464#u64) ht (by simp) (by simp) (by simp) (by simp [GateField])) ?_
      (cw 3592#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField])
        (by simp [GField])).2 ?_
    · have ew : L.mem (L.wr X (stA (L.curW s)) sched.TS_RUNNING) (scA (L.curW s)) =
          L.mem X (scA (L.curW s)) := by
        rw [scA_eq, stA_eq]
        have k1 : (3328#u64).val = 3328 := by simp
        have k2 : (3464#u64).val = 3464 := by simp
        refine L.mem_wr_ne (field_aligned hta (by simp) (by simp)) (field_aligned hta (by simp) (by simp)) ?_
        rw [vxa_val _ _ hta (by simp), vxa_val _ _ hta (by simp), k1, k2]; omega
      rw [ew, hsc]
      intro hne
      obtain ⟨h1, h2⟩ := B.boundSc hK htT P.curAff hne
      exact B.rdMax hK h1 h2
    · intro s11 e11
      have hNX : NodePlaced st T X (L.cpu X) := by rw [cX]; exact B.np.ksb kX
      obtain ⟨w11, -, -⟩ := post_of_ok (sched.set_thread_state.vckW2 X (L.curW s) _ hTp hNX htT) e11
      refine ⟨?_, vxa_hvr hK P ar hUu h0 kY cY eAtY hX hrX e11 a'⟩
      rw [w11.2.1, nodeAt_of_ksb w11.1, nX]
      exact B.rdNode hK _ hcu.1 hcu.2

end crun

end Fl4ProofsA64.P2.PathObl
