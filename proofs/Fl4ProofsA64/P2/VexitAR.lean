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

Gen 8 (branch-only change of this line's own definition, all users updated): `buf` and `gbind` are asked for a
nonzero `vc` only (`buf_of`, `P2/VcpuLayJ.lean`, derives `buf` from P1's `VcTy.buf`; `gbind` at `vc = 0` read word 0,
which `huf`'s user write may change).

Premises (module): `VxPreR`'s `tab` / `asid` / `asidSep` / `vfit` / `gbind` / `buf` [J], `hub` [P]; `VxPre`'s.

Gen 7: `vcpu.complete_run.guardZ`, `sched.set_thread_state.guardS`, `crunTail.guardS` and `ORegW` now live in
`P2/VexitAAcc.lean` (statements unchanged); `vxa_crunR` is `vxa_crunG` (there) with `hvr` from `vxa_hvr`.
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
  `VCPU` names it back. Gen 8: asked for a nonzero `vc` only (the HVC exit's only use; at `vc = 0` the word read
  is address 0, which a user write may change). -/
  gbind : vc ≠ 0#u64 → L.mem s vc ≠ 0#u64 → K.heap (L.mem s vc) = some .tcb ∧ K.vcpuOf (L.mem s vc) = vc ∧ L.mem s vc ∈ T
  /-- [J] (P1's `VcTy.buf`, `buf_of`) the current thread's run frame lies in aligned user words. Gen 8: for a
  nonzero `vc` (`RUN_VCPU`), the form `VcTy.buf` gives. -/
  buf : vc ≠ 0#u64 → ∃ U : Set U64, (∀ b ∈ U, b ∈ K.user) ∧ (∀ b ∈ U, Aligned b) ∧ RunBuf st U s (L.curW s)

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
  have cw : ∀ off : U64, 224 ≤ off.val → off.val < 4096 → off.val % 8 = 0 → ¬ GateField off.val →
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
  -- (224 ruling) slot 6 (`SLOT_HIGH_VSPACE`, TCB offsets 192–223) is a capability slot, read as `VTABLE`'s
  have hhs : obj.Tcb.slot (L.curW s) layout.tcb.SLOT_HIGH_VSPACE = ok (hvA (L.curW s)) := slot_hv _
  have hhv : (hvA (L.curW s)).val = (L.curW s).val + 192 := by
    rw [hvA_eq, tcb_wadd_val ht' (by simp)]; simp
  have h200 : (core.num.U64.wrapping_add (L.curW s) 200#u64).val = (L.curW s).val + 200 := by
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
  · refine B.tslotR hK hhs (by simp [layout.tcb.SLOT_HIGH_VSPACE]) ⟨le_refl _, by omega⟩ ?_
    rw [hvA_eq]; exact field_aligned ht' (by simp) (by simp)
  · rw [hh8]
    refine B.tslotR hK hhs (by simp [layout.tcb.SLOT_HIGH_VSPACE]) ⟨by omega, by omega⟩
      (field_aligned ht' (by simp) (by simp))
  · rw [stA_eq]
    exact cw 3328#u64 (by simp) (by simp) (by simp) (by simp [GateField]) (by simp [TimerField]) (by simp [GField])

end hvr

/-! ## `complete_run` at the exit, without `hvr` -/

section crun
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {vc : U64} {s : S}
variable {A : Type} (ar : machine.Arch A)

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
  have h0' := P.bxi.1.choose_spec.choose_spec
  have hTp : TcbPlaced T := h0'.tcbs
  -- `s → X1`: the timestamp
  obtain ⟨⟨n, a2'⟩, hn, -⟩ := spec_ex_fd (hA.now a)
  have eu' := eu
  rw [update_timestamp_ok ar B.np hn] at eu'
  have eS := (Prod.mk.inj (ok_inj_ff eu')).1
  have hk : XKeep (st := st) (K := K) s X1 := by rw [← eS]; exact B.utKeepX hK n
  have kY : L.ksb Y = L.ksb s := wY.1.trans hk.ksb
  have cY : L.cpu Y = L.cpu s := wY.2.1.trans hk.cpu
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
  exact vxa_crunG ar hA hK P.toVxPre hW hwS P.hub (P.vfit h0) (fun hg => ⟨(P.gbind h0 hg).1, (P.gbind h0 hg).2.1⟩) h0
    hk hE wY a1 stop w1 w2 w3 hbuf hUu hal
    (fun X a' hX hrX s11 e11 => vxa_hvr hK P ar hUu h0 kY cY eAtY hX hrX e11 a')

end crun

end Fl4ProofsA64.P2.PathObl
