import Fl4ProofsA64.P1.S1aActUserB
import Fl4ProofsA64.P1.S1aActUserR
import Fl4ProofsA64.P1.MdbVcArmQ
import Fl4ProofsA64.P1.MdbSspTail

/-!
P1 (aarch64, Wave 32 slot 2, from slot 5's draft): **writes to the register area of VCPU objects keep the entry state** (leaf).

`vcpu::record_exit_regs` (`fl4-arch-aarch64/src/vcpu.rs`) writes `FAR_EL2`, `HPFAR_EL2`, `ESR_EL2` into the VCPU object (`v + REGS + 8·idx`, `REGS = 0x40`), and the nVHE exit
path (`nvhe_post_exit`: `hyp_nvhe.S` stores through `x10 = vcpu_pa + 0x40`; `save`, `save_vgic`) writes the guest's system registers, the VGIC words (`VGIC_HCR`, `VMCR`,
`EISR`, `ELRSR`, `AP0R/AP1R`, `LR`) and the cached `HCR_EL2`, all through `reg_addr(vcpu, idx) = vcpu + 0x40 + 8·idx`. None of them is extracted or goes through the `Arch` trait.
**Call order [read]**: in `fl4_kernel_aarch64::entry::fl4_entry`, `nvhe_post_exit` / `sync_exit_hcr` / `resolve_s2_perm_ipa` and every `record_exit_regs` come *before* the
kernel entry (`run_entry` / `try_local`); they are the VM-exit analogue of `user_entry`'s register save, so they are part of the user step, as `UserRegs`.

* **`VcRegW Vc b`**: `b` is a word `v + o` of a VCPU object `v ∈ Vc` at an 8-aligned offset `64 ≤ o < 4096` (from `REGS`; not `TCB` 0, `OWNER_CPU` 8, `VPPI_MASKED` 16,
  `RUN_CALLER` 24, `RUN_OFFSET` 32). **[W]** the world model of a VM exit: `UserVcpu st Vc s s'`, finitely many writes of any values to such words (every word of the register
  area, not only the ones the Rust code names: an over-approximation of the exit code).
* **`VKeepR`**: `VKeep` with only the words `VcTy` reads kept (the VCPU object's offsets `< 64`, the TCBs' `bound VCPU` and `RUN_VCPU` words, the buffer slot's cap);
  **`VcTy.keepR`**, **`DelIn.ofCarryR`**, **`ArmNPostR`**, **`S1aChainD.ofArmNR`** (the twins of `VcTy.keepO`, `DelIn.ofCarry`, `ArmNPost`, `S1aChainD.ofArmN` with `VKeepR`).
* **`ArmNCore`**: the `RunW` middle of `ArmNPost.ofUserB` (`RQ` → `DMU.ofTc` → `SysL.dfMDU` → `ArmQIAt.ofRunBK` → `XC` / `XV`), as a lemma (S1aActUserB is not changed; the
  body is that of `ofUserB` from `have f` to `Q'`, about 25 lines).
* **`CurKeep.ofVcRegW`**, **`ArmNPostR.ofVcRegW`**: from the chain, `CurRun`, `idle ≠ cur` and a write set confined to `VcRegW Vc`, the `CurKeep` frame and the `ArmNPostR` bundle.
  The VCPU words are in `Ω` (`VcTy.w`) and `SchedQueuesInv.omega` puts every `Ω` word outside the TCBs and nodes (`out_ne_field`, `out_ne_node`), off `Sg`
  (`blk_of_capw`: words of `Ω` off `Sg` do not disturb `BlkOK`); the words below offset 64 are off the register area by `VcOK.fit` / `VcOK.disj`.
* **`S1aEntryState.userVcpu`**: an entry state stays an entry state (same `extra`, `slot`), `curW` unchanged, along `UserVcpu`; the written words are in `VcRegW`.

**Not covered**: the satisfiability of the next entry's per-run premise at the written values; writes to the VCPU object's words below offset 64 (`TCB`, `OWNER_CPU`,
`VPPI_MASKED`, `RUN_CALLER`, `RUN_OFFSET`; the Rust core writes them, inside the extracted entries); writes by `Arch` operations inside an entry (`vcpu_flush_state` etc.);
the lazily switched FPU area. No `[S]`; no new premise besides the [W] world model. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3 Fl4ProofsA64.P1

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The register area of the VCPU objects of `Vc`** ([W], module docstring). -/
def VcRegW (Vc : Set U64) (b : U64) : Prop :=
  ∃ v ∈ Vc, ∃ o : U64, 64 ≤ o.val ∧ o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa v o

theorem VcRegW.vcW {b : U64} (h : VcRegW Vc b) : VcW Vc b := by
  obtain ⟨v, hv, o, -, h2, h3, rfl⟩ := h
  exact vcw_of hv h2 h3

theorem wa_val4k {v o : U64} (h : v.val + 4096 ≤ 2 ^ 64) (ho : o.val < 4096) : (wa v o).val = v.val + o.val := by
  simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega

/-- **A word below offset 64 of a VCPU object is not in the register area** (`VcOK.fit` / `.disj`). -/
theorem VcRegW.ne {T Scs : Set U64} {Z : U64 → Nat} {Ub' : Set U64} (hV : VcOK T Scs Z OS Vc Ub') {v o : U64} (hv : v ∈ Vc)
    (ho : o.val < 64) : ¬ VcRegW Vc (wa v o) := by
  rintro ⟨v', hv', o', h1, h2, -, e⟩
  have e' := congrArg UScalar.val e
  rw [wa_val4k (hV.fit v hv) (by omega), wa_val4k (hV.fit v' hv') h2] at e'
  by_cases h : v = v'
  · subst h; omega
  · rcases hV.disj v hv v' hv' h with d | d <;> omega

/-- **The `VcTy` words kept** (`VKeepO` with offsets `< 64` kept: `TCB`, `RUN_CALLER` and `RUN_OFFSET` are the ones `VcTy` reads). -/
structure VKeepR (st : machine.Store S) [L : LawfulStore st] (T Vc : Set U64) (s s' : S) : Prop where
  ksb : L.ksb s' = L.ksb s
  vc : ∀ v ∈ Vc, ∀ o : U64, o.val < 64 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o)
  bnd : ∀ t ∈ T, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64)
  run : ∀ t ∈ T, L.mem s' (runVcpuA t) = L.mem s (runVcpuA t)
  cap : ∀ t ∈ T, obj.Slot.cap st (sbWordA t) s' = obj.Slot.cap st (sbWordA t) s ∨
    obj.Slot.cap st (sbWordA t) s' = ok .Null

/-- **`VcTy` along a `VKeepR` step** (`VcTy.keepO`'s proof). -/
theorem VcTy.keepR {T Cs Ω Sg Scs : Set U64} {Z : U64 → Nat} {Ub' : Set U64} {s s' : S}
    (h : VcTy st T Cs Ω H Sg Scs Z Vc Ub' s) (k : VKeepR st T Vc s s') :
    VcTy st T Cs Ω H Sg Scs Z Vc Ub' s' := by
  refine { obj := fun v hv => ?_, bnd := fun t ht => ?_, run := fun t ht => ?_,
           usr := fun b hb => (h.usr b hb).ksb k.ksb, buf := fun t ht hne => ?_,
           ks := fun b hb o ho => by rw [k.ksb]; exact h.ks b hb o ho }
  · have o := h.obj v hv
    unfold VcObj at o ⊢
    rw [k.vc v hv vcpu.TCB (by simp [vcpu.TCB]) (by simp [vcpu.TCB]),
      k.vc v hv vcpu.RUN_CALLER (by simp [vcpu.RUN_CALLER]) (by simp [vcpu.RUN_CALLER])]
    exact o
  · rw [k.bnd t ht]; exact h.bnd t ht
  · rw [k.run t ht]; exact h.run t ht
  · have hne0 : L.mem s (runVcpuA t) ≠ 0#u64 := by rwa [k.run t ht] at hne
    have hvc : L.mem s (runVcpuA t) ∈ Vc := (h.run t ht).resolve_left hne0
    rcases k.cap t ht with hc | hc
    · exact RunBuf.of_eq (h.buf t ht hne0) hc (k.run t ht)
        (k.vc _ hvc vcpu.RUN_OFFSET (by simp [vcpu.RUN_OFFSET]) (by simp [vcpu.RUN_OFFSET]))
    · intro ptr size rights dev x1 x2 x3 x4 bits sz e1
      rw [hc] at e1
      cases okinj e1

/-- **`DelIn` after a step, from its carry, with `VKeepR`** (`DelIn.ofCarry`'s proof). -/
theorem DelIn.ofCarryR {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (xc : XC st OS Vc s0 s)
    (xv : XV st H OS Vc s0 s) (vk : VKeepR st H.tcbs Vc s0 s) (hirq : IrqN st (L.ksb s) s) :
    DelIn st ar H Cs OS Vc Uq Pt K Ty s := by
  have hk : L.ksb s = L.ksb s0 := vk.ksb
  have vs : VsKeep st (L.ksb s0) Pt s0 s := xv.1.2 Uq Pt I.del.vr I.fu
  refine
    { del := ?_
      fin := ?_
      tyk := ?_
      kl := I.kl
      kv := I.kv
      s2 := I.s2
      ts := I.ts
      vty := I.vty.keepR vk
      ty := I.tyk s0 s I.ty vs
      irq := hirq
      vcc := xc.2.1.1 I.vcc
      fu := xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk

variable (st) in
/-- **An arm's post with the VCPU frame (`VKeepR`) and `IrqN`** (`ArmNPost` with `VKeepR`). -/
def ArmNPostR (H : Heap) (Cs OS Vc : Set U64) (ia ie : Nat) (Ac : Set U64) (s q : S) : Prop :=
  (ArmQIAt st H Cs OS Vc ia ie s q ∧ TabKeepOrZero st s q ∧ ArmVsK st H OS Vc s q ∧ OSKeep st OS s q) ∧
    BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac q ∧ XC st OS Vc s q ∧ XV st H OS Vc s q ∧
    VKeepR st H.tcbs Vc s q ∧ IrqN st (L.ksb q) q

/-- **An `ArmNPostR` keeps the chain with `DelIn`** (`S1aChainD.ofArmN`'s proof). -/
theorem S1aChainD.ofArmNR {s q : S} (D : CD Ub s) (P : ArmNPostR st H Cs OS Vc ia ie Ac s q) :
    ∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty q :=
  let ⟨Ub', hs, c⟩ := D.ch.ofKeep P.1 P.2.1
  ⟨Ub', hs, ⟨c, DelIn.ofCarryR D.I P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2⟩⟩

/-- **The `RunW` core of a user-memory or VCPU-word write** (the middle of `ArmNPost.ofUserB`): the write set `RnN` of `d` carried to
`ArmQIAt`, `TabKeepOrZero`, `ArmVsK`, `OSKeep`, `XC` and `XV`, given `BlkOK` at the end. -/
theorem ArmNCore {s s' : S} (D : CD Ub s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) {W : Set U64}
    (hUF : ∀ b ∈ W, FrBw H OS b ∧ FrCw st OS s b) (d : RQ st H Cs Vc W (L.curW s) s s')
    (hb' : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s') :
    ((ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeepOrZero st s s' ∧ ArmVsK st H OS Vc s s' ∧ OSKeep st OS s s') ∧
      XC st OS Vc s s' ∧ XV st H OS Vc s s') := by
  have h := D.ch.blk
  obtain ⟨Q, Rq, q⟩ := h.1
  have hct : L.curW s ∈ H.tcbs := q.curT
  have f : WritesIn st s s' (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW hUF hct hb
  have fB : WritesIn st s s' (RunB st H Cs Vc OS s s) := f.mono fun _ hb => Or.inl hb
  have hrun := hC ni
  have dm : DMU st H Cs Vc OS s (L.curW s) 0#u64 s s' :=
    DMU.ofTc h D.ch.sys.ly.h0 D.ch.sym D.ch.sys.vr f d.lv d.ep hrun.2.2.2.1
  have d0 : DMU st H Cs Vc OS s 0#u64 0#u64 s s' := {
    w := dm.w
    lv := fun z hp _ hl => by
      by_cases hz : z = L.curW s
      · subst hz; exact Or.inl ⟨hct, Or.inl (Runnable.ne_inactive hrun.2.1)⟩
      · exact dm.lv z hz hp hl
    idle := dm.idle
    isc := dm.isc
    vr := dm.vr
    sym := dm.sym }
  have hp0 : ∀ k, H 0#u64 = some k → ∃ y ∈ OS, NamesA (capA st s y) 0#u64 k := fun k hk => by
    rw [D.ch.sys.ly.h0] at hk; cases hk
  obtain ⟨S', Y'⟩ := SysL.dfMDU D.I.del.heap D.I.del.os D.I.del.vc (fun b hb => (D.I.vty.w hb).2.1) h D.I.del.sca
    hp0 hp0 D.ch.sys d0
  have k : OSKeep st OS s s' := RunB.osk D.I.del.os D.I.del.sca D.I.del.vc h fB
  have A' := ArmQIAt.ofRunBK D.I.del.heap D.I.del.vr D.ch.hks (TabF.of D.I.del.vr q D.ch.sys.ly.ksw D.ch.hc0) h fB k
    ⟨S', Y'⟩ hb'
  have xc : XC st OS Vc s s' := XC.keep k A'.2.1
  have Q' := ArmQIAt.ofXC (Vc := Vc) (ia := ia) (ie := ie) ⟨S', Y'⟩ ⟨Ac, hb'⟩ xc A'.2.2.toVs
  exact ⟨⟨Q'.1, Q'.2, A'.2.2, k⟩, xc, XV.keep A'.2.2 k⟩

/-- **A write confined to the VCPU register area keeps `CurKeep`** (the words are in `Ω`, off the TCBs and nodes). -/
theorem CurKeep.ofVcRegW {s s' : S} (D : CD Ub s) (w : WritesIn st s s' (VcRegW Vc)) : CurKeep st s s' := by
  obtain ⟨Q, Rq, q⟩ := D.ch.blk.1
  have hOut : ∀ b, VcRegW Vc b → OutsideObjs st H.tcbs Cs s b := fun b hb => q.omega b (D.I.vty.w hb.vcW).2.1
  exact CurKeep.ofW q w (fun o ho (hb : L.nodeAt s (L.cpu s) o ∈ {b | VcRegW Vc b}) =>
      out_ne_node (hOut _ hb) q.cur (q.nodes _ q.cur) (o := o) (by omega) rfl)
    (fun K hK (hb : wa (L.curW s) K ∈ {b | VcRegW Vc b}) =>
      out_ne_field (hOut _ hb) q.curT (q.tcbs _ q.curT) (K := K) (by omega) rfl)

set_option maxHeartbeats 16000000 in
/-- **The `ArmNPostR` of a write confined to the VCPU register area** (module docstring). -/
theorem ArmNPostR.ofVcRegW {s s' : S} (D : CD Ub s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s)
    (w : WritesIn st s s' (VcRegW Vc)) : ArmNPostR st H Cs OS Vc ia ie Ac s s' := by
  have h := D.ch.blk
  obtain ⟨Q, Rq, q⟩ := h.1
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hTp : TcbPlaced H.tcbs := q.tcbs
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (D.I.vty.w hb).2
  have hOut : ∀ b, VcRegW Vc b → OutsideObjs st H.tcbs Cs s b := fun b hb => q.omega b (hWv b hb.vcW).1
  have ck : CurKeep st s s' := CurKeep.ofVcRegW D w
  have d : RQ st H Cs Vc ∅ (L.curW s) s s' :=
    RQ.ofV h hct (fun b hb => absurd hb (Set.notMem_empty b)) hWv
      (w.mono fun _ hb => Or.inr (Or.inl hb.vcW)) ck.2.1
  have hb' : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' :=
    (blk_of_capw h w fun b hb => Or.inr ⟨(hWv b hb.vcW).1, (hWv b hb.vcW).2⟩).1
  obtain ⟨Q4, xc, xv⟩ := ArmNCore D hC ni (fun b hb => absurd hb (Set.notMem_empty b)) d hb'
  have kT : ∀ t ∈ H.tcbs, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K k1 k2 => w.mem_eq (field_aligned (hTp t ht) k1 k2)
      (fun hb => out_ne_field (hOut _ hb) ht (hTp t ht) k1 rfl)
  have vk : VKeepR st H.tcbs Vc s s' := by
    refine { ksb := w.1
             vc := fun v hv o ho h8 => w.mem_eq (D.I.vty.w (vcw_of hv (by omega) h8)).1
               (fun hb => VcRegW.ne D.I.del.vc hv ho hb)
             bnd := fun t ht => kT t ht _ (by simp) (by simp)
             run := fun t ht => kT t ht 3672#u64 (by simp) (by simp)
             cap := fun t ht => Or.inl ?_ }
    · have e0 : L.mem s' (sbWordA t) = L.mem s (sbWordA t) := by
        rw [sbWordA_eq]; exact kT t ht 64#u64 (by simp) (by simp)
      have e8 : L.mem s' (wa (sbWordA t) 8#u64) = L.mem s (wa (sbWordA t) 8#u64) := by
        rw [sbWordA8_eq]; exact kT t ht 72#u64 (by simp) (by simp)
      rw [DPF.slot_cap_dec, DPF.slot_cap_dec, e0, e8]
  exact ⟨Q4, hb', xc, xv, vk, IrqN.ofK D.I rfl w.1 D.I.irq Q4.2.2.2⟩

/-- **Finitely many writes to the register area of VCPU objects of `Vc`** ([W], module docstring). -/
inductive UserVcpu {S : Type _} (st : machine.Store S) [L : LawfulStore st] (Vc : Set U64) : S → S → Prop
  | refl (s : S) : UserVcpu st Vc s s
  | step {s s1 s2 : S} {v o x : U64} (u : UserVcpu st Vc s s1) (hv : v ∈ Vc) (ho1 : 64 ≤ o.val) (ho2 : o.val < 4096)
      (ho3 : o.val % 8 = 0) (e : s2 = L.wr s1 (wa v o) x) : UserVcpu st Vc s s2

/-- **Register-area writes of VCPU objects keep the entry state** (module docstring). -/
theorem S1aEntryState.userVcpu {s s' : S}
    (E : S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s)
    (u : UserVcpu st Vc s s') :
    S1aEntryState st ar H Cs OS Vc Uq Pt Pp Tb Hr Te Kt U Lv Re bits KLv n ia ie K Ty extra slot s' ∧
      L.curW s' = L.curW s ∧ WritesIn st s s' (VcRegW Vc) := by
  induction u with
  | refl => exact ⟨E, rfl, WritesIn.refl _ _⟩
  | @step s1 s2 v o x _ hv ho1 ho2 ho3 e ih =>
    obtain ⟨⟨⟨Ac, Ub, D⟩, Pz, hU, hC, ni, hRV⟩, hc, w⟩ := ih
    obtain ⟨Q, Rq, q⟩ := D.ch.blk.1
    have al : Aligned (wa v o) := (D.I.vty.w (vcw_of hv ho2 ho3)).1
    have w1 : WritesIn st s1 s2 (VcRegW Vc) := by
      rw [e]; exact (writesIn_wr al).mono fun b hb => by rw [hb]; exact ⟨v, hv, o, ho1, ho2, ho3, rfl⟩
    have P := ArmNPostR.ofVcRegW D hC ni w1
    obtain ⟨Ub', -, D'⟩ := S1aChainD.ofArmNR D P
    have k := CurKeep.ofVcRegW D w1
    have hOut : ∀ b, VcRegW Vc b → OutsideObjs st H.tcbs Cs s1 b := fun b hb => q.omega b (D.I.vty.w hb.vcW).2.1
    refine ⟨⟨⟨Ac, Ub', D'⟩, Pz.keepO P.1.2.2.2 w1.1, hU.ksb w1.1, hC.of_keep k, by rw [k.1, k.2.1]; exact ni,
      hRV.rvSt (RvSt.ofUsr (W := {b | VcRegW Vc b}) q.tcbs hOut (w1.mono fun _ hb => hb))⟩, by rw [k.1, hc], ?_⟩
    exact (w.trans w1).mono fun b hb => hb.elim id id

end Fl4ProofsA64.P1.W7.R.ST
