import Fl4ProofsA64.P1.S1aCSendV
import Fl4ProofsA64.P1.S1aCFinish
import Fl4ProofsA64.P1.S1aCurRunEnt
import Fl4ProofsA64.P1.S1aRvEnt

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **a user step on frame memory keeps the chain, with no `[S]`**.

`S1aActUser` (the `UserOK` class: words of `U`, off `Ω`) leaves `SysL ∧ SymL` open. The user memory a thread can actually write
is the memory of its mapped frames: words `W ⊆ Uq` of live frames (`FrBw ∧ FrCw`, the class `check`'s run-frame copy writes, `RunW`).
For that class the existing `RunW` machinery applies unchanged (`RQ.ofV` → `DMU.ofTc` → `SysL.dfMDU`, the walk of `vcpu.check.swCK`'s
`fin`), so **`SysL ∧ SymL` is derived**, and the chain/`DelIn` follows as in `S1aActUser`.

* **`CurKeep.ofUsr`**, **`RvSt.ofUsr`**, **`VKeep.ofUsr`**: the three frames of a user write set `W` of words outside the TCBs and nodes
  (and, for `VKeep`, off every VCPU word, `VcOK.ubv`).
* **`ArmNPost.ofUserB`**: from the chain `D`, `CurRun s`, `idle ≠ cur`, and `W` a set of frame words of `Uq` (`FrBw ∧ FrCw`): the `ArmNPost`
  bundle; **`S1aChainD.ofUserB`**: `∃ Ub' ⊆ Ub, S1aChainD`; **`S1aUserStepB.entry`**: with `CurRun`, `idle ≠ cur`, [J] `RunVcpuInv`, `UserOK`.

**Named premises**: [J] `RunVcpuInv` (only for the `RunVcpuInv` conclusion), the chain `D` and `CurRun s` with `idle ≠ cur` (the exit's `CurRun`).
No `[S]`. The `UserOK` class and this class are disjoint (`FrBw` needs `b ∈ Ω`, `UserOK` `b ∉ Ω`): a step writing both is the composition of two.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **A user write set outside the TCBs and nodes keeps `CurKeep`.** -/
theorem CurKeep.ofUsr {T Cs Ω W : Set U64} {s s' : S} {Qq : U64 → U64 → List U64} {Rq : U64 → List U64}
    (q : SchedQueuesInv st T Cs Ω H s Qq Rq) (hU : ∀ b ∈ W, OutsideObjs st T Cs s b)
    (w : WritesIn st s s' (fun b => b ∈ W)) : CurKeep st s s' :=
  CurKeep.ofW q w (fun o ho (hb : L.nodeAt s (L.cpu s) o ∈ W) =>
      out_ne_node (hU _ hb) q.cur (q.nodes _ q.cur) (o := o) (by omega) rfl)
    (fun K hK (hb : wa (L.curW s) K ∈ W) =>
      out_ne_field (hU _ hb) q.curT (q.tcbs _ q.curT) (K := K) (by omega) rfl)

/-- **A user write set outside the TCBs keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem RvSt.ofUsr {T Cs : Set U64} {W : Set U64} {s s' : S} (hTp : TcbPlaced T)
    (hU : ∀ b ∈ W, OutsideObjs st T Cs s b) (w : WritesIn st s s' (fun b => b ∈ W)) : RvSt st T s s' := fun y hy =>
  ⟨by rw [stA_eq]
      exact w.mem_eq (field_aligned (K := 3328#u64) (hTp y hy) (by simp) (by simp))
        (fun hb => out_ne_field (hU _ hb) hy (hTp y hy) (K := 3328#u64) (by simp) rfl),
    w.mem_eq (field_aligned (K := 3672#u64) (hTp y hy) (by simp) (by simp))
      (fun hb => out_ne_field (hU _ hb) hy (hTp y hy) (K := 3672#u64) (by simp) rfl)⟩

/-- **A user write set off the TCBs and the VCPU words keeps the words `VcTy` reads.** -/
theorem VKeep.ofUsr {T Cs Ω Sg Scs : Set U64} {Z : U64 → Nat} {Vc Ub' W : Set U64} {s s' : S}
    (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub' s) (hTp : TcbPlaced T)
    (hU : ∀ b ∈ W, OutsideObjs st T Cs s b ∧ ¬ VcW Vc b) (w : WritesIn st s s' (fun b => b ∈ W)) :
    VKeep st T Vc s s' := by
  have kT : ∀ t ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K k1 k2 => w.mem_eq (field_aligned (hTp t ht) k1 k2)
      (fun hb => out_ne_field (hU _ hb).1 ht (hTp t ht) k1 rfl)
  refine { ksb := w.1
           vc := (fun b hb => w.mem_eq (hTy.w hb).1 (fun hbW => (hU _ hbW).2 hb))
           bnd := (fun t ht => kT t ht _ (by simp) (by simp))
           run := (fun t ht => kT t ht 3672#u64 (by simp) (by simp))
           cap := (fun t ht => Or.inl ?_) }
  have e0 : L.mem s' (sbWordA t) = L.mem s (sbWordA t) := by
    rw [sbWordA_eq]; exact kT t ht 64#u64 (by simp) (by simp)
  have e8 : L.mem s' (wa (sbWordA t) 8#u64) = L.mem s (wa (sbWordA t) 8#u64) := by
    rw [sbWordA8_eq]; exact kT t ht 72#u64 (by simp) (by simp)
  rw [DPF.slot_cap_dec, DPF.slot_cap_dec, e0, e8]

local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The `ArmNPost` of a user step on frame memory** (module docstring; no `[S]`). -/
theorem ArmNPost.ofUserB {s s' : S} (D : CD Ub s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) {W : Set U64}
    (hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b) (w : WritesIn st s s' (fun b => b ∈ W)) :
    ArmNPost st H Cs OS Vc ia ie Ac s s' := by
  have h := D.ch.blk
  obtain ⟨Q, Rq, q⟩ := h.1
  have hct : L.curW s ∈ H.tcbs := q.curT
  have hTp : TcbPlaced H.tcbs := q.tcbs
  have hUs : ∀ b ∈ W, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => D.I.vty.usr b (hW b hb).1
  have hWv : ∀ b, VcW Vc b → b ∈ H.omega ∧ b ∉ H.frame := fun b hb => (D.I.vty.w hb).2
  have hi : L.idleW s' = L.idleW s := (CurKeep.ofUsr q (fun b hb => (hUs b hb).out) w).2.1
  have d : RQ st H Cs Vc W (L.curW s) s s' := RQ.ofV h hct hUs hWv (w.mono fun _ hb => Or.inl hb) hi
  have f : WritesIn st s s' (RunW st H Cs Vc OS s s) := d.w.mono fun b hb => rnn_runW (fun b hb => (hW b hb).2) hct hb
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
  have hb' : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s' :=
    (bufw_xfer (U := W) h hUs (w.mono fun x hx => Or.inr hx)).1
  have k : OSKeep st OS s s' := RunB.osk D.I.del.os D.I.del.sca D.I.del.vc h fB
  have A' := ArmQIAt.ofRunBK D.I.del.heap D.I.del.vr D.ch.hks (TabF.of D.I.del.vr q D.ch.sys.ly.ksw D.ch.hc0) h fB k
    ⟨S', Y'⟩ hb'
  have xc : XC st OS Vc s s' := XC.keep k A'.2.1
  have Q' := ArmQIAt.ofXC (Vc := Vc) (ia := ia) (ie := ie) ⟨S', Y'⟩ ⟨Ac, hb'⟩ xc A'.2.2.toVs
  exact ⟨⟨Q'.1, Q'.2, A'.2.2, k⟩, hb', xc, XV.keep A'.2.2 k,
    VKeep.ofUsr D.I.vty hTp (fun b hb => ⟨(hUs b hb).out, fun hv => D.I.del.vc.ubv b (hW b hb).1 hv⟩) w,
    IrqN.ofK D.I rfl w.1 D.I.irq k⟩

/-- **The chain with `DelIn` after a user step on frame memory** (no `[S]`). -/
theorem S1aChainD.ofUserB {s s' : S} (D : CD Ub s) (hC : CurRun st s) (ni : L.idleW s ≠ L.curW s) {W : Set U64}
    (hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b) (w : WritesIn st s s' (fun b => b ∈ W)) :
    ∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s' :=
  S1aChainD.ofArmN D (ArmNPost.ofUserB D hC ni hW w)

/-- **The entry facts after a user step on frame memory**: chain with `DelIn`, `UserOK`, `CurRun`, `idle ≠ cur`, [J] `RunVcpuInv`. -/
theorem S1aUserStepB.entry {s s' : S} (D : CD Ub s) (hU : UserOK st H.tcbs Cs H.omega H U s) (hC : CurRun st s)
    (ni : L.idleW s ≠ L.curW s) (hRV : RunVcpuInv st H.tcbs s) {W : Set U64}
    (hW : ∀ b ∈ W, b ∈ Uq ∧ FrBw H OS b ∧ FrCw st OS s b) (w : WritesIn st s s' (fun b => b ∈ W)) :
    (∃ Ub', Ub' ⊆ Ub ∧ CD Ub' s') ∧ UserOK st H.tcbs Cs H.omega H U s' ∧ CurRun st s' ∧
      L.idleW s' ≠ L.curW s' ∧ RunVcpuInv st H.tcbs s' := by
  obtain ⟨Q, Rq, q⟩ := D.ch.blk.1
  have hUs : ∀ b ∈ W, UsrW st H.tcbs Cs H H.frame H.scs H.scBits s b := fun b hb => D.I.vty.usr b (hW b hb).1
  have k := CurKeep.ofUsr q (fun b hb => (hUs b hb).out) w
  refine ⟨S1aChainD.ofUserB D hC ni hW w, hU.ksb w.1, hC.of_keep k, ?_,
    hRV.rvSt (RvSt.ofUsr q.tcbs (fun b hb => (hUs b hb).out) w)⟩
  rw [k.1, k.2.1]; exact ni

end Fl4ProofsA64.P1.W7.R.ST
