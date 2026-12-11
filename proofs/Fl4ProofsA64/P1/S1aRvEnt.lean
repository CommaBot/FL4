/-
P1 (aarch64, A64-P1 Wave-25 slot 4): **the entry prefix keeps [J] `RunVcpuInv`**, so the per-run `rv` of an entry sibling can be taken at the
entry's start state instead of after the prefix.

* `RvSt.ofNodeWr`: a write of words of a placed node (`WritesIn … (L.NodeOf s c P)`) keeps every thread's `STATE` and `RUN_VCPU` words.
* `sched.update_timestamp.rvSt`: `update_timestamp` is such a write (`update_timestamp.fr`), hence an `RvSt` step.
* **`syscall.prefix.addRv`**: `syscall.prefix.addPlace` with one more fact for `hmap`: from [J] `RunVcpuInv st H.tcbs s` at the start, `RunVcpuInv st H.tcbs s2`
  at the state after the prefix (`NEXT_IP` read, `FAULT_IP` write (`set_reg.wrK` + `RvSt.wr_field`: register word, not `STATE` / `RUN_VCPU`), `flags` read,
  `update_timestamp`). `hmap` then maps `Q` to any `Q'`.

* **`RunVcpuInv.userWr`** / **`.userWrUb`**: a user step's write of a `UsrW` word (a word of `Ub`) keeps [J] `RunVcpuInv` (`RvSt.wr_out`: the word is outside every TCB).

Named premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv` at the start state (`hRV`), the very premise the consumer would otherwise take after the prefix.
No new premise. New file only.
-/
import Fl4ProofsA64.P1.S1aSnDecMin
import Fl4ProofsA64.P1.RunVcpuKeep
import Fl4ProofsA64.P1.QueueTimerW
import Fl4ProofsA64.P1.QueueUserWr

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub U Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
  {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}

local notation "wa" => core.num.U64.wrapping_add

/-- **A write of words of a placed node keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem RvSt.ofNodeWr {T : Set U64} {s s' : S} {c : U64} {P : Nat → Prop} (hT : TcbPlaced T) (hN : NodePlaced st T s c)
    (w : WritesIn st s s' (L.NodeOf s c P)) : RvSt st T s s' := by
  have key : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s' (wa y K) = L.mem s (wa y K) := by
    intro y hy K hK hK8
    refine w.2.2 _ (field_aligned (hT y hy) hK hK8) ?_
    rintro ⟨o, -, ho, -, e⟩
    exact node_ne_tz hT hN ho (Tz.of_mem hy) hK (congrArg UScalar.val e).symm
  exact fun y hy => ⟨by rw [stA_eq]; exact key y hy _ (by simp) (by simp), key y hy 3672#u64 (by simp) (by simp)⟩

/-- **`update_timestamp` keeps every thread's `STATE` and `RUN_VCPU` words.** -/
theorem sched.update_timestamp.rvSt (hA : P0.ArchTotal ar) {T : Set U64} {s : S} (a : A) (hT : TcbPlaced T)
    (hN : NodePlaced st T s (L.cpu s)) :
    sched.update_timestamp st ar s a ⦃ s' _ => RvSt st T s s' ⦄ :=
  WP.spec_mono (sched.update_timestamp.fr hA s a hN) fun r w => by
    obtain ⟨s', a'⟩ := r
    simp only [WP.uncurry'_pair] at w ⊢
    exact RvSt.ofNodeWr hT hN w

/-- **The entry prefix keeps [J] `RunVcpuInv`** (module docstring; `syscall.prefix.addPlace` with `RunVcpuInv` for `hmap`). -/
theorem syscall.prefix.addRv (hA : P0.ArchTotal ar) {s : S} (a : A) {Q Q' : S → A → Prop}
    (D : S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s)
    (Pz : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot)
    (hU : UserOK st H.tcbs Cs H.omega H U s) (hRV : RunVcpuInv st H.tcbs s)
    (hmap : ∀ s2 a2, (∃ Ub', Ub' ⊆ Ub ∧ S1aChainD st ar H Cs OS Vc Uq Ub' Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s2) →
      SysPlace st H Cs H.frame H.replies H.ntfns OS s2 extra slot → UserOK st H.tcbs Cs H.omega H U s2 →
      RunVcpuInv st H.tcbs s2 → Q s2 a2 → Q' s2 a2)
    (hpre : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q s2 a2 ⦄ ⦄ ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧
          sched.update_timestamp st ar s1 a ⦃ s2 a2 => BudgetSuff st ar s2 a2 ∧ Q' s2 a2 ⦄ ⦄ ⦄ ⦄ := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  refine WP.spec_mono hpre ?_
  intro next hn
  refine WP.spec_mono (WP.spec_and (syscall.fault_ip_set.chainDK _ D Pz hn)
    (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) (q.tcbs _ q.curT)
      (by simp [layout.reg.FAULT_IP]))) ?_
  rintro s1 ⟨⟨⟨Ub1, hs1, D1, k1⟩, Pz1, h1⟩, K1, hK1, e1⟩
  have f1 : RvSt st H.tcbs s s1 := by
    rw [e1]
    exact RvSt.wr_field q.tcbs q.curT (by rw [hK1]; simp [layout.reg.FAULT_IP]) (by rw [hK1]; simp [layout.reg.FAULT_IP])
      (by rw [hK1]; simp [layout.reg.FAULT_IP]) (by rw [hK1]; simp [layout.reg.FAULT_IP])
  refine WP.spec_mono h1 ?_
  rintro f ⟨hf0, hrest⟩
  refine ⟨hf0, ?_⟩
  have C := D1.ch
  have q1 := C.blk.1.choose_spec.choose_spec
  have hT := sched.update_timestamp.chainDK hA a D1
  have hK := sched.update_timestamp.keepS (Vc := Vc) (Vc' := Vc) (Ub' := Uq) (Pt' := Pt) hA a C.sys C.sym C.blk C.del.heap C.del.os
    C.hc0 C.del.vr C.del.wu
  have hu := sched.update_timestamp.rvSt hA a q1.tcbs (q1.nodes _ q1.cur)
  refine WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and hT hK) hu) hrest) ?_
  rintro ⟨s2, a2⟩ ⟨⟨⟨⟨Ub2, hs2, D2, k2⟩, ⟨⟨-, -, -, ok⟩, -⟩⟩, fu⟩, hb, hq⟩
  exact ⟨hb, hmap s2 a2 ⟨Ub2, hs2.trans hs1, D2⟩ (Pz1.keepO ok k2) (hU.ksb (k2.trans k1))
    (hRV.rvSt (f1.trans fu)) hq⟩

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Scs : Set U64} {Z : U64 → Nat}

/-- **A user step's write of a `UsrW` word keeps [J] `RunVcpuInv`** (the word is outside every TCB). -/
theorem RunVcpuInv.userWr {s : S} {b : U64} (hRV : RunVcpuInv st T s) (hTp : TcbPlaced T)
    (hU : UsrW st T Cs H Sg Scs Z s b) (v : U64) : RunVcpuInv st T (L.wr s b v) :=
  hRV.rvSt (RvSt.wr_out hTp hU.out)

open W7.R.ST in
/-- **A write of a word of `Ub` keeps [J] `RunVcpuInv`** (`VcTy.usr`). -/
theorem RunVcpuInv.userWrUb {Vc Ub : Set U64} {s : S} {b : U64} (hRV : RunVcpuInv st T s) (hTp : TcbPlaced T)
    (hTy : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (hb : b ∈ Ub) (v : U64) : RunVcpuInv st T (L.wr s b v) :=
  hRV.userWr hTp (hTy.usr b hb) v

end

end Fl4ProofsA64.P1
