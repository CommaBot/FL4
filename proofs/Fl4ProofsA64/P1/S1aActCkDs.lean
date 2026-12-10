import Fl4ProofsA64.P1.S1aEntryRpWVC
import Fl4ProofsA64.P1.QueueDecVcpuRunB
import Fl4ProofsA64.P1.QueueVcTyThr

/-!
P1 (aarch64, A64-P1 Wave-29 slot 1): **`DelIn` after a `VKeepZ` step, and `vcpu::check`'s `DS` frame** (the leaf pieces of `finish` with `DelIn`).

* **`DelIn.ofCarryZ`**: `DelIn.ofCarry` with `VKeepZ` for `VKeep` (`vty` by `VcTy.keepZ`); the rest of its proof body is `DelIn.ofCarry`'s.
* **`vcpu.check.ds`**: `vcpu::check` of any thread from a `Cur0` state with `VcTy` is a `DS` step (`OSKeep` and `VKeepZ`): the `RUN_VCPU = 0` branch by
  `DS.regs` and `DS.sts`; the notification branch by the idle write of the notification state word (`DS.of_w`) and `vcpu.complete_run.ubV`;
  the walk and the `Cur0` of the intermediate state are `vcpu.check.ub`'s.

**Named premise**: [S] `hep` (`epTSA n` is no `CapW` word, for every notification `n`; `(a1)` of the W30 gap list, to be proved in a middle file:
the `epTSA` words of notifications are neither TCB low words nor `Ω \ Sg` words). Also `hNt` (the heap's notification typing, as `vcpu.check.ub`).
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}
variable {A : Type _} {ar : machine.Arch A}

section
variable {H : Heap} {Cs OS Vc Uq : Set U64} {Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}

/-- **`DelIn` after a step, from its carry, the VCPU frame kept or zeroed** (`DelIn.ofCarry` with `VKeepZ`). -/
theorem DelIn.ofCarryZ {s0 s : S} (I : DelIn st ar H Cs OS Vc Uq Pt K Ty s0) (xc : XC st OS Vc s0 s)
    (xv : XV st H OS Vc s0 s) (vk : VKeepZ st H.tcbs Vc s0 s) (hirq : IrqN st (L.ksb s) s) :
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
      vty := I.vty.keepZ vk
      ty := I.tyk s0 s I.ty vs
      irq := hirq
      vcc := xc.2.1.1 I.vcc
      fu := xv.2 Uq I.fu }
  · rw [hk]; exact I.del
  · rw [hk]; exact I.fin
  · rw [hk]; exact I.tyk
end

set_option maxHeartbeats 8000000 in
/-- **`vcpu::check` of any thread from a `Cur0` state with `VcTy` is a `DS` step** (module docstring; [S] `hep`). -/
theorem vcpu.check.ds (hA : P0.ArchTotal ar) (hNt : ∀ n ∈ Nt, H n = some .ntfn) {OS Vc Ub : Set U64}
    (hO : OSOK T Ω Sg OS) (hV : VcOK T Scs Z OS Vc Ub) (hep : ∀ n ∈ Nt, ¬ W7.CapW T Ω Sg (epTSA n))
    {s0 s : S} (h : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0 s) (hv : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) (a : A)
    (y : U64) (hy : y ∈ T) :
    vcpu.check st ar s a y ⦃ s' _ => DS st T OS Vc s s' ⦄ := by
  obtain ⟨Ac1, hb1⟩ := h.bxi
  obtain ⟨⟨Q, R, hq⟩, hB, hX, hS, hSg⟩ := hb1.blk
  have hT := hq.tcbs
  have hta := hT y hy
  have hN := hq.nodes _ hq.cur
  have hct : L.curW s ∈ T := hq.curT
  have hW : ∀ v ∈ Vc, VcWords Ω Sg v := fun v hv' => (hv.obj v hv').1
  have hal : ∀ b, VcW Vc b → Aligned b := fun b ⟨v', hv', o', h1, h2, e⟩ => e ▸ (hW v' hv' o' h1 h2).1
  unfold vcpu.check
  step with obj.Tcb.state.spec as ⟨i, ei⟩
  split
  · exact (WP.spec_ok _).2 (DS.refl s)
  rename_i hvm0
  have hvm : L.mem s (stA y) = sched.TS_RUNNING_VM := by
    rw [← ei]; by_contra hne; exact hvm0 (bne_iff_ne.mpr hne)
  rw [eq_of_spec_fd P0.Consts.layout.tcb.RUN_VCPU.spec]
  simp only [lift, bind_ok, L.read_eq]
  by_cases hv0 : L.mem s (core.num.U64.wrapping_add y 3672#u64) = 0#u64
  · rw [if_pos hv0]
    refine WP.spec_bind (P0.obj.Tcb.reg.p0 st _ s _ L.total) fun ip _ => ?_
    refine WP.spec_bind (obj.Tcb.set_reg.regW s hta (by simp [layout.reg.FAULT_IP]) (WritesIn.refl _ _))
      fun s1 w1 => ?_
    have d1 : DS st T OS Vc s s1 := DS.regs hO hV hq hW hy w1
    obtain ⟨F1, -, -⟩ := UbF.regs h hy w1
    obtain ⟨X1, Q1, R1, q1⟩ := Cur0.q F1.cur
    refine WP.spec_bind (sts_fine s1 y sched.TS_RUNNING (q1.nodes _ q1.cur) hta) fun s2 w2 => ?_
    exact (WP.spec_ok _).2 (d1.trans (DS.sts hO hV q1 hW hy w2))
  rw [if_neg hv0]
  refine WP.spec_bind (obj.Tcb.bound_ntfn.val s _) fun n en => ?_
  split
  · rename_i hn
    refine WP.spec_bind (obj.Ntfn.state.spec s n) fun i3 ei3 => ?_
    split
    · rename_i hact0
      have hn0 : n ≠ 0#u64 := by simpa using hn
      have hact : L.epState s n = obj.NTFN_ACTIVE := by rw [← ei3]; exact hact0
      have hnN : n ∈ Nt := by rw [en]; exact hX.2.2.bnd _ hy (by rw [← en]; exact hn0)
      have hnH := hNt n hnN
      obtain ⟨E, EQ, hEW⟩ := hq.eps
      have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hnH)
      obtain ⟨hE, hEN, -⟩ := hEW.1 n he
      have hTS := epTSA_val hE
      have a2 : Aligned (epTSA n) := (ep_aligned hE).2
      refine WP.spec_bind (obj.Ntfn.badge.any s n) fun bd _ => ?_
      refine WP.spec_bind (obj.Ntfn.set_state.val s n _) fun s1 e1 => ?_
      subst e1
      obtain ⟨h2, hB2, hX2, hS2, hSg2, f2, -, -, -, -⟩ :=
        ntfn_idle_all hq hB hX hS hSg hnH (by rw [hact, ntfn_active_val])
      have hout : OutsideObjs st T Cs s (epTSA n) := by
        refine ⟨a2, fun t ht => ?_, fun c hc => ?_⟩
        · have := hE.disj t ht; rw [hTS]; omega
        · have := hEN.1 c hc; rw [hTS]; omega
      have hw := writesIn_wr (st := st) (s := s)
        (v := (L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)) a2
      obtain ⟨an, ecs⟩ := ani_of_wi hw hN hq.cur hT fun b e => Or.inl (by rw [e]; exact hout)
      have c1 : Cur0 st T Cs Ω H Sg Rp Scs Nt Z Ac s0
          (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) :=
        Cur0.mk h (BlkOK.bxi ⟨⟨Q, R, h2⟩, hB2, hX2, hS2, hSg2⟩) an.2.2 ecs
          (Or.inl (by rw [scA_eq]; exact f2 _ hct _ (by simp) (by simp) (by simp) (by simp)))
          (Or.inl an.1) (Or.inl (by rw [stA_eq]; exact f2 _ hct _ (by simp) (by simp) (by simp) (by simp)))
          (hw.mono fun b e => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, Or.inr hnH, Or.inr e⟩)))))
      have st1 : L.mem (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64)))
          (stA y) = sched.TS_RUNNING_VM := by
        rw [stA_eq, f2 _ hy _ (by simp) (by simp) (by simp) (by simp), ← stA_eq]; exact hvm
      have d1 : DS st T OS Vc s (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_IDLE &&& 3#u64))) :=
        DS.of_w hV hT hal hw (OSKeep.of_writes hO hw fun b hb hbe => hep n hnN (by rw [← hbe]; exact hb))
          (fun b hb hbe => hep n hnN (by rw [← hbe]; exact Or.inr ⟨(hv.w hb).2.1, (hv.w hb).2.2⟩))
          (fun t ht K hK hbe => out_ne_field hout ht (hT t ht) (K := K) (by omega) (congrArg UScalar.val hbe))
      exact WP.spec_mono (vcpu.complete_run.ubV hA hO hV c1 (hv.keepZ d1.2) a y _ _ _ _ hy st1) fun r hr =>
        d1.trans hr.2.2
    · exact (WP.spec_ok _).2 (DS.refl s)
  · exact (WP.spec_ok _).2 (DS.refl s)

end Fl4ProofsA64.P1.W7.R.ST
