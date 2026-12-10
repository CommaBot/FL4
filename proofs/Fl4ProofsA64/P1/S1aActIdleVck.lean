import Fl4ProofsA64.P1.S1aActIdleBud
import Fl4ProofsA64.P1.VcpuCheckInv

/-!
P1 (aarch64, Wave 33 slot 2): **`IdleInv` through `vcpu::check` of the current thread.**

* **`vcpu.check.idleInv`**: from `vcpu.check.vck`'s post (`VckPost`) and `VckW.frames`: the footprint `VckW` keeps every TCB word of a thread other than the
  current one, and of the current thread outside its register words, its `STATE` word and its `RUN_VCPU` word; the current thread's `STATE` is kept or goes from a
  runnable state to `TS_RUNNING`. The idle thread is not runnable, so neither case changes its `STATE`. `IN_QUEUES`, `SC`, and the node's thread words are kept by
  the frames.

Named premises: those of `vcpu.check.vck` (the per-run facts `hU`, `hbuf`, `hpw` and [J] `EntryInv`). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat} {U : Set U64}
variable {A : Type _} {ar : machine.Arch A}

/-- **`vcpu::check` of the current thread keeps `IdleInv`.** -/
theorem vcpu.check.idleInv (hA : P0.ArchTotal ar) (hNt : ∀ n ∈ Nt, H n = some .ntfn) (s : S) (a : A)
    (h : EntryInv st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hU : ∀ b ∈ U, UsrW st T Cs H Sg Scs Z s b)
    (hbuf : RunBuf st U s (L.curW s))
    (hpw : L.mem s (runVcpuA (L.curW s)) ≠ 0#u64 →
      core.num.U64.wrapping_add (L.mem s (runVcpuA (L.curW s))) vcpu.RUN_CALLER ∈ U)
    (hI : IdleInv st s) :
    vcpu.check st ar s a (L.curW s) ⦃ s' _ => IdleInv st s' ⦄ := by
  obtain ⟨⟨Q, R, hq⟩, -, -, -, -⟩ := EntryInv.vckBlk h
  have hy : L.curW s ∈ T := hq.curT
  have hidT : L.idleW s ∈ T := hq.idleT
  refine WP.spec_mono (vcpu.check.vck hA hNt s a h hU hbuf hpw) fun r hr => ?_
  obtain ⟨s', a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨-, w, -, hst, -⟩ := hr
  obtain ⟨-, ec, ecs, ei, fT, -⟩ := VckW.frames hq hy w
  have hst' : L.mem s' (stA (L.idleW s)) = L.mem s (stA (L.idleW s)) := by
    by_cases hid : L.idleW s = L.curW s
    · rcases hst with e | ⟨hr, -⟩
      · rw [hid]; exact e
      · exact absurd (hid ▸ hr) hI.1.1
    · rw [stA_eq]
      exact fT _ hidT 3328#u64 (by simp) (by simp) (fun h' => absurd h' hid)
  have hinq' : L.mem s' (inqA (L.idleW s)) = L.mem s (inqA (L.idleW s)) := by
    rw [inqA_eq]
    exact fT _ hidT 3592#u64 (by simp) (by simp) (fun _ => Or.inr ⟨by simp, by simp⟩)
  have hsc' : L.mem s' (scA (L.idleW s)) = L.mem s (scA (L.idleW s)) := by
    rw [scA_eq]
    exact fT _ hidT 3464#u64 (by simp) (by simp) (fun _ => Or.inr ⟨by simp, by simp⟩)
  have k0 : IdleKey0 st s' = IdleKey0 st s := by
    simp only [IdleKey0, ei, Prod.mk.injEq, true_and]
    exact ⟨hst', hinq'⟩
  have kC : IdleKeyC st s' = IdleKeyC st s := by
    simp only [IdleKeyC, ei, ec, ecs, Prod.mk.injEq, true_and]
    exact hsc'
  exact ⟨hI.1.ofKey k0, hI.2.ofKey kC⟩

end
end Fl4ProofsA64.P1
