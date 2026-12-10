import Fl4ProofsA64.P1.S1aActKey
import Fl4ProofsA64.P1.QueueScBindV
import Fl4ProofsA64.P1.QueueSchedCtl

/-!
P1 (aarch64, W36 slot 4): **`SchedAct` through `commit_time` and `migrate_tcb`**, the two primitives of `configure_flags` that had no
`schedAct` lemma (S1aActComp3's docstring: "`configure_flags` is not here").

* **`sched.commit_time.schedAct`**: `sched.commit_time.blk` (QueueSchedCtl) keeps the action, current, idle words, the current SC and every
  TCB word of `T`, so `ActKey` is unchanged (`SchedAct.ofKey`).
* **`smp.migrate_tcb.schedAct`**: `smp.migrate_tcb.frame_fV` (QueueScBindV) writes the thread's affinity word, the debug-list words and the
  VCPU words (`OmS Ω Sg`); none is one of the five `ActKey` words (node words other than `DEBUG_TCBS`, and the current thread's `STATE` /
  `IN_QUEUES` words), so `SchedAct.of_writesIn` applies. Helper lemmas `migA_node` / `migA_field` say this once per word kind.

Named premises: none new; the hypotheses are those of `smp.migrate_tcb.frame_fV` plus `SchedAct`. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
  {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- **`commit_time` keeps `SchedAct`.** -/
theorem sched.commit_time.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {s : S} (a : A)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) :
    sched.commit_time st ar s a ⦃ s' => SchedAct st s' ⦄ := by
  have hcT : L.curW s ∈ T := h.1.choose_spec.choose_spec.curT
  refine WP.spec_mono (sched.commit_time.blk hA a h) ?_
  rintro s' ⟨-, ea, ec, -, ei, f, -⟩
  refine hs.ofKey ?_
  simp only [ActKey, Prod.mk.injEq]
  refine ⟨ea, ec, ei, ?_, ?_⟩
  · rw [ec, stA_eq]; exact f _ hcT 3328#u64 (by simp) (by simp)
  · rw [ec, inqA_eq]; exact f _ hcT 3592#u64 (by simp) (by simp)

/-- A node word of the current core other than its `DEBUG_TCBS` word is none of `migrate_tcb`'s written words. -/
theorem migA_node {s : S} {t o : U64} (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hcpuC : L.cpu s ∈ Cs)
    (hΩ : ∀ x ∈ Ω, OutsideObjs st T Cs s x) (ht : t ∈ T) (ho : o.val < 4288) (ho88 : o.val ≠ 88) :
    ¬ (L.nodeAt s (L.cpu s) o = affA t ∨ DbgW st T Cs s (L.nodeAt s (L.cpu s) o) ∨
      L.nodeAt s (L.cpu s) o ∈ OmS Ω Sg) := by
  rintro (e | (⟨y, hy, e | e⟩ | ⟨c, hc, e⟩) | ⟨hb, -⟩)
  · rw [affA_eq] at e
    exact node_ne_field (hN _ hcpuC) ho ht (hT t ht) (K := 3520#u64) (by simp) e
  · exact node_ne_field (hN _ hcpuC) ho hy (hT y hy) (K := 3576#u64) (by simp) e
  · exact node_ne_field (hN _ hcpuC) ho hy (hT y hy) (K := 3584#u64) (by simp) e
  · exact node_ne_node (hN _ hcpuC) (hN c hc) ho (by simp [debug_val])
      (fun _ => by rw [debug_val]; exact ho88) (congrArg UScalar.val e)
  · have hO := hΩ _ hb
    have hv := nodeAt_val (hN _ hcpuC) ho
    rcases hO.2.2 _ hcpuC with h | h <;> omega

/-- A TCB word of `y` other than the debug words (and the affinity word, when `y = t`) is none of `migrate_tcb`'s written words. -/
theorem migA_field {s : S} {t y K : U64} (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c)
    (hΩ : ∀ x ∈ Ω, OutsideObjs st T Cs s x) (ht : t ∈ T) (hy : y ∈ T) (hK : K.val < 4096)
    (hK1 : K.val ≠ 3576) (hK2 : K.val ≠ 3584) (hK3 : y = t → K.val ≠ 3520) :
    ¬ (core.num.U64.wrapping_add y K = affA t ∨ DbgW st T Cs s (core.num.U64.wrapping_add y K) ∨
      core.num.U64.wrapping_add y K ∈ OmS Ω Sg) := by
  rintro (e | h | ⟨hb, -⟩)
  · rw [affA_eq] at e
    exact field_ne (hT y hy) (hT t ht) hK (K2 := 3520#u64) (by simp) (fun h => by simpa using hK3 h) e
  · exact notDbgW_field hT hN hy hK ⟨hK1, hK2⟩ h
  · exact out_ne_field (hΩ _ hb) hy (hT y hy) hK rfl

/-- **`migrate_tcb` keeps `ActKey`** (the hypotheses of `smp.migrate_tcb.frame_fV` plus the current thread's placement). -/
theorem smp.migrate_tcb.actKey {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (t cpu : U64) (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hD : DbgTz st T Cs s)
    (hc : L.mem s (affA t) ∈ Cs) (hcpu : cpu ∈ Cs) (ht : t ∈ T) (hΩ : ∀ x ∈ Ω, OutsideObjs st T Cs s x)
    (hpo : L.mem s (runVcpuA t) ≠ 0#u64 → VcWords Ω Sg (L.mem s (runVcpuA t)))
    (hcpuC : L.cpu s ∈ Cs) (hcT : L.curW s ∈ T) :
    smp.migrate_tcb st ar s a t cpu ⦃ s' _ => ActKey st s' = ActKey st s ⦄ := by
  refine WP.spec_mono (smp.migrate_tcb.frame_fV hA s a t cpu hT hN hD hc hcpu ht hΩ hpo) ?_
  intro r hr
  obtain ⟨w, -, -⟩ := hr
  have hN' := hN _ hcpuC
  have hcta := hT _ hcT
  refine ActKey.of_writesIn w ?_ (migA_node hT hN hcpuC hΩ ht (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION]))
    ?_ (migA_node hT hN hcpuC hΩ ht (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD]))
    ?_ (migA_node hT hN hcpuC hΩ ht (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD]))
    ?_ ?_ ?_ ?_
  · exact nodeAt_aligned hN' (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])
  · exact nodeAt_aligned hN' (by simp [layout.node.CUR_THREAD]) (by simp [layout.node.CUR_THREAD])
  · exact nodeAt_aligned hN' (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
  · rw [stA_eq]; exact field_aligned hcta (by simp) (by simp)
  · rw [stA_eq]; exact migA_field hT hN hΩ ht hcT (by simp) (by simp) (by simp) (fun _ => by simp)
  · rw [inqA_eq]; exact field_aligned hcta (by simp) (by simp)
  · rw [inqA_eq]; exact migA_field hT hN hΩ ht hcT (by simp) (by simp) (by simp) (fun _ => by simp)

/-- **`migrate_tcb` keeps `SchedAct`.** -/
theorem smp.migrate_tcb.schedAct {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (s : S) (a : A)
    (t cpu : U64) (hT : TcbPlaced T) (hN : ∀ c ∈ Cs, NodePlaced st T s c) (hD : DbgTz st T Cs s)
    (hc : L.mem s (affA t) ∈ Cs) (hcpu : cpu ∈ Cs) (ht : t ∈ T) (hΩ : ∀ x ∈ Ω, OutsideObjs st T Cs s x)
    (hpo : L.mem s (runVcpuA t) ≠ 0#u64 → VcWords Ω Sg (L.mem s (runVcpuA t)))
    (hcpuC : L.cpu s ∈ Cs) (hcT : L.curW s ∈ T) (hs : SchedAct st s) :
    smp.migrate_tcb st ar s a t cpu ⦃ s' _ => SchedAct st s' ⦄ :=
  WP.spec_mono (smp.migrate_tcb.actKey (Sg := Sg) hA s a t cpu hT hN hD hc hcpu ht hΩ hpo hcpuC hcT)
    fun _ e => hs.ofKey e

end

end Fl4ProofsA64.P1
