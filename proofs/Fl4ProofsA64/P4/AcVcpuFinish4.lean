/-
P4 (DESIGN.md §9), S4 (`AcVcpuFinish`, part 4), AArch64: **`fl4CompleteRun` of a `runningVM` thread outside the subjects**
(`fl4CompleteRun_vmInt`): the guest-exit completion `Integrity ∧ PasRefined` from `PasRefined` and the facts the stages need,
with the foreign-VCPU flush view `FlushViewOk` (E2) as a parameter: `fl4VcpuFlush` (`Integrity.of_flushView`: `FlushRel` + the
view equalities), the copy into the run frame (`runFrameCopy_vmInt`, `IntegrityMem.vmRunBuf`), the run link drop
(`extUpdate_int`, `VcpuRunRel`), and the TCB tail (`completeTail_int`, `tcbVcpuComplete`). Premises (arguments): `FrameNoWrapA σ`,
`numListRegs ≤ 2^64`, the run VCPU is a VCPU object, `mayEditReadyQueues`, `mayActivate`.
-/
import Fl4ProofsA64.P4.AcVcpuFinish3
import Fl4ProofsA64.P4.AcVcpuView

namespace Fl4ProofsA64.P4

variable {L : Type} {aag : PASA L}

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

theorem FlushRel.onlyVcpus {v : ObjRef} {σ σ' : State Unit} (h : FlushRel v σ σ') : OnlyVcpus σ σ' := by
  intro q
  by_cases hq : q = v
  · subst hq
    rcases h.vcpu with e | ⟨a, b, -, h2, -, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨b, h2⟩
  · exact Or.inl (h.kheap q hq)

/-- **A flush step with its view equalities is `Integrity`** (the VCPU may belong to any label). -/
theorem Integrity.of_flushView {v : ObjRef} {σ σ' : State Unit} (h : FlushRel v σ σ') (hv : ∀ y, HypView σ σ' y) :
    Integrity aag σ σ' where
  obj x := by
    by_cases he : σ'.kheap x = σ.kheap x
    · rw [he] <;> exact IntegrityObj.refl _ _
    · have hxv : x = v := by_contra fun hxv => he (h.kheap x hxv)
      subst hxv
      rcases h.vcpu with e | ⟨a, b, h1, h2, -, -⟩
      · exact absurd e he
      · rw [h1, h2]; exact Relation.ReflTransGen.single (IntegrityAtomic.vcpu a b)
  cdt q := Or.inl (by simp only [cdtView, h.cdt, h.orig])
  irq i := by rw [h.irqNode, h.irqState] <;> exact IntegrityIrq.refl _ _ _ _
  rq d p := by rw [h.rq] <;> exact IntegrityRq.refl _ _ _ _
  relq := by rw [h.relq] <;> exact IntegrityRelQ.refl _ _ _ _
  mem x := .orefl (by rw [h.mem])
  dev x := .orefl (by rw [h.dev])
  asids x a := by
    obtain ⟨c, ea⟩ := h.arch
    have hat : σ'.archState.armAsidTable = σ.archState.armAsidTable := by rw [ea]
    refine ⟨fun hne => absurd (by rw [hat]) hne, fun _ pool hy => ?_⟩
    have heq : σ'.kheap x = σ.kheap x := by
      by_cases hxv : x = v
      · subst hxv
        rcases h.vcpu with e | ⟨a', b, h1, -, -, -⟩
        · exact e
        · rw [hy] at h1; cases h1
      · exact h.kheap x hxv
    refine ⟨⟨pool, by rw [heq]; exact hy⟩, fun pool' hh hne => ?_⟩
    rw [heq, hy] at hh
    simp only [Option.some.injEq, KernelObject.archObj.injEq, ArchKernelObj.asidPool.injEq] at hh
    exact absurd hh hne
  hyp x := ⟨(hv x).1, fun _ => ⟨(hv x).2.1, Or.inl (hv x).2.2⟩⟩
  fpu x := fun _ => by
    have : tcbOf σ' x = tcbOf σ x := h.tcbOf_eq x
    simp [fpuOfState, this, h.fpu]

/-- **`fl4CompleteRun` of a `runningVM` thread outside the subjects.** -/
theorem fl4CompleteRun_vmInt {σ : State Unit} {ct vc : ObjRef} {t : Tcb} (hm : aag.mayEditReadyQueues)
    (hact : aag.mayActivate) (hnsub : aag.objAbs ct ≠ aag.subject) (hp : PasRefined aag σ)
    (hk : σ.kheap ct = some (.tcb t)) (hst : t.tcbState = .ext .runningVM) (hr : t.tcbExt.tcbRunVcpu = some vc)
    (hvk : ∃ v, σ.kheap vc = some (.archObj (.vcpu v))) (hW : FrameNoWrapA σ)
    (hn : σ.archState.armGicvcpuNumlistregs ≤ 2 ^ 64) (FV : FlushViewOk vc) (stop : RunStop) (w1 w2 w3 : Word)
    {x : Unit × State Unit} (hx : x ∈ ((fl4CompleteRun ct stop w1 w2 w3 : SMonad Unit Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  unfold fl4CompleteRun getRunVcpu threadGet at hx
  obtain ⟨y, hy, g⟩ := bind_mem hx
  obtain ⟨tc, hk', e⟩ := threadGet_memF hy
  subst e
  dsimp only at g
  have htc : tc = t := by rw [hk] at hk'; simpa using hk'.symm
  subst htc
  rw [hr] at g
  obtain ⟨⟨u1, s1⟩, h1, g1⟩ := bind_mem g
  obtain ⟨hF, hV⟩ := FV σ hn _ h1
  have I1 := Integrity.of_flushView (aag := aag) hF hV
  have P1 := hp.of_flushRel hF
  obtain ⟨⟨v, s2⟩, h2, g2⟩ := bind_mem g1
  obtain ⟨hk2, es⟩ := getVcpu_mem h2
  dsimp only at es g2
  subst es
  obtain ⟨⟨u3, s3⟩, h3, g3⟩ := bind_mem g2
  have hk1 : s1.kheap ct = some (.tcb tc) := hF.fwd hk (fun _ e => by cases e)
  have hW1 : FrameNoWrapA s1 := hW.of_onlyVcpus hF.onlyVcpus
  have F3 : Integrity aag s1 s3 ∧ PasRefined aag s3 ∧ s3.kheap = s1.kheap := by
    rcases when_mem h3 with h | h
    · exact runFrameCopy_vmInt (offset := v.vcpuExt.runOffset) (outMask := v.vcpuExt.runOutMask) hact hnsub P1 hk1 hst hW1 h
    · cases h; exact ⟨Integrity.refl _ _, P1, rfl⟩
  obtain ⟨I3, P3, e3⟩ := F3
  obtain ⟨⟨u4, s4⟩, h4, g4⟩ := bind_mem g3
  obtain ⟨I4, P4, -, e4⟩ := extUpdate_int hact P3 (by rw [e3]; exact hk2) h4
  have hcv : ct ≠ vc := fun e => by rw [e, hk2] at hk1; cases hk1
  have hk4 : s4.kheap ct = some (.tcb tc) := by rw [e4 ct hcv, e3]; exact hk1
  obtain ⟨I6, P6⟩ := completeTail_int hm hact P4 hk4 hst stop w1 w2 w3 (x := x) g4
  exact ⟨Integrity.trans I1 (Integrity.trans I3 (Integrity.trans I4 I6)), P6⟩

end

end Fl4ProofsA64.P4
