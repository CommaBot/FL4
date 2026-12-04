/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **a step writing only register-range words of one TCB**.

* **`PlainRegW`**: a word of a TCB in `T` at offset `[256, 3328)` (registers, FPU image, PAC keys).
* **`JStage3A.of_plainTcbA`**: writes inside `PlainRegW`, with the spec replacing the architecture part of one TCB,
  keep the record. The caller supplies the two relations that read registers (endpoint, notification), `BlkOK` and
  the facts `decodeFinA` gives.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3Lift3QA
import Fl4ProofsA64.P3.Stage3TcbMcpA
import Fl4ProofsA64.P3.Stage3TcbF0A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A register-range word of a TCB in `T` (module docstring). -/
def PlainRegW (T : Set U64) (b : U64) : Prop := ∃ t ∈ T, t.val + 256 ≤ b.val ∧ b.val < t.val + 3328

theorem PlainRegW.f0 {T : Set U64} {b : U64} (h : PlainRegW T b) : TcbF0WA T b := by
  obtain ⟨t, ht, h1, h2⟩ := h
  exact f0_rangeA ht (lo := 256) (hi := 3328) (by omega) (by omega) h1 h2

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ : State Unit} {m : McState}

/-- A TCB word outside the register range is not written. -/
theorem plainReg_keepA {T : Set U64} (hP : TcbPlaced T) (w : WritesIn st s s' (PlainRegW T)) {u : U64} (hu : u ∈ T)
    (K : U64) (h1 : K.val < 4096) (h2 : K.val % 8 = 0) (h3 : K.val < 256 ∨ 3328 ≤ K.val) :
    L.mem s' (wa u K) = L.mem s (wa u K) := by
  have hua := hP u hu
  refine w.mem_eq (field_aligned hua h1 h2) fun hb => ?_
  obtain ⟨t, ht, l, r⟩ := hb
  rw [Notif.tfield_val hua h1] at l r
  have a1 : t.val % 4096 = 0 := (hP t ht).align
  have a2 : u.val % 4096 = 0 := hua.align
  omega

set_option maxHeartbeats 2000000 in
/-- **The record across register-range writes** (module docstring). -/
theorem JStage3A.of_plainTcbA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {t : U64} (ht : t ∈ Z.T) {y : Tcb} (hy : σ.kheap (specPtr t) = some (.tcb y)) (g : ArchTcb) (hg : g.tcbVcpu = y.tcbArch.tcbVcpu)
    (w : WritesIn st s s' (PlainRegW Z.T))
    (blk' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (j7 : J7A st (J7R2A st ar nA) Z H OS s' (updKSc σ (specPtr t) (.tcb { y with tcbArch := g })) m)
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') (updKSc σ (specPtr t) (.tcb { y with tcbArch := g })))
    (ntfn : NtfnStateRel N Z.T (L.mem s') (updKSc σ (specPtr t) (.tcb { y with tcbArch := g }))) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s' a
      (updKSc σ (specPtr t) (.tcb { y with tcbArch := g })) m := by
  set σ' := updKSc σ (specPtr t) (.tcb { y with tcbArch := g }) with hσ'
  have hP := J.iplaced
  have F : SchedFrameA σ σ' := SchedFrameA.upd_tcb (x' := { y with tcbArch := g }) hy ⟨rfl, hg, rfl⟩
  have hT : TcbPlaced Z.T := hP.e.tcb
  have key : ∀ q, σ'.kheap q =
      if q = specPtr t then some (.tcb { y with tcbArch := g }) else σ.kheap q := by
    intro q
    simp only [hσ', updKSc_kheap, Function.update_apply]
  have keepO : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .tcb z) → σ'.kheap q = some o := fun q o h n1 => by
    rw [key, if_neg (fun e => by rw [e, hy] at h; exact n1 y (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σ'.kheap q = some o → (∀ z, o ≠ .tcb z) → σ.kheap q = some o := fun q o h n1 => by
    rw [key] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    · exact h
  have fwdT : ∀ q z, σ.kheap q = some (.tcb z) → ∃ v, σ'.kheap q = some (.tcb v) ∧
      v = { z with tcbArch := v.tcbArch } := by
    intro q z h
    by_cases e : q = specPtr t
    · rw [e, hy] at h
      cases h
      exact ⟨{ y with tcbArch := g }, by rw [key, if_pos e], rfl⟩
    · exact ⟨z, by rw [key, if_neg e]; exact h, rfl⟩
  have bwdT : ∀ q v, σ'.kheap q = some (.tcb v) → ∃ z, σ.kheap q = some (.tcb z) ∧
      v = { z with tcbArch := v.tcbArch } := by
    intro q v h
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y, e ▸ hy, rfl⟩
    · exact ⟨v, h, rfl⟩
  have SR : SchedSRA st Z m κ s' σ' := by
    refine J.sr.stable w (fun b hb => f0WordOffReadA J.sr.toSchedSRN hb.f0) ?_ ?_
    · refine
        { fix := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          act := rfl
          rq := rfl
          rel := rfl
          sc := fun q x k h => (keepO q _ h (fun _ e => by cases e)).trans h.symm
          tcb := fun q x h => by
            obtain ⟨v, hv, e⟩ := fwdT q x h
            exact ⟨v, hv, by rw [e], by rw [e], by rw [e]⟩
          scBack := fun q x k h => (backO q _ h (fun _ e => by cases e)).trans h.symm
          tcbBack := fun q v h => by
            obtain ⟨z, hz, -⟩ := bwdT q v h
            exact ⟨z, hz⟩
          ntfnBack := fun q z h => ⟨z, backO q _ h (fun _ e => by cases e), rfl⟩ }
    · intro q x z hx hz
      obtain ⟨v, hv, e⟩ := fwdT q x hx
      rw [hz] at hv
      cases hv
      refine Or.inl ⟨by rw [e], fun h => ?_⟩
      rw [e] at h
      exact h
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ z k h => ⟨z, k, keepO _ _ h (fun _ e => by cases e), rfl⟩)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e), rfl⟩)
    have hr3 := hP.e.rep r hr
    have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem s' (wa r O) = L.mem s (wa r O) := by
      intro O hO
      have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine w.mem_eq (by unfold Aligned; rw [hv]; omega) fun hb => ?_
      obtain ⟨u, hu, l, h⟩ := hb
      have := hP.e.rt r hr u hu
      omega
    exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
  have K : IpcKeepA σ σ' :=
    ⟨fun p x h => by
        obtain ⟨v, hv, e⟩ := fwdT p x h
        exact ⟨v, hv, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩,
      fun p z k h => ⟨z, k, keepO p _ h (fun _ e => by cases e), rfl⟩,
      fun p z k h => ⟨z, k, backO p _ h (fun _ e => by cases e), rfl⟩⟩
  have sinv : SInvXA σ' m n := by
    refine J.sinv.of_fr
      { tcb := fun q x h => by
          obtain ⟨v, hv, e⟩ := fwdT q x h
          exact ⟨v, hv, by rw [e], by rw [e], by rw [e]⟩
        tcb' := fun q v h => by
          obtain ⟨z, hz, e⟩ := bwdT q v h
          exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩
        sc := fun q z k => ⟨fun h => backO q _ h (fun _ e => by cases e), fun h => keepO q _ h (fun _ e => by cases e)⟩
        cur := rfl
        idle := rfl
        csc := rfl
        rq := rfl
        rls := rfl
        act := rfl, time := rfl, cons := rfl } ?_
    exact J.sinv.irqN.updTcbA hy rfl
  have sidle : SIdleA σ' m n :=
    { f3 := fun c hc => by
        obtain ⟨x, hx, hs⟩ := J.sidle.f3 c hc
        obtain ⟨v, hv, e⟩ := fwdT _ x hx
        exact ⟨v, hv, by rw [e]; exact hs⟩
      f4 := fun z k h => J.sidle.f4 z k (backO _ _ h (fun _ e => by cases e))
      f5 := fun q z k h => J.sidle.f5 q z k (backO _ _ h (fun _ e => by cases e))
      f6 := J.sidle.f6.of_eq fun sl => by
        unfold specCapAtA
        by_cases e : sl.1 = specPtr t
        · rw [key, if_pos e, e, hy]
          rfl
        · rw [key, if_neg e]
      f7 := fun y k h => J.sidle.f7 y k (backO _ _ h (fun _ e => by cases e))
      idleSlot := fun c hc => by
        have h0 := J.sidle.idleSlot c hc
        unfold vtCapA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; exact h0
        · rw [key, if_neg e]; exact h0
      idleBound := fun c hc => by
        have h0 := J.sidle.idleBound c hc
        unfold vcpuOfA at h0 ⊢
        by_cases e : m.idleThreadOf c = specPtr t
        · rw [key, if_pos e]; rw [e, hy] at h0; show g.tcbVcpu = none; rw [hg]; exact h0
        · rw [key, if_neg e]; exact h0 }
  have rv : RunVcpuInv st Z.T s' := fun u hu h0 => by
    have e1 : L.mem s' (runVcpuA u) = L.mem s (runVcpuA u) := by
      unfold runVcpuA
      exact plainReg_keepA hT w hu 3672#u64 (by simp) (by simp) (by simp)
    have e2 : L.mem s' (Fl4ProofsA64.P1.stA u) = L.mem s (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact plainReg_keepA hT w hu 3328#u64 (by simp) (by simp) (by simp)
    rw [e2]; exact J.runVcpu u hu (e1 ▸ h0)
  have blkQ : BlkQueuedA Z.T E N (L.mem s') σ' := by
    refine J.blkQ.keepA (fun u hu => ?_) (fun u _ x' h => ?_) (fun q z h => keepO q _ h (fun _ e => by cases e))
      (fun q z h => keepO q _ h (fun _ e => by cases e))
    · rw [Notif.tBlockA_eq]; exact plainReg_keepA hT w hu 3336#u64 (by simp) (by simp) (by simp)
    · obtain ⟨z, hz, e⟩ := bwdT _ x' h
      exact Or.inr ⟨z, hz, by rw [e]⟩
  have sv : SchedValidA σ' := J.schedValid.congr rfl rfl rfl rfl rfl rfl
    (fun q z k h => keepO q _ h (fun _ e => by cases e))
    (fun u x h => by
      obtain ⟨v, hv, e⟩ := fwdT u x h
      exact ⟨v, hv, by rw [e]⟩)
    (fun u v h => by
      obtain ⟨z, hz, e⟩ := bwdT u v h
      exact ⟨z, hz, by rw [e], by rw [e], by rw [e]⟩)
  have Qk : QKeepA σ σ' := QKeepA.ofBwd fun q o h => by
    rw [key] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb y, by rw [e]; exact hy, QObjA.ofTcb rfl⟩
    · exact ⟨o, h, QObjA.refl o⟩
  exact J.of_ipcStepA (Q := Z.Q) (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf)
    (w.mono fun b hb => hb.f0.stepN hT) F.1 F.2.1 Qk F.2.2
    (fun _ _ => rfl) (BlkOK.bxi blk') sysl symL userOK j7 SR ep ntfn reply K
    (fun u hu O h h8 => plainReg_keepA hT w hu O (by omega) h8 (by omega))
    sinv sidle rv blkQ sv

end

end

end Fl4ProofsA64.P3
