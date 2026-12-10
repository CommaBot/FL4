/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2 TCB core, the register and flag arms** of `invokeTcb` (l4v
`invoke_tcb_reads_respects`): `readRegisters`, `writeRegisters`, `setTLSBase`, `setFlags`.

The target is a readable thread (a thread cap confers `control`), so its TCB is equal in both runs. Scope, all [S]:
`readRegisters` with `suspendSource = false` and `writeRegisters` with `resumeTarget = false` (`suspend` / `restart` are another line's);
where the arm reschedules, `RschPre` (readable pending switch target and its context); `setFlags` asks that the FPU owner, when there is
one, is observed (as the arch switch does). [P] `X86HwP` (`setFlags`: FPU enable / switch). No [J]/[W].
-/
import Fl4Proofs.P4.ConfTcbBaseX
import Fl4Proofs.P4.ConfFpuRRX
import Fl4Proofs.P4.ConfVsMapX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

theorem xtcr_gets {α : Type} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {f : State DetExt → α} (h : f s = f t) : ERun aag l (NonDet.gets f : SMonad DetExt α) s t := fun x hx y hy => by
  have ex : x = (f s, s) := hx
  have ey : y = (f t, t) := hy
  subst ex ey
  exact ⟨h, hI, hA⟩

theorem xtcr_when {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {P : Prop} [Decidable P] {m : SMonad DetExt Unit} (h : P → ERun aag l m s t) : ERun aag l (NonDet.when P m) s t := by
  unfold NonDet.when
  by_cases c : P
  · rw [if_pos c]; exact h c
  · rw [if_neg c]; exact pureRR hI hA ()

theorem xtcr_when_false {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (m : SMonad DetExt Unit) : ERun aag l (NonDet.when (false = true) m) s t :=
  xtcr_when hI hA (fun h => Bool.noConfusion h)

/-- **`readRegisters`** (no suspend). -/
theorem readRegisters_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {src : ObjRef} (hs : aag.canRead src) (n : Word) (a : ArchCopyRegisterSets) :
    ERun aag l (invokeTcb (.readRegisters src false n a) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_when_false hI hA _) (fun _ s1 t1 _ _ I1 A1 => ?_)
  refine rr_bind (xtcr_gets I1 A1 I1.curThread) (fun _ s2 t2 _ _ I2 A2 => ?_)
  refine pureBind_rr ?_
  exact asUser_rr I2 A2 hs (UDet.mapM (fun r => UDet.getRegister r) _)

/-- The sanitise information is a constant on x86_64. -/
theorem xtcr_sanitise {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) : ERun aag l (archGetSanitiseRegisterInfo p : SMonad DetExt Bool) s t := pureRR hI hA false

theorem xtcr_sanitise_state {p : ObjRef} {σ τ : State DetExt} {b : Bool}
    (h : (b, τ) ∈ ((archGetSanitiseRegisterInfo p : SMonad DetExt Bool) σ).1) : τ = σ :=
  (Prod.mk.inj (pure_mem h)).2

/-- **`writeRegisters`** (no resume). -/
theorem writeRegisters_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {dest : ObjRef} (hd : aag.canRead dest) (values : List Word) (a : ArchCopyRegisterSets) (hr : RschPre aag s) :
    ERun aag l (invokeTcb (.writeRegisters dest false values a) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_gets hI hA hI.curThread) (fun self s1 t1 h1 _ I1 A1 => ?_)
  obtain rfl : s1 = s := (Prod.mk.inj (show (self, s1) = (s.curThread, s) from h1)).2
  refine rr_bind (xtcr_sanitise I1 A1 dest) (fun b s2 t2 h2 _ I2 A2 => ?_)
  obtain rfl : s2 = s1 := xtcr_sanitise_state h2
  refine rr_bind (asUser_rr I2 A2 hd ?_) (fun _ s3 t3 h3 _ I3 A3 => ?_)
  · exact UDet.bind (UDet.zipWithM (fun r v => UDet.setRegister r _) _ _) fun _ =>
      UDet.bind (UDet.getRegister _) fun _ => UDet.setRegister _ _
  have r3 : RschPre aag s3 := hr.archWr (asUser_wr h3)
  have post : ERun aag l (archPostModifyRegisters self dest : SMonad DetExt Unit) s3 t3 :=
    xtcr_when I3 A3 (fun _ => asUser_rr I3 A3 hd (UDet.setRegister _ _))
  refine rr_bind post (fun _ s4 t4 h4 _ I4 A4 => ?_)
  have r4 : RschPre aag s4 := by
    unfold archPostModifyRegisters NonDet.when at h4
    split_ifs at h4
    · exact r3.archWr (asUser_wr h4)
    · obtain rfl : s4 = s3 := (Prod.mk.inj (pure_mem h4)).2
      exact r3
  refine rr_bind (xtcr_when_false I4 A4 _) (fun _ s5 t5 h5 _ I5 A5 => ?_)
  obtain rfl : s5 = s4 := by
    unfold NonDet.when at h5
    rw [if_neg (by decide)] at h5
    exact (Prod.mk.inj (pure_mem h5)).2
  refine rr_bind (xtcr_when I5 A5 (fun _ => resched_rr I5 A5 r4)) (fun _ _ _ _ _ I6 A6 => ?_)
  exact pureRR I6 A6 _

/-- **`setTLSBase`**. -/
theorem setTLSBase_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tcb : ObjRef} (ht : aag.canRead tcb) (v : Word) (hr : RschPre aag s) :
    ERun aag l (invokeTcb (.setTLSBase tcb v) : PMonad DetExt (List Data)) s t := by
  unfold invokeTcb
  refine liftE_rr ?_
  refine rr_bind (xtcr_sanitise hI hA tcb) (fun b s1 t1 h1 _ I1 A1 => ?_)
  obtain rfl : s1 = s := xtcr_sanitise_state h1
  refine rr_bind (asUser_rr I1 A1 ht (UDet.setRegister _ _)) (fun _ s2 t2 h2 _ I2 A2 => ?_)
  have r2 : RschPre aag s2 := hr.archWr (asUser_wr h2)
  refine rr_bind (xtcr_gets I2 A2 I2.curThread) (fun cur s3 t3 h3 _ I3 A3 => ?_)
  obtain rfl : s3 = s2 := (Prod.mk.inj (show (cur, s3) = (s2.curThread, s2) from h3)).2
  refine rr_bind (xtcr_when I3 A3 (fun _ => resched_rr I3 A3 r2)) (fun _ _ _ _ _ I4 A4 => ?_)
  exact pureRR I4 A4 _

/-- The FPU owner, when there is one, is observed. -/
def FpuObs (aag : PASX L) (l : L) (σ : State DetExt) : Prop := ∀ x, σ.archState.x64CurrentFpuOwner = some x → xfr_obs aag l x

/-- **`setFlags`**. -/
theorem setFlags_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {tcb : ObjRef} (ht : aag.canRead tcb) (clear set : TcbFlags) (hf : FpuObs aag l s) (hf' : FpuObs aag l t) :
    ERun aag l (invokeTcb (.setFlags tcb clear set) : PMonad DetExt (List Data)) s t := by
  have hk : s.kheap tcb = t.kheap tcb := xcl_kheap hI hA (Or.inl ht)
  unfold invokeTcb
  refine liftE_rr ?_
  have get : ERun aag l (threadGet Tcb.tcbFlags tcb : SMonad DetExt TcbFlags) s t := fun x hx y hy => by
    obtain ⟨xa, hka, ex⟩ := threadGet_memZ hx
    obtain ⟨xb, hkb, ey⟩ := threadGet_memZ hy
    rw [hka, hkb] at hk
    obtain rfl : xa = xb := by cases hk; rfl
    rw [ex, ey]
    exact ⟨rfl, hI, hA⟩
  refine rr_bind get (fun flags s1 t1 h1 g1 I1 A1 => ?_)
  obtain rfl : s1 = s := by
    obtain ⟨_, _, e⟩ := threadGet_memZ h1
    exact (Prod.mk.inj e).2
  obtain rfl : t1 = t := by
    obtain ⟨_, _, e⟩ := threadGet_memZ g1
    exact (Prod.mk.inj e).2
  refine pureBind_rr ?_
  have set_rr : ERun aag l (Fl4Spec.setFlags tcb (flags \ clear ∪ set) : SMonad DetExt Unit) s1 t1 := fun x hx y hy => by
    obtain ⟨xa, hka, ex⟩ := threadSet_memT hx
    obtain ⟨xb, hkb, ey⟩ := threadSet_memT hy
    rw [hka, hkb] at hk
    obtain rfl : xa = xb := by cases hk; rfl
    rw [ex, ey]
    exact ⟨rfl, xca_reads_write I1 tcb _, xca_affects_write A1 tcb _⟩
  refine rr_bind set_rr (fun _ s2 t2 h2 g2 I2 A2 => ?_)
  have own : FpuObs aag l s2 ∧ FpuObs aag l t2 := by
    obtain ⟨_, _, ex⟩ := threadSet_memT h2
    obtain ⟨_, _, ey⟩ := threadSet_memT g2
    rw [(Prod.mk.inj ex).2, (Prod.mk.inj ey).2]
    exact ⟨hf, hf'⟩
  have post : ERun aag l (archPostSetFlags tcb (flags \ clear ∪ set) : SMonad DetExt Unit) s2 t2 := by
    unfold archPostSetFlags
    refine rr_bind (xtcr_gets I2 A2 I2.curThread) (fun cur s3 t3 h3 g3 I3 A3 => ?_)
    obtain rfl : s3 = s2 := (Prod.mk.inj (show (cur, s3) = (s2.curThread, s2) from h3)).2
    obtain rfl : t3 = t2 := (Prod.mk.inj (show (cur, t3) = (t2.curThread, t2) from g3)).2
    split_ifs
    · exact fun x hx y hy => xfr_rr_release (Or.inl ht) _ _ I3 A3 trivial trivial x hx y hy
    · exact xtcr_when I3 A3 (fun _ x hx y hy => xfr_rr_lazy (Or.inl ht) _ _ I3 A3 own.1 own.2 x hx y hy)
  refine rr_bind post (fun _ _ _ _ _ I4 A4 => ?_)
  exact pureRR I4 A4 _

end

end Fl4Proofs.P4
