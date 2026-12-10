/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1c, the CNode invocations** (l4v `invoke_cnode_reads_respects`, for the insert / move / rotate arms;
delete / revoke / `cancelBadgedSends` belong to X-C1d).

`CnodeRR` is the observation side of the arm: the slots are observed (`canRead`) and share a label. The CDT-parent facts `capInsert_rr` /
`capMove_rr` / `capSwap_rr` need come from `CdtLab` of both states; `rotate` moves twice, so `CdtLab` is carried across the first `capMove`
(`capMove_lab`). No premises. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfCsMoveX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-! ### `CdtLab` survives `capMove` -/

theorem cdtMove_lab {aag : PASX L} {c : Cdt} {src dest : CslotPtr} (hc : ∀ x p, c x = some p → aag.objAbs p.1 = aag.objAbs x.1)
    (hl : aag.objAbs src.1 = aag.objAbs dest.1) : ∀ x p, cdtMoveF c src dest x = some p → aag.objAbs p.1 = aag.objAbs x.1 := by
  intro x p h
  by_cases hxs : x = src
  · rw [hxs] at h
    simp [cdtMoveF, mvC] at h
  by_cases hxd : x = dest
  · have m2 : mvC c src dest x = c src := by
      rw [hxd]; simp [mvC, Function.update_apply, show dest ≠ src from hxd ▸ hxs]
    unfold cdtMoveF at h
    rw [m2] at h
    by_cases hq : c src = some src
    · rw [if_pos hq] at h
      rw [← Option.some.inj h, hxd]
    · rw [if_neg hq] at h
      rw [hxd, ← hl]
      exact hc src p h
  · have m1 : mvC c src dest x = c x := by simp [mvC, Function.update_apply, hxs, hxd]
    unfold cdtMoveF at h
    rw [m1] at h
    by_cases hq : c x = some src
    · rw [if_pos hq] at h
      rw [← Option.some.inj h, ← hl]
      exact hc x src hq
    · rw [if_neg hq] at h
      exact hc x p h

theorem capMove_lab {aag : PASX L} {σ : State DetExt} {newCap : Cap} {src dest : CslotPtr} {x : Unit × State DetExt}
    (h : x ∈ ((capMove newCap src dest : SMonad DetExt Unit) σ).1) (hL : CdtLab aag σ) (hl : aag.objAbs src.1 = aag.objAbs dest.1) :
    CdtLab aag x.2 := by
  obtain ⟨s1, s2, h1, h2, ex⟩ := capMove_run h
  have e1 : s2.cdt = σ.cdt := (setCap_cdt' h2).trans (setCap_cdt' h1)
  rw [ex]
  intro r p hp
  exact cdtMove_lab (c := s2.cdt) (by rw [e1]; exact hL) hl r p hp

/-! ### The invocation -/

inductive CnodeRR (aag : PASX L) : CnodeInvocation → Prop where
  | insert (cap : Cap) (src dest : CslotPtr) : aag.canRead src.1 → aag.canRead dest.1 → aag.objAbs src.1 = aag.objAbs dest.1 →
      CnodeRR aag (.insertCall cap src dest)
  | move (cap : Cap) (src dest : CslotPtr) : aag.canRead src.1 → aag.canRead dest.1 → aag.objAbs src.1 = aag.objAbs dest.1 →
      CnodeRR aag (.moveCall cap src dest)
  | rotate (cap1 cap2 : Cap) (s1 s2 s3 : CslotPtr) : aag.canRead s1.1 → aag.canRead s2.1 → aag.canRead s3.1 →
      aag.objAbs s1.1 = aag.objAbs s2.1 → aag.objAbs s2.1 = aag.objAbs s3.1 → CnodeRR aag (.rotateCall cap1 cap2 s1 s2 s3)

theorem invokeCnode_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hLs : CdtLab aag s) (hLt : CdtLab aag t) {i : CnodeInvocation} (hr : CnodeRR aag i)
    {x y : Except Unit Unit × State DetExt} (hx : x ∈ ((invokeCnode i : PMonad DetExt Unit) s).1)
    (hy : y ∈ ((invokeCnode i : PMonad DetExt Unit) t).1) :
    x.1 = y.1 ∧ ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  have fin : ∀ {a b : Unit} {s' t' : State DetExt}, ReadsEquivX aag s' t' → AffectsEquivX aag l s' t' →
      (Except.ok a : Except Unit Unit) = Except.ok b ∧ ReadsEquivX aag s' t' ∧ AffectsEquivX aag l s' t' :=
    fun {a b} _ _ hI' hA' => ⟨congrArg _ (Subsingleton.elim a b), hI', hA'⟩
  cases hr with
  | insert cap src dest h1 h2 hl =>
    unfold invokeCnode withoutPreemption at hx hy
    obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
    obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
    obtain ⟨-, hI', hA'⟩ := capInsert_rr hI hA cap h1 h2 hl (hLs.parent _) (hLs.parent _) (hLt.parent _) (hLt.parent _) ha hb
    exact fin hI' hA'
  | move cap src dest h1 h2 hl =>
    unfold invokeCnode withoutPreemption at hx hy
    obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
    obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
    obtain ⟨-, hI', hA'⟩ := capMove_rr hI hA cap h1 h2 hl (hLs.parent _) (hLs.parent _) (hLt.parent _) (hLt.parent _) ha hb
    exact fin hI' hA'
  | rotate cap1 cap2 s1 s2 s3 h1 h2 h3 hl12 hl23 =>
    unfold invokeCnode withoutPreemption at hx hy
    obtain ⟨a, s', ha, rfl⟩ := liftE_mem hx
    obtain ⟨b, t', hb, rfl⟩ := liftE_mem hy
    by_cases h13 : s1 = s3
    · rw [if_pos h13] at ha hb
      obtain ⟨-, hI', hA'⟩ := capSwap_rr hI hA cap1 cap2 h1 h2 hl12 (hLs.parent _) (hLs.parent _) (hLt.parent _) (hLt.parent _) ha hb
      exact fin hI' hA'
    · rw [if_neg h13] at ha hb
      obtain ⟨⟨u1, m1⟩, hm1, hm2⟩ := bind_mem ha
      obtain ⟨⟨v1, n1⟩, gn1, gn2⟩ := bind_mem hb
      obtain ⟨-, hI1, hA1⟩ := capMove_rr hI hA cap2 h2 h3 hl23 (hLs.parent _) (hLs.parent _) (hLt.parent _) (hLt.parent _) hm1 gn1
      have lm := capMove_lab hm1 hLs hl23
      have ln := capMove_lab gn1 hLt hl23
      obtain ⟨-, hI2, hA2⟩ := capMove_rr hI1 hA1 cap1 h1 h2 hl12 (lm.parent _) (lm.parent _) (ln.parent _) (ln.parent _) hm2 gn2
      exact fin hI2 hA2

/-! ### `deriveCap` -/

theorem whenE_throw_err {P : Prop} [Decidable P] {σ : State DetExt} {e e' : SyscallError} {s' : State DetExt}
    (h : (Except.error e', s') ∈ ((NonDetE.whenE P (NonDetE.throwError e) : NonDetE (State DetExt) SyscallError Unit) σ).1) :
    P ∧ e' = e ∧ s' = σ := by
  unfold NonDetE.whenE at h
  by_cases hP : P
  · rw [if_pos hP] at h
    have := throwE_mem h
    simp at this
    exact ⟨hP, this⟩
  · rw [if_neg hP] at h
    have := returnOkE_mem h
    simp at this

theorem archDeriveCap_det (a : ArchCap) : ∃ r : Except SyscallError Cap, ∀ (σ : State DetExt) (x : Except SyscallError Cap × State DetExt),
    x ∈ ((archDeriveCap a : SEMonad DetExt Cap) σ).1 → x = (r, σ) := by
  cases a <;> (try rename_i md; cases md) <;>
  first
  | exact ⟨_, fun σ x h => by unfold archDeriveCap at h; exact returnOkE_mem h⟩
  | exact ⟨_, fun σ x h => by unfold archDeriveCap at h; exact throwE_mem h⟩

theorem deriveCap_det (slot : CslotPtr) (cap : Cap) : ∃ r : Prop → Except SyscallError Cap, ∀ (σ : State DetExt)
    (x : Except SyscallError Cap × State DetExt), x ∈ ((deriveCap slot cap : SEMonad DetExt Cap) σ).1 →
    x = (r (∃ c, σ.cdt c = some slot), σ) := by
  cases cap with
  | archObjectCap a =>
    obtain ⟨r, hr⟩ := archDeriveCap_det a
    exact ⟨fun _ => r, fun σ x h => by unfold deriveCap at h; exact hr σ x h⟩
  | untypedCap d p b f =>
    refine ⟨fun hc => open Classical in if hc then Except.error .revokeFirst else Except.ok (.untypedCap d p b f), fun σ x h => ?_⟩
    unfold deriveCap ensureNoChildren at h
    simp only at h
    rcases bindE_mem h with ⟨a1, s1, h1, h2⟩ | ⟨e, s1, h1, h2⟩
    · rcases bindE_mem h1 with ⟨a2, s2, h2', h3⟩ | ⟨e, s2, h2', h3⟩
      · obtain ⟨a3, s3, h3', e3⟩ := liftE_mem h2'
        have e4 : (a3, s3) = (σ.cdt, σ) := h3'
        have e5 : (Except.ok a2, s2) = (Except.ok a3, s3) := e3
        simp at e4 e5
        obtain ⟨rfl, rfl⟩ := e4
        obtain ⟨rfl, rfl⟩ := e5
        obtain ⟨hn, e6⟩ := whenE_throw_ok h3
        subst e6
        rw [returnOkE_mem h2]
        simp [hn]
      · simp at h3
    · rcases bindE_mem h1 with ⟨a2, s2, h2', h3⟩ | ⟨e', s2, h2', h3⟩
      · obtain ⟨a3, s3, h3', e3⟩ := liftE_mem h2'
        have e4 : (a3, s3) = (σ.cdt, σ) := h3'
        have e5 : (Except.ok a2, s2) = (Except.ok a3, s3) := e3
        simp at e4 e5
        obtain ⟨rfl, rfl⟩ := e4
        obtain ⟨rfl, rfl⟩ := e5
        obtain ⟨hp, he, hs⟩ := whenE_throw_err h3
        rw [h2, he, hs]
        simp [hp]
      · obtain ⟨a3, s3, h3', e3⟩ := liftE_mem h2'
        simp at e3
  | zombie p b n => exact ⟨fun _ => Except.ok .nullCap, fun σ x h => by unfold deriveCap at h; exact returnOkE_mem h⟩
  | irqControlCap => exact ⟨fun _ => Except.ok .nullCap, fun σ x h => by unfold deriveCap at h; exact returnOkE_mem h⟩
  | _ => exact ⟨fun _ => Except.ok _, fun σ x h => by unfold deriveCap at h; exact returnOkE_mem h⟩

/-- `deriveCap` from an observed slot: same result in both runs, no state change. -/
theorem deriveCap_rr {aag : PASX L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hLs : CdtLab aag s) (hLt : CdtLab aag t)
    {slot : CslotPtr} (hsl : aag.canRead slot.1) (cap : Cap) {x y : Except SyscallError Cap × State DetExt}
    (hx : x ∈ ((deriveCap slot cap : SEMonad DetExt Cap) s).1) (hy : y ∈ ((deriveCap slot cap : SEMonad DetExt Cap) t).1) :
    x.1 = y.1 ∧ x.2 = s ∧ y.2 = t := by
  obtain ⟨r, hr⟩ := deriveCap_det slot cap
  have ex := hr s x hx
  have ey := hr t y hy
  have hc : (∃ c, s.cdt c = some slot) ↔ (∃ c, t.cdt c = some slot) := by
    have key : ∀ {u v : State DetExt}, CdtLab aag u → (∀ c : CslotPtr, aag.canRead c.1 → u.cdt c = v.cdt c) →
        (∃ c, u.cdt c = some slot) → ∃ c, v.cdt c = some slot := by
      rintro u v hu hq ⟨c, hc⟩
      have hl : aag.objAbs slot.1 = aag.objAbs c.1 := (hu c slot hc)
      have hcr : aag.canRead c.1 := by
        show SubjectReads aag.policy aag.subject (aag.objAbs c.1)
        rw [← hl]; exact hsl
      exact ⟨c, by rw [← hq c hcr]; exact hc⟩
    exact ⟨key hLs (fun c hc => (hI.states (aag.objAbs c.1) hc).cdt c rfl),
           key hLt (fun c hc => ((hI.states (aag.objAbs c.1) hc).cdt c rfl).symm)⟩
  rw [ex, ey, propext hc]
  exact ⟨rfl, rfl, rfl⟩

end

end Fl4Proofs.P4
