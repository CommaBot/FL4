/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2c, `refill_unblock_check` in two runs** (l4v `refill_unblock_check_reads_respects`).

`refillUnblockCheck_rrX`: on a readable scheduling context the check respects the equivalence. It reads the context and `curTime`
(a shared input of `ReadsEquivX`), writes only the context, and may set `reprogramTimer` (not compared, as in `ConfRefillX`).
`xru_ifCond_rr`: the same under every guard of `if_cond_refill_unblock_check`, the sporadic ones included, so no
`¬ scSporadic` premise is needed by the donation branches. No [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfRefillX
import Fl4Proofs.P4.ConfSchedRelX
import Fl4Proofs.P4.ConfIpcBlockX1

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- On a context at `p` and with clock `ct`, the check rewrites the context by a deterministic relation and maybe sets the flag. -/
theorem xru_run (p : ObjRef) (ct : Time) : ∃ R : SchedContext → SchedContext → Bool → Prop,
    (∀ a b c f g, R a b f → R a c g → b = c) ∧
    ∀ (ρ : State DetExt) sc n, ρ.kheap p = some (.schedContext sc n) → ρ.curTime = ct →
      ∀ z ∈ ((refillUnblockCheck p : SMonad DetExt Unit) ρ).1,
        ∃ sc' f, R sc sc' f ∧ z.2 = { updK ρ p (.schedContext sc' n) with reprogramTimer := f || ρ.reprogramTimer } := by
  obtain ⟨RU, hRU⟩ := scEx_updateRefillHd p (fun r => { r with rTime := ct })
  obtain ⟨RL, hRL⟩ := scEx_overlapLoop p
  let c : SchedContext → Prop := fun sc => sc.scRefills ≠ [] ∧ refillReady ct (refillHd sc) = true ∧ sc.scPeriod ≠ 0
  refine ⟨fun sc sc' f => (c sc ∧ f = true ∧ ∃ sc1, RU sc () sc1 ∧ RL sc1 () sc') ∨ (¬c sc ∧ f = false ∧ sc' = sc), ?_, ?_⟩
  · rintro a b d f g (⟨ha, -, s1, r1, r2⟩ | ⟨ha, -, e1⟩) (⟨hb, -, s2, r3, r4⟩ | ⟨hb, -, e2⟩)
    · obtain ⟨-, rfl⟩ := hRU.det _ _ _ _ _ r1 r3
      exact (hRL.det _ _ _ _ _ r2 r4).2
    · exact absurd ha hb
    · exact absurd hb ha
    · exact e1.trans e2.symm
  intro ρ sc n hk hct z hz
  unfold refillUnblockCheck at hz
  obtain ⟨r1, hr1, h4⟩ := bind_mem hz
  have er1 : r1 = (decide (sc.scPeriod = 0), ρ) := by
    unfold isRoundRobin at hr1; rw [nd_bind_one (xsc_getSc hk)] at hr1; exact Set.mem_singleton_iff.mp hr1
  rw [er1] at h4
  obtain ⟨r2, hr2, h5⟩ := bind_mem h4
  obtain ⟨hr2a, hr2b⟩ := getsThe_mem' (show r2 ∈ ((NonDet.getsThe (readScRefillReady p) : SMonad DetExt Bool) ρ).1 from hr2)
  rw [readScRefillReady_eq hk] at hr2a
  by_cases hnil : sc.scRefills = []
  · rw [if_pos hnil] at hr2a; cases hr2a
  rw [if_neg hnil] at hr2a
  have er2 : r2.1 = refillReady ρ.curTime (refillHd sc) := (Option.some.inj hr2a).symm
  rw [hr2b] at h5
  dsimp only at h5
  rcases when_memS h5 with ⟨hc3, hb3⟩ | ⟨hc3, e⟩
  swap
  · refine ⟨sc, false, Or.inr ⟨fun hcc => hc3 ⟨?_, ?_⟩, rfl, rfl⟩, ?_⟩
    · rw [er2, hct]; exact hcc.2.1
    · simp; exact hcc.2.2
    · rw [e]
      show ρ = { updK ρ p (.schedContext sc n) with reprogramTimer := ρ.reprogramTimer }
      rw [updK_same hk]
  have hcsc : c sc := ⟨hnil, by rw [← hct, ← er2]; exact hc3.1, by have := hc3.2; simp at this; exact this⟩
  obtain ⟨a4, ha4, h6⟩ := bind_mem hb3
  have e4 : a4 = (ρ.curTime, ρ) := ha4
  rw [e4] at h6
  dsimp only at h6
  obtain ⟨u, hu, h7⟩ := bind_mem h6
  rw [hct] at hu
  obtain ⟨sc1, hsc1, eu⟩ := hRU.step ρ sc n hk u hu
  obtain ⟨m, hm, h8⟩ := bind_mem h7
  have em : m = ((), { u.2 with reprogramTimer := true }) := hm
  rw [em] at h8
  dsimp only at h8
  have hk1 : ({ u.2 with reprogramTimer := true } : State DetExt).kheap p = some (.schedContext sc1 n) := by rw [eu]; simp [updK]
  obtain ⟨sc2, hsc2, ez⟩ := hRL.step _ sc1 n hk1 z h8
  refine ⟨sc2, true, Or.inl ⟨hcsc, rfl, sc1, hsc1, hsc2⟩, ?_⟩
  rw [ez, eu]
  show { updK (updK ρ p (.schedContext sc1 n)) p (.schedContext sc2 n) with reprogramTimer := true } = _
  rw [updK_updK_sc]
  rfl

theorem xru_sc_of_mem {σ : State DetExt} {p : ObjRef} {z : Unit × State DetExt}
    (hz : z ∈ ((refillUnblockCheck p : SMonad DetExt Unit) σ).1) : ∃ sc n, σ.kheap p = some (.schedContext sc n) := by
  unfold refillUnblockCheck isRoundRobin at hz
  obtain ⟨a, ha, -⟩ := bind_mem hz
  obtain ⟨b, hb, -⟩ := bind_mem ha
  obtain ⟨n, hk⟩ := getSC_mem hb
  exact ⟨_, n, hk⟩

/-- The timer flag is not compared. -/
theorem xru_reprog {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (b b' : Bool) : ReadsEquivX aag { s with reprogramTimer := b } { t with reprogramTimer := b' } ∧
      AffectsEquivX aag l { s with reprogramTimer := b } { t with reprogramTimer := b' } :=
  ⟨SchedEqX.reads (SchedEqX.actUpd hI.sched s.schedulerAction t.schedulerAction b b') hI.curThread hI.schedulerAction,
    hA.actUpd s.schedulerAction t.schedulerAction b b'⟩

/-- **`refill_unblock_check` on a readable scheduling context respects the equivalence.** -/
theorem refillUnblockCheck_rrX (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {p : ObjRef} (hp : aag.canRead p) {x y : Unit × State DetExt}
    (hx : x ∈ ((refillUnblockCheck p : SMonad DetExt Unit) s).1) (hy : y ∈ ((refillUnblockCheck p : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  obtain ⟨sc, n, hs⟩ := xru_sc_of_mem hx
  have ht : t.kheap p = some (.schedContext sc n) := by
    have e : s.kheap p = t.kheap p := (hI.states _ hp).kheap p rfl
    rw [← e]; exact hs
  obtain ⟨R, det, run⟩ := xru_run p s.curTime
  obtain ⟨a, f, ha, ex⟩ := run s sc n hs rfl x hx
  obtain ⟨b, g, hb, ey⟩ := run t sc n ht hI.curTime.symm y hy
  have e := det _ _ _ _ _ ha hb
  rw [ex, ey, ← e]
  have w := xbl_write2 hI hA p (a := .schedContext a n) (b := .schedContext a n) trivial trivial fun _ => rfl
  exact xru_reprog w.1 w.2 _ _

/-- **Every guarded form of the check respects the equivalence** on a readable context (`none`: nothing happens). -/
theorem xru_ifCond_rr (aag : PASX L) (l : L) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (scOpt : Option ObjRef) (hp : ∀ p, scOpt = some p → aag.canRead p) (active asst : Option Bool)
    {x y : Unit × State DetExt} (hx : x ∈ ((ifCondRefillUnblockCheck scOpt active asst : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((ifCondRefillUnblockCheck scOpt active asst : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  cases scOpt with
  | none =>
    have ex : x = ((), s) := hx
    have ey : y = ((), t) := hy
    rw [ex, ey]; exact ⟨hI, hA⟩
  | some p =>
    have hr := hp p rfl
    unfold ifCondRefillUnblockCheck NonDet.maybeM at hx hy
    obtain ⟨a1, ha1, h1⟩ := bind_mem hx
    obtain ⟨b1, hb1, k1⟩ := bind_mem hy
    obtain ⟨n, hs⟩ := getSC_mem ha1
    have ht : t.kheap p = some (.schedContext a1.1 n) := by
      have e : s.kheap p = t.kheap p := (hI.states _ hr).kheap p rfl
      rw [← e]; exact hs
    have e1 : a1 = (a1.1, s) := by rw [xsc_getSc hs] at ha1; exact Set.mem_singleton_iff.mp ha1
    have f1 : b1 = (a1.1, t) := by rw [xsc_getSc ht] at hb1; exact Set.mem_singleton_iff.mp hb1
    rw [e1] at h1
    rw [f1] at k1
    obtain ⟨a2, ha2, h2⟩ := bind_mem h1
    obtain ⟨b2, hb2, k2⟩ := bind_mem k1
    have e2 : a2 = (s.curSc, s) := ha2
    have f2 : b2 = (t.curSc, t) := hb2
    rw [e2] at h2
    rw [f2] at k2
    dsimp only at h2 k2
    obtain ⟨a3, ha3, h3⟩ := bind_mem h2
    obtain ⟨b3, hb3, k3⟩ := bind_mem k2
    rw [pure_mem ha3] at h3
    rw [pure_mem hb3] at k3
    dsimp only at h3 k3
    have cur : (p ≠ s.curSc) ↔ (p ≠ t.curSc) := by
      refine not_congr ⟨fun e => ?_, fun e => ?_⟩
      · exact e.trans (hI.curSc (Or.inl (show aag.canRead s.curSc from e ▸ hr)))
      · exact e.trans (hI.curSc (Or.inr (show aag.canRead t.curSc from e ▸ hr))).symm
    rcases when_memS h3 with ⟨c, hb⟩ | ⟨c, e⟩ <;> rcases when_memS k3 with ⟨d, kb⟩ | ⟨d, f⟩
    · rcases when_memS hb with ⟨c', hb'⟩ | ⟨c', e⟩ <;> rcases when_memS kb with ⟨d', kb'⟩ | ⟨d', f⟩
      · exact refillUnblockCheck_rrX aag l hI hA hr hb' kb'
      · exact absurd (fun h => cur.mp (c' h)) d'
      · exact absurd (fun h => cur.mpr (d' h)) c'
      · rw [e, f]; exact ⟨hI, hA⟩
    · exact absurd ⟨c.1, fun h => cur.mp (c.2 h)⟩ d
    · exact absurd ⟨d.1, fun h => cur.mpr (d.2 h)⟩ c
    · rw [e, f]; exact ⟨hI, hA⟩

end

end Fl4Proofs.P4
