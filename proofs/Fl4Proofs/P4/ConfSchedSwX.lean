/-
P4 x86_64 confidentiality **X-C1, `switchSchedContext` and `scAndTimer` in two runs** (A64 `ConfSchedSc` port, `sw_rr`/`scAndTimer_rr`).
The context change sets `reprogramTimer`, runs the constant-bandwidth unblock check (`ConfRefillX`: readable context, same deterministic update; silent context, invisible),
`commitTime` runs `when` the flag (`commit_rrX`), then `curSc := scp`. `setNextInterrupt` and the flag reset change only unobserved fields (`ConfSchedCtxX`).
Named premises ([S], as the A64 ruling): `hflag` (the MCS accounting channel: `reprogramTimer ∨ scp ≠ curSc` agrees in both runs), `hct`, `hcl`. [P] `X86HwP` only through `setDeadline`.
-/
import Fl4Proofs.P4.ConfSchedSw1X

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A run of a monad that changes only unobserved machine fields, then any flag value, is `SchedEqX`/`AffectsEquivX` to its start. -/
theorem McK.self {α : Type} {m : SMonad DetExt α} (hm : McK m) (aag : PASX L) (l : L) {ρ : State DetExt} {y : α × State DetExt}
    (hy : y ∈ (m ρ).1) (b : Bool) :
    SchedEqX aag ρ { y.2 with reprogramTimer := b } ∧ AffectsEquivX aag l ρ { y.2 with reprogramTimer := b } := by
  obtain ⟨ex, k, f1, f2⟩ := hm ρ y hy
  generalize y.2 = w at ex k f1 f2 ⊢
  generalize w.machineState = ms at ex k f1 f2
  subst ex
  have kid : XcbMKeep ρ.machineState ρ.machineState := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hF : XcbFpuStep ρ.machineState ρ.machineState ρ.machineState ms := fun _ _ => ⟨f1.symm, f2.symm⟩
  have h1 : SchedEqX aag ρ { ρ with machineState := ms } := fun c a =>
    xcb_reads_machine (ReadsEquivX.refl aag (setCAX ρ c a)) kid k hF
  have h2 : AffectsEquivX aag l ρ { ρ with machineState := ms } := fun hc =>
    xcb_states_machine (AffectsEquivX.refl aag l ρ hc) kid k hF
  exact ⟨h1.updF ρ.reprogramTimer b (c := ρ.consumedTime) (c' := ρ.consumedTime) rfl (cs := ρ.curSc) (cs' := ρ.curSc) (fun _ => rfl),
    h2.updF ρ.reprogramTimer b ρ.consumedTime ρ.consumedTime ρ.curSc ρ.curSc⟩


/-- **`switchSchedContext`, one run** (any context `scp`; the unblock check is `ConfRefill`): the context change sets the flag, `commitTime` runs `when` the flag, then `curSc := scp`. -/
theorem sw_out {σ : State DetExt} {xt : Tcb} {scp : ObjRef} (hk : σ.kheap σ.curThread = some (.tcb xt)) (hsp : xt.tcbSchedContext = some scp)
    {x : Unit × State DetExt} (hx : x ∈ ((switchSchedContext : SMonad DetExt Unit) σ).1) :
    (∃ sc n, σ.kheap σ.curSc = some (.schedContext sc n)) ∧ ∃ ρ, Sw1 σ scp ρ ∧
      ∃ z ∈ ((if ρ.reprogramTimer = true then commitTime else NonDet.pure ()) ρ : Set (Unit × State DetExt) × Prop).1,
        x.2 = { z.2 with curSc := scp } := by
  unfold switchSchedContext at hx
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (σ.curSc, σ) := hy1
  rw [e1] at h1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 : y2 = (σ.curThread, σ) := hy2
  rw [e2] at h2
  dsimp only at h2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  obtain ⟨x3, hk3, e3⟩ := threadGet_memZ hy3
  have hx3 : x3 = xt := KernelObject.tcb.inj (Option.some.inj (hk3.symm.trans hk))
  subst hx3
  rw [e3, hsp] at h3
  dsimp only at h3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  obtain ⟨hv4, hs4⟩ := assertOpt_memZ hy4
  have e4 : y4 = (scp, σ) := Prod.ext (Option.some.inj hv4).symm hs4
  rw [e4] at h4
  dsimp only at h4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  obtain ⟨n5, hkc⟩ := getSC_mem hy5
  have hs5 : y5.2 = σ := pres_getSC _ σ y5 hy5
  rw [hs5] at h5
  refine ⟨⟨_, n5, hkc⟩, ?_⟩
  obtain ⟨y6, hy6, h6⟩ := bind_mem h5
  have e6 : Sw1 σ scp y6.2 := by
    rcases when_memS hy6 with ⟨hc, hb⟩ | ⟨hc, e⟩
    · obtain ⟨m1, hm1, hm2⟩ := bind_mem hb
      have em1 : m1 = ((), { σ with reprogramTimer := true }) := hm1
      rw [em1] at hm2
      exact Or.inr ⟨hc, y6, hm2, rfl⟩
    · exact Or.inl ⟨not_not.1 hc, by rw [e]⟩
  obtain ⟨y7, hy7, h7⟩ := bind_mem h6
  have e7 : y7 = (y6.2.reprogramTimer, y6.2) := hy7
  rw [e7] at h7
  dsimp only at h7
  obtain ⟨y8, hy8, h8⟩ := bind_mem h7
  have ex : x = ((), { y8.2 with curSc := scp }) := h8
  exact ⟨y6.2, e6, y8, hy8, by rw [ex]⟩

/-- **The first conditional in two runs**: a readable context gets the same deterministic update (`ubR`), a silent one is invisible. -/
theorem sw1_eq (aag : PASX L) (l : L) {s t ρ1 ρ2 : State DetExt} {scp scp' : ObjRef} (hct : s.curTime = t.curTime)
    (h5 : SchedEqX aag (sw5 s scp) (sw5 t scp') ∧ AffectsEquivX aag l (sw5 s scp) (sw5 t scp'))
    (hrd : (aag.canRead scp ∧ scp = scp' ∧ (scp ≠ s.curSc ↔ scp' ≠ t.curSc)) ∨ (SilentX aag l scp ∧ SilentX aag l scp'))
    (k1 : ∃ sc n, s.kheap scp = some (.schedContext sc n)) (k2 : ∃ sc n, t.kheap scp' = some (.schedContext sc n))
    (h1 : Sw1 s scp ρ1) (h2 : Sw1 t scp' ρ2) : SchedEqX aag ρ1 ρ2 ∧ AffectsEquivX aag l ρ1 ρ2 := by
  obtain ⟨sc1, n1, sc1', hk1, e1, hR1, hE1⟩ := sw1_form h1 k1
  obtain ⟨sc2, n2, sc2', hk2, e2, hR2, hE2⟩ := sw1_form h2 k2
  have hb1 : (sw5 s scp).kheap scp = some (.schedContext sc1 n1) := by rw [(sw5_frame s scp).2.2.2]; exact hk1
  have hb2 : (sw5 t scp').kheap scp' = some (.schedContext sc2 n2) := by rw [(sw5_frame t scp').2.2.2]; exact hk2
  have hx : ((), updK (sw5 s scp) scp (.schedContext sc1' n1)) ∈ ((updateSchedContext scp (fun _ => sc1') : SMonad DetExt Unit) (sw5 s scp)).1 := by
    rw [xsc_updSc _ hb1]; exact Set.mem_singleton _
  have hy : ((), updK (sw5 t scp') scp' (.schedContext sc2' n2)) ∈ ((updateSchedContext scp' (fun _ => sc2') : SMonad DetExt Unit) (sw5 t scp')).1 := by
    rw [xsc_updSc _ hb2]; exact Set.mem_singleton _
  rw [e1, e2]
  rcases hrd with ⟨hr, rfl, hiff⟩ | ⟨hs1, hs2⟩
  · have hkk := kheap_eq_schedX h5.1 hr
    rw [hb1, hb2] at hkk
    obtain ⟨rfl, rfl⟩ : sc1 = sc2 ∧ n1 = n2 := by cases hkk; exact ⟨rfl, rfl⟩
    have : sc1' = sc2' := by
      by_cases hne : scp ≠ s.curSc
      · exact ubR_det scp s.curTime _ _ _ (hR1 hne) (by rw [hct]; exact hR2 (hiff.1 hne))
      · have hne2 : ¬ scp ≠ t.curSc := fun h => hne (hiff.2 h)
        rw [hE1 (not_not.1 hne), hE2 (not_not.1 hne2)]
    subst this
    obtain ⟨o, -, ex, ey, hS', hA'⟩ := (ScEx.update scp (fun _ => sc1')).schedX aag l h5.1 h5.2 hr ⟨_, _, hb1⟩ hx hy
    exact ⟨hS', hA'⟩
  · obtain ⟨o1, ex1, a1, b1⟩ := (ScEx.update scp (fun _ => sc1')).silentX aag l hs1 ⟨_, _, hb1⟩ hx
    obtain ⟨o2, ex2, a2, b2⟩ := (ScEx.update scp' (fun _ => sc2')).silentX aag l hs2 ⟨_, _, hb2⟩ hy
    exact ⟨(a1.symm.trans h5.1).trans a2, (b1.symm.trans h5.2).trans b2⟩

/-- **`switchSchedContext` in two runs.** Premises ([S] and named): the flag
`reprogramTimer ∨ scp ≠ curSc` is the same in both runs (the accounting channel above); `hct`: the current thread and its context are the same readable ones, or all silent;
`hcl`: the current context is the same readable one, or silent in both. -/
theorem sw_rr (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t) {xs xt : Tcb} {scp scp' : ObjRef}
    (hks : s.kheap s.curThread = some (.tcb xs)) (hkt : t.kheap t.curThread = some (.tcb xt))
    (hps : xs.tcbSchedContext = some scp) (hpt : xt.tcbSchedContext = some scp')
    (hct : (s.curThread = t.curThread ∧ aag.canRead s.curThread ∧ aag.canRead scp) ∨
      (SilentX aag l s.curThread ∧ SilentX aag l t.curThread ∧ SilentX aag l scp ∧ SilentX aag l scp'))
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (SilentX aag l s.curSc ∧ SilentX aag l t.curSc))
    (hflag : (s.reprogramTimer = true ∨ scp ≠ s.curSc) ↔ (t.reprogramTimer = true ∨ scp' ≠ t.curSc))
    {x y : Unit × State DetExt} (hx : x ∈ ((switchSchedContext : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((switchSchedContext : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.curThread = s.curThread ∧ y.2.curThread = t.curThread ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction := by
  obtain ⟨hsx, ρ1, hρ1, z1, hz1, ex⟩ := sw_out hks hps hx
  obtain ⟨hst, ρ2, hρ2, z2, hz2, ey⟩ := sw_out hkt hpt hy
  have hc : s.consumedTime = t.consumedTime := (hS 0 .resumeCurThread).consumedTime
  have hcs : (SubjectReads aag.policy aag.subject (aag.objAbs scp) ∨ SubjectReads aag.policy aag.subject (aag.objAbs scp')) → scp = scp' := by
    rcases hct with ⟨hc0, hrd, -⟩ | ⟨-, -, hs1, hs2⟩
    · have e := kheap_eq_schedX hS hrd
      rw [← hc0] at hkt
      rw [hks, hkt] at e
      have hxx : xs = xt := KernelObject.tcb.inj (Option.some.inj e)
      subst hxx
      rw [hps] at hpt
      exact fun _ => Option.some.inj hpt
    · exact fun h => h.elim (fun h => absurd h hs1.1) (fun h => absurd h hs2.1)
  have h5 : SchedEqX aag (sw5 s scp) (sw5 t scp') ∧ AffectsEquivX aag l (sw5 s scp) (sw5 t scp') := by
    rw [sw5_eq s scp, sw5_eq t scp']
    exact ⟨hS.updF _ _ hc (hS 0 .resumeCurThread).curSc, hA.updF _ _ _ _ _ _⟩
  have fin : ∀ z1 z2 : Unit × State DetExt, SchedEqX aag z1.2 z2.2 → AffectsEquivX aag l z1.2 z2.2 →
      SchedEqX aag { z1.2 with curSc := scp } { z2.2 with curSc := scp' } ∧ AffectsEquivX aag l { z1.2 with curSc := scp } { z2.2 with curSc := scp' } :=
    fun z1 z2 h3 h4 => ⟨h3.updF z1.2.reprogramTimer z2.2.reprogramTimer (c := z1.2.consumedTime) (c' := z2.2.consumedTime)
        (h3 0 .resumeCurThread).consumedTime hcs,
      h4.updF z1.2.reprogramTimer z2.2.reprogramTimer _ _ scp scp'⟩
  have hk1 := sw1_ex hρ1 hsx
  have hk2 := sw1_ex hρ2 hst
  have hrd : (aag.canRead scp ∧ scp = scp' ∧ (scp ≠ s.curSc ↔ scp' ≠ t.curSc)) ∨ (SilentX aag l scp ∧ SilentX aag l scp') := by
    rcases hct with ⟨-, -, hr2⟩ | ⟨-, -, hs1, hs2⟩
    · have hsc := hcs (Or.inl hr2)
      refine Or.inl ⟨hr2, hsc, ?_⟩
      subst hsc
      rcases hcl with ⟨-, he⟩ | ⟨hs1, ht1⟩
      · rw [he]
      · exact ⟨fun _ h => ht1.1 (h ▸ hr2), fun _ h => hs1.1 (h ▸ hr2)⟩
    · exact Or.inr ⟨hs1, hs2⟩
  have hct' : s.curTime = t.curTime := (hS 0 .resumeCurThread).curTime
  obtain ⟨hS1, hA1⟩ := sw1_eq aag l hct' h5 hrd hk1 hk2 hρ1 hρ2
  obtain ⟨fc1, fa1, fcs1, frp1, fk1⟩ := sw1_frame hρ1 hk1 hsx
  obtain ⟨fc2, fa2, fcs2, frp2, fk2⟩ := sw1_frame hρ2 hk2 hst
  by_cases hf : ρ1.reprogramTimer = true
  · have hf' : ρ2.reprogramTimer = true := frp2.2 (hflag.1 (frp1.1 hf))
    rw [if_pos hf] at hz1
    rw [if_pos hf'] at hz2
    have hcl' : (aag.canRead ρ1.curSc ∧ ρ1.curSc = ρ2.curSc) ∨ (SilentX aag l ρ1.curSc ∧ SilentX aag l ρ2.curSc) := by
      rw [fcs1, fcs2]; exact hcl
    obtain ⟨o, o', e1, e2, h3, h4⟩ := commit_rrX aag l hS1 hA1 hcl' fk1 fk2 hz1 hz2
    obtain ⟨g1, g2⟩ := fin z1 z2 h3 h4
    rw [ex, ey]
    refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact fc1
    · rw [e2]; exact fc2
    · rw [e1]; exact fa1
    · rw [e2]; exact fa2
  · have hf' : ¬ ρ2.reprogramTimer = true := fun h => hf (frp1.2 (hflag.2 (frp2.1 h)))
    rw [if_neg hf] at hz1
    rw [if_neg hf'] at hz2
    have e1 : z1 = ((), ρ1) := pure_mem hz1
    have e2 : z2 = ((), ρ2) := pure_mem hz2
    obtain ⟨g1, g2⟩ := fin z1 z2 (by rw [e1, e2]; exact hS1) (by rw [e1, e2]; exact hA1)
    rw [ex, ey]
    refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact fc1
    · rw [e2]; exact fc2
    · rw [e1]; exact fa1
    · rw [e2]; exact fa2

/-- The end of `scAndTimer`: `setNextInterrupt` and the flag reset change only unobserved fields. -/
theorem tail_self [X86HwP] (aag : PASX L) (l : L) (ρ : State DetExt) {z : Unit × State DetExt}
    (hz : z ∈ (((NonDet.gets fun s : State DetExt => s.reprogramTimer) >>= fun reprogram =>
      NonDet.when reprogram (setNextInterrupt >>= fun _ => NonDet.modify fun s : State DetExt => { s with reprogramTimer := false }) :
      SMonad DetExt Unit) ρ).1) :
    SchedEqX aag ρ z.2 ∧ AffectsEquivX aag l ρ z.2 ∧ z.2.curThread = ρ.curThread ∧ z.2.schedulerAction = ρ.schedulerAction := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hz
  have e1 : y1 = (ρ.reprogramTimer, ρ) := hy1
  rw [e1] at h1
  dsimp only at h1
  rcases when_memS h1 with ⟨hc, hb⟩ | ⟨hc, e⟩
  · obtain ⟨y2, hy2, h2⟩ := bind_mem hb
    obtain ⟨a, b⟩ := setNextInterrupt_mk.self aag l hy2 false
    have ex := (setNextInterrupt_mk ρ y2 hy2).1
    have c1 := congrArg (fun σ : State DetExt => σ.curThread) ex
    have c2 := congrArg (fun σ : State DetExt => σ.schedulerAction) ex
    have ez : z = ((), { y2.2 with reprogramTimer := false }) := h2
    rw [ez]
    exact ⟨a, b, c1, c2⟩
  · rw [e]
    exact ⟨SchedEqX.refl _ _, AffectsEquivX.refl _ _ _, rfl, rfl⟩

/-- **`scAndTimer` in two runs** (premises as `sw_rr`). -/
theorem scAndTimer_rr [X86HwP] (aag : PASX L) (l : L) {s t : State DetExt} (hS : SchedEqX aag s t) (hA : AffectsEquivX aag l s t) {xs xt : Tcb} {scp scp' : ObjRef}
    (hks : s.kheap s.curThread = some (.tcb xs)) (hkt : t.kheap t.curThread = some (.tcb xt))
    (hps : xs.tcbSchedContext = some scp) (hpt : xt.tcbSchedContext = some scp')
    (hct : (s.curThread = t.curThread ∧ aag.canRead s.curThread ∧ aag.canRead scp) ∨
      (SilentX aag l s.curThread ∧ SilentX aag l t.curThread ∧ SilentX aag l scp ∧ SilentX aag l scp'))
    (hcl : (aag.canRead s.curSc ∧ s.curSc = t.curSc) ∨ (SilentX aag l s.curSc ∧ SilentX aag l t.curSc))
    (hflag : (s.reprogramTimer = true ∨ scp ≠ s.curSc) ↔ (t.reprogramTimer = true ∨ scp' ≠ t.curSc))
    {x y : Unit × State DetExt} (hx : x ∈ ((scAndTimer : SMonad DetExt Unit) s).1) (hy : y ∈ ((scAndTimer : SMonad DetExt Unit) t).1) :
    SchedEqX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.curThread = s.curThread ∧ y.2.curThread = t.curThread ∧
      x.2.schedulerAction = s.schedulerAction ∧ y.2.schedulerAction = t.schedulerAction := by
  unfold scAndTimer at hx hy
  obtain ⟨a, ha, h1⟩ := bind_mem hx
  obtain ⟨b, hb, g1⟩ := bind_mem hy
  obtain ⟨h5, h6, hc1, hc2, ha1, ha2⟩ := sw_rr aag l hS hA hks hkt hps hpt hct hcl hflag ha hb
  obtain ⟨e1, f1, c1, s1⟩ := tail_self aag l a.2 h1
  obtain ⟨e2, f2, c2, s2⟩ := tail_self aag l b.2 g1
  exact ⟨(e1.symm.trans h5).trans e2, (f1.symm.trans h6).trans f2, by rw [c1, hc1], by rw [c2, hc2], by rw [s1, ha1], by rw [s2, ha2]⟩

end
end Fl4Proofs.P4
