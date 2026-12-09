/-
P4 (DESIGN.md §9), confidentiality **C9-SC, `ConfScYtBridge`**: `YtPre` of the state after `completeYieldTo` follows from `YtPre` of the entry state.

`ytPre_cyS`: the consumed update, the reply to `yf` and the two writes that cut the yield link keep every fact `YtPre` reads (the context's thread and refills, each TCB's context, the current thread,
the clock, the scheduler action). So the pending-yield-from case of `YtAll` needs no premise on the computed state `cyS`: `ytAll_of_entry`. `yt_bridge_witness` instantiates it on `yS true` (`ConfWitInvSc`).
Entry premises that remain: `YtPre` (readability, refill ready and sufficient, `NoSwitch`), `YfPre`, and `yf` being the subject's. No [J]/[W], no hook.
-/
import Fl4ProofsA64.P4.ConfWitInvSc

namespace Fl4ProofsA64.P4
open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3
open Classical
noncomputable section
variable {L : Type}

theorem cy_kheap_other (σ : State DetExt) {sc yf p : ObjRef} (c : SchedContext) (m : Nat) (x : Tcb) (h1 : p ≠ sc) (h2 : p ≠ yf) :
    (cyS σ sc yf c m x).kheap p = σ.kheap p := by
  simp only [cyS, cyR, rfkS, mrStateD, setUmD, updK, Function.update_apply]
  split_ifs <;> first | rfl | exact absurd (by assumption) h1 | exact absurd (by assumption) h2

/-- Every TCB is still a TCB, with the same scheduling context. -/
theorem cy_tcb {σ : State DetExt} {sc yf p : ObjRef} {c : SchedContext} {m : Nat} {x z : Tcb} (hs : σ.kheap sc = some (.schedContext c m))
    (hk : σ.kheap yf = some (.tcb x)) (hp : σ.kheap p = some (.tcb z)) :
    ∃ z', (cyS σ sc yf c m x).kheap p = some (.tcb z') ∧ z'.tcbSchedContext = z.tcbSchedContext := by
  have h1 : p ≠ sc := fun e => by rw [e, hs] at hp; cases hp
  by_cases h2 : p = yf
  · subst h2
    obtain rfl : x = z := by rw [hk] at hp; cases hp; rfl
    refine ⟨tcbYieldToUpdate (fun _ => none) (cyX x (wordsFromTime (consV c).1)), ?_, rfl⟩
    unfold cyS; rw [updK_kheap, Function.update_self]
  · exact ⟨z, (cy_kheap_other σ c m x h1 h2).trans hp, rfl⟩

/-- **`YtPre` survives `completeYieldTo`.** -/
theorem ytPre_cyS {aag : PASA L} {σ : State DetExt} {sc yf : ObjRef} {c : SchedContext} {m : Nat} {x : Tcb} (h : YtPre aag sc σ)
    (hs : σ.kheap sc = some (.schedContext c m)) (hk : σ.kheap yf = some (.tcb x)) : YtPre aag sc (cyS σ sc yf c m x) := by
  obtain ⟨c0, m0, t, xt, xc, h9, htc, hkt, hkc, hrt, hrs, hrc, hne, hq, hrf, hr1, hr2⟩ := h
  obtain ⟨rfl, rfl⟩ : c0 = c ∧ m0 = m := by rw [hs] at h9; cases h9; exact ⟨rfl, rfl⟩
  have ny : sc ≠ yf := fun e => by rw [← e, hs] at hk; cases hk
  have ks : (cyS σ sc yf c0 m0 x).kheap sc = some (.schedContext (scYieldFromUpdate (fun _ => none) (cyC c0)) m0) := by
    unfold cyS; rw [updK_kheap, Function.update_of_ne ny, updK_kheap, Function.update_self]
  obtain ⟨xt', kt, et⟩ := cy_tcb hs hk hkt
  obtain ⟨xc', kc, -⟩ := cy_tcb hs hk hkc
  exact ⟨_, m0, t, xt', xc', ks, htc, kt, kc, hrt, fun p e => hrs p (et ▸ e), hrc, hne, hq, hrf, hr1, hr2⟩

/-- **The pending-yield-from case of `YtAll`, from the entry state.** -/
theorem ytAll_of_entry {aag : PASA L} {σ : State DetExt} {sc yf : ObjRef} (hown : aag.objAbs yf = aag.subject) (hf : YfPre sc yf σ)
    (h : YtPre aag sc σ) : YtAll aag sc σ :=
  Or.inr ⟨yf, hown, hf, fun _ _ _ hs hk => ytPre_cyS h hs hk⟩

/-- The entry premises hold together on `yS true`, where `1` has a pending yield to `9`. -/
theorem yt_bridge_witness (o : Notification) :
    wAagS.objAbs 1 = wAagS.subject ∧ YfPre 9 1 (yS true o) ∧ YtPre wAagS 9 (yS true o) ∧ YtAll wAagS 9 (yS true o) := by
  have own : wAagS.objAbs 1 = wAagS.subject := y_lo (Or.inl rfl)
  have yf : YfPre 9 1 (yS true o) := ⟨y9 true, 0, y1 true, yS_k9 true o, rfl, yS_k1 true o, rfl, fun p e => by
    simp [ipcBufOfA, y1, tLo, tcbF, defaultTcb] at e⟩
  have st : YSt (yS true o) (y9 true) (y1 true) := ⟨yS_k9 true o, yS_k2 true o, yS_k1 true o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨own, yf, y_ytPre st, ytAll_of_entry own yf (y_ytPre st)⟩


end
end Fl4ProofsA64.P4
