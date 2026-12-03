/-
P3 (aarch64, A64-P3 Stage 3, D8 step 3): **the F0 frames of the TCB labels that write only plain TCB words**.

* `TcbF0WA T b`: `b` is a word of a TCB in `T` at offset `≥ 224`, not the state word (3328), not the two words
  `TcbStepWA` excludes (3664/3672) and not a word the scheduler relation reads (`SReadA`'s TCB offsets).
* For a write set inside `TcbF0WA`: `SchedSRA` and `StEqA` are kept with the spec state unchanged
  (`SchedSRA.f0A`, `StEqA.f0A`) and a `PartFrA` extends (`PartFrA.f0A`).
* Labels: **SetFlags** (`tcbSetFlags_partA`: caller `Restart`, flags word, the Call reply registers, caller
  `Running`), **SetPACKeys** (`tcbPacPost_partA`, the twelve PAC words after `Restart`), **SetPriority** on an
  inactive target (`tcbSetPriority_inactivePartA`), **WriteFPU** (`tcbFpuImage_partA`, the 65-word TCB image).

No premise. Ratified statements unchanged.
-/
import Fl4ProofsA64.P3.Stage3TcbRestartFrA
import Fl4ProofsA64.P3.TcbInvokeFlagsA
import Fl4ProofsA64.P3.TcbInvokePacA
import Fl4ProofsA64.P3.TcbInvokePriorityA
import Fl4ProofsA64.P3.TcbInvokeFpuA
import Fl4ProofsA64.P3.ScYieldFrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Sched
noncomputable section

section conc
variable {S A : Type} {st : machine.Store S} [L : LawfulStore st]
local notation "wa" => core.num.U64.wrapping_add

/-- A plain TCB word (module docstring). -/
def TcbF0WA (T : Set U64) (b : U64) : Prop :=
  ∃ t ∈ T, t.val + 224 ≤ b.val ∧ b.val < t.val + 4096 ∧
    ∀ k : Nat, (k = 3328 ∨ k = 3664 ∨ k = 3672 ∨ k = 3520 ∨ k = 3448 ∨ k = 3432 ∨ k = 3464 ∨ k = 3592 ∨
      k = 3480 ∨ k = 3488) → b.val - t.val ≠ k

theorem TcbF0WA.stepN {N E Rp : Set U64} {Z : XSetsA} {m : McState} {σ : State Unit} {s : S}
    (hP : TcbPlaced Z.T) {b : U64} (h : TcbF0WA Z.T b) : SchedStepNWA (st := st) N E Rp Z m σ s b := by
  obtain ⟨t, ht, h1, h2, hk⟩ := h
  exact Or.inl (Or.inr (Endp.tcbStepWA_of_off hP ht (b.val - t.val) (by omega) (by omega)
    (hk _ (by simp)) (hk _ (by simp)) (by omega)))

/-- A plain TCB word is not read by the scheduler relation. -/
theorem f0WordOffReadA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {b : U64} (hb : TcbF0WA Z.T b) : ¬ SReadA st Z m s σ b := by
  obtain ⟨t, ht, hlo, hhi, hoff⟩ := hb
  have hks : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
    have h := H.tcb_ks ht
    omega
  have hsc : ¬ ScFootA Z.C m σ b := by
    intro h
    have hn := H.scp.th_out h ((H.thT t).2 ht)
    simp only [ObjKindA.size] at hn
    omega
  have glob {k : U64} (hk : k.val < ksSizeA) : b ≠ wa (L.ksb s) k := by
    intro e
    have hf := H.ksFit
    have hv : (wa (L.ksb s) k).val = (L.ksb s).val + k.val := by rw [wa_valm]; omega
    rw [e, hv] at hks
    omega
  rintro (⟨c, hc, o, ho, e⟩ | e | e | ⟨u, hu, k, hk, e⟩ | h)
  · have hv := H.node_in hc ho
    rw [e] at hks
    omega
  · exact glob (by decide) e
  · exact glob (by decide) e
  · have hkv : k.val = 3520 ∨ k.val = 3448 ∨ k.val = 3432 ∨ k.val = 3464 ∨ k.val = 3592 ∨ k.val = 3480 ∨
        k.val = 3488 := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hb := congrArg UScalar.val e
    rw [field_val (H.core.tcbs u hu) (by omega)] at hb
    have a1 : t.val % 4096 = 0 := (H.core.tcbs t ht).align
    have a2 : u.val % 4096 = 0 := (H.core.tcbs u hu).align
    exact hoff k.val (by omega) (by omega)
  · exact hsc h

/-- `SchedSRA` across plain TCB word writes, the spec state unchanged. -/
theorem Sched.SchedSRA.f0A {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s' : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ b, W b → TcbF0WA Z.T b) :
    SchedSRA st Z m κ s' σ := by
  refine H.stable hw (fun b hb => f0WordOffReadA H.toSchedSRN (hW b hb)) (⟨SFixA.refl _, rfl, rfl, rfl,
    fun _ _ _ _ => rfl, fun _ x hx => ⟨x, hx, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, fun _ x hx => ⟨x, hx⟩,
    fun _ x hx => ⟨x, hx, rfl⟩⟩ : SStepA σ σ) ?_
  intro p x y hx hy
  rw [hx] at hy
  cases hy
  exact Or.inl ⟨rfl, id⟩

/-- The state words are kept by plain TCB word writes. -/
theorem stEqA_f0A {T : Set U64} {s s' : S} {σ : State Unit} (h : StEqA T (L.mem s) σ) (hP : TcbPlaced T)
    {W : U64 → Prop} (hw : WritesIn st s s' W) (hW : ∀ b, W b → TcbF0WA T b) : StEqA T (L.mem s') σ := by
  intro u hu x hx
  have hu' := hP u hu
  rw [hw.mem_eq (by rw [stA_eq]; exact field_aligned hu' (by decide) (by decide)) ?_]
  · exact h u hu x hx
  · intro hb
    obtain ⟨t, ht, hlo, hhi, hoff⟩ := hW _ hb
    have hv : (stA u).val = u.val + 3328 := by rw [stA_eq, field_val hu' (by decide)]; rfl
    have a1 : t.val % 4096 = 0 := (hP t ht).align
    have a2 : u.val % 4096 = 0 := hu'.align
    exact hoff 3328 (by simp) (by omega)

/-- A `PartFrA` extended by plain TCB word writes. -/
theorem Sched.PartFrA.f0A {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s sR s' : S} {σ σR : State Unit}
    (F : PartFrA (st := st) N E Rp Z m s sR σ σR) (hP : TcbPlaced Z.T) {W : U64 → Prop}
    (hw : WritesIn st sR s' W) (hW : ∀ b, W b → TcbF0WA Z.T b) :
    PartFrA (st := st) N E Rp Z m s s' σ σR :=
  F.trans ⟨hw.mono fun b hb => (hW b hb).stepN hP, PreO.refl σR⟩

/-- The three facts carried along an F0 label: scheduler relation, state words and the footprint. -/
def F0StA (N E Rp : Set U64) (Z : XSetsA) (m : McState) (κ : U64 → U64) (s : S) (σ : State Unit) (s' : S)
    (σ' : State Unit) : Prop :=
  SchedSRA st Z m κ s' σ' ∧ StEqA Z.T (L.mem s') σ' ∧ PartFrA (st := st) N E Rp Z m s s' σ σ'

theorem F0StA.wr {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 s2 : S}
    {σ σ1 : State Unit} (h : F0StA (st := st) N E Rp Z m κ s σ s1 σ1) (hP : TcbPlaced Z.T) {W : U64 → Prop}
    (hw : WritesIn st s1 s2 W) (hW : ∀ b, W b → TcbF0WA Z.T b) : F0StA (st := st) N E Rp Z m κ s σ s2 σ1 :=
  ⟨Sched.SchedSRA.f0A h.1 hw hW, stEqA_f0A h.2.1 hP hw hW, Sched.PartFrA.f0A h.2.2 hP hw hW⟩

theorem F0StA.wr1 {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S}
    {σ σ1 : State Unit} (h : F0StA (st := st) N E Rp Z m κ s σ s1 σ1) (hP : TcbPlaced Z.T) {b : U64}
    (hal : Aligned b) (hb : TcbF0WA Z.T b) (v : U64) : F0StA (st := st) N E Rp Z m κ s σ (L.wr s1 b v) σ1 :=
  F0StA.wr h hP (writesIn_wr hal) fun _ e => e ▸ hb

/-! ### Word instances -/

theorem f0_tflA {T : Set U64} (hP : TcbPlaced T) {t : U64} (ht : t ∈ T) :
    Aligned (Endp.tTflA t) ∧ TcbF0WA T (Endp.tTflA t) := by
  have hv : (Endp.tTflA t).val = t.val + 3456 := by
    unfold Endp.tTflA; rw [field_val (hP t ht) (by decide)]; rfl
  refine ⟨by unfold Endp.tTflA; exact field_aligned (hP t ht) (by decide) (by decide), t, ht, by omega,
    by omega, fun k hk => by omega⟩

theorem f0_regA {T : Set U64} (hP : TcbPlaced T) {t i : U64} (ht : t ∈ T) (hi : i.val < 37) :
    Aligned (Endp.regA t i) ∧ TcbF0WA T (Endp.regA t i) := by
  have hv := Endp.regA_val (hP t ht) hi
  exact ⟨(Endp.regA_tf (hP t ht) hi).1, t, ht, by omega, by omega, fun k hk => by omega⟩

/-- A word range `[t + lo, t + hi)` of a TCB, inside the plain words. -/
theorem f0_rangeA {T : Set U64} {t : U64} (ht : t ∈ T) {lo hi : Nat} (h1 : 224 ≤ lo) (h2 : hi ≤ 3328)
    {b : U64} (hb1 : t.val + lo ≤ b.val) (hb2 : b.val < t.val + hi) : TcbF0WA T b :=
  ⟨t, ht, by omega, by omega, fun k hk => by omega⟩

/-! ### SetFlags (label 17) -/

theorem f0_set_runningA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s3 : S}
    {σ σR : State Unit} (h : F0StA (st := st) N E Rp Z m κ s σ s3 σR) (hP : TcbPlaced Z.T) {ct : U64}
    (hct : ct ∈ Z.T) {x : Tcb} (hk : σR.kheap (specPtr ct) = some (.tcb x)) (hr : runnable x.tcbState = true) :
    sched.set_thread_state st s3 ct sched.TS_RUNNING ⦃ s4 => ∃ σ4,
      setThreadState (Z := Unit) (specPtr ct) .running σR = ({((), σ4)}, False) ∧
      F0StA (st := st) N E Rp Z m κ s σ s4 σ4 ⦄ := by
  refine WP.spec_mono (sc_set_runnable_stateA h.1 h.2.1 hct hk hr (ts := .running) rfl
    (by rw [ts_vals.1]; rfl)) ?_
  rintro s4 ⟨σ4, h4, H4, hst4, -, w4⟩
  refine ⟨σ4, h4, H4, hst4, h.2.2.trans ?_⟩
  refine mcs_partA (X := fun b => b = stA ct) ?_ ?_ (frame_of_runA
    (inferInstance : SPresInst (setThreadState (Z := Unit) (specPtr ct) .running)).pres h4)
  · rintro b rfl; exact stA_stepNA hP hct
  · exact w4.mono fun b hb => hb.elim (fun h => Or.inl (Or.inr h)) Or.inr

/-- **SetFlags (label 17)** as an F0 step: the caller's `Restart`, the flags word, on Call the reply registers
(MR0, badge, message info) and the caller's `Running` write only `SchedStepNWA` words; `SchedSRA`/`StEqA` hold at
the end with the spec's two caller-state updates (the flags field and the reply data are TCB fields the frame
`tcbUpd_frameA` adds). -/
theorem tcbSetFlags_partA {ar : machine.Arch A} {N E Rp : Set U64} {Z : XSetsA} {m : McState}
    {κ : U64 → U64} {s s1 : S} {a a' : A} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (hP : TcbPlaced Z.T)
    (hct : L.curW s ∈ Z.T) {xc : Tcb} (hkc : σ.kheap (specPtr (L.curW s)) = some (.tcb xc))
    (hrun : runnable xc.tcbState = true)
    {t clear set : U64} (ht : t ∈ Z.T) {ctx : tcb.Ctx}
    (hstall : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hlen : ¬ ctx.length < 2#u64) (hr : tcb.restart_caller st s = ok s1)
    (hclear : tcb.arg st s ctx 0#u64 = ok clear) (hset : tcb.arg st s ctx 1#u64 = ok set)
    (harch : let new := (L.mem s1 (Endp.tTflA t) &&& ~~~clear) ||| (set &&& fl4_abi.consts.tcb_flag.MASK)
      (if (new &&& fl4_abi.consts.tcb_flag.FPU_DISABLED) != 0#u64 then ar.fpu_release a t else ok a) = ok a')
    (hlk : ctx.call = true → ∃ w, msg.lookup_ipc_buffer st
      (L.wr s1 (Endp.tTflA t) ⟨fl4TcbFlagsWord (L.mem s1 (Endp.tTflA t)).bv clear.bv set.bv⟩) true
        (L.curW s) = ok w) :
    tcb.decode st ar s a fl4_abi.label.TCBSetFlags t ctx ⦃ r => r.1 = .Ok () ∧ r.2.2 = a' ∧ ∃ σR σ4,
      setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ = ({((), σR)}, False) ∧
      setThreadState (Z := Unit) (specPtr (L.curW s)) .running σR = ({((), σ4)}, False) ∧
      F0StA (st := st) N E Rp Z m κ s σ r.2.1 σ4 ⦄ := by
  have he := tcbSetFlags_exactA hstall hlen hr hclear hset harch
  dsimp only at he
  rw [he]
  have hW := tcbRestartCaller_partA (N := N) (E := E) (Rp := Rp) H hst hct hP hkc hrun (cur_thread_ok s)
  rw [hr] at hW
  obtain ⟨σR, hR, HR, hstR, hkR, FR⟩ := (WP.spec_ok _).1 hW
  have hk3 : σR.kheap (specPtr (L.curW s)) = some (.tcb { xc with tcbState := .restart }) := by
    rw [hkR]; simp
  have h1 : F0StA (st := st) N E Rp Z m κ s σ s1 σR := ⟨HR, hstR, FR⟩
  have hfl := f0_tflA hP ht
  have h2 := F0StA.wr1 h1 hP hfl.1 hfl.2 ⟨fl4TcbFlagsWord (L.mem s1 (Endp.tTflA t)).bv clear.bv set.bv⟩
  have hreg := fun (i : U64) (hi : i.val < 37) => f0_regA hP hct hi
  have hX2 : layout.reg.X2.val < 37 := by unfold layout.reg.X2; decide
  have hBd : layout.reg.BADGE.val < 37 := by unfold layout.reg.BADGE layout.reg.X0; decide
  have hMi : layout.reg.MSG_INFO.val < 37 := by unfold layout.reg.MSG_INFO layout.reg.X1; decide
  refine WP.spec_bind (Pₘ := fun s3 => F0StA (st := st) N E Rp Z m κ s σ s3 σR) ?_ ?_
  · by_cases hc : ctx.call = true
    · obtain ⟨w, hw⟩ := hlk hc
      rw [if_pos hc, hw, bind_ok]
      refine (WP.spec_ok _).2 ?_
      unfold tcbFlagReplyA
      exact F0StA.wr1 (F0StA.wr1 (F0StA.wr1 h2 hP (hreg _ hX2).1 (hreg _ hX2).2 _) hP (hreg _ hBd).1
        (hreg _ hBd).2 _) hP (hreg _ hMi).1 (hreg _ hMi).2 _
    · rw [if_neg hc]
      exact (WP.spec_ok _).2 h2
  · intro s3 h3
    refine WP.spec_bind (f0_set_runningA h3 hP hct hk3 rfl) ?_
    rintro s4 ⟨σ4, h4, F4⟩
    exact (WP.spec_ok _).2 ⟨rfl, rfl, σR, σ4, hR, h4, F4⟩

/-! ### SetPACKeys (label 72) -/

/-- **SetPACKeys (label 72)**: the concrete post state of `tcbSetPacKeys_exactA` (the caller's `Restart`, then
the ten key words, flags and epoch at `[t + 1680, t + 1776)`) is an F0 step. -/
theorem tcbPacPost_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S}
    {σ : State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (hP : TcbPlaced Z.T)
    (hct : L.curW s ∈ Z.T) {xc : Tcb} (hkc : σ.kheap (specPtr (L.curW s)) = some (.tcb xc))
    (hrun : runnable xc.tcbState = true) (hr : tcb.restart_caller st s = ok s1)
    {t : U64} (ht : t ∈ Z.T) (keys : Aeneas.Std.Array U64 10#usize) (flags epoch : U64) :
    ∃ σR, setThreadState (Z := Unit) (specPtr (L.curW s)) .restart σ = ({((), σR)}, False) ∧
      F0StA (st := st) N E Rp Z m κ s σ (tcbPacPostA st s1 t keys flags epoch) σR := by
  have hW := tcbRestartCaller_partA (N := N) (E := E) (Rp := Rp) H hst hct hP hkc hrun (cur_thread_ok s)
  rw [hr] at hW
  obtain ⟨σR, hR, HR, hstR, -, FR⟩ := (WP.spec_ok _).1 hW
  obtain ⟨k1, k2, k3⟩ := tcbPacPost_frameA (st := st) s1 t (hP t ht) keys flags epoch
  refine ⟨σR, hR, F0StA.wr (⟨HR, hstR, FR⟩ : F0StA (st := st) N E Rp Z m κ s σ s1 σR) hP
    (W := fun b => t.val + 1680 ≤ b.val ∧ b.val < t.val + 1680 + 96) ⟨k1, k2, fun b hb hn => k3 b hb ?_⟩ ?_⟩
  · omega
  · rintro b ⟨h1, h2⟩
    exact f0_rangeA ht (lo := 1680) (hi := 1776) (by omega) (by omega) h1 (by omega)

/-! ### SetPriority (label 6), inactive target -/

/-- **SetPriority on an inactive target**: the concrete post `L.wr sRestart (prioA t) p` of
`tcbSetPriority_inactivePerformA` with its spec post (`tcbWord_partA`; the priority word is read by the scheduler,
so this label is a `PartFrA` step only, the relation is the perform theorem's). -/
theorem tcbSetPriority_inactivePartA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {s sR : S}
    {σ σR : State Unit} (F : PartFrA (st := st) N E Rp Z m s sR σ σR) (hP : TcbPlaced Z.T) {t : U64}
    (ht : t ∈ Z.T) (p : U64) (p' : Priority) {x : Tcb} (hx : σR.kheap (specPtr t) = some (.tcb x)) :
    PartFrA (st := st) N E Rp Z m s (L.wr sR (prioA t) p) σ
      (updKSc σR (specPtr t) (.tcb { x with tcbPriority := p' })) :=
  tcbWord_partA F hP ht 3448#u64 (by decide) (by decide) (by decide) (by decide)
    (field_aligned (hP t ht) (K := 3448#u64) (by decide) (by decide)) p hx ⟨rfl, rfl, rfl⟩

/-! ### WriteFPU (label 19) -/

/-- **WriteFPU (label 19)**: the 65-word copy into the target's FPU image (`tcbFpuTransfer_exactA`, `toFrame =
false`) after the caller's `Restart` is an F0 step. -/
theorem tcbFpuImage_partA {N E Rp : Set U64} {Z : XSetsA} {m : McState} {κ : U64 → U64} {s s1 : S}
    {σ σ1 : State Unit} (h : F0StA (st := st) N E Rp Z m κ s σ s1 σ1) (hP : TcbPlaced Z.T) {t : U64}
    (ht : t ∈ Z.T) (src : U64) :
    F0StA (st := st) N E Rp Z m κ s σ (tcbFpuCopyA st s1 src (wa t layout.tcb.FPU)) σ1 := by
  have hF : layout.tcb.FPU.val = 1088 := by unfold layout.tcb.FPU; decide
  have hv : (wa t layout.tcb.FPU).val = t.val + 1088 := by
    rw [field_val (hP t ht) (by rw [hF]; decide), hF]
  have hal : Aligned (wa t layout.tcb.FPU) :=
    field_aligned (hP t ht) (by unfold layout.tcb.FPU; decide) (by unfold layout.tcb.FPU; decide)
  have hfit : (wa t layout.tcb.FPU).val + fl4FpuStateSize ≤ 2 ^ 64 := by
    have := (hP t ht).fits; unfold fl4FpuStateSize; omega
  refine F0StA.wr h hP (tcbFpuCopy_exactA s1 src _ hal hfit).2 ?_
  rintro b ⟨k, hk, hb⟩
  have : (65#u64).val = 65 := by decide
  exact f0_rangeA ht (lo := 1088) (hi := 1608) (by omega) (by omega) (by omega) (by omega)

end conc
end
end Fl4ProofsA64.P3
