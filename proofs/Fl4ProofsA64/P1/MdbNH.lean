/-
P1 (aarch64, gen 63): **the Zombie loops keep every non-heap word** — the `LoopMZ` field the VZ deletion tops (MdbUZD)
carry instead of gen 61's cumulative-frame hypothesis `hFw`, whose `UserW` part was unsatisfiable (MdbFw's
`UserW.free`).

* **`HW … Vc Ub kb b`** (the heap and kernel words at the `ks` base `kb`): a TCB word (offset `< 4096`), a node word,
  a state-block word (`kb + o`, `o < 223488`), an `Ω`, `Sg` or SC-object word, an endpoint / notification head or
  tail word (`EH H`), a VCPU word or a word of the ghost user-frame set `Ub`. Every raw word class of the loop's steps
  lies in it: `hw_rw` (QueueVsWs's `RW`: the VCPU walks), `hw_fw` (`FW`: the finalisers), `hw_os` (`OS` slot and TCB
  low words), `hw_cw` (`W7.CapW`), `hw_irq` (an IRQ's state word), `hw_pp` (the preemption point's `PPW`).
* **`NHK s0 s := WritesIn st s0 s (HW … (L.ksb s0))`**: from `s0`, only `HW` words written.
* The steps (from a `JV` state): `finNH` (a `ZQ` cap's finalisation: QueueVsKeep's `finFW` for the `ZS` caps,
  `FinKT`'s `VsR` words — in `Ω` by `VrOK.om` — for the `K` caps), `set_cap` of a `Zombie` (`OS` slot words),
  `cap_swap_for_delete` (MdbVUZ's `ubF`: `W7.CapW` words), the preemption point, `empty_slot` (QueueVsKeep's
  `cdt.empty_slot.fw`).
* **`LoopMZ.nhQ`**: the `LoopMZ` field for `((MdbST ∧ UtRev) ∧ Q) ∧ NHK s1`, `Q` monotone along cap maps (gen 61's
  `LoopMZ.mdbSTQ` with `NHK` from the deletion's start `s1` added).
* **`UtZeroA.ofNH`**: `UtZeroA` from the start of an `NHK` stretch to its end, given its `HW` words off every RAM
  free part (`NodeOffA`) at the start and the cap map — the one-line end of the VZ tops.

No named premise; new definitions and theorems only.
-/
import Fl4ProofsA64.P1.MdbUZS
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub : Set U64}

/-! ## The heap and kernel words -/

/-- **The heap and kernel words at the `ks` base `kb`** (module docstring). -/
def HW (st : machine.Store S) [L : LawfulStore st] (T Cs Ω Sg Scs : Set U64) (Z : U64 → Nat) (H : Heap)
    (Vc Ub : Set U64) (kb b : U64) : Prop :=
  (∃ y ∈ T, ∃ K : U64, K.val < 4096 ∧ b = wa y K) ∨
  (∃ c ∈ Cs, ∃ o : U64, o.val < 4288 ∧ ∃ s1 : S, L.ksb s1 = kb ∧ b = L.nodeAt s1 c o) ∨
  (∃ o : U64, o.val < 223488 ∧ b = wa kb o) ∨
  b ∈ Ω ∨ b ∈ Sg ∨ (∃ c ∈ Scs, InSC c (Z c) b) ∨ (∃ e ∈ EH H, b = epHeadA e ∨ b = epTSA e) ∨
  VcW Vc b ∨ b ∈ Ub

/-- **From `s0`, only `HW` words written** (module docstring). -/
def NHK (st : machine.Store S) [L : LawfulStore st] (T Cs Ω Sg Scs : Set U64) (Z : U64 → Nat) (H : Heap)
    (Vc Ub : Set U64) (s0 s : S) : Prop :=
  WritesIn st s0 s (HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s0))

theorem hw_tcb {kb y K : U64} (hy : y ∈ T) (hK : K.val < 4096) :
    HW st T Cs Ω Sg Scs Z H Vc Ub kb (wa y K) := Or.inl ⟨y, hy, K, hK, rfl⟩

theorem hw_node {kb c o : U64} {s1 : S} (hc : c ∈ Cs) (ho : o.val < 4288) (hk : L.ksb s1 = kb) :
    HW st T Cs Ω Sg Scs Z H Vc Ub kb (L.nodeAt s1 c o) := Or.inr (Or.inl ⟨c, hc, o, ho, s1, hk, rfl⟩)

theorem hw_omega {kb b : U64} (h : b ∈ Ω) : HW st T Cs Ω Sg Scs Z H Vc Ub kb b :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem hw_rw {kb b : U64} (h : RW st T Cs Vc Ub kb b) : HW st T Cs Ω Sg Scs Z H Vc Ub kb b := by
  rcases h with ⟨y, hy, K, hK, -, rfl⟩ | ⟨c, hc, o, ho, s1, e, rfl⟩ | h | h
  · exact hw_tcb hy hK
  · exact hw_node hc ho e
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

theorem hw_fw {s : S} {b : U64} (h : FW st T Cs Sg Scs Z H Vc Ub s b) :
    HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s) b := by
  rcases h with h | (⟨y, hy, K, -, hK, -, -, rfl⟩ | ⟨c, hc, o, ho, -, rfl⟩ | h | h | h) | (⟨y, hy, e | e⟩ | ⟨c, hc, e⟩)
  · exact hw_rw h
  · exact hw_tcb hy hK
  · exact hw_node hc ho rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · rw [e]; exact hw_tcb (K := 3576#u64) hy (by simp)
  · rw [e]; exact hw_tcb (K := 3584#u64) hy (by simp)
  · rw [e]; exact hw_node hc (by rw [debug_val]; omega) rfl

theorem hw_cw {kb b : U64} (h : W7.CapW T Ω Sg b) : HW st T Cs Ω Sg Scs Z H Vc Ub kb b := by
  rcases h with ⟨t, ht, K, hK, rfl⟩ | ⟨hΩ, -⟩
  · exact hw_tcb ht (by omega)
  · exact hw_omega hΩ

/-- An aligned `OS` slot word (or a TCB low word) is an `HW` word. -/
theorem hw_os (hO : OSOK T Ω Sg OS) {kb b : U64} (ha : Aligned b) (h : W7.CapW T {b | InOS OS b} ∅ b) :
    HW st T Cs Ω Sg Scs Z H Vc Ub kb b := by
  rcases h with ⟨t, ht, K, hK, rfl⟩ | ⟨⟨y, hy, h1, h2⟩, -⟩
  · exact hw_tcb ht (by omega)
  · have hf := hO.fit y hy
    have hay := hO.al0 hy
    unfold Aligned at ha hay
    have hkv : (⟨BitVec.ofNat 64 (b.val - y.val)⟩ : U64).val = b.val - y.val := by
      show (BitVec.ofNat 64 (b.val - y.val)).toNat = _
      simp only [BitVec.toNat_ofNat]; omega
    have e : b = wa y ⟨BitVec.ofNat 64 (b.val - y.val)⟩ := by
      apply UScalar.eq_of_val_eq
      rw [wv hf (by rw [hkv]; omega), hkv]; omega
    rw [e]
    exact hw_cw (hO.cw hy (by rw [hkv]; omega) (by rw [hkv]; omega))

theorem hw_irq {kb irq b : U64} (hi : irq.val < 5376) (h : IrqStW kb irq b) :
    HW st T Cs Ω Sg Scs Z H Vc Ub kb b := by
  obtain ⟨o, ho, rfl⟩ := h
  exact Or.inr (Or.inr (Or.inl ⟨o, by omega, rfl⟩))

theorem hw_pp {s : S} (hc : L.cpu s ∈ Cs) {b : U64} (h : PPW st s b) : HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s) b := by
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl ⟨layout.ks.WORK_UNITS, by simp, rfl⟩))
  · unfold LawfulStore.nodeA; exact hw_node hc (by simp [layout.node.CUR_TIME]) rfl
  · unfold LawfulStore.nodeA; exact hw_node hc (by simp [layout.node.CONSUMED]) rfl

/-- `WritesIn.mono` over the aligned words only. -/
theorem WritesIn.monoA {s s' : S} {A B : U64 → Prop} (h : WritesIn st s s' A) (hAB : ∀ b, Aligned b → A b → B b) :
    WritesIn st s s' B :=
  ⟨h.1, h.2.1, fun b hb hn => h.2.2 b hb fun h' => hn (hAB b hb h')⟩

/-- An `NHK` stretch extended by a step writing only `HW` words at the same `ks` base. -/
theorem NHK.step {s0 s s' : S} (h : NHK st T Cs Ω Sg Scs Z H Vc Ub s0 s)
    (hw : WritesIn st s s' (HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s))) : NHK st T Cs Ω Sg Scs Z H Vc Ub s0 s' :=
  h.trans1 (by rw [h.1] at hw; exact hw)

/-- **`UtZeroA` along an `NHK` stretch** (module docstring). -/
theorem UtZeroA.ofNH {s s' : S} (hz : UtZeroA st OS s) (h : NHK st T Cs Ω Sg Scs Z H Vc Ub s s')
    (hF : ∀ b, HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s) b → NodeOffA st OS s b) (u : UBm st OS s s') :
    UtZeroA st OS s' :=
  hz.writes h (fun y0 hy0 p b i hc w hw => hF w hw y0 hy0 p b i hc) u

/-! ## The loop's steps -/

section steps
variable {D Fp Pt : Set U64} {K : capability.Cap → Prop} {Ty : S → Prop}
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- **A `ZQ` cap's finalisation writes only `HW` words** (module docstring). -/
theorem finNH (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS) (hV : VcOK T Scs Z OS Vc Ub)
    {kb : U64} (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) (hK : FinKT st ar kb Pt Ty K) {s0 s : S}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hIO : IrqOK OS D (L.ksb s0))
    (hN : IrqN st (L.ksb s0) s) (hY : Ty s) (hk : L.ksb s = kb) {x : U64} (hx : x ∈ OS)
    {c : capability.Cap} (hc : obj.Slot.cap st x s = ok c)
    (hX : ZQ K Vc D Scs Fp (L.idleW s) (L.mem s (scA (L.idleW s))) x c) (a : A) (fin : Bool) :
    objects.finalise_cap st ar s a c fin false ⦃ r =>
      WritesIn st s r.2.1 (HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s)) ⦄ := by
  rcases hX with ⟨hz, -⟩ | ⟨-, hk'⟩
  · exact WP.spec_mono (finFW hP hO hA hV h hIO hN hx hc hz a fin) fun r w =>
      WritesIn.monoA w fun b hb h => h.elim hw_fw (hw_os hO hb)
  · exact WP.spec_mono (hK s a c fin hY hk hk') fun r hr => WritesIn.mono hr.2.1 fun b hb => hw_omega (hR.om b hb)

set_option maxHeartbeats 1000000 in
/-- **The preemption point writes only `HW` words** (QueueKeeps's `PPW`). -/
theorem sched.preemption_point.nh (hP : P0.ArchTotal ar) {s0 s : S} {a : A}
    (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) :
    sched.preemption_point st ar s a ⦃ r => WritesIn st s r.2.1 (HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s)) ⦄ := by
  obtain ⟨Ac', hb⟩ := h.1.parts
  have q := hb.1.choose_spec.choose_spec
  exact WP.spec_mono (sched.preemption_point.pp (Ac := Ac') hP s a hb.blk) fun r hr =>
    WritesIn.mono hr.2 fun b hb' => hw_pp q.cur hb'

/-- **`empty_slot` with a `ClOK` cleanup writes only `HW` words** (QueueVsKeep's `cdt.empty_slot.fw`). -/
theorem cdt.empty_slot.nh (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {s0 s : S} {a : A} {x : U64}
    {cl : capability.Cap} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s) (hx : x ∈ OS) (hcl : ClOK cl) :
    cdt.empty_slot st ar s a x cl ⦃ r => WritesIn st s r.1 (HW st T Cs Ω Sg Scs Z H Vc Ub (L.ksb s)) ⦄ :=
  WP.spec_mono (cdt.empty_slot.fw hP hO h hx hcl) fun r w =>
    WritesIn.monoA w fun b hb h => h.elim (hw_os hO hb) fun ⟨_, hi, e⟩ => hw_irq hi e

set_option maxHeartbeats 1000000 in
/-- (gen 63) **The `LoopMZ` field for `((MdbST ∧ UtRev) ∧ Q) ∧ NHK s1`** (module docstring): gen 61's
`LoopMZ.mdbSTQ` with the non-heap words kept from `s1`. -/
theorem LoopMZ.nhQ {Q : S → Prop} (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) (hA : ScApart Scs Z OS)
    (hV : VcOK T Scs Z OS Vc Ub) (hDO : D ⊆ OS) (hDC : DCan D) {s0 : S} (hR : VrOK Ω Sg Scs Z OS Vc Ub (L.ksb s0) Pt)
    (hK : FinKT st ar (L.ksb s0) Pt Ty K) (hTy : TyK st (L.ksb s0) Pt Ty) (hW : WuApart OS (L.ksb s0))
    (hIO : IrqOK OS D (L.ksb s0)) (hap : IrqStApart OS (L.ksb s0)) (hQ : ∀ s s', Q s → UBm st OS s s' → Q s')
    (s1 : S) :
    LoopMZ st ar OS D (JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0) (XQF st K Vc D Scs Fp Ty (L.ksb s0))
      (fun s x p t => ZrA st OS s x p t ∧ ZrT st s x p t)
      (fun s => ((MdbST st OS s ∧ UtRev st OS s) ∧ Q s) ∧ NHK st T Cs Ω Sg Scs Z H Vc Ub s1 s) where
  fin s a x c f hC m hx hc hX hf := WP.spec_mono (WP.spec_and
    ((LoopMZ.mdbSTQ (Fp := Fp) hP hO hA hV hDO hDC hR hK hTy hW hIO hap hQ).fin s a x c f hC m.1 hx hc hX hf)
    (finNH hP hO hA hV hR hK hC hIO hX.2.2 hX.2.1 hC.ksb hx hc hX.1 a f))
    fun r ⟨⟨m1, z1⟩, w⟩ => ⟨⟨m1, m.2.step w⟩, z1⟩
  zz _ _ _ _ _ hc := ⟨zr_z hc, Or.inr (Or.inr ⟨_, okinj ((capA_eq _ _).symm.trans hc)⟩)⟩
  setz s x p t n hC m hx hp hz := WP.spec_mono (WP.spec_and
    ((LoopMZ.mdbSTQ (Fp := Fp) hP hO hA hV hDO hDC hR hK hTy hW hIO hap hQ).setz s x p t n hC m.1 hx hp hz)
    (W7.obj.Slot.set_cap.capw (osw hO hx))) fun s' ⟨h1, w⟩ =>
      ⟨h1, m.2.step (WritesIn.monoA w fun b hb h => hw_os hO hb h)⟩
  swap s p y hC m hp hy hne hz := WP.spec_mono (WP.spec_and
    ((LoopMZ.mdbSTQ (Fp := Fp) hP hO hA hV hDO hDC hR hK hTy hW hIO hap hQ).swap s p y hC m.1 hp hy hne hz)
    (cdt.cap_swap_for_delete.ubF hO m.1.1.1.mdbS (hDO hp) (hDO hy) (hDC p hp) (hDC y hy)))
    fun s' ⟨h1, w, _⟩ => ⟨h1, m.2.step (WritesIn.mono w fun b hb => hw_cw hb)⟩
  pre s a hC m := WP.spec_mono (WP.spec_and
    ((LoopMZ.mdbSTQ (Fp := Fp) hP hO hA hV hDO hDC hR hK hTy hW hIO hap hQ).pre s a hC m.1)
    (sched.preemption_point.nh hP hC)) fun r ⟨h1, w⟩ => ⟨h1, m.2.step w⟩
  emp s a x cl hC m hx hcl := WP.spec_mono (WP.spec_and
    ((LoopMZ.mdbSTQ (Fp := Fp) hP hO hA hV hDO hDC hR hK hTy hW hIO hap hQ).emp s a x cl hC m.1 hx hcl)
    (cdt.empty_slot.nh hP hO hC hx hcl)) fun r ⟨h1, w⟩ => ⟨h1, m.2.step w⟩

end steps

end ST
end R
end W7

end

end Fl4ProofsA64.P1
