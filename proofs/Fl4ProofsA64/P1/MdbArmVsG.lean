/-
P1 (aarch64, A64-S1A gen 28, Architect 21:25Z ruling item 1): **MdbArmVs's clause for the remaining non-VSpace
footprints** — the TCB-side words of the Run / VCPU family, Suspend / SetSchedParams, IRQ control and the IPC
senders, and (FrBw finding, approved) the buffer words as the object of a non-device `Frame` cap of an `OS` slot.

* **`TkW st H Cs Vc s0`** (the union the non-VSpace footprints sit in, beside MdbLiveX's `DfW`): a `K8.KW` word with
  endpoints and notifications (`EH H`), a QueueIpc `DbgW` word, a VCPU word `VcW Vc`, or any TCB field word
  `wa y K` (`K < 4096`: the `RUN_VCPU` word 3672 of `SusW`, the bound-VCPU word 3664 of `RunB`, …).
  **`TkW.notPtW`**: none is a placed `Pt` word (MdbArmVsF's `K8.KW.notPtWE`, `out_ne_field` / `out_ne_node`
  through `VrOK.om`, `VrOK.vc`).
* **`FrCw st OS s0 b`**: `b` lies in the object of a non-device `Frame` cap held by an `OS` slot at `s0` (the IPC
  buffer / ReadFPU / VCPU-state frame; FL4's `lookup_ipc_buffer` returns `0` for a device frame, msg.rs:28–34).
  **`FrCw.notVsR`**: such a word is no placed `VsR` word (`FrUb` puts its aligned words in `Ub`, `VrOK.ub`; an
  unaligned word is no `VsR` word, `VrOK.al`).
* **`ArmVsK.ofFoot`**: a step whose footprint sits in `DfW ∨ TkW ∨ FrCw` (at its start) keeps every placed `VsR`
  word, given the footprint's `¬ AsW` (passed in, as `ArmVsK.ofDF`).

Named premises: none. Case facts: none (the hypotheses are the producers' own: `DecPre` / `BlkOK` queues,
`HeapOK`).
-/
import Fl4ProofsA64.P1.MdbArmVsF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc : Set U64}

variable (st) in
/-- **The TCB-side words of the non-VSpace footprints** (module docstring). -/
def TkW (H : Heap) (Cs Vc : Set U64) (s0 : S) (b : U64) : Prop :=
  K8.KW st H.tcbs Cs H.frame H.scs H.scBits (EH H) s0 b ∨ DbgW st H.tcbs Cs s0 b ∨ VcW Vc b ∨
    ∃ y ∈ H.tcbs, ∃ K : U64, K.val < 4096 ∧ b = wa y K

/-- **No `TkW` word is a placed `Pt` word** (module docstring). -/
theorem TkW.notPtW {Ub Pt X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s0 : S}
    (hH : HeapOK H) (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt) {b : U64}
    (h : TkW st H Cs Vc s0 b) : ¬ PtW Pt b := by
  rcases h with h | h | h | ⟨y, hy, K, hK, e⟩
  · exact K8.KW.notPtWE hH q hvr h
  · intro hp
    have hO := q.omega b (hvr.om b (Or.inl hp))
    rcases h with ⟨y, hy, e | e⟩ | ⟨c, hc, e⟩
    · exact out_ne_field hO hy (q.tcbs y hy) (K := 3576#u64) (by simp) (by rw [e]; rfl)
    · exact out_ne_field hO hy (q.tcbs y hy) (K := 3584#u64) (by simp) (by rw [e]; rfl)
    · exact out_ne_node hO hc (q.nodes c hc) (by rw [debug_val]; omega) (by rw [e])
  · exact fun hp => hvr.vc b (Or.inl hp) h
  · intro hp
    exact out_ne_field (q.omega b (hvr.om b (Or.inl hp))) hy (q.tcbs y hy) hK (by rw [e])

variable (st) in
/-- **A word of the object of a non-device `Frame` cap of an `OS` slot** (module docstring). -/
def FrCw (OS : Set U64) (s0 : S) (b : U64) : Prop :=
  ∃ y ∈ OS, ∃ ptr size rights x1 x2 x3 x4 bits, capA st s0 y = .Frame ptr size rights false x1 x2 x3 x4 ∧
    capability.FrameSize.bits size = ok bits ∧ ptr.val ≤ b.val ∧ b.val < ptr.val + 2 ^ bits.val

/-- **No `FrCw` word is a placed `VsR` word** (module docstring). -/
theorem FrCw.notVsR {Ub Pt : Set U64} {kb : U64} {s0 : S}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub kb Pt) (hf : FrUb st Ub OS s0) {b : U64}
    (h : FrCw st OS s0 b) : ¬ VsR kb Pt b := fun hv => by
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, h1, h2⟩ := h
  exact hvr.ub b hv (hf y hy ptr size rights x1 x2 x3 x4 hc bits hb b (hvr.al b hv) h1 h2)

/-- `FrCw` read at a later state keeping the caps of `OS`. -/
theorem FrCw.keepO {s0 s1 : S} (k : OSKeep st OS s0 s1) {b : U64} (h : FrCw st OS s0 b) : FrCw st OS s1 b := by
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, h1, h2⟩ := h
  exact ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, by rw [k.capA hy]; exact hc, hb, h1, h2⟩

/-- **A footprint inside `DfW ∨ TkW ∨ FrCw` keeps every placed `VsR` word**, given its `¬ AsW` (module docstring). -/
theorem ArmVsK.ofFoot {Ko : Set Nat} {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {W : U64 → Prop} {s0 s : S} (hH : HeapOK H) (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq)
    (w : WritesIn st s0 s W)
    (hW : ∀ b, W b → DfW st H.tcbs Cs H.frame H.scBits Ko s0 b ∨ TkW st H Cs Vc s0 b ∨ FrCw st OS s0 b)
    (hA : ∀ b, W b → ¬ AsW (L.ksb s0) b) : ArmVsK st H OS Vc s0 s :=
  ArmVsK.ofW w fun _ _ hvr hf b hb hv => by
    rcases hW b hb with h | h | h
    · exact Or.elim hv (DfW.notPtW q hvr h) (hA b hb)
    · exact Or.elim hv (TkW.notPtW hH q hvr h) (hA b hb)
    · exact FrCw.notVsR hvr hf h hv

/-! ## The zero records (`VsWr.zero`): Page / PageTable Unmap -/

variable (st) in
/-- **The zero form of the clause**: every placed `VsR` word kept or `0` (the unmapping arms; `ArmVsZ.toVs`). -/
def ArmVsZ (H : Heap) (OS Vc : Set U64) (s0 s : S) : Prop :=
  L.ksb s = L.ksb s0 ∧ ∀ Ub Pt, VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s0) Pt → FrUb st Ub OS s0 →
    ∀ b, VsR (L.ksb s0) Pt b → L.mem s b = L.mem s0 b ∨ L.mem s b = 0#u64

theorem ArmVsZ.toVs {s0 s : S} (h : ArmVsZ st H OS Vc s0 s) : ArmVs st H OS Vc s0 s :=
  ⟨h.1, fun Ub Pt hvr hf b hb => (h.2 Ub Pt hvr hf b hb).imp id fun e => Or.inl e⟩

theorem ArmVsK.toZ {s0 s : S} (h : ArmVsK st H OS Vc s0 s) : ArmVsZ st H OS Vc s0 s :=
  ⟨h.1, fun Ub Pt hvr hf b hb => Or.inl (h.2 Ub Pt hvr hf b hb)⟩

/-- Two zero steps, the second with every placement's `FrUb` carried (e.g. `OSKeep`, `CapInv.keepO`). -/
theorem ArmVsZ.trans {s1 s2 s3 : S} (h1 : ArmVsZ st H OS Vc s1 s2)
    (hF : ∀ Ub, FrUb st Ub OS s1 → FrUb st Ub OS s2) (h2 : ArmVsZ st H OS Vc s2 s3) :
    ArmVsZ st H OS Vc s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun Ub Pt hvr hf b hb => ?_⟩
  have hvr2 : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s2) Pt := by rw [h1.1]; exact hvr
  have hb2 : VsR (L.ksb s2) Pt b := by rw [h1.1]; exact hb
  rcases h2.2 Ub Pt hvr2 (hF Ub hf) b hb2 with e | e
  · rw [e]; exact h1.2 Ub Pt hvr hf b hb
  · exact Or.inr e

/-- **A zero stretch, then a step writing only `OS` slot words** (the in-place cap write closing an unmapping). -/
theorem ArmVsZ.thenOS {s0 s1 s2 : S} {W : U64 → Prop} (h : ArmVsZ st H OS Vc s0 s1) (w : WritesIn st s1 s2 W)
    (hW : ∀ b, W b → InOS OS b) : ArmVsZ st H OS Vc s0 s2 := by
  refine ⟨w.1.trans h.1, fun Ub Pt hvr hf b hb => ?_⟩
  have e : L.mem s2 b = L.mem s1 b :=
    w.2.2 b (hvr.al b hb) fun hw => hvr.os b hb (hW b hw)
  rw [e]; exact h.2 Ub Pt hvr hf b hb

variable (st) in
/-- **Every `PtW Pt0` word kept or `0`** (the carry of the unmapping walks over the decode's own table set). -/
def PtZ (Pt0 : Set U64) (s0 s : S) : Prop :=
  ∀ b, PtW Pt0 b → L.mem s b = L.mem s0 b ∨ L.mem s b = 0#u64

theorem PtZ.refl {Pt0 : Set U64} (s : S) : PtZ st Pt0 s s := fun _ _ => Or.inl rfl

theorem PtZ.trans {Pt0 : Set U64} {s1 s2 s3 : S} (h1 : PtZ st Pt0 s1 s2) (h2 : PtZ st Pt0 s2 s3) :
    PtZ st Pt0 s1 s3 := fun b hb => by
  rcases h2 b hb with e | e
  · rw [e]; exact h1 b hb
  · exact Or.inr e

/-- A step keeping the `VsR` words is a `PtZ` step (the caller's restart, `vsk_sts`). -/
theorem PtZ.ofKeep {Pt0 : Set U64} {kb : U64} {s s' : S} (h : VsKeep st kb Pt0 s s') : PtZ st Pt0 s s' :=
  fun b hb => Or.inl (h b (Or.inl hb))

/-- A QueueVsTy `Wr0` step (one zero write into a `PtW Pt0` word) is a `PtZ` step. -/
theorem PtZ.wr0 {Pt0 : Set U64} {s s' : S} (hal : ∀ b, PtW Pt0 b → Aligned b) (h : Wr0 st Pt0 s s') :
    PtZ st Pt0 s s' := by
  rcases h with rfl | ⟨b0, hb0, rfl⟩
  · exact PtZ.refl _
  · intro b hb
    by_cases e : b = b0
    · subst e; exact Or.inr (L.mem_wr_same (hal b hb))
    · exact Or.inl (L.mem_wr_ne (hal b0 hb0) (hal b hb) fun hv => e (UScalar.eq_of_val_eq hv).symm)

/-- `zero(p, 4096)` (not wrapping) is a `PtZ` step. -/
theorem PtZ.zr {Pt0 : Set U64} {s : S} {p : U64} (hal : ∀ b, PtW Pt0 b → Aligned b) (ha : Aligned p)
    (hw : p.val + 4096 ≤ 2 ^ 64) : PtZ st Pt0 s (L.zr s p 4096#u64) := fun b hb => by
  have h4096 : (4096#u64).val % 8 = 0 := by simp
  have hw' : p.val + (4096#u64).val ≤ 2 ^ 64 := by simpa using hw
  rw [L.mem_zr _ _ _ _ ha h4096 hw' (hal b hb)]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **A DFB step over `PtW Pt0` whose `PtW Pt0` words are kept or zeroed is a zero step at every placement**
(`DfW.notPtW`, its `¬ AsW` passed in). -/
theorem ArmVsZ.ofDZ {Ko : Set Nat} {X Pt0 : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {s0 s : S} (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s0 Q Rq)
    (w : WritesIn st s0 s (fun b => DfW st H.tcbs Cs H.frame H.scBits Ko s0 b ∨ PtW Pt0 b))
    (hA : ∀ b, DfW st H.tcbs Cs H.frame H.scBits Ko s0 b → ¬ AsW (L.ksb s0) b)
    (Z : PtZ st Pt0 s0 s) : ArmVsZ st H OS Vc s0 s := by
  refine ⟨w.1, fun Ub Pt hvr _ b hb => ?_⟩
  by_cases hw : DfW st H.tcbs Cs H.frame H.scBits Ko s0 b ∨ PtW Pt0 b
  · rcases hw with hd | hp
    · exact absurd hb fun hv => Or.elim hv (DfW.notPtW q hvr hd) (hA b hd)
    · exact Z b hp
  · exact Or.inl (w.2.2 b (hvr.al b hb) hw)

/-! ## The access-flag record (`VsWr.af`): TestAndClearAccessed -/

/-- Clearing then setting a mask's bits is setting them. -/
theorem andn_or_self (v m : U64) : ((v &&& ~~~ m) ||| m) = (v ||| m) := by
  rw [UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not]
  cases v.bv.getLsbD i <;> cases m.bv.getLsbD i <;> simp

/-- **TestAndClearAccessed's `fetch_and(pte, !D_AF)`** (vspace.rs:970) is an `af` step at every placement. -/
theorem ArmVs.ofAf {s : S} {x : U64} (hal : Aligned x) :
    ArmVs st H OS Vc s (L.wr s x (L.mem s x &&& ~~~1024#u64)) := by
  refine ⟨L.ksb_wr _ _ _, fun Ub Pt hvr _ b hb => ?_⟩
  by_cases e : b = x
  · subst e
    exact Or.inr (Or.inr (Or.inl (by rw [L.mem_wr_same hal, andn_or_self])))
  · exact Or.inl (L.mem_wr_ne hal (hvr.al b hb) fun hv => e (UScalar.eq_of_val_eq hv).symm)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
