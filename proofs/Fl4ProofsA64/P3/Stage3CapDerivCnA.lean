/-
P3 (AArch64, E0.5c): **`JStage3A` across slot writes that are all CNode-slot writes** — the tail of the CNode Copy arm
(`capInsertGenA`, Stage3ArmCnCopyA) as a lemma over the *composite* of the writes, so a run of `cap_insert`s
(`DeriveSubframe`) reuses it: the buffer words / fault-handler words / tables are kept because every changed slot is a
CNode slot (`hkeepC`), and `of_capDerivA` is applied once.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmCnCopyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across CNode-slot writes** (module docstring). -/
theorem JStage3A.of_capDerivCnA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s s2 : S} {a : A}
    {σ σ2 : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {G' : MdbGhostA}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (w : WritesIn st s s2 (W7.CapW H.tcbs {b | InOS OS b} ∅))
    (F : CapsFromA st OS s s2) (HS : SpecSlotA σ σ2) (W : WfKeepA σ σ2) (hms : σ2.machineState = σ.machineState)
    (hkeepC : ∀ y ∈ OS, (¬ ∃ sl : Fl4SpecA64.CslotPtr, y = cslotAddrA sl ∧ ∃ ps, sl.1 = specPtr ps ∧
      Z.th ps = some (.cnode sl.2.length)) → capA st s2 y = capA st s y)
    (hcdtS : ∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0))
    (horig : ∀ x, σ2.isOriginalCap x = true → σ.kheap x.1 ≠ none ∨ σ.isOriginalCap x = true)
    (origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z.th sl)
    (nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false)
    (hsc : ∀ sl a, specCapAtA σ2 sl = some a → (∃ sl0, specCapAtA σ sl0 = some a) ∨ NoIdleCapV m n a)
    (hcn : ∀ sl c, specCapAtA σ2 sl = some c → specCapAtA σ sl = some c ∨ ∃ r cs, σ.kheap sl.1 = some (.cnode r cs))
    (symL : SymL st H Z.Cs s2) (sysl : SysL st H Z.Cs OS ia ie s2)
    (jx : JAtZAX (L := L) AR { Z with G := G' } s2 a σ2 m) (sinv : SInvXA σ2 m n)
    (j5 : J5A st { Z with G := G' } H OS s2 σ2 m)
    (j7 : J7A st (J7R2A st ar nA) { Z with G := G' } H OS s2 σ2 m) :
    JStage3A st AR { Z with G := G' } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
      s2 a σ2 m := by
  have J1 := J
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have E1 := J1.toJEntA
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  -- the buffer slots, the tables
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    J1.j5.2.1 _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, capA st s2 (sbWordA t) = capA st s (sbWordA t) := fun t ht =>
    hkeepC _ (sbS t ht) fun ⟨sl, e, ps, e1, hc⟩ =>
      cnSlot_ne_sbA hP e1 hc ((J1.j.1.thT t).2 ht) e
  have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s (ibWordA t) :=
    fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover : BufCover st Z.T Bf s2 σ2 := BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
    (fun t ht => (J1.j.1.thT t).2 ht) HS ib (fun t ht => by rw [sbK t ht]; exact .refl _)
  have bufNative : BufNativeA Z.T (L.mem s2) := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
    rw [sbK t ht] at h
    have hb := J1.bufNative t ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      VsKeep st (L.ksb s) Pt s s2 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := G' } m OS s2 σ2 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
    exact UnmPtSpecA.derivA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := G', S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J1.unmPt
  have bufOff : BufOffA st { Z with G := G' } OS s2 Bf :=
    ⟨J1.bufOff.os, fun b hb => by rw [w.1]; exact J1.bufOff.vs b hb,
      fun b hb q hq => J1.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J1.bufOff.vcw,
      fun bp hbp => (J1.bufOff.pin bp hbp).keepC rfl rfl fun t ht _ => sbK t ht⟩
  have hfh : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := fun t ht =>
    hkeepC _ (J1.j5.2.1 _ (isSlot_fhA ((J1.j.1.thT t).2 ht))) fun ⟨sl, e, ps, e1, hc⟩ =>
      cnSlot_ne_fhA hP e1 hc ((J1.j.1.thT t).2 ht) e
  have htmo : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := fun t ht =>
    hkeepC _ (J1.j5.2.1 _ (isSlot_tmoA ((J1.j.1.thT t).2 ht))) fun ⟨sl, e, ps, e1, hc⟩ =>
      cnSlot_ne_tmoA hP e1 hc ((J1.j.1.thT t).2 ht) e
  have hvt : IdleSlotNewA σ σ2 m n := IdleSlotNewA.of_cnodeA J1.sidle fun sl c h => by
    rcases hcn sl c h with h | ⟨r, cs, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, cs, hk⟩
  exact J1.of_capDerivA (hsub := J1.j5.2.1) (hnul := J1.j5.2.2) (hfh := hfh) (htmo := htmo) (hvt := hvt)
    (symL := symL) w F HS W hms hoff hfal hcdtS horig origLive nullOrig hsc sysl jx sinv bufCover
    bufNative unmPt bufOff j5 j7

end

end

end Fl4ProofsA64.P3
