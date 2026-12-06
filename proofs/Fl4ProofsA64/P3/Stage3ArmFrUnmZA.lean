/-
P3 (AArch64, merge line, D8 step 5 (ii)): **the ASID-0 `ARMPageUnmap` arms** (`page_unmapZ_decJA`: a plain frame mapped
with ASID 0; `page_unmapS2Z_decJA`: the same for a Stage-2 frame). FL4 skips the unmap and writes the unmapped cap, the
spec's unmap is a no-op, so the arm is the Restart and one in-place cap write: `of_restartCurA` then `of_capFrame`, as
`frameUnmapUA`, but the old cap is a *mapped* frame, so J7 is not derived: it and `SysL` at the final state are the arm
hypothesis `fin` (T3). `UnmPtSpecA.ofFrUnmMA` gives J9 and `SchedPageA.backA` the buffer placement.

`JStage3A.frameClearZA` is the common core; the FL4 decode equation and the spec perform membership of each arm are
supplied by the caller's `hD` / `hPf` (the arm's `page_unmap0_eqA` / `page_unmapS20_eqA` and `perfPgUnmapM_memA` /
`perfS2Unmap0_memA`).

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmFrUnmMA
import Fl4ProofsA64.P3.UnmapPtS1JA
import Fl4ProofsA64.P3.VsTopFrA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a cap-only unmap of a mapped frame** (module docstring). -/
theorem JStage3A.frameClearZA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt va : U64) (sz : capability.FrameSize) (dev isEpt : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true isEpt 0#u64 va)
    {D : S → Prop} {Pf : Fl4SpecA64.Tcb → Fl4SpecA64.State Unit → Prop}
    (hD : ∀ s1 s3, sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s1 →
      obj.Slot.set_cap st (cslotAddrA cte) s1 (.Frame fp sz rt dev false false 0#u64 0#u64) = ok s3 → D s3)
    (hPf : ∀ (x : Fl4SpecA64.Tcb) (σ3 : Fl4SpecA64.State Unit) c', σ.kheap σ.curThread = some (.tcb x) →
      CapEqA (.Frame fp sz rt dev true isEpt 0#u64 va) c' →
      (c', stUpdA σ σ.curThread x .restart) ∈ (Fl4SpecA64.getCap (Z := Unit) cte (stUpdA σ σ.curThread x .restart)).1 →
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit)
        (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) cte
        (stUpdA σ σ.curThread x .restart)).1 → Pf x σ3)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) →
      obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART)
        (.Frame fp sz rt dev false false 0#u64 0#u64) = ok s3 →
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit)
        (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) cte
        (stUpdA σ σ.curThread x .restart)).1 →
      SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧ J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧ D s3 ∧ Pf x σ3 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hx : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot J.j.1.place)
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  obtain ⟨x, hk, heq, hset, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have c1 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte) =
      .Frame fp sz rt dev true isEpt 0#u64 va := (hOS1.capA hx).trans hcap
  obtain ⟨c', hg, hP0, hceq⟩ := StateRelA.getAbsA J1.j.1.st hab
  have c1' : capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte) =
      .Frame fp sz rt dev true isEpt 0#u64 va := c1
  rw [c1'] at hP0 hceq
  obtain ⟨hr1, hr3, -, hov⟩ := hP0
  have hEnc0 : CapRt.EncWf (capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte)) :=
    CapRt.decodeF_encWf _ _
  rw [c1'] at hEnc0
  have hcan : CapRt.Canonical fp ∧ rt.val < 4 := by
    cases isEpt <;> (simp only [CapRt.EncWf] at hEnc0; exact ⟨hEnc0.1, hEnc0.2.1⟩)
  have hEnc : CapRt.EncWf (.Frame fp sz rt dev false false 0#u64 0#u64) := by
    simp only [CapRt.EncWf]; exact ⟨hcan.1, hcan.2, by simp, Or.inl fun j hj _ => by simp⟩
  have hca : CapRelA (.Frame fp sz rt dev false false 0#u64 0#u64)
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨⟨hr1, hr3, by simp, hov⟩, rfl⟩
  have hok : CapObjOkA Z (.Frame fp sz rt dev false false 0#u64 0#u64) :=
    ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), (by intro h; cases h)⟩
  have hTr : TreeA st OS Z.G.chains Z.G.par (L.wr s (stA (L.curW s)) sched.TS_RESTART) :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) y = .Null :=
    J1.j5.2.2
  have E1 := J1.toJEntA
  have hN := bxi_nodes E1.sys.ent.bxi
  have hirq : CapOkA (stUpdA σ σ.curThread x .restart).interruptIrqNode cte
      (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) := by
    refine ⟨fun irq hlt e => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
    have obj : ∃ o ac, (stUpdA σ σ.curThread x .restart).kheap cte.1 = some o ∧
        Fl4SpecA64.capOf o cte.2 = some ac ∧
        CapRelA (capAtA (L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART)) (cslotAddrA cte)) ac := by
      obtain ⟨o, idx⟩ := cte
      obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hab
      · simp only at e1 hc; subst e1
        obtain ⟨cs, hk, -, hr⟩ := J1.j.1.st.cnode p _ hc
        obtain ⟨ac, hac, hrel⟩ := hr idx rfl
        exact ⟨_, ac, hk, hac, hrel⟩
      · simp only at e1 e2; subst e1 e2
        obtain ⟨y, hk, hr⟩ := J1.j.1.st.tcb p ht
        obtain ⟨ac, hac, hrel⟩ := hr i hi
        refine ⟨_, ac, hk, hac, ?_⟩
        unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel
    obtain ⟨o, ac, hko, hco, hrel⟩ := obj
    rw [e] at hko
    rw [c1'] at hrel
    rcases J1.sinv.irqN.slot irq hlt o _ ac hko hco with rfl | ⟨_, _, _, rfl⟩
    · cases isEpt <;> cases hrel.2
    · cases isEpt <;> cases hrel.2
  have hsci : NoIdleCapV m n (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) :=
    ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  obtain ⟨s2, σ2, hs2, hσ2, HSsk, -, J2⟩ := J1.of_capFrame (hpt := fun _ _ _ h => by cases h) RS.sub
    (footNOff_ksA rfl rfl (footN_offA E1)) (footNAl_ksA rfl rfl (FootNA.aligned E1.j.1 hN E1.scAl E1.ap.vcAl))
    cte hab hEnc hca hTr hnul (fun h => by cases h) (by rw [c1]; exact fun h => by cases h)
    (c := .Frame fp sz rt dev false false 0#u64 0#u64) (by rw [c1]; exact .frame ..) hok hirq hsci (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    (fun s2 σ2 hs2 hσ2 HS w jx hc2 => by
      obtain ⟨hsl, hsy, hj7⟩ := fin x s2 σ2 hk hs2 hσ2
      obtain ⟨hcx, hco⟩ := capA_setCapA hO hx hEnc hs2
      have hbk : ∀ u ∈ OS, ∀ c, capA st s2 u = c → (∀ p sz r d mp e a v, c ≠ .Frame p sz r d mp e a v) →
          capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) u = c := fun u hu c hc hn => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx] at hc; exact absurd hc.symm (hn _ _ _ _ _ _ _ _)
        · rw [hco u hu e] at hc; exact hc
      have hMs2 : ∀ u ∈ OS, MapAlikeA (capA st s2 u)
          (capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) u) := fun u hu => by
        by_cases e : u = cslotAddrA cte
        · subst e; rw [hcx, c1]; exact .frame ..
        · rw [hco u hu e]; exact .refl _
      have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
        RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
      have wA : WritesIn st (L.wr s (stA (L.curW s)) sched.TS_RESTART) s2
          (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
      have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
        fun b hb => os_capw hO hb.1 hb.2
      obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
      have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem (L.wr s (stA (L.curW s)) sched.TS_RESTART) (ibWordA t) :=
        fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
      obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
      have hksw : L.ksb s2 = L.ksb (L.wr s (stA (L.curW s)) sched.TS_RESTART) := w.1
      have hsp : ∀ q', SchedPageA st Z OS s2 q' →
          SchedPageA st Z OS (L.wr s (stA (L.curW s)) sched.TS_RESTART) q' := fun q' h => SchedPageA.backA hbk h
      exact
        { sysl := hsl
          symL := hsy
          unmPt := UnmPtSpecA.ofFrUnmMA (Pt := Pt) (σu := stUpdA σ σ.curThread x .restart) hbk
            (fun q' hq i hi => Or.inl (w.mem_eq (vr.al _ (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
              by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩))
              (fun h => J1.vsr_offCapWA vr (Or.inl ⟨q', hq, core.num.U64.wrapping_mul i 8#u64,
              by rw [wm8_valA hi]; omega, by rw [wm8_valA hi]; omega, rfl⟩) h)))
            link hksw w.2.1 (InvXA.refl _)
            (fun q' ao h => HS.keep (σ := stUpdA σ σ.curThread x .restart) h (fun _ _ e => by cases e)
              (fun _ e => by cases e)) J1.unmPt
          bufOff := ⟨J1.bufOff.os, fun b hb => by rw [hksw]; exact J1.bufOff.vs b hb,
            fun b hb q' hq => J1.bufOff.page b hb q' (hsp q' hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepF fun t ht hO _ _ r x1 x2 x3 x4 e => ⟨ht, hO, by
            by_cases e1 : sbWordA t = cslotAddrA cte
            · rw [e1, c1] at e; cases e; exact ⟨_, _, _, _, _, by rw [e1]; exact hcx⟩
            · exact ⟨r, x1, x2, x3, x4, by rw [hco _ hO e1]; exact e⟩⟩⟩
          bufCover := BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
            (fun t ht => (J1.j.1.thT t).2 ht) HS ib (fun t ht => hMs2 _ (sbS t ht))
          bufNative := BufNativeA.mapA J1.bufNative (fun t ht q' sz' rr dv' m' e' a'' v' h => by
            by_cases e1 : sbWordA t = cslotAddrA cte
            · rw [e1, hcx] at h; cases h; rfl
            · rw [hco _ (sbS t ht) e1] at h
              have hn := J1.bufNative t ht
              rw [bufSlot_eqA, capAtA_eq (st := st), h] at hn
              exact hn)
          j7 := hj7 })
  have hc'' : (c', stUpdA σ σ.curThread x .restart) ∈
      (Fl4SpecA64.getCap (Z := Unit) cte (stUpdA σ σ.curThread x .restart)).1 := hg
  exact ⟨x, s2, σ2, hk, hset, hD _ _ heq hs2, hPf x σ2 c' hk hceq hc'' hσ2, J2,
    Sched.BodyKeepA.ofSlot HSsk (setCap_keepsA hσ2).2.2⟩


/-- **`ARMPageUnmap` of a mapped frame with ASID 0, plain** (module docstring). -/
theorem JStage3A.frameUnmapZA
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (length buf : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true false 0#u64 va)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) →
      obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART)
        (.Frame fp sz rt dev false false 0#u64 0#u64) = ok s3 →
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit)
        (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) cte
        (stUpdA σ σ.curThread x .restart)).1 →
      SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧ J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true false 0#u64 va) call buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have e0 : (0#u64 : U64).val = 0 := rfl
  obtain ⟨x, s3, σ3, hk, hset, hD, hP, J3, K3⟩ := JStage3A.frameClearZA (ar := ar) (nA := nA) J RS hnvm cte hab fp rt va sz dev
    false hcap
    (D := fun s3 => vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
      (.Frame fp sz rt dev true false 0#u64 va) call buf ex = ok (core.result.Result.Ok (), s3, a))
    (Pf := fun x σ3 => (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performPageInvocation (Z := Unit)
        (.pageUnmap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) cte) (stUpdA σ σ.curThread x .restart)).1)
    (fun s1 s3 heq hsc => by
      rw [page_unmap0_eqA ar s a length (cslotAddrA cte) fp rt va sz dev call buf ex, heq, bind_ok, hsc, bind_ok])
    (fun x σ3 c' hk hceq hg hσ3 => by
      have hu0 : ((), stUpdA σ σ.curThread x .restart) ∈ (Fl4SpecA64.unmapPage (Z := Unit) (frameSizeOfA sz)
          (BitVec.ofNat 16 (0#u64 : U64).val) va.bv (specPtr fp) (stUpdA σ σ.curThread x .restart)).1 := by
        rw [e0]; exact unmapPage_zeroA _ _ _ _
      rw [← hceq] at hg
      exact perfPgUnmapM_memA (R := vmRightsOfA rt) (dev := dev) hu0 hg hσ3)
    fin
  exact ⟨x, s3, σ3, hk, hset, hD, hP, J3, K3⟩

/-- **`ARMPageUnmap` of a mapped frame with ASID 0, Stage-2** (module docstring). -/
theorem JStage3A.frameUnmapS2ZA
    {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM) (length buf : U64) (call : Bool)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte)
    (fp rt va : U64) (sz : capability.FrameSize) (dev : Bool)
    (hcap : capA st s (cslotAddrA cte) = .Frame fp sz rt dev true true 0#u64 va)
    (fin : ∀ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) →
      obj.Slot.set_cap st (cslotAddrA cte) (L.wr s (stA (L.curW s)) sched.TS_RESTART)
        (.Frame fp sz rt dev false false 0#u64 0#u64) = ok s3 →
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit)
        (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)) cte
        (stUpdA σ σ.curThread x .restart)).1 →
      SysL st H Z.Cs OS ia ie s3 ∧ SymL st H Z.Cs s3 ∧ J7A st (J7R2A st ar nA) Z H OS s3 σ3 m) :
    ∃ (x : Fl4SpecA64.Tcb) (s3 : S) (σ3 : Fl4SpecA64.State Unit), σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
        (.Frame fp sz rt dev true true 0#u64 va) call buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
        (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte) (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have e0 : (0#u64 : U64).val = 0 := rfl
  obtain ⟨x, s3, σ3, hk, hset, hD, hP, J3, K3⟩ := JStage3A.frameClearZA (ar := ar) (nA := nA) J RS hnvm cte hab fp rt va sz dev
    true hcap
    (D := fun s3 => vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length (cslotAddrA cte)
      (.Frame fp sz rt dev true true 0#u64 va) call buf ex = ok (core.result.Result.Ok (), s3, a))
    (Pf := fun x σ3 => (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
        (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) cte) (stUpdA σ σ.curThread x .restart)).1)
    (fun s1 s3 heq hsc => by
      rw [page_unmapS20_eqA ar s a length (cslotAddrA cte) fp rt va sz dev call buf ex, heq, bind_ok, hsc, bind_ok])
    (fun x σ3 c' hk hceq hg hσ3 => by
      have hu0 : ((), stUpdA σ σ.curThread x .restart) ∈ (Fl4SpecA64.extUnmapPage (Z := Unit) .stage2
          (frameSizeOfA sz) (BitVec.ofNat 16 (0#u64 : U64).val) va.bv (specPtr fp) (stUpdA σ σ.curThread x .restart)).1 := by
        rw [e0]; exact extUnmapPage_zeroA _ _ _ _
      exact perfS2Unmap0_memA (R := vmRightsOfA rt) (dev := dev) (cte := cte) hu0 hσ3)
    fin
  exact ⟨x, s3, σ3, hk, hset, hD, hP, J3, K3⟩

end

end

end Fl4ProofsA64.P3
