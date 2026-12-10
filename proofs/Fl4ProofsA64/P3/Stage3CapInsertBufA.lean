/-
P3 (aarch64, A64-P3 Lift 3b labels, SetIPCBuffer ≠ 0, step 3): **`JStage3A` across the slot-2 `cdt::insert`, growing `Bf`**.

`JStage3A.capInsertTcbBufA` is `capInsertTcbSlotA` for the buffer slot 2 of a TCB: the tracked set grows to
`insert (w, specPtr w) Bf` (`of_capDerivBfA`, `bfSpec_insertA`), with the placement of the new words from step 2
(`Stage3BufNewA`). Plain hypotheses (no named premise): `hl` / `hag` (step 2's post-delete hypotheses at the state
before the insert), `hnc` (the inserted cap is a native non-device frame, aligned to its size, whose range holds the 128
words), and `hibw` / `hspec` (the buffer word `[t0 + 3512]` and the spec TCB's `tcbIpcBuffer` already hold `w`: what the
`setIpcBuf` step before the insert establishes). `hth` (typed-heap cover) is derived from `FrThA` (`JStage3A.bufThA`) and
`hlk` (the lookup returns the new pair) from `lookup_newBufA` (`Stage3BufLookupA`): neither is a hypothesis any more.

New module.
-/
import Fl4ProofsA64.P3.Stage3BufNewA
import Fl4ProofsA64.P3.Stage3BufLookupA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **The typed-heap cover of a live buffer** from `FrThA`: each word lies in the `other` object of its frame cap. -/
theorem JStage3A.bufThA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {w : U64} (hl : BufLiveA st OS s w) :
    ∀ k : U64, k.val < 128 → ∃ p len, Z.th p = some (.other len) ∧ p.val ≤ (bufW w k).val ∧
      (bufW w k).val < p.val + len := fun k hk => by
  obtain ⟨u, hu, ptr, size, rights, x1, x2, x3, x4, bits, hc, hb, h1, h2⟩ := hl.2.2 k hk
  obtain ⟨b0, len, hb0, g1, g2⟩ := J.frTh u hu ptr size rights x1 x2 x3 x4 bits hc hb
  exact ⟨b0, len, hb0, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a `cap_insert` of a derived frame cap into slot 2 of a TCB, growing the tracked buffers**
(module docstring). -/
theorem JStage3A.capInsertTcbBufA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    {t0 : U64} (ht0 : Z.th t0 = some .tcb) (hsd : sd = (specPtr t0, tcbCnodeIndex 2))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirqB : ∀ i, capA st s (cslotAddrA ss) = .IrqHandler i → nc = .IrqHandler i)
    (hirqN : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler i)
    (hirqA : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc) (hsci : NoIdleCapV m n anc)
    {w : U64} (hl : BufLiveA st OS s w)
    (hag : ∀ k : U64, k.val < 128 →
      (L.mem s (bufW w k)).bv = loadWordAt σ.machineState.underlyingMemory (specPtr (bufW w k)))
    {baddr : U64}
    (hnc : ∃ ptr size rights x1 x3 x4 bits, nc = .Frame ptr size rights false x1 false x3 x4 ∧ size.bits = ok bits ∧
      ptr.val % 2 ^ bits.val = 0 ∧ w = bufAddrOfA ptr baddr bits ∧ baddr.val % 1024 = 0)
    (hibw : L.mem s (ibWordA t0) = baddr)
    (hspec : ∀ x, σ.kheap (specPtr t0) = some (.tcb x) → x.tcbIpcBuffer = baddr.bv)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp (insert (w, specPtr w) Bf) stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m := by
  have hi : 2 < tcbSlotsA := by simp [tcbSlotsA]
  have hAd : AbsSlotA Z.th sd := by subst hsd; exact ⟨t0, rfl, Or.inr ⟨ht0, 2, hi, rfl⟩⟩
  have hkd : σ.kheap sd.1 ≠ none := by
    obtain ⟨x', hk', -⟩ := J.j.1.st.tcb t0 ht0
    rw [hsd]; simp [hk']
  have hsd1 : ∀ c < n, sd ≠ (m.idleThreadOf c, tcbCnodeIndex 1) := fun c hc e => by
    have h21 : tcbCnodeIndex 2 = tcbCnodeIndex 1 := by rw [hsd] at e; exact congrArg Prod.snd e
    exact absurd ((tcbIdx_eq (by simp [tcbSlotsA]) (by simp [tcbSlotsA])).1 h21) (by decide)
  obtain ⟨s2, σ2, hs2, hm, hbk, scF, P⟩ := JStage3A.capInsertPartsA (J := J) ss sd hCs hAd hkd hsd1 hsn hdn hdc hwf hanc
    hw hn hD hrd hal hk hsh hsh1 hbd1 hbd hirqB hirqN hirqA hz hut hdo hcv hsci symL sysl j7
  obtain ⟨w0, F, HS, W, hms, hcdtS, horig, origLive, nullOrig, hsc, jx, sinv, j5', hvt, ek, ed, hfull⟩ := P
  have hO : OSOK H.tcbs H.omega H.frame OS := J.sys.ent.os
  have hP := J.j.1.place
  have E1 := J.toJEntA
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  have eaB : ∀ t, cslotAddrA (specPtr t, tcbCnodeIndex 2) = sbWordA t := fun t => by
    unfold cslotAddrA
    rw [ofBl_tcbIdx 2 (by omega)]
    exact Endp.bufSlot_eqA t
  have esd : cslotAddrA sd = sbWordA t0 := by rw [hsd]; exact eaB t0
  have ht0T : t0 ∈ Z.T := (J.j.1.thT t0).1 ht0
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w0
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    J.j5.2.1 _ ⟨t, Or.inr ⟨(J.j.1.thT t).2 ht, 2, hi, (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, t ≠ t0 → capA st s2 (sbWordA t) = capA st s (sbWordA t) := fun t ht hne =>
    ek _ (sbS t ht) (cnSlot_ne_sbA hP hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) (by
      rw [← eaB t]
      intro e
      have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 2) := ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 2, hi, rfl⟩⟩
      have e2 := cslotAddrA_inj hP hA hAd e
      rw [hsd] at e2
      exact hne (specPtr_inj (congrArg Prod.fst e2)))
  have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s (ibWordA t) :=
    fun t ht => fld t (by rw [J.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  obtain ⟨ptr, size, rights, x1, x3, x4, bits, hncE, hbits, hal, hwE, hbd⟩ := hnc
  have hrk := bufAddr_rangeA (frame_bitsLtA hbits) hal hbd
  rw [← hwE] at hrk
  have hrange : ∀ k : U64, k.val < 128 → ptr.val ≤ (bufW w k).val ∧ (bufW w k).val < ptr.val + 2 ^ bits.val :=
    fun k hk => by
      rw [bufW_valLiveA hl.2.1 hk]
      omega
  have capNew : capA st s2 (sbWordA t0) = nc := by rw [← esd]; exact ed
  -- the buffer lookups: other TCBs by `mapA`, the target by `hlk`
  have bufCoverO : BufCover st {t | t ∈ Z.T ∧ t ≠ t0} Bf s2 σ2 := by
    refine BufCover.mapA (th := Z.th) (T := {t | t ∈ Z.T ∧ t ≠ t0}) ?_ ?_ J.j.1.st jx.1.st
      (fun t ht => (J.j.1.thT t).2 ht.1) HS (fun t ht => ib t ht.1)
      (fun t ht => by rw [sbK t ht.1 ht.2]; exact .refl _)
    · intro t ht x b sb w' hx hb hl'
      exact J.bufCover t ht.1 x b sb w' hx hb hl'
    · exact fun t ht => J.bufNative t ht.1
  have bufCover : BufCover st Z.T (insert (w, specPtr w) Bf) s2 σ2 := by
    intro t ht x b sb w' hx hb hl'
    by_cases e : t = t0
    · rw [e] at hx hl'
      have hxb : x.tcbIpcBuffer = baddr.bv := by
        obtain ⟨x0, hx0, -⟩ := J.j.1.st.tcb t0 ht0
        have hbuf0 := hspec x0 hx0
        rcases HS.kh (specPtr t0) with e1 | ⟨r, cs, cs', h1, -⟩ | ⟨y, y', h1, h2, hnc'⟩
        · rw [e1, hx0] at hx
          cases hx
          exact hbuf0
        · rw [hx0] at h1; cases h1
        · rw [hx0] at h1
          cases h1
          rw [h2] at hx
          cases hx
          have := congrArg Fl4SpecA64.Tcb.tcbIpcBuffer hnc'
          simpa [tcbNcA] using this.trans hbuf0
      obtain ⟨h1, h2⟩ := lookup_newBufA (st := st) jx.1.st ((J.j.1.thT t0).2 ht0T) hx
        (by rw [capNew, hncE]) hbits (by rw [ib t0 ht0T]; exact hibw) hxb b hb hl'
      rw [h1, h2, ← hwE]
      exact ⟨Or.inl rfl, hl.1⟩
    · have := bufCoverO t ⟨ht, e⟩ x b sb w' hx hb hl'
      exact ⟨Or.inr this.1, this.2⟩
  have bufNative : BufNativeA Z.T (L.mem s2) :=
    BufNativeA.mapA J.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
      by_cases e : t = t0
      · subst e
        rw [capNew, hncE] at h
        cases h
        rfl
      · rw [sbK t ht e] at h
        have hb := J.bufNative t ht
        rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
        exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      VsKeep st (L.ksb s) Pt s s2 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w0 (fun b hb => J.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } m OS s2 σ2 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J.j7
    exact UnmPtSpecA.derivA F HS w0.1 w0.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))), S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w0.1.symm w0.2.1.symm hf)), h.obj⟩) J.unmPt
  -- BufOffA at the grown set
  obtain ⟨hos, hvs, hpg, hvc, hvr⟩ := J.bufNewOffA hl
  have pinOld : ∀ bp ∈ Bf, BufPinA st Z.T OS s2 bp.1 := fun bp hbp =>
    (J.bufOff.pin bp hbp).keepF fun t ht hO' ptr' size' rights' y1 y2 y3 y4 hc => by
      by_cases e : t = t0
      · subst e
        rw [← esd, hdn] at hc
        cases hc
      · exact ⟨ht, hO', rights', y1, y2, y3, y4, (sbK t ht e).trans hc⟩
  have B0 : BufOffA st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } OS s2 Bf :=
    ⟨J.bufOff.os, fun b hb => by rw [w0.1]; exact J.bufOff.vs b hb,
      fun b hb q hq => J.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J.bufOff.vcw, pinOld⟩
  have bufOff := BufOffA.insertA B0 hos (fun k hk => by rw [w0.1]; exact hvs k hk)
    (fun k hk p hq o o1 o2 => hpg k hk p (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq) o o1 o2) hvc
    ⟨hl.2.1, t0, ht0T, sbS t0 ht0T, ptr, size, rights, x1, false, x3, x4, bits, by rw [capNew, hncE], hbits,
      fun k hk => ⟨bufW_alignedLiveA hl.2.1 hk, (hrange k hk).1, (hrange k hk).2⟩⟩
  have hfh : ∀ t ∈ Z.T, NullOrEp H (capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := fun t ht => by
    have eaF : cslotAddrA (specPtr t, tcbCnodeIndex 3) = slotIdx t layout.tcb.SLOT_FAULT_HANDLER := by
      unfold cslotAddrA
      rw [ofBl_tcbIdx 3 (by omega)]
      exact (slotIdx_fhA t).symm
    have ne : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ cslotAddrA sd := fun e => by
      rw [← eaF] at e
      have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 3) :=
        ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 3, by simp [tcbSlotsA], rfl⟩⟩
      have e2 := cslotAddrA_inj hP hA hAd e
      rw [hsd] at e2
      have e3 : tcbCnodeIndex 3 = tcbCnodeIndex 2 := congrArg Prod.snd e2
      exact absurd ((tcbIdx_eq (by simp [tcbSlotsA]) (by simp [tcbSlotsA])).1 e3) (by decide)
    rw [ek _ (J.j5.2.1 _ (isSlot_fhA ((J.j.1.thT t).2 ht)))
      (cnSlot_ne_fhA J.j.1.place hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) ne]
    exact J.fhOK t ht
  have vfh2 : VfhA st Z.T s2 := fun t ht => by
    have ne3 : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ cslotAddrA sd := fun e => by
      have eaF : cslotAddrA (specPtr t, tcbCnodeIndex 3) = slotIdx t layout.tcb.SLOT_FAULT_HANDLER := by
        unfold cslotAddrA
        rw [ofBl_tcbIdx 3 (by omega)]
        exact (slotIdx_fhA t).symm
      rw [← eaF] at e
      have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 3) :=
        ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 3, by simp [tcbSlotsA], rfl⟩⟩
      have e2 := cslotAddrA_inj hP hA hAd e
      rw [hsd] at e2
      have e3 : tcbCnodeIndex 3 = tcbCnodeIndex 2 := congrArg Prod.snd e2
      exact absurd ((tcbIdx_eq (by simp [tcbSlotsA]) (by simp [tcbSlotsA])).1 e3) (by decide)
    have ne4 : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ≠ cslotAddrA sd := fun e => by
      have eaT : cslotAddrA (specPtr t, tcbCnodeIndex 4) = slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER := by
        unfold cslotAddrA
        rw [ofBl_tcbIdx 4 (by omega)]
        exact (slotIdx_tmoA t).symm
      rw [← eaT] at e
      have hA : AbsSlotA Z.th (specPtr t, tcbCnodeIndex 4) :=
        ⟨t, rfl, Or.inr ⟨(J.j.1.thT t).2 ht, 4, by simp [tcbSlotsA], rfl⟩⟩
      have e2 := cslotAddrA_inj hP hA hAd e
      rw [hsd] at e2
      have e3 : tcbCnodeIndex 4 = tcbCnodeIndex 2 := congrArg Prod.snd e2
      exact absurd ((tcbIdx_eq (by simp [tcbSlotsA]) (by simp [tcbSlotsA])).1 e3) (by decide)
    rw [ek _ (J.j5.2.1 _ (isSlot_fhA ((J.j.1.thT t).2 ht)))
      (cnSlot_ne_fhA J.j.1.place hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) ne3,
      ek _ (J.j5.2.1 _ (isSlot_tmoA ((J.j.1.thT t).2 ht)))
      (cnSlot_ne_tmoA J.j.1.place hCs.1 hCs.2 ((J.j.1.thT t).2 ht)) ne4]
    exact J.vfh t ht
  have bfS := bfSpec_insertA J.bfSpec w
  exact ⟨s2, σ2, hs2, hm, hbk, scF, J.of_capDerivBfA (hsub := J.j5.2.1) (hnul := J.j5.2.2) (fhOK' := hfh) (vfh' := vfh2) (hvt := hvt)
    (symL := symL s2 hs2) w0 F HS W hms hoff hfal hcdtS horig origLive nullOrig hsc (sysl s2 hs2) jx sinv
    (J.ep.bufGrowA hl.2.1 hag) (J.bufNewPlaceA hl) (J.ipcPlace.growA (J.bufThA hl))
    (fun b hb => by
      rcases BufW_insertA.1 hb with ⟨k, hk, rfl⟩ | hb
      · exact hvr k hk
      · exact J.bufVs b hb) bfS bufCover bufNative unmPt bufOff j5' (j7 s2 σ2 hs2 hm)⟩

end

end

end Fl4ProofsA64.P3
