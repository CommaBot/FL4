import Fl4Proofs.P3.MpDirtyJ

/-!
P3 (line mmuAD, Stage 3, ASIDControl MakePool): P3/XTopJointMakePool's and P3/MpDirtyJ's MakePool step
lemmas (`mp_objK`, `mp_keeps`, `mpBlkAfter`, `mp_utc`, `mp_sfree`, `mpStepJ`, `mpOObjAt`, `mpPlacedCAt`,
`mpRegionCAt`, `mpAddOKAt`, `destOff`) over `JAtZB` (the base of `VmEptState`), proofs as the native ones.
New file; no existing statement changed; no new premise.
-/

open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3
open fl4_core Classical Vs Notif Endp Ipc Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64}
variable {Lst : U64 → List U64} {D : Set U64}

/-- **The ASID-table word lies in no object of `H` but the `other` ones**
(`JAtZ.vsObjW`). -/
theorem JAtZB.atab_obj {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {hi : U64} (hh : hi.val < 2048) {q : U64} {k : P1.HKind} (hq : H q = some k) (hk : ∀ z, k ≠ .other z) :
    (atA (L.ksb s) hi).val < q.val ∨ q.val + 2 ^ k.bits ≤ (atA (L.ksb s) hi).val :=
  J.vsObjW ⟨J.scOut⟩ (Or.inr (Or.inl ⟨hi, hh, rfl⟩)) hq hk

theorem JAtZB.atab_al {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {hi : U64} (hh : hi.val < 2048) : P1.Aligned (atA (L.ksb s) hi) :=
  J.vsW_al (Or.inr (Or.inl ⟨hi, hh, rfl⟩))

/-- **A slot lies in a TCB or an `other` object of `H`** (`JAtZ.slot_in_H`
with the kinds). -/
theorem JAtZB.slot_in_H' {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {x : U64} (hx : IsSlot Z.th x) :
    ∃ p k, H p = some k ∧ (k = .tcb ∨ ∃ z, k = .other z) ∧ p.val ≤ x.val ∧ x.val + 32 ≤ p.val + 2 ^ k.bits := by
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  obtain ⟨p, i, hi, rfl⟩ := hx
  have hv := hi.val hJ.pl
  rcases hi with ⟨r, hp, hlt⟩ | ⟨hp, hlt⟩
  · refine ⟨p, .other (r + 5), hJ.cnode p r hp, Or.inr ⟨_, rfl⟩, by omega, ?_⟩
    simp only [P1.HKind.bits]
    have : 32 * (i + 1) ≤ 32 * 2 ^ r := by
      have : i + 1 ≤ 2 ^ r := hlt; omega
    rw [pow_add]; omega
  · refine ⟨p, .tcb, (hJ.tcb p).1 hp, Or.inl rfl, by omega, ?_⟩
    simp only [P1.HKind.bits]
    have : i < tcbSlots := hlt
    simp [tcbSlots] at this; omega

/-- **A word of an object of `H` other than a TCB or an `other` object is
kept by `MakePool`** (slots lie in TCBs and CNodes, `JAtZ.slot_in_H`; the
region holds no object of `H`; the table word by `JAtZ.atab_obj`). -/
theorem JAtZB.mp_objK {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s' : S} {p hi : U64} (hh : hi.val < 2048)
    (hw : ∀ b, P1.Aligned b → ¬ MpW Z.th p (L.ksb s) hi b → L.mem s' b = L.mem s b)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    {q : U64} {k : P1.HKind} (hq : H q = some k) (hko : ∀ z, k ≠ .other z) (hkt : k ≠ .tcb)
    {w : U64} (hal : P1.Aligned w) (g1 : q.val ≤ w.val) (g2 : w.val < q.val + 2 ^ k.bits) :
    L.mem s' w = L.mem s w := by
  have hP := J.xtop.rel.1
  refine mp_keep hP hw hal (fun x hx => ?_) ?_ ?_
  · obtain ⟨p', k', hp', hk', h1, h2⟩ := J.slot_in_H' hx
    have hne : q ≠ p' := by
      intro e; subst e; rw [hq] at hp'; cases hp'
      rcases hk' with e | ⟨z, e⟩
      · exact hkt e
      · exact hko z e
    have := J.kern.heap.disj q _ p' _ hq hp' hne
    omega
  · have := hHo q k hq; omega
  · intro e
    have := J.atab_obj hh hq hko
    rw [← e] at this; omega

/-- **The scheduler's words `MakePool` keeps**: the TCBs' `MCP`, `YIELD_TO`
and IPC-buffer words (off their slots, `SlotsApart`), the SCs' `REPLY`
words and every SC word below 128, the replies' links (`JAtZ.mp_objK`). -/
theorem JAtZB.mp_keeps {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s' : S} {p hi : U64} (hh : hi.val < 2048)
    (hw : ∀ b, P1.Aligned b → ¬ MpW Z.th p (L.ksb s) hi b → L.mem s' b = L.mem s b)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val) :
    (∀ t ∈ Z.T, L.mem s' (mcpA t) = L.mem s (mcpA t) ∧ L.mem s' (flagsA t) = L.mem s (flagsA t)) ∧ (∀ t ∈ Z.T, L.mem s' (P1.yieldA t) = L.mem s (P1.yieldA t)) ∧
    (∀ t ∈ Z.T, L.mem s' (tIpcBufA t) = L.mem s (tIpcBufA t)) ∧
    (∀ q ∈ Z.C, L.mem s' (P1.scReplyA q) = L.mem s (P1.scReplyA q)) ∧
    (∀ r ∈ Z.R, L.mem s' (P1.rPrevA r) = L.mem s (P1.rPrevA r) ∧ L.mem s' (P1.rNextA r) = L.mem s (P1.rNextA r)) ∧
    (∀ q z, H q = some (.sc z) → ∀ K : U64, K.val % 8 = 0 → K.val < 128 →
      L.mem s' (scW q K) = L.mem s (scW q K)) := by
  have hP := J.xtop.rel.1
  have hS := J.xtop.fin.1.1.1
  obtain ⟨Q, R0, hc, -⟩ := hS.lists
  have hT := hc.tcbs
  have hA := J.apart
  obtain ⟨Tr, Cq, hJ⟩ := J.jpl
  have tw : ∀ t ∈ Z.T, ∀ b : U64, P1.Aligned b → t.val + 256 ≤ b.val → b.val < t.val + 4096 →
      L.mem s' b = L.mem s b := by
    intro t ht b hb h1 h2
    have hHt : H t = some .tcb := J.zH.1 t ht
    refine mp_keep hP hw hb (fun x hx => by rcases (hA x hx).1 t ht with h | h <;> omega) ?_ ?_
    · have := hHo t _ hHt; simp only [P1.HKind.bits] at this; omega
    · intro e
      have := J.atab_obj hh hHt (fun _ e => by cases e)
      rw [← e] at this; simp only [P1.HKind.bits] at this; omega
  have scw : ∀ q z, H q = some (.sc z) → ∀ w : U64, P1.Aligned w → q.val ≤ w.val → w.val < q.val + 2 ^ z →
      L.mem s' w = L.mem s w := fun q z hq w hal g1 g2 =>
    J.mp_objK hh hw hHo hq (fun _ e => by cases e) (fun e => by cases e) hal g1 (by simpa only [P1.HKind.bits] using g2)
  refine ⟨fun t ht => ⟨tw t ht _ (mcpA_aligned hT ht) (by rw [mcpA_val hT ht]; omega) (by rw [mcpA_val hT ht]; omega),
      tw t ht _ (flagsA_aligned hT ht) (by rw [flagsA_val hT ht]; omega) (by rw [flagsA_val hT ht]; omega)⟩,
    fun t ht => tw t ht _ (yieldA_aligned hT ht) (by rw [yieldA_val hT ht]; omega) (by rw [yieldA_val hT ht]; omega),
    fun t ht => tw t ht _ (tIpcBufA_aligned (hT t ht)) (by rw [tIpcBufA_val (hT t ht)]; omega)
      (by rw [tIpcBufA_val (hT t ht)]; omega), fun q hq => ?_, fun r hr => ?_, fun q z hq K hK8 hK => ?_⟩
  · obtain ⟨xq, nq, hkq, hin⟩ := screply_obj hS hq
    have hHq := (hJ.sc q xq nq (J.c0 q hq) hkq).2
    exact scw q _ hHq _ (sc_reply_word hS hq).1 hin.1 hin.2
  · have hal := J.rp.align r hr
    have hHr : H r = some .reply := J.zH.2.2.1 r hr
    have k : ∀ a' : U64, (a'.val = r.val + 8 ∨ a'.val = r.val + 16) → L.mem s' a' = L.mem s a' := fun a' ha =>
      J.mp_objK hh hw hHo hHr (fun _ e => by cases e) (fun e => by cases e) (J.rp.aligned hr ha) (by omega)
        (by simp only [P1.HKind.bits]; omega)
    exact ⟨k _ (Or.inl (rPrevA_val hal)), k _ (Or.inr (rNextA_val hal))⟩
  · obtain ⟨hal, hv, hf⟩ := J.scW_in hq hK8 hK
    exact scw q z hq _ hal (by omega) (by omega)



/-- **P1's `BlkOK` after `MakePool`** at `H` grown by the pool's page: the
slot words are cap-slot words (`JAtZ.slotCapW`), the region's words the new
`other` object's (`Ω`, no frame word: no object of `H` there), the
ASID-table word untracked (`JAtZ.vsObjW`, `JAtZ.vsNodeW`). -/
theorem JAtZB.mpBlkAfter {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {p : U64} (Ad : P1.AddOKP st H (· = p) (.other 12) Cs s)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    {hi : U64} (hh : hi.val < 2048) {s' : S} (hw : P1.WritesIn st s s' (MpW Z.th p (L.ksb s) hi)) :
    P1.BlkOK st (P1.Heap.tcbs (hAddP H p)) Cs (P1.Heap.omega (hAddP H p)) (hAddP H p) (P1.Heap.frame (hAddP H p))
      (P1.Heap.replies (hAddP H p)) (P1.Heap.scs (hAddP H p)) (P1.Heap.ntfns (hAddP H p))
      (P1.Heap.scBits (hAddP H p)) Ac s' := by
  have B0 := P1.BlkOK.addOther Ad J.kern.heap J.blk
  have hw' : P1.WritesIn st s s' (fun b => P1.Aligned b ∧ MpW Z.th p (L.ksb s) hi b) :=
    ⟨hw.1, hw.2.1, fun b hb hn => hw.2.2 b hb fun h => hn ⟨hb, h⟩⟩
  have hT : P1.Heap.tcbs (hAddP H p) = P1.Heap.tcbs H := Ad.tcbs_eq (by simp)
  have hF : P1.Heap.frame (hAddP H p) = P1.Heap.frame H := Ad.frame_eq_other
  have hp : H p = none := Ad.fresh p rfl
  have hHk := J.kern.heap
  refine (P1.blk_of_capw_untracked B0 hw' fun b ⟨hal, hb⟩ => ?_).1
  rw [hT, hF]
  rcases hb with ⟨x, k, hx, hk, rfl⟩ | ⟨h1, h2⟩ | rfl
  · rcases J.slotCapW P1.tlow_slots _ ⟨x, hx, k, hk, rfl⟩ with h | ⟨h1, h2⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨Ad.omega_sub h1, h2⟩)
  · refine Or.inl (Or.inr ⟨⟨hal, p, .other 12, hAddP_self, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)),
      ⟨h1, by simpa [P1.HKind.bits] using h2⟩⟩, fun hf => ?_⟩)
    obtain ⟨-, q, k, hq, -, g1, g2⟩ := hf
    rcases hHo q k hq with e | e <;> omega
  · have hb : VsW Z (L.ksb s) (atA (L.ksb s) hi) := Or.inr (Or.inl ⟨hi, hh, rfl⟩)
    have Ap : VsApart (L := L) Z H Cs s := ⟨J.scOut⟩
    refine Or.inr ⟨⟨J.vsW_al hb, fun t ht => ?_, fun c hc => ?_⟩, fun e he => ?_, fun hf => ?_⟩
    · rcases J.vsObjW Ap hb (p := t) (k := .tcb) ht (fun _ e => by cases e) with e | e
      · left; omega
      · right; simpa [P1.HKind.bits] using e
    · rcases J.vsNodeW hb hc with e | e <;> omega
    · have he' : H e = some .ep ∨ H e = some .ntfn := by
        rcases he with he | he
        · exact Or.inl ((hAddP_iff (fun _ e => by cases e) hp).1 he)
        · exact Or.inr ((hAddP_iff (fun _ e => by cases e) hp).1 he)
      have hb8 : (atA (L.ksb s) hi).val % 8 = 0 := J.vsW_al hb
      rcases he' with he' | he'
      · have ha := hHk.align e _ he'
        simp only [P1.HKind.bits] at ha
        rcases J.vsObjW Ap hb he' (fun _ e => by cases e) with e | e
        · left; omega
        · right; simp only [P1.HKind.bits] at e; omega
      · have ha := hHk.align e _ he'
        simp only [P1.HKind.bits] at ha
        rcases J.vsObjW Ap hb he' (fun _ e => by cases e) with e | e
        · left; omega
        · right; simp only [P1.HKind.bits] at e; omega
    · obtain ⟨-, q, k, hq, hk, hin⟩ := hf
      have hko : ∀ z, k ≠ .other z := by
        rcases hk with rfl | ⟨z, rfl⟩ | ⟨rfl, -⟩ <;> intro z e <;> cases e
      obtain ⟨g1, g2⟩ := hin
      rcases J.vsObjW Ap hb hq hko with e | e <;> omega




set_option maxHeartbeats 4000000 in
/-- **The untyped caps' facts after `MakePool`** (as `ins_utcG`): the
source's cap now full (free part empty; it has the new pool cap as its
child, so the childless facts are vacuous), every other untyped cap the
same, its free part missing every slot (`RegionFree`), the region (zero
after) and the ASID-table word (`UtKsApart`); the new MDB slot misses every
childless untyped region (the destination CNode live, `live_slot`). -/
theorem JAtZB.mp_utc {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {p hi : U64} (hh : hi.val < 2048)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {fi0 : U64}
    (hsrc0 : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi0 false))
    (hnch : ¬ ∃ sl, σ.cdt sl = some (pp.bv, idx))
    {pd : U64} {rd : Nat} {idxd : List Bool} (hpd : Z.th pd = some (.cnode rd)) (hld : idxd.length = rd)
    (hnull : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null) (hDL : DestLive Z.th (L.mem s) (L.ksb s) pd)
    (hsrc : capV (L.mem s') (cslotAddr (pp.bv, idx)) = .Untyped p fl4_abi.consts.bits.ASID_POOL 4096#u64 false)
    (hdst : ∃ b, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p b)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pp.bv, idx) → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s) y)
    (hw : P1.WritesIn st s s' (MpW Z.th p (L.ksb s) hi))
    (hzero : ∀ w : U64, P1.Aligned w → p.val ≤ w.val → w.val < p.val + 4096 → L.mem s' w = 0#u64)
    (hcdt : σ'.cdt = Function.update σ.cdt (pd.bv, idxd) (some (pp.bv, idx)))
    (horig : ∀ sl, sl ≠ (pd.bv, idxd) → σ'.isOriginalCap sl = σ.isOriginalCap sl)
    (hgp : σ'.archState.x64GlobalPml4 = σ.archState.x64GlobalPml4)
    (hM' : MdbLinks Z.th (L.mem s') G')
    (hDbg : L.mem s' (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) = L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS)) :
    ∀ sl q sb fi dev, AbsSlot Z.th sl → capAt (L.mem s') (cslotAddr sl) = ok (.Untyped q sb fi dev) → dev = false →
      UtCapP3 (L := L) arI Z.th s' σ' G' sl q sb fi := by
  intro sl q sb fi dev hsl hcap' hdF
  subst hdF
  obtain ⟨hP, ⟨-, hV, hM, hC, hI⟩, -⟩ := J.xtop.rel
  have hks : L.ksb s' = L.ksb s := hw.1
  have hcpu : L.cpu s' = L.cpu s := hw.2.1
  have hna : ∀ c o, L.nodeAt s' c o = L.nodeAt s c o := P1.nodeAt_of_ksb hks
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
  have hsd : cslotAddr (pp.bv, idx) ≠ cslotAddr (pd.bv, idxd) := by
    intro e; rw [e, hnull] at hsrc0; cases eq_of_ok_eq hsrc0
  have hdnm : cslotAddr (pd.bv, idxd) ∉ Z.G.chains.flatten := fun h => by
    obtain ⟨-, c0, h0, hn⟩ := (hM.members _).1 h
    rw [hnull] at h0; exact hn (eq_of_ok_eq h0).symm
  have hsm : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten :=
    (hM.members _).2 ⟨hAs.isSlot, _, hsrc0, fun h => by cases h⟩
  have hdl := fun {sl0 : Fl4Spec.CslotPtr} {q0 sb0 fi0' : U64} (h1 : AbsSlot Z.th sl0)
      (h2 : capV (L.mem s) (cslotAddr sl0) = .Untyped q0 sb0 fi0' false) (h3 : ¬ ∃ x, σ.cdt x = some sl0) =>
    J.live_slot arI (w := (pd.bv, idxd)) h1 h2 rfl h3 ⟨pd, rd, rfl, hpd, hld, hDL⟩
  have hta : (atA (L.ksb s) hi).val = (L.ksb s).val + 288000 + 8 * hi.val := atA_val J.xtop.fin.1.2.vs.ksb_fit hh
  by_cases hs : cslotAddr sl = cslotAddr (pp.bv, idx)
  · -- the source: full now
    have e := hsl.isSlot
    have hsle : sl = (pp.bv, idx) := cslotAddr_inj hP hsl hAs hs
    subst hsle
    have hc := capV_of_capAt hcap'
    rw [hsrc] at hc
    simp only [capability.Cap.Untyped.injEq] at hc
    obtain ⟨e1, e2, e3, -⟩ := hc
    subst q; subst sb; subst fi
    have U := J.utc _ _ _ fi0 false hAs hsrc0 rfl
    have B : NotDev (L.mem s) (cslotAddr (pp.bv, idx)) p fl4_abi.consts.bits.ASID_POOL fi0 :=
      notDev_ram (capV_of_capAt hsrc0)
    have hch : ∃ x, σ'.cdt x = some (pp.bv, idx) := ⟨(pd.bv, idxd), by rw [hcdt, Function.update_self]⟩
    have h4 : (4096#u64 : U64).val = 4096 := rfl
    refine ⟨U.pal, U.pfit, by rw [two_pow_asidPool, h4], fun _ => U.high B, fun _ => by rw [hcpu, hna]; exact U.actZ B,
      fun q k hk => by
        have := U.nostr q k hk
        rw [two_pow_asidPool] at this; rw [two_pow_asidPool, h4]; omega, fun _ w _ h1 h2 => by rw [h4] at h1; rw [two_pow_asidPool] at h2; omega,
      U.sb4, U.nostr, fun y _ => by rw [two_pow_asidPool, h4]; omega, fun h0 => absurd hch h0,
      fun _ h0 => absurd hch h0,
      fun _ => by rw [hna]; exact U.dwReg B, fun _ => by rw [hgp]; exact U.gReg B⟩
  have hne : cslotAddr sl ≠ cslotAddr (pd.bv, idxd) := fun e => by
    obtain ⟨b, hb⟩ := hdst
    have hc := capV_of_capAt hcap'
    rw [e, hb] at hc; cases hc
  have hcv : capV (L.mem s) (cslotAddr sl) = .Untyped q sb fi false := by
    rw [← hcap _ hsl.isSlot hs hne]; exact capV_of_capAt hcap'
  have hcap0 : capAt (L.mem s) (cslotAddr sl) = ok (.Untyped q sb fi false) := by rw [capAt_capV, hcv]
  have U := J.utc sl q sb fi false hsl hcap0 rfl
  have hxm : cslotAddr sl ∈ Z.G.chains.flatten := (hM.members _).2 ⟨hsl.isSlot, _, hcap0, fun h => by cases h⟩
  have hfi := U.fiLe
  have hKs := J.jcov.ks _ hxm q sb fi hcv
  -- a slot misses the free part
  have hobj : ∀ y, IsSlot Z.th y → y.val + 32 ≤ q.val + fi.val ∨ q.val + 2 ^ sb.val ≤ y.val := by
    intro y hy
    obtain ⟨q', i, hi', rfl⟩ := hy
    obtain ⟨k, hk, hs'⟩ := hi'.size
    have hv := hi'.val hP
    rcases U.free q' k hk with e | e <;> omega
  have hnc' : (¬ ∃ x, σ'.cdt x = some sl) → ¬ ∃ x, σ.cdt x = some sl := by
    rintro h0 ⟨x, hx⟩
    apply h0
    by_cases e : x = (pd.bv, idxd)
    · exfalso
      subst e
      have h1 := hC.cdt _ hAd
      rw [hx] at h1
      exact hdnm (hM.tree.par_mem _ _ h1.symm).1
    · exact ⟨x, by rw [hcdt, Function.update_of_ne e]; exact hx⟩
  have B := notDev_ram hcv
  refine ⟨U.pal, U.pfit, U.fiLe, fun _ => U.high B, fun _ => by rw [hcpu, hna]; exact U.actZ B, U.free,
    fun _ w hal h1 h2 => ?_, U.sb4,
    U.nostr, fun y hy => ?_, fun h0 y hy => ?_, 
    fun _ h0 hf0 => ?_, fun _ => by rw [hna]; exact U.dwReg B, fun _ => by rw [hgp]; exact U.gReg B⟩
  · by_cases hb : MpW Z.th p (L.ksb s) hi w
    · rcases hb with ⟨x, k, hx, hk, rfl⟩ | ⟨g1, g2⟩ | rfl
      · exfalso
        have hf := hx.fit hP
        have := hk.lt
        have hv := wordOf_val (a := x) (k := k) (by omega)
        rw [hv] at h1 h2
        rcases hobj x hx with e | e <;> omega
      · exact hzero w hal g1 g2
      · exfalso
        rw [hta] at h1 h2
        rcases hKs.2.2 with e | e <;> omega
    · rw [hw.2.2 w hal hb]; exact U.zero B w hal h1 h2
  · have := hobj y ((hM'.members y).1 hy).1
    omega
  · have hnc := hnc' h0
    by_cases e : y = cslotAddr (pd.bv, idxd)
    · subst e
      exact (hdl hsl hcv hnc).1
    · obtain ⟨hys, c0, h0', hn⟩ := (hM'.members y).1 hy
      by_cases e2 : y = cslotAddr (pp.bv, idx)
      · subst e2; exact U.ns hnc _ hsm
      have hc0 : capAt (L.mem s) y = ok c0 := by
        rw [capAt_capV, ← hcap y hys e2 e, ← capAt_capV]; exact h0'
      have hym : y ∈ Z.G.chains.flatten := (hM.members y).2 ⟨hys, c0, hc0, hn⟩
      exact U.ns hnc y hym
  · have hnc := hnc' h0
    obtain ⟨r1, r3⟩ := U.rst B hnc hf0
    refine ⟨fun sl' h => ?_, by rw [hna, hDbg]; exact r3⟩
    by_cases e : sl' = (pd.bv, idxd)
    · subst e
      exact (hdl hsl hcv hnc).2
    · exact r1 sl' (by rw [← horig sl' e]; exact h)



set_option maxHeartbeats 4000000 in
/-- **`SpecFree` after `MakePool`**: every spec object after is one before
of the same size (`SpecFree` before, the free indices no lower: the
source's now full) but the pool at `p`, which lies in the source's region:
the source's own free part is empty, and any other RAM untyped cap's free
part misses it (`UtInv.drange`: the caps' ranges disjoint, or the source a
descendant of that cap, so in its used part, `UtInv.inc`; the source has no
descendant). -/
theorem JAtZB.mp_sfree {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {s' : S} {σ' : Fl4Spec.State Unit} {G' : MdbGhost} {p : U64}
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {fi0 : U64}
    (hsrc0 : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi0 false))
    (hnch : ¬ ∃ sl, σ.cdt sl = some (pp.bv, idx))
    {pd : U64} {idxd : List Bool}
    (hsrc : capV (L.mem s') (cslotAddr (pp.bv, idx)) = .Untyped p fl4_abi.consts.bits.ASID_POOL 4096#u64 false)
    (hdst : ∃ b, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p b)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pp.bv, idx) → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s) y)
    (hM' : MdbLinks Z.th (L.mem s') G')
    (hkp : σ'.kheap p.bv = some (.archObj (.asidPool fun _ => none)))
    (hkh : ∀ o, o ≠ p.bv → σ'.kheap o = σ.kheap o ∨ (o ∈ Fl4Proofs.P3.regionSet p.bv 12 ∧ σ'.kheap o = none) ∨
      ∃ r cs cs', σ.kheap o = some (.cnode r cs) ∧ σ'.kheap o = some (.cnode r cs')) :
    SpecFree (L.mem s') G' σ' := by
  intro x hx q sb fi hc o ko ho
  obtain ⟨hP, ⟨-, hV, hM, hC, hI⟩, -⟩ := J.xtop.rel
  have hxs := ((hM'.members x).1 hx).1
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hsm : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten :=
    (hM.members _).2 ⟨hAs.isSlot, _, hsrc0, fun h => by cases h⟩
  have hsv := capV_of_capAt hsrc0
  have Us := J.utc _ _ _ fi0 false hAs hsrc0 rfl
  have hfi0 : fi0.val ≤ 4096 := by have := Us.fiLe; rwa [two_pow_asidPool] at this
  have hold : o ≠ p.bv → ∃ ko0, σ.kheap o = some ko0 ∧ Fl4Spec.objBits ko0 = Fl4Spec.objBits ko := by
    intro hne
    rcases hkh o hne with e | ⟨-, e⟩ | ⟨r, cs, cs', h1, h2⟩
    · exact ⟨ko, by rw [← e]; exact ho, rfl⟩
    · rw [e] at ho; cases ho
    · rw [h2] at ho; cases ho; exact ⟨_, h1, rfl⟩
  -- the source's range
  have hsrng := ut_range (capV_ut_sb hsv) (by rw [← hsv]; exact J.ut.reg _ hsm (by rw [hsv]; exact physF_ut _ _ _ _))
  rw [two_pow_asidPool] at hsrng
  by_cases hxs1 : x = cslotAddr (pp.bv, idx)
  · subst hxs1
    rw [hsrc] at hc
    simp only [capability.Cap.Untyped.injEq] at hc
    obtain ⟨e1, e2, e3, -⟩ := hc
    subst q; subst sb; subst fi
    rw [two_pow_asidPool]
    have h4 : (4096#u64 : U64).val = 4096 := rfl
    rw [h4]
    by_cases hop : o = p.bv
    · subst hop
      rw [hkp] at ho; cases ho
      rw [objBits_pool, UScalar.bv_toNat]
      right; exact ⟨le_rfl, by norm_num⟩
    · obtain ⟨ko0, h0, hb⟩ := hold hop
      have := J.sfree _ hsm p _ fi0 hsv o ko0 h0
      rw [hb, two_pow_asidPool] at this
      omega
  by_cases hxd : x = cslotAddr (pd.bv, idxd)
  · exfalso
    obtain ⟨b, hb⟩ := hdst
    rw [hxd, hb] at hc; cases hc
  have hcv : capV (L.mem s) x = .Untyped q sb fi false := by rw [← hcap x hxs hxs1 hxd]; exact hc
  have hxm : x ∈ Z.G.chains.flatten := (hM.members x).2 ⟨hxs, _, by rw [capAt_capV, hcv], fun h => by cases h⟩
  by_cases hop : o = p.bv
  · subst hop
    rw [hkp] at ho; cases ho
    rw [objBits_pool, UScalar.bv_toNat]
    have hxr := ut_range (capV_ut_sb hcv) (by rw [← hcv]; exact J.ut.reg _ hxm (by rw [hcv]; exact physF_ut _ _ _ _))
    have h12 : (2 : Nat) ^ 12 = 4096 := by norm_num
    rw [h12]
    by_cases hd : Disj (capV (L.mem s) x) (capV (L.mem s) (cslotAddr (pp.bv, idx)))
    · rw [hcv, hsv] at hd
      unfold Disj at hd
      left; omega
    · rcases J.ut.drange _ hsm p _ fi0 false hsv x hxm hxs1 (by rw [hcv]; exact physF_ut _ _ _ _) hd with h | h
      · exact absurd h (nodesc_of_cdt hP hC hAs hnch x)
      · obtain ⟨-, g1, g2⟩ := J.ut.inc x hxm q sb fi false hcv _ h
        rw [hsv] at g1 g2
        right; omega
  · obtain ⟨ko0, h0, hb⟩ := hold hop
    rw [← hb]; exact J.sfree x hxm q sb fi hcv o ko0 h0


set_option maxHeartbeats 16000000 in
/-- **`JAtZB` after `MakePool` when its region is clean** (module docstring),
from the restart's state `s`: FL4 writes the `MpW` words (slots, the
region, zero after, and one ASID-table word), the source's cap full and the
destination's the pool cap, the other slots kept; the spec's step is the
pool's creation, two CNodes' change and the CDT's and original bits' at the
destination (`MpFr` once the region holds no spec object, `hspec`).
`XTopAt` after at the new ghost and pool set given. -/
theorem JAtZB.mpStepJ {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {p hi : U64} (hh : hi.val < 2048)
    (hTh : ∀ q k, Z.th q = some k → q.val + max (objSize k) 1 ≤ p.val ∨ p.val + 4096 ≤ q.val)
    (hHo : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val)
    (Ad : P1.AddOKP st H (· = p) (.other 12) Cs s)
    (hspec : ∀ o ko, σ.kheap o = some ko → o.toNat < p.val ∨ p.val + 4096 ≤ o.toNat)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs)) (hidx : idx.length = rs) {fi0 : U64}
    (hsrc0 : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi0 false))
    (hnch : ¬ ∃ sl, σ.cdt sl = some (pp.bv, idx))
    {pd : U64} {rd : Nat} {idxd : List Bool} (hpd : Z.th pd = some (.cnode rd)) (hld : idxd.length = rd)
    (hnull : capAt (L.mem s) (cslotAddr (pd.bv, idxd)) = ok .Null) (hDL : DestCap Z.th (L.mem s) pd)
    {s' : S} {a' : A} {σ' : Fl4Spec.State Unit} {G' : MdbGhost}
    (hX' : XTopAt (L := L) AR (Z.mp G' p) s' a' σ')
    (hw : P1.WritesIn st s s' (MpW Z.th p (L.ksb s) hi))
    (hzero : ∀ w : U64, P1.Aligned w → p.val ≤ w.val → w.val < p.val + 4096 → L.mem s' w = 0#u64)
    (hMs : MpStep p σ σ')
    (hkp : σ'.kheap p.bv = some (.archObj (.asidPool fun _ => none)))
    (hkh : ∀ o, o ≠ p.bv → σ'.kheap o = σ.kheap o ∨ (o ∈ Fl4Proofs.P3.regionSet p.bv 12 ∧ σ'.kheap o = none) ∨
      ∃ r cs cs', σ.kheap o = some (.cnode r cs) ∧ σ'.kheap o = some (.cnode r cs'))
    (hcdt : σ'.cdt = Function.update σ.cdt (pd.bv, idxd) (some (pp.bv, idx)))
    (horig : ∀ sl, sl ≠ (pd.bv, idxd) → σ'.isOriginalCap sl = σ.isOriginalCap sl)
    (hsrc : capV (L.mem s') (cslotAddr (pp.bv, idx)) = .Untyped p fl4_abi.consts.bits.ASID_POOL 4096#u64 false)
    (hdst : ∃ b, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p b)
    (hdstb : ∀ b, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p b → b.val % 512 = 0 ∧ b.val < 2 ^ 20)
    (hbhi : ∀ b, capV (L.mem s') (cslotAddr (pd.bv, idxd)) = .AsidPool p b → b.val = hi.val * 512)
    (hat0 : σ.archState.x64AsidTable (Fl4Spec.ucast 11 hi.bv) = none)
    (hat : σ'.archState.x64AsidTable = Function.update σ.archState.x64AsidTable (Fl4Spec.ucast 11 hi.bv) (some p.bv))
    (hp0 : p ≠ 0#u64)
    (hcap : ∀ y, IsSlot Z.th y → y ≠ cslotAddr (pp.bv, idx) → y ≠ cslotAddr (pd.bv, idxd) →
      capV (L.mem s') y = capV (L.mem s) y)
    (hDel : DelInv Z.th (L.mem s')) (hU' : UtInv (L.mem s') G') :
    JAtZB (L := L) arI AR (Z.mp G' p) (hAddP H p) Cs Ac Lst D s' a' σ' ∧ MpFr σ σ' := by
  have hks : L.ksb s' = L.ksb s := hw.1
  have hcpu : L.cpu s' = L.cpu s := hw.2.1
  have hPl := J.xtop.rel.1
  obtain ⟨-, ⟨-, -, hM, hC, -⟩, -⟩ := J.xtop.rel
  obtain ⟨-, ⟨-, -, hM', -, -⟩, hFI', -, -, -, -⟩ := hX'.rel
  have hfit : p.val + 4096 ≤ 2 ^ 64 := Ad.fits p rfl
  have hp : H p = none := Ad.fresh p rfl
  have hthp : Z.th p = none := by
    cases e : Z.th p with
    | none => rfl
    | some k => have := hTh p k e; omega
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hAd : AbsSlot Z.th (pd.bv, idxd) := ⟨pd, rfl, Or.inl (by simpa [hld] using hpd)⟩
  have hsm : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten :=
    (hM.members _).2 ⟨hAs.isSlot, _, hsrc0, fun h => by cases h⟩
  have hsv := capV_of_capAt hsrc0
  have hnv := capV_of_capAt hnull
  -- the spec's frame
  have hσp : σ.kheap p.bv = none := by
    cases e : σ.kheap p.bv with
    | none => rfl
    | some ko => have := hspec _ ko e; rw [UScalar.bv_toNat] at this; omega
  have F : MpFr σ σ' := by
    refine ⟨fun o => ?_, hMs.1.ct, hMs.1.idle, hMs.1.cons, hMs.1.ctime, hMs.1.csc, hMs.1.isc, hMs.1.act, hMs.1.rq,
      hMs.1.rel, hMs.1.gpml4⟩
    by_cases hop : o = p.bv
    · subst hop; exact Or.inr (Or.inr ⟨hσp, _, hkp⟩)
    rcases hkh o hop with e | ⟨hin, e⟩ | h
    · exact Or.inl e
    · left
      rw [e]
      cases e' : σ.kheap o with
      | none => rfl
      | some ko =>
        have h1 := hspec o ko e'
        have h2 := (regionSet_iff p ⟨o⟩ 12 (by decide) (by simpa using hfit)).1 hin
        have h2' : p.val ≤ o.toNat ∧ o.toNat < p.val + 2 ^ 12 := h2
        omega
    · exact Or.inr (Or.inl h)
  -- the words kept
  obtain ⟨k1, k2, kb, k3, k4, hOut⟩ := J.mp_keeps hh hw.2.2 hHo
  have ck : Sched.CKeep σ σ' := ⟨fun q y n hq => ⟨y, F.sc.2 hq, rfl⟩, fun q x hq => ⟨x, F.reply.2 hq, rfl, rfl⟩,
    fun p x n hp => ⟨x, F.sc.1 hp⟩⟩
  have yk : YKeep σ σ' := ⟨fun p x hp => let ⟨y, hy, hc⟩ := F.tcbF hp; ⟨y, hy, hc.yld⟩, fun p x n hp => ⟨x, F.sc.2 hp, rfl⟩,
    fun p y n hp => ⟨y, F.sc.1 hp, rfl⟩⟩
  have mk : McpKeep σ σ' := fun p x hp => let ⟨y, hy, hc⟩ := F.tcbF hp; ⟨y, hy, hc.mcpF⟩
  obtain ⟨hCR', hRP'⟩ := CallRel.carry J.call J.rp ⟨k3, k4⟩ hks ck
  have hRF' := RFree.carry J.rfree J.call k4 ck
  have hRR' : Sched.RRecv (L.mem s') Z.R σ' := fun d hd hr => by
    obtain ⟨h1, h2⟩ := J.rrecv d hd (F.recvB hr)
    exact ⟨(k4 d hd).2.trans h1, (k4 d hd).1.trans h2⟩
  have hS' := hX'.fin.1.1.1
  have hidl : Sched.IdleKeep (L := L) s s' := J.idleW_keep hS' F.idle F.isc
  -- the debug word
  have hN0 : P1.NodePlaced st Z.T s 0#u64 := by rw [J.tcbs_eq.1]; exact P1.TInv.nodes J.blk _ J.kern.cs0
  have hDbg : L.mem s' (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) =
      L.mem s (L.nodeAt s 0#u64 layout.node.DEBUG_TCBS) := by
    have hdv := P1.nodeAt_val hN0 (off := layout.node.DEBUG_TCBS) (by simp [layout.node.DEBUG_TCBS])
    have hdo : layout.node.DEBUG_TCBS.val < 4288 := by simp [layout.node.DEBUG_TCBS]
    refine hw.2.2 _ J.kern.dwAl fun hb => ?_
    rcases hb with ⟨x, k, hx, hk, e⟩ | ⟨g1, g2⟩ | e
    · have hf := hx.fit hPl
      have := hk.lt
      have hv := wordOf_val (a := x) (k := k) (by omega)
      exact J.kern.dwObj x hx ⟨by rw [e, hv]; omega, by rw [e, hv]; omega⟩
    · have := Ad.nodes p rfl _ J.kern.cs0
      simp only [P1.HKind.bits] at this
      have hnb : L.nodeBase s 0#u64 = (L.ksb s).val + 13568 + (0#u64 : U64).val * 4288 := rfl
      omega
    · have hb : VsW Z (L.ksb s) (atA (L.ksb s) hi) := Or.inr (Or.inl ⟨hi, hh, rfl⟩)
      rw [← e] at hb
      rcases J.vsNodeW hb J.kern.cs0 with e' | e' <;> omega
  -- the dead stay dead
  have hAI : Sched.ActIdle σ' := J.act.mp F
  have hdead : ∀ q ∈ D, DeadP (L := L) H s' q := fun q hq =>
    J.deadP_keep hS' hX'.ipc
      (fun x hx _ => let ⟨y, hy, hc⟩ := F.tcbF hx; ⟨y, hy, hc.st, hc.ntfn, Or.inl hc.sc⟩)
      (fun x hx => F.ep.2 hx) (fun x hx => ⟨x, F.ntfn.2 hx, Or.inl rfl, rfl, Or.inl rfl⟩)
      (fun x hx => ⟨x, F.reply.2 hx, rfl⟩) (fun x n hx => ⟨x, F.sc.2 hx, Or.inl rfl, Or.inl rfl⟩) (k3 q)
      (fun z hz _ => hOut q z hz) F.idle hAI.1 (J.yld.frame k2 yk) (yk.dk q.bv) (J.jcov.dead q hq)
  -- the slots
  have hTKH : TypedKeptH Z.th H (Sched.idleScW (L := L) s) (L.mem s) (L.mem s') := by
    intro y hy
    by_cases e1 : y = cslotAddr (pp.bv, idx)
    · left; rw [e1, hsrc]; rfl
    by_cases e2 : y = cslotAddr (pd.bv, idxd)
    · left; obtain ⟨b, hb⟩ := hdst; rw [e2, hb]; rfl
    · right; left; exact ⟨y, hy, by rw [hcap y hy e1 e2]⟩
  have hfh : ∀ t, Z.th t = some .tcb → capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 3)) = .Null ∨
      ∃ ep b0 b1 b2 b3 b4, capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 3)) =
        .Endpoint ep b0 b1 b2 b3 b4 := by
    intro t ht
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have hi3 : IsSlotAt Z.th t 3 := Or.inr ⟨ht, by decide⟩
    rw [cslot_tcb3, hcap _ ⟨t, 3, hi3, rfl⟩ (slotOf_ne_cnV hPl hi3 ht hpp hidx) (slotOf_ne_cnV hPl hi3 ht hpd hld),
      ← cslot_tcb3]
    exact hJ.fh t ht
  have hbf : ∀ t, Z.th t = some .tcb →
      Sched.BufSlotOK (capV (L.mem s') (cslotAddr (t.bv, Fl4Spec.tcbCnodeIndex 2))) := by
    intro t ht
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    have hi2 : IsSlotAt Z.th t 2 := Or.inr ⟨ht, by decide⟩
    rw [cslot_tcb2, hcap _ ⟨t, 2, hi2, rfl⟩ (slotOf_ne_cnV hPl hi2 ht hpp hidx) (slotOf_ne_cnV hPl hi2 ht hpd hld),
      ← cslot_tcb2]
    exact hJ.bfs t ht
  have Ad' : P1.AddOKP st H (· = p) (.other 12) Cs s' := addOKP_ksb Ad hks
  have hjpl : ∃ Tr Cq, JPlaced (L := L) Z.th (hAddP H p) Tr Cq s' σ' := by
    obtain ⟨Tr, Cq, hJ⟩ := J.jpl
    exact ⟨Tr, Cq, (hJ.slotTFHs (fun c y n h => F.sc.1 h) hks J.intL hTKH hfh hbf hidl.2).addP Ad'⟩
  -- the cover
  have hCK : CoverKept Z.th (L.mem s) (L.mem s') := by
    intro y hy hph hu
    by_cases e1 : y = cslotAddr (pp.bv, idx)
    · rw [e1, hsv] at hu; cases hu
    by_cases e2 : y = cslotAddr (pd.bv, idxd)
    · rw [e2, hnv, physF_null] at hph; cases hph
    have e := hcap y hy e1 e2
    exact ⟨y, hy, by rw [e]; exact hph, by rw [e]; exact hu, by rw [e], by rw [e]⟩
  have hUK : UtKept Z.th (L.mem s) (L.mem s') := by
    intro x hx q sb fi d hc
    by_cases e1 : x = cslotAddr (pp.bv, idx)
    · rw [e1, hsrc] at hc
      simp only [capability.Cap.Untyped.injEq] at hc
      obtain ⟨e1', e2', e3', e4'⟩ := hc
      subst q; subst sb; subst fi; subst d
      have h4 : (4096#u64 : U64).val = 4096 := rfl
      have := (J.utc _ _ _ fi0 false hAs hsrc0 rfl).fiLe
      rw [two_pow_asidPool] at this
      exact ⟨_, hAs.isSlot, fi0, hsv, Or.inl (by rw [h4]; exact this)⟩
    by_cases e2 : x = cslotAddr (pd.bv, idxd)
    · obtain ⟨b, hb⟩ := hdst; rw [e2, hb] at hc; cases hc
    exact ⟨x, hx, fi, by rw [← hcap x hx e1 e2]; exact hc, Or.inl le_rfl⟩
  have hdm' : cslotAddr (pd.bv, idxd) ∈ G'.chains.flatten := by
    obtain ⟨b, hb⟩ := hdst
    exact (hM'.members _).2 ⟨hAd.isSlot, .AsidPool p b, by rw [capAt_capV, hb], fun h => by cases h⟩
  have hcovp : Covered (L.mem s') G' p.val (p.val + 4096) := by
    obtain ⟨b, hb⟩ := hdst
    obtain ⟨r1, r2⟩ := range_ap p b hfit
    exact ⟨_, hdm', by rw [hb]; exact physF_ap p b, by rw [hb]; rfl, by rw [hb, r1], by rw [hb, r2] <;> omega⟩
  have hni : ¬ IdleAt (L := L) s' p := fun h => by
    have := (J.jcov.idleOut _ hsm p _ fi0 hsv p ((idleAt_of hidl).1 h)).1
    rw [two_pow_asidPool] at this; omega
  have hdkM : P1.DbgKeep st (P1.Heap.tcbs H) Cs s s' :=
    dbgKeep_of_writes J.blk hw fun b hb => by
      rcases hb with ⟨x, k, hx, hk, e⟩ | ⟨g1, g2⟩ | e
      · have hf := hx.fit hPl
        have := hk.lt
        have hv := wordOf_val (a := x) (k := k) (by omega)
        exact J.inSlot_notDbg ⟨x, hx, by rw [e, hv]; omega, by rw [e, hv]; omega⟩
      · refine J.notDbg' (fun q hq => ?_) (fun c hc => ?_)
        · have := hHo q .tcb hq; simp only [P1.HKind.bits] at this ⊢; omega
        · have := Ad.nodes p rfl c hc; simp only [P1.HKind.bits] at this; omega
      · have hb' : VsW Z (L.ksb s) (atA (L.ksb s) hi) := Or.inr (Or.inl ⟨hi, hh, rfl⟩)
        rw [← e] at hb'
        exact J.notDbg' (fun q hq => J.vsObjW ⟨J.scOut⟩ hb' hq (fun _ e => by cases e))
          (fun c hc => by rcases J.vsNodeW hb' hc with e' | e' <;> omega)
  have hTdM : Sched.TdKeep (L := L) H s s' := J.tdkeep_of hw fun b hb t ht e' => by
    have hv := J.tdA_val' ht
    have hHt : H t = some .tcb := J.zH.1 t ht
    rcases hb with ⟨x, k, hx, hk, e⟩ | ⟨g1, g2⟩ | e
    · have hf := hx.fit hPl
      have := hk.lt
      have hv' := wordOf_val (a := x) (k := k) (by omega)
      exact J.inSlot_ntd ⟨x, hx, by rw [e, hv']; omega, by rw [e, hv']; omega⟩ t ht e'
    · have := hHo t .tcb hHt; simp only [P1.HKind.bits] at this; rw [e'] at g1 g2; omega
    · have hb' : VsW Z (L.ksb s) (atA (L.ksb s) hi) := Or.inr (Or.inl ⟨hi, hh, rfl⟩)
      rw [← e] at hb'
      have e2 := J.vsObjW ⟨J.scOut⟩ hb' hHt (fun _ e => by cases e)
      simp only [P1.HKind.bits] at e2; rw [e'] at e2; omega
  have hjc : JCovD (L := L) Z.th (hAddP H p) G' D Cs s' :=
    (J.jcov_cover hks hM' hCK hUK hdead hidl (DXKeep.of_dbg hdkM hTdM)).addP hp hthp hcovp hni
  -- `JKern`
  have horig' : ∀ sl, σ'.isOriginalCap sl = true → σ.isOriginalCap sl = true ∨ AbsSlot Z.th sl := by
    intro sl h
    by_cases e : sl = (pd.bv, idxd)
    · right; rw [e]; exact hAd
    · left; rw [← horig sl e]; exact h
  have hkern : JKern (L := L) arI (hAddP H p) Cs D Z.th s' σ' :=
    (J.kern_keep hks hcpu hS' F.ct F.csc horig' (by rw [F.gpml4, hMs.1.huge]) (fun _ _ h => F.arch h) hDbg).addP Ad'
  have hutc := J.mp_utc hh hpp hidx hsrc0 hnch hpd hld hnull (hDL.live _) hsrc hdst hcap hw hzero hcdt horig F.gpml4 hM' hDbg
  have hblk := J.mpBlkAfter Ad hHo hh hw
  have hJC : JCs (L := L) (Z.mp G' p) s' σ' :=
    ⟨hDel, hU', fun G hG => FinM.of_links J.xtop.rel.1 hM' hG hFI'.fm,
      J.mp_sfree hpp hidx hsrc0 hnch hsrc hdst hcap hM' hkp hkh⟩
  have R : JRest (L := L) arI (Z.mp G' p) (hAddP H p) Cs Ac Lst D s' σ' :=
    ⟨hCR', hRF', hRR', J.yld.frame k2 yk, J.mcp.frame k1 mk,
      J.buf.frame kb (fun p x hp => let ⟨y, hy, hc⟩ := F.tcbF hp; ⟨y, hy, hc.buf⟩), hRP',
      J.apart.sc_frame hks F.szKeep, hjpl, hjc, hkern, hutc, J.nsc.mp F, J.inv.mp F, CurInvW.mp J.cur F,
      J.own.mp F, J.off.mp F, hAI, J.bsa.mp F, J.isorted.mp F, J.curRun.mp F, hblk⟩
  have hnew : ∀ o ao, σ'.kheap o = some (.archObj ao) → σ.kheap o = none → o = p.bv := by
    intro o ao h1 h2
    by_contra hne
    rcases hkh o hne with e | ⟨-, e⟩ | ⟨r, cs, cs', e1, e2⟩
    · rw [e, h2] at h1; cases h1
    · rw [e] at h1; cases h1
    · rw [e2] at h1; cases h1
  have hk' : ∀ {k : P1.HKind}, (∀ z, k ≠ .other z) → ∀ q, hAddP H p q = some k ↔ H q = some k :=
    fun hk q => hAddP_iff hk hp
  -- the VSpace caps placed: the source an untyped cap, the destination the
  -- new pool's cap (its pool in the grown `P`), the other slots kept
  have hvc : Vs.VsSlotsW Z.th (insert p Z.P) Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s') := by
    intro y hy
    by_cases e1 : y = cslotAddr (pp.bv, idx)
    · rw [e1, hsrc]; trivial
    by_cases e2 : y = cslotAddr (pd.bv, idxd)
    · obtain ⟨b, hb⟩ := hdst
      obtain ⟨h1, h2⟩ := hdstb b hb
      rw [e2, hb]
      exact VCapOK.toW (by simp only [VCapOK]; exact ⟨⟨Set.mem_insert _ _, hp0⟩, h1, h2⟩)
    · rw [hcap y hy e1 e2]
      exact (J.vsc y hy).mono (Set.subset_insert _ _) subset_rfl subset_rfl subset_rfl subset_rfl
  -- the buffer fields (`JBuf`): the pool fresh, CNode slots changed, the
  -- region's (absent) objects gone; the source an untyped cap, the
  -- destination a pool cap
  have hfk : IpcFrKeep σ σ' := by
    refine ⟨fun t x' hx => ?_, fun q vms hq => ?_, fun q vms hq => ?_, fun q ao hq => ?_⟩
    · rcases F.kh t with e | ⟨r, cs, cs', -, e⟩ | ⟨-, a0, e⟩
      · exact Or.inr ⟨x', by rw [← e]; exact hx, rfl, rfl⟩
      · rw [hx] at e; cases e
      · rw [hx] at e; cases e
    · rcases F.kh q with e | ⟨r, cs, cs', e0, -⟩ | ⟨e0, -⟩
      · rw [e]; exact hq
      · rw [hq] at e0; cases e0
      · rw [hq] at e0; cases e0
    · by_cases hq0 : q = p.bv
      · subst hq0; rw [hkp] at hq; cases hq
      · rcases hkh q hq0 with e | ⟨-, e⟩ | ⟨r, cs, cs', -, e⟩
        · rw [← e]; exact hq
        · rw [hq] at e; cases e
        · rw [hq] at e; cases e
    · rcases F.kh q with e | ⟨r, cs, cs', e0, -⟩ | ⟨e0, -⟩
      · exact ⟨ao, by rw [e]; exact hq, rfl⟩
      · rw [hq] at e0; cases e0
      · rw [hq] at e0; cases e0
  have hbf : JBuf (L := L) (Z.mp G' p) s' σ' := by
    refine ⟨J.bok.keep hfk, J.fcov.ipcFr hfk, fun y hy => ?_⟩
    by_cases e1 : y = cslotAddr (pp.bv, idx)
    · rw [e1, hsrc]; trivial
    by_cases e2 : y = cslotAddr (pd.bv, idxd)
    · obtain ⟨b, hb⟩ := hdst; rw [e2, hb]; trivial
    · rw [hcap y hy e1 e2]; exact (J.fcap y hy).mono fun _ => UFr.keep hfk.page
  -- `LiveDN` and `zD` after (LiveFrame's `wstepR`: the destination slot in a
  -- CNode named by a CNode cap, the source's free index changed)
  have hTHM : P1.Heap.tcbs (hAddP H p) = P1.Heap.tcbs H := Set.ext fun q => hk' (fun _ e => by cases e) q
  have hZfM : ∀ y, IsSlot Z.th y → ∀ p' zt n, capV (L.mem s') y = .Zombie p' zt n →
      ∃ y0, IsSlot Z.th y0 ∧ capV (L.mem s) y0 = .Zombie p' zt n := fun y hy p' zt n h => by
    by_cases e1 : y = cslotAddr (pp.bv, idx)
    · subst e1; rw [hsrc] at h; cases h
    by_cases e2 : y = cslotAddr (pd.bv, idxd)
    · subst e2; obtain ⟨b, hb⟩ := hdst; rw [hb] at h; cases h
    · exact ⟨y, hy, by rw [← hcap y hy e1 e2]; exact h⟩
  have hLvM : LiveDN (L := L) Z.th (hAddP H p) Cs G' s' σ' := by
    obtain ⟨hL, ⟨lst, hDW⟩, hN⟩ := J.live
    have hTe : Z.T = P1.Heap.tcbs H := J.tcbs_eq.1
    refine LiveDN.wstepRB J ⟨hL, ⟨lst, hDW⟩, hN⟩ hM'
      ⟨lst, by rw [hTHM]; exact dbgWFL_step J.xtop hX' rfl rfl hTe hDW hdkM⟩
      (fun q hq => hjc.dead q (J.zD q hq)) F.idle hdkM [(pd.bv, idxd)]
      (fun sl hsl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
        subst hsl; exact ⟨pd, rd, rfl, hpd, hld, hDL⟩)
      (fun y hy hne => by
        have e2 : y ≠ cslotAddr (pd.bv, idxd) := hne _ (List.mem_singleton_self _)
        by_cases e1 : y = cslotAddr (pp.bv, idx)
        · subst e1; rw [hsrc, hsv]; exact LSim.of_shape rfl
        · rw [hcap y hy e1 e2]; exact LSim.rfl' _)
      (fun sl h => by
        by_cases e : sl = (pd.bv, idxd)
        · exact Or.inr (by simp [e])
        · exact Or.inl (by rw [← horig sl e]; exact h))
      (fun sl hsl h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
        subst hsl; obtain ⟨b, hb⟩ := hdst; rw [hb] at h; cases h)
      hZfM
      (fun y0 hy0 hn => by
        by_cases e2 : y0 = cslotAddr (pd.bv, idxd)
        · subst e2; exact absurd hnv hn
        by_cases e1 : y0 = cslotAddr (pp.bv, idx)
        · subst e1
          exact ⟨_, hAs.isSlot, (by rw [hsrc]; exact fun h => by cases h), (by rw [hsrc, hsv]; rfl)⟩
        · exact ⟨y0, hy0, by rw [hcap y0 hy0 e1 e2]; exact hn, by rw [hcap y0 hy0 e1 e2]⟩)
  refine ⟨?_, F⟩
  exact J.add_frame rfl rfl rfl hks hX' hJC R (by rw [hks]; exact J.ks) J.thT J.ip
    (fun n hn => by rw [hks]; exact J.nk n hn) (J.cover.addP hp F hnew) (J.obj.mp F)
    ⟨fun t ht => (hk' (fun _ e => by cases e) t).2 (J.zH.1 t ht),
      fun e he => (hk' (fun _ e => by cases e) e).2 (J.zH.2.1 e he),
      fun r hr => (hk' (fun _ e => by cases e) r).2 (J.zH.2.2.1 r hr),
      fun n hn => (hk' (fun _ e => by cases e) n).2 (J.zH.2.2.2 n hn)⟩
    ⟨fun e he => J.hset.1 e ((hk' (fun _ e => by cases e) e).1 he),
      fun n hn => J.hset.2.1 n ((hk' (fun _ e => by cases e) n).1 hn),
      fun r hr => J.hset.2.2 r ((hk' (fun _ e => by cases e) r).1 hr)⟩
    (fun c z hc => J.hscC c z ((hk' (fun _ e => by cases e) c).1 hc)) hvc hbf
    hLvM (fun q hq => J.zD q (ZTcb.of_zombies hZfM hq))
    ((J.carry.addP F hnew).withP
      ⟨J.carry.devApart.frameH (lo := p.val) (hi := p.val + 4096) (fun _ _ h => h)
        (fun q k h => by
          rcases P1.Heap.add_eq_some.1 h with ⟨rfl, rfl⟩ | ⟨-, h⟩
          · exact Or.inr ⟨le_rfl, by simp [P1.HKind.bits]⟩
          · exact Or.inl h)
        (fun y hy p' sb' fi' hc => by
          have := J.carry.devSep _ hsm y hy _ _ _ _ _ _ (capV_of_capAt hsrc0) hc
          rw [two_pow_asidPool] at this; exact this)
        hks (devFrom_kept J.mdbL hM' J.ut hUK).1
        (J.idleH.keep hidl fun q hq => by
          have hqp : q ≠ p := fun e => hni (e ▸ hq)
          refine Option.ext fun k => ?_
          rw [P1.Heap.add_eq_some]
          constructor
          · rintro (⟨e, -⟩ | ⟨-, h⟩)
            · exact absurd e hqp
            · exact h
          · intro h; exact Or.inr ⟨hqp, h⟩),
       J.carry.devSep.frame (devFrom_kept J.mdbL hM' J.ut hUK).2⟩
      (J.carry.vsTyp.step (fun R h y hy => by
        by_cases e1 : y = cslotAddr (pp.bv, idx)
        · rw [e1, hsrc]; trivial
        by_cases e2 : y = cslotAddr (pd.bv, idxd)
        · obtain ⟨b, hb⟩ := hdst; rw [e2, hb]; trivial
        · rw [hcap y hy e1 e2]; exact h y hy) (tabSet_mono subset_rfl subset_rfl subset_rfl) subset_rfl rfl hks
        (ArchFwd.of_ipcFr hfk))
      (J.carry.devTab.step (lo := p.val) (hi := p.val + 4096) (devFrom_kept J.mdbL hM' J.ut hUK).1.sub
        (fun o ao ho hv => by
          rcases F.kh o with e | ⟨r, cs, cs', -, h2⟩ | ⟨h1, -⟩
          · rw [e] at ho; exact Or.inl ⟨ao, ho, hv⟩
          · rw [h2] at ho; cases ho
          · right; obtain rfl := hnew o ao ho h1; exact ⟨le_rfl, le_rfl⟩)
        (fun y hy p' sb' fi' hc => by
          have := J.carry.devSep _ hsm y hy _ _ _ _ _ _ (capV_of_capAt hsrc0) hc
          rw [two_pow_asidPool] at this; exact this))
      (fun hvx => by
        obtain ⟨b, hb⟩ := hdst
        have hR := J.xtop.fin.2.1
        have hPt := J.xtop.fin.2.2.1
        have hR' : Vs.VsRel (insert p Z.P) (L.mem s') (L.ksb s) σ' := by rw [← hks]; exact hX'.fin.2.1
        have hPt' : Vs.PtRel Z.L4 Z.L3 Z.L2 Z.L1 (L.mem s') σ' := hX'.fin.2.2.1
        rw [hks]
        refine Vs.VsNamed.makePoolS (J.carry.vsNamed hvx) J.vsc hR hPt J.xtop.fin.2.2.2.1 hR' hPt'
          (fun q hq => Set.mem_insert_of_mem _ hq) (Set.mem_insert _ _) hAd.isSlot hb (by rw [hnv]; rfl)
          (hbhi b hb) hh hp0 (fun y hy hk => ?_) (fun y hy hne hk => ?_) hat0 hat hkp (fun q hq => ?_)
        · have hcw := J.vsc y hy
          cases hc : capV (L.mem s) y <;> rw [hc] at hk <;>
            simp only [Vs.VKey, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hk
          all_goals try omega
          rename_i q0 b0
          rw [hc] at hcw
          simp only [Vs.VCapW, Vs.VCapOK] at hcw
          obtain ⟨g, hg, -⟩ := hR.pool q0 hcw.1.1
          have hq0 : q0 = p := by simpa using hk
          rw [hq0, hσp] at hg; cases hg
        · by_cases e1 : y = cslotAddr (pp.bv, idx)
          · exfalso; subst e1; rw [hsrc, hsv] at hk; exact hk.elim (fun h => h rfl) (fun h => h rfl)
          · exact hcap y hy e1 hne
        · obtain ⟨ao, hao⟩ := Vs.arch_of_set hR hPt hq
          rcases F.kh q.bv with e | ⟨r, cs, cs', e1, -⟩ | ⟨e1, -⟩
          · exact e
          · rw [hao] at e1; cases e1
          · rw [hao] at e1; cases e1))

/-- **No `OObj` word in an empty region** (`JAtZ.mpOObj` from `MpEmptyAt`). -/
theorem JAtZB.mpOObjAt {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {x : U64} (hx : x ∈ Z.G.chains.flatten) {p fi : U64} (hE : MpEmptyAt Z H p)
    (hcx : capV (L.mem s) x = .Untyped p fl4_abi.consts.bits.ASID_POOL fi false) :
    ∀ b : U64, p.val ≤ b.val → b.val < p.val + 4096 → ¬ Vs.OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ b := by
  intro b h1 h2 hO
  obtain ⟨-, hHo, hB⟩ := hE
  have hks := J.jcov.ks x hx p _ fi hcx
  rw [two_pow_asidPool] at hks
  obtain ⟨Q, R0, hc, -⟩ := J.xtop.fin.1.1.1.lists
  have hcC : Z.c ∈ Cs := by have := J.kern.cpuCs; rw [hc.cur] at this; exact this
  have hobj : ∀ {q : U64} {k : P1.HKind}, H q = some k → q.val ≤ b.val → b.val < q.val + 2 ^ k.bits → False :=
    fun {q k} hq l1 l2 => by have := hHo q k hq; omega
  obtain ⟨Tr, Cq, hP⟩ := J.jpl
  rcases hO with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨t, ht, o1, o2⟩ | ⟨e, he, o1, o2⟩ | ⟨r, hr, o1, o2⟩ | ⟨n, hn, o1, o2⟩ |
      ⟨q, hq, y, n, hk, o1, o2⟩ | ⟨wp, hw, o1, o2⟩
  · have := hks.2.1 Z.c hcC; omega
  · have := hks.1; omega
  · exact hobj (J.zH.1 t ht) (by omega) (by simp only [P1.HKind.bits]; omega)
  · exact hobj (J.zH.2.1 e he) (by omega) (by simp only [P1.HKind.bits]; omega)
  · exact hobj (J.zH.2.2.1 r hr) (by omega) (by simp only [P1.HKind.bits]; omega)
  · exact hobj (J.zH.2.2.2 n hn) (by omega) (by simp only [P1.HKind.bits]; omega)
  · exact hobj (hP.sc q y n (J.c0 q hq) hk).2 o1 (by
      simp only [P1.HKind.bits]
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_add_right n Fl4Spec.minSchedContextBits)
      omega)
  · have := (hB wp hw).1; omega

set_option maxHeartbeats 1000000 in
/-- **`MpPlacedHyp` from `JAtZ` when the regions are clean** (as VsTopX's
`mpPlacedHyp_of`, from the dead-set cover `JCovD`: a clean region holds no
object, `JAtZ.mpEmpty`, so `restrictTh` keeps `th`, and no `OObj` word,
`JAtZ.mpOObj`). -/
theorem JAtZB.mpPlacedCAt {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {p : U64} (hE : MpEmptyAt Z H p) {x fi : U64} (hx : x ∈ Z.G.chains.flatten)
    (hcx : capV (L.mem s) x = .Untyped p fl4_abi.consts.bits.ASID_POOL fi false)
    (th' : TypedHeap) (s' : S) (a' : A) (σ' : Fl4Spec.State Unit)
    (hth : th' = restrictTh Z.th p.val (p.val + 4096)) (hk : L.ksb s' = L.ksb s)
    (hsc : ∀ (q : U64) y n, σ'.kheap q.bv = some (.schedContext y n) → ∃ y0, σ.kheap q.bv = some (.schedContext y0 n))
    (hRg : MpRegion Z.th Z.G Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) p) :
    (TopSR st Z.th Z.P Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR s' a' σ' →
      TopSR st th' (insert p Z.P) Z.L4 Z.L3 Z.L2 Z.L1 Z.N Z.T Z.C Z.E Z.R Z.B Z.c AR s' a' σ') ∧
    ∀ t : U64, Z.th t = some .tcb → th' t = some .tcb := by
  have hTh := hE.1
  have hrt : restrictTh Z.th p.val (p.val + 4096) = Z.th := by
    funext q
    unfold restrictTh
    split
    · rename_i hq
      cases hk' : Z.th q with
      | none => rfl
      | some k => have := hTh q k hk'; omega
    · rfl
  rw [hrt] at hth
  subst th'
  refine ⟨fun hS => ?_, fun t ht => ht⟩
  obtain ⟨hO, hTP⟩ := hS
  obtain ⟨hpal, hpfit, hp0, -, -, -, hPo, hLo, hTo⟩ := hRg
  have hout := hTh
  have hoob : ∀ b : U64, p.val ≤ b.val → b.val < p.val + 4096 → ¬ Vs.OObj st Z.N Z.T Z.C Z.E Z.R Z.B Z.c s' σ' b :=
    fun b h1 h2 hO' => J.mpOObjAt hx hE hcx b h1 h2 (Sched.OObj.mono hk hsc hO')
  have hpool : ∀ b, VsWrite (insert p Z.P) (L.ksb s') b → VsWrite Z.P (L.ksb s') b ∨
      (p.val ≤ b.val ∧ b.val < p.val + 4096 ∧ b.val % 8 = 0) := by
    rintro b (h | ⟨q, hq, lo, hl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases hq with rfl | hq
      · right; rw [peA_val hpfit hl]; refine ⟨by omega, by omega, by omega⟩
      · exact Or.inl (Or.inr ⟨q, hq, lo, hl, rfl⟩)
  refine ⟨hO, ⟨hTP.ep, ?_, hTP.pt, hTP.pl, fun b hb hv => ?_, hTP.nodeE, hTP.po, hTP.ps, fun b hb hw => ?_,
    fun b hw => ?_, fun b hw hsw => ?_, hTP.tko⟩⟩
  · -- `vs`
    refine ⟨hTP.vs.ksb_al, hTP.vs.ksb_fit, fun q hq => ?_, fun q hq => ?_⟩
    · rcases hq with rfl | hq
      · exact ⟨hpal, hpfit⟩
      · exact hTP.vs.pal q hq
    · rcases hq with rfl | hq
      · rw [hk]; exact hTo
      · exact hTP.vs.ptab q hq
  · -- `disj`
    rcases hv with h | h | ⟨q, hq, h1, h2'⟩ | h
    · exact hTP.disj b hb (Or.inl h)
    · exact hTP.disj b hb (Or.inr (Or.inl h))
    · rcases hq with (rfl | hq) | hq
      · exact hoob b h1 h2' hb
      · exact hTP.disj b hb (Or.inr (Or.inr (Or.inl ⟨q, Or.inl hq, h1, h2'⟩)))
      · exact hTP.disj b hb (Or.inr (Or.inr (Or.inl ⟨q, Or.inr hq, h1, h2'⟩)))
    · exact hTP.disj b hb (Or.inr (Or.inr (Or.inr h)))
  · -- `pv`
    rcases hpool b hw with h | ⟨h1, h2', -⟩
    · exact hTP.pv b hb h
    · obtain ⟨q, hq, i, hi, rfl⟩ := hb
      have hqa := hTP.pt q hq
      rw [peA_val (tbl_fit hqa) hi] at h1 h2'
      have := hLo q hq; omega
  · -- `vo`
    rcases hpool b hw with h | ⟨h1, h2', h8⟩
    · exact hTP.vo b h
    · refine ⟨h8, fun q k hq hin => ?_⟩
      have := hout q k hq; omega
  · -- `sd`
    rcases hpool b hw with h | ⟨h1, h2', -⟩
    · exact hTP.sd b h hsw
    · obtain ⟨y, hy, hb⟩ := hsw
      obtain ⟨q, i, hqi, rfl⟩ := hy
      have hv := hqi.val hTP.pl
      obtain ⟨k, hk', hs⟩ := hqi.size
      have := hout q k hk'
      have hf := hTP.pl.fits q k hk'
      rcases hb with rfl | rfl
      · rw [hv] at h1 h2'; omega
      · have : (core.num.U64.wrapping_add (slotOf q i) 8#u64).val = (slotOf q i).val + 8 := by
          simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; rw [hv]; omega
        rw [this, hv] at h1 h2'; omega

/-- **The region facts of `MakePool`'s childless untyped from `JAtZ` when
the regions are clean** (what the old `JMpExtra` asked [J]): `MpRegion`
(alignment, fit and non-null pointer, no straddling object and no MDB slot
from `UtCapP3`; no CNode, pool or page table there: the region holds no
object of `th` or `H`, `JAtZ.mpEmpty`, and the spec's arch objects are `H`'s
`other` objects of at least a page, `SpecCover.arch`; the ASID table off it,
`UtKsApart`) and `RegOKTop` (`JAtZ.mpOObj`, the buffer bytes by
`MpClean`). -/
theorem JAtZB.mpRegionCAt {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {pp : U64} {rs : Nat} {idx : List Bool} (hpp : Z.th pp = some (.cnode rs))
    (hidx : idx.length = rs) {p fi : U64}
    (hcap : capAt (L.mem s) (cslotAddr (pp.bv, idx)) = ok (.Untyped p fl4_abi.consts.bits.ASID_POOL fi false))
    (hnch : ¬ ∃ sl, σ.cdt sl = some (pp.bv, idx)) (hE : MpEmptyAt Z H p) :
    MpRegion Z.th Z.G Z.P Z.L4 Z.L3 Z.L2 Z.L1 (L.ksb s) p ∧ RegOKTop (L := L) Z.N Z.T Z.C Z.E Z.R Z.B Z.c s σ p := by
  obtain ⟨hPl, ⟨-, -, hM, hC, -⟩, -⟩ := J.xtop.rel
  have hAs : AbsSlot Z.th (pp.bv, idx) := ⟨pp, rfl, Or.inl (by simpa [hidx] using hpp)⟩
  have hcx := capV_of_capAt hcap
  have hx : cslotAddr (pp.bv, idx) ∈ Z.G.chains.flatten :=
    (hM.members _).2 ⟨hAs.isSlot, _, hcap, fun h => by cases h⟩
  have hnd := nodesc_of_cdt hPl hC hAs hnch
  have U := J.utc _ p _ fi false hAs hcap rfl
  have hTh := hE.1
  have hHo := hE.2.1
  have hks := J.jcov.ks _ hx p _ fi hcx
  rw [two_pow_asidPool] at hks
  have hpal : p.val % 4096 = 0 := by have := U.pal; rwa [two_pow_asidPool] at this
  have hpfit : p.val + 4096 ≤ 2 ^ 64 := by have := U.pfit; rwa [two_pow_asidPool] at this
  have hoff : ∀ q : U64, (∃ ao, σ.kheap q.bv = some (.archObj ao)) → q.val + 4096 ≤ p.val ∨ p.val + 4096 ≤ q.val := by
    rintro q ⟨ao, hq⟩
    obtain ⟨n, hn, hHq⟩ := J.cover.arch _ ao hq
    have h1 := hHo q _ hHq
    simp only [P1.HKind.bits] at h1
    have h2 : 4096 ≤ 2 ^ n := by
      calc 4096 = 2 ^ 12 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hR := J.xtop.fin.2.1
  have hPt := J.xtop.fin.2.2.1
  refine ⟨⟨hpal, hpfit, ?_, ?_, ?_, ?_, ?_, ?_, by have := hks.2.2; omega⟩, hpal, hpfit, J.mpOObjAt hx hE hcx,
    fun wp hw => (hE.2.2 wp hw).2⟩
  · intro e
    have hh := U.high (Sched.notDev_ram hcx)
    rw [e] at hh
    have h0 : (0#u64 : U64).val = 0 := rfl
    rw [h0] at hh
    norm_num at hh
  · have := U.nostr; rwa [two_pow_asidPool] at this
  · have := U.ns hnch; rwa [two_pow_asidPool] at this
  · rintro q r hq ⟨a1, a2⟩
    have := hTh q _ hq
    simp only [objSize] at this
    omega
  · intro q hq
    obtain ⟨f, hf, -⟩ := hR.pool q hq
    exact hoff q ⟨_, hf⟩
  · rintro q (hq | hq | hq | hq)
    · obtain ⟨f, hf, -⟩ := hPt.l4 q hq; exact hoff q ⟨_, hf⟩
    · obtain ⟨f, hf, -⟩ := hPt.l3 q hq; exact hoff q ⟨_, hf⟩
    · obtain ⟨f, hf, -⟩ := hPt.l2 q hq; exact hoff q ⟨_, hf⟩
    · obtain ⟨f, hf, -⟩ := hPt.l1 q hq; exact hoff q ⟨_, hf⟩

/-- **The new pool's page joins `H` as an `other` object** (P1's
`AddOKP`, for `BlkOK.addOther`): a clean region holds no object of `H`
(`JAtZ.mpEmpty`), and RAM untyped regions miss the nodes and the
kernel-state block (`UtKsApart`). -/
theorem JAtZB.mpAddOKAt {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {x : U64} (hx : x ∈ Z.G.chains.flatten) {p fi : U64} (hE : MpEmptyAt Z H p)
    (hcx : capV (L.mem s) x = .Untyped p fl4_abi.consts.bits.ASID_POOL fi false)
    (hpal : p.val % 4096 = 0) (hpfit : p.val + 4096 ≤ 2 ^ 64)
    (hp0 : p ≠ 0#u64) :
    P1.AddOKP st H (· = p) (.other 12) Cs s := by
  obtain ⟨-, hHo, -⟩ := hE
  have hks := J.jcov.ks x hx p _ fi hcx
  rw [two_pow_asidPool] at hks
  have h12 : (P1.HKind.other 12).bits = 12 := rfl
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq p' kp hp' => ?_,
    fun q q' hq hq' hne => absurd (hq.trans hq'.symm) hne, fun q hq c hc => ?_, fun q hq => ?_⟩
  · subst hq
    cases hk : H q with
    | none => rfl
    | some k =>
      have := hHo q k hk
      have := Nat.one_le_two_pow (n := k.bits)
      omega
  · subst hq; rw [h12]; exact hpal
  · subst hq; rw [h12]; exact hpfit
  · subst hq; exact hp0
  · subst hq; rw [h12, show (2:Nat) ^ 12 = 4096 from rfl]; have := hHo p' kp hp'; omega
  · subst hq; rw [h12]; exact hks.2.1 c hc
  · subst hq; rw [h12]; exact hks.1

/-- **The destination CNode misses a childless untyped cap's region**
(`DestLive`: a CNode cap of the MDB names it, `cnode_off_childless`, or it
lies in the kernel-state block, off every RAM untyped region). -/
theorem JAtZB.destOff {s : S} {a : A} {σ : Fl4Spec.State Unit} (J : JAtZB (L := L) arI AR Z H Cs Ac Lst D s a σ)
    {pd : U64} {rd : Nat} (hpd : Z.th pd = some (.cnode rd)) (hDL : DestLive Z.th (L.mem s) (L.ksb s) pd)
    {x : U64} (hx : x ∈ Z.G.chains.flatten) {p sb fi : U64} (hcx : capV (L.mem s) x = .Untyped p sb fi false)
    (hnd : ∀ y, ¬ Mdb.Desc Z.G.par y x) : ¬ (p.val ≤ pd.val ∧ pd.val < p.val + 2 ^ sb.val) := by
  obtain ⟨-, ⟨-, -, hM, -, hI⟩, -⟩ := J.xtop.rel
  rcases hDL with ⟨y, r, gs, g, hy, hc⟩ | h
  · have hyG : y ∈ Z.G.chains.flatten := (hM.members y).2 ⟨hy, _, capAt_capV _ _, by rw [hc]; simp⟩
    exact cnode_off_childless J.ut hI hx hcx hnd hyG hc
  · obtain ⟨k1, -, -⟩ := J.jcov.ks x hx p sb fi hcx
    have := h _ hpd
    simp only [objSize] at this
    have := Nat.one_le_two_pow (n := rd)
    omega


end

end Fl4Proofs.P3
