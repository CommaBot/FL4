/-
P3 (aarch64, A64 P7, line `rich`, E1 final): **`rich_jStage3A`**, the unconditional whole-record witness at `w1r`
(`nc = 1`): `JStage3A` / `JStage3EntryA` at `richZA KB IB 1`, the heap `KtH (richH KB IB 1) {bwv KTb}`, `richOS`,
`richS` / `richSUA` / `richMA`, with `J5 := J5A bst` and `J7 := J7A bst (J7R2A bst (w1Ar ar) n)`.

Assembly: the base record is built over `richH` from the six field groups (`RichG1`.. `RichG6`, with trivial
`J5` / `J7`), then `JStage3EntryA.addKt` adds the kernel table and takes the true `J5` / `J7` (`rich_ktOut`).
The record's `Tb` / `Lv` are `richTbS` / `richLvS` (the window tables are Stage-1 tables of the root pool).

Named premises: `numNodes = 1`, `MIN_BUDGET ≤ sl`, `specPtr r = armGlobalPtPtr`, `s2IpaBits = 40`, `n.val = 40`.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitRichG3gA
import Fl4ProofsA64.P3.A64WitRichG4SA
import Fl4ProofsA64.P3.A64WitRichG5A
import Fl4ProofsA64.P3.A64WitRichG6EntA
import Fl4ProofsA64.P3.A64WitRichR2E
import Fl4ProofsA64.P3.A64WitRichJaA
import Fl4ProofsA64.P3.A64WitRichSysLB
import Fl4ProofsA64.P3.A64WitRichG2bA
import Fl4ProofsA64.P3.A64WitRichG2cA
import Fl4ProofsA64.P3.A64WitRichG1cA
import Fl4ProofsA64.P3.A64WitW1A
import Fl4ProofsA64.P3.Stage3KtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Vcpu

noncomputable section
open Classical

section vs
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

/-- A page of `utVsPtA` at `w1r` with the window tables: the pool, a `w1` table or a window table. -/
theorem rich_utVs_val0 {p : U64} (h : p ∈ utVsPtA bst w1Pp richTbS richLvS (richS kb ib nc r now mt sl uw)) :
    p.val = PLb ∨ p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b ∨ p.val = HWn ∨ p.val = H1n := by
  rcases h with h | h
  · exact Or.inl h.1
  · rcases VsRt_sub h with (g | g | g | g) | g | g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr (Or.inl g)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g)))))

/-- **`vsOk` at `w1r`, over the plain heap** and the window tables. -/
theorem rich_vsOk0 (P : BootLay1 kb ib nc) :
    UtVsOkA bst (richH kb ib nc) (richOS kb ib nc) richV w1Pp richTbS richLvS (richS kb ib nc r now mt sl uw) := by
  have sub : utVsPtA bst w1Pp richTbS richLvS (richS kb ib nc r now mt sl uw) ⊆ richPt0 := by
    intro p hp
    rcases rich_utVs_val0 hp with e | e | e | e | e | e | e
    · exact Set.mem_union_left _ (Or.inr (Or.inl e))
    · exact Set.mem_union_left _ (Or.inl e)
    · exact Set.mem_union_left _ (Or.inr (Or.inr (Or.inl e)))
    · exact Set.mem_union_left _ (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Set.mem_union_left _ (Or.inr (Or.inr (Or.inr (Or.inr e))))
    · have : p = bwv HWn := UScalar.eq_of_val_eq (by rw [bwv_val (by norm_num)]; exact e)
      subst this; simp [richPt0]
    · have : p = bwv H1n := UScalar.eq_of_val_eq (by rw [bwv_val (by norm_num)]; exact e)
      subst this; simp [richPt0]
  exact ut_vrOK_monoA (rich_vrOK0 P) sub

/-- **`bufVs` at `w1r`** with the window tables. -/
theorem rich_bufVs0 (P : BootLay1 kb ib nc) :
    ∀ b, Fl4ProofsA64.P3.Endp.BufW w1BfA b →
      ¬ VsR (bL.ksb (richS kb ib nc r now mt sl uw)) (utVsPtA bst w1Pp richTbS richLvS (richS kb ib nc r now mt sl uw)) b := by
  intro b hb h
  have bv : IPb ≤ b.val ∧ b.val < IPb + 1024 := by
    obtain ⟨bp, hbp, k, hk, rfl⟩ := hb
    obtain rfl : bp = (bwv IPb, specPtr (bwv IPb)) := hbp
    dsimp only
    rw [bufW_ipb hk]; omega
  obtain ⟨b1, b2⟩ := bv
  have kbR := P.kbR
  have ibR := P.ibR
  change VsR kb _ b at h
  rcases h with ⟨p, hp, o, h1, h2, e⟩ | ⟨o, o1, o2, -, e⟩
  · have pv := rich_utVs_val0 hp
    have ev : (core.num.U64.wrapping_add p o).val = p.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega
  · have ev : (core.num.U64.wrapping_add kb o).val = kb.val + o.val := waV (by omega)
    rw [e, ev] at b1 b2
    omega

/-- The two spellings of the root pools agree on `PoolSet`. -/
theorem rich_poolEq (P : BootLay1 kb ib nc) :
    PoolSet bst (Fl4ProofsA64.P2.BootEpB.w1Pp kb ib nc r now mt sl uw) (richS kb ib nc r now mt sl uw) =
      PoolSet bst w1Pp (richS kb ib nc r now mt sl uw) := by
  ext p
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨?_, hq⟩
    show p.val = PLb
    rw [Fl4ProofsA64.P2.BootEpB.w1_pp P hp, bwv_val (by norm_num)]
  · rintro ⟨hp, hq⟩
    refine ⟨?_, hq⟩
    have e : p = bwv PLb := UScalar.eq_of_val_eq (by rw [bwv_val (by norm_num)]; exact hp)
    rw [e]
    exact Fl4ProofsA64.P2.BootEpB.w1_ppNe P

theorem unmPt_kh {Z : XSetsA} {m : Fl4SpecA64.McState} {OS : Set U64} {s : BS} {σ σ' : Fl4SpecA64.State Unit}
    (e : σ'.kheap = σ.kheap) (h : UnmPtSpecA bst Z m OS s σ) : UnmPtSpecA bst Z m OS s σ' where
  pt u hu p asid va hc :=
    let t := h.pt u hu p asid va hc
    ⟨t.inv, by obtain ⟨x, hx, r⟩ := t.spec; exact ⟨x, by rw [e]; exact hx, r⟩, t.off⟩
  vs u hu p asid hc :=
    let t := h.vs u hu p asid hc
    ⟨t.inv, by obtain ⟨x, hx, r⟩ := t.spec; exact ⟨x, by rw [e]; exact hx, r⟩, t.off⟩
  s2 u hu p asid va hc :=
    let t := h.s2 u hu p asid va hc
    ⟨t.inv, by obtain ⟨x, hx, r⟩ := t.spec; exact ⟨x, by rw [e]; exact hx, r⟩⟩
  hv u hu p asid hc :=
    let t := h.hv u hu p asid hc
    ⟨t.inv, by obtain ⟨x, hx, r⟩ := t.spec; exact ⟨x, by rw [e]; exact hx, r⟩⟩

end vs

section asm
variable {r now mt sl : U64} {uw : U64 → U64}

theorem rich_W1W (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) : W1W KB IB 1 r now mt sl uw :=
  w1_stage3 (kb := KB) (ib := IB) (nc := 1) lay1 canon1.1 canon1.2.1 canon1.2.2 hsc1 hsk1
    (fun (_ : Unit) _ => True) (a := ()) r now mt sl uw trivial (le_of_eq h1.symm) (le_of_eq h1) hsl hr
    (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True) trivial trivial

/-- **The base record over the plain heap** (trivial `J5` / `J7`). -/
theorem rich_stage3_base (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) :
    JStage3EntryA bst (A := Unit) (fun _ _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) () (richSUA KB IB 1 now mt sl uw) (richMA IB 1) := by
  have hW : W1W KB IB 1 r now mt sl uw := rich_W1W h1 hsl hr
  have P := lay1
  have hL := layA
  have hK := layK
  have hdk : DVn + 4096 ≤ (KB : U64).val := by rw [kbv]; norm_num
  have hdi : DVn + 4096 ≤ (IB : U64).val := by rw [ibv]; norm_num
  have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
  have g1 : RichG1 bst (fun (_ : Unit) _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) () (richSUA KB IB 1 now mt sl uw) (richMA IB 1) :=
    { sys := ⟨⟨richH_ok P, ⟨⟨_, _, rich_sqi P⟩, rich_bound P, rich_xinv P, rich_sgok P, rich_scsok P⟩, rich_osOK P,
          rich_userOK P, (by
              have h := rich_vsTy (kb := KB) (ib := IB) (nc := 1) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P
              rw [rich_poolEq (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P] at h
              exact h), by
            change (KB : U64).val + 788736 ≤ 2 ^ 64
            rw [kbv]; norm_num⟩, rich_sysL P⟩
      tcbs := rfl
      scs := rfl
      ap := rich_slotApA P
      ko := rich_ko P
      ptH := fun p hp => rich_ptH P p (hp.imp id (fun h => rich_s1 h))
      setsInH := rich_setsInH P
      finCov := ⟨fun q r' cs hk wf => (rich_finCov (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) layA layK P).cnode q r' cs hk wf,
        fun q x hk => (rich_finCov (kb := KB) (ib := IB) (nc := 1) (now := now) (mt := mt) (sl := sl) layA layK P).tcb q x hk⟩
      thPos := fun p z h => rich_thPos h
      heapWin := rich_heapWin P canon1.1 canon1.2.1 canon1.2.2
      coresAll := rich_coresAll P (le_of_eq h1) }
  have g2 : RichG2 bst (fun (_ : Unit) _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) () (richSUA KB IB 1 now mt sl uw) (richMA IB 1) :=
    { j := JAtZAX_withUmA (rich_j hL hK P hW hI) (userBytesA uw)
      poolOff := rich_poolOff P
      objAlloc := rich_objAlloc hdk hdi hL hK P
      idleAnchor := rich_idleAnchor P hW
      origLive := rich_origLive hL hK P
      nullOrig := rich_nullOrig
      capTy := rich_capTy P hW
      frTh := rich_frTh hL hK P
      frBase := rich_frBase P hW
      devFr := rich_devFr P _
      fhOK := rich_fhOK P hW
      vfh := rich_vfh P hW
      zwf := rich_zwf hL hK P
      utWin := rich_utWin P hW
      devWin := rich_devWin P hW
      userFr := rich_userFr P hW
      tabInj := rich_tabInj hW
      ptCapIn := rich_ptCapIn hL hK P hW
      zombieNoVcpu := rich_zombieNoVcpu P
      zombieTcb := rich_zombieTcb P
      zombieBnd := rich_zombieBnd P
      devUtOff := rich_devUtOff hdk hdi hL hK P
      deadExt := rich_deadExt P hW
      specFree := rich_specFree hdk hdi hL hK P
      utBlk := rich_utBlk hW P
      specZero := rich_specZero hW P
      bfSpec := hW.bfSpec }
  have g3 : RichG3 bst (fun (_ : Unit) _ => True) (richZA KB IB 1) (richH KB IB 1) (richOS KB IB 1) w1U
      (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA
      (fun _ => []) (w1SchedScCoreA IB) 1 (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
      (richS KB IB 1 r now mt sl uw) () (richSUA KB IB 1 now mt sl uw) (richMA IB 1) :=
    { pp := rfl
      s1 := fun q h => Or.inl (rich_s1 h)
      tabS1 := fun q h => rich_tabOff hL hK P hW (rich_s1 h)
      tabExt := rich_tabExt hL hK P hW
      unmPt := unmPt_kh (σ := richSA KB IB 1 now mt sl) rfl (rich_unmPt hL hK P hW)
      vsOk := rich_vsOk0 P
      bufVs := rich_bufVs0 P
      bufOff := rich_bufOff P hW
      vsVc := rich_vsVc P }
  have g4 := richG4 (A := Unit) (AR := fun _ _ => True) (a := ()) (OS := richOS KB IB 1) (U := w1U)
    (Ac := (richH KB IB 1).scs) (Pp := w1Pp) (Tb := richTbS) (Lv := richLvS)
    (J5 := fun _ _ _ _ _ _ => True) (J7 := fun _ _ _ _ _ _ => True) (r := r) (now := now) (mt := mt) (sl := sl)
    (uw := uw) h1 hsl hr (rich_thT hL hK P hW) (rich_place hL hK P hW)
  have g5 := rich_g5 (A := Unit) (AR := fun _ _ => True) (H := richH KB IB 1) (U := w1U) (Ac := (richH KB IB 1).scs)
    (Pp := w1Pp) (Tb := richTbS) (Lv := richLvS) (ia := (IB : U64).val) (ie := (IB : U64).val + 1 * 8192)
    (N := ∅) (E := ∅) (Rp := ∅) (Bf := w1BfA) (stack := fun _ => []) (κ := w1SchedScCoreA IB) (n := 1)
    (J5 := fun _ _ _ _ _ _ => True) (J7 := fun _ _ _ _ _ _ => True) (a := ()) (m := richMA IB 1)
    (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P hL
  have R := RichRec.mk g1 g2 g3 g4 g5 ⟨trivial, trivial⟩
  have J := JStage3A.ofRich (st := bst) (R := R)
  have ent := rich_entry (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) hL hK P
  exact { J with
    curInv := ent.1
    offOK := ent.2.1
    offReady := ent.2.2.1
    actIdle := ent.2.2.2.1
    curScNotIdle := fun h => absurd rfl h
    validTime := BitVec.le_refl _
    sact := ent.2.2.2.2 }

/-- **`rich_jStage3EntryA`**: the whole-record witness at `w1r` (heap with the kernel table, true `J5` / `J7`). -/
theorem rich_jStage3EntryA (ar : machine.Arch Unit) (n : U64) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) (hn : n.val = 40) :
    JStage3EntryA bst (A := Unit) (fun _ _ => True) (richZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb})
      (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst)
      (J7A bst (J7R2A bst (w1Ar ar) n)) (richS KB IB 1 r now mt sl uw) () (richSUA KB IB 1 now mt sl uw)
      (richMA IB 1) := by
  have P := lay1
  refine (rich_stage3_base (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) h1 hsl hr hI).addKt
    (KtOut.noUb (rich_ktOut (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P))
    (fun v hv => ?_) (fun q hq b hb => ?_)
    (fun q hq => by
      have hq' := ktv hq
      have eB := Fl4ProofsA64.P0.Consts.layout.PPTR_BASE.val_eq
      omega)
    (fun y hy p size rights mapped ept asid va h => ?_)
    (rich_J5A layA layK P _ _)
    (rich_J7A_of P _ _ _ (rich_J7R2A ar P n hn _ _))
  · rcases richV_cases hv with rfl | rfl
    · rw [vVB]; norm_num
    · rw [vVR]; norm_num
  · have hq' := ktv hq
    obtain ⟨-, h1, h2⟩ := hb
    omega
  · rcases rcap_cases P hy with ⟨hx, e⟩ | ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | e | e | e
    · rw [e] at h; exact (w1_noDevFrA lay1 hx h).elim
    · rw [e] at h
      rcases newC_cap_cases hk rfl with e' | e' | e' | e' | e' <;> rw [e'] at h <;> cases h
    · rw [e] at h; simp [vcC] at h
    · rw [e] at h; simp [devC] at h
    · rw [e] at h; cases h
    · rw [e] at h; simp [tvC] at h

/-- **`rich_jStage3A`** (module docstring). -/
theorem rich_jStage3A (ar : machine.Arch Unit) (n : U64) (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (hI : Fl4SpecA64.fl4A64Platform.s2IpaBits = 40) (hn : n.val = 40) :
    JStage3A bst (A := Unit) (fun _ _ => True) (richZA KB IB 1) (KtH (richH KB IB 1) {bwv KTb})
      (richOS KB IB 1) w1U (richH KB IB 1).scs w1Pp richTbS richLvS (IB : U64).val
      ((IB : U64).val + 1 * 8192) ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) 1 (J5A bst)
      (J7A bst (J7R2A bst (w1Ar ar) n)) (richS KB IB 1 r now mt sl uw) () (richSUA KB IB 1 now mt sl uw)
      (richMA IB 1) :=
  (rich_jStage3EntryA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) ar n h1 hsl hr hI hn).toJStage3A

end asm

end

end Fl4ProofsA64.P3.Wit
