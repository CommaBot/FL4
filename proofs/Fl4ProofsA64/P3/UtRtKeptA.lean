/-
P3 (aarch64, A64-P3 Untyped W5): **a creation keeps the relation's words outside the slots**.

No word of `FootNA` is one a RAM creation writes (`UtCrtWA`, `utRetype_frameA`): not a slot word of `OS`; not in the
new window, which is in the untyped's free part; not the debug-list head; not a TCB's debug link.

* `utRt_footOffA`, `utRt_footKeptA`.

Hypotheses: the record at the creation's start and the window in the invoked untyped's free part. No named premise.
New theorems only.
-/
import Fl4ProofsA64.P3.UtRtFrameA
import Fl4ProofsA64.P3.UtClrA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState} {x p sb fi : U64} {dev : Bool}

/-- **A creation window in the free part is clear of the record's objects, nodes and state block.** -/
theorem utRt_winClrA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) {lo hi : Nat} (h1 : p.val + fi.val ≤ lo)
    (h2 : hi ≤ p.val + 2 ^ sb.val) : UtClrA st Z H s lo hi := by
  obtain ⟨hnodes, hks⟩ := J.sys.sysl.sys.stz.2.2 x hx p sb fi hc
  refine ⟨fun q bytes h => ?_, fun c hc' => ?_, ?_⟩
  · rcases J.objAlloc q bytes h x hx p sb fi false hc with g | g | g <;> omega
  · rcases hnodes c hc' with g | g <;> omega
  · rcases hks with g | g <;> omega

/-- **No relation word outside the slots is written by a creation** (module docstring). -/
theorem utRt_footOffA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) {nt base z : U64} {len : Nat}
    (h1 : p.val + fi.val ≤ base.val) (h2 : base.val + len * 2 ^ z.val ≤ p.val + 2 ^ sb.val)
    {b : U64} (hb : FootNA (L := L) Z s b) : ¬ UtCrtWA st H OS s nt base z len b := by
  have C := utRt_winClrA J hx hc h1 h2
  have hH : HeapOK H := J.sys.ent.heap
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have h0 : (0#u64 : U64) ∈ Z.Cs := by
    obtain ⟨k, hk, -, h⟩ := J.j.1.csN
    exact (h 0#u64).2 (by simpa using hk)
  have n0 := J.sq.nodes 0#u64 h0
  have d88 : layout.node.DEBUG_TCBS.val < 4288 := by rw [debug_val]; omega
  have hv0 : (nwA st s).val = (L.ksb s).val + 223576 := by
    rw [nodeAt_val n0 d88, debug_val]
    unfold LawfulStore.nodeBase
    simp
  -- a word of a heap object is in no node
  have inH : ∀ q k, H q = some k → ∀ w : U64, q.val ≤ w.val → w.val < q.val + 2 ^ k.bits →
      w.val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ w.val := by
    intro q k hq w g1 g2
    by_cases ho : ∃ y, k = .other y
    · obtain ⟨y, rfl⟩ := ho
      simp only [HKind.bits] at g2
      rcases J.ko.2 q y hq with g | g | g | g <;> omega
    · rcases J.ko.1 q k hq (fun y e => ho ⟨y, e⟩) with g | g <;> omega
  have hdpv : ∀ t ∈ H.tcbs, (dpA t).val = t.val + 3584 := by
    intro t ht
    have := hH.fits t .tcb ht
    simp only [HKind.bits] at this
    unfold dpA
    rw [wa_valP, show (3584#u64 : U64).val = 3584 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  -- a word off the node area is not the debug head
  have offN : ∀ w : U64, w.val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ w.val → w ≠ nwA st s := by
    intro w g e
    rw [e, hv0] at g
    omega
  -- a node word other than the debug head is no debug head and no TCB word
  have node : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val ≠ 88 →
      L.nodeAt s c o ≠ nwA st s ∧ ∀ t ∈ H.tcbs, L.nodeAt s c o ≠ dpA t := by
    intro c hcm o ho ne
    have nc := J.sq.nodes c hcm
    have hv : (L.nodeAt s c o).val = (L.ksb s).val + 223488 + c.val * 4288 + o.val := by
      rw [nodeAt_val nc ho]
      rfl
    refine ⟨fun e => ?_, fun t ht e => ?_⟩
    · have := congrArg UScalar.val e
      rw [hv, hv0] at this
      omega
    · have ev := congrArg UScalar.val e
      rw [hv, hdpv t ht] at ev
      have d := nc.disj t ht
      unfold LawfulStore.nodeBase at d
      omega
  -- a TCB field other than the debug link
  have tcbF : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val ≠ 3584 →
      wa t K ≠ nwA st s ∧ ∀ u ∈ H.tcbs, wa t K ≠ dpA u := by
    intro t ht K h4 ne
    have htH : H t = some .tcb := by
      have h : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      exact h
    have f := hH.fits t _ htH
    simp only [HKind.bits] at f
    have ev : (wa t K).val = t.val + K.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨offN _ (inH t _ htH _ (by omega) (by simp only [HKind.bits]; omega)), fun u hu e => ?_⟩
    have g := congrArg UScalar.val e
    rw [ev, hdpv u hu] at g
    by_cases eu : t = u
    · subst eu; omega
    · have huH : H u = some .tcb := hu
      have := hH.disj t _ u _ htH huH eu
      simp only [HKind.bits] at this
      omega
  -- a word of a non-TCB heap object
  have obj : ∀ q k, H q = some k → k ≠ .tcb → ∀ w : U64, q.val ≤ w.val → w.val < q.val + 2 ^ k.bits →
      w ≠ nwA st s ∧ ∀ u ∈ H.tcbs, w ≠ dpA u := by
    intro q k hq ne w g1 g2
    refine ⟨offN _ (inH q k hq w g1 g2), fun u hu e => ?_⟩
    have huH : H u = some .tcb := hu
    have g := congrArg UScalar.val e
    rw [hdpv u hu] at g
    have := hH.disj q k u .tcb hq huH (fun e' => ne (by rw [e', huH] at hq; exact (Option.some.inj hq).symm))
    rw [show HKind.tcb.bits = 12 from rfl] at this
    omega
  -- a state-block word below the nodes or above them
  have kb : ∀ w : U64, (L.ksb s).val ≤ w.val → w.val < (L.ksb s).val + 788736 →
      (w.val < (L.ksb s).val + 223488 ∨ (L.ksb s).val + 772352 ≤ w.val) →
      w ≠ nwA st s ∧ ∀ u ∈ H.tcbs, w ≠ dpA u := by
    intro w g1 g2 g3
    refine ⟨offN _ g3, fun u hu e => ?_⟩
    have huH : H u = some .tcb := hu
    have g := congrArg UScalar.val e
    rw [hdpv u hu] at g
    have d := J.ko.1 u .tcb huH (fun y e => by cases e)
    rw [show HKind.tcb.bits = 12 from rfl] at d
    omega
  -- a word of a 4 KiB relation page
  have page : ∀ q ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V, ∀ w : U64, q.val ≤ w.val → w.val < q.val + 4096 →
      w ≠ nwA st s ∧ ∀ u ∈ H.tcbs, w ≠ dpA u := by
    intro q hq w g1 g2
    obtain ⟨o, y, ho, k1, k2⟩ := J.setsInH.pages q hq
    exact obj o _ ho (fun e => by cases e) w (by omega) (by simp only [HKind.bits]; omega)
  have root : ∀ q ∈ Z.X ∪ Z.Y, ∀ w : U64, q.val ≤ w.val → w.val < q.val + 8192 →
      w ≠ nwA st s ∧ ∀ u ∈ H.tcbs, w ≠ dpA u := by
    intro q hq w g1 g2
    obtain ⟨o, y, ho, k1, k2⟩ := J.setsInH.roots q hq
    exact obj o _ ho (fun e => by cases e) w (by omega) (by simp only [HKind.bits]; omega)
  have peP : ∀ q ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V, ∀ i : U64, i.val < 512 →
      peAF q i ≠ nwA st s ∧ ∀ u ∈ H.tcbs, peAF q i ≠ dpA u := by
    intro q hq i hi
    obtain ⟨o, y, ho, -, k2⟩ := J.setsInH.pages q hq
    have f := hH.fits o _ ho
    have e := peAF_valA (p := q) (lo := i) (by simp only [HKind.bits] at f; omega) hi
    exact page q hq _ (by omega) (by omega)
  have rootW : ∀ q ∈ Z.X ∪ Z.Y, ∀ i : U64, i.val < 512 →
      (peAF q i ≠ nwA st s ∧ ∀ u ∈ H.tcbs, peAF q i ≠ dpA u) ∧
        (peAF (wa q 4096#u64) i ≠ nwA st s ∧ ∀ u ∈ H.tcbs, peAF (wa q 4096#u64) i ≠ dpA u) := by
    intro q hq i hi
    obtain ⟨o, y, ho, -, k2⟩ := J.setsInH.roots q hq
    have f := hH.fits o _ ho
    simp only [HKind.bits] at f
    have e1 : (wa q 4096#u64).val = q.val + 4096 := by
      rw [wa_valP, show (4096#u64 : U64).val = 4096 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have a0 := peAF_valA (p := q) (lo := i) (by omega) hi
    have a1 := peAF_valA (p := wa q 4096#u64) (lo := i) (by omega) hi
    exact ⟨root q hq _ (by omega) (by omega), root q hq _ (by omega) (by omega)⟩
  have ksW : ∀ (o : U64), o.val < 788736 → (o.val < 223488 ∨ 772352 ≤ o.val) →
      wa (L.ksb s) o ≠ nwA st s ∧ ∀ u ∈ H.tcbs, wa (L.ksb s) o ≠ dpA u := by
    intro o h1 h2
    have e : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact kb _ (by omega) (by omega) (by omega)
  have scW : ∀ c ∈ Z.C, ∀ K : U64, K.val < 128 → wa c K ≠ nwA st s ∧ ∀ u ∈ H.tcbs, wa c K ≠ dpA u := by
    intro c hcm K hK
    have h : c ∈ H.scs := by rw [J.scs]; exact hcm
    obtain ⟨y, hy⟩ := h
    have f := hH.fits c _ hy
    have g := hH.scmin c y hy
    have : 2 ^ 7 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) g
    simp only [HKind.bits] at f
    have e : (wa c K).val = c.val + K.val := by
      rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
    exact obj c _ hy (fun e => by cases e) _ (by omega) (by simp only [HKind.bits]; omega)
  have hbk := hb
  have debug : b ≠ nwA st s ∧ ∀ u ∈ H.tcbs, b ≠ dpA u := by
    cases hb with
    | node c w hcm hw =>
      rcases hw with e | e | e | e <;> rw [e] <;>
        exact node c hcm _ (by simp [layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC,
          layout.node.IDLE_SC]) (by simp [layout.node.CUR_THREAD, layout.node.IDLE_THREAD, layout.node.CUR_SC,
          layout.node.IDLE_SC])
    | cur w hw =>
      rcases hw with e | e <;> rw [e] <;>
        exact node _ J.j.1.sch.cpuCs _ (by simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME])
          (by simp [layout.node.SCHED_ACTION, layout.node.CUR_TIME])
    | tcb t w ht hw =>
      rcases hw with e | e | e | e | e <;> rw [e]
      · rw [stA_eq]; exact tcbF t ht _ (by simp) (by simp)
      · exact tcbF t ht 3464#u64 (by simp) (by simp)
      · exact tcbF t ht 3520#u64 (by simp) (by simp)
      · exact tcbF t ht 3664#u64 (by simp) (by simp)
      · exact tcbF t ht 3672#u64 (by simp) (by simp)
    | sc c hcm => exact scW c hcm 24#u64 (by simp)
    | vcpu v w hv hw =>
      have hv' : v ∈ Z.Pp ∪ Z.S1 ∪ Z.T2 ∪ Z.V := Or.inr hv
      obtain ⟨o, y, ho, -, k2⟩ := J.setsInH.pages v hv'
      have f := hH.fits o _ ho
      simp only [HKind.bits] at f
      rcases hw with e | e <;> rw [e]
      · exact page v hv' _ (le_refl _) (by omega)
      · have e24 : (wa v 24#u64).val = v.val + 24 := by
          rw [wa_valP, show (24#u64 : U64).val = 24 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        exact page v hv' _ (by omega) (by omega)
    | irq i hi =>
      have e := irqWordA_val (kb := L.ksb s) (i := i) J.j.1.ksFit hi
      exact kb _ (by omega) (by omega) (by omega)
    | cur2 w hw =>
      rcases hw with e | e <;> rw [e] <;>
        exact node _ J.j.1.sch.cpuCs _ (by simp [layout.node.CONSUMED, layout.node.REPROGRAM])
          (by simp [layout.node.CONSUMED, layout.node.REPROGRAM])
    | glob w hw =>
      rcases hw with e | e <;> rw [e] <;> exact ksW _ (by simp) (by simp)
    | tcb2 t w ht hw =>
      rcases hw with e | e <;> rw [e]
      · exact tcbF t ht 3448#u64 (by simp) (by simp)
      · exact tcbF t ht 3432#u64 (by simp) (by simp)
    | sc2 c hcm => exact scW c hcm 72#u64 (by simp)
    | vs w hw =>
      cases hw with
      | asid hi h =>
        unfold atAF
        have e8 : (8#u64 : U64).val = 8 := rfl
        have e7 : (772352#u64 : U64).val = 772352 := rfl
        have em : (wa 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val = 772352 + 8 * hi.val := by
          rw [wa_valP, e7, wm8_valA (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have e : (wa (L.ksb s) (wa 772352#u64 (core.num.U64.wrapping_mul hi 8#u64))).val =
            (L.ksb s).val + (772352 + 8 * hi.val) := by
          rw [wa_valP, em]; exact Nat.mod_eq_of_lt (by omega)
        exact kb _ (by omega) (by omega) (by omega)
      | pool q lo hq h => exact peP q (Or.inl (Or.inl (Or.inl hq))) lo h
      | pt q i hq h => exact peP q (Or.inl (Or.inl (Or.inr hq))) i h
      | high y i hy h => exact (rootW y (Or.inr hy) i h).2
    | ext w hw =>
      cases hw with
      | s2lo r i hr h => exact (rootW r (Or.inl hr) i h).1
      | s2hi r i hr h => exact (rootW r (Or.inl hr) i h).2
      | s2pt q i hq h => exact peP q (Or.inl (Or.inr hq)) i h
      | wl0 y hy => exact (rootW y (Or.inr hy) 511#u64 (by simp)).1
      | wlo y i hy h => exact (rootW y (Or.inr hy) i (by omega)).1
  intro h
  rcases h with h | ⟨-, g1, g2⟩ | h | ⟨u, hu, h⟩
  · exact footN_offA J.toJEntA b hbk (Or.inr ⟨h, id⟩)
  · exact ut_foot_regionA J C (.nslot b hbk) ⟨g1, g2⟩
  · exact debug.1 h
  · exact debug.2 u hu h

/-- **A creation keeps every relation word outside the slots.** -/
theorem utRt_footKeptA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) {nt base z : U64} {len : Nat}
    (h1 : p.val + fi.val ≤ base.val) (h2 : base.val + len * 2 ^ z.val ≤ p.val + 2 ^ sb.val)
    {s' : S} (w : WritesIn st s s' (UtCrtWA st H OS s nt base z len)) {b : U64} (hb : FootNA (L := L) Z s b) :
    L.mem s' b = L.mem s b :=
  w.mem_eq (FootNA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.toJEntA.scAl J.ap.vcAl b hb)
    (utRt_footOffA J hx hc h1 h2 hb)

end

end

end Fl4ProofsA64.P3
