/-
P3 (aarch64, A64-P3 Untyped, full-record post): **the record-edit-#5 fields after a RAM creation**
(`UtRec5OutA`, `utRt_rec5A`), from the record at the creation start, A64 P1's creation end and the spec body's
object view.

* `heapWin`: a new object lies in the window, inside the untyped's region ([J] `UtWinCapA`, record edit #6).
* `ptCapIn`, `fhOK`, `zwf`: the new slots are null; an old typed slot keeps its cap, takes the untyped's free-index
  write, or (a destination) a new cap, which is no mapped page table and no zombie.
* `symL`: A64 P1's creation top. `coresAll`: the cores are kept.
* `schedValid`: the body keeps the scheduler globals and the old non-CNode objects; a new TCB is inactive.

Premises: [J] `UtWinCapA`. New definitions and theorems only.
-/
import Fl4ProofsA64.P3.UtApCaps2A
import Fl4ProofsA64.P3.UtApIpcA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.Stage3Rec5A

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- The record-edit-#5 fields of the grown record. -/
structure UtRec5OutA {S : Type} (st : machine.Store S) [L : LawfulStore st] (Z' : XSetsA) (H' : Heap) (s' : S)
    (σ' : State Unit) : Prop where
  heapWin : ∀ p k, H' p = some k →
    layout.PPTR_BASE.val ≤ p.val ∧ p.val + 2 ^ k.bits ≤ layout.PPTR_BASE.val + 2 ^ 44
  coresAll : ∀ k < Fl4SpecA64.fl4A64Platform.numNodes, ∃ c ∈ Z'.Cs, c.val = k
  ptCapIn : PtCapInA Z' (L.mem s')
  symL : SymL st H' Z'.Cs s'
  fhOK : ∀ t ∈ Z'.T, NullOrEp H' (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER))
  vfh : VfhA st Z'.T s'
  zwf : DelInvA st Z'.th s'
  schedValid : SchedValidA σ'

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb Cn Vn : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N Ep Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState} {G' : MdbGhostA}
  {slot p sb fi aligned nt us dest off win : U64} {P : ObjRef → Prop} {d : KernelObject}

private theorem ut_ite_neA {c : Prop} [Decidable c] {x y z : capability.Cap} (hx : x ≠ z) (hy : y ≠ z) :
    (if c then x else y) ≠ z := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy

theorem utNewCap_noZombieA {k : Nat} {b u p zt c : U64} {dv : Bool} : newCapA k b u dv ≠ .Zombie p zt c := by
  unfold newCapA
  repeat' refine ut_ite_neA ?_ ?_
  all_goals exact fun h => by cases h

theorem utNewCap_noMappedPtA {k : Nat} {b u ptr asid va : U64} {dv : Bool} :
    newCapA k b u dv ≠ .PageTable ptr true asid va := by
  unfold newCapA
  repeat' refine ut_ite_neA ?_ ?_
  all_goals exact fun h => by cases h

set_option maxHeartbeats 2000000 in
/-- **The record-edit-#5 fields after a RAM creation** (module docstring). -/
theorem utRt_rec5A
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N Ep Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hx : slot ∈ OS) (hc : capA st s slot = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (uw : UtWinCapA st OS s)
    (hn : nt.val < 15) (hus : us.val < 64) (hc47 : nt.val = 4 → us.val ≤ 47)
    (Ec : CrtE st H H.frame OS s s' slot p sb false aligned nt us dest off win)
    (hdc : ∀ j < win.val, ∃ d : CslotPtr, (∃ q, d.1 = specPtr q ∧ Z.th q = some (.cnode d.2.length)) ∧
      djA dest off j = cslotAddrA d)
    (hfree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none)
    (newNull : ∀ y ∈ NewSl false nt us aligned win, capA st s' y = .Null)
    (hgrow : ∀ q k, H q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (symL : SymL st H' Z.Cs s')
    (O : UtNewObjA σ σ' P d) (hdi : ∀ x, d = .tcb x → x.tcbState = .inactive) :
    UtRec5OutA st (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val) Cn Vn) H' s' σ' := by
  have hpf : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := W.fit
  have bjv : ∀ j < win.val, (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := fun j hj => by
    have g : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at g
    have := Nat.two_pow_pos (zA nt.val us).val
    exact ⟨bjA_val (by omega), g⟩
  have hP := J.j.1.place
  have thOld : ∀ q k, Z.th q = some k → utRtThA Z.th false nt us aligned win.val q = some k := fun q k h => by
    rw [utRtTh_oldA (fun g => by rw [hfree q g] at h; cases h)]
    exact h
  -- an old typed slot: its cap after
  have slots : ∀ y, IsSlotA (utRtThA Z.th false nt us aligned win.val) y →
      capA st s' y = .Null ∨ (∃ k b u dv, capA st s' y = newCapA k b u dv) ∨
        (∃ i, capA st s' y = .Untyped p sb i false) ∨ (IsSlotA Z.th y ∧ capA st s' y = capA st s y) := by
    intro y hy
    rcases (utRt_newSlotsA (th := Z.th) hn hus hc47 hpf hfree y).1 hy with old | new
    · have yO : y ∈ OS := J.j5.2.1 y old
      by_cases e : y = slot
      · rw [e]
        exact Or.inr (Or.inr (Or.inl Ec.src))
      by_cases g : ∃ j < win.val, y = djA dest off j
      · obtain ⟨j, hj, rfl⟩ := g
        exact Or.inr (Or.inl ⟨_, _, _, _, Ec.new j hj⟩)
      exact Or.inr (Or.inr (Or.inr ⟨old, Ec.keep y yO e fun j hj h => g ⟨j, hj, h⟩⟩))
    · exact Or.inl (newNull y new)
  refine
    { heapWin := ?win
      coresAll := J.coresAll
      ptCapIn := ?pt
      symL := symL
      fhOK := ?fh
      vfh := ?vf
      zwf := ?zw
      schedValid := ?sv }
  case win =>
    intro q k hq
    rcases hex q k hq with old | ⟨j, hj, rfl, hk⟩
    · exact J.heapWin q k old
    obtain ⟨v, le⟩ := bjv j hj
    obtain ⟨w1, w2⟩ := uw slot hx p sb fi hc
    rw [newKind_bitsA hk hn hus, v]
    omega
  case pt =>
    intro y hy ptr asid va h
    change capA st s' y = _ at h
    rcases slots y hy with g | ⟨k, b, u, dv, g⟩ | ⟨i, g⟩ | ⟨old, g⟩
    · rw [g] at h; cases h
    · rw [g] at h; exact absurd h utNewCap_noMappedPtA
    · rw [g] at h; cases h
    rw [g] at h
    rcases J.ptCapIn y old ptr asid va h with ⟨m1, lv⟩ | t2
    · refine Or.inl ⟨Or.inl m1, ?_⟩
      have off : ptr ∉ utS1NewA nt aligned (zA nt.val us) win.val := by
        rintro ⟨-, j, hj, e⟩
        have C := utRt_winClrA J hx hc h1 h2
        have g := C.1 ptr 4096 (Or.inl ⟨rfl, Or.inr (Or.inl m1)⟩)
        obtain ⟨v, le⟩ := bjv j hj
        rw [← e] at v
        have := Nat.two_pow_pos (zA nt.val us).val
        omega
      show 1 ≤ utLvNewA Z.Lv nt aligned (zA nt.val us) win.val ptr
      unfold utLvNewA
      rw [ite_eq_right off]
      exact lv
    · exact Or.inr t2
  case fh =>
    intro t ht
    rcases ht with old | ⟨e1, j, hj, rfl⟩
    · have tth : Z.th t = some .tcb := (J.sr.thT t).2 old
      have isS := isSlot_fhA tth
      have yO := J.j5.2.1 _ isS
      have was := J.fhOK t old
      have ne : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ slot := fun e => by
        rw [e, hc] at was
        rcases was with g | ⟨_, _, _, _, _, _, g, -⟩ <;> cases g
      have nd : ∀ j < win.val, slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ djA dest off j := fun j hj e => by
        obtain ⟨d, ⟨q, eq, hq⟩, ed⟩ := hdc j hj
        have a1 : AbsSlotA Z.th (specPtr t, Fl4SpecA64.tcbCnodeIndex 3) :=
          ⟨t, rfl, Or.inr ⟨tth, 3, by unfold tcbSlotsA; omega, rfl⟩⟩
        have a2 : AbsSlotA Z.th d := ⟨q, eq, Or.inl hq⟩
        have ea : cslotAddrA (specPtr t, Fl4SpecA64.tcbCnodeIndex 3) = cslotAddrA d := by
          rw [← ed, ← e, slotIdx_fhA]
          unfold cslotAddrA
          rw [ofBl_tcbIdx 3 (by omega)]
        have := cslotAddrA_inj hP a1 a2 ea
        rw [← this] at eq
        have e2 := specPtr_inj eq
        rw [← e2, tth] at hq
        cases hq
      rw [Ec.keep _ yO ne nd]
      exact was.imp id fun ⟨ep, b0, b1, b2, b3, b4, e, he⟩ => ⟨ep, b0, b1, b2, b3, b4, e, hgrow _ _ he⟩
    · refine Or.inl (newNull _ ?_)
      obtain ⟨v, le⟩ := bjv j hj
      have z12 : 2 ^ (zA nt.val us).val = 4096 := by rw [e1, zA_1 us]; rfl
      refine ⟨rfl, j, hj, 3, Or.inl ⟨e1, by omega⟩, ?_⟩
      have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
      rw [slotIdx_valm _ _ (by rw [e3]; omega), e3]
      try omega
  case vf =>
    have vfh3 : ∀ t ∈ (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val) Cn Vn).T, VfhC (capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)) := by
      intro t ht
      rcases ht with old | ⟨e1, j, hj, rfl⟩
      · have tth : Z.th t = some .tcb := (J.sr.thT t).2 old
        have isS := isSlot_fhA tth
        have yO := J.j5.2.1 _ isS
        have was := (J.vfh t old).1
        have ne : slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ slot := fun e => by
          rw [e, hc] at was
          rcases VfhC.shape was with g | ⟨_, _, _, _, _, _, g⟩ <;> cases g
        have nd : ∀ j < win.val, slotIdx t layout.tcb.SLOT_FAULT_HANDLER ≠ djA dest off j := fun j hj e => by
          obtain ⟨d, ⟨q, eq, hq⟩, ed⟩ := hdc j hj
          have a1 : AbsSlotA Z.th (specPtr t, Fl4SpecA64.tcbCnodeIndex 3) :=
            ⟨t, rfl, Or.inr ⟨tth, 3, by unfold tcbSlotsA; omega, rfl⟩⟩
          have a2 : AbsSlotA Z.th d := ⟨q, eq, Or.inl hq⟩
          have ea : cslotAddrA (specPtr t, Fl4SpecA64.tcbCnodeIndex 3) = cslotAddrA d := by
            rw [← ed, ← e, slotIdx_fhA]
            unfold cslotAddrA
            rw [ofBl_tcbIdx 3 (by omega)]
          have := cslotAddrA_inj hP a1 a2 ea
          rw [← this] at eq
          have e2 := specPtr_inj eq
          rw [← e2, tth] at hq
          cases hq
        rw [Ec.keep _ yO ne nd]
        exact was
      · have hn : slotIdx (bjA aligned (zA nt.val us) j) layout.tcb.SLOT_FAULT_HANDLER ∈ NewSl false nt us aligned win := by
          obtain ⟨v, le⟩ := bjv j hj
          have z12 : 2 ^ (zA nt.val us).val = 4096 := by rw [e1, zA_1 us]; rfl
          refine ⟨rfl, j, hj, 3, Or.inl ⟨e1, by omega⟩, ?_⟩
          have e3 : layout.tcb.SLOT_FAULT_HANDLER.val = 3 := by simp [layout.tcb.SLOT_FAULT_HANDLER]
          rw [slotIdx_valm _ _ (by rw [e3]; omega), e3]
          try omega
        rw [newNull _ hn]; exact VfhC.null
    have vfh4 : ∀ t ∈ (utRtZA Z G' nt us aligned win.val (UtOfTyA 1 nt us aligned win.val) Cn Vn).T, VfhC (capA st s' (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER)) := by
      intro t ht
      rcases ht with old | ⟨e1, j, hj, rfl⟩
      · have tth : Z.th t = some .tcb := (J.sr.thT t).2 old
        have isS := isSlot_tmoA tth
        have yO := J.j5.2.1 _ isS
        have was := (J.vfh t old).2
        have ne : slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ≠ slot := fun e => by
          rw [e, hc] at was
          rcases VfhC.shape was with g | ⟨_, _, _, _, _, _, g⟩ <;> cases g
        have nd : ∀ j < win.val, slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER ≠ djA dest off j := fun j hj e => by
          obtain ⟨d, ⟨q, eq, hq⟩, ed⟩ := hdc j hj
          have a1 : AbsSlotA Z.th (specPtr t, Fl4SpecA64.tcbCnodeIndex 4) :=
            ⟨t, rfl, Or.inr ⟨tth, 4, by unfold tcbSlotsA; omega, rfl⟩⟩
          have a2 : AbsSlotA Z.th d := ⟨q, eq, Or.inl hq⟩
          have ea : cslotAddrA (specPtr t, Fl4SpecA64.tcbCnodeIndex 4) = cslotAddrA d := by
            rw [← ed, ← e, slotIdx_tmoA]
            unfold cslotAddrA
            rw [ofBl_tcbIdx 4 (by omega)]
          have := cslotAddrA_inj hP a1 a2 ea
          rw [← this] at eq
          have e2 := specPtr_inj eq
          rw [← e2, tth] at hq
          cases hq
        rw [Ec.keep _ yO ne nd]
        exact was
      · have hn : slotIdx (bjA aligned (zA nt.val us) j) layout.tcb.SLOT_TIMEOUT_HANDLER ∈ NewSl false nt us aligned win := by
          obtain ⟨v, le⟩ := bjv j hj
          have z12 : 2 ^ (zA nt.val us).val = 4096 := by rw [e1, zA_1 us]; rfl
          refine ⟨rfl, j, hj, 4, Or.inl ⟨e1, by omega⟩, ?_⟩
          have e3 : layout.tcb.SLOT_TIMEOUT_HANDLER.val = 4 := by simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
          rw [slotIdx_valm _ _ (by rw [e3]; omega), e3]
          try omega
        rw [newNull _ hn]; exact VfhC.null
    exact fun t ht => ⟨vfh3 t ht, vfh4 t ht⟩
  case zw =>
    intro y hy q zt k h
    rcases slots y hy with g | ⟨k', b, u, dv, g⟩ | ⟨i, g⟩ | ⟨old, g⟩
    · rw [g] at h; cases h
    · rw [g] at h; exact absurd h utNewCap_noZombieA
    · rw [g] at h; cases h
    rw [g] at h
    exact (J.zwf y old q zt k h).imp (fun z => ⟨z.1, thOld _ _ z.2.1, z.2.2⟩)
      (fun z => ⟨z.1, thOld _ _ z.2.1, z.2.2⟩)
  case sv =>
    have keep : ∀ q ko, σ.kheap q = some ko → (∀ r cs, ko ≠ .cnode r cs) → σ'.kheap q = some ko := O.keep
    have act : ∀ q, ScActiveAtA σ q → ScActiveAtA σ' q := fun q ⟨y, k, e, g⟩ =>
      ⟨y, k, keep q _ e (fun _ _ h => by cases h), g⟩
    refine ⟨fun dm pr t hm => ?_, fun e1 e2 => ?_, fun t x sc e1 e2 e3 => ?_, fun t hm => ?_⟩
    · rw [O.glob.rq] at hm
      obtain ⟨⟨x, sc, e, es, g⟩, nr⟩ := J.schedValid.rq dm pr t hm
      exact ⟨⟨x, sc, keep t _ e (fun _ _ h => by cases h), es, act _ g⟩, by rw [O.glob.rls]; exact nr⟩
    · rw [O.glob.act] at e1
      rw [O.glob.cur, O.glob.idle] at e2
      obtain ⟨⟨x, sc, e, es, g⟩, nr⟩ := J.schedValid.act e1 e2
      rw [O.glob.cur, O.glob.rls]
      exact ⟨⟨x, sc, keep _ _ e (fun _ _ h => by cases h), es, act _ g⟩, nr⟩
    · rcases O.back t _ e1 (fun _ _ h => by cases h) with old | ⟨-, e⟩
      · exact act _ (J.schedValid.blk t x sc old e2 e3)
      · rw [hdi x e.symm] at e2
        cases e2
    · rw [O.glob.rls] at hm
      obtain ⟨x, sc, e, es, g⟩ := J.schedValid.rls t hm
      exact ⟨x, sc, keep t _ e (fun _ _ h => by cases h), es, act _ g⟩

end

end

end Fl4ProofsA64.P3
