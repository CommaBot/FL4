/-
P3 (aarch64, A64-P3 Untyped, full-record post, discharge): **the cap-split bundle `UtAsmCapsInA` at the creation
start**, with no side hypothesis. `utRt_capsInA` states it from A64 P1's creation end at the decode's state; here it
comes from the record at the creation's start, the creation's end facts there (`CrtE`, the sharp write frame, the new
free index) and the grown heap's facts, so it is stated at the same state as the IPC, scheduler and spec bundles.

* `utRt_objNewA`: a joint object of the grown record is an old one, or lies in the creation's window.
* `utRt_capsAllA`: the bundle, with the slot set `OS ∪ NewSl`.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtAsmCapsA
import Fl4ProofsA64.P3.UtApSpec2A
import Fl4ProofsA64.P3.UtFullJ5A
import Fl4ProofsA64.P3.UtFullCapTyA
import Fl4ProofsA64.P1.MdbUtW

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

/-- A new object of a table, root or VCPU type has `2 ^ zA` bytes. -/
theorem utZa_pageA {nt us : U64} (hn : nt.val < 15) (hus : us.val < 64) :
    (nt.val = 8 ∨ nt.val = 11 ∨ nt.val = 12 → (zA nt.val us).val = 12) ∧
      (nt.val = 13 ∨ nt.val = 14 → (zA nt.val us).val = 13) := by
  rw [zA_valA nt us hn hus]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h | h <;> simp [zOfA, h]
  · rcases h with h | h <;> simp [zOfA, h]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H H' : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a a' : A} {σ σ' : State Unit} {m m' : McState} {x p sb fi nfi : U64}
  {nt us aligned dest off win : U64} {G' : MdbGhostA} {Tn Cn : Set U64}

/-- **The joint objects of the grown record** (module docstring). -/
theorem utRt_objNewA (hn : nt.val < 15) (hus : us.val < 64)
    (hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (q : U64) (bytes : Nat)
    (h : JointObjectA (utRtZA Z G' nt us aligned win.val Tn Cn (UtOfTyA 12 nt us aligned win.val)) H' q bytes) :
    JointObjectA Z H q bytes ∨
      (nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + bytes ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val) := by
  have inW : ∀ j < win.val, aligned.val ≤ (bjA aligned (zA nt.val us) j).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    intro j hj
    have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have e : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by
      have := Nat.two_pow_pos (zA nt.val us).val
      omega)
    omega
  have new : nt.val ≠ 0 → q ∈ utBasesA aligned (zA nt.val us) win.val → bytes = 2 ^ (zA nt.val us).val →
      nt.val ≠ 0 ∧ aligned.val ≤ q.val ∧ q.val + bytes ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    rintro h0 ⟨j, hj, rfl⟩ rfl
    exact ⟨h0, inW j hj⟩
  have Z4 := (utZa_pageA hn hus).1
  have Z8 := (utZa_pageA hn hus).2
  rcases h with ⟨eb, h⟩ | ⟨eb, h⟩ | ⟨kind, h, eb⟩ | ⟨k, h, eb⟩
  · rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl ⟨eb, Or.inl h⟩)
    · rcases h with h | ⟨ty, g⟩
      · exact Or.inl (Or.inl ⟨eb, Or.inr (Or.inl h)⟩)
      refine Or.inr (new (by omega) g ?_)
      rw [eb, Z4 (by omega)]
      norm_num
    · exact Or.inl (Or.inl ⟨eb, Or.inr (Or.inr (Or.inl h))⟩)
    · rcases h with h | ⟨ty, g⟩
      · exact Or.inl (Or.inl ⟨eb, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩)
      refine Or.inr (new (by omega) g ?_)
      rw [eb, Z4 (by omega)]
      norm_num
    · exact Or.inl (Or.inl ⟨eb, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩)
  · rcases h with h | h
    · rcases h with h | ⟨ty, g⟩
      · exact Or.inl (Or.inr (Or.inl ⟨eb, Or.inl h⟩))
      refine Or.inr (new (by omega) g ?_)
      rw [eb, Z8 (Or.inl ty)]
      norm_num
    · rcases h with h | ⟨ty, g⟩
      · exact Or.inl (Or.inr (Or.inl ⟨eb, Or.inr h⟩))
      refine Or.inr (new (by omega) g ?_)
      rw [eb, Z8 (Or.inr ty)]
      norm_num
  · rcases utRtTh_splitA h with ⟨-, o⟩ | ⟨g, rfl⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨kind, o, eb⟩)))
    obtain ⟨-, g0, -, j, hj, e⟩ := g
    exact Or.inr (new g0 ⟨j, hj, e⟩ (eb.trans (utKind_sizeA hn g0 hus)))
  · rcases hex q k h with o | ⟨j, hj, e, hk⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, o, eb⟩)))
    have g0 : nt.val ≠ 0 := fun z => by
      rw [z] at hk
      simp [newKind] at hk
    exact Or.inr (new g0 ⟨j, hj, e⟩ (by rw [eb, newKind_bitsA hk hn hus]))

/-- **The cap-split bundle of a RAM creation at its start** (module docstring). -/
theorem utRt_capsAllA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (pos : 0 < win.val) (us39 : nt.val = 0 → us.val ≤ 39)
    (hn : nt.val < 15) (hus : us.val < 64)
    (Ec : CrtE st H H.frame OS s s' x p sb false aligned nt us dest off win)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt aligned (zA nt.val us) win.val))
    -- the new free index
    (hnv : nfi.val = aligned.val + win.val * 2 ^ (zA nt.val us).val - p.val)
    (cap' : capA st s' x = .Untyped p sb nfi false)
    -- the grown heap
    (hgrow : ∀ q k, H q = some k → H' q = some k)
    (hex : ∀ q k, H' q = some k → H q = some k ∨
      ∃ j < win.val, q = bjA aligned (zA nt.val us) j ∧ newKind nt.val us.val = some k)
    (hnew : ∀ j < win.val, ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    -- the core post
    (K : JAtZAX (L := L) AR (utRtZA Z G' nt us aligned win.val Tn Cn (UtOfTyA 12 nt us aligned win.val))
      s' a' σ' m')
    -- the new objects are default objects of the spec heap
    (newNull : ∀ y ∈ NewSl false nt us aligned win, y ∉ OS → capA st s' y = .Null) :
    UtAsmCapsInA st Z (utRtZA Z G' nt us aligned win.val Tn Cn (UtOfTyA 12 nt us aligned win.val)) H H' OS
      (OS ∪ NewSl false nt us aligned win) s s' x p sb fi nfi nt us aligned win.val := by
  have _ := K
  refine
    { slots := fun u hu => ?_
      W := W
      src := hx
      cap := hc
      cap' := cap'
      lo := h1
      hi := by omega
      top := h2
      ne := Nat.mul_pos pos (Nat.two_pow_pos _)
      us39 := us39
      heap := hgrow
      tcbs := fun t ht => hgrow t _ ht
      vcpuW := fun t ht => utRt_footKeptA J hx hc h1 h2 w
        (.tcb t _ (by rw [← J.tcbs]; exact ht) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      obj := fun q bytes h => utRt_objNewA hn hus W.fit hex q bytes h
      nodes := fun lo hi h => by
        refine ⟨fun c hc' => ?_, ?_⟩
        · have e : L.nodeBase s' c = L.nodeBase s c := by
            unfold LawfulStore.nodeBase
            rw [w.1]
          rw [e]
          exact h.1 c hc'
        · rw [w.1]
          exact h.2
      newKind := fun j hj => by
        refine utNewCap_kindA (fun g => hnew j hj _ ?_) (fun g => hnew j hj _ ?_) (fun g => hnew j hj _ ?_)
          (fun g => hnew j hj _ ?_) <;> (rw [g]; rfl) }
  by_cases ex : u = x
  · exact Or.inr (Or.inl ⟨ex, nfi, by rw [ex]; exact cap'⟩)
  by_cases ed : ∃ j < win.val, u = djA dest off j
  · obtain ⟨j, hj, e⟩ := ed
    exact Or.inr (Or.inr (Or.inl ⟨j, hj, by rw [e]; exact Ec.new j hj⟩))
  by_cases uo : u ∈ OS
  · exact Or.inl ⟨uo, Ec.keep u uo ex (fun j hj e => ed ⟨j, hj, e⟩)⟩
  rcases hu with hu | hu
  · exact absurd hu uo
  exact Or.inr (Or.inr (Or.inr (newNull u hu uo)))

/-- **The new slots are null after the creation**: they are slots of default objects, which the core post relates. -/
theorem utRt_newNullA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false)
    (W : UtWinZA nt aligned (zA nt.val us) win.val)
    (h1 : p.val + fi.val ≤ aligned.val)
    (h2 : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val)
    (hn : nt.val < 15) (hus : us.val < 64)
    {t : ApiObjectType} (htt : objTypeOfA nt.val = some t)
    (K : JAtZAX (L := L) AR (utRtZA Z G' nt us aligned win.val Tn Cn (UtOfTyA 12 nt us aligned win.val))
      s' a' σ' m')
    (O : ∀ j < win.val, t ≠ .untyped →
      σ'.kheap (specPtr (bjA aligned (zA nt.val us) j)) = some (defaultObject t false us.val σ.curDomain)) :
    ∀ y ∈ NewSl false nt us aligned win, capA st s' y = .Null := by
  rintro y ⟨-, j, hj, i, g, yv⟩
  have thFree : ∀ q, UtNewA false nt us aligned win.val q → Z.th q = none := utRt_ipcFreeA J hx hc W h1 h2
  have bv : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val ∧
      aligned.val + j * 2 ^ (zA nt.val us).val + 2 ^ (zA nt.val us).val ≤
        aligned.val + win.val * 2 ^ (zA nt.val us).val := by
    have h1' : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have fit := W.fit
    exact ⟨bjA_val (by have := Nat.two_pow_pos (zA nt.val us).val; omega), by omega⟩
  have fit := W.fit
  have tn : t ≠ .untyped := fun z => by
    have n0 : nt.val = 0 := by
      rw [z] at htt
      revert htt
      unfold objTypeOfA archDataToObjType
      intro htt
      interval_cases hv : nt.val <;> simp at htt <;> rfl
    omega
  have obj := O j hj tn
  -- the slot's address
  have addr : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val →
      y = slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i) := by
    intro hi
    apply UScalar.eq_of_val_eq
    rw [slotAddrA_valN (by omega)]
    exact yv
  rcases g with ⟨n1, i7⟩ | ⟨n4, ir⟩
  · have ez : (zA nt.val us).val = 12 := by rw [n1]; exact zA_1 us
    have ey := addr (by rw [ez]; omega)
    have th : utRtThA Z.th false nt us aligned win.val (bjA aligned (zA nt.val us) j) = some .tcb := by
      rw [utRtTh_newA ⟨rfl, by omega, by omega, j, hj, rfl⟩]
      unfold utKindA
      rw [ite_eq_left n1]
    obtain ⟨z, hz, sl⟩ := K.1.st.tcb _ th
    have et : t = .tcbObject := by
      rw [n1] at htt
      simpa [objTypeOfA, eq_comm] using htt
    rw [obj, et] at hz
    obtain rfl : defaultTcb σ.curDomain = z := KernelObject.tcb.inj (Option.some.inj hz)
    obtain ⟨ac, e, rel⟩ := sl i (by unfold tcbSlotsA; omega)
    have en : ac = .nullCap := by
      refine utDefaultObject_capA (t := .tcbObject) (by simp) (dev := false) (n := us.val) (d := σ.curDomain)
        (b := tcbCnodeIndex i) ?_
      exact e
    rw [en] at rel
    rw [ey]
    exact utCapRel_nullA rel
  · have ez : (zA nt.val us).val = us.val + 5 := by
      rw [zA_valA nt us hn hus]; simp [zOfA, n4, Nat.add_comm]
    have hi : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := by rw [ez, pow_add]; omega
    have ey := addr hi
    have th : utRtThA Z.th false nt us aligned win.val (bjA aligned (zA nt.val us) j) = some (.cnode us.val) := by
      rw [utRtTh_newA ⟨rfl, by omega, by omega, j, hj, rfl⟩]
      unfold utKindA
      rw [ite_eq_right (by omega), ite_eq_left n4]
    obtain ⟨cs, hz, -, sl⟩ := K.1.st.cnode _ _ th
    have et : t = .capTableObject := by
      rw [n4] at htt
      simpa [objTypeOfA, eq_comm] using htt
    rw [obj, et] at hz
    have ecs : emptyCnode us.val = cs := by
      injection (Option.some.inj hz)
    have hr : us.val < 64 := hus
    have i64 : i < 2 ^ 64 := by
      have : 2 ^ us.val ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hl : (natToCref us.val i).length = us.val := natToCref_length_utA us.val i (by omega)
    obtain ⟨ac, e, rel⟩ := sl (natToCref us.val i) hl
    have en : ac = .nullCap := by
      rw [← ecs] at e
      unfold emptyCnode at e
      rw [ite_eq_left hl] at e
      exact (Option.some.inj e).symm
    rw [en] at rel
    have ea : slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (ofBl (natToCref us.val i)) =
        slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i) := by
      have h := cslotAddr_windowA (bjA aligned (zA nt.val us) j) us.val (by omega) i (by omega)
      unfold cslotAddrA at h
      exact h
    rw [ea, ← ey] at rel
    exact utCapRel_nullA rel

end

end

end Fl4ProofsA64.P3
