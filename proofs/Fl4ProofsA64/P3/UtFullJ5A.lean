/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **`J5A` after a creation**, from `J5A` at the creation's
start (`s1`, after a restart or a reset).

* **`utRt_j5LoopA`**: `utRetype_j5A` at P1's `CrtP`: the MDB facts of the grown ghost at the end of the creation.
* **`utRt_irqKeptA`**: a RAM creation (`utRetype_frameA`'s write frame) keeps the IRQ-state words.
* **`utRt_j5A`**: `J5A` at the new typed heap, the grown slots `s1aRtSlots` and the grown ghost, from the loop's
  facts, the unchanged IRQ-state words and the creation's end (`UtEnd`).

Hypotheses of `utRt_j5A`: the old `J5A`, `utRt_j5LoopA`'s outcome, `UtEnd`, the new bases free of the old typed
heap, destination slots old typed slots, the source non-null, `hirq` (RAM: `utRt_irqKeptA`). No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtJ5LoopA
import Fl4ProofsA64.P3.Stage3J5A
import Fl4ProofsA64.P3.UtRtKeptA
import Fl4ProofsA64.P3.UtRtSiteA
import Fl4ProofsA64.P1.S1aR2RetypeEnd

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- **The loop's facts at P1's `CrtP`** (module docstring). -/
theorem utRt_j5LoopA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 dev aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (hI : MdbInvA st G par s1) (hR : Fl4ProofsA64.P1.W7.R.ST.IrqRunA st G s1)
    (hrev : Fl4ProofsA64.P1.W7.R.ST.revA st s1 slot = true) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win dev ⦃ r =>
      (MdbInvA st (utGA slot (djA dest off) G win.val) (utPA slot (djA dest off) par win.val) r.2.1 ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA slot (djA dest off) G win.val) r.2.1 ∧
      (∀ y ∈ (utGA slot (djA dest off) G win.val).flatten, ∀ k, capA st r.2.1 y = .IrqHandler k →
        y ∈ G.flatten ∧ capA st s1 y = .IrqHandler k)) ∧
      (∀ y ∈ OS1, (∀ j, j < win.val → y ≠ djA dest off j) →
        Fl4ProofsA64.P1.W7.R.ST.revA st r.2.1 y = Fl4ProofsA64.P1.W7.R.ST.revA st s1 y) ⦄ := by
  obtain ⟨hdev, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  cases dev
  · exact utRetype_j5A C.os hT hI hR a1 C.src C.cap hrev nt us dest off win aligned false C.hn C.hz hfi hA0 hAw
      (Zq := fun s' j => ZTc st H1 s1 aligned (zA nt.val us) win.val s' j)
      (fun s' a' j hj hq => create_object.hCOZ hA C.heap C.os hV1 C.src C.cap nt us win aligned false C.hn
        (fun h => by cases h) hal hA0 hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj hq)
      (fun _ _ _ h w => ZTc.capw C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc h w)
      (fun _ w => ZTc.start C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc hUZ1 C.hd w)
      C.dO C.dn C.dc hinj hcan C.hus
  · obtain ⟨n1, n12, n14⟩ := hdev rfl
    exact utRetype_j5A C.os hT hI hR a1 C.src C.cap hrev nt us dest off win aligned true C.hn C.hz hfi hA0 hAw
      (Zq := fun _ _ => True)
      (fun s' a' j hj _ => by
        rw [create_object.pureA ar s' a' nt _ us true C.hn n1 n12 n14, WP.spec_ok]
        exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, trivial⟩)
      (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) C.dO C.dn C.dc hinj hcan C.hus

/-- The byte address of slot `i` of the object at `b`, as a number. -/
theorem utRt_slotValA {b : U64} {i : Nat} (h : b.val + 32 * i < 2 ^ 64) :
    (slotAddrA (specPtr b) (BitVec.ofNat 64 i)).val = b.val + 32 * i := by
  rw [slotAddrA_sp]
  show (b.bv + BitVec.ofNat 64 i * 32#64).toNat = _
  have hb : b.bv.toNat = b.val := rfl
  have e1 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (32#64 : BitVec 64).toNat = 32 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, hb, e1, e3, Nat.mod_eq_of_lt (show i * 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The new typed slots are P1's new slots** (module docstring). -/
theorem utRt_newSlotsA {th : TypedHeapA} {dev : Bool} {nt us aligned win : U64}
    (hn : nt.val < 15) (hus : us.val < 64) (hc47 : nt.val = 4 → us.val ≤ 47)
    (hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64)
    (hfree : ∀ q, UtNewA dev nt us aligned win.val q → th q = none) (y : U64) :
    (IsSlotA (utRtThA th dev nt us aligned win.val) y → IsSlotA th y ∨ y ∈ NewSl dev nt us aligned win) ∧
      (y ∈ NewSl dev nt us aligned win → IsSlotA (utRtThA th dev nt us aligned win.val) y) := by
  have off : ∀ j, j < win.val → ∀ i : Nat, 32 * i + 32 ≤ 2 ^ (zA nt.val us).val →
      (slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i)).val =
        (bjA aligned (zA nt.val us) j).val + 32 * i := fun j hj i hi => by
    have h1 : (j + 1) * 2 ^ (zA nt.val us).val ≤ win.val * 2 ^ (zA nt.val us).val := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hz : 0 < 2 ^ (zA nt.val us).val := Nat.two_pow_pos _
    have e : (bjA aligned (zA nt.val us) j).val = aligned.val + j * 2 ^ (zA nt.val us).val := bjA_val (by omega)
    exact utRt_slotValA (by omega)
  have s4 : nt.val = 4 → ∀ i : Nat, i < 2 ^ us.val → 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := fun h4 i hi => by
    have ez : (zA nt.val us).val = us.val + 5 := by
      rw [zA_valA nt us hn hus]; simp [zOfA, h4, Nat.add_comm]
    rw [ez, pow_add]; omega
  have s1 : nt.val = 1 → ∀ i : Nat, i < 7 → 32 * i + 32 ≤ 2 ^ (zA nt.val us).val := fun h1 i hi => by
    have ez : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
    rw [ez]; omega
  constructor
  · rintro ⟨q, hq⟩
    have isnew : ∀ k, utRtThA th dev nt us aligned win.val q = some k → th q ≠ some k →
        UtNewA dev nt us aligned win.val q ∧ k = utKindA nt us := fun k h ho => by
      rcases utRtTh_splitA h with ⟨-, o⟩ | n
      · exact absurd o ho
      · exact n
    rcases hq with ⟨r, hk, i, hi, ey⟩ | ⟨hk, i, hi, ey⟩
    · by_cases ho : th q = some (.cnode r)
      · exact Or.inl ⟨q, Or.inl ⟨r, ho, i, hi, ey⟩⟩
      obtain ⟨⟨hd, -, -, j, hj, eq⟩, ek⟩ := isnew _ hk ho
      unfold utKindA at ek
      split_ifs at ek with h1 h4
      cases ek
      refine Or.inr ⟨hd, j, hj, i, Or.inr ⟨h4, hi⟩, ?_⟩
      rw [ey, eq]
      exact off j hj i (s4 h4 i hi)
    · by_cases ho : th q = some .tcb
      · exact Or.inl ⟨q, Or.inr ⟨ho, i, hi, ey⟩⟩
      obtain ⟨⟨hd, -, -, j, hj, eq⟩, ek⟩ := isnew _ hk ho
      have h1 : nt.val = 1 := by
        unfold utKindA at ek
        split_ifs at ek with h1 h4
        exact h1
      have hi7 : i < 7 := hi
      refine Or.inr ⟨hd, j, hj, i, Or.inl ⟨h1, hi7⟩, ?_⟩
      rw [ey, eq]
      exact off j hj i (s1 h1 i hi7)
  · rintro ⟨hd, j, hj, i, ty, e⟩
    have hq : UtNewA dev nt us aligned win.val (bjA aligned (zA nt.val us) j) :=
      ⟨hd, by omega, by omega, j, hj, rfl⟩
    have ek : utRtThA th dev nt us aligned win.val (bjA aligned (zA nt.val us) j) = some (utKindA nt us) :=
      ite_eq_left hq
    have ey : 32 * i + 32 ≤ 2 ^ (zA nt.val us).val →
        y = slotAddrA (specPtr (bjA aligned (zA nt.val us) j)) (BitVec.ofNat 64 i) := fun h =>
      UScalar.eq_of_val_eq (by rw [off j hj i h]; exact e)
    refine ⟨bjA aligned (zA nt.val us) j, ?_⟩
    rcases ty with ⟨h1, hi⟩ | ⟨h4, hi⟩
    · refine Or.inr ⟨?_, i, hi, ey (s1 h1 i hi)⟩
      rw [ek]; unfold utKindA; rw [ite_eq_left h1]
    · refine Or.inl ⟨us.val, ?_, i, hi, ey (s4 h4 i hi)⟩
      rw [ek]; unfold utKindA; rw [ite_eq_right (by omega), ite_eq_left h4]

/-- **`J5A` after a creation** (module docstring). -/
theorem utRt_j5A {Z Z' : XSetsA} {H H1 H' : Heap} {Cs OS OS1 : Set U64} {s0 s1 q : S} {slot p sb : U64}
    {dev : Bool} {lo hi : Nat} {aligned nt us dest off win : U64} {σ σ' : Fl4SpecA64.State Unit}
    {m m' : Fl4SpecA64.McState}
    (J : J5A st Z H1 OS1 s1 σ m)
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 q lo hi aligned nt us dest off win)
    (hth : Z'.th = utRtThA Z.th dev nt us aligned win.val)
    (hG : Z'.G.chains = utGA slot (djA dest off) Z.G.chains win.val)
    (hP : Z'.G.par = utPA slot (djA dest off) Z.G.par win.val)
    (hus : us.val < 64) (hc47 : nt.val = 4 → us.val ≤ 47) (hsrc1 : capA st s1 slot ≠ .Null)
    (hfree : ∀ q, UtNewA dev nt us aligned win.val q → Z.th q = none)
    (hdst : ∀ j, j < win.val → IsSlotA Z.th (djA dest off j))
    (L5 : MdbInvA st (utGA slot (djA dest off) Z.G.chains win.val) (utPA slot (djA dest off) Z.G.par win.val) q ∧
      Fl4ProofsA64.P1.W7.R.ST.IrqRunA st (utGA slot (djA dest off) Z.G.chains win.val) q ∧
      (∀ y ∈ (utGA slot (djA dest off) Z.G.chains win.val).flatten, ∀ k, capA st q y = .IrqHandler k →
        y ∈ Z.G.chains.flatten ∧ capA st s1 y = .IrqHandler k))
    (hirq : ∀ i : U64, i.val < 5376 → L.mem q (irqStAddrA (L.ksb s1) i) = L.mem s1 (irqStAddrA (L.ksb s1) i)) :
    J5A st Z' H' (s1aRtSlots OS1 dev nt us aligned win) q σ' m' := by
  obtain ⟨⟨-, -, hH⟩, sub, nul⟩ := J
  obtain ⟨hI, hR, hh⟩ := L5
  have ns := utRt_newSlotsA (th := Z.th) U.A.hn hus hc47 (le_trans U.A.aw U.A.pf) hfree
  refine ⟨?_, fun y hy => ?_, fun y hy hn => ?_⟩
  · rw [hG, hP]
    refine ⟨hI, hR, fun y hy k e => ?_⟩
    obtain ⟨y0, e0⟩ := hh y hy k e
    obtain ⟨h1, h2⟩ := hH y y0 k e0
    refine ⟨h1, ?_⟩
    rw [U.E.fr.1, hirq k h1]; exact h2
  · rw [hth] at hy
    rcases (ns y).1 hy with o | n
    · exact Or.inl (sub y o)
    · exact Or.inr n
  · rw [hth] at hn
    have y1 : y ∈ OS1 := hy.resolve_right fun n => hn ((ns y).2 n)
    have no : ¬ IsSlotA Z.th y := fun h => hn (utRt_isSlot_growA hfree h)
    have c0 := nul y y1 no
    have ys : y ≠ slot := fun e => hsrc1 (e ▸ c0)
    have yd : ∀ j, j < win.val → y ≠ djA dest off j := fun j hj e => no (e ▸ hdst j hj)
    rw [U.E.keep y y1 ys yd]; exact c0

/-- **A RAM creation keeps the IRQ-state words** (module docstring). -/
theorem utRt_irqKeptA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 : JSlotA S} {s s' : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {x p sb fi : U64}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hx : x ∈ OS) (hc : capA st s x = .Untyped p sb fi false) {nt base z : U64} {len : Nat}
    (h1 : p.val + fi.val ≤ base.val) (h2 : base.val + len * 2 ^ z.val ≤ p.val + 2 ^ sb.val)
    (w : WritesIn st s s' (UtCrtWA st H OS s nt base z len)) :
    ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) :=
  fun i hi => by
    have eI : irqStAddrA (L.ksb s) i = irqWordA (L.ksb s) i := rfl
    rw [eI]
    exact utRt_footKeptA J hx hc h1 h2 w (.irq i hi)

end

end

end Fl4ProofsA64.P3
