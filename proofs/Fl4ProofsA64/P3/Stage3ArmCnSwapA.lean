/-
P3 (AArch64, merge line, D8 step 5 (iii)): **the CNode Rotate arm, source = destination** — the caller's Restart,
then `cdt::swap` (cnode.rs `decode_rotate`: the source's new cap to the pivot, the pivot's to the source), against
l4v `cap_swap`, keeps `JStage3A`.

* `swap_fbA`: `swap` and the first-badged bit, exactly (the twin of `P3/SwapA.swap_bitA`, bit 49; `linkFbA` and
  `set_nf_fbE` of `P3/Stage3CnMoveA`).
* `J5A.swapA`: the concrete J5 slot across a swap, at the ghost `swGA` (`MdbInvA.ren_swp`, `IrqRunA.ren`,
  `HandlersActiveA.ren`), for new caps of the shapes, badges and IRQs of the caps they replace.
* `capSwap_outA`: every outcome of `cap_swap` (two `set_cap`s, then `swapFinA`'s CDT and original flags).
* `CapsFromA.of_swapA`: the slot caps after a swap, derived both ways.
* `JStage3A.cnodeRotateSwA`: the arm, one `of_capDerivA` application; final-state `SysL` and J7 as hypotheses
  (Option A/X). Case hypotheses: the decode's facts about the two new caps and the two CNode slots.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3ArmCnRotA
import Fl4ProofsA64.P3.SwapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "FBB" => (562949953421312#u64 : U64)

/-- **Every outcome of `cap_swap`** (the inversion of `capSwap_memA`): two `set_cap`s, then `swapFinA`'s CDT and
original flags; the extended state aside. -/
theorem capSwap_outA {σ σ' : Fl4SpecA64.State Unit} {a1 a2 : Fl4SpecA64.Cap} {s1 s2 : Fl4SpecA64.CslotPtr}
    (h : ((), σ') ∈ (Fl4SpecA64.capSwap (Z := Unit) a1 s1 a2 s2 σ).1) :
    ∃ σa σb, ((), σa) ∈ (setCap (Z := Unit) a2 s1 σ).1 ∧ ((), σb) ∈ (setCap (Z := Unit) a1 s2 σa).1 ∧
      σ'.cdt = (swapFinA σb s1 s2).cdt ∧ σ'.isOriginalCap = (swapFinA σb s1 s2).isOriginalCap ∧
      σ'.kheap = σb.kheap ∧ σ'.machineState = σb.machineState := by
  unfold Fl4SpecA64.capSwap at h
  obtain ⟨⟨_, σ1⟩, h1, h⟩ := mem_bindA.1 h
  obtain ⟨⟨_, σ2⟩, h2, h⟩ := mem_bindA.1 h
  refine ⟨σ1, σ2, h1, h2, ?_⟩
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt s1, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt s2, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = (σ2.cdt, σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = ((fun n => if σ2.cdt n = some s1 then some s2 else if σ2.cdt n = some s2 then some s1
    else σ2.cdt n), σ2) := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  unfold setCdt at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = (σ2, σ2) := hy
  obtain rfl : x = _ := hx
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  unfold doExtendedOp at hx
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = _ := hy
  obtain ⟨z, hz, hx⟩ := mem_bindA.1 hx
  have ez := hz.2
  obtain rfl : x = _ := hx
  rw [ez] at h
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain rfl : x = _ := hx
  unfold setOriginal at h
  obtain ⟨x, hx, h⟩ := mem_bindA.1 h
  obtain ⟨y, hy, hx⟩ := mem_bindA.1 hx
  obtain rfl : y = _ := hy
  obtain rfl : x = _ := hx
  obtain ⟨y, hy, h⟩ := mem_bindA.1 h
  obtain rfl : y = _ := hy
  have e := (Prod.mk.inj h).2
  subst e
  exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

theorem fb_okA (s : S) (x : U64) : obj.Slot.first_badged st x s = ok (fbA st s x) := by
  unfold obj.Slot.first_badged obj.Slot.next_word fbA
  simp only [lift, bind_ok, cte_next, L.read_eq, fb_val]

/-- `set_next` keeps bit 49 of every `OS` slot (the twin of `bit_next`). -/
theorem fb_nextA (hO : OSOK T Ω Sg OS) (s : S) {p y : U64} (hp : p ∈ OS) (hy : y ∈ OS) (n : U64) :
    L.mem (L.wr s (wa p 24#u64) ((L.mem s (wa p 24#u64) &&& ~~~ obj.MDB_PTR_MASK) ||| (n &&& obj.MDB_PTR_MASK)))
      (wa y 24#u64) &&& FBB = L.mem s (wa y 24#u64) &&& FBB := by
  by_cases e : y = p
  · rw [e, w24_self hO s hp]
    exact ptr_bitsFA _ _ _ _ (by unfold obj.MDB_PTR_MASK; rfl) (by unfold obj.MDB_PTR_MASK; rfl)
  · rw [w24_wr24 hO s hp hy e]

set_option maxHeartbeats 4000000 in
/-- **`swap` and the first-badged bit, exactly** (module docstring): the two slots exchange their bits, every other
`OS` slot keeps its own. Hypotheses as `cdt.swap.lrW`. -/
theorem swap_fbA (hO : OSOK T Ω Sg OS) {s : S} {pv nx : U64 → U64} (hL : LR st OS s pv nx) {x1 x2 : U64}
    {c1 c2 : capability.Cap} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hne : x1 ≠ x2) (hs1 : obj.sext48 x1 = ok x1)
    (hs2 : obj.sext48 x2 = ok x2) (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2)
    (hp1 : pv x1 ≠ 0#u64 → pv x1 ∈ OS) (hn1 : nx x1 ≠ 0#u64 → nx x1 ∈ OS)
    (hp2 : pv x2 ≠ 0#u64 → pv x2 ∈ OS) (hn2 : nx x2 ≠ 0#u64 → nx x2 ∈ OS) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' =>
      (∀ y ∈ OS, y ≠ x1 → y ≠ x2 → fbA st s' y = fbA st s y) ∧ fbA st s' x1 = fbA st s x2 ∧
      fbA st s' x2 = fbA st s x1 ⦄ := by
  obtain ⟨a1, b1, he1, -⟩ := CapRt.decode_encode c1 hw1
  obtain ⟨a2, b2, he2, -⟩ := CapRt.decode_encode c2 hw2
  unfold cdt.swap
  rw [set_cap_eq he2, bind_ok, set_cap_eq he1, bind_ok]
  have L2 : LR st OS (L.wr (L.wr (L.wr (L.wr s x1 a2) (wa x1 8#u64) b2) x2 a1) (wa x2 8#u64) b1) pv nx :=
    (hL.wr2 hO hx1).wr2 hO hx2
  have K2 : ∀ y ∈ OS, L.mem (L.wr (L.wr (L.wr (L.wr s x1 a2) (wa x1 8#u64) b2) x2 a1) (wa x2 8#u64) b1)
      (wa y 24#u64) = L.mem s (wa y 24#u64) := fun y hy =>
    ((set_cap_links hO hx2 y hy).2).trans ((set_cap_links hO hx1 y hy).2)
  generalize L.wr (L.wr (L.wr (L.wr s x1 a2) (wa x1 8#u64) b2) x2 a1) (wa x2 8#u64) b1 = s2 at L2 K2 ⊢
  have ef1 : fbA st s2 x1 = fbA st s x1 := by unfold fbA; rw [K2 x1 hx1]
  rw [slot_prev_eq s2 x1, bind_ok, (L2 x1 hx1).1, next_eq, bind_ok, (L2 x1 hx1).2, revocable_eqA, bind_ok,
    fb_okA s2 x1, bind_ok]
  simp only [obj.Slot.is_null, bind_ok]
  -- stage 3: `P1.NEXT := x2`
  refine WP.spec_bind (Pₘ := fun s3 => LR st OS s3 pv (LkAbs.s3 0#u64 pv nx x1 x2) ∧
      ∀ y ∈ OS, L.mem s3 (wa y 24#u64) &&& FBB = L.mem s (wa y 24#u64) &&& FBB) ?_ fun s3 h3 => ?_
  · split
    · rename_i hp0
      have hP0 : pv x1 = 0#u64 := by simpa using hp0
      refine (WP.spec_ok _).2 ⟨L2.congr (fun _ _ => rfl) fun z _ => ?_, fun y hy => by rw [K2 y hy]⟩
      unfold LkAbs.s3; simp [hP0]
    · rename_i hp0
      have hP0 : pv x1 ≠ 0#u64 := by simpa using hp0
      rw [set_next_eq, WP.spec_ok]
      refine ⟨(L2.nw hO (hp1 hP0) (link_bits _ _) hs2).congr (fun _ _ => rfl) fun z _ => ?_,
        fun y hy => by rw [fb_nextA hO s2 (hp1 hP0) hy x2, K2 y hy]⟩
      unfold LkAbs.s3; by_cases e : z = pv x1 <;> simp [e, hP0]
  obtain ⟨L3, B3⟩ := h3
  -- stage 4: `N1.PREV := x2`
  refine WP.spec_bind (Pₘ := fun s4 => LR st OS s4 (LkAbs.s4 0#u64 pv nx x1 x2) (LkAbs.s3 0#u64 pv nx x1 x2) ∧
      ∀ y ∈ OS, L.mem s4 (wa y 24#u64) &&& FBB = L.mem s (wa y 24#u64) &&& FBB) ?_ fun s4 h4 => ?_
  · split
    · rename_i hn0
      have hN0 : nx x1 = 0#u64 := by simpa using hn0
      refine (WP.spec_ok _).2 ⟨L3.congr (fun z _ => ?_) (fun _ _ => rfl), B3⟩
      unfold LkAbs.s4; simp [hN0]
    · rename_i hn0
      have hN0 : nx x1 ≠ 0#u64 := by simpa using hn0
      rw [set_prev_eq, WP.spec_ok]
      refine ⟨(L3.prev hO (hn1 hN0) x2).congr (fun z _ => ?_) (fun _ _ => rfl),
        fun y hy => by rw [w24_wr16 hO s3 (hn1 hN0) hy]; exact B3 y hy⟩
      unfold LkAbs.s4; by_cases e : z = nx x1 <;> simp [e, hN0]
  obtain ⟨L4, B4⟩ := h4
  have ef2 : fbA st s4 x2 = fbA st s x2 := by unfold fbA; rw [B4 x2 hx2]
  have hP2 : LkAbs.s4 0#u64 pv nx x1 x2 x2 ≠ 0#u64 → LkAbs.s4 0#u64 pv nx x1 x2 x2 ∈ OS := by
    unfold LkAbs.s4; split
    · exact fun _ => hx2
    · exact hp2
  have hN2 : LkAbs.s3 0#u64 pv nx x1 x2 x2 ≠ 0#u64 → LkAbs.s3 0#u64 pv nx x1 x2 x2 ∈ OS := by
    unfold LkAbs.s3; split
    · exact fun _ => hx2
    · exact hn2
  rw [slot_prev_eq s4 x2, bind_ok, (L4 x2 hx2).1, next_eq, bind_ok, (L4 x2 hx2).2, revocable_eqA, bind_ok,
    fb_okA s4 x2, bind_ok]
  -- stages 5–8: slot 1 and slot 2 get each other's flags, exactly
  rw [set_prev_eq s4 x1 _, bind_ok]
  refine WP.spec_bind (set_nf_fbE _ x1 _ _ (fbA st s4 x2)) ?_
  rintro s6 ⟨w6, rfl, hw6⟩
  rw [set_prev_eq _ x2 _, bind_ok]
  refine WP.spec_bind (set_nf_fbE _ x2 _ _ (fbA st s2 x1)) ?_
  rintro s8 ⟨w8, rfl, hw8⟩
  rw [ef2] at hw6
  rw [ef1] at hw8
  have B8 : ∀ y ∈ OS, y ≠ x1 → y ≠ x2 → L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64)
      (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6) (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8)
      (wa y 24#u64) &&& FBB = L.mem s (wa y 24#u64) &&& FBB := fun y hy e1 e2 => by
    rw [w24_wr24 hO _ hx2 hy e2, w24_wr16 hO _ hx2 hy, w24_wr24 hO _ hx1 hy e1, w24_wr16 hO _ hx1 hy]
    exact B4 y hy
  have X1 : L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
      (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8) (wa x1 24#u64) &&& FBB =
      (if fbA st s x2 then FBB else 0#u64) := by
    rw [w24_wr24 hO _ hx2 hx1 hne, w24_wr16 hO _ hx2 hx1, w24_self hO _ hx1]; exact hw6
  have X2 : L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
      (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8) (wa x2 24#u64) &&& FBB =
      (if fbA st s x1 then FBB else 0#u64) := by
    rw [w24_self hO _ hx2]; exact hw8
  generalize L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
    (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8 = s8 at B8 X1 X2 ⊢
  try simp only [obj.Slot.is_null, bind_ok]
  -- stages 9–10: `P2.NEXT := x1`, `N2.PREV := x1`
  refine WP.spec_bind (linkFbA hO s8 (p := LkAbs.s4 0#u64 pv nx x1 x2 x2) (x := x1) ?_ (Or.inl rfl))
    fun s9 h9 => ?_
  · exact fun h => hP2 (by simpa using h)
  refine WP.spec_mono (linkFbA hO s9 (p := LkAbs.s3 0#u64 pv nx x1 x2 x2) (x := x1) ?_ (Or.inr rfl))
    fun s10 h10 => ?_
  · exact fun h => hN2 (by simpa using h)
  have fin : ∀ y b, L.mem s10 (wa y 24#u64) &&& FBB = (if b then FBB else 0#u64) → fbA st s10 y = b := by
    intro y b h
    show (L.mem s10 (wa y 24#u64) &&& FBB != 0#u64) = b
    rw [h]
    cases b <;> rfl
  refine ⟨fun y hy e1 e2 => ?_, fin _ _ (by rw [h10 x1 hx1, h9 x1 hx1]; exact X1),
    fin _ _ (by rw [h10 x2 hx2, h9 x2 hx2]; exact X2)⟩
  unfold fbA; rw [h10 y hy, h9 y hy, B8 y hy e1 e2]

/-- **The concrete J5 slot across `cdt::swap`** (module docstring). -/
theorem J5A.swapA {Z : XSetsA} {H : Heap} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState}
    (hO : OSOK H.tcbs H.omega H.frame OS) (J : J5A st Z H OS s σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) {x1 x2 : U64} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hne : x1 ≠ x2)
    (hS1 : IsSlotA Z.th x1) (hS2 : IsSlotA Z.th x2)
    (hn1 : capA st s x1 ≠ .Null) (hn2 : capA st s x2 ≠ .Null)
    (hs1 : obj.sext48 x1 = ok x1) (hs2 : obj.sext48 x2 = ok x2)
    {c1 c2 : capability.Cap} (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2)
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA c1 = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s x1))
    (hbd1 : badgeA c1 = badgeA (capA st s x1)) (hirq1 : ∀ i, c1 = .IrqHandler i ↔ capA st s x1 = .IrqHandler i)
    (hsh2 : Fl4ProofsA64.P1.W7.R.ST.shapeA c2 = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s x2))
    (hbd2 : badgeA c2 = badgeA (capA st s x2)) (hirq2 : ∀ i, c2 = .IrqHandler i ↔ capA st s x2 = .IrqHandler i)
    (hst : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' x1 = c2 ∧ capA st s' x2 = c1 ∧
      (∀ y ∈ OS, y ≠ x1 → y ≠ x2 → capA st s' y = capA st s y) ∧
      J5A st { Z with G := swGA Z.G x1 x2 } H OS s' σ' m' ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hG1 : x1 ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hx1, hn1⟩
  have hG2 : x2 ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hx2, hn2⟩
  have p1 : L.mem s (wa x1 16#u64) ≠ 0#u64 → L.mem s (wa x1 16#u64) ∈ OS := fun h => inOS _ (F.pvm _ hG1 h)
  have q1 : NxA st s x1 ≠ 0#u64 → NxA st s x1 ∈ OS := fun h => inOS _ (F.nxm _ hG1 h)
  have p2 : L.mem s (wa x2 16#u64) ≠ 0#u64 → L.mem s (wa x2 16#u64) ∈ OS := fun h => inOS _ (F.pvm _ hG2 h)
  have q2 : NxA st s x2 ≠ 0#u64 → NxA st s x2 ∈ OS := fun h => inOS _ (F.nxm _ hG2 h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.swap.lrWF (osokA hO) (LR.self s) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 q1 p2 q2)
    (swap_bitA hO (LR.self s) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 q1 p2 q2))
    (swap_fbA hO (LR.self s) hx1 hx2 hne hs1 hs2 hw1 hw2 p1 q1 p2 q2)) ?_
  rintro s' ⟨⟨⟨w, hLR, e1, e2, ek⟩, hbk, hb1, hb2⟩, hfk, hf1, hf2⟩
  have rv : ∀ y z, L.mem s' (wa y 24#u64) &&& RVB = (if ((L.mem s (wa z 24#u64) &&& RVB) != 0#u64) then RVB
      else 0#u64) → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s z := by
    intro y z h
    unfold Fl4ProofsA64.P1.W7.R.ST.revA
    have h' : L.mem s' (wa y 24#u64) &&& (281474976710656#u64 : U64) =
        (if ((L.mem s (wa z 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) then 281474976710656#u64
          else 0#u64) := h
    rw [h']
    cases ((L.mem s (wa z 24#u64) &&& (281474976710656#u64 : U64)) != 0#u64) <;> rfl
  have sw : ∀ a, (a = x1 ∧ swp x1 x2 a = x2) ∨ (a = x2 ∧ swp x1 x2 a = x1) ∨
      (a ≠ x1 ∧ a ≠ x2 ∧ swp x1 x2 a = a) := fun a => by
    unfold swp
    by_cases h1 : a = x1
    · exact Or.inl ⟨h1, by rw [if_pos h1]⟩
    · by_cases h2 : a = x2
      · exact Or.inr (Or.inl ⟨h2, by rw [if_neg h1, if_pos h2]⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, by rw [if_neg h1, if_neg h2]⟩)
  have capR : ∀ a ∈ Z.G.chains.flatten, Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s' (swp x1 x2 a)) =
        Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s a) ∧ badgeA (capA st s' (swp x1 x2 a)) = badgeA (capA st s a) ∧
      (∀ i, capA st s' (swp x1 x2 a) = .IrqHandler i ↔ capA st s a = .IrqHandler i) := fun a ha => by
    rcases sw a with ⟨e, ew⟩ | ⟨e, ew⟩ | ⟨f1, f2, ew⟩
    · rw [ew, e2, e]; exact ⟨hsh1, hbd1, hirq1⟩
    · rw [ew, e1, e]; exact ⟨hsh2, hbd2, hirq2⟩
    · rw [ew, ek a (inOS a ha) f1 f2]; exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
  have M : MdbInvA st (renG x1 x2 Z.G.chains) (Fl4Proofs.P3.Mdb.conjPar (Equiv.swap x1 x2) Z.G.par) s' := by
    refine MdbInvA.ren_swp hT.lk hT.tree J.1.1 (hO.nz x1 hx1) (hO.nz x2 hx2) (fun a ha => ?_)
      (fun a ha => ⟨(capR a ha).1, (capR a ha).2.1⟩) (fun a ha => ?_) (fun a ha => ?_)
    · have hm : swp x1 x2 a ∈ OS := swp_os hx1 hx2 (inOS a ha)
      rw [(hLR _ hm).2, swp_tr, swp_tr]
      exact (LkAbs.sw_ok F hG1 hG2 hne ha).1
    · rcases sw a with ⟨e, ew⟩ | ⟨e, ew⟩ | ⟨f1, f2, ew⟩
      · rw [ew, e]; exact rv _ _ hb2
      · rw [ew, e]; exact rv _ _ hb1
      · rw [ew]
        unfold Fl4ProofsA64.P1.W7.R.ST.revA
        have := hbk a (inOS a ha) f1 f2
        exact congrArg (fun v => v != 0#u64) this
    · rcases sw a with ⟨e, ew⟩ | ⟨e, ew⟩ | ⟨f1, f2, ew⟩
      · rw [ew, e]; exact hf2
      · rw [ew, e]; exact hf1
      · rw [ew]; exact hfk a (inOS a ha) f1 f2
  refine ⟨w, e1, e2, ek, ⟨M, ?_, ?_⟩, J.2.1, fun y hy hns => ?_⟩
  · exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ren J.1.2.1 (fun y hy i => (capR y hy).2.2 i)
  · exact Fl4ProofsA64.P1.W7.R.ST.HandlersActiveA.ren J.1.2.2 (fun y hy i h => ((capR y hy).2.2 i).1 h) w.1
      (hst s' w)
  · have f1 : y ≠ x1 := fun e => hns (e ▸ hS1)
    have f2 : y ≠ x2 := fun e => hns (e ▸ hS2)
    rw [ek y hy f1 f2]; exact J.2.2 y hy hns

/-- **`swap` and the revocable bit** (module docstring), over the tree: the two slots exchange their bits, every other
`OS` slot keeps its own. -/
theorem swap_revT {G : List (List U64)} {par : U64 → Option U64} (hO : OSOK T Ω Sg OS) {s : S}
    (hT : TreeA st OS G par s) {x1 x2 : U64}
    {c1 c2 : capability.Cap} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hne : x1 ≠ x2) (hn1 : capA st s x1 ≠ .Null)
    (hn2 : capA st s x2 ≠ .Null) (hs1 : obj.sext48 x1 = ok x1)
    (hs2 : obj.sext48 x2 = ok x2) (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' =>
      (∀ y ∈ OS, y ≠ x1 → y ≠ x2 → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y) ∧ Fl4ProofsA64.P1.W7.R.ST.revA st s' x1 = Fl4ProofsA64.P1.W7.R.ST.revA st s x2 ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s' x2 = Fl4ProofsA64.P1.W7.R.ST.revA st s x1 ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hG1 : x1 ∈ G.flatten := (hT.lk.members _).2 ⟨hx1, hn1⟩
  have hG2 : x2 ∈ G.flatten := (hT.lk.members _).2 ⟨hx2, hn2⟩
  exact WP.spec_mono (swap_bitA hO (LR.self s) hx1 hx2 hne hs1 hs2 hw1 hw2
    (fun h => inOS _ (F.pvm _ hG1 h)) (fun h => inOS _ (F.nxm _ hG1 h))
    (fun h => inOS _ (F.pvm _ hG2 h)) (fun h => inOS _ (F.nxm _ hG2 h)))
    fun _ ⟨hbk, hb1, hb2⟩ => ⟨fun y hy e1 e2 => revA_of_rvb_eqA (hbk y hy e1 e2), revA_of_rvbA hb1, revA_of_rvbA hb2⟩

/-- **The slot caps after a swap**: each slot holds a cap derived from the other's. -/
theorem CapsFromA.of_swapA {s s' : S} {x1 x2 : U64} (h1 : x1 ∈ OS) (h2 : x2 ∈ OS)
    {c1 c2 : capability.Cap} (hD1 : Fl4ProofsA64.P3.DerivA c1 (capA st s x1))
    (hD2 : Fl4ProofsA64.P3.DerivA c2 (capA st s x2)) (e1 : capA st s' x1 = c2) (e2 : capA st s' x2 = c1)
    (ek : ∀ y ∈ OS, y ≠ x1 → y ≠ x2 → capA st s' y = capA st s y)
    (hal1 : UA c1 (capA st s x1)) (hal2 : UA c2 (capA st s x2))
    (hr : ∀ y ∈ OS, y ≠ x1 → y ≠ x2 → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y)
    (hr1 : Fl4ProofsA64.P1.W7.R.ST.revA st s' x1 = Fl4ProofsA64.P1.W7.R.ST.revA st s x2) (hr2 : Fl4ProofsA64.P1.W7.R.ST.revA st s' x2 = Fl4ProofsA64.P1.W7.R.ST.revA st s x1) : CapsFromA st OS s s' := by
  refine ⟨fun u hu => ?_, fun v hv => ?_, fun u hu fu => ?_⟩
  · by_cases f1 : u = x1
    · exact Or.inr ⟨x2, h2, by rw [f1, e1]; exact hD2⟩
    by_cases f2 : u = x2
    · exact Or.inr ⟨x1, h1, by rw [f2, e2]; exact hD1⟩
    exact Or.inr ⟨u, hu, by rw [ek u hu f1 f2]; exact .refl _⟩
  · by_cases f1 : v = x1
    · exact Or.inr ⟨x2, h2, by rw [e2, f1]; exact hD1⟩
    by_cases f2 : v = x2
    · exact Or.inr ⟨x1, h1, by rw [e1, f2]; exact hD2⟩
    exact Or.inr ⟨v, hv, by rw [ek v hv f1 f2]; exact .refl _⟩
  · right
    by_cases f1 : u = x1
    · rw [f1, e1] at fu
      exact ⟨x2, h2, by rw [← hD2.isFr]; exact fu, by rw [f1, e1, hal2.base], by rw [f1, e1, hal2.top], by rw [f1, hr1]⟩
    by_cases f2 : u = x2
    · rw [f2, e2] at fu
      exact ⟨x1, h1, by rw [← hD1.isFr]; exact fu, by rw [f2, e2, hal1.base], by rw [f2, e2, hal1.top], by rw [f2, hr2]⟩
    · exact ⟨u, hu, by rw [← ek u hu f1 f2]; exact fu, by rw [ek u hu f1 f2], by rw [ek u hu f1 f2],
        (hr u hu f1 f2).symm⟩

end

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across the CNode Rotate arm, source = destination** (module docstring). The source's new cap `ns`
goes to the pivot, the pivot's `np` to the source. -/
theorem JStage3A.cnodeRotateSwA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sp : Fl4SpecA64.CslotPtr) {ps pp : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCp : sp.1 = specPtr pp ∧ Z.th pp = some (.cnode sp.2.length))
    (hsp : cslotAddrA ss ≠ cslotAddrA sp)
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hpn : capA st s (cslotAddrA sp) ≠ .Null)
    (hsx : obj.sext48 (cslotAddrA ss) = ok (cslotAddrA ss)) (hpx : obj.sext48 (cslotAddrA sp) = ok (cslotAddrA sp))
    {np : capability.Cap} {ap : Fl4SpecA64.Cap} (hcp : CapRelA np ap) (hwp : CapRt.EncWf np) (hnp : np ≠ .Null)
    (hDp : Fl4ProofsA64.P3.DerivA np (capA st s (cslotAddrA sp))) (halp : UA np (capA st s (cslotAddrA sp)))
    (hshp : Fl4ProofsA64.P1.W7.R.ST.shapeA np = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA sp)))
    (hbdp : badgeA np = badgeA (capA st s (cslotAddrA sp)))
    (hirqp : ∀ i, np = .IrqHandler i ↔ capA st s (cslotAddrA sp) = .IrqHandler i)
    (hop : CapObjOkA Z np) (hokp : CapOkA σ.interruptIrqNode ss ap) (hscp : NoIdleCapV m n ap)
    {ns : capability.Cap} {an : Fl4SpecA64.Cap} (hcs : CapRelA ns an) (hws : CapRt.EncWf ns) (hns : ns ≠ .Null)
    (hDs : Fl4ProofsA64.P3.DerivA ns (capA st s (cslotAddrA ss))) (hals : UA ns (capA st s (cslotAddrA ss)))
    (hshs : Fl4ProofsA64.P1.W7.R.ST.shapeA ns = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbds : badgeA ns = badgeA (capA st s (cslotAddrA ss)))
    (hirqs : ∀ i, ns = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hos : CapObjOkA Z ns) (hoks : CapOkA σ.interruptIrqNode sp an) (hscs : NoIdleCapV m n an)
    (symL : ∀ s2, cdt.swap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) ns (cslotAddrA ss) np (cslotAddrA sp) =
      ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.swap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) ns (cslotAddrA ss) np (cslotAddrA sp) =
      ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) →
      cdt.swap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) ns (cslotAddrA ss) np (cslotAddrA sp) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capSwap (Z := Unit) an ss ap sp (stUpdA σ σ.curThread x .restart)).1 →
      J7A st (J7R2A st ar nA) { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } H OS s2 σ2 m) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.swap st (L.wr s (stA (L.curW s)) sched.TS_RESTART) ns (cslotAddrA ss) np (cslotAddrA sp) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capSwap (Z := Unit) an ss ap sp (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } H OS U Ac Pp Tb Lv ia ie N E Rp Bf
        stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAp : AbsSlotA Z.th sp := ⟨pp, hCp.1, Or.inl hCp.2⟩
  obtain ⟨x, hk, heq, -, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  generalize hs0 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s0 at heq J1 hOS1 sysl symL j7 ⊢
  generalize hσ0 : stUpdA σ σ.curThread x .restart = σ0 at J1 j7 ⊢
  have hirqN : σ0.interruptIrqNode = σ.interruptIrqNode := by rw [← hσ0]; rfl
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hpS := hAp.isSlot hP
  have xs : cslotAddrA ss ∈ OS := RS.sub _ hsS
  have xp : cslotAddrA sp ∈ OS := RS.sub _ hpS
  have cs0 : capA st s0 (cslotAddrA ss) = capA st s (cslotAddrA ss) := hOS1.capA xs
  have cp0 : capA st s0 (cslotAddrA sp) = capA st s (cslotAddrA sp) := hOS1.capA xp
  rw [← cs0] at hsn hDs hals hshs hbds hirqs
  rw [← cp0] at hpn hDp halp hshp hbdp hirqp
  have hne : ss ≠ sp := fun e => hsp (by rw [e])
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s0 :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s0 y = .Null := J1.j5.2.2
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  have mv := WP.spec_and (WP.spec_and
    (cap_swap_refinesA s0 σ0 Z.G J1.j.1.st J1.j.1.cdt hP hO hTr J1.j5.2.1 hnul hAs hAp hne hsn hpn hsx hpx
      hcs hcp hws hwp hns hnp hals halp)
    (swap_revT hO hTr xs xp hsp hsn hpn hsx hpx hws hwp))
    (J5A.swapA (σ' := σ0) (m := m) (m' := m) hO J1.j5 hTr xs xp hsp hsS hpS hsn hpn hsx hpx hws hwp hshs hbds
      hirqs hshp hbdp hirqp (fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))))
  obtain ⟨s2, hs2, ⟨⟨σ2, hm, hst2, hcdt2, -, HS, hcs2, hp1, hp2, hpo⟩, hrk, hr1, hr2⟩, w, e1, e2, ek, -⟩ := spec_existsA mv
  have j5' : J5A st { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } H OS s2 σ2 m := by
    obtain ⟨s2', hs2', -, -, -, -, J5'⟩ := spec_existsA
      (J5A.swapA (σ' := σ2) (m := m) (m' := m) hO J1.j5 hTr xs xp hsp hsS hpS hsn hpn hsx hpx hws hwp hshs hbds
        hirqs hshp hbdp hirqp (fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))))
    rw [hs2] at hs2'; have e := okinj hs2'; subst e; exact J5'
  have jx : JAtZAX (L := L) AR { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } s2 a σ2 m := by
    refine J1.j.of_slotWrites w (fun b hb' hb => hoff b hb hb') hfal _ HS hst2 hcdt2 (fun y hy => ?_)
      (PtClosedA.ofTab (PtCapClosedA.of_swap (PtSrcA.of_deriv hsS hDs) (PtSrcA.of_deriv hpS hDp) hcs2)
        (TabClosedA.of_swapC hsS hpS hp1 hp2 hpo
          (fun r hk => by rw [capAtA_eq]; first | exact DerivA.root_of hDs hk | (rw [← cs0]; exact DerivA.root_of hDs hk))
          (fun r hk => by rw [capAtA_eq]; first | exact DerivA.root_of hDp hk | (rw [← cp0]; exact DerivA.root_of hDp hk))
          (fun r hk => by rw [capAtA_eq]; first | exact DerivA.pt_of hDs hk | (rw [← cs0]; exact DerivA.pt_of hDs hk))
          (fun r hk => by rw [capAtA_eq]; first | exact DerivA.pt_of hDp hk | (rw [← cp0]; exact DerivA.pt_of hDp hk))))
    rcases hcs2 y hy with e | e | e <;> rw [e]
    · exact J1.j.capObj hy
    · exact hos
    · exact hop
  have F : CapsFromA st OS s0 s2 := CapsFromA.of_swapA xs xp hDs hDp e1 e2 ek hals halp hrk hr1 hr2
  -- the spec side
  obtain ⟨σa, σb, h1, h2, ecdt, eorig, ekh, ems⟩ := capSwap_outA hm
  obtain ⟨c1, o1, m1⟩ := setCap_keepsA h1
  obtain ⟨c2, o2, m2⟩ := setCap_keepsA h2
  have W : WfKeepA σ0 σ2 :=
    ((setCap_wfA _ _ _ _ h1).trans (setCap_wfA _ _ _ _ h2)).trans (WfKeepA.of_kheap ekh)
  have hms : σ2.machineState = σ0.machineState := by rw [ems, m2, m1]
  have kk : ∀ r : Fl4SpecA64.CslotPtr, (r = ss ∨ r = sp) → σ0.kheap r.1 ≠ none := by
    intro r hr
    rcases hr with e | e <;> rw [e]
    · obtain ⟨cs, hk0, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      rw [hCs.1, hk0]; simp
    · obtain ⟨cs, hk0, -⟩ := J1.j.1.st.cnode pp _ hCp.2
      rw [hCp.1, hk0]; simp
  have ecd : σ2.cdt = fun r => (σ0.cdt (Equiv.swap ss sp r)).map (Equiv.swap ss sp) := by
    rw [ecdt, swap_cdt_eqA _ _ _ hne, c2, c1]
  have eor : σ2.isOriginalCap = fun r => σ0.isOriginalCap (Equiv.swap ss sp r) := by
    rw [eorig, swap_io_eqA _ _ _ hne, o2, o1]
  have ec : ∀ r, σ2.cdt r = (σ0.cdt (Equiv.swap ss sp r)).map (Equiv.swap ss sp) := fun r => congrFun ecd r
  have eo : ∀ r, σ2.isOriginalCap r = σ0.isOriginalCap (Equiv.swap ss sp r) := fun r => congrFun eor r
  have fix : ∀ r, ¬ (r = ss ∨ r = sp) → Equiv.swap ss sp r = r := fun r hr =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hr (Or.inl e)) (fun e => hr (Or.inr e))
  have hcdtS : ∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ0.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ0.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0) := by
    intro p q h sl hsl
    rw [ec] at h
    cases h0 : σ0.cdt (Equiv.swap ss sp p) with
    | none => rw [h0] at h; exact absurd h (by simp)
    | some y0 =>
      rw [h0] at h
      have ey : Equiv.swap ss sp y0 = q := Option.some.inj h
      rcases hsl with e | e
      · by_cases hx : p = ss ∨ p = sp
        · exact Or.inl (by rw [e]; exact kk _ hx)
        · rw [fix p hx] at h0
          exact Or.inr ⟨p, y0, h0, Or.inl e⟩
      · by_cases hy : y0 = ss ∨ y0 = sp
        · have hq : q = ss ∨ q = sp := by
            rw [← ey]
            rcases hy with e' | e' <;> rw [e']
            · rw [Equiv.swap_apply_left]; exact Or.inr rfl
            · rw [Equiv.swap_apply_right]; exact Or.inl rfl
          exact Or.inl (by rw [e]; exact kk _ hq)
        · exact Or.inr ⟨_, y0, h0, Or.inr (by rw [e, ← ey, fix y0 hy])⟩
  have horig : ∀ p, σ2.isOriginalCap p = true → σ0.kheap p.1 ≠ none ∨ σ0.isOriginalCap p = true := fun p h => by
    by_cases hx : p = ss ∨ p = sp
    · exact Or.inl (kk _ hx)
    · rw [eo, fix p hx] at h; exact Or.inr h
  have origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z.th sl := fun p h => by
    by_cases hx : p = ss ∨ p = sp
    · rcases hx with e | e <;> rw [e]
      · exact hAs
      · exact hAp
    · rw [eo, fix p hx] at h; exact J1.origLive p h
  have capE : ∀ sl c, specCapAtA σ2 sl = some c →
      specCapAtA σ0 sl = some c ∨ (sl = ss ∧ c = ap) ∨ (sl = sp ∧ c = an) := by
    refine specCapAtA_orA (Q := fun sl c => (sl = ss ∧ c = ap) ∨ (sl = sp ∧ c = an)) HS (fun p o h => ?_)
    rw [ekh] at h
    obtain ⟨ob, kb, cb, wb⟩ := setCap_objsA h2 p o h
    obtain ⟨oa, ka, ca, wa'⟩ := setCap_objsA h1 p ob kb
    refine ⟨oa, ka, fun b c hb => ?_, fun n => (wb n).trans (wa' n)⟩
    rcases cb b c hb with h | h
    · exact Or.inl (Or.inr h)
    · rcases ca b c h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hsc : ∀ sl c, specCapAtA σ2 sl = some c → (∃ sl0, specCapAtA σ0 sl0 = some c) ∨ NoIdleCapV m n c :=
    fun sl c h => by
      rcases capE sl c h with h | ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inl ⟨sl, h⟩
      · exact Or.inr (e ▸ hscp)
      · exact Or.inr (e ▸ hscs)
  have nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := fun sl h => by
    by_cases f1 : sl = ss
    · exfalso
      rw [f1] at h
      exact specCap_nnA jx.1.st hAs
        (fun h' => hnp ((show capAtA (L.mem s2) (cslotAddrA ss) = np from e1).symm.trans h')) h
    by_cases f2 : sl = sp
    · exfalso
      rw [f2] at h
      exact specCap_nnA jx.1.st hAp
        (fun h' => hns ((show capAtA (L.mem s2) (cslotAddrA sp) = ns from e2).symm.trans h')) h
    have hx : ¬ (sl = ss ∨ sl = sp) := fun h' => h'.elim f1 f2
    rw [eo, fix sl hx]
    rcases capE sl _ h with h0 | ⟨e, -⟩ | ⟨e, -⟩
    · exact J1.nullOrig sl h0
    · exact absurd e f1
    · exact absurd e f2
  -- the buffer slots, the tables
  have wA : WritesIn st s0 s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    RS.sub _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, capA st s2 (sbWordA t) = capA st s0 (sbWordA t) := fun t ht =>
    ek _ (sbS t ht) (cnSlot_ne_sbA hP hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_sbA hP hCp.1 hCp.2 ((J1.j.1.thT t).2 ht))
  have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s0 (ibWordA t) :=
    fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover : BufCover st Z.T Bf s2 σ2 := BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
    (fun t ht => (J1.j.1.thT t).2 ht) HS ib (fun t ht => by rw [sbK t ht]; exact .refl _)
  have bufNative : BufNativeA Z.T (L.mem s2) := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
    rw [sbK t ht] at h
    have hb := J1.bufNative t ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s0) Pt →
      VsKeep st (L.ksb s0) Pt s0 s2 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } m OS s2 σ2 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
    exact UnmPtSpecA.derivA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp), S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J1.unmPt
  have bufOff : BufOffA st { Z with G := swGA Z.G (cslotAddrA ss) (cslotAddrA sp) } OS s2 Bf :=
    ⟨J1.bufOff.os, fun b hb => by rw [w.1]; exact J1.bufOff.vs b hb,
      fun b hb q hq => J1.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J1.bufOff.vcw,
          fun bp hbp => (J1.bufOff.pin bp hbp).keepC rfl rfl fun t ht _ => sbK t ht⟩
  have sinv : SInvXA σ2 m n :=
    J1.sinv.capSwap (by rw [hirqN]; exact hokp) (by rw [hirqN]; exact hoks) hm
  have hm0 : ((), σ2) ∈ (Fl4SpecA64.capSwap (Z := Unit) an ss ap sp (stUpdA σ σ.curThread x .restart)).1 := by
    rw [hσ0]; exact hm
  have hm' := j7 x s2 σ2 hk hs2 hm0
  refine ⟨x, s2, σ2, hk, heq, hs2, hm0, ?_⟩
  have hfh : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s0 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_fhA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_fhA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_fhA J1.j.1.place hCp.1 hCp.2 ((J1.j.1.thT t).2 ht))
  have htmo : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s0 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_tmoA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_tmoA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_tmoA J1.j.1.place hCp.1 hCp.2 ((J1.j.1.thT t).2 ht))
  have hvt : IdleSlotNewA σ0 σ2 m n := IdleSlotNewA.of_cnodeA J1.sidle fun sl c h => by
    rcases capE sl c h with h | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl h
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      exact Or.inr ⟨_, cs, by rw [e, hCs.1]; exact hk1⟩
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode pp _ hCp.2
      exact Or.inr ⟨_, cs, by rw [e, hCp.1]; exact hk1⟩
  refine ⟨?_, by rw [hσ0]; exact Sched.BodyKeepA.ofSlot HS hms⟩
  exact J1.of_capDerivA (hsub := J1.j5.2.1) (hnul := J1.j5.2.2) (hfh := hfh) (htmo := htmo) (hvt := hvt)
    (symL := symL s2 hs2) (G' := swGA Z.G (cslotAddrA ss) (cslotAddrA sp)) w F HS W hms hoff hfal hcdtS horig
    origLive nullOrig hsc (sysl s2 hs2) jx sinv bufCover bufNative unmPt bufOff j5' hm'

end

end

end Fl4ProofsA64.P3
