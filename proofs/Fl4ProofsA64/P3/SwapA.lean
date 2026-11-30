/-
P3 (aarch64, A64-P3 S3 gen 6, ruling 11:49Z step 1): **the joint `cap_swap` and `cap_swap_for_delete` leaves: FL4's
`cdt::swap` / `cdt::cap_swap_for_delete` refine l4v `cap_swap` / `cap_swap_for_delete`** (CSpace_A, nondeterministic
spec, `Z = Unit`) between two CNode slots of the typed heap, with the whole `JAtZAX` carried and the spec invariant
`SInvXA` — the twin of x86's `P3/SwapRefine` (`swap_refines`, `CdtRel.swap`, `swap_cdt_eq`, `swap_io_eq`), on
`MoveA`'s two-slot machinery.

* **Bit 48 exactly** (A64 P1's `cdt.swap.rvb` gives only "set ⇒ set"): **`swap_bitA`** (`swap.rvb`'s walk with
  `set_nf_rvE` for the two flag writes and `MoveA.linkBitA` — the shared helper, ruling q2 — for the last two link
  writes): the slots exchange their bits, every other `OS` slot keeps its own.
* **`osokA`**: an `OSOK` at the `OS` slot words (`osw`), so A64 P1's `cdt.swap.lrWF` gives `swap`'s write set as
  `OS` slot words (the set `footN_offA` takes).
* Spec side: `swapFinA` / **`capSwap_memA`** (an outcome of `cap_swap`, x86 `capSwap_eq`), `swap_cdt_eqA` /
  `swap_io_eqA` (x86 `swap_cdt_eq` / `swap_io_eq`), `SpecSlotA.swFin`.
* **`CdtRelA.swapA`** (x86 `CdtRel.swap`): the spec's CDT and original-cap map renamed by the transposition of the
  two slots against the ghost renamed by the transposition of their addresses (`swGA`, A64 P1's `cdt.swap.tree`).
* **`cap_swap_refinesA`** (x86 `swap_refines`): two distinct non-null canonical CNode slots, related encodable
  non-null new caps alike the replaced ones ⇒ ∃ outcome of `cap_swap` with `StateRelA`, `CdtRelA` and P1's tree at
  `swGA`, a slot-only spec step, and every slot unchanged or one of the two new caps.
* **`cap_swap_jA`**: at `JEntA`, the whole `JAtZAX` at `swGA` across `swap` (`JAtZAX.of_slotWrites`, `footN_offA`),
  given the new caps name counted objects (`CapObjOkA`), and `SInvXA` across the spec step when the caps may go
  where they are written (`CapOkA`, `SInvXA.capSwap`).
* **`cap_swap_for_delete_jA`**: the same for `cap_swap_for_delete` of two non-null canonical CNode slots (equal slots:
  both sides keep the state, `swGA_self`), the caps the slots' own (`getCap_cnode_memA`), `SInvXA` for slots off the
  IRQ node (`SInvXA.capSwapForDelete`).

Not here: TCB slots (later, with the TCB / delete paths). Named premise: none (gen 7: `SlotApA` is `JEntA.ap`, no longer a premise; `CdtRelA.prev` kept, gen 7).
-/
import Fl4ProofsA64.P3.MoveA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg OS : Set U64}

/-- An `OSOK` at the `OS` slot words (A64 P1's `osw`): P1's write-frame lemmas then give `OS` slot words. -/
theorem osokA (hO : OSOK T Ω Sg OS) : OSOK T {b | InOS OS b} ∅ OS :=
  ⟨fun _ hx => osw hO hx, hO.fit, hO.disj, hO.nz⟩

set_option maxHeartbeats 4000000 in
/-- **`swap` and bit 48, exactly** (module docstring; A64 P1's `cdt.swap.rvb` walk): the two slots exchange their
bits, every other `OS` slot keeps its own. Hypotheses as `cdt.swap.lrW`. -/
theorem swap_bitA (hO : OSOK T Ω Sg OS) {s : S} {pv nx : U64 → U64} (hL : LR st OS s pv nx) {x1 x2 : U64}
    {c1 c2 : capability.Cap} (hx1 : x1 ∈ OS) (hx2 : x2 ∈ OS) (hne : x1 ≠ x2) (hs1 : obj.sext48 x1 = ok x1)
    (hs2 : obj.sext48 x2 = ok x2) (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2)
    (hp1 : pv x1 ≠ 0#u64 → pv x1 ∈ OS) (hn1 : nx x1 ≠ 0#u64 → nx x1 ∈ OS)
    (hp2 : pv x2 ≠ 0#u64 → pv x2 ∈ OS) (hn2 : nx x2 ≠ 0#u64 → nx x2 ∈ OS) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' =>
      (∀ y ∈ OS, y ≠ x1 → y ≠ x2 → L.mem s' (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) ∧
      L.mem s' (wa x1 24#u64) &&& RVB = (if ((L.mem s (wa x2 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) ∧
      L.mem s' (wa x2 24#u64) &&& RVB = (if ((L.mem s (wa x1 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) ⦄ := by
  have hS : P0.StoreTotal st := L.total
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
  rw [slot_prev_eq s2 x1, bind_ok, (L2 x1 hx1).1, next_eq, bind_ok, (L2 x1 hx1).2, revocable_eqA, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st x1 s2 hS) fun f1 _ => ?_
  simp only [obj.Slot.is_null, bind_ok]
  -- stage 3: `P1.NEXT := x2`
  refine WP.spec_bind (Pₘ := fun s3 => LR st OS s3 pv (LkAbs.s3 0#u64 pv nx x1 x2) ∧
      ∀ y ∈ OS, L.mem s3 (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) ?_ fun s3 h3 => ?_
  · split
    · rename_i hp0
      have hP0 : pv x1 = 0#u64 := by simpa using hp0
      refine (WP.spec_ok _).2 ⟨L2.congr (fun _ _ => rfl) fun z _ => ?_, fun y hy => by rw [K2 y hy]⟩
      unfold LkAbs.s3; simp [hP0]
    · rename_i hp0
      have hP0 : pv x1 ≠ 0#u64 := by simpa using hp0
      rw [set_next_eq, WP.spec_ok]
      refine ⟨(L2.nw hO (hp1 hP0) (link_bits _ _) hs2).congr (fun _ _ => rfl) fun z _ => ?_,
        fun y hy => by rw [bit_next hO s2 (hp1 hP0) hy x2, K2 y hy]⟩
      unfold LkAbs.s3; by_cases e : z = pv x1 <;> simp [e, hP0]
  obtain ⟨L3, B3⟩ := h3
  -- stage 4: `N1.PREV := x2`
  refine WP.spec_bind (Pₘ := fun s4 => LR st OS s4 (LkAbs.s4 0#u64 pv nx x1 x2) (LkAbs.s3 0#u64 pv nx x1 x2) ∧
      ∀ y ∈ OS, L.mem s4 (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB) ?_ fun s4 h4 => ?_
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
  have hP2 : LkAbs.s4 0#u64 pv nx x1 x2 x2 ≠ 0#u64 → LkAbs.s4 0#u64 pv nx x1 x2 x2 ∈ OS := by
    unfold LkAbs.s4; split
    · exact fun _ => hx2
    · exact hp2
  have hN2 : LkAbs.s3 0#u64 pv nx x1 x2 x2 ≠ 0#u64 → LkAbs.s3 0#u64 pv nx x1 x2 x2 ∈ OS := by
    unfold LkAbs.s3; split
    · exact fun _ => hx2
    · exact hn2
  rw [slot_prev_eq s4 x2, bind_ok, (L4 x2 hx2).1, next_eq, bind_ok, (L4 x2 hx2).2, revocable_eqA, bind_ok]
  refine WP.spec_bind (P0.obj.Slot.first_badged.p0 st x2 s4 hS) fun f2 _ => ?_
  -- stages 5–8: slot 1 and slot 2 get each other's flags, exactly
  rw [set_prev_eq s4 x1 _, bind_ok]
  refine WP.spec_bind (set_nf_rvE _ x1 _ _ f2) ?_
  rintro s6 ⟨w6, rfl, hw6⟩
  rw [set_prev_eq _ x2 _, bind_ok]
  refine WP.spec_bind (set_nf_rvE _ x2 _ _ f1) ?_
  rintro s8 ⟨w8, rfl, hw8⟩
  rw [B4 x2 hx2] at hw6
  rw [K2 x1 hx1] at hw8
  have B8 : ∀ y ∈ OS, y ≠ x1 → y ≠ x2 → L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64)
      (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6) (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8)
      (wa y 24#u64) &&& RVB = L.mem s (wa y 24#u64) &&& RVB := fun y hy e1 e2 => by
    rw [w24_wr24 hO _ hx2 hy e2, w24_wr16 hO _ hx2 hy, w24_wr24 hO _ hx1 hy e1, w24_wr16 hO _ hx1 hy]
    exact B4 y hy
  have X1 : L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
      (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8) (wa x1 24#u64) &&& RVB =
      (if ((L.mem s (wa x2 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) := by
    rw [w24_wr24 hO _ hx2 hx1 hne, w24_wr16 hO _ hx2 hx1, w24_self hO _ hx1]; exact hw6
  have X2 : L.mem (L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
      (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8) (wa x2 24#u64) &&& RVB =
      (if ((L.mem s (wa x1 24#u64) &&& RVB) != 0#u64) then RVB else 0#u64) := by
    rw [w24_self hO _ hx2]; exact hw8
  generalize L.wr (L.wr (L.wr (L.wr s4 (wa x1 16#u64) (LkAbs.s4 0#u64 pv nx x1 x2 x2)) (wa x1 24#u64) w6)
    (wa x2 16#u64) (pv x1)) (wa x2 24#u64) w8 = s8 at B8 X1 X2 ⊢
  try simp only [obj.Slot.is_null, bind_ok]
  -- stages 9–10: `P2.NEXT := x1`, `N2.PREV := x1` (the shared helper)
  refine WP.spec_bind (linkBitA hO s8 (p := LkAbs.s4 0#u64 pv nx x1 x2 x2) (x := x1) ?_ (Or.inl rfl))
    fun s9 h9 => ?_
  · exact fun h => hP2 (by simpa using h)
  refine WP.spec_mono (linkBitA hO s9 (p := LkAbs.s3 0#u64 pv nx x1 x2 x2) (x := x1) ?_ (Or.inr rfl))
    fun s10 h10 => ?_
  · exact fun h => hN2 (by simpa using h)
  exact ⟨fun y hy e1 e2 => by rw [h10 y hy, h9 y hy]; exact B8 y hy e1 e2,
    by rw [h10 x1 hx1, h9 x1 hx1]; exact X1, by rw [h10 x2 hx2, h9 x2 hx2]; exact X2⟩

end

/-! ## The spec's outcome -/

/-- The state after `cap_swap`'s two `set_cap`s: its CDT and original-cap updates (x86 `capSwap_eq`'s state). -/
def swapFinA (σ : State Unit) (s1 s2 : CslotPtr) : State Unit :=
  { σ with
    cdt := Function.update (Function.update
        (fun n => if σ.cdt n = some s1 then some s2 else if σ.cdt n = some s2 then some s1 else σ.cdt n) s1
        (if σ.cdt s2 = some s1 then some s2 else if σ.cdt s2 = some s2 then some s1 else σ.cdt s2)) s2
        (if σ.cdt s1 = some s1 then some s2 else if σ.cdt s1 = some s2 then some s1 else σ.cdt s1)
    isOriginalCap := Function.update (Function.update σ.isOriginalCap s1 (σ.isOriginalCap s2)) s2
      (σ.isOriginalCap s1) }

/-- **An outcome of `cap_swap`** (x86 `capSwap_eq`, as a membership). -/
theorem capSwap_memA {σ σ1 σ2 : State Unit} {a1 a2 : Cap} {s1 s2 : CslotPtr}
    (h1 : ((), σ1) ∈ (setCap (Z := Unit) a2 s1 σ).1) (h2 : ((), σ2) ∈ (setCap (Z := Unit) a1 s2 σ1).1) :
    ((), swapFinA σ2 s1 s2) ∈ (Fl4SpecA64.capSwap (Z := Unit) a1 s1 a2 s2 σ).1 := by
  unfold Fl4SpecA64.capSwap
  refine mem_bindA.2 ⟨((), σ1), h1, ?_⟩
  refine mem_bindA.2 ⟨((), σ2), h2, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt s1, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt s2, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(σ2.cdt, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨(_, σ2), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), _), mem_bindA.2 ⟨(σ2, σ2), rfl, rfl⟩, ?_⟩
  refine mem_bindA.2 ⟨((), _), doExtendedOp_memA _ _, ?_⟩
  refine mem_bindA.2 ⟨(_, _), rfl, ?_⟩
  refine mem_bindA.2 ⟨((), _), mem_bindA.2 ⟨(_, _), rfl, rfl⟩, ?_⟩
  exact mem_bindA.2 ⟨(_, _), rfl, rfl⟩

/-- `cap_swap`'s CDT is the old one renamed by the transposition (x86 `swap_cdt_eq`). -/
theorem swap_cdt_eqA (σ : State Unit) (s1 s2 : CslotPtr) (hne : s1 ≠ s2) :
    (swapFinA σ s1 s2).cdt = fun r => (σ.cdt (Equiv.swap s1 s2 r)).map (Equiv.swap s1 s2) := by
  have hc : ∀ n, (if σ.cdt n = some s1 then some s2 else if σ.cdt n = some s2 then some s1 else σ.cdt n) =
      (σ.cdt n).map (Equiv.swap s1 s2) := by
    intro n
    cases h : σ.cdt n with
    | none => simp
    | some q =>
      by_cases h1 : q = s1
      · subst h1; simp
      · by_cases h2 : q = s2
        · subst h2; simp [Ne.symm hne]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  funext r
  simp only [swapFinA, hc]
  by_cases h1 : r = s1
  · subst h1; simp [hne]
  · by_cases h2 : r = s2
    · subst h2; simp
    · simp [Function.update_of_ne h1, Function.update_of_ne h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `cap_swap`'s original-cap map is the old one renamed by the transposition (x86 `swap_io_eq`). -/
theorem swap_io_eqA (σ : State Unit) (s1 s2 : CslotPtr) (hne : s1 ≠ s2) :
    (swapFinA σ s1 s2).isOriginalCap = fun r => σ.isOriginalCap (Equiv.swap s1 s2 r) := by
  funext r
  simp only [swapFinA]
  by_cases h1 : r = s1
  · subst h1; simp [hne]
  · by_cases h2 : r = s2
    · subst h2; simp
    · simp [Function.update_of_ne h1, Function.update_of_ne h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem SpecSlotA.swFin (σ : State Unit) (s1 s2 : CslotPtr) : SpecSlotA σ (swapFinA σ s1 s2) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Or.inl rfl⟩

/-! ## The CDT after `cap_swap` -/

/-- The ghost after swapping `x1` and `x2` (A64 P1's `cdt.swap.tree`; x86 `renG` with the transposition). -/
def swGA (G : MdbGhostA) (x1 x2 : U64) : MdbGhostA :=
  ⟨renG x1 x2 G.chains, Fl4Proofs.P3.Mdb.conjPar (Equiv.swap x1 x2) G.par⟩

/-- Swapping a slot with itself keeps the ghost. -/
theorem swGA_self (G : MdbGhostA) (x : U64) : swGA G x x = G := by
  have h0 : swp x x = id := by funext y; unfold swp; by_cases e : y = x <;> simp [e]
  have h1 : renG x x G.chains = G.chains := by unfold renG; rw [h0]; simp
  have h2 : Fl4Proofs.P3.Mdb.conjPar (Equiv.swap x x) G.par = G.par := by
    funext y; simp [Fl4Proofs.P3.Mdb.conjPar]
  unfold swGA; rw [h1, h2]

section cdt
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The spec's CDT after `cap_swap`** against the ghost renamed by the transposition (x86 `CdtRel.swap`). -/
theorem CdtRelA.swapA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s s' : S} {σ σ' : State Unit}
    {G : MdbGhostA} (hC : CdtRelA st th s σ G) {chains' : List (List U64)} {sl1 sl2 : CslotPtr}
    (h1 : AbsSlotA th sl1) (h2 : AbsSlotA th sl2)
    (htr : TreeA st {a | IsSlotA th a} chains'
      (Fl4Proofs.P3.Mdb.conjPar (Equiv.swap (cslotAddrA sl1) (cslotAddrA sl2)) G.par) s')
    (hcdt : σ'.cdt = fun r => (σ.cdt (Equiv.swap sl1 sl2 r)).map (Equiv.swap sl1 sl2))
    (hio : σ'.isOriginalCap = fun r => σ.isOriginalCap (Equiv.swap sl1 sl2 r))
    (hrev : ∀ sl, AbsSlotA th sl →
      revA (L.mem s') (cslotAddrA sl) = revA (L.mem s) (cslotAddrA (Equiv.swap sl1 sl2 sl))) :
    CdtRelA st th s' σ'
      ⟨chains', Fl4Proofs.P3.Mdb.conjPar (Equiv.swap (cslotAddrA sl1) (cslotAddrA sl2)) G.par⟩ := by
  have hA : ∀ q, AbsSlotA th q → AbsSlotA th (Equiv.swap sl1 sl2 q) := by
    intro q hq
    by_cases e1 : q = sl1
    · rw [e1, Equiv.swap_apply_left]; exact h2
    · by_cases e2 : q = sl2
      · rw [e2, Equiv.swap_apply_right]; exact h1
      · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]; exact hq
  have haddr : ∀ q, AbsSlotA th q →
      cslotAddrA (Equiv.swap sl1 sl2 q) = Equiv.swap (cslotAddrA sl1) (cslotAddrA sl2) (cslotAddrA q) := by
    intro q hq
    by_cases e1 : q = sl1
    · rw [e1, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases e2 : q = sl2
      · rw [e2, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne
          (fun h => e1 (cslotAddrA_inj hP hq h1 h)) (fun h => e2 (cslotAddrA_inj hP hq h2 h))]
  have hcp : ∀ x, Fl4Proofs.P3.Mdb.conjPar (Equiv.swap (cslotAddrA sl1) (cslotAddrA sl2)) G.par x =
      (G.par (Equiv.swap (cslotAddrA sl1) (cslotAddrA sl2) x)).map (Equiv.swap (cslotAddrA sl1) (cslotAddrA sl2)) := by
    intro x; simp [Fl4Proofs.P3.Mdb.conjPar, Equiv.symm_swap]
  refine CdtRelA.mkA htr ?_ ?_ ?_ ?_ ?_
  · intro sl hsl
    show Option.map cslotAddrA (σ'.cdt sl) = Fl4Proofs.P3.Mdb.conjPar _ G.par (cslotAddrA sl)
    rw [hcdt, hcp, ← haddr sl hsl, ← hC.cdt _ (hA sl hsl)]
    beta_reduce
    cases hq : σ.cdt (Equiv.swap sl1 sl2 sl) with
    | none => simp
    | some q =>
      have hq' := (hC.cdt_slot _ _ hq).2
      simp [haddr q hq']
  · intro sl q hq
    rw [hcdt] at hq
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    obtain ⟨ha, hb⟩ := hC.cdt_slot _ _ hq0
    refine ⟨?_, hA _ hb⟩
    have := hA _ ha; simpa using this
  · intro sl hsl
    rw [hio, hrev _ hsl]
    exact hC.orig _ (hA sl hsl)
  · intro a b hab
    change Fl4Proofs.P3.Mdb.conjPar _ G.par a = some b at hab
    rw [hcp] at hab
    simp only [Option.map_eq_some_iff] at hab
    obtain ⟨b0, hb0, -⟩ := hab
    obtain ⟨sl0, hsl0, he0⟩ := hC.par_slot _ _ hb0
    refine ⟨Equiv.swap sl1 sl2 sl0, hA _ hsl0, ?_⟩
    rw [haddr _ hsl0, he0, Equiv.swap_apply_self]
  · -- (gen 7) every parent is original: the flags and the `cdt` renamed alike
    intro sl q hq
    rw [hcdt] at hq
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    rw [hio]
    simp only [Equiv.swap_apply_self]
    exact hC.po _ _ hq0

end cdt

/-! ## The joint leaves -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 2000000 in
/-- **FL4's `cdt::swap` refines l4v `cap_swap`** between two CNode slots (module docstring; x86 `swap_refines`). -/
theorem cap_swap_refinesA {T Ω Sg OS : Set U64} {th : TypedHeapA} {kb : U64} (s : S) (σ : State Unit)
    (G : MdbGhostA) (hR : StateRelA th (L.mem s) σ) (hC : CdtRelA st th s σ G) (hP : PlaceA th kb)
    (hO : OSOK T Ω Sg OS) (hT : TreeA st OS G.chains G.par s) (hsub : ∀ y, IsSlotA th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA th y → capA st s y = .Null)
    {p1 : U64} {r1 : Nat} (hp1 : th p1 = some (.cnode r1)) {i1 : List Bool} (hl1 : i1.length = r1)
    {p2 : U64} {r2 : Nat} (hp2 : th p2 = some (.cnode r2)) {i2 : List Bool} (hl2 : i2.length = r2)
    (hne : (p1.bv, i1) ≠ (p2.bv, i2))
    (hn1 : capAtA (L.mem s) (cslotAddrA (p1.bv, i1)) ≠ .Null)
    (hn2 : capAtA (L.mem s) (cslotAddrA (p2.bv, i2)) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA (p1.bv, i1)) = ok (cslotAddrA (p1.bv, i1)))
    (hs2 : obj.sext48 (cslotAddrA (p2.bv, i2)) = ok (cslotAddrA (p2.bv, i2)))
    {c1 c2 : capability.Cap} {a1 a2 : Cap} (hca1 : CapRelA c1 a1) (hca2 : CapRelA c2 a2)
    (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2) (hc1 : c1 ≠ .Null) (hc2 : c2 ≠ .Null)
    (ha1 : UA c1 (capA st s (cslotAddrA (p1.bv, i1)))) (ha2 : UA c2 (capA st s (cslotAddrA (p2.bv, i2)))) :
    cdt.swap st s c1 (cslotAddrA (p1.bv, i1)) c2 (cslotAddrA (p2.bv, i2)) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwap (Z := Unit) a1 (p1.bv, i1) a2 (p2.bv, i2) σ).1 ∧
        StateRelA th (L.mem s') σ' ∧
        CdtRelA st th s' σ' (swGA G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))) ∧
        TreeA st OS (swGA G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))).chains
          (swGA G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))).par s' ∧ SpecSlotA σ σ' ∧
        ∀ y, IsSlotA th y → capAtA (L.mem s') y = capAtA (L.mem s) y ∨ capAtA (L.mem s') y = c1 ∨
          capAtA (L.mem s') y = c2 ⦄ := by
  have hA1 : AbsSlotA th (p1.bv, i1) := ⟨p1, rfl, Or.inl (by rw [hl1]; exact hp1)⟩
  have hA2 : AbsSlotA th (p2.bv, i2) := ⟨p2, rfl, Or.inl (by rw [hl2]; exact hp2)⟩
  have hS1 := hA1.isSlot hP
  have hS2 := hA2.isSlot hP
  have hAne : cslotAddrA (p1.bv, i1) ≠ cslotAddrA (p2.bv, i2) := fun h => hne (cslotAddrA_inj hP hA1 hA2 h)
  have hG1 : cslotAddrA (p1.bv, i1) ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS1, hn1⟩
  have hG2 : cslotAddrA (p2.bv, i2) ∈ G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS2, hn2⟩
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  obtain ⟨cs1, hk1, hwf1, -⟩ := hR.cnode p1 r1 hp1
  obtain ⟨cs2, hk2, hwf2, -⟩ := hR.cnode p2 r2 hp2
  refine WP.spec_mono (WP.spec_and (WP.spec_and (cdt.swap.tree hO hT hG1 hG2 hAne hs1 hs2 hw1 hw2 hc1 hc2 ha1 ha2)
    (cdt.swap.lrW hO (LR.self s) (inOS _ hG1) (inOS _ hG2) hAne hs1 hs2 hw1 hw2
      (fun h => inOS _ (F.pvm _ hG1 h)) (fun h => inOS _ (F.nxm _ hG1 h))
      (fun h => inOS _ (F.pvm _ hG2 h)) (fun h => inOS _ (F.nxm _ hG2 h))))
    (swap_bitA hO (LR.self s) (inOS _ hG1) (inOS _ hG2) hAne hs1 hs2 hw1 hw2
      (fun h => inOS _ (F.pvm _ hG1 h)) (fun h => inOS _ (F.nxm _ hG1 h))
      (fun h => inOS _ (F.pvm _ hG2 h)) (fun h => inOS _ (F.nxm _ hG2 h)))) ?_
  rintro s' ⟨⟨hT', -, e1, e2, ek⟩, hb, hb1, hb2⟩
  have hk' : ∀ y, IsSlotA th y → y ≠ cslotAddrA (p1.bv, i1) → y ≠ cslotAddrA (p2.bv, i2) →
      capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy f1 f2 => ek y (hsub y hy) f1 f2
  -- the spec: `set_cap` at slot 1, then at slot 2
  have h1 : ((), setCnA σ p1.bv r1 cs1 i1 a2) ∈ (setCap (Z := Unit) a2 (p1.bv, i1) σ).1 :=
    setCap_cnode_memA a2 hk1 hwf1 hl1
  obtain ⟨cs2', hk2', hwf2'⟩ : ∃ c, (setCnA σ p1.bv r1 cs1 i1 a2).kheap p2.bv = some (.cnode r2 c) ∧
      wellFormedCnodeN r2 c := by
    by_cases e : p2 = p1
    · subst e
      rw [hp2] at hp1
      obtain rfl : r2 = r1 := by injection hp1 with h; injection h
      rw [hk2] at hk1
      obtain rfl : cs2 = cs1 := by injection hk1 with h; injection h
      exact ⟨_, by simp [setCnA], wf_updA a2 hwf2 hl1⟩
    · exact ⟨cs2, by simp only [setCnA]; rw [Function.update_of_ne (bv_ne e)]; exact hk2, hwf2⟩
  have h2 : ((), setCnA (setCnA σ p1.bv r1 cs1 i1 a2) p2.bv r2 cs2' i2 a1) ∈
      (setCap (Z := Unit) a1 (p2.bv, i2) (setCnA σ p1.bv r1 cs1 i1 a2)).1 :=
    setCap_cnode_memA a1 hk2' hwf2' hl2
  -- the CSpace relation, through the mixed memory
  have hR1 : StateRelA th (mixA (L.mem s) (L.mem s') (cslotAddrA (p2.bv, i2))) (setCnA σ p1.bv r1 cs1 i1 a2) := by
    refine StateRelA.setCn hR hP hp1 hk1 hl1 ?_ (fun y hy hy1 => ?_) rfl
    · rw [capAt_mixA_other _ _ (slot_ne8 hP hS2 hS1 hAne)]
      show CapRelA (capA st s' _) a2
      rw [e1]; exact hca2
    · by_cases e : y = cslotAddrA (p2.bv, i2)
      · rw [e]; exact capAt_mixA_self _ _ _
      · rw [capAt_mixA_other _ _ (slot_ne8 hP hS2 hy e)]; exact hk' y hy hy1 e
  have hR2 : StateRelA th (L.mem s') (setCnA (setCnA σ p1.bv r1 cs1 i1 a2) p2.bv r2 cs2' i2 a1) := by
    refine StateRelA.setCn hR1 hP hp2 hk2' hl2 ?_ (fun y hy hy2 => ?_) rfl
    · show CapRelA (capA st s' _) a1
      rw [e2]; exact hca1
    · exact (capAt_mixA_other _ _ (slot_ne8 hP hS2 hy hy2)).symm
  refine ⟨_, capSwap_memA h1 h2, hR2.of_kheap rfl, CdtRelA.swapA hP hC hA1 hA2 ?_ (swap_cdt_eqA _ _ _ hne)
    (swap_io_eqA _ _ _ hne) ?_, hT',
    ((SpecSlotA.ofSetCnA i1 a2 hk1).trans (SpecSlotA.ofSetCnA i2 a1 hk2')).trans (SpecSlotA.swFin _ _ _),
    fun y hy => ?_⟩
  · refine hT'.sub (fun y hy => hsub y hy) fun y hy hn' => ?_
    have f1 : y ≠ cslotAddrA (p1.bv, i1) := fun e => hn' (e ▸ hS1)
    have f2 : y ≠ cslotAddrA (p2.bv, i2) := fun e => hn' (e ▸ hS2)
    rw [ek y hy f1 f2]; exact hnul y hy hn'
  · intro sl hsl
    by_cases f1 : sl = (p1.bv, i1)
    · rw [f1, Equiv.swap_apply_left]; exact revA_of_bit hb1
    · by_cases f2 : sl = (p2.bv, i2)
      · rw [f2, Equiv.swap_apply_right]; exact revA_of_bit hb2
      · rw [Equiv.swap_apply_of_ne_of_ne f1 f2]
        exact revA_of_keep (hb _ (hsub _ (hsl.isSlot hP)) (fun h => f1 (cslotAddrA_inj hP hsl hA1 h))
          (fun h => f2 (cslotAddrA_inj hP hsl hA2 h)))
  · by_cases f1 : y = cslotAddrA (p1.bv, i1)
    · exact Or.inr (Or.inr (by rw [f1]; exact e1))
    · by_cases f2 : y = cslotAddrA (p2.bv, i2)
      · exact Or.inr (Or.inl (by rw [f2]; exact e2))
      · exact Or.inl (hk' y hy f1 f2)

variable {A : Type}

/-- **FL4's `cdt::swap` refines l4v `cap_swap` with the whole relation** (module docstring; ruling 11:49Z step 1).
`hno1` / `hno2`: the new caps name counted objects. The spec invariant: `SInvXA` across the spec step when each new
cap may go into the slot it is written to (`CapOkA`). -/
theorem cap_swap_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {p1 : U64} {r1 : Nat} (hp1 : Z.th p1 = some (.cnode r1)) {i1 : List Bool} (hl1 : i1.length = r1)
    {p2 : U64} {r2 : Nat} (hp2 : Z.th p2 = some (.cnode r2)) {i2 : List Bool} (hl2 : i2.length = r2)
    (hne : (p1.bv, i1) ≠ (p2.bv, i2))
    (hn1 : capAtA (L.mem s) (cslotAddrA (p1.bv, i1)) ≠ .Null)
    (hn2 : capAtA (L.mem s) (cslotAddrA (p2.bv, i2)) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA (p1.bv, i1)) = ok (cslotAddrA (p1.bv, i1)))
    (hs2 : obj.sext48 (cslotAddrA (p2.bv, i2)) = ok (cslotAddrA (p2.bv, i2)))
    {c1 c2 : capability.Cap} {a1 a2 : Cap} (hca1 : CapRelA c1 a1) (hca2 : CapRelA c2 a2)
    (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2) (hc1 : c1 ≠ .Null) (hc2 : c2 ≠ .Null)
    (ha1 : UA c1 (capA st s (cslotAddrA (p1.bv, i1)))) (ha2 : UA c2 (capA st s (cslotAddrA (p2.bv, i2))))
    (hno1 : CapObjOkA Z c1) (hno2 : CapObjOkA Z c2) :
    cdt.swap st s c1 (cslotAddrA (p1.bv, i1)) c2 (cslotAddrA (p2.bv, i2)) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwap (Z := Unit) a1 (p1.bv, i1) a2 (p2.bv, i2) σ).1 ∧
        JAtZAX (L := L) AR { Z with G := swGA Z.G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2)) } s' a σ' m ∧
        TreeA st OS (swGA Z.G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))).chains
          (swGA Z.G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))).par s' ∧
        (CapOkA σ.interruptIrqNode (p1.bv, i1) a2 → CapOkA σ.interruptIrqNode (p2.bv, i2) a1 →
          ∀ n, SInvXA σ m n → SInvXA σ' m n) ⦄ := by
  have hO := E.sys.ent.os
  have hP := E.j.1.place
  have hS1 : IsSlotA Z.th (cslotAddrA (p1.bv, i1)) := AbsSlotA.isSlot hP ⟨p1, rfl, Or.inl (by rw [hl1]; exact hp1)⟩
  have hS2 : IsSlotA Z.th (cslotAddrA (p2.bv, i2)) := AbsSlotA.isSlot hP ⟨p2, rfl, Or.inl (by rw [hl2]; exact hp2)⟩
  have hG1 : cslotAddrA (p1.bv, i1) ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS1, hn1⟩
  have hG2 : cslotAddrA (p2.bv, i2) ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hS2, hn2⟩
  have hAne : cslotAddrA (p1.bv, i1) ≠ cslotAddrA (p2.bv, i2) :=
    fun h => hne (cslotAddrA_inj hP ⟨p1, rfl, Or.inl (by rw [hl1]; exact hp1)⟩
      ⟨p2, rfl, Or.inl (by rw [hl2]; exact hp2)⟩ h)
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  refine WP.spec_mono (WP.spec_and (cap_swap_refinesA s σ Z.G E.j.1.st E.j.1.cdt hP hO hT hsub hnul
    hp1 hl1 hp2 hl2 hne hn1 hn2 hs1 hs2 hca1 hca2 hw1 hw2 hc1 hc2 ha1 ha2)
    (cdt.swap.lrWF (osokA hO) (LR.self s) (inOS _ hG1) (inOS _ hG2) hAne hs1 hs2 hw1 hw2
      (fun h => inOS _ (F.pvm _ hG1 h)) (fun h => inOS _ (F.nxm _ hG1 h))
      (fun h => inOS _ (F.pvm _ hG2 h)) (fun h => inOS _ (F.nxm _ hG2 h)))) ?_
  rintro s' ⟨⟨σ', hm, hst, hcdt, hT', hSS, hcs⟩, hw', -⟩
  refine ⟨σ', hm, E.j.of_slotWrites hw' (fun b hb' hb => footN_offA E b hb hb')
    (FootNA.aligned E.j.1 (bxi_nodes E.sys.ent.bxi) E.scAl E.ap.vcAl) _ hSS hst hcdt fun y hy => ?_, hT',
    fun o1 o2 n hI => SInvXA.capSwap hI o1 o2 hm⟩
  rcases hcs y hy with e | e | e <;> rw [e]
  · exact E.j.capObj hy
  · exact hno1
  · exact hno2

/-- **FL4's `cdt::cap_swap_for_delete` refines l4v `cap_swap_for_delete` with the whole relation** (module
docstring; ruling 11:49Z step 1): two non-null canonical CNode slots (equal slots: both sides keep the state), the
ghost `swGA` (`swGA_self` when equal), `SInvXA` for slots off the IRQ node. -/
theorem cap_swap_for_delete_jA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {p1 : U64} {r1 : Nat} (hp1 : Z.th p1 = some (.cnode r1)) {i1 : List Bool} (hl1 : i1.length = r1)
    {p2 : U64} {r2 : Nat} (hp2 : Z.th p2 = some (.cnode r2)) {i2 : List Bool} (hl2 : i2.length = r2)
    (hn1 : capAtA (L.mem s) (cslotAddrA (p1.bv, i1)) ≠ .Null)
    (hn2 : capAtA (L.mem s) (cslotAddrA (p2.bv, i2)) ≠ .Null)
    (hs1 : obj.sext48 (cslotAddrA (p1.bv, i1)) = ok (cslotAddrA (p1.bv, i1)))
    (hs2 : obj.sext48 (cslotAddrA (p2.bv, i2)) = ok (cslotAddrA (p2.bv, i2))) :
    cdt.cap_swap_for_delete st s (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2)) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) (p1.bv, i1) (p2.bv, i2) σ).1 ∧
        JAtZAX (L := L) AR { Z with G := swGA Z.G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2)) } s' a σ' m ∧
        TreeA st OS (swGA Z.G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))).chains
          (swGA Z.G (cslotAddrA (p1.bv, i1)) (cslotAddrA (p2.bv, i2))).par s' ∧
        (OffNodeA σ.interruptIrqNode p1.bv → OffNodeA σ.interruptIrqNode p2.bv →
          ∀ n, SInvXA σ m n → SInvXA σ' m n) ⦄ := by
  have hP := E.j.1.place
  have hA1 : AbsSlotA Z.th (p1.bv, i1) := ⟨p1, rfl, Or.inl (by rw [hl1]; exact hp1)⟩
  have hA2 : AbsSlotA Z.th (p2.bv, i2) := ⟨p2, rfl, Or.inl (by rw [hl2]; exact hp2)⟩
  unfold cdt.cap_swap_for_delete
  simp only [obj.Slot.Insts.CoreCmpPartialEqSlot.eq, bind_ok]
  split
  · -- equal slots: nothing happens on either side
    rename_i heq
    have he : cslotAddrA (p1.bv, i1) = cslotAddrA (p2.bv, i2) := by simpa using heq
    have hsl : (p1.bv, i1) = (p2.bv, i2) := cslotAddrA_inj hP hA1 hA2 he
    refine (WP.spec_ok _).2 ⟨σ, ?_, ?_, ?_, fun _ _ n hI => hI⟩
    · unfold Fl4SpecA64.capSwapForDelete NonDet.when
      rw [if_neg (by simpa using hsl)]; exact rfl
    · rw [← he, swGA_self]; exact E.j
    · rw [← he, swGA_self]; exact hT
  · rename_i hne'
    have hAne : cslotAddrA (p1.bv, i1) ≠ cslotAddrA (p2.bv, i2) := by simpa using hne'
    have hne : (p1.bv, i1) ≠ (p2.bv, i2) := fun h => hAne (by rw [h])
    rw [capA_eq, bind_ok, capA_eq, bind_ok]
    obtain ⟨cs1, hk1, hwf1, hr1⟩ := E.j.1.st.cnode p1 r1 hp1
    obtain ⟨cs2, hk2, hwf2, hr2⟩ := E.j.1.st.cnode p2 r2 hp2
    obtain ⟨b1, hb1, hcb1⟩ := hr1 i1 hl1
    obtain ⟨b2, hb2, hcb2⟩ := hr2 i2 hl2
    have hg1 : (b1, σ) ∈ (getCap (Z := Unit) (p1.bv, i1) σ).1 := getCap_cnode_memA hk1 hwf1 hb1
    refine WP.spec_mono (cap_swap_jA E hT hsub hnul hp1 hl1 hp2 hl2 hne hn1 hn2 hs1 hs2 hcb1 hcb2
      (CapRt.decodeF_encWf _ _) (CapRt.decodeF_encWf _ _) hn1 hn2 (UA.refl _) (UA.refl _)
      (E.j.capObj (AbsSlotA.isSlot hP hA1)) (E.j.capObj (AbsSlotA.isSlot hP hA2))) ?_
    rintro s' ⟨σ', hm, hJ, hT', -⟩
    have hmem : ((), σ') ∈ (Fl4SpecA64.capSwapForDelete (Z := Unit) (p1.bv, i1) (p2.bv, i2) σ).1 := by
      unfold Fl4SpecA64.capSwapForDelete NonDet.when
      rw [if_pos hne]
      exact mem_bindA.2 ⟨(b1, σ), hg1, mem_bindA.2 ⟨(b2, σ), getCap_cnode_memA hk2 hwf2 hb2, hm⟩⟩
    exact ⟨σ', hmem, hJ, hT', fun o1 o2 n hI0 =>
      SInvXA.capSwapForDelete (s1 := (p1.bv, i1)) (s2 := (p2.bv, i2)) hI0 o1 o2 hmem⟩

end

end

end Fl4ProofsA64.P3
