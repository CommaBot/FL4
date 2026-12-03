/-
P3 (aarch64, A64-P3 Untyped, `UtResetA` / `UtMakePoolA`): **A64 P1's decode-site placement over the dropped heap**
(`SysPlace`, the premises `P'` / `hpl`).

A childless untyped's block holds no live cap and no cap names an object in it, so every retained slot keeps its P1
typing (`SlotOK`) over the dropped heap and slot set: its cap's objects are kept (`RngKeyA` caps are off the block),
the slots of a `CNode` / `Zombie` cap lie in the cap's own range, which a childless untyped does not meet
(`reset_offCov`), and its MDB links are null or name members of the tree, which are non-null and so retained. No merged
P1 statement changes. The extra caps of the new placement are all null.

Named premise:
* [J] `UtZombieA`: a `Zombie`'s count fits its object (l4v `valid_cap`: `zombie_cte_num`). **The record cannot supply
  it**: neither `CapWfA` nor `SlotTy` bounds the count, so the counted slots need not lie in the zombie's object.
-/
import Fl4ProofsA64.P3.UtDropCA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## Caps naming an endpoint, notification or reply -/

section
variable (p b : U64)

theorem _root_.Fl4ProofsA64.P1.RngKeyA.endpoint_ut (x y z w) : RngKeyA (.Endpoint p b x y z w) := by
  have h := physA_eq (.Endpoint p b x y z w)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem _root_.Fl4ProofsA64.P1.RngKeyA.ntfn_ut (x y) : RngKeyA (.Notification p b x y) := by
  have h := physA_eq (.Notification p b x y)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem _root_.Fl4ProofsA64.P1.RngKeyA.reply_ut (g) : RngKeyA (.Reply p g) := by
  have h := physA_eq (.Reply p g)
  simp only [objects.cap_is_physical] at h
  exact ⟨(okinj h).symm, rfl, rfl⟩

theorem ptrA_endpoint_ut (x y z w) : ptrA (.Endpoint p b x y z w) = p := by
  have h := ptrA_eq (.Endpoint p b x y z w); simp only [capability.Cap.ptr] at h; exact (okinj h).symm

theorem ptrA_ntfn_ut (x y) : ptrA (.Notification p b x y) = p := by
  have h := ptrA_eq (.Notification p b x y); simp only [capability.Cap.ptr] at h; exact (okinj h).symm

theorem ptrA_reply_ut (g) : ptrA (.Reply p g) = p := by
  have h := ptrA_eq (.Reply p g); simp only [capability.Cap.ptr] at h; exact (okinj h).symm

end

/-- **A `Zombie`'s count fits its object** ([J], module docstring). -/
def UtZombieA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p t n, capA st s y = .Zombie p t n →
    (t = capability.ZOMBIE_TCB → n.val ≤ 7) ∧ (t ≠ capability.ZOMBIE_TCB → t.val < 64 ∧ n.val ≤ 2 ^ t.val)

/-- A `Zombie` cap covers its first slot and its counted slots. -/
theorem utZombie_covA {p t n i : U64}
    (hb : (t = capability.ZOMBIE_TCB → n.val ≤ 7) ∧ (t ≠ capability.ZOMBIE_TCB → t.val < 64 ∧ n.val ≤ 2 ^ t.val))
    (hreg : baseA (.Zombie p t n) ≤ topA (.Zombie p t n)) (hfit : (slotIdx p i).val + 32 ≤ 2 ^ 64)
    (hi : i.val < n.val ∨ i.val = 0) : W7.R.ST.CovBy (.Zombie p t n) (slotIdx p i) := by
  by_cases ht : t = capability.ZOMBIE_TCB
  · have h7 : i.val < 7 := by
      rcases hi with h | h
      · exact Nat.lt_of_lt_of_le h (hb.1 ht)
      · omega
    subst ht
    refine ⟨W7.R.ST.physA_zombie _ _ _, rfl, ?_⟩
    unfold baseA topA at hreg ⊢
    rw [ptrA_zombie, W7.R.ST.sizeA_zombie65] at hreg ⊢
    have hbits : (fl4_abi.consts.bits.TCB : U64).val = 12 := by simp [fl4_abi.consts.bits.TCB]
    have hm : (mskA fl4_abi.consts.bits.TCB).val = 4095 := by
      rw [mskA_val (by omega), hbits]
      rfl
    have htop : (wa p (mskA fl4_abi.consts.bits.TCB)).val = (p.val + 4095) % 2 ^ 64 := by
      rw [wa_valP, hm]
    have hsl : (slotIdx p i).val = (p.val + (i.val * 32) % 2 ^ 64) % 2 ^ 64 := by
      unfold slotIdx
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    have hpv : p.val < 2 ^ 64 := by have := p.hBounds; simpa [U64.size_def, U64.numBits] using this
    rw [htop] at hreg ⊢
    rw [hsl]
    omega
  · obtain ⟨h64, hn⟩ := hb.2 ht
    have hreg' : baseA (.CNode p t 0#u64 0#u64) ≤ topA (.CNode p t 0#u64 0#u64) := by
      unfold baseA topA at hreg ⊢
      rw [ptrA_zombie, W7.R.ST.sizeA_zombieT p t n ht] at hreg
      rw [ptrA_cnode, sizeA_cnode]
      exact hreg
    have hi' : i.val < 2 ^ (t.val % 64) := by
      rw [Nat.mod_eq_of_lt h64]
      rcases hi with h | h
      · omega
      · rw [h]; exact Nat.two_pow_pos _
    exact W7.R.ST.CovBy.same (c := .CNode p t 0#u64 0#u64) (d := .Zombie p t n)
      (by simp only [W7.R.ST.physA_zombie, W7.R.ST.physA_cnode]) rfl (by simp only [ptrA_zombie, ptrA_cnode])
      (by simp only [W7.R.ST.sizeA_zombieT p t n ht, sizeA_cnode]) (W7.R.ST.cn_cov hreg' h64 hi' hfit)

theorem utSlot0A (p : U64) : slotIdx p 0#u64 = p := by
  apply UScalar.eq_of_val_eq
  unfold slotIdx
  have hpv : p.val < 2 ^ 64 := by have := p.hBounds; simpa [U64.size_def, U64.numBits] using this
  simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]

/-! ## Words off the block -/

section
variable {H : Heap} {Sg Sg' : Set U64} {lo hi : Nat}

/-- A cap-slot word of a TCB or of `Ω` that is off the block stays one over the dropped heap. -/
theorem utWord_keptA (hR : RegionIn H lo hi) {b : U64} (hoff : b.val < lo ∨ hi ≤ b.val)
    {q : U64} {k : HKind} (hq : H q = some k) (h1 : q.val ≤ b.val) (h2 : b.val < q.val + 2 ^ k.bits) :
    ¬ RegionD H lo hi q := by
  intro hD
  have hD' : MeetsR lo hi q.val (q.val + 2 ^ k.bits) := by simpa [RegionD, hq, Option.elim] using hD
  obtain ⟨g1, g2⟩ := hR q k hq hD'
  omega

theorem utSlotW_keptA (hH : HeapOK H) (hR : RegionIn H lo hi) (hSg : Sg' ⊆ Sg) {x : U64}
    (hf : x.val + 32 ≤ 2 ^ 64) (hoff : x.val + 32 ≤ lo ∨ hi ≤ x.val)
    (h : W7.SlotW H.tcbs H.omega Sg x) :
    W7.SlotW (H.drop (RegionD H lo hi)).tcbs (H.drop (RegionD H lo hi)).omega Sg' x := by
  refine ⟨h.1, fun o ho h8 => ?_⟩
  have hv : (wa x o).val = x.val + o.val := wv hf ho
  have off : (wa x o).val < lo ∨ hi ≤ (wa x o).val := by omega
  rcases h.2 o ho h8 with ⟨t, ht, K, hK, e⟩ | ⟨⟨ha, p, k, hp, hk, hin⟩, hn⟩
  · have ht' : H t = some .tcb := ht
    have hf' := hH.fits t .tcb ht'
    simp only [HKind.bits] at hf'
    have hv' : (wa t K).val = t.val + K.val := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    refine Or.inl ⟨t, Heap.mem_tcbs_drop.2 ⟨ht, utWord_keptA hR off ht' (by rw [e, hv']; omega)
      (by rw [e, hv']; simp only [HKind.bits]; omega)⟩, K, hK, e⟩
  · exact Or.inr ⟨⟨ha, p, k, Heap.drop_eq_some.2 ⟨utWord_keptA hR off hp hin.1 hin.2, hp⟩, hk, hin⟩,
      fun g => hn (hSg g)⟩

theorem utCapSlotW_keptA (hH : HeapOK H) (hR : RegionIn H lo hi) (hSg : Sg' ⊆ Sg) {x : U64}
    (hf : x.val + 32 ≤ 2 ^ 64) (hoff : x.val + 32 ≤ lo ∨ hi ≤ x.val)
    (h : CapSlotW H.tcbs H.omega Sg x) :
    CapSlotW (H.drop (RegionD H lo hi)).tcbs (H.drop (RegionD H lo hi)).omega Sg' x := by
  refine ⟨h.1, fun o ho h8 => ?_⟩
  have hv : (wa x o).val = x.val + o.val := wv hf ho
  have off : (wa x o).val < lo ∨ hi ≤ (wa x o).val := by omega
  rcases h.2 o ho h8 with ⟨t, ht, K, hK, e⟩ | ⟨⟨ha, p, k, hp, hk, hin⟩, hn⟩
  · have ht' : H t = some .tcb := ht
    have hf' := hH.fits t .tcb ht'
    simp only [HKind.bits] at hf'
    have hv' : (wa t K).val = t.val + K.val := by
      simp [core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; omega
    refine Or.inl ⟨t, Heap.mem_tcbs_drop.2 ⟨ht, utWord_keptA hR off ht' (by rw [e, hv']; omega)
      (by rw [e, hv']; simp only [HKind.bits]; omega)⟩, K, hK, e⟩
  · exact Or.inr ⟨⟨ha, p, k, Heap.drop_eq_some.2 ⟨utWord_keptA hR off hp hin.1 hin.2, hp⟩, hk, hin⟩,
      fun g => hn (hSg g)⟩

end

/-- A cap-slot word list in the kernel window does not wrap: a typed slot fits the address space. -/
theorem utSlot_fitA {T Ω Sg : Set U64} (W : WinOK T Ω) {p : U64} (h : W7.SlotW T Ω Sg p) : p.val + 32 ≤ 2 ^ 64 := by
  by_contra hc
  have hpv : p.val < 2 ^ 64 := by have := p.hBounds; simpa [U64.size_def, U64.numBits] using this
  have ha : p.val % 8 = 0 := h.1
  have hv : (wa p 24#u64).val = p.val + 24 - 2 ^ 64 := by
    have e : (24#u64 : U64).val = 24 := rfl
    rw [wa_valP, e]
    omega
  have hb : (141287244169216 : Nat) ≤ (layout.PPTR_BASE : U64).val := by
    simp [layout.PPTR_BASE]
  rcases h.2 24#u64 (by decide) (by decide) with ⟨t, ht, K, hK, e⟩ | ⟨hm, -⟩
  · have g := W.tcb t ht
    have : (wa p 24#u64).val = t.val + K.val := by
      rw [e, wa_valP]
      have htop : (layout.PPTR_TOP : U64).val < 2 ^ 64 := by
        simp
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · have g := W.omega _ hm
    omega

/-! ## The placement -/

variable {H : Heap} {Cs Rq Nt OS : Set U64} {s : S} {ex : Aeneas.Std.Array obj.Slot 3#usize} {x p sb fi : U64}

set_option maxHeartbeats 2000000 in
/-- **`SysPlace` over the dropped heap and slot set** (module docstring). -/
theorem utSysPlace_dropA
    (R : UtDecP st H Cs H.frame Rq Nt OS s ex x p sb fi false)
    (P : SysPlace st H Cs H.frame Rq Nt OS s ex x)
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    {G : List (List U64)} {par : U64 → Option U64} (htr : TreeA st OS G par s)
    (hfit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hoff : p.val + 2 ^ sb.val ≤ (L.ksb s).val ∨ (L.ksb s).val + 223488 ≤ p.val)
    (zb : UtZombieA st OS s) :
    SysPlace st (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) Cs
      (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))).frame
      {r | r ∈ Rq ∧ ¬ (p.val ≤ r.val ∧ r.val < p.val + 2 ^ sb.val)}
      {r | r ∈ Nt ∧ ¬ (p.val ≤ r.val ∧ r.val < p.val + 2 ^ sb.val)}
      (OffR p.val (p.val + 2 ^ sb.val) OS) s (Array.repeat 3#usize 0#u64) x := by
  set lo := p.val with hlo
  set hi := p.val + 2 ^ sb.val with hhi
  have hcx : capA st s x = .Untyped p sb fi false := R.cap
  have hH : HeapOK H := R.heap
  have hRin : RegionIn H lo hi := R.ur.rin R.src R.cap
  have hrev : obj.Slot.revocable st x s = ok true := R.stz.1.2.1 x R.src (by rw [hcx]; rfl)
  have hnd : ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y x := cdt.ensure_no_children.noDesc R.os htr R.src hcx hrev he
  have hnk : ∀ c ∈ OS, RngKeyA (capA st s c) →
      ¬ (lo ≤ (ptrA (capA st s c)).val ∧ (ptrA (capA st s c)).val < hi) :=
    cdt.ensure_no_children.noKey R.os htr.utRangeOrd R.stz.1.2.1 R.src hcx he
  have goneR : ∀ y ∈ OS, lo ≤ y.val → y.val < hi → capA st s y = .Null :=
    utClos_goneNullA htr.ut R.cz R.src hcx hnd hfit hoff
  have hfr : (H.drop (RegionD H lo hi)).frame ⊆ H.frame := by
    rintro b ⟨al, q, k, h, rest⟩
    exact ⟨al, q, k, (Heap.drop_eq_some.1 h).2, rest⟩
  have hom : (H.drop (RegionD H lo hi)).omega ⊆ H.omega := by
    rintro b ⟨al, q, k, h, rest⟩
    exact ⟨al, q, k, (Heap.drop_eq_some.1 h).2, rest⟩
  -- a covered slot is retained
  have covOff : ∀ z ∈ OS, ∀ y ∈ OS, W7.R.ST.CovBy (capA st s z) y → y ∈ OffR lo hi OS := fun z hz y hy hc =>
    ⟨hy, reset_offCov htr.ut R.src hcx hnd hz hc⟩
  -- non-null slots are retained
  have nonnull : ∀ y ∈ OS, capA st s y ≠ .Null → y ∈ OffR lo hi OS := by
    intro y hy hne
    by_cases hirq : IslN (L.ksb s) y
    · obtain ⟨j, hj, rfl⟩ := hirq
      refine ⟨hy, ?_⟩
      rw [irqSlotA_val hfit hj]
      omega
    obtain ⟨z, hz, hc⟩ := R.cz y hy hirq hne
    exact covOff z hz y hy hc.1
  -- a kept slot is typed over the dropped heap
  have slotT : ∀ y ∈ OffR lo hi OS, W7.SlotW (H.drop (RegionD H lo hi)).tcbs (H.drop (RegionD H lo hi)).omega
      (H.drop (RegionD H lo hi)).frame y := fun y hy =>
    utSlotW_keptA hH hRin hfr (R.os.fit y hy.1) hy.2 (R.os.slot y hy.1)
  -- a heap object whose base is off the block is kept
  have keptObj : ∀ q k, H q = some k → ¬ (lo ≤ q.val ∧ q.val < hi) → (H.drop (RegionD H lo hi)) q = some k := by
    intro q k hq hb
    refine Heap.drop_eq_some.2 ⟨fun hD => hb ?_, hq⟩
    have hD' : MeetsR lo hi q.val (q.val + 2 ^ k.bits) := by simpa [RegionD, hq, Option.elim] using hD
    obtain ⟨g1, g2⟩ := hRin q k hq hD'
    have := Nat.two_pow_pos k.bits
    omega
  -- the MDB
  obtain ⟨G', par', hM, -, -, hN, -⟩ := R.stz.1.1
  have member : ∀ n ∈ G'.flatten, n ∈ OffR lo hi OS := fun n hn => by
    obtain ⟨h1, h2⟩ := (hM.members n).1 hn
    exact nonnull n h1 h2
  have links : ∀ y ∈ OS, LinkOK (OffR lo hi OS) (L.mem s (wa y 16#u64)) ∧
      LinkOK (OffR lo hi OS) (NxA st s y) := by
    intro y hy
    by_cases hn : capA st s y = .Null
    · obtain ⟨h1, h2⟩ := hN y hy hn
      exact ⟨Or.inl h1, Or.inl h2⟩
    have hm : y ∈ G'.flatten := (hM.members y).2 ⟨hy, hn⟩
    obtain ⟨ch, hch, hyc⟩ := List.mem_flatten.1 hm
    have inG : ∀ a ∈ ch, a ∈ G'.flatten := fun a ha => List.mem_flatten.2 ⟨ch, hch, ha⟩
    obtain ⟨i, hi', e⟩ := List.mem_iff_getElem.1 hyc
    have ei : ch[i]? = some y := by rw [List.getElem?_eq_getElem hi', e]
    constructor
    · cases i with
      | zero => exact Or.inl (hM.head ch hch y (by rw [List.head?_eq_getElem?]; exact ei))
      | succ j =>
        have ej : ch[j]? = some ch[j] := List.getElem?_eq_getElem (by omega)
        rw [(hM.chain ch hch j _ y ej ei).2]
        exact Or.inr (member _ (inG _ (List.getElem_mem _)))
    · by_cases hl : i + 1 < ch.length
      · have ej : ch[i + 1]? = some ch[i + 1] := List.getElem?_eq_getElem hl
        rw [(hM.chain ch hch i y _ ei ej).1]
        exact Or.inr (member _ (inG _ (List.getElem_mem _)))
      · refine Or.inl (hM.last ch hch y ?_)
        rw [List.getLast?_eq_getElem?, show ch.length - 1 = i by omega]
        exact ei
  refine
    { heap := hH.drop
      os := ?os
      win := ⟨fun t ht => P.win.tcb t (Heap.mem_tcbs_drop.1 ht).1, fun b hb => P.win.omega b (hom hb)⟩
      ty := ?ty
      core0 := P.core0
      ext := ?ext
      src := ?src
      slotw := ?slotw
      wu := fun y hy => P.wu y hy.1 }
  case os =>
    exact ⟨slotT, fun y hy => R.os.fit y hy.1, fun y hy z hz => R.os.disj y hy.1 z hz.1, fun y hy => R.os.nz y hy.1⟩
  case ext =>
    intro y hy hne
    simp [Array.repeat] at hy
    exact absurd hy hne
  case src =>
    exact nonnull x R.src (by rw [hcx]; intro h; cases h)
  case slotw =>
    have h := nonnull x R.src (by rw [hcx]; intro g; cases g)
    exact utCapSlotW_keptA hH hRin hfr (R.os.fit x R.src) h.2 P.slotw
  case ty =>
    intro y hy
    obtain ⟨hcap, -, -⟩ := P.ty y hy.1
    obtain ⟨l1, l2⟩ := links y hy.1
    refine ⟨fun c hc => ?_, l1, fun n hn => ?_⟩
    swap
    · have e : obj.sext48 (L.mem s (wa y 24#u64)) = ok (NxA st s y) := sext48_eq _
      rw [e] at hn
      rw [← okinj hn]
      exact l2
    have ec : capA st s y = c := by
      have h := capA_eq (st := st) s y
      rw [DPF.slot_cap_dec] at h
      exact (okinj (h.symm.trans hc))
    obtain ⟨⟨⟨hep, hnt, hrp⟩, hirq, hio, hcn, hzm, hth⟩, hin⟩ := hcap c hc
    have off : RngKeyA c → ¬ (lo ≤ (ptrA c).val ∧ (ptrA c).val < hi) := fun k => by
      have := hnk y hy.1 (ec ▸ k)
      rwa [ec] at this
    have key : ∀ q, RngKeyA c → ptrA c = q → ¬ (lo ≤ q.val ∧ q.val < hi) := fun q k e => e ▸ off k
    have cnS : ∀ q r g b, c = .CNode q r g b → ∀ i : U64, i.val < 2 ^ (r.val % 64) → slotIdx q i ∈ OffR lo hi OS := by
      intro q r g b e i hi'
      have hm : slotIdx q i ∈ OS := hin.1 q r g b e i hi'
      have hr : r.val < 64 := W7.R.ST.decode_rad (e ▸ hc)
      have hreg := htr.ut.reg y hy.1 (by rw [ec, e]; exact W7.R.ST.physA_cnode _ _ _ _)
      rw [ec, e] at hreg
      exact covOff y hy.1 _ hm (by rw [ec, e]; exact W7.R.ST.cn_cov hreg hr hi' (R.os.fit _ hm))
    have zmS : ∀ q t m, c = .Zombie q t m → ∀ i : U64, i.val < m.val ∨ i.val = 0 → slotIdx q i ∈ OS →
        (slotIdx q i).val + 32 ≤ 2 ^ 64 → slotIdx q i ∈ OffR lo hi OS := by
      intro q t m e i hi' hm hf
      have hreg := htr.ut.reg y hy.1 (by rw [ec, e]; exact W7.R.ST.physA_zombie _ _ _)
      rw [ec, e] at hreg
      exact covOff y hy.1 _ hm (by rw [ec, e]; exact utZombie_covA (zb y hy.1 q t m (ec.trans e)) hreg hf hi')
    refine ⟨⟨⟨?_, ?_, ?_⟩, hirq, hio, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro q b z1 z2 z3 z4 e
      exact keptObj q _ (hep q b z1 z2 z3 z4 e) (key q (by rw [e]; exact RngKeyA.endpoint_ut _ _ _ _ _ _)
        (by rw [e]; exact ptrA_endpoint_ut _ _ _ _ _ _))
    · intro q b z1 z2 e
      have h := hnt q b z1 z2 e
      have o := key q (by rw [e]; exact RngKeyA.ntfn_ut _ _ _ _) (by rw [e]; exact ptrA_ntfn_ut _ _ _ _)
      exact ⟨⟨h.1, o⟩, keptObj q _ h.2 o⟩
    · intro q g e
      exact ⟨hrp q g e, key q (by rw [e]; exact RngKeyA.reply_ut _ _) (by rw [e]; exact ptrA_reply_ut _ _)⟩
    · intro q r g b e
      have h0 : (0#u64 : U64).val < 2 ^ (r.val % 64) := by
        simp
      have s0 := cnS q r g b e 0#u64 h0
      rw [utSlot0A] at s0
      exact ⟨slotT q s0, fun i hi' => slotT _ (cnS q r g b e i hi')⟩
    · intro q t m e
      obtain ⟨w0, wi⟩ := hzm q t m e
      have f0 : q.val + 32 ≤ 2 ^ 64 := utSlot_fitA P.win w0
      have slots : ∀ i : U64, i.val < m.val → slotIdx q i ∈ OffR lo hi OS := fun i hi' =>
        have hm := hin.2 q t m e i hi'
        zmS q t m e i (Or.inl hi') hm (R.os.fit _ hm)
      refine ⟨?_, fun i hi' => slotT _ (slots i hi')⟩
      have hreg := htr.ut.reg y hy.1 (by rw [ec, e]; exact W7.R.ST.physA_zombie _ _ _)
      rw [ec, e] at hreg
      have c0 := utZombie_covA (i := 0#u64) (zb y hy.1 q t m (ec.trans e)) hreg (by rw [utSlot0A]; exact f0)
        (Or.inr rfl)
      rw [utSlot0A] at c0
      have o0 := reset_offCov htr.ut R.src hcx hnd hy.1 (y := q) (by rw [ec, e]; exact c0)
      exact utSlotW_keptA hH hRin hfr f0 o0 w0
    · intro q e
      have h : q ∈ H.tcbs := hth q e
      exact keptObj q _ h (key q (by rw [e]; exact RngKeyA.thread _) (by rw [e]; exact ptrA_thread _))
    · intro q r g b e i hi'
      exact cnS q r g b e i hi'
    · intro q t m e i hi'
      have hm := hin.2 q t m e i hi'
      exact zmS q t m e i (Or.inl hi') hm (R.os.fit _ hm)

/-! ## At the record -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {a : A} {σ : State Unit} {m : McState} {Rq Nt : Set U64} {x : U64}

/-- **`SysPlace` over the record's dropped heap and slot set** (`utSysPlace_dropA` at the decode site; `heapB` and
`slotsB` are `UtDropC`'s). -/
theorem utSysPlace_recA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st nA)) s a σ m)
    {Ud Acd : Set U64}
    (Dp : DecPre st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ud Acd s (.Untyped p sb fi false) ex)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x)
    (hcap : obj.Slot.cap st x s = ok (.Untyped p sb fi false))
    (he : cdt.ensure_no_children st s x = ok (.Ok ()))
    (zb : UtZombieA st OS s) {D : Set ObjRef}
    (heapB : H.drop (RegionD H p.val (p.val + 2 ^ sb.val)) = dropHA D H)
    (slotsB : OffR p.val (p.val + 2 ^ sb.val) OS = dropSetA D OS) :
    ∃ Rq' Nt' : Set U64,
      SysPlace st (dropHA D H) Z.Cs (dropHA D H).frame Rq' Nt' (dropSetA D OS) s (Array.repeat 3#usize 0#u64) x := by
  have hcx : capA st s x = .Untyped p sb fi false := okinj ((capA_eq s x).symm.trans hcap)
  have R : UtDecP st H Z.Cs H.frame Rq Nt OS s ex x p sb fi false :=
    UtDecP.of_live Dp J.sys.sysl.sys P hcap J.sys.sysl.ln J.sys.sysl.vr J.sys.sysl.ly
  have hsub : ∀ y, IsSlotA Z.th y → y ∈ OS := J.j5.2.1
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J.j5.2.2
  have htr : TreeA st OS Z.G.chains Z.G.par s := J.j.1.cdt.tree.grow hsub fun y hy hn => hnul y hy hn
  have hks : (L.ksb s).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val :=
    (R.stz.2.2 x R.src p sb fi hcx).2
  have hoff : p.val + 2 ^ sb.val ≤ (L.ksb s).val ∨ (L.ksb s).val + 223488 ≤ p.val := by
    rcases hks with g | g
    · exact Or.inr (by omega)
    · exact Or.inl g
  have h := utSysPlace_dropA R P he htr J.j.1.ksFit hoff zb
  rw [heapB, slotsB] at h
  exact ⟨_, _, h⟩

end

end

end Fl4ProofsA64.P3
