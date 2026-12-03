/-
P3 (aarch64, A64-P3 Untyped W3 leaf): **the words `objects::create_object` leaves in a new TCB**, so that the TCB
witnesses of `UtTcbScA` no longer assume them.

* **`ut_initContextA`**: `regs::init_context` writes only the 37 register words: all zero but `SPSR_EL1 = 0x140`.
* **`ut_childNameA`**: `set_child_name` writes only the child's eight name words.
* **`ut_createTcbA`**: `create_object` of a TCB writes only the registers, domain, name and debug-list words of the new
  TCB, node 0's debug-list head, and the old head's `DEBUG_PREV`; the registers satisfy `UtRegsA` and the domain word
  is the kernel's `CUR_DOMAIN`.
* **`ut_createTcb_relA`**: from a zeroed TCB, the new TCB matches `default_tcb` on both sides (`TcbRelE`, `TcbRel1`).

No named premise. Hypotheses: the TCB's placement; its affinity word zero; node 0's `DEBUG_TCBS` word and the kernel's
`CUR_DOMAIN` word are outside the new TCB, as is the old list head's `DEBUG_PREV`. New lemmas only.
-/
import Fl4ProofsA64.P3.UtTcbScA
import Fl4ProofsA64.P3.VsRelA
import Fl4ProofsA64.P1.MdbVUC
import Fl4ProofsA64.P1.QueueDecUt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4Spec Fl4SpecA64
  Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A write inside the footprint keeps it. -/
theorem ut_wr_writesA {s0 s : S} {W : U64 → Prop} (h : WritesIn st s0 s W) (p v : U64) (hp : Aligned p) (hW : W p) :
    WritesIn st s0 (L.wr s p v) W :=
  ⟨by rw [L.ksb_wr, h.1], by rw [L.cpu_wr, h.2.1], fun b hb hnb => by
    rw [L.mem_wr s p v b hp hb, ite_eq_right (fun e => hnb (by rw [← e]; exact hW)), h.2.2 b hb hnb]⟩

theorem ut_tcbWordA {t c : U64} (ht : TcbAddr t) (hc : c.val < 4096) : (wa t c).val = t.val + c.val := by
  have := ht.fits
  rw [wa_valP]
  exact Nat.mod_eq_of_lt (by omega)

theorem ut_set_regA (s : S) (t i v : U64) : obj.Tcb.set_reg st t s i v = ok (L.wr s (regA t i) v) := by
  unfold obj.Tcb.set_reg regA
  simp only [lift, bind_ok, L.write_eq]

/-- **`regs::init_context`** (module docstring). -/
theorem ut_initContextA (s : S) (t : U64) (ht : TcbAddr t) :
    regs.init_context st s t ⦃ s' => WritesIn st s s' (fun b => ∃ i : U64, i.val < 37 ∧ b = regA t i) ∧
      ∀ i : U64, i.val < 37 → L.mem s' (regA t i) = if i.val = 33 then 320#u64 else 0#u64 ⦄ := by
  have hal : ∀ i : U64, i.val < 37 → Aligned (regA t i) := by
    intro i hi
    have := ht.align
    show _ % 8 = 0
    rw [regA_val ht hi]
    omega
  have hrd : ∀ (s2 : S) (i j v : U64), i.val < 37 → j.val < 37 →
      L.mem (L.wr s2 (regA t i) v) (regA t j) = if i.val = j.val then v else L.mem s2 (regA t j) := by
    intro s2 i j v hi hj
    rw [L.mem_wr s2 _ v _ (hal i hi) (hal j hj)]
    have : regA t i = regA t j ↔ i.val = j.val := by
      constructor
      · intro e
        have := congrArg UScalar.val e
        rw [regA_val ht hi, regA_val ht hj] at this
        omega
      · intro e
        rw [UScalar.eq_of_val_eq e]
    simp only [this]
  have hcnt : (layout.reg.COUNT).val = 37 := by simp [layout.reg.COUNT]
  have hloop : regs.init_context_loop st s t 0#u64 ⦃ s' =>
      WritesIn st s s' (fun b => ∃ i : U64, i.val < 37 ∧ b = regA t i) ∧
      ∀ j : U64, j.val < 37 → L.mem s' (regA t j) = 0#u64 ⦄ := by
    unfold regs.init_context_loop
    refine loop.spec_decr_nat (measure := fun x => 37 - x.2.val)
      (inv := fun x => x.2.val ≤ 37 ∧ WritesIn st s x.1 (fun b => ∃ i : U64, i.val < 37 ∧ b = regA t i) ∧
        ∀ j : U64, j.val < x.2.val → L.mem x.1 (regA t j) = 0#u64) _ _ _ ?_
      ⟨by simp, WritesIn.refl _ _, fun j hj => absurd hj (by simp)⟩
    rintro ⟨s2, i⟩ ⟨hi, hw, hm⟩
    simp only at hi hw hm ⊢
    unfold regs.init_context_loop.body
    by_cases hit : i < layout.reg.COUNT
    · rw [ite_eq_left hit]
      have hit' : i.val < 37 := by have : i.val < layout.reg.COUNT.val := hit; omega
      obtain ⟨i1, h1e, h1v⟩ := spec_exists_dut (U64.add_spec (x := i) (y := 1#u64) (by scalar_tac))
      have h1 : i1.val = i.val + 1 := by simpa using h1v
      rw [ut_set_regA, bind_ok, h1e, bind_ok, WP.spec_ok]
      refine ⟨⟨show i1.val ≤ 37 by omega, ut_wr_writesA hw _ _ (hal i hit') ⟨i, hit', rfl⟩, fun j hj => ?_⟩,
        show 37 - i1.val < 37 - i.val by omega⟩
      have hj' : j.val < i.val + 1 := h1 ▸ hj
      show L.mem (L.wr s2 (regA t i) 0#u64) (regA t j) = 0#u64
      rw [hrd s2 i j _ hit' (by omega)]
      by_cases h : i.val = j.val
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact hm j (by omega)
    · rw [ite_eq_right hit, WP.spec_ok]
      have : i.val = 37 := by have : ¬ i.val < layout.reg.COUNT.val := hit; omega
      exact ⟨hw, fun j hj => hm j (by omega)⟩
  obtain ⟨s1, e1, hw1, hm1⟩ := spec_exists_dut hloop
  obtain ⟨p, ep, hp⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.regs.PSTATE_USER.spec
  have h33 : (layout.reg.SPSR_EL1).val = 33 := by simp [layout.reg.SPSR_EL1]
  unfold regs.init_context
  rw [e1, bind_ok, ep, bind_ok, ut_set_regA, WP.spec_ok]
  refine ⟨ut_wr_writesA hw1 _ _ (hal _ (by omega)) ⟨_, by omega, rfl⟩, fun j hj => ?_⟩
  rw [hrd s1 _ j _ (by omega) hj, h33, hm1 j hj, hp]
  by_cases h : j.val = 33
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- **`set_child_name` writes only the child's name words** (module docstring). -/
theorem ut_childNameA (s : S) (child parent : U64) (ht : TcbAddr child) :
    objects.set_child_name st s child parent ⦃ s' =>
      WritesIn st s s' (fun b => ∃ w : U64, w.val < 8 ∧ b = wa child ⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩) ⦄ := by
  have hS : Fl4ProofsA64.P0.StoreTotal st := L.total
  unfold objects.set_child_name
  rw [ite_eq_left (show fl4_abi.config.DEBUG_BUILD = true by simp [fl4_abi.config.DEBUG_BUILD])]
  unfold obj.Tcb.is_null
  simp only [bind_ok]
  split
  · exact (WP.spec_ok _).2 (WritesIn.refl _ _)
  obtain ⟨len, elen, -⟩ := spec_exists_dut (Fl4ProofsA64.P0.objects.set_child_name_loop0.p0 st s parent 0#u64 hS)
  rw [elen, bind_ok]
  unfold objects.set_child_name_loop1
  refine loop.spec_decr_nat (measure := fun x => 8 - x.2.val)
    (inv := fun x => x.2.val ≤ 8 ∧ WritesIn st s x.1
      (fun b => ∃ w : U64, w.val < 8 ∧ b = wa child ⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩)) _ _ _ ?_
    ⟨by simp, WritesIn.refl _ _⟩
  rintro ⟨s2, w⟩ ⟨hw8, hw⟩
  simp only at hw8 hw ⊢
  unfold objects.set_child_name_loop1.body
  by_cases hlt : w < 8#u64
  · rw [ite_eq_left hlt]
    have hlt' : w.val < 8 := hlt
    obtain ⟨v, ev, -⟩ := spec_exists_dut
      (Fl4ProofsA64.P0.objects.set_child_name_loop1_loop0.p0 st s2 parent len w 0#u64 0#u64 hS)
    obtain ⟨na, ena, hna⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.tcb.NAME.spec
    have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
      show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hadr : core.num.U64.wrapping_add (core.num.U64.wrapping_add child 3600#u64)
        (core.num.U64.wrapping_mul w 8#u64) = wa child ⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ := by
      have := ht.fits
      have h36 : (3600#u64 : U64).val = 3600 := rfl
      have hm : (core.num.U64.wrapping_mul w 8#u64).val = 8 * w.val := wm8_valA (by omega)
      apply UScalar.eq_of_val_eq
      rw [ut_tcbWordA ht (by rw [hk]; omega), hk, wa_valP, ut_tcbWordA ht (by rw [h36]; omega), h36, hm,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have halw : Aligned (wa child ⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩) := by
      have := ht.align
      show _ % 8 = 0
      rw [ut_tcbWordA ht (by rw [hk]; omega), hk]
      omega
    obtain ⟨w1, h1e, h1v⟩ := spec_exists_dut (U64.add_spec (x := w) (y := 1#u64) (by scalar_tac))
    have h1 : w1.val = w.val + 1 := by simpa using h1v
    rw [ev, bind_ok]
    unfold obj.Tcb.name_addr
    rw [ena, bind_ok]
    simp only [lift, bind_ok]
    rw [hna, hadr, L.write_eq, bind_ok, h1e, bind_ok, WP.spec_ok]
    exact ⟨⟨show w1.val ≤ 8 by omega, ut_wr_writesA hw _ _ halw ⟨w, hlt', rfl⟩⟩,
      show 8 - w1.val < 8 - w.val by omega⟩
  · rw [ite_eq_right hlt, WP.spec_ok]
    exact hw

/-- The words of the new TCB at `t` that `create_object` writes: registers, domain, name, debug-list links. -/
def utTcbInitA (t b : U64) : Prop :=
  (∃ i : U64, i.val < 37 ∧ b = regA t i) ∨ b = wa t 3432#u64 ∨
    (∃ w : U64, w.val < 8 ∧ b = wa t ⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩) ∨ b = wa t 3576#u64 ∨ b = wa t 3584#u64

/-- `b` is outside the 4 KiB of the TCB at `t`. -/
def utOffTcbA (t b : U64) : Prop := b.val < t.val ∨ t.val + 4096 ≤ b.val

/-- An initialised word lies in the TCB. -/
theorem utTcbInit_inA {t b : U64} (ht : TcbAddr t) (h : utTcbInitA t b) : ¬ utOffTcbA t b := by
  have hc : ∀ c : U64, c.val < 4096 → ¬ utOffTcbA t (wa t c) := by
    intro c hc h
    unfold utOffTcbA at h
    rw [ut_tcbWordA ht hc] at h
    omega
  rcases h with ⟨i, hi, rfl⟩ | rfl | ⟨w, hw, rfl⟩ | rfl | rfl
  · intro h
    unfold utOffTcbA at h
    rw [regA_val ht hi] at h
    omega
  · exact hc _ (by decide)
  · refine hc _ ?_
    show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat < 4096
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact hc _ (by decide)
  · exact hc _ (by decide)

theorem ut_node_baseA (s s' : S) (h : L.ksb s' = L.ksb s) (cpu : U64) :
    obj.node_base st s' cpu = obj.node_base st s cpu := by
  unfold obj.node_base
  rw [L.ks_base_eq, L.ks_base_eq, h]

/-- **`create_object` of a TCB** (module docstring). `nb` is node 0's base. -/
theorem ut_createTcbA (ar : machine.Arch A) (s : S) (a : A) (nt t us nb : U64) (dev : Bool) (hn : nt.val = 1)
    (ht : TcbAddr t) (haff : L.mem s (wa t 3520#u64) = 0#u64) (hnb : obj.node_base st s 0#u64 = ok nb)
    (hN : Aligned (wa nb 88#u64)) (hNo : utOffTcbA t (wa nb 88#u64))
    (hDa : Aligned (wa (L.ksb s) 8#u64)) (hDo : utOffTcbA t (wa (L.ksb s) 8#u64))
    (hH : L.mem s (wa nb 88#u64) ≠ 0#u64 → Aligned (wa (L.mem s (wa nb 88#u64)) 3584#u64) ∧
      utOffTcbA t (wa (L.mem s (wa nb 88#u64)) 3584#u64)) :
    objects.create_object st ar s a nt t us dev ⦃ r =>
      r.1 = .Thread t ∧ r.2.2 = a ∧
      WritesIn st s r.2.1 (fun b => utTcbInitA t b ∨ b = wa nb 88#u64 ∨
        (L.mem s (wa nb 88#u64) ≠ 0#u64 ∧ b = wa (L.mem s (wa nb 88#u64)) 3584#u64)) ∧
      UtRegsA (L.mem r.2.1) t ∧ L.mem r.2.1 (wa t 3432#u64) = L.mem s (wa (L.ksb s) 8#u64) ⦄ := by
  have hS : Fl4ProofsA64.P0.StoreTotal st := L.total
  generalize hhd : L.mem s (wa nb 88#u64) = hd at hH ⊢
  have hal : ∀ c : U64, c.val < 4096 → c.val % 8 = 0 → Aligned (wa t c) := by
    intro c hc h8
    have := ht.align
    show _ % 8 = 0
    rw [ut_tcbWordA ht hc]
    omega
  have hregal : ∀ i : U64, i.val < 37 → Aligned (regA t i) := by
    intro i hi
    have := ht.align
    show _ % 8 = 0
    rw [regA_val ht hi]
    omega
  -- the affinity word is not an initialised word
  have haffI : ¬ utTcbInitA t (wa t 3520#u64) := by
    have e : (wa t 3520#u64).val = t.val + 3520 := ut_tcbWordA ht (by decide)
    have hc : ∀ c : U64, c.val < 4096 → c.val ≠ 3520 → wa t 3520#u64 ≠ wa t c := by
      intro c hc hne h
      have := congrArg UScalar.val h
      rw [e, ut_tcbWordA ht hc] at this
      omega
    rintro (⟨i, hi, h⟩ | h | ⟨w, hw, h⟩ | h | h)
    · have := congrArg UScalar.val h
      rw [e, regA_val ht hi] at this
      omega
    · exact hc _ (by decide) (by decide) h
    · have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
        show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hc _ (by rw [hk]; omega) (by rw [hk]; omega) h
    · exact hc _ (by decide) (by decide) h
    · exact hc _ (by decide) (by decide) h
  -- init_context
  obtain ⟨s1, e1, w1, r1⟩ := spec_exists_dut (ut_initContextA (st := st) s t ht)
  have W1 : WritesIn st s s1 (utTcbInitA t) :=
    ⟨w1.1, w1.2.1, fun b hb h => w1.2.2 b hb (fun x => h (Or.inl x))⟩
  -- the domain
  obtain ⟨d, hd8⟩ : ∃ d, d = L.mem s (wa (L.ksb s) 8#u64) := ⟨_, rfl⟩
  have ed : sched.cur_domain st s1 = ok d := by
    have h8 : layout.ks.CUR_DOMAIN = 8#u64 := by simp [layout.ks.CUR_DOMAIN]
    unfold sched.cur_domain obj.ks_get
    rw [L.ks_base_eq]
    simp only [lift, bind_ok, L.read_eq]
    rw [h8, W1.1, W1.2.2 _ hDa (fun h => utTcbInit_inA ht h hDo), ← hd8]
  obtain ⟨dm, edm, hdm⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.tcb.DOMAIN.spec
  have e2 : obj.Tcb.set_domain st t s1 d = ok (L.wr s1 (wa t 3432#u64) d) := by
    unfold obj.Tcb.set_domain
    rw [edm, bind_ok, hdm]
    simp only [lift, bind_ok, L.write_eq]
  obtain ⟨s2, hs2⟩ : ∃ x, x = L.wr s1 (wa t 3432#u64) d := ⟨_, rfl⟩
  rw [← hs2] at e2
  have W2 : WritesIn st s s2 (utTcbInitA t) := by
    rw [hs2]
    exact ut_wr_writesA W1 _ _ (hal _ (by decide) (by decide)) (Or.inr (Or.inl rfl))
  have r2 : ∀ i : U64, i.val < 37 → L.mem s2 (regA t i) = L.mem s1 (regA t i) := by
    intro i hi
    rw [hs2, L.mem_wr s1 _ d _ (hal _ (by decide) (by decide)) (hregal i hi), ite_eq_right]
    intro h
    have := congrArg UScalar.val h
    rw [ut_tcbWordA ht (by decide), regA_val ht hi] at this
    have h34 : (3432#u64 : U64).val = 3432 := rfl
    omega
  -- the parent's name
  obtain ⟨ct, ect⟩ : ∃ c, sched.cur_thread st s2 = ok c := by
    unfold sched.cur_thread obj.node_get obj.node_base
    obtain ⟨n0, en0, -⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.ks.NODES.spec
    obtain ⟨sz, esz, -⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.node.SIZE.spec
    rw [L.cur_cpu_eq, bind_ok, L.ks_base_eq, bind_ok, en0, bind_ok]
    simp only [lift, bind_ok]
    rw [esz, bind_ok]
    simp only [bind_ok, L.read_eq]
    exact ⟨_, rfl⟩
  obtain ⟨s3, e3, w3⟩ := spec_exists_dut (ut_childNameA (st := st) s2 t ct ht)
  have W3 : WritesIn st s s3 (utTcbInitA t) :=
    ⟨w3.1.trans W2.1, w3.2.1.trans W2.2.1, fun b hb h =>
      (w3.2.2 b hb (fun x => h (Or.inr (Or.inr (Or.inl x))))).trans (W2.2.2 b hb h)⟩
  have r3 : ∀ i : U64, i.val < 37 → L.mem s3 (regA t i) = L.mem s1 (regA t i) := by
    intro i hi
    rw [w3.2.2 _ (hregal i hi) ?_, r2 i hi]
    rintro ⟨w, hw, h⟩
    have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
      show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := congrArg UScalar.val h
    rw [regA_val ht hi, ut_tcbWordA ht (by rw [hk]; omega), hk] at this
    omega
  -- the debug list
  have haff3 : L.mem s3 (wa t 3520#u64) = 0#u64 := by
    rw [W3.2.2 _ (hal _ (by decide) (by decide)) haffI, haff]
  have hhd3 : L.mem s3 (wa nb 88#u64) = hd := by
    rw [W3.2.2 _ hN (fun h => utTcbInit_inA ht h hNo), hhd]
  obtain ⟨af, eaf, haf⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.tcb.AFFINITY.spec
  obtain ⟨dp, edp, hdp⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.tcb.DEBUG_PREV.spec
  obtain ⟨dn, edn, hdn⟩ := spec_exists_dut Fl4ProofsA64.P0.Consts.layout.tcb.DEBUG_NEXT.spec
  have h88 : layout.node.DEBUG_TCBS = 88#u64 := by simp [layout.node.DEBUG_TCBS]
  have hprev : ∀ (s' : S) (x v : U64), obj.Tcb.set_debug_prev st x s' v = ok (L.wr s' (wa x 3584#u64) v) := by
    intro s' x v
    unfold obj.Tcb.set_debug_prev
    rw [edp, bind_ok, hdp]
    simp only [lift, bind_ok, L.write_eq]
  have hnext : ∀ (s' : S) (x v : U64), obj.Tcb.set_debug_next st x s' v = ok (L.wr s' (wa x 3576#u64) v) := by
    intro s' x v
    unfold obj.Tcb.set_debug_next
    rw [edn, bind_ok, hdn]
    simp only [lift, bind_ok, L.write_eq]
  obtain ⟨s5, hs5⟩ : ∃ x, x = L.wr (L.wr s3 (wa t 3584#u64) 0#u64) (wa t 3576#u64) hd := ⟨_, rfl⟩
  have W5 : WritesIn st s s5 (utTcbInitA t) := by
    rw [hs5]
    exact ut_wr_writesA (ut_wr_writesA W3 _ _ (hal _ (by decide) (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _ _ (hal _ (by decide) (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have r5 : ∀ i : U64, i.val < 37 → L.mem s5 (regA t i) = L.mem s1 (regA t i) := by
    intro i hi
    have hne : ∀ c : U64, c.val < 4096 → 552 ≤ c.val → wa t c ≠ regA t i := by
      intro c hc h5 h
      have := congrArg UScalar.val h
      rw [ut_tcbWordA ht hc, regA_val ht hi] at this
      omega
    rw [hs5, L.mem_wr _ _ _ _ (hal _ (by decide) (by decide)) (hregal i hi), ite_eq_right (hne _ (by decide) (by decide)),
      L.mem_wr _ _ _ _ (hal _ (by decide) (by decide)) (hregal i hi), ite_eq_right (hne _ (by decide) (by decide)),
      r3 i hi]
  -- the final state: the old head's back link, then the head
  obtain ⟨s6, hs6⟩ : ∃ x, x = (if hd = 0#u64 then s5 else L.wr s5 (wa hd 3584#u64) t) := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ x, x = L.wr s6 (wa nb 88#u64) t := ⟨_, rfl⟩
  have hdbg : objects.debug_append st s3 t = ok s7 := by
    unfold objects.debug_append obj.Tcb.affinity obj.node_get obj.node_set
    rw [eaf, bind_ok, haf]
    simp only [lift, bind_ok, L.read_eq, haff3]
    rw [ut_node_baseA s s3 W3.1, hnb]
    simp only [bind_ok, h88, hhd3, hprev, hnext]
    rw [← hs5]
    have hnb6 : obj.node_base st s6 0#u64 = ok nb := by
      rw [ut_node_baseA s s6, hnb]
      rw [hs6]
      split
      · exact W5.1
      · rw [L.ksb_wr, W5.1]
    by_cases h0 : hd = 0#u64
    · have e6 : s6 = s5 := by rw [hs6, ite_eq_left h0]
      rw [ite_eq_right (by simp [h0])]
      simp only [bind_ok, uncurry_apply_pair]
      rw [← e6, hnb6]
      simp only [bind_ok, L.write_eq, hs7]
    · have e6 : s6 = L.wr s5 (wa hd 3584#u64) t := by rw [hs6, ite_eq_right h0]
      rw [ite_eq_left (by simp [h0])]
      simp only [bind_ok, uncurry_apply_pair]
      rw [← e6, hnb6]
      simp only [bind_ok, L.write_eq, hs7]
  have ecr : objects.create_object st ar s a nt t us dev = ok (.Thread t, s7, a) := by
    obtain rfl : nt = 1#u64 := UScalar.eq_of_val_eq (by simp [hn])
    unfold objects.create_object
    rw [ite_eq_left (show (1#u64 : U64) = fl4_abi.consts.object.Tcb by simp [fl4_abi.consts.object.Tcb])]
    unfold objects.init_fpu debug.init_context
    rw [e1]
    simp only [bind_ok]
    rw [ed, bind_ok, e2, bind_ok, ect, bind_ok, e3, bind_ok, hdbg, bind_ok]
  rw [ecr, WP.spec_ok]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · have W5' : WritesIn st s s5 (fun b => utTcbInitA t b ∨ b = wa nb 88#u64 ∨
        (hd ≠ 0#u64 ∧ b = wa hd 3584#u64)) :=
      ⟨W5.1, W5.2.1, fun b hb h => W5.2.2 b hb (fun x => h (Or.inl x))⟩
    rw [hs7]
    refine ut_wr_writesA ?_ _ _ hN (Or.inr (Or.inl rfl))
    rw [hs6]
    split
    · exact W5'
    · rename_i h0
      exact ut_wr_writesA W5' _ _ (hH h0).1 (Or.inr (Or.inr ⟨h0, rfl⟩))
  · intro r
    have hi : (regIdxA r).val < 37 := regIdxA_lt r
    have h7 : L.mem s7 (regA t (regIdxA r)) = L.mem s5 (regA t (regIdxA r)) := by
      have hin : utTcbInitA t (regA t (regIdxA r)) := Or.inl ⟨_, hi, rfl⟩
      rw [hs7, L.mem_wr _ _ _ _ hN (hregal _ hi), ite_eq_right (fun h => utTcbInit_inA ht hin (by rw [← h]; exact hNo)), hs6]
      split
      · rfl
      · rename_i h0
        rw [L.mem_wr _ _ _ _ (hH h0).1 (hregal _ hi), ite_eq_right (fun h => utTcbInit_inA ht hin (by rw [← h]; exact (hH h0).2))]
    rw [h7, r5 _ hi, r1 _ hi]
    have : (regIdxA r).val = 33 ↔ r = .spsrEl1 := by cases r <;> decide
    simp only [this]
  · have hD : (wa t 3432#u64).val = t.val + 3432 := ut_tcbWordA ht (by decide)
    have hDal : Aligned (wa t 3432#u64) := hal _ (by decide) (by decide)
    have hDin : utTcbInitA t (wa t 3432#u64) := Or.inr (Or.inl rfl)
    have hne : ∀ c : U64, c.val < 4096 → c.val ≠ 3432 → wa t c ≠ wa t 3432#u64 := by
      intro c hc hne h
      have := congrArg UScalar.val h
      rw [hD, ut_tcbWordA ht hc] at this
      omega
    have h7 : L.mem s7 (wa t 3432#u64) = L.mem s5 (wa t 3432#u64) := by
      rw [hs7, L.mem_wr _ _ _ _ hN hDal, ite_eq_right (fun h => utTcbInit_inA ht hDin (by rw [← h]; exact hNo)), hs6]
      split
      · rfl
      · rename_i h0
        rw [L.mem_wr _ _ _ _ (hH h0).1 hDal,
          ite_eq_right (fun h => utTcbInit_inA ht hDin (by rw [← h]; exact (hH h0).2))]
    have h5 : L.mem s5 (wa t 3432#u64) = L.mem s3 (wa t 3432#u64) := by
      rw [hs5, L.mem_wr _ _ _ _ (hal _ (by decide) (by decide)) hDal, ite_eq_right (hne _ (by decide) (by decide)),
        L.mem_wr _ _ _ _ (hal _ (by decide) (by decide)) hDal, ite_eq_right (hne _ (by decide) (by decide))]
    have h3 : L.mem s3 (wa t 3432#u64) = L.mem s2 (wa t 3432#u64) := by
      refine w3.2.2 _ hDal ?_
      rintro ⟨w, hw, h⟩
      have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
        show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hne _ (by rw [hk]; omega) (by rw [hk]; omega) h.symm
    rw [h7, h5, h3, hs2, L.mem_wr s1 _ d _ hDal hDal, ite_eq_left rfl, hd8]

/-- **A TCB retyped from zeroed memory matches `default_tcb`** (module docstring). -/
theorem ut_createTcb_relA (ar : machine.Arch A) (s : S) (a : A) (nt t us nb : U64) (dev : Bool) (hn : nt.val = 1)
    (ht : TcbAddr t) (hz : ∀ c : U64, c.val < 4096 → c.val % 8 = 0 → L.mem s (wa t c) = 0#u64)
    (hnb : obj.node_base st s 0#u64 = ok nb)
    (hN : Aligned (wa nb 88#u64)) (hNo : utOffTcbA t (wa nb 88#u64))
    (hDa : Aligned (wa (L.ksb s) 8#u64)) (hDo : utOffTcbA t (wa (L.ksb s) 8#u64))
    (hH : L.mem s (wa nb 88#u64) ≠ 0#u64 → Aligned (wa (L.mem s (wa nb 88#u64)) 3584#u64) ∧
      utOffTcbA t (wa (L.mem s (wa nb 88#u64)) 3584#u64))
    (R : Set U64) (d : Fl4SpecA64.Domain) :
    objects.create_object st ar s a nt t us dev ⦃ r =>
      r.1 = .Thread t ∧ r.2.2 = a ∧ TcbRelE R (L.mem r.2.1) t (Fl4SpecA64.defaultTcb d) ∧
      TcbRel1 (L.mem r.2.1) t (Fl4SpecA64.defaultTcb d) ⦄ := by
  refine WP.spec_mono (ut_createTcbA ar s a nt t us nb dev hn ht (hz _ (by decide) (by decide)) hnb hN hNo hDa hDo hH)
    fun r ⟨hc, ha, hW, hR, _⟩ => ?_
  -- a word of the TCB outside the initialised ones keeps its zero
  have hkeep : ∀ c : U64, c.val = 3328 ∨ c.val = 3368 ∨ c.val = 3376 ∨ c.val = 3448 → L.mem r.2.1 (wa t c) = 0#u64 := by
    intro c hcv
    have hc4 : c.val < 4096 := by omega
    have h8 : c.val % 8 = 0 := by omega
    have e : (wa t c).val = t.val + c.val := ut_tcbWordA ht hc4
    have hal : Aligned (wa t c) := by
      have := ht.align
      show _ % 8 = 0
      rw [e]
      omega
    have hin : ¬ utOffTcbA t (wa t c) := by
      unfold utOffTcbA
      rw [e]
      omega
    have hne : ∀ x : U64, x.val < 4096 → x.val ≠ c.val → wa t c ≠ wa t x := by
      intro x hx hne h
      have := congrArg UScalar.val h
      rw [e, ut_tcbWordA ht hx] at this
      omega
    rw [hW.2.2 _ hal ?_, hz c hc4 h8]
    rintro (h | h | ⟨h0, h⟩)
    · rcases h with ⟨i, hi, h⟩ | h | ⟨w, hw, h⟩ | h | h
      · have := congrArg UScalar.val h
        rw [e, regA_val ht hi] at this
        omega
      · have hx : (3432#u64 : U64).val = 3432 := rfl
        exact hne _ (by omega) (by omega) h
      · have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
          show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hne _ (by rw [hk]; omega) (by rw [hk]; omega) h
      · have hx : (3576#u64 : U64).val = 3576 := rfl
        exact hne _ (by omega) (by omega) h
      · have hx : (3584#u64 : U64).val = 3584 := rfl
        exact hne _ (by omega) (by omega) h
    · exact hin (by rw [h]; exact hNo)
    · exact hin (by rw [h]; exact (hH h0).2)
  have hst : L.mem r.2.1 (stA t) = 0#u64 := by
    have : stA t = wa t 3328#u64 := by
      unfold stA layout.tcb.STATE layout.tcb.F
      rfl
    rw [this]
    exact hkeep _ (Or.inl rfl)
  have hbound : L.mem r.2.1 (tBoundA t) = 0#u64 := hkeep 3368#u64 (Or.inr (Or.inl rfl))
  have hfault : L.mem r.2.1 (tFaultA t) = 0#u64 := hkeep 3376#u64 (Or.inr (Or.inr (Or.inl rfl)))
  have hprio : L.mem r.2.1 (prioA t) = 0#u64 := hkeep 3448#u64 (Or.inr (Or.inr (Or.inr rfl)))
  have hbadge : L.mem r.2.1 (badgeRegA t) = 0#u64 := by
    have : badgeRegA t = regA t (regIdxA Fl4SpecA64.badge_register) := by
      unfold badgeRegA regA
      have : layout.reg.BADGE = regIdxA Fl4SpecA64.badge_register := by
        simp [layout.reg.BADGE, layout.reg.X0]
        rfl
      rw [this]
    rw [this, hR, ite_eq_right (by decide)]
  exact ⟨hc, ha, ut_tcbRelA R _ t d hst hR hprio hfault hbound, ut_tcbNtfnRelA _ t d hst hbadge hprio⟩

end

end

end Fl4ProofsA64.P3
