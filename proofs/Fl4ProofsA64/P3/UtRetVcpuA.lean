/-
P3 (aarch64, A64-P3 Untyped W3, closure item E): **every TCB a Retype makes has no VCPU**, carried along FL4's
creation loop (lead 01:24Z).

A64 P1's creation invariants do not fix a new TCB's VCPU word (offset 3664 is among `TcbInitK`'s words). The loop is
run with `ZTc` (P1: the uncreated part is zero, the debug head is 0, an old TCB or an earlier new one) strengthened by
"every window's VCPU word is zero": `ut_createTcbA`'s write set misses all of them.

`utRetype_vcpu0A`: after a non-reset Retype of TCBs, `mem (bj l + 3664) = 0` for every new TCB. It is a second
postcondition of the same program `untyped.retype`, to be paired with A64 P1's `UtEnd` at the decode.

Case hypotheses: those of P1's `untyped.retype.mdbSTVU`, with the objects' 4 KiB alignment and nonzero base (the
decode's `align_up`) and the global `CUR_DOMAIN` word off the untyped's free part. No named premise.
-/
import Fl4ProofsA64.P3.UtRtFrA
import Fl4ProofsA64.P1.MdbUZT
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- A word at offset `k` of window `j` of `n` 4 KiB windows. -/
theorem ut_inWinA (b j n k : Nat) (h : j < n) (hk : k < 4096) :
    b + j * 4096 ≤ b + j * 4096 + k ∧ b + j * 4096 + k < b + n * 4096 := by
  have : (j + 1) * 4096 ≤ n * 4096 := Nat.mul_le_mul_right _ h
  omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem utRetype_vcpu0A {OS : Set U64} {H : Heap} {Sg : Set U64} (hA : P0.ArchTotal ar) (hH : HeapOK H)
    (hO : OSOK H.tcbs H.omega Sg OS) {s : S} (hS : MdbST st OS s) (hR : UtRev st OS s)
    (hV : ValidUntypedA st H OS s) (hUZ : UtZeroA st OS s) (a : A) {src p sb fi : U64} (hsrc : src ∈ OS)
    (hcs : capA st s src = .Untyped p sb fi false) (nt us dcn off len base : U64) (hn1 : nt.val = 1)
    (hal4 : base.val % 4096 = 0) (hb0 : 0 < base.val) (hfi : fi.val < 2 ^ sb.val)
    (hA0 : p.val + fi.val ≤ base.val) (hAw : base.val + len.val * 4096 ≤ p.val + 2 ^ sb.val)
    (hnA : Aligned (nwA st s)) (hnC : ¬ W7.CapW H.tcbs H.omega Sg (nwA st s))
    (hnF : (nwA st s).val < p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ (nwA st s).val)
    (hhd0 : L.mem s (nwA st s) = 0#u64 ∨ H (L.mem s (nwA st s)) = some .tcb)
    (hks8 : (L.ksb s).val % 8 = 0) (hksw : (L.ksb s).val + 16 ≤ 2 ^ 64)
    (hksF : (L.ksb s).val + 8 < p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s).val + 8)
    (hdO : ∀ j, j < len.val → djA dcn off j ∈ OS)
    (hdn : ∀ j, j < len.val → capA st s (djA dcn off j) = .Null)
    (hdc : ∀ j, j < len.val → obj.sext48 (djA dcn off j) = ok (djA dcn off j))
    (hinj : ∀ j l, j < len.val → l < len.val → djA dcn off j = djA dcn off l → j = l)
    (hcan : ∀ j, j < len.val → CapRt.Canonical (bjA base (zA nt.val us) j)) (hus : us.val < 64) :
    untyped.retype st ar s a src false base nt us dcn off len false ⦃ r => r.1 = .Ok () ∧
      ∀ l, l < len.val → L.mem r.2.1 (wa (bjA base (zA nt.val us) l) 3664#u64) = 0#u64 ⦄ := by
  have hz12 : (zA nt.val us).val = 12 := by rw [hn1]; exact zA_1 us
  have hX : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
  obtain ⟨G, par, hM, -, -, -, -, -, hU⟩ := id hS
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b hcs) (by
    have := hU.reg src hsrc (by rw [hcs]; exact physA_ut _ _ _ _); rwa [hcs] at this)
  -- the new TCBs and their VCPU words
  have hbj : ∀ l, l < len.val → (bjA base (zA nt.val us) l).val = base.val + l * 4096 ∧
      base.val + l * 4096 + 4096 ≤ p.val + 2 ^ sb.val := by
    intro l hl
    have h1 : (l + 1) * 4096 ≤ len.val * 4096 := Nat.mul_le_mul_right _ hl
    have := bjA_val (base := base) (z := zA nt.val us) (j := l) (by rw [hX]; omega)
    rw [hX] at this
    exact ⟨this, by omega⟩
  have htcb : ∀ l, l < len.val → TcbAddr (bjA base (zA nt.val us) l) := by
    intro l hl
    obtain ⟨hv, hle⟩ := hbj l hl
    refine ⟨by omega, ?_, by omega⟩
    rw [hv]; omega
  have hvc : ∀ l, l < len.val → (wa (bjA base (zA nt.val us) l) 3664#u64).val = base.val + l * 4096 + 3664 := by
    intro l hl
    rw [ut_tcbWordA (htcb l hl) (by simp), (hbj l hl).1]; simp
  have hvcA : ∀ l, l < len.val → Aligned (wa (bjA base (zA nt.val us) l) 3664#u64) := by
    intro l hl
    show _ % 8 = 0
    rw [hvc l hl]; omega
  have hvcC : ∀ l, l < len.val → ¬ W7.CapW H.tcbs H.omega Sg (wa (bjA base (zA nt.val us) l) 3664#u64) := by
    intro l hl
    have := (hbj l hl).2
    exact in_free_not_capw hH hV hsrc hcs (by rw [hvc l hl]; omega) (by rw [hvc l hl]; omega)
  let V : S → Prop := fun s' => ∀ l, l < len.val → L.mem s' (wa (bjA base (zA nt.val us) l) 3664#u64) = 0#u64
  let Zq : S → Nat → Prop := fun s' j => ZTc st H s base (zA nt.val us) len.val s' j ∧ V s'
  have hAw' : base.val + len.val * 2 ^ (zA nt.val us).val ≤ p.val + 2 ^ sb.val := by rw [hX]; exact hAw
  have step : ∀ (s' : S) (a' : A) (j : Nat), j < len.val → Zq s' j →
      objects.create_object st ar s' a' nt (bjA base (zA nt.val us) j) us false ⦃ r =>
        r.1 = newCapA nt.val (bjA base (zA nt.val us) j) us false ∧ OSKeep st OS s' r.2.1 ∧ Zq r.2.1 (j + 1) ⦄ := by
    intro s' a' j hj ⟨hZ, hVs⟩
    have P1s := create_object.hCOZ (ar := ar) hA hH hO hV hsrc hcs nt us len base false (by omega)
      (fun h => by cases h) (by omega) hA0 hAw' hpf hnA hnC hnF s' a' j hj hZ
    obtain ⟨hk, hzero, hhd⟩ := hZ
    have hnw : nwA st s' = nwA st s := nodeAt_of_ksb hk _ _
    obtain ⟨hv, hle⟩ := hbj j hj
    have ht := htcb j hj
    have haff : L.mem s' (wa (bjA base (zA nt.val us) j) 3520#u64) = 0#u64 := by
      have e : (wa (bjA base (zA nt.val us) j) 3520#u64).val = base.val + j * 4096 + 3520 := by
        rw [ut_tcbWordA ht (by simp), hv]; simp
      have h1 : (j + 1) * 4096 ≤ len.val * 4096 := Nat.mul_le_mul_right _ hj
      generalize wa (bjA base (zA nt.val us) j) 3520#u64 = w at e ⊢
      have al : Aligned w := by show _ % 8 = 0; omega
      generalize 2 ^ (zA nt.val us).val = X at hzero hX
      subst hX
      have g := ut_inWinA base.val j len.val 3520 hj (by norm_num)
      rw [← e] at g
      exact hzero w al g.1 g.2
    -- node 0's base: its word 88 is the debug head
    have hnb : obj.node_base st s' 0#u64 = ok (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (L.ksb s') 223488#u64) (core.num.U64.wrapping_mul 0#u64 4288#u64)) := by
      unfold obj.node_base
      rw [L.ks_base_eq, eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.ks.NODES.spec,
        eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.node.SIZE.spec]
      simp only [bind_ok, lift]
    generalize hnbv : core.num.U64.wrapping_add (core.num.U64.wrapping_add (L.ksb s') 223488#u64)
      (core.num.U64.wrapping_mul 0#u64 4288#u64) = nb at hnb
    have h88 : wa nb 88#u64 = nwA st s := by
      rw [← hnw, ← hnbv]
      have hD : layout.node.DEBUG_TCBS = 88#u64 := UScalar.eq_of_val_eq (by rw [debug_val]; simp)
      unfold nwA LawfulStore.nodeAt
      rw [hD]
    have offW : ∀ b : U64, (b.val < p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ b.val) →
        utOffTcbA (bjA base (zA nt.val us) j) b := fun b h => by
      unfold utOffTcbA
      rw [hv]; omega
    have hd8 : (wa (L.ksb s') 8#u64).val = (L.ksb s).val + 8 := by
      rw [hk, wa_val]
      have : (8#u64 : U64).val = 8 := by simp
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    -- the old head: 0, an old TCB (off the free part) or an earlier new one
    have head : L.mem s' (nwA st s) ≠ 0#u64 →
        Aligned (wa (L.mem s' (nwA st s)) 3584#u64) ∧
          utOffTcbA (bjA base (zA nt.val us) j) (wa (L.mem s' (nwA st s)) 3584#u64) ∧
          ∀ l, l < len.val → wa (bjA base (zA nt.val us) l) 3664#u64 ≠ wa (L.mem s' (nwA st s)) 3584#u64 := by
      intro h0
      rcases hhd with e | e | ⟨j', hj', e⟩
      · exact absurd e h0
      · generalize L.mem s' (nwA st s) = h at e
        have hf := hH.fits _ _ e
        have ha := hH.align _ _ e
        simp only [HKind.bits] at hf ha
        have e3 : (wa h 3584#u64).val = h.val + 3584 := by
          rw [wa_val]
          have : (3584#u64 : U64).val = 3584 := by simp
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have g := hV src hsrc p sb fi hcs _ .tcb e
        simp only [HKind.bits] at g
        have off : (wa h 3584#u64).val < p.val + fi.val ∨ p.val + 2 ^ sb.val ≤ (wa h 3584#u64).val := by
          rw [e3]; rcases g with g | g <;> omega
        refine ⟨by show _ % 8 = 0; rw [e3]; omega, offW _ off, fun l hl heq => ?_⟩
        have := congrArg UScalar.val heq
        have := (hbj l hl).2
        rw [hvc l hl] at *
        omega
      · obtain ⟨hv', hle'⟩ := hbj j' (by omega)
        have e3 : (wa (bjA base (zA nt.val us) j') 3584#u64).val = base.val + j' * 4096 + 3584 := by
          rw [ut_tcbWordA (htcb j' (by omega)) (by simp), hv']; simp
        have hjj : (j' + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ hj'
        rw [e]
        refine ⟨by show _ % 8 = 0; rw [e3]; omega, by unfold utOffTcbA; rw [e3, hv]; omega, fun l hl heq => ?_⟩
        have := congrArg UScalar.val heq
        rw [hvc l hl, e3] at this
        omega
    have M := ut_createTcbA (st := st) ar s' a' nt (bjA base (zA nt.val us) j) us nb false hn1 ht haff hnb
      (by rw [h88]; exact hnA) (by rw [h88]; exact offW _ hnF)
      (by show _ % 8 = 0; rw [hd8]; omega) (offW _ (by rw [hd8]; exact hksF))
      (by rw [h88]; exact fun h0 => ⟨(head h0).1, (head h0).2.1⟩)
    refine WP.spec_mono (spec_andA P1s M) ?_
    rintro r ⟨⟨hc, hk', hZ'⟩, -, -, hw, -, -⟩
    refine ⟨hc, hk', hZ', fun l hl => ?_⟩
    rw [h88] at hw
    by_cases hlj : l = j
    · subst hlj
      exact ut_createTcb_vcpuA (nb := nb) (hd := L.mem s' (nwA st s)) ht (by rw [h88]; exact hw)
        (by rw [h88]; exact offW _ hnF) (fun h0 => (head h0).2.1) (hVs l hl)
    · rw [hw.mem_eq (hvcA l hl) ?_]
      · exact hVs l hl
      have := (hbj l hl).2
      rintro (hi | e | ⟨h0, e⟩)
      · apply utTcbInit_inA ht hi
        unfold utOffTcbA
        rw [hvc l hl, hv]
        rcases Nat.lt_or_ge l j with g | g
        · have : (l + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ g
          omega
        · have : (j + 1) * 4096 ≤ l * 4096 := Nat.mul_le_mul_right _ (by omega)
          omega
      · have e' := congrArg UScalar.val e
        rw [hvc l hl] at e'
        rcases hnF with g | g <;> omega
      · exact (head h0).2.2 l hl e
  have kW : ∀ (s1 s2 : S) (j : Nat), Zq s1 j → WritesIn st s1 s2 (W7.CapW H.tcbs H.omega Sg) → Zq s2 j := by
    intro s1 s2 j ⟨hZ, hVs⟩ w
    refine ⟨ZTc.capw hH hO hV hsrc hcs hA0 hAw' hnA hnC hZ w, fun l hl => ?_⟩
    rw [w.mem_eq (hvcA l hl) (hvcC l hl)]
    exact hVs l hl
  have k0 : ∀ s1 : S, WritesIn st s s1 (fun b => b = src ∨ b = wa src 8#u64) → Zq s1 0 := by
    intro s1 w
    refine ⟨ZTc.start hH hO hV hsrc hcs hA0 hAw' hnA hnC hUZ hhd0 w, fun l hl => ?_⟩
    have hW : WritesIn st s s1 (W7.CapW H.tcbs H.omega Sg) := w.mono fun b hb => by
      rcases hb with e | e
      · subst e; exact hO.cw0 hsrc
      · subst e; exact hO.cw hsrc (by simp) (by simp)
    have := (hbj l hl).2
    rw [hW.mem_eq (hvcA l hl) (hvcC l hl)]
    exact hUZ src hsrc p sb fi hcs _ (hvcA l hl) (by rw [hvc l hl]; omega) (by rw [hvc l hl]; omega)
  refine WP.spec_mono (untyped.retype.mdbSTVZ ar hO (H' := H) hS hR hV a hsrc hcs nt us dcn off len base false rfl
    (by omega) (by omega) hfi hA0 hAw' (fun _ _ h => Or.inl h) (Zq := Zq) step kW k0 hdO hdn hdc hinj hcan hus) ?_
  rintro r ⟨h1, -, -, -, -, hVf⟩
  exact ⟨h1, hVf⟩

end

end

end Fl4ProofsA64.P3
