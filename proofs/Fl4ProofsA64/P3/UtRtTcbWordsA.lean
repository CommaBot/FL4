/-
P3 (aarch64, A64-P3 Untyped W5): **the words of a Retype's new TCBs that A64 P1 leaves open**: the domain, the VCPU
and the VCPU-run link are zero.

A64 P1's creation facts fix a new TCB's affinity (`DbgX`) and the words outside `TcbInitK` (`WinT`); offsets 3432
(domain), 3664 and 3672 (VCPU) are `TcbInitK` words. This is the creation loop with those three words carried
(`utRetype_frameA`'s skeleton: each insert writes slot words only).

* **`utRetype_tcbCarryA`**: after a non-reset RAM Retype of TCBs from `CrtP`, the three words of every new TCB are
  zero and its registers are `init_context`'s (`UtRegsA`; later steps write slot words only).
* **`utRetype_tcbWordsA`**: the zero words alone.

Case hypotheses: the creation start (`CrtP`, `TreeA`), the window 4 KiB aligned (`align_up`), the global `CUR_DOMAIN` word zero, off the untyped's region,
the old TCBs and the `OS` slots. No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtRtFrameA
import Fl4ProofsA64.P3.UtRetVcpuA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- The three words are zero in every window. -/
def UtTcbZW (st : machine.Store S) [L : LawfulStore st] (aligned z : U64) (len : Nat) (s : S) : Prop :=
  ∀ l, l < len → ∀ K : U64, K = 3432#u64 ∨ K = 3664#u64 ∨ K = 3672#u64 → L.mem s (wa (bjA aligned z l) K) = 0#u64

/-- Every new TCB holds `init_context`'s registers. -/
def UtTcbRegW (st : machine.Store S) [L : LawfulStore st] (aligned z : U64) (len : Nat) (s : S) : Prop :=
  ∀ l, l < len → UtRegsA (L.mem s) (bjA aligned z l)

set_option maxHeartbeats 4000000 in
/-- **The words of every new TCB**: domain and VCPU words zero, and the registers of `init_context`. -/
theorem utRetype_tcbCarryA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (hn1 : nt.val = 1) (hal4 : aligned.val % 4096 = 0)
    (hb0 : 0 < aligned.val)
    (hks0 : L.mem s1 (wa (L.ksb s1) 8#u64) = 0#u64)
    (hks8 : (L.ksb s1).val % 8 = 0) (hksw : (L.ksb s1).val + 16 ≤ 2 ^ 64)
    (hksF : (L.ksb s1).val + 8 < p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s1).val + 8)
    (hkso : ¬ InOS OS1 (wa (L.ksb s1) 8#u64))
    (hkT : ∀ y, H1 y = some .tcb → (L.ksb s1).val + 8 < y.val ∨ y.val + 4096 ≤ (L.ksb s1).val + 8) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      UtTcbZW st aligned (zA nt.val us) win.val r.2.1 ∧ UtTcbRegW st aligned (zA nt.val us) win.val r.2.1 ⦄ := by
  obtain ⟨-, hal, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  obtain ⟨hSA, -, hK1⟩ := C.stz
  obtain ⟨-, -, hV1, hUZ1, -⟩ := hSA
  have hnA := nodeAt_aligned C.n0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnF := KsOffA.node hK1 C.core0 C.n0 (by rw [debug_val]; omega)
  have hM := hT.lk
  obtain ⟨-, -, hpf⟩ := ut_rangeA (capA_ut_b C.cap) (by
    have := hT.ut.reg slot C.src (by rw [C.cap]; exact physA_ut _ _ _ _); rwa [C.cap] at this)
  have hs0 : capA st s1 slot ≠ .Null := by rw [C.cap]; exact fun h => by cases h
  have hsn : ∀ j, j < win.val → slot ≠ djA dest off j := fun j hj e => hs0 (by rw [e]; exact C.dn j hj)
  have hz12 : (zA nt.val us).val = 12 := by rw [hn1]; exact zA_1 us
  have hX : 2 ^ (zA nt.val us).val = 4096 := by rw [hz12]; norm_num
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  have hwf : ∀ j, j < win.val → CapRt.EncWf (newCapA nt.val (bjA aligned (zA nt.val us) j) us false) := fun j hj =>
    newCapA_encWf _ _ _ _ (hcan j hj) C.hus
  have hdn1 : ∀ s', RtSrc st s1 slot p sb false aligned.val (aligned.val + win.val * 2 ^ (zA nt.val us).val) s' →
      ∀ j, j < win.val → capA st s' (djA dest off j) = .Null := fun s' h1 j hj => by
    obtain ⟨-, -, -, hc1, -, -⟩ := h1.facts C.os C.src
    rw [hc1 _ (C.dO j hj) (fun e => hsn j hj e.symm)]; exact C.dn j hj
  -- the new TCBs
  have hbj : ∀ l, l < win.val → (bjA aligned (zA nt.val us) l).val = aligned.val + l * 4096 ∧
      aligned.val + l * 4096 + 4096 ≤ p.val + 2 ^ sb.val ∧ p.val + fi1.val ≤ aligned.val + l * 4096 := by
    intro l hl
    have h1 : (l + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hl
    have hAw' := hAw
    rw [hX] at hAw'
    have hfit' := hfit
    rw [hX] at hfit'
    have := bjA_val (base := aligned) (z := zA nt.val us) (j := l) (by rw [hX]; omega)
    rw [hX] at this
    exact ⟨this, by omega, by omega⟩
  have htcb : ∀ l, l < win.val → TcbAddr (bjA aligned (zA nt.val us) l) := by
    intro l hl
    obtain ⟨hv, hle, -⟩ := hbj l hl
    refine ⟨by omega, ?_, by omega⟩
    rw [hv]; omega
  have hw3 : ∀ l, l < win.val → ∀ K : U64, K = 3432#u64 ∨ K = 3664#u64 ∨ K = 3672#u64 →
      (wa (bjA aligned (zA nt.val us) l) K).val = aligned.val + l * 4096 + K.val ∧ K.val < 4096 ∧ K.val % 8 = 0 := by
    intro l hl K hK
    have k : K.val < 4096 ∧ K.val % 8 = 0 := by rcases hK with rfl | rfl | rfl <;> simp
    exact ⟨by rw [ut_tcbWordA (htcb l hl) k.1, (hbj l hl).1], k⟩
  have kv : (wa (L.ksb s1) 8#u64).val = (L.ksb s1).val + 8 := by
    rw [wa_valP]
    have : (8#u64 : U64).val = 8 := rfl
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have kal : Aligned (wa (L.ksb s1) 8#u64) := by show _ % 8 = 0; rw [kv]; omega
  -- a write of `OS` slot words keeps the words of the new TCBs
  have inW : ∀ (l : Nat), l < win.val → ∀ (w : U64) (k : Nat), w.val = aligned.val + l * 4096 + k → k < 4096 →
      k % 8 = 0 → Aligned w ∧ ¬ InOS OS1 w := by
    intro l hl w k e k1 k2
    refine ⟨by show _ % 8 = 0; rw [e]; omega, fun ⟨y, hy, g1, g2⟩ => ?_⟩
    have := (hbj l hl).2
    have nw : ¬ W7.CapW H1.tcbs H1.omega Sg w :=
      in_free_not_capw C.heap hV1 C.src C.cap (by rw [e]; omega) (by rw [e]; omega)
    have f := C.os.fit y hy
    have al0 := C.os.al0 hy
    unfold Aligned at al0
    have o : (w.val - y.val) < 32 ∧ (w.val - y.val) % 8 = 0 := by
      refine ⟨by omega, ?_⟩
      rw [e] at g1 ⊢
      omega
    obtain ⟨d, hd⟩ : ∃ d : U64, d.val = w.val - y.val :=
      ⟨⟨BitVec.ofNat 64 (w.val - y.val)⟩, by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩
    have ey : wa y d = w := by
      apply UScalar.eq_of_val_eq
      rw [wa_valP, hd]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact nw (ey ▸ C.os.cw hy (k := d) (by rw [hd]; exact o.1) (by rw [hd]; exact o.2))
  have inOS : ∀ (l : Nat), l < win.val → ∀ K : U64, K = 3432#u64 ∨ K = 3664#u64 ∨ K = 3672#u64 →
      Aligned (wa (bjA aligned (zA nt.val us) l) K) ∧ ¬ InOS OS1 (wa (bjA aligned (zA nt.val us) l) K) := by
    intro l hl K hK
    obtain ⟨e, k1, k2⟩ := hw3 l hl K hK
    exact inW l hl _ _ e k1 k2
  have rw_val : ∀ l, l < win.val → ∀ i : U64, i.val < 37 →
      (Endp.regA (bjA aligned (zA nt.val us) l) i).val = aligned.val + l * 4096 + (256 + 8 * i.val) := by
    intro l hl i hi
    rw [Endp.regA_val (htcb l hl) hi, (hbj l hl).1]; omega
  have regK : ∀ l, l < win.val → ∀ r : Fl4SpecA64.Register,
      Aligned (Endp.regA (bjA aligned (zA nt.val us) l) (regIdxA r)) ∧
        ¬ InOS OS1 (Endp.regA (bjA aligned (zA nt.val us) l) (regIdxA r)) ∧ (regIdxA r).val < 37 := by
    intro l hl r
    have hi : (regIdxA r).val < 37 := by cases r <;> simp [regIdxA]
    obtain ⟨a1, a2⟩ := inW l hl _ _ (rw_val l hl _ hi) (by omega) (by omega)
    exact ⟨a1, a2, hi⟩
  let V : Nat → S → Prop := fun n s' => (UtTcbZW st aligned (zA nt.val us) win.val s' ∧
    L.mem s' (wa (L.ksb s1) 8#u64) = 0#u64) ∧
    ∀ l, l < n → l < win.val → UtRegsA (L.mem s') (bjA aligned (zA nt.val us) l)
  have keepOS : ∀ (n : Nat) (s s' : S), WritesIn st s s' (InOS OS1) → V n s → V n s' := by
    intro n s s' w h
    refine ⟨⟨fun l hl K hK => ?_, ?_⟩, fun l hn hl r => ?_⟩
    · obtain ⟨a1, a2⟩ := inOS l hl K hK
      rw [w.mem_eq a1 a2]; exact h.1.1 l hl K hK
    · rw [w.mem_eq kal hkso]; exact h.1.2
    · obtain ⟨a1, a2, -⟩ := regK l hl r
      rw [w.mem_eq a1 a2]; exact h.2 l hn hl r
  refine WP.spec_mono (untyped.retype.genJK ar a1 C.cap nt us dest off win aligned false C.hn C.hz hfit
    (J := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned (zA nt.val us) j) us false) s'' i ∧
      ZTc st H1 s1 aligned (zA nt.val us) win.val s'' i ∧ V i s'')
    (K := fun s' s'' i => UtLoopA st OS1 G par s' slot (djA dest off)
        (fun j => newCapA nt.val (bjA aligned (zA nt.val us) j) us false) s'' i ∧
      ZTc st H1 s1 aligned (zA nt.val us) win.val s'' (i + 1) ∧ V (i + 1) s'')
    (fun _ _ s' a' j hj h => ?_) (fun s' h1 s'' i hi h => ?_) (fun s' h1 => ?_)) ?_
  · -- one object
    obtain ⟨hL, hZ, hVs⟩ := h
    have P1s := create_object.hCOZ (ar := ar) hA C.heap C.os hV1 C.src C.cap nt us win aligned false C.hn
      (fun h => by cases h) hal hA0 hAw hpf hnA C.nc (hnF slot C.src p sb fi1 C.cap) s' a' j hj hZ
    obtain ⟨hk, hzero, hhd⟩ := id hZ
    have hnw : nwA st s' = nwA st s1 := nodeAt_of_ksb hk _ _
    obtain ⟨hv, hle, hlo⟩ := hbj j hj
    have ht := htcb j hj
    have haff : L.mem s' (wa (bjA aligned (zA nt.val us) j) 3520#u64) = 0#u64 := by
      have e : (wa (bjA aligned (zA nt.val us) j) 3520#u64).val = aligned.val + j * 4096 + 3520 := by
        rw [ut_tcbWordA ht (by simp), hv]; simp
      have h1 : (j + 1) * 4096 ≤ win.val * 4096 := Nat.mul_le_mul_right _ hj
      generalize wa (bjA aligned (zA nt.val us) j) 3520#u64 = w at e ⊢
      have al : Aligned w := by show _ % 8 = 0; omega
      generalize 2 ^ (zA nt.val us).val = X at hzero hX
      subst hX
      have g := ut_inWinA aligned.val j win.val 3520 hj (by norm_num)
      rw [← e] at g
      exact hzero w al g.1 g.2
    have hnb : obj.node_base st s' 0#u64 = ok (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add (L.ksb s') 223488#u64) (core.num.U64.wrapping_mul 0#u64 4288#u64)) := by
      unfold obj.node_base
      rw [L.ks_base_eq, eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.ks.NODES.spec,
        eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.node.SIZE.spec]
      simp only [bind_ok, lift]
    generalize hnbv : core.num.U64.wrapping_add (core.num.U64.wrapping_add (L.ksb s') 223488#u64)
      (core.num.U64.wrapping_mul 0#u64 4288#u64) = nb at hnb
    have h88 : wa nb 88#u64 = nwA st s1 := by
      rw [← hnw, ← hnbv]
      have hD : layout.node.DEBUG_TCBS = 88#u64 := UScalar.eq_of_val_eq (by rw [debug_val]; simp)
      unfold nwA LawfulStore.nodeAt
      rw [hD]
    have offW : ∀ b : U64, (b.val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ b.val) →
        utOffTcbA (bjA aligned (zA nt.val us) j) b := fun b h => by
      unfold utOffTcbA
      rw [hv]; omega
    have ek : wa (L.ksb s') 8#u64 = wa (L.ksb s1) 8#u64 := by rw [hk]
    have koff : utOffTcbA (bjA aligned (zA nt.val us) j) (wa (L.ksb s1) 8#u64) := by
      refine offW _ ?_
      rw [kv]; rcases hksF with g | g <;> omega
    have head : L.mem s' (nwA st s1) ≠ 0#u64 →
        Aligned (wa (L.mem s' (nwA st s1)) 3584#u64) ∧
          utOffTcbA (bjA aligned (zA nt.val us) j) (wa (L.mem s' (nwA st s1)) 3584#u64) ∧
          (∀ l, l < win.val → ∀ (w : U64) (k : Nat), w.val = aligned.val + l * 4096 + k → k < 4096 → k ≠ 3584 →
            w ≠ wa (L.mem s' (nwA st s1)) 3584#u64) ∧
          wa (L.ksb s1) 8#u64 ≠ wa (L.mem s' (nwA st s1)) 3584#u64 := by
      intro h0
      rcases hhd with e | e | ⟨j', hj', e⟩
      · exact absurd e h0
      · generalize L.mem s' (nwA st s1) = h at e
        have hf := C.heap.fits _ _ e
        have ha := C.heap.align _ _ e
        simp only [HKind.bits] at hf ha
        have e3 : (wa h 3584#u64).val = h.val + 3584 := by
          rw [wa_valP]
          have : (3584#u64 : U64).val = 3584 := rfl
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have g := hV1 slot C.src p sb fi1 C.cap _ .tcb e
        simp only [HKind.bits] at g
        have off : (wa h 3584#u64).val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (wa h 3584#u64).val := by
          rw [e3]; rcases g with g | g <;> omega
        refine ⟨by show _ % 8 = 0; rw [e3]; omega, offW _ off, fun l hl w k ew k1 _ heq => ?_, fun heq => ?_⟩
        · have q := congrArg UScalar.val heq
          have := (hbj l hl).2.1
          have := (hbj l hl).2.2
          rw [ew] at q
          rcases off with o | o <;> omega
        · have := congrArg UScalar.val heq
          rw [kv, e3] at this
          rcases hkT h e with k | k <;> omega
      · obtain ⟨hv', hle', -⟩ := hbj j' (by omega)
        have e3 : (wa (bjA aligned (zA nt.val us) j') 3584#u64).val = aligned.val + j' * 4096 + 3584 := by
          rw [ut_tcbWordA (htcb j' (by omega)) (by simp), hv']; simp
        have hjj : (j' + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ hj'
        rw [e]
        refine ⟨by show _ % 8 = 0; rw [e3]; omega, by unfold utOffTcbA; rw [e3, hv]; omega,
          fun l hl w k ew k1 k3 heq => ?_, fun heq => ?_⟩
        · have := congrArg UScalar.val heq
          rw [ew, e3] at this
          omega
        · have := congrArg UScalar.val heq
          rw [kv, e3] at this
          have := (hbj j' (by omega)).2
          have := (hbj j' (by omega)).2.2
          rcases hksF with g | g <;> omega
    have M := ut_createTcbA (st := st) ar s' a' nt (bjA aligned (zA nt.val us) j) us nb false hn1 ht haff hnb
      (by rw [h88]; exact hnA) (by rw [h88]; exact offW _ (hnF slot C.src p sb fi1 C.cap))
      (by rw [ek]; exact kal) (by rw [ek]; exact koff)
      (by rw [h88]; exact fun h0 => ⟨(head h0).1, (head h0).2.1⟩)
    refine WP.spec_mono (spec_andA P1s M) ?_
    rintro r ⟨⟨hc, hk', hZ'⟩, -, -, hw, hregs, hdom⟩
    refine ⟨hc, hL.keep C.os (fun l hl => C.dO l (by omega)) hk', hZ', ?_⟩
    rw [h88] at hw
    have nd := hnF slot C.src p sb fi1 C.cap
    have kk : L.mem r.2.1 (wa (L.ksb s1) 8#u64) = 0#u64 := by
      rw [hw.mem_eq kal ?_]
      · exact hVs.1.2
      rintro (hi | e | ⟨h0, e⟩)
      · exact utTcbInit_inA ht hi koff
      · have e' := congrArg UScalar.val e
        have nv : (nwA st s1).val = (L.ksb s1).val + 223576 := by
          unfold nwA
          rw [nodeAt_val C.n0 (by rw [debug_val]; omega), debug_val]
          unfold LawfulStore.nodeBase
          simp
        rw [kv, nv] at e'
        omega
      · exact (head h0).2.2.2 e
    refine ⟨⟨fun l hl K hK => ?_, kk⟩, fun l hn hl r => ?_⟩
    swap
    · by_cases e : l = j
      · subst e; exact hregs r
      obtain ⟨wal, -, hi'⟩ := regK l hl r
      have ew := rw_val l hl _ hi'
      have lt : 256 + 8 * (regIdxA r).val < 4096 := by omega
      have ni : ¬ utTcbInitA (bjA aligned (zA nt.val us) j) (Endp.regA (bjA aligned (zA nt.val us) l) (regIdxA r)) := by
        refine fun hi => utTcbInit_inA ht hi ?_
        unfold utOffTcbA
        rw [ew, hv]
        rcases Nat.lt_or_ge l j with g | g
        · have : (l + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ g
          omega
        · have : (j + 1) * 4096 ≤ l * 4096 := Nat.mul_le_mul_right _ (by omega)
          omega
      rw [hw.mem_eq wal ?_]
      · exact hVs.2 l (by omega) hl r
      rintro (hi | e' | ⟨h0, e'⟩)
      · exact ni hi
      · have e'' := congrArg UScalar.val e'
        rw [ew] at e''
        have := (hbj l hl).2.1
        have := (hbj l hl).2.2
        have nd' : (nwA st s1).val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (nwA st s1).val := nd
        rcases nd' with g | g <;> omega
      · exact (head h0).2.2.1 l hl _ _ ew lt (by omega) e'
    obtain ⟨ew, k1, k2⟩ := hw3 l hl K hK
    have wal := (inOS l hl K hK).1
    have notNode : wa (bjA aligned (zA nt.val us) l) K ≠ nwA st s1 := by
      intro e
      have e' := congrArg UScalar.val e
      rw [ew] at e'
      have := (hbj l hl).2.1
      have := (hbj l hl).2.2
      have nd' : (nwA st s1).val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (nwA st s1).val := nd
      rcases nd' with g | g <;> omega
    have notHead : L.mem s' (nwA st s1) ≠ 0#u64 →
        wa (bjA aligned (zA nt.val us) l) K ≠ wa (L.mem s' (nwA st s1)) 3584#u64 := fun h0 =>
      (head h0).2.2.1 l hl _ K.val ew k1 (by rcases hK with rfl | rfl | rfl <;> simp)
    by_cases hlj : l = j ∧ K = 3432#u64
    · obtain ⟨rfl, rfl⟩ := hlj
      rw [hdom, ek]
      exact hVs.1.2
    · have ni : ¬ utTcbInitA (bjA aligned (zA nt.val us) j) (wa (bjA aligned (zA nt.val us) l) K) := by
        intro hi
        by_cases e : l = j
        · subst e
          have hK' : K = 3664#u64 ∨ K = 3672#u64 := by
            rcases hK with h | h | h
            · exact absurd ⟨rfl, h⟩ hlj
            · exact Or.inl h
            · exact Or.inr h
          have vK : K.val = 3664 ∨ K.val = 3672 := by rcases hK' with rfl | rfl <;> simp
          have ne : ∀ c : U64, c.val < 4096 → c.val ≠ K.val → wa (bjA aligned (zA nt.val us) l) K ≠
              wa (bjA aligned (zA nt.val us) l) c := by
            intro c hc h q
            have := congrArg UScalar.val q
            rw [ew, ut_tcbWordA ht hc, hv] at this
            omega
          rcases hi with ⟨i, hi, q⟩ | q | ⟨w, hw', q⟩ | q | q
          · have := congrArg UScalar.val q
            rw [ew, regA_val ht hi, hv] at this
            omega
          · exact ne 3432#u64 (by simp) (by simp; omega) q
          · have hk : (⟨BitVec.ofNat 64 (3600 + 8 * w.val)⟩ : U64).val = 3600 + 8 * w.val := by
              show (BitVec.ofNat 64 (3600 + 8 * w.val)).toNat = _
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact ne _ (by rw [hk]; omega) (by rw [hk]; omega) q
          · exact ne 3576#u64 (by simp) (by simp; omega) q
          · exact ne 3584#u64 (by simp) (by simp; omega) q
        · refine utTcbInit_inA ht hi ?_
          unfold utOffTcbA
          rw [ew, hv]
          rcases Nat.lt_or_ge l j with g | g
          · have : (l + 1) * 4096 ≤ j * 4096 := Nat.mul_le_mul_right _ g
            omega
          · have : (j + 1) * 4096 ≤ l * 4096 := Nat.mul_le_mul_right _ (by omega)
            omega
      rw [hw.mem_eq wal ?_]
      · exact hVs.1.1 l hl K hK
      rintro (hi | e | ⟨h0, e⟩)
      · exact ni hi
      · exact notNode e
      · exact notHead h0 e
  · -- one insert
    have hnx : NxA st s'' slot ≠ 0#u64 → NxA st s'' slot ∈ OS1 := (MdbLk.nxG C.os h.1.1 h.1.2.2.1).2
    refine WP.spec_mono (WP.spec_and
      (UtLoopA.step C.os hi h.1 C.dO (hdn1 s' h1) C.dc hinj hsn hwf (fun j _ => newCapA_ne _ _ _ _))
      (WP.spec_and
        (cdt.insert_new_cap.zqW (Zq := fun s j => ZTc st H1 s1 aligned (zA nt.val us) win.val s j) C.os
          (fun _ _ _ h w => ZTc.capw C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc h w)
          (C.dO i hi) (MdbLk.nxG C.os h.1.1 h.1.2.2.1) h.2.1)
        (utInsert_inOSA C.os C.src (C.dO i hi) hnx))) ?_
    rintro r ⟨hl, hz, hw⟩
    exact ⟨hl, hz, keepOS _ _ _ hw h.2.2⟩
  · -- the source rewritten
    obtain ⟨-, -, -, -, -, hW⟩ := h1.facts C.os C.src
    have L0 := h1.lk C.os C.src hM hs0
    have hsG : slot ∈ G.flatten := (hM.members slot).2 ⟨C.src, hs0⟩
    have wS : WritesIn st s1 s' (InOS OS1) := hW.mono fun b hb => by
      have f := C.os.fit slot C.src
      refine ⟨slot, C.src, ?_, ?_⟩ <;> rcases hb with e | e
      · rw [e]
      · rw [e, wv f (by simp)]; simp
      · rw [e]; omega
      · rw [e, wv f (by simp)]; simp
    have V0 : V 0 s1 := by
      refine ⟨⟨fun l hl K hK => ?_, hks0⟩, fun l hn => absurd hn (Nat.not_lt_zero l)⟩
      obtain ⟨ew, k1, -⟩ := hw3 l hl K hK
      have := (hbj l hl).2
      have := (hbj l hl).2.2
      exact hUZ1 slot C.src p sb fi1 C.cap _ (inOS l hl K hK).1 (by rw [ew]; omega) (by rw [ew]; omega)
    refine ⟨⟨L0, by rw [utPA_zero]; exact hT.tree, hsG, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun y x => ?_, fun _ _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      ZTc.start C.heap C.os hV1 C.src C.cap hA0 hAw hnA C.nc hUZ1 C.hd hW, keepOS _ _ _ wS V0⟩
    rw [utPA_zero]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  rintro r ⟨-, s', -, -, -, hV⟩
  exact ⟨hV.1.1, fun l hl => hV.2 l hl hl⟩

set_option maxHeartbeats 1000000 in
/-- **The domain and VCPU words of every new TCB are zero** (module docstring). -/
theorem utRetype_tcbWordsA (hA : P0.ArchTotal ar) {H1 : Heap} {Cs Sg OS1 : Set U64} {s1 : S}
    {slot p sb fi1 : U64} {aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) {G : List (List U64)}
    {par : U64 → Option U64} (hT : TreeA st OS1 G par s1) (hn1 : nt.val = 1) (hal4 : aligned.val % 4096 = 0)
    (hb0 : 0 < aligned.val)
    (hks0 : L.mem s1 (wa (L.ksb s1) 8#u64) = 0#u64)
    (hks8 : (L.ksb s1).val % 8 = 0) (hksw : (L.ksb s1).val + 16 ≤ 2 ^ 64)
    (hksF : (L.ksb s1).val + 8 < p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s1).val + 8)
    (hkso : ¬ InOS OS1 (wa (L.ksb s1) 8#u64))
    (hkT : ∀ y, H1 y = some .tcb → (L.ksb s1).val + 8 < y.val ∨ y.val + 4096 ≤ (L.ksb s1).val + 8) (a1 : A) :
    untyped.retype st ar s1 a1 slot false aligned nt us dest off win false ⦃ r =>
      UtTcbZW st aligned (zA nt.val us) win.val r.2.1 ⦄ :=
  WP.spec_mono (utRetype_tcbCarryA (ar := ar) hA C hT hn1 hal4 hb0 hks0 hks8 hksw hksF hkso hkT a1)
    (fun _ h => h.1)


end

end

end Fl4ProofsA64.P3
