/-
P3 (aarch64, A64-P3 Untyped, full-record post, part A): **one `cdt.insert_new_cap` keeps `MdbInvA`** (the step of the
`J5A` loop).

* **`cdt.insert_new_cap.fbb`**: every `OS` slot but `dest` keeps its first-badged bit, and `dest`'s is set (the
  sibling of P1's `cdt.insert_new_cap.rvb`).
* **`utJ5_insA`**: the insert's writes as `UtFreshCtxA` (`P3/UtJ5CtxA`), hence `MdbInvA` at the ghost
  `insG src dest G` / `update par dest src`. The facts about the new cap against the old tree (`hsr_left`,
  `hdest_after`, `hdest_ca`, the class facts) are hypotheses, discharged along the loop.

* **`utJ5_irqInsA`**: the same insert keeps `IrqRunA` and `HandlersActiveA`: neither the source (an untyped) nor the
  new cap is an IRQ handler.

* **`utJ5_inSrcA`**: `hc_in_src`: a new cap in the source's region is in the source untyped's region.

No named premise. New theorems only.
-/
import Fl4ProofsA64.P3.UtJ5CtxA
import Fl4ProofsA64.P1.MdbTreeL
import Fl4ProofsA64.P1.MdbTreeK
import Fl4ProofsA64.P1.MdbIrqInvA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4Proofs.P3 Fl4ProofsA64.P1.W7.R.ST

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg : Set U64}

private theorem utFbb_or (a : U64) : ((a ||| RVB) ||| Fl4ProofsA64.P1.W7.R.ST.FB) &&& Fl4ProofsA64.P1.W7.R.ST.FB = Fl4ProofsA64.P1.W7.R.ST.FB := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [UScalar.bv_and, UScalar.bv_or]
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.bv.getLsbD i <;> cases (RVB : U64).bv.getLsbD i <;> cases (Fl4ProofsA64.P1.W7.R.ST.FB : U64).bv.getLsbD i <;> simp

private theorem utFbb_ptr (a n : U64) :
    ((a &&& ~~~ obj.MDB_PTR_MASK) ||| (n &&& obj.MDB_PTR_MASK)) &&& Fl4ProofsA64.P1.W7.R.ST.FB = a &&& Fl4ProofsA64.P1.W7.R.ST.FB :=
  ptr_bits a n _ _ (by unfold obj.MDB_PTR_MASK; rfl)

private theorem utSetNf_fbb (s : S) (x n : U64) :
    obj.Slot.set_next_flags st x s n true true ⦃ s' => ∃ w, s' = L.wr s (wa x 24#u64) w ∧ w &&& Fl4ProofsA64.P1.W7.R.ST.FB = Fl4ProofsA64.P1.W7.R.ST.FB ⦄ := by
  unfold obj.Slot.set_next_flags obj.Slot.next_word
  simp only [lift, bind_ok, cte_next, L.read_eq, fb_val, rvb_val]
  simp only [↓reduceIte, bind_ok, L.write_eq, WP.spec_ok]
  exact ⟨_, rfl, utFbb_or _⟩

/-- **`insert_new_cap` and the first-badged bit.** -/
theorem cdt.insert_new_cap.fbb {OS : Set U64} (hO : OSOK T Ω Sg OS) {s : S} {src dest : U64} {nc : capability.Cap}
    (hsrc : src ∈ OS) (hd : dest ∈ OS) (hsd : src ≠ dest) (hw : CapRt.EncWf nc)
    (hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS) :
    cdt.insert_new_cap st s src dest nc ⦃ s' =>
      (∀ y ∈ OS, y ≠ dest → L.mem s' (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = L.mem s (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) ∧
      L.mem s' (wa dest 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = Fl4ProofsA64.P1.W7.R.ST.FB ⦄ := by
  unfold cdt.insert_new_cap
  rw [next_eq, bind_ok]
  obtain ⟨w0, w1, he, -⟩ := CapRt.decode_encode nc hw
  rw [set_cap_eq he, bind_ok]
  have K2 : ∀ y ∈ OS, L.mem (L.wr (L.wr s dest w0) (wa dest 8#u64) w1) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (set_cap_links hO hd y hy).2
  generalize L.wr (L.wr s dest w0) (wa dest 8#u64) w1 = s2 at K2 ⊢
  rw [set_prev_eq, bind_ok]
  have K3 : ∀ y ∈ OS, L.mem (L.wr s2 (wa dest 16#u64) src) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy => (w24_wr16 hO s2 hd hy src).trans (K2 y hy)
  generalize L.wr s2 (wa dest 16#u64) src = s3 at K3 ⊢
  refine WP.spec_bind (utSetNf_fbb s3 dest _) ?_
  rintro s4 ⟨w4, rfl, hw4⟩
  have K4 : ∀ y ∈ OS, y ≠ dest → L.mem (L.wr s3 (wa dest 24#u64) w4) (wa y 24#u64) = L.mem s (wa y 24#u64) :=
    fun y hy e => (w24_wr24 hO s3 hd hy e w4).trans (K3 y hy)
  have D4 : L.mem (L.wr s3 (wa dest 24#u64) w4) (wa dest 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = Fl4ProofsA64.P1.W7.R.ST.FB := by rw [w24_self hO s3 hd]; exact hw4
  generalize L.wr s3 (wa dest 24#u64) w4 = s5 at K4 D4 ⊢
  have fin : ∀ s6 : S, (∀ y ∈ OS, L.mem s6 (wa y 24#u64) = L.mem s5 (wa y 24#u64)) →
      obj.Slot.set_next st src s6 dest ⦃ s' =>
        (∀ y ∈ OS, y ≠ dest → L.mem s' (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = L.mem s (wa y 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB) ∧
        L.mem s' (wa dest 24#u64) &&& Fl4ProofsA64.P1.W7.R.ST.FB = Fl4ProofsA64.P1.W7.R.ST.FB ⦄ := by
    intro s6 h6
    rw [set_next_eq, WP.spec_ok]
    refine ⟨fun y hy e => ?_, ?_⟩
    · by_cases ys : y = src
      · subst ys
        rw [w24_self hO s6 hy, utFbb_ptr, h6 y hy, K4 y hy e]
      · rw [w24_wr24 hO s6 hsrc hy ys, h6 y hy, K4 y hy e]
    · rw [w24_wr24 hO s6 hsrc hd hsd.symm, h6 dest hd]; exact D4
  simp only [obj.Slot.is_null, bind_ok]
  split
  · simp only [bind_ok]
    exact fin s5 fun _ _ => rfl
  · rename_i hn0
    have hN0 : NxA st s src ≠ 0#u64 := by simpa using hn0
    rw [set_prev_eq, bind_ok]
    exact fin _ fun y hy => w24_wr16 hO s5 (hnN hN0) hy dest

/-- **`MdbInvA` across one `insert_new_cap`.** -/
theorem utJ5_insA {OS : Set U64} (hO : OSOK T Ω Sg OS) {G : List (List U64)} {par : U64 → Option U64} {s : S}
    (hM : MdbLk st OS G s) (hT : Mdb.MdbOK par G) (hI : MdbInvA st G par s)
    {src dest : U64} {nc : capability.Cap} (hsrc : src ∈ G.flatten) (hd : dest ∈ OS) (hd0 : capA st s dest = .Null)
    (hdc : obj.sext48 dest = ok dest) (hw : CapRt.EncWf nc)
    (hsrc_rev : revA st s src = true) (hsrc_nb : isBadgedA (capA st s src) = false)
    (hc_bdg : isBadgedA nc = true → NxA st s src ≠ 0#u64 → sraA nc (capA st s (NxA st s src)) = false)
    (hc_self : isZbA nc = false → sraA nc nc = true)
    (hc_in_src : sraA (capA st s src) nc = true)
    (hsr_left : ∀ a ∈ G.flatten, sraA (capA st s a) nc = srMA st s a src)
    (hanc_nb : ∀ a ∈ G.flatten, Mdb.Desc par src a → isBadgedA (capA st s a) = false)
    (hdest_after : NxA st s src ≠ 0#u64 →
      isPFA true nc (capA st s (NxA st s src)) (fbA st s (NxA st s src)) = false)
    (hdest_ca : ∀ s' : S, (∀ a ∈ G.flatten, capA st s' a = capA st s a ∧ revA st s' a = revA st s a) →
      capA st s' dest = nc → ∀ ch ∈ G, ∀ A B, ch = A ++ src :: B → Mdb.CA (srFA st s') dest B) :
    cdt.insert_new_cap st s src dest nc ⦃ s' =>
      MdbInvA st (insG src dest G) (Function.update par dest (some src)) s' ⦄ := by
  have inOS : ∀ y ∈ G.flatten, y ∈ OS := fun y hy => ((hM.members y).1 hy).1
  have sOS := inOS src hsrc
  have dG : dest ∉ G.flatten := fun hm => ((hM.members dest).1 hm).2 hd0
  have hsd : src ≠ dest := fun e => dG (e ▸ hsrc)
  have hN := (MdbLk.nxG hO hM hsrc).2
  refine WP.spec_mono (spec_andL (cdt.insert_new_cap.lr hO (LR.self s) sOS hd hsd hdc hw (fun h => hN h))
    (spec_andL (cdt.insert_new_cap.rvb hO sOS hd hsd hw hN) (cdt.insert_new_cap.fbb hO sOS hd hsd hw hN))) ?_
  rintro s' ⟨⟨hL, ed, ek⟩, ⟨rk, rd⟩, fk, fd⟩
  have old : ∀ a ∈ G.flatten, a ≠ dest := fun a ha e => dG (e ▸ ha)
  have capK : ∀ a ∈ G.flatten, capA st s' a = capA st s a := fun a ha => ek a (inOS a ha) (old a ha)
  have revK : ∀ a ∈ G.flatten, revA st s' a = revA st s a := fun a ha => by
    unfold revA
    rw [show (281474976710656#u64 : U64) = RVB from rfl, rk a (inOS a ha) (old a ha)]
  have C : UtFreshCtxA st OS G par s s' src dest nc (capA st s src) true true :=
    { hM := hM, hOk := hT, hI := hI, hsrc := hsrc, hdest := dG, hsrc_rev := hsrc_rev, hsrc_nb := hsrc_nb
      hsh1 := rfl, hbd1 := rfl, hc_bdg := hc_bdg, hc_ut := fun _ => rfl, hc_self := hc_self
      hc_in_src := hc_in_src, hsr_left := hsr_left, hanc_nb := hanc_nb, hdest_after := hdest_after
      hdest_ca := hdest_ca s' (fun a ha => ⟨capK a ha, revK a ha⟩) ed
      hnext := fun a ha => by
        have aOS : a ∈ OS := ha.elim (fun e => e ▸ hd) (inOS a)
        rw [show NxA st s' a = _ from (hL a aOS).2]
        by_cases ad : a = dest
        · subst ad; simp [hsd.symm]
        · simp [ad]
      hcap := fun a ha => by
        by_cases ad : a = dest
        · subst ad; simp [ed]
        · have am := ha.resolve_left ad
          rw [ite_eq_right ad, capK a am]
          by_cases asr : a = src
          · rw [ite_eq_left asr, asr]
          · rw [ite_eq_right asr]
      hrev := fun a ha => by
        by_cases ad : a = dest
        · subst ad
          rw [ite_eq_left rfl]
          unfold revA
          rw [show (281474976710656#u64 : U64) = RVB from rfl, rd]
          decide
        · rw [ite_eq_right ad, revK a (ha.resolve_left ad)]
      hfb := fun a ha => by
        by_cases ad : a = dest
        · subst ad
          rw [ite_eq_left rfl]
          unfold fbA
          rw [show (562949953421312#u64 : U64) = Fl4ProofsA64.P1.W7.R.ST.FB from rfl, fd]
          decide
        · have am := ha.resolve_left ad
          rw [ite_eq_right ad]
          unfold fbA
          rw [show (562949953421312#u64 : U64) = Fl4ProofsA64.P1.W7.R.ST.FB from rfl, fk a (inOS a am) ad] }
  exact C.inv

/-- **`IrqRunA` / `HandlersActiveA` across one insert** of a cap that is no IRQ handler under a source that is none.
`hks` / `hst`: the insert writes no IRQ-state word. -/
theorem utJ5_irqInsA {G : List (List U64)} {s s' : S} (hR : IrqRunA st G s) (hH : HandlersActiveA st G s)
    (hnd : G.flatten.Nodup) {src dest : U64} (hsrc : src ∈ G.flatten) (hdest : dest ∉ G.flatten)
    (hk : ∀ y ∈ G.flatten, capA st s' y = capA st s y) (hs : ∀ i, capA st s src ≠ .IrqHandler i)
    (hd : ∀ i, capA st s' dest ≠ .IrqHandler i) (hks : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    IrqRunA st (insG src dest G) s' ∧ HandlersActiveA st (insG src dest G) s' :=
  ⟨hR.ins hnd hsrc hdest (fun y hy i => by rw [hk y hy]) (fun i h => absurd h (hd i))
      (fun i h => absurd h (hs i)),
    hH.ins_derived hsrc (fun y hy i h => (hk y hy).symm.trans h) (fun i h => absurd h (hd i)) hks hst⟩

/-- **`hc_in_src`**: a cap `objects::create_object` returns for a window inside the source's region names a region
inside it. -/
theorem utJ5_inSrcA {n : Nat} (hn : n < 15) {p sb fi base us : U64} {d dev : Bool} (hsb : sb.val < 64)
    (hz : (zA n us).val < 64) (hlo : p.val ≤ base.val) (hhi : base.val + 2 ^ (zA n us).val ≤ p.val + 2 ^ sb.val)
    (hfit : p.val + 2 ^ sb.val ≤ 2 ^ 64) : sraA (.Untyped p sb fi d) (newCapA n base us dev) = true := by
  rw [sraA_ut, newCapA_phys, newCapA_ptr, newCapA_size hn]
  have h1 : 1 ≤ 2 ^ (zA n us).val := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ sb.val := Nat.one_le_two_pow
  have e1 : (core.num.U64.wrapping_add base (mskA (zA n us))).val = base.val + (2 ^ (zA n us).val - 1) := by
    rw [wa_val, mskA_val hz]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (core.num.U64.wrapping_add p (mskA sb)).val = p.val + (2 ^ sb.val - 1) := by
    rw [wa_val, mskA_val hsb]
    exact Nat.mod_eq_of_lt (by omega)
  have a : p ≤ base := hlo
  have b : core.num.U64.wrapping_add base (mskA (zA n us)) ≤ core.num.U64.wrapping_add p (mskA sb) := by
    show (core.num.U64.wrapping_add base (mskA (zA n us))).val ≤ (core.num.U64.wrapping_add p (mskA sb)).val
    omega
  have c : base ≤ core.num.U64.wrapping_add base (mskA (zA n us)) := by
    show base.val ≤ (core.num.U64.wrapping_add base (mskA (zA n us))).val
    omega
  simp [a, b, c]

end

end Fl4ProofsA64.P3
