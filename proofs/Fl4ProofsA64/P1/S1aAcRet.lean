/-
P1 (aarch64, A64-P1 Wave-32 slot 2): **the active-SC set `Ac` kept across the VCPU run's writes**.

`Cur0` hides the active-SC set of `BXI` behind `∃ Ac'`, so every step lemma built on it (`vcpu.check.rq`, `complete_run.ub`)
ends in some `Ac'`. `SCsOK.act` fixes `Ac` on the SC objects (`c ∈ Ac ↔ REFILL_MAX c ≠ 0`), so a write set that touches no
`REFILL_MAX` word cannot change it:
* **`rnn_ne_maxA`**: a word of the run's write set `RnN` (MdbRunQ) is no SC's `REFILL_MAX` word (`UsrW.sg`, the VCPU words
  off the frame words, TCB fields / nodes off `Ω`, a notification's state word off `Ω` by `EpsWit`).
* **`rnn_rmax_kept`**: the run's writes keep every `REFILL_MAX` word.
* **`BlkOK.retarget`**: `BlkOK` at `Ac'` and at `Ac` of another state, with the `REFILL_MAX` words kept, give `BlkOK` at `Ac`
  (`SCsOK.act` / `spor` / `rep`, `BoundInv.sact`; the bound SC is an SC object by `ScExtra0.bound`).
Used by `vcpu.check.swCKDA` (`S1aEntryStagesA`) and `vcpu.decode_run.chainDA` (`S1aActVcRunChain`).

Named premises: none. New file only.
-/
import Fl4ProofsA64.P1.MdbRunQ
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs Vc U Ac Ac' : Set U64}

local notation "BK" Ac:max s:max => BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s

/-- **A word of the run's write set is no SC's `REFILL_MAX` word** (module docstring). -/
theorem rnn_ne_maxA {s : S} (h : BK Ac s) {ct : U64} (hct : ct ∈ H.tcbs)
    (hU : ∀ b ∈ U, b ∉ H.frame) (hV : ∀ b, VcW Vc b → b ∉ H.frame) {b c : U64}
    (hb : RnN st H Cs Vc U ct (L.ksb s) b) (hc : c ∈ H.scs) : b ≠ maxA c := by
  intro e
  obtain ⟨⟨Q, R, q⟩, -, hX, hS, -⟩ := h
  have hsg : maxA c ∈ H.frame := hX.1.mxW c hc
  have hΩ : maxA c ∈ H.omega := hS.sub _ hsg
  have O := q.omega _ hΩ
  rcases hb with (hb | hv | ⟨y, hy, ⟨K, k1, k2, k3, e'⟩ | e'⟩ | e' | ⟨c', hc', o, ho, -, s1, e1, e'⟩) | ⟨n, hn, e'⟩
  · exact hU b hb (by rw [e]; exact hsg)
  · exact hV b hv (by rw [e]; exact hsg)
  · exact out_ne_field O hy (q.tcbs y hy) (K := K) (by omega) (congrArg UScalar.val (e'.symm.trans e))
  · exact out_ne_field O hy (q.tcbs y hy) (K := 3672#u64) (by simp) (congrArg UScalar.val (e'.symm.trans e))
  · rw [stA_eq] at e'
    exact out_ne_field O hct (q.tcbs ct hct) (K := 3328#u64) (by simp) (congrArg UScalar.val (e'.symm.trans e))
  · rw [nodeAt_of_ksb e1] at e'
    exact out_ne_node O hc' (q.nodes c' hc') ho (congrArg UScalar.val (e'.symm.trans e))
  · obtain ⟨E, EQ, hEW⟩ := q.eps
    have he : n ∈ E := (hEW.2.2.2.2.2.2.2.1 n).2 (Or.inr hn)
    have hP := (hEW.1 n he).1
    have hd := hEW.2.2.1 n he _ hΩ
    have hv := epTSA_val hP
    have := congrArg UScalar.val (e'.symm.trans e)
    omega

/-- **The run's writes keep every `REFILL_MAX` word** (module docstring). -/
theorem rnn_rmax_kept {s x : S} (h : BK Ac s) {ct : U64} (hct : ct ∈ H.tcbs)
    (hU : ∀ b ∈ U, b ∉ H.frame) (hV : ∀ b, VcW Vc b → b ∉ H.frame)
    (w : WritesIn st s x (RnN st H Cs Vc U ct (L.ksb s))) : ∀ c ∈ H.scs, L.rmax x c = L.rmax s c := fun c hc =>
  w.mem_eq (maxA_facts h.2.2.1.1 hc).1 fun hb => rnn_ne_maxA h hct hU hV hb hc rfl

/-- **`BlkOK` at the active set of another state, the `REFILL_MAX` words kept** (module docstring). -/
theorem BlkOK.retarget {s x : S} (h0 : BK Ac s) (h1 : BK Ac' x)
    (hr : ∀ c ∈ H.scs, L.rmax x c = L.rmax s c) : BK Ac x := by
  obtain ⟨q1, b1, x1, s1, g1⟩ := h1
  obtain ⟨-, -, -, s0, -⟩ := h0
  have act : ∀ c ∈ H.scs, c ∈ Ac ↔ L.rmax x c ≠ 0#u64 := fun c hc => by rw [hr c hc]; exact s0.act c hc
  have back : ∀ c ∈ H.scs, c ∈ Ac' → c ∈ Ac := fun c hc hm => (act c hc).2 ((s1.act c hc).1 hm)
  refine ⟨q1, ?_, x1, ?_, g1⟩
  · exact
      { q := b1.q
        r := b1.r
        act := b1.act
        idle := b1.idle
        resume := b1.resume
        idleNB := b1.idleNB
        sact := fun t ht hs hne => back _ (x1.2.2.toScExtra0.bound t ht hne).1 (b1.sact t ht hs hne) }
  · exact
      { sub := s1.sub
        ks := s1.ks
        ksΩ := s1.ksΩ
        disj := s1.disj
        all := s1.all
        act := act
        spor := fun c hc hp => back c hc (s1.spor c hc hp)
        spSg := s1.spSg
        rep := fun c hc hp => back c hc (s1.rep c hc hp)
        repSg := s1.repSg
        scKs := s1.scKs }

end Fl4ProofsA64.P1.W7.R.ST
