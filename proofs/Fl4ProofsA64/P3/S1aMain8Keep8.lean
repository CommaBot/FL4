import Fl4ProofsA64.P3.S1aPin8Keep
import Fl4ProofsA64.P3.S1aMainSeg8

/-!
P3 (aarch64, W36 slot 4): **step 8 keeps the words `Main8` reads** (`keep8_step8`), and what the closer of entry 8 needs from steps 7 and 8:
`w7_shape_rt` (the write set of a `Yield` between the root thread and `t`, in either direction), `w7_word` (a TCB word outside it is kept),
`pin8_ne_rsc8` (the root SC's `consumed` word is not pinned, so `keep8_step7` gives all of `Pin8`).
Premises: hypotheses only. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The `FAULT_IP` write of the entry prefix keeps the current-thread word and the caller's affinity word. -/
theorem fip_frame8 {z : BS} {u : U64} (v : U64) (hu : TcbAddr u) (hP : NodePlaced bst ∅ z (bL.cpu z))
    (hn : ∀ o : U64, o.val < 4288 → (bL.nodeAt z (bL.cpu z) o).val < u.val ∨ u.val + 4096 ≤ (bL.nodeAt z (bL.cpu z) o).val)
    (hcur : bL.curW z = u) (haff : bL.mem z (affA u) = bL.cpu z) :
    bL.curW (bL.wr z (Endp.regA u layout.reg.FAULT_IP) v) = u ∧
      bL.mem (bL.wr z (Endp.regA u layout.reg.FAULT_IP) v) (affA u) = bL.cpu z := by
  have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
  have fv : (Endp.regA u layout.reg.FAULT_IP).val = u.val + 528 := by
    rw [Endp.regA_val hu (i := layout.reg.FAULT_IP) (by omega), h34]
  have ua : u.val % 4096 = 0 := by simpa using hu.align
  have uf := hu.fits
  have haF : Aligned (Endp.regA u layout.reg.FAULT_IP) := by unfold Aligned; omega
  have cv : layout.node.CUR_THREAD.val < 4288 ∧ layout.node.CUR_THREAD.val % 8 = 0 := by simp [layout.node.CUR_THREAD]
  constructor
  · have e : bL.curW (bL.wr z (Endp.regA u layout.reg.FAULT_IP) v) = bL.curW z := by
      show bL.mem (bL.wr z (Endp.regA u layout.reg.FAULT_IP) v) (bL.nodeAt (bL.wr z (Endp.regA u layout.reg.FAULT_IP) v)
          (bL.cpu (bL.wr z (Endp.regA u layout.reg.FAULT_IP) v)) layout.node.CUR_THREAD) =
        bL.mem z (bL.nodeAt z (bL.cpu z) layout.node.CUR_THREAD)
      rw [LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
      exact bL.mem_wr_ne haF (nodeAt_aligned hP cv.1 cv.2) (fun e => by have := hn _ cv.1; omega)
    exact e.trans hcur
  · have av : (affA u).val = u.val + 3520 := by
      show (wa u 3520#u64).val = _
      rw [waV (by simp; omega)]; simp
    exact (bL.mem_wr_ne haF (by unfold Aligned; omega) (fun e => by omega)).trans haff

/-- **The write set of a `Yield` between `r` and `t`** (caller `c`), as TCB words, node words and three words of the charged SC. -/
theorem w7_shape_rt {p : MainP} {z : BS} {sc c d b : U64} (D : MainDisj bst z p.r p.t sc p.cn)
    (hcd : (c = p.r ∧ d = p.t) ∨ (c = p.t ∧ d = p.r)) (hP : NodePlaced bst ∅ z (bL.cpu z))
    (hcur : bL.curW z = c) (haff : bL.mem z (affA c) = bL.cpu z) (hW : Step7W c d sc 0#u64 1#u64 z b) :
    (∃ u, (u = p.r ∨ u = p.t) ∧ ∃ j : Nat, W7Off j ∧ b.val = u.val + j) ∨
      (∃ o : U64, W7NOff o.val ∧ o.val < 4288 ∧ b = bL.nodeAt z (bL.cpu z) o) ∨
      b = wa sc layout.sc.CONSUMED ∨ b = raA sc 0#u64 ∨ b = raA sc 1#u64 := by
  have hc : TcbAddr c := by rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [D.tr, D.tt]
  have hd : TcbAddr d := by rcases hcd with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [D.tt, D.tr]
  have hn : ∀ o : U64, o.val < 4288 → (bL.nodeAt z (bL.cpu z) o).val < c.val ∨ c.val + 4096 ≤ (bL.nodeAt z (bL.cpu z) o).val := by
    rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [D.nR, D.nT]
  have F := fip_frame8 (core.num.U64.wrapping_sub (bL.mem z (regWA c layout.reg.NEXT_IP)) 4#u64) hc hP hn hcur haff
  rcases step7W_shape hc hd hcur haff F.1 F.2 hW with ⟨u, hu, h⟩ | h
  · refine Or.inl ⟨u, ?_, h⟩
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hu, hu.symm]
  · exact Or.inr h

/-- **A TCB word at an offset a `Yield` does not write is kept.** -/
theorem w7_word {p : MainP} {z y : BS} {sc c d b u : U64} (D : MainDisj bst z p.r p.t sc p.cn) (s8 : sc.val % 8 = 0)
    (hcd : (c = p.r ∧ d = p.t) ∨ (c = p.t ∧ d = p.r)) (hP : NodePlaced bst ∅ z (bL.cpu z))
    (hcur : bL.curW z = c) (haff : bL.mem z (affA c) = bL.cpu z) (w : WritesIn bst z y (Step7W c d sc 0#u64 1#u64 z))
    (hu : u = p.r ∨ u = p.t) {k : Nat} (hk : k < 4096) (h8 : k % 8 = 0) (hw : ¬ W7Off k) (e : b.val = u.val + k) :
    bL.mem y b = bL.mem z b := by
  have ua : ∀ v, (v = p.r ∨ v = p.t) → v.val % 4096 = 0 := fun v h => by
    rcases h with rfl | rfl; exacts [by simpa using D.tr.align, by simpa using D.tt.align]
  have ab : Aligned b := by unfold Aligned; have := ua u hu; omega
  refine w.mem_eq ab (fun hW => ?_)
  have sco : ∀ n, n < 128 → b.val = sc.val + n → False := fun n hn en => by
    have a := D.scR
    have c' := D.scT
    rcases hu with rfl | rfl <;> omega
  rcases w7_shape_rt D hcd hP hcur haff hW with ⟨v, hv, j, hj, e'⟩ | ⟨o, -, ho, e'⟩ | e' | e' | e'
  · have jl : j < 4096 := by unfold W7Off at hj; omega
    have := tcbWord_eq (ua u hu) (ua v hv) hk jl (e.symm.trans e')
    exact hw (this ▸ hj)
  · have ev := congrArg UScalar.val e'
    rcases hu with rfl | rfl
    · have := D.nR o ho; omega
    · have := D.nT o ho; omega
  · have e8 : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
    exact sco 8 (by omega) (by rw [e', waL sc _ 8 e8 (by have := D.scFit; omega)])
  · exact sco 104 (by omega) (by rw [e', (rtA_raA_val s8 D.scFit (by simp)).2]; simp)
  · exact sco 120 (by omega) (by rw [e', (rtA_raA_val s8 D.scFit (by simp)).2]; simp)

/-- **No pinned word is the root SC's `consumed` word.** -/
theorem pin8_ne_rsc8 {p : MainP} {z : BS} {b : U64} (G : Geo8 p z)
    (ds : p.sc.val + 128 ≤ p.rsc.val ∨ p.rsc.val + 128 ≤ p.sc.val)
    (ks : p.rsc.val + 16 ≤ (bL.ksb z).val ∨ (bL.ksb z).val + 223488 ≤ p.rsc.val + 8)
    (h : Pin8 p z b) : b.val ≠ p.rsc.val + 8 := by
  intro e
  have M := G.dRsc
  have a1 := M.scR
  have a2 := M.scT
  have a3 := M.cnSc
  have a4 := G.dI.isc
  have node : ∀ o : U64, o.val < 4288 → b = bL.nodeA z o → False := fun o ho e' => by
    have := M.nSc o ho
    have v : b.val = (bL.nodeAt z (bL.cpu z) o).val := congrArg UScalar.val e'
    omega
  have kk : ∀ k : U64, k.val ≤ 16 → b = wa (bL.ksb z) k → False := fun k hk e' => by
    have fit := G.placed.fits
    have nb : bL.nodeBase z (bL.cpu z) = (bL.ksb z).val + 223488 + (bL.cpu z).val * 4288 := rfl
    have v := congrArg UScalar.val e'
    rw [waV (by omega)] at v
    omega
  rcases h with (hs | hn) | ⟨o, ho, e'⟩ | hr | hc
  · have := hs.1; have := hs.2.1; omega
  · rcases hn with ⟨-, -, n⟩ | e' | e' | e' | e' | ⟨k, hk, e'⟩ | e' | e' | e' | e' | e' | e' | e' | e'
    · exact n e
    · omega
    · omega
    · omega
    · omega
    · have : k ≤ 1000 := by omega
      rcases e' with e' | e' <;> omega
    · exact node _ (by simp [layout.node.CONSUMED]) e'
    · exact node _ (by simp [layout.node.CUR_TIME]) e'
    · exact node _ (by simp [layout.node.IDLE_SC]) e'
    · exact kk _ (by simp [layout.ks.DOMAIN_TIME]) e'
    · exact kk _ (by simp [layout.ks.CUR_DOMAIN]) e'
    · exact node _ (by simp [layout.node.IDLE_THREAD]) e'
    · omega
    · omega
  · unfold TOff8 at ho; omega
  · rcases hr with e' | e' <;> omega
  · rcases hc with ⟨o, ho, e'⟩ | e' | e' | e'
    · unfold COff8 at ho; omega
    · omega
    · omega
    · omega

/-- **Step 8 keeps the pinned words** (the rewritten words of the charged SC and `CONSUMED` keep their values). -/
theorem keep8_step8 {p : MainP} {y y8 : BS} (G : Geo8 p y) (s8 : p.sc.val % 8 = 0) (hcur : bL.curW y = p.t)
    (haff : bL.mem y (affA p.t) = bL.cpu y) (V : Step8Vals p y y8) (w : WritesIn bst y y8 (Step8W p y))
    (h8 : bL.mem y8 (wa p.sc layout.sc.CONSUMED) = bL.mem y (wa p.sc layout.sc.CONSUMED))
    (hta : bL.mem y (raA p.sc 1#u64) = 0#u64) (hc0 : bL.mem y (bL.nodeA y layout.node.CONSUMED) = 0#u64) :
    KeepW bst y y8 (Pin8 p y) := by
  intro b ab hp
  obtain ⟨vhi, vti, -, vc, -⟩ := V
  by_cases h1 : b = raA p.sc 0#u64
  · rw [h1, vhi, hta]
    exact UScalar.eq_of_val_eq (by
      rw [core.num.U64.wrapping_add_val_eq]
      have : (bL.mem y (raA p.sc 0#u64)).val < UScalar.size UScalarTy.U64 := by
        have := (bL.mem y (raA p.sc 0#u64)).hSize
        omega
      simpa using Nat.mod_eq_of_lt this)
  by_cases h2 : b = raA p.sc 1#u64
  · rw [h2, vti, hta]
  by_cases h3 : b = bL.nodeAt y (bL.cpu y) layout.node.CONSUMED
  · have e : bL.nodeA y8 layout.node.CONSUMED = b := by
      unfold LawfulStore.nodeA
      rw [w.2.1, nodeAt_of_ksb w.1, h3]
    rw [← e, vc, e, h3]
    exact hc0.symm
  by_cases h4 : b = wa p.sc layout.sc.CONSUMED
  · rw [h4]; exact h8
  refine w.mem_eq ab (fun hW => ?_)
  rcases w7_shape_rt G.dSc (Or.inr ⟨rfl, rfl⟩) G.placed hcur haff hW with s | s | e' | e' | e'
  · exact pin8_not_w7 G hp h3 (Or.inl s)
  · exact pin8_not_w7 G hp h3 (Or.inr s)
  · exact h4 e'
  · exact h1 e'
  · exact h2 e'

end

end Fl4ProofsA64.P3.Wit
